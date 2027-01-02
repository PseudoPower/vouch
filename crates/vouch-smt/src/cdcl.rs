use serde::{Deserialize, Serialize};
use vouch_self_core::smt_verify as self_smt_verify;

/// 0-indexed propositional variable.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Var(pub u32);

impl Var {
    /// Returns the variable index as `usize`.
    #[inline]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Signed literal encoded as `var * 2 + (negated as u32)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Lit(pub u32);

impl Lit {
    /// Constructs a positive literal for variable `v`.
    #[inline]
    pub const fn pos(v: Var) -> Self {
        debug_assert!(v.0 <= u32::MAX / 2);
        Self(v.0 << 1)
    }

    /// Constructs a negated literal for variable `v`.
    #[inline]
    pub const fn neg(v: Var) -> Self {
        debug_assert!(v.0 <= u32::MAX / 2);
        Self((v.0 << 1) | 1)
    }

    /// Returns the underlying variable.
    #[inline]
    pub const fn var(self) -> Var {
        Var(self.0 >> 1)
    }

    /// Returns `true` if this literal is negated.
    #[inline]
    pub const fn is_neg(self) -> bool {
        (self.0 & 1) == 1
    }

    /// Returns the logical negation of this literal.
    #[inline]
    pub const fn not(self) -> Self {
        Self(self.0 ^ 1)
    }

    /// Returns the literal encoding as `usize` for indexing watch lists.
    #[inline]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

impl std::ops::Not for Lit {
    type Output = Self;

    #[inline]
    fn not(self) -> Self::Output {
        Lit::not(self)
    }
}

/// Conjunctive Normal Form (CNF) formula.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct CnfFormula {
    pub num_vars: u32,
    pub clauses: Vec<Vec<Lit>>,
}

impl CnfFormula {
    /// Creates an empty CNF formula with zero variables and zero clauses.
    pub fn new() -> Self {
        Self::default()
    }

    /// Allocates and returns a fresh 0-indexed variable.
    pub fn new_var(&mut self) -> Var {
        let v = Var(self.num_vars);
        self.num_vars = self
            .num_vars
            .checked_add(1)
            .expect("CNF variable count overflow");
        v
    }

    /// Appends a clause to the formula, ensuring `num_vars` covers all referenced variables.
    pub fn add_clause(&mut self, clause: Vec<Lit>) {
        for &lit in &clause {
            let needed = lit
                .var()
                .0
                .checked_add(1)
                .expect("CNF variable index overflow");
            if needed > self.num_vars {
                self.num_vars = needed;
            }
        }
        self.clauses.push(clause);
    }
}

/// Deterministic conflict and decision budget for the SAT solver.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct SolverBudget {
    pub max_conflicts: u64,
    pub max_decisions: u64,
}

impl Default for SolverBudget {
    fn default() -> Self {
        Self {
            max_conflicts: 100_000,
            max_decisions: 1_000_000,
        }
    }
}

/// Deterministic statistics reported by the SAT solver.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct SolverStats {
    pub num_vars: u32,
    pub num_clauses: usize,
    pub conflicts: u64,
    pub decisions: u64,
    pub propagations: u64,
}

/// Outcome of solving a `CnfFormula`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SatResult {
    Sat {
        model: Vec<bool>,
        stats: SolverStats,
    },
    Unsat {
        stats: SolverStats,
    },
    BudgetExhausted {
        stats: SolverStats,
    },
}

impl SatResult {
    /// Returns the statistics recorded by this solve run.
    pub fn stats(&self) -> &SolverStats {
        match self {
            SatResult::Sat { stats, .. }
            | SatResult::Unsat { stats }
            | SatResult::BudgetExhausted { stats } => stats,
        }
    }
}

/// Verifies that every clause in `formula` evaluates to `true` under `model`.
pub fn verify_model(formula: &CnfFormula, model: &[bool]) -> bool {
    let num_vars = vouch_rt::Int::from(formula.num_vars);
    let clauses: Vec<Vec<self_smt_verify::LitSpec>> = formula
        .clauses
        .iter()
        .map(|clause| {
            clause
                .iter()
                .map(|&lit| self_smt_verify::LitSpec {
                    var_id: vouch_rt::Int::from(lit.var().index()),
                    is_neg: lit.is_neg(),
                })
                .collect()
        })
        .collect();
    let model_vec = model.to_vec();
    self_smt_verify::verify_model(&num_vars, &clauses, &model_vec)
}

/// Solves a CNF formula using a deterministic pure-Rust CDCL SAT solver
/// (2-watched-literal propagation, 1-UIP conflict analysis, non-chronological backtracking,
/// integer VSIDS activity heuristic with lowest-`Var` tie-breaking, and Luby restarts).
pub fn solve_cnf(formula: &CnfFormula, budget: SolverBudget) -> SatResult {
    let mut num_vars = formula.num_vars;
    for clause in &formula.clauses {
        for &lit in clause {
            let needed = lit
                .var()
                .0
                .checked_add(1)
                .expect("CNF variable index overflow");
            if needed > num_vars {
                num_vars = needed;
            }
        }
    }

    let mut solver = CdclSolver::new(num_vars, formula.clauses.len());

    // Normalize and load clauses before initial level-0 propagation.
    for raw_clause in &formula.clauses {
        if !solver.add_input_clause(raw_clause) {
            return SatResult::Unsat {
                stats: solver.stats,
            };
        }
    }

    // Initial level-0 unit propagation.
    if solver.propagate().is_some() {
        return SatResult::Unsat {
            stats: solver.stats,
        };
    }

    // Main CDCL search loop.
    let mut restart_index: u64 = 0;
    let mut next_restart: u64 = RESTART_BASE.saturating_mul(luby(restart_index));

    loop {
        if let Some(conflict_cid) = solver.propagate() {
            if solver.current_level() == 0 {
                return SatResult::Unsat {
                    stats: solver.stats,
                };
            }
            if solver.stats.conflicts >= budget.max_conflicts {
                return SatResult::BudgetExhausted {
                    stats: solver.stats,
                };
            }
            solver.stats.conflicts += 1;
            solver.analyze_and_backtrack(conflict_cid);
            solver.decay_var_activity();
            continue;
        }

        // Deterministic Luby restart after clean propagation.
        if solver.current_level() > 0 && solver.stats.conflicts >= next_restart {
            solver.backtrack(0);
            restart_index = restart_index.saturating_add(1);
            next_restart = solver
                .stats
                .conflicts
                .saturating_add(RESTART_BASE.saturating_mul(luby(restart_index)));
        }

        match solver.pick_decision_var() {
            None => {
                let model: Vec<bool> = solver
                    .values
                    .iter()
                    .map(|v| v.expect("all variables assigned on SAT"))
                    .collect();
                assert!(
                    verify_model(formula, &model),
                    "internal CDCL invariant violated: returned model does not satisfy original formula"
                );
                return SatResult::Sat {
                    model,
                    stats: solver.stats,
                };
            }
            Some(var_idx) => {
                if solver.stats.decisions >= budget.max_decisions {
                    return SatResult::BudgetExhausted {
                        stats: solver.stats,
                    };
                }
                solver.stats.decisions += 1;
                solver.trail_lim.push(solver.trail.len());
                let v = Var(var_idx as u32);
                let dec_lit = if solver.saved_phase[var_idx] {
                    Lit::pos(v)
                } else {
                    Lit::neg(v)
                };
                solver.enqueue(dec_lit, None);
            }
        }
    }
}

const RESTART_BASE: u64 = 100;
const INITIAL_VAR_INC: u64 = 1 << 16;
const ACTIVITY_RESCALE_LIMIT: u64 = 1 << 56;
const VAR_INC_RESCALE_LIMIT: u64 = 1 << 50;
const RESCALE_SHIFT: u32 = 28;

/// 0-indexed Luby sequence: 1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8, ...
fn luby(mut i: u64) -> u64 {
    let mut size: u64 = 1;
    let mut seq: u32 = 0;
    while size < i.saturating_add(1) {
        seq = seq.saturating_add(1);
        size = size.saturating_mul(2).saturating_add(1);
    }
    while size - 1 != i {
        size = (size - 1) >> 1;
        seq = seq.saturating_sub(1);
        i %= size;
    }
    1u64 << seq.min(62)
}

#[inline]
fn eval_lit(values: &[Option<bool>], lit: Lit) -> Option<bool> {
    values[lit.var().index()].map(|v| if lit.is_neg() { !v } else { v })
}

#[inline]
fn higher_priority(a: usize, b: usize, activity: &[u64]) -> bool {
    activity[a] > activity[b] || (activity[a] == activity[b] && a < b)
}

/// Deterministic max-heap over variable indices, ordered by `(activity[v], Reverse(v))`.
struct VarOrderHeap {
    heap: Vec<usize>,
    pos: Vec<Option<usize>>,
}

impl VarOrderHeap {
    fn new(num_vars: usize) -> Self {
        let heap: Vec<usize> = (0..num_vars).collect();
        let pos: Vec<Option<usize>> = (0..num_vars).map(Some).collect();
        Self { heap, pos }
    }

    fn insert(&mut self, v: usize, activity: &[u64]) {
        if self.pos[v].is_some() {
            return;
        }
        let idx = self.heap.len();
        self.heap.push(v);
        self.pos[v] = Some(idx);
        self.sift_up(idx, activity);
    }

    fn increase_key(&mut self, v: usize, activity: &[u64]) {
        if let Some(idx) = self.pos[v] {
            self.sift_up(idx, activity);
        }
    }

    fn pop(&mut self, activity: &[u64]) -> Option<usize> {
        if self.heap.is_empty() {
            return None;
        }
        let top = self.heap[0];
        self.pos[top] = None;
        let last = self.heap.pop().expect("heap non-empty");
        if !self.heap.is_empty() {
            self.heap[0] = last;
            self.pos[last] = Some(0);
            self.sift_down(0, activity);
        }
        Some(top)
    }

    fn rebuild(&mut self, activity: &[u64]) {
        let len = self.heap.len();
        for i in (0..len / 2).rev() {
            self.sift_down(i, activity);
        }
    }

    fn sift_up(&mut self, mut idx: usize, activity: &[u64]) {
        let v = self.heap[idx];
        while idx > 0 {
            let parent = (idx - 1) >> 1;
            let pv = self.heap[parent];
            if higher_priority(v, pv, activity) {
                self.heap[idx] = pv;
                self.pos[pv] = Some(idx);
                idx = parent;
            } else {
                break;
            }
        }
        self.heap[idx] = v;
        self.pos[v] = Some(idx);
    }

    fn sift_down(&mut self, mut idx: usize, activity: &[u64]) {
        let v = self.heap[idx];
        let len = self.heap.len();
        loop {
            let left = (idx << 1) + 1;
            if left >= len {
                break;
            }
            let right = left + 1;
            let best =
                if right < len && higher_priority(self.heap[right], self.heap[left], activity) {
                    right
                } else {
                    left
                };
            let bv = self.heap[best];
            if higher_priority(bv, v, activity) {
                self.heap[idx] = bv;
                self.pos[bv] = Some(idx);
                idx = best;
            } else {
                break;
            }
        }
        self.heap[idx] = v;
        self.pos[v] = Some(idx);
    }
}

struct CdclSolver {
    clauses: Vec<Vec<Lit>>,
    /// `watches[lit.index()]` holds clause IDs watching `lit` (scanned when `lit` becomes false).
    watches: Vec<Vec<usize>>,
    values: Vec<Option<bool>>,
    reason: Vec<Option<usize>>,
    level: Vec<u32>,
    saved_phase: Vec<bool>,
    trail: Vec<Lit>,
    trail_lim: Vec<usize>,
    qhead: usize,
    activity: Vec<u64>,
    var_inc: u64,
    order_heap: VarOrderHeap,
    seen: Vec<bool>,
    stats: SolverStats,
}

impl CdclSolver {
    fn new(num_vars: u32, original_num_clauses: usize) -> Self {
        let n = num_vars as usize;
        Self {
            clauses: Vec::with_capacity(original_num_clauses),
            watches: vec![Vec::new(); n * 2],
            values: vec![None; n],
            reason: vec![None; n],
            level: vec![0; n],
            saved_phase: vec![false; n],
            trail: Vec::with_capacity(n),
            trail_lim: Vec::new(),
            qhead: 0,
            activity: vec![0; n],
            var_inc: INITIAL_VAR_INC,
            order_heap: VarOrderHeap::new(n),
            seen: vec![false; n],
            stats: SolverStats {
                num_vars,
                num_clauses: original_num_clauses,
                conflicts: 0,
                decisions: 0,
                propagations: 0,
            },
        }
    }

    #[inline]
    fn current_level(&self) -> u32 {
        self.trail_lim.len() as u32
    }

    /// Normalizes a raw input clause (deduplicates literals, drops tautologies),
    /// enqueues level-0 unit clauses, and attaches watches for length >= 2 clauses.
    /// Returns `false` if an immediate level-0 contradiction is detected.
    fn add_input_clause(&mut self, raw: &[Lit]) -> bool {
        let mut c = raw.to_vec();
        c.sort_unstable();
        c.dedup();

        // In sorted `Lit` order, `pos(v) = 2v` and `neg(v) = 2v + 1` are always adjacent.
        if c.windows(2).any(|w| w[0] == w[1].not()) {
            return true; // Tautology
        }

        match c.len() {
            0 => false,
            1 => {
                let unit = c[0];
                match eval_lit(&self.values, unit) {
                    Some(true) => true,
                    Some(false) => false,
                    None => {
                        self.enqueue(unit, None);
                        true
                    }
                }
            }
            _ => {
                let cid = self.clauses.len();
                let w0 = c[0].index();
                let w1 = c[1].index();
                self.clauses.push(c);
                self.watches[w0].push(cid);
                self.watches[w1].push(cid);
                true
            }
        }
    }

    #[inline]
    fn enqueue(&mut self, lit: Lit, reason: Option<usize>) {
        let v = lit.var().index();
        debug_assert!(self.values[v].is_none());
        self.values[v] = Some(!lit.is_neg());
        self.reason[v] = reason;
        self.level[v] = self.current_level();
        self.trail.push(lit);
    }

    /// Performs 2-watched-literal Boolean Constraint Propagation (BCP).
    /// Returns `Some(conflict_cid)` if a clause becomes completely falsified.
    fn propagate(&mut self) -> Option<usize> {
        while self.qhead < self.trail.len() {
            let p = self.trail[self.qhead];
            self.qhead += 1;
            self.stats.propagations += 1;

            let false_lit = p.not();
            let watch_idx = false_lit.index();
            let mut ws = std::mem::take(&mut self.watches[watch_idx]);
            let mut i = 0;
            let mut j = 0;
            let mut conflict = None;

            while i < ws.len() {
                let cid = ws[i];
                i += 1;

                let c = &mut self.clauses[cid];
                if c[0] == false_lit {
                    c.swap(0, 1);
                }
                debug_assert_eq!(c[1], false_lit);

                let first = c[0];
                if eval_lit(&self.values, first) == Some(true) {
                    ws[j] = cid;
                    j += 1;
                    continue;
                }

                let mut found = false;
                for k in 2..c.len() {
                    if eval_lit(&self.values, c[k]) != Some(false) {
                        c.swap(1, k);
                        let new_watch = c[1].index();
                        self.watches[new_watch].push(cid);
                        found = true;
                        break;
                    }
                }

                if found {
                    continue;
                }

                // Keep watching `false_lit`.
                ws[j] = cid;
                j += 1;

                if eval_lit(&self.values, first) == Some(false) {
                    // Conflict: preserve remaining watches intact.
                    while i < ws.len() {
                        ws[j] = ws[i];
                        j += 1;
                        i += 1;
                    }
                    conflict = Some(cid);
                    break;
                } else {
                    self.enqueue(first, Some(cid));
                }
            }

            ws.truncate(j);
            debug_assert!(self.watches[watch_idx].is_empty());
            self.watches[watch_idx] = ws;

            if conflict.is_some() {
                self.qhead = self.trail.len();
                return conflict;
            }
        }
        None
    }

    /// 1-UIP conflict analysis, learned clause insertion, non-chronological backtracking,
    /// and asserting-literal enqueueing.
    fn analyze_and_backtrack(&mut self, conflict_cid: usize) {
        let cur_level = self.current_level();
        debug_assert!(cur_level > 0);

        let mut learned: Vec<Lit> = Vec::new();
        learned.push(Lit(0)); // Placeholder for the 1-UIP asserting literal.
        let mut seen_vars: Vec<usize> = Vec::new();

        let mut path_c: usize = 0;
        let mut p: Option<Lit> = None;
        let mut confl_cid = Some(conflict_cid);
        let mut trail_idx = self.trail.len();

        loop {
            let cid = confl_cid.expect("non-decision literal on trail must have a reason clause");
            let start = if p.is_some() { 1 } else { 0 };
            let clause_len = self.clauses[cid].len();

            for k in start..clause_len {
                let q = self.clauses[cid][k];
                let v = q.var().index();
                let lvl = self.level[v];
                if !self.seen[v] && lvl > 0 {
                    self.seen[v] = true;
                    seen_vars.push(v);
                    self.bump_var_activity(v);
                    if lvl == cur_level {
                        path_c += 1;
                    } else {
                        learned.push(q);
                    }
                }
            }

            // Select the most recently assigned seen literal on the trail.
            let next_p = loop {
                trail_idx -= 1;
                let lit = self.trail[trail_idx];
                if self.seen[lit.var().index()] {
                    break lit;
                }
            };

            let next_v = next_p.var().index();
            self.seen[next_v] = false;
            path_c -= 1;

            if path_c == 0 {
                learned[0] = next_p.not();
                break;
            }

            p = Some(next_p);
            confl_cid = self.reason[next_v];
        }

        // Clear all remaining `seen` flags.
        for v in seen_vars {
            self.seen[v] = false;
        }

        // Determine backtrack level and place the second-highest-level literal at `learned[1]`.
        let bt_level = if learned.len() == 1 {
            0
        } else {
            let mut max_idx = 1;
            let mut max_lvl = self.level[learned[1].var().index()];
            for idx in 2..learned.len() {
                let lvl = self.level[learned[idx].var().index()];
                if lvl > max_lvl {
                    max_lvl = lvl;
                    max_idx = idx;
                }
            }
            learned.swap(1, max_idx);
            max_lvl
        };

        self.backtrack(bt_level);

        if learned.len() == 1 {
            self.enqueue(learned[0], None);
        } else {
            let cid = self.clauses.len();
            let w0 = learned[0].index();
            let w1 = learned[1].index();
            let asserting = learned[0];
            self.clauses.push(learned);
            self.watches[w0].push(cid);
            self.watches[w1].push(cid);
            self.enqueue(asserting, Some(cid));
        }
    }

    fn backtrack(&mut self, target_level: u32) {
        if self.current_level() <= target_level {
            return;
        }
        let limit = self.trail_lim[target_level as usize];
        while self.trail.len() > limit {
            let lit = self.trail.pop().expect("trail longer than limit");
            let v = lit.var().index();
            self.saved_phase[v] = !lit.is_neg();
            self.values[v] = None;
            self.reason[v] = None;
            self.level[v] = 0;
            self.order_heap.insert(v, &self.activity);
        }
        self.trail_lim.truncate(target_level as usize);
        self.qhead = self.trail.len();
    }

    fn pick_decision_var(&mut self) -> Option<usize> {
        while let Some(v) = self.order_heap.pop(&self.activity) {
            if self.values[v].is_none() {
                return Some(v);
            }
        }
        None
    }

    fn bump_var_activity(&mut self, v: usize) {
        self.activity[v] = self.activity[v].saturating_add(self.var_inc);
        if self.activity[v] >= ACTIVITY_RESCALE_LIMIT {
            self.rescale_activities();
        } else {
            self.order_heap.increase_key(v, &self.activity);
        }
    }

    fn decay_var_activity(&mut self) {
        let delta = (self.var_inc >> 4).max(1);
        self.var_inc = self.var_inc.saturating_add(delta);
        if self.var_inc >= VAR_INC_RESCALE_LIMIT {
            self.rescale_activities();
        }
    }

    fn rescale_activities(&mut self) {
        for a in &mut self.activity {
            *a >>= RESCALE_SHIFT;
        }
        self.var_inc = (self.var_inc >> RESCALE_SHIFT).max(1);
        self.order_heap.rebuild(&self.activity);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Encodes the Pigeonhole Principle PHP(pigeons, holes):
    /// `pigeons` pigeons placed into `holes` holes, at most one pigeon per hole.
    /// UNSAT whenever `pigeons > holes`.
    fn build_pigeonhole(pigeons: usize, holes: usize) -> CnfFormula {
        let mut f = CnfFormula::new();
        let mut vars = vec![vec![Var(0); holes]; pigeons];
        for row in &mut vars {
            for cell in row.iter_mut() {
                *cell = f.new_var();
            }
        }
        // Every pigeon must go into at least one hole.
        for row in &vars {
            f.add_clause(row.iter().map(|&v| Lit::pos(v)).collect());
        }
        // At most one pigeon per hole.
        for h in 0..holes {
            for p1 in 0..pigeons {
                for p2 in (p1 + 1)..pigeons {
                    f.add_clause(vec![Lit::neg(vars[p1][h]), Lit::neg(vars[p2][h])]);
                }
            }
        }
        f
    }

    #[test]
    fn lit_encoding_roundtrip() {
        for idx in [0u32, 1, 7, 1024] {
            let v = Var(idx);
            let p = Lit::pos(v);
            let n = Lit::neg(v);
            assert_eq!(p.0, idx * 2);
            assert_eq!(n.0, idx * 2 + 1);
            assert_eq!(p.var(), v);
            assert_eq!(n.var(), v);
            assert!(!p.is_neg());
            assert!(n.is_neg());
            assert_eq!(p.not(), n);
            assert_eq!(n.not(), p);
            assert_eq!(!p, n);
        }
    }

    #[test]
    fn trivial_sat_and_unsat_cases() {
        // Empty formula: SAT with empty model.
        let empty = CnfFormula::new();
        assert!(matches!(
            solve_cnf(&empty, SolverBudget::default()),
            SatResult::Sat { model, .. } if model.is_empty()
        ));

        // Formula containing an empty clause: immediate UNSAT.
        let mut with_empty = CnfFormula::new();
        with_empty.add_clause(vec![]);
        assert!(matches!(
            solve_cnf(&with_empty, SolverBudget::default()),
            SatResult::Unsat { .. }
        ));

        // Tautology-only formula with duplicate literals: SAT.
        let mut taut = CnfFormula::new();
        let v0 = taut.new_var();
        taut.add_clause(vec![Lit::pos(v0), Lit::pos(v0), Lit::neg(v0)]);
        match solve_cnf(&taut, SolverBudget::default()) {
            SatResult::Sat { model, .. } => {
                assert_eq!(model.len(), 1);
                assert!(verify_model(&taut, &model));
            }
            other => panic!("expected SAT, got {other:?}"),
        }

        // Contradictory unit clauses at level 0: UNSAT.
        let mut unit_unsat = CnfFormula::new();
        let x = unit_unsat.new_var();
        unit_unsat.add_clause(vec![Lit::pos(x)]);
        unit_unsat.add_clause(vec![Lit::neg(x)]);
        assert!(matches!(
            solve_cnf(&unit_unsat, SolverBudget::default()),
            SatResult::Unsat { .. }
        ));

        // 2-variable full truth-table contradiction: UNSAT via 1-UIP conflict.
        let mut full_unsat = CnfFormula::new();
        let a = full_unsat.new_var();
        let b = full_unsat.new_var();
        full_unsat.add_clause(vec![Lit::pos(a), Lit::pos(b)]);
        full_unsat.add_clause(vec![Lit::pos(a), Lit::neg(b)]);
        full_unsat.add_clause(vec![Lit::neg(a), Lit::pos(b)]);
        full_unsat.add_clause(vec![Lit::neg(a), Lit::neg(b)]);
        assert!(matches!(
            solve_cnf(&full_unsat, SolverBudget::default()),
            SatResult::Unsat { .. }
        ));
    }

    #[test]
    fn pigeonhole_php_4_3_unsat() {
        let php = build_pigeonhole(4, 3);
        let res = solve_cnf(&php, SolverBudget::default());
        match res {
            SatResult::Unsat { stats } => {
                assert_eq!(stats.num_vars, 12);
                assert_eq!(stats.num_clauses, 22);
                assert!(stats.conflicts > 0);
            }
            other => panic!("expected Unsat for PHP(4,3), got {other:?}"),
        }
    }

    #[test]
    fn pigeonhole_php_4_3_strict_budget_exhausted() {
        let php = build_pigeonhole(4, 3);
        let tight = SolverBudget {
            max_conflicts: 1,
            max_decisions: 1_000_000,
        };
        match solve_cnf(&php, tight) {
            SatResult::BudgetExhausted { stats } => {
                assert!(stats.conflicts <= 1);
            }
            other => {
                panic!("expected BudgetExhausted for PHP(4,3) with max_conflicts=1, got {other:?}")
            }
        }

        let tight_dec = SolverBudget {
            max_conflicts: 100_000,
            max_decisions: 1,
        };
        match solve_cnf(&php, tight_dec) {
            SatResult::BudgetExhausted { stats } => {
                assert!(stats.decisions <= 1);
            }
            other => {
                panic!("expected BudgetExhausted for PHP(4,3) with max_decisions=1, got {other:?}")
            }
        }
    }

    #[test]
    fn deterministic_3sat_and_repeatability() {
        // Construct a structured satisfiable 3-SAT formula with planted assignment
        // (even indices true, odd indices false) and verify deterministic repeatability.
        let n = 24usize;
        let planted: Vec<bool> = (0..n).map(|i| i % 2 == 0).collect();
        let mut f = CnfFormula::new();
        for _ in 0..n {
            f.new_var();
        }
        // Deterministically generate 3-clauses satisfied by `planted`.
        let mut state: u64 = 0x5EED_CAFE_1234_5678;
        let mut next_u64 = || {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            state
        };
        for _ in 0..110 {
            let mut clause = Vec::with_capacity(3);
            let mut satisfied_by_planted = false;
            for _ in 0..3 {
                let v = (next_u64() as usize) % n;
                let neg = (next_u64() & 1) == 1;
                let lit = if neg {
                    Lit::neg(Var(v as u32))
                } else {
                    Lit::pos(Var(v as u32))
                };
                let lit_val = if neg { !planted[v] } else { planted[v] };
                if lit_val {
                    satisfied_by_planted = true;
                }
                clause.push(lit);
            }
            if !satisfied_by_planted {
                // Flip the first literal so `planted` satisfies the clause.
                clause[0] = clause[0].not();
            }
            f.add_clause(clause);
        }

        let res1 = solve_cnf(&f, SolverBudget::default());
        let res2 = solve_cnf(&f, SolverBudget::default());
        assert_eq!(res1, res2, "CDCL must be 100% deterministic across runs");

        match res1 {
            SatResult::Sat { model, .. } => {
                assert_eq!(model.len(), n);
                assert!(verify_model(&f, &model));
            }
            other => panic!("expected SAT for planted 3-SAT, got {other:?}"),
        }
    }

    #[test]
    fn blocking_clause_enumeration_finds_all_models() {
        // Formula: (x0 || x1) && (!x0 || !x1 || x2)
        // Truth table over (x0, x1, x2):
        // Total 8 assignments:
        // - x0=0, x1=0 -> violates (x0 || x1) (2 excluded: 000, 001)
        // - x0=1, x1=1, x2=0 -> violates (!x0 || !x1 || x2) (1 excluded: 110)
        // Remaining valid models: 5.
        let mut f = CnfFormula::new();
        let x0 = f.new_var();
        let x1 = f.new_var();
        let x2 = f.new_var();
        f.add_clause(vec![Lit::pos(x0), Lit::pos(x1)]);
        f.add_clause(vec![Lit::neg(x0), Lit::neg(x1), Lit::pos(x2)]);

        let mut models = Vec::new();
        loop {
            match solve_cnf(&f, SolverBudget::default()) {
                SatResult::Sat { model, .. } => {
                    assert!(verify_model(&f, &model));
                    assert!(!models.contains(&model));
                    let block: Vec<Lit> = model
                        .iter()
                        .enumerate()
                        .map(|(i, &val)| {
                            let v = Var(i as u32);
                            if val { Lit::neg(v) } else { Lit::pos(v) }
                        })
                        .collect();
                    models.push(model);
                    f.add_clause(block);
                }
                SatResult::Unsat { .. } => break,
                SatResult::BudgetExhausted { .. } => panic!("unexpected budget exhaustion"),
            }
        }
        assert_eq!(models.len(), 5);
    }

    #[test]
    fn pigeonhole_php_5_4_unsat() {
        let php = build_pigeonhole(5, 4);
        match solve_cnf(&php, SolverBudget::default()) {
            SatResult::Unsat { stats } => {
                assert_eq!(stats.num_vars, 20);
                assert!(stats.conflicts > 0);
            }
            other => panic!("expected Unsat for PHP(5,4), got {other:?}"),
        }
    }

    fn build_n_queens(n: usize) -> CnfFormula {
        let mut f = CnfFormula::new();
        let mut vars = vec![vec![Var(0); n]; n];
        for row in &mut vars {
            for cell in row.iter_mut() {
                *cell = f.new_var();
            }
        }
        // At least one queen per row, at most one per row and column.
        for row in &vars {
            f.add_clause(row.iter().map(|&v| Lit::pos(v)).collect());
            for c1 in 0..n {
                for c2 in (c1 + 1)..n {
                    f.add_clause(vec![Lit::neg(row[c1]), Lit::neg(row[c2])]);
                }
            }
        }
        for c in 0..n {
            for r1 in 0..n {
                for r2 in (r1 + 1)..n {
                    f.add_clause(vec![Lit::neg(vars[r1][c]), Lit::neg(vars[r2][c])]);
                }
            }
        }
        // Diagonals.
        for r1 in 0..n {
            for c1 in 0..n {
                for r2 in (r1 + 1)..n {
                    let dr = r2 - r1;
                    if c1 + dr < n {
                        f.add_clause(vec![Lit::neg(vars[r1][c1]), Lit::neg(vars[r2][c1 + dr])]);
                    }
                    if c1 >= dr {
                        f.add_clause(vec![Lit::neg(vars[r1][c1]), Lit::neg(vars[r2][c1 - dr])]);
                    }
                }
            }
        }
        f
    }

    #[test]
    fn n_queens_sat_and_exact_enumeration() {
        // 8-Queens is SAT.
        let q8 = build_n_queens(8);
        match solve_cnf(&q8, SolverBudget::default()) {
            SatResult::Sat { model, .. } => {
                assert!(verify_model(&q8, &model));
                assert_eq!(model.iter().filter(|&&b| b).count(), 8);
            }
            other => panic!("expected SAT for 8-Queens, got {other:?}"),
        }

        // 5-Queens has exactly 10 distinct solutions.
        let mut q5 = build_n_queens(5);
        let mut count = 0usize;
        loop {
            match solve_cnf(&q5, SolverBudget::default()) {
                SatResult::Sat { model, .. } => {
                    assert!(verify_model(&q5, &model));
                    count += 1;
                    let block: Vec<Lit> = model
                        .iter()
                        .enumerate()
                        .filter_map(|(i, &b)| {
                            if b {
                                Some(Lit::neg(Var(i as u32)))
                            } else {
                                None
                            }
                        })
                        .collect();
                    q5.add_clause(block);
                }
                SatResult::Unsat { .. } => break,
                SatResult::BudgetExhausted { .. } => panic!("unexpected budget exhaustion"),
            }
        }
        assert_eq!(count, 10);
    }

    #[test]
    fn luby_sequence_values() {
        let got: Vec<u64> = (0..15).map(luby).collect();
        assert_eq!(got, vec![1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8]);
    }
}
