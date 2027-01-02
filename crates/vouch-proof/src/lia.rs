use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use vouch_kernel::{
    VarId, VclBinOp, VclContainerOp, VclPattern, VclProp, VclTerm, VclType, VclUnaryOp, VclValue,
};

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct AffineForm {
    pub coeffs: BTreeMap<Vec<u8>, BigInt>,
    pub constant: BigInt,
}

impl AffineForm {
    pub fn atom(key: Vec<u8>) -> Self {
        let mut coeffs = BTreeMap::new();
        coeffs.insert(key, BigInt::from(1));
        Self {
            coeffs,
            constant: BigInt::zero(),
        }
    }

    pub fn add_scaled(&mut self, other: &AffineForm, factor: &BigInt) {
        if factor.is_zero() {
            return;
        }
        self.constant += &other.constant * factor;
        for (k, v) in &other.coeffs {
            let delta = v * factor;
            if delta.is_zero() {
                continue;
            }
            let entry = self.coeffs.entry(k.clone()).or_insert_with(BigInt::zero);
            *entry += delta;
            if entry.is_zero() {
                self.coeffs.remove(k);
            }
        }
    }
}

#[derive(Debug, Clone)]
pub enum LinearConstraint {
    EqZero(AffineForm),
    GeZero(AffineForm),
}

/// Exact normalized rational number (`den > 0`, `gcd(|num|, den) == 1`).
#[derive(Debug, Clone, PartialEq, Eq)]
struct BigRat {
    num: BigInt,
    den: BigInt,
}

impl BigRat {
    fn zero() -> Self {
        Self {
            num: BigInt::zero(),
            den: BigInt::one(),
        }
    }

    fn from_int(n: BigInt) -> Self {
        Self {
            num: n,
            den: BigInt::one(),
        }
    }

    fn new(mut num: BigInt, mut den: BigInt) -> Self {
        assert!(!den.is_zero(), "division by zero in BigRat");
        if num.is_zero() {
            return Self::zero();
        }
        if den.is_negative() {
            num = -num;
            den = -den;
        }
        let g = bigint_gcd(num.abs(), den.clone());
        if !g.is_one() {
            num /= &g;
            den /= &g;
        }
        Self { num, den }
    }

    fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    fn is_negative(&self) -> bool {
        self.num.is_negative()
    }

    fn is_integer(&self) -> bool {
        self.den.is_one()
    }

    fn sub(&self, other: &Self) -> Self {
        Self::new(
            &self.num * &other.den - &other.num * &self.den,
            &self.den * &other.den,
        )
    }

    fn mul(&self, other: &Self) -> Self {
        Self::new(&self.num * &other.num, &self.den * &other.den)
    }

    fn div(&self, other: &Self) -> Self {
        Self::new(&self.num * &other.den, &self.den * &other.num)
    }

    fn cmp_rat(&self, other: &Self) -> std::cmp::Ordering {
        (&self.num * &other.den).cmp(&(&other.num * &self.den))
    }
}

fn bigint_gcd(mut a: BigInt, mut b: BigInt) -> BigInt {
    while !b.is_zero() {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a
}

/// Synthesize exact `BigInt` hypothesis weights accepted by `vouch_kernel::ProofStep::LinearArith`.
pub fn synthesize_lia_weights(
    goal: &VclProp,
    hyps: &BTreeMap<String, VclProp>,
    term_ty: &dyn Fn(&VclTerm) -> Option<VclType>,
) -> Result<Vec<(String, BigInt)>, String> {
    let mut eq_hyps: Vec<(String, AffineForm)> = Vec::new();
    let mut ge_hyps: Vec<(String, AffineForm)> = Vec::new();

    for (name, prop) in hyps {
        if let Some(c) = extract_linear_constraint(prop, term_ty) {
            match c {
                LinearConstraint::EqZero(f) => eq_hyps.push((name.clone(), f)),
                LinearConstraint::GeZero(f) => ge_hyps.push((name.clone(), f)),
            }
        }
    }

    let eq_forms: Vec<AffineForm> = eq_hyps.iter().map(|(_, f)| f.clone()).collect();

    if let Some(goal_c) = extract_linear_constraint(goal, term_ty) {
        match goal_c {
            LinearConstraint::EqZero(g) => {
                if let Some(ws) = solve_eq_system(&eq_forms, &g, true) {
                    let out = collect_nonzero_eq(&eq_hyps, &ws);
                    if verify_solution(
                        Some(&LinearConstraint::EqZero(g.clone())),
                        &out,
                        hyps,
                        term_ty,
                    ) {
                        return Ok(out);
                    }
                }
            }
            LinearConstraint::GeZero(g) => {
                // 1. Pure equality combination (u = 0)
                if let Some(ws) = solve_eq_system(&eq_forms, &g, false) {
                    let out = collect_nonzero_eq(&eq_hyps, &ws);
                    if verify_solution(
                        Some(&LinearConstraint::GeZero(g.clone())),
                        &out,
                        hyps,
                        term_ty,
                    ) {
                        return Ok(out);
                    }
                }

                // 2. Single inequality with small positive weight (1 or 2) + equalities
                for (j, (iname, iform)) in ge_hyps.iter().enumerate() {
                    let _ = j;
                    for u_val in [1i64, 2i64] {
                        let mut rem = g.clone();
                        rem.add_scaled(iform, &BigInt::from(-u_val));
                        if let Some(ws) = solve_eq_system(&eq_forms, &rem, false) {
                            let mut out = collect_nonzero_eq(&eq_hyps, &ws);
                            out.push((iname.clone(), BigInt::from(u_val)));
                            out.sort_by(|a, b| a.0.cmp(&b.0));
                            if verify_solution(
                                Some(&LinearConstraint::GeZero(g.clone())),
                                &out,
                                hyps,
                                term_ty,
                            ) {
                                return Ok(out);
                            }
                        }
                    }
                }

                // 3. Pairs of inequalities (weight 1 each) + equalities
                for j in 0..ge_hyps.len() {
                    for k in (j + 1)..ge_hyps.len() {
                        let mut rem = g.clone();
                        rem.add_scaled(&ge_hyps[j].1, &BigInt::from(-1));
                        rem.add_scaled(&ge_hyps[k].1, &BigInt::from(-1));
                        if let Some(ws) = solve_eq_system(&eq_forms, &rem, false) {
                            let mut out = collect_nonzero_eq(&eq_hyps, &ws);
                            out.push((ge_hyps[j].0.clone(), BigInt::from(1)));
                            out.push((ge_hyps[k].0.clone(), BigInt::from(1)));
                            out.sort_by(|a, b| a.0.cmp(&b.0));
                            if verify_solution(
                                Some(&LinearConstraint::GeZero(g.clone())),
                                &out,
                                hyps,
                                term_ty,
                            ) {
                                return Ok(out);
                            }
                        }
                    }
                }

                // 4. General exact rational simplex fallback for arbitrary nonnegative cone combinations
                if let Some(out) = solve_cone_simplex(&eq_hyps, &ge_hyps, &g)
                    && verify_solution(
                        Some(&LinearConstraint::GeZero(g.clone())),
                        &out,
                        hyps,
                        term_ty,
                    )
                {
                    return Ok(out);
                }
            }
        }
    }

    // 5. Farkas contradiction: derive `0 >= 1` (i.e. `comb.atoms == 0, comb.const <= -1`)
    //    or equality contradiction (`comb.atoms == 0, comb.const != 0`).
    let neg_one = AffineForm {
        coeffs: BTreeMap::new(),
        constant: BigInt::from(-1),
    };
    if let Some(ws) = solve_eq_system(&eq_forms, &neg_one, true) {
        let out = collect_nonzero_eq(&eq_hyps, &ws);
        if verify_solution(None, &out, hyps, term_ty) {
            return Ok(out);
        }
    }
    for (iname, iform) in &ge_hyps {
        let mut rem = neg_one.clone();
        rem.add_scaled(iform, &BigInt::from(-1));
        if let Some(ws) = solve_eq_system(&eq_forms, &rem, false) {
            let mut out = collect_nonzero_eq(&eq_hyps, &ws);
            out.push((iname.clone(), BigInt::from(1)));
            out.sort_by(|a, b| a.0.cmp(&b.0));
            if verify_solution(None, &out, hyps, term_ty) {
                return Ok(out);
            }
        }
    }
    for j in 0..ge_hyps.len() {
        for k in (j + 1)..ge_hyps.len() {
            let mut rem = neg_one.clone();
            rem.add_scaled(&ge_hyps[j].1, &BigInt::from(-1));
            rem.add_scaled(&ge_hyps[k].1, &BigInt::from(-1));
            if let Some(ws) = solve_eq_system(&eq_forms, &rem, false) {
                let mut out = collect_nonzero_eq(&eq_hyps, &ws);
                out.push((ge_hyps[j].0.clone(), BigInt::from(1)));
                out.push((ge_hyps[k].0.clone(), BigInt::from(1)));
                out.sort_by(|a, b| a.0.cmp(&b.0));
                if verify_solution(None, &out, hyps, term_ty) {
                    return Ok(out);
                }
            }
        }
    }
    if let Some(out) = solve_cone_simplex(&eq_hyps, &ge_hyps, &neg_one)
        && verify_solution(None, &out, hyps, term_ty)
    {
        return Ok(out);
    }

    Err("lia could not synthesize valid integer weights to discharge the goal from linear hypotheses in context".to_string())
}

fn collect_nonzero_eq(eq_hyps: &[(String, AffineForm)], ws: &[BigInt]) -> Vec<(String, BigInt)> {
    let mut out = Vec::new();
    for ((name, _), w) in eq_hyps.iter().zip(ws) {
        if !w.is_zero() {
            out.push((name.clone(), w.clone()));
        }
    }
    out
}

/// Mirror `vouch-kernel`'s exact `verify_linear_arith` check locally before emitting.
fn verify_solution(
    goal_c: Option<&LinearConstraint>,
    weighted_hyps: &[(String, BigInt)],
    hyps: &BTreeMap<String, VclProp>,
    term_ty: &dyn Fn(&VclTerm) -> Option<VclType>,
) -> bool {
    let mut comb = AffineForm::default();
    let mut all_eq = true;
    for (hname, w) in weighted_hyps {
        let Some(prop) = hyps.get(hname) else {
            return false;
        };
        let Some(c) = extract_linear_constraint(prop, term_ty) else {
            return false;
        };
        match c {
            LinearConstraint::EqZero(f) => comb.add_scaled(&f, w),
            LinearConstraint::GeZero(f) => {
                if w.is_negative() {
                    return false;
                }
                all_eq = false;
                comb.add_scaled(&f, w);
            }
        }
    }

    if comb.coeffs.is_empty()
        && (comb.constant.is_negative() || (all_eq && !comb.constant.is_zero()))
    {
        return true;
    }

    let Some(gc) = goal_c else {
        return false;
    };
    match gc {
        LinearConstraint::EqZero(g) => {
            if !all_eq {
                return false;
            }
            let mut diff = g.clone();
            diff.add_scaled(&comb, &BigInt::from(-1));
            diff.coeffs.is_empty() && diff.constant.is_zero()
        }
        LinearConstraint::GeZero(g) => {
            let mut diff = g.clone();
            diff.add_scaled(&comb, &BigInt::from(-1));
            diff.coeffs.is_empty() && !diff.constant.is_negative()
        }
    }
}

/// Solve `sum_i w_i * cols[i] == target` (on atoms, plus constant if `match_const`) over Q,
/// returning an integer solution `w_i in Z` if one is found.
fn solve_eq_system(
    cols: &[AffineForm],
    target: &AffineForm,
    match_const: bool,
) -> Option<Vec<BigInt>> {
    let mut atoms = BTreeSet::new();
    for k in target.coeffs.keys() {
        atoms.insert(k.clone());
    }
    for c in cols {
        for k in c.coeffs.keys() {
            atoms.insert(k.clone());
        }
    }
    let atom_list: Vec<Vec<u8>> = atoms.into_iter().collect();
    let num_cols = cols.len();
    let num_rows = atom_list.len() + usize::from(match_const);

    if num_rows == 0 {
        return Some(vec![BigInt::zero(); num_cols]);
    }

    // Augmented matrix `[A | b]`
    let mut mat: Vec<Vec<BigRat>> = Vec::with_capacity(num_rows);
    for atom in &atom_list {
        let mut row = Vec::with_capacity(num_cols + 1);
        for c in cols {
            let v = c.coeffs.get(atom).cloned().unwrap_or_else(BigInt::zero);
            row.push(BigRat::from_int(v));
        }
        let rhs = target
            .coeffs
            .get(atom)
            .cloned()
            .unwrap_or_else(BigInt::zero);
        row.push(BigRat::from_int(rhs));
        mat.push(row);
    }
    if match_const {
        let mut row = Vec::with_capacity(num_cols + 1);
        for c in cols {
            row.push(BigRat::from_int(c.constant.clone()));
        }
        row.push(BigRat::from_int(target.constant.clone()));
        mat.push(row);
    }

    // Gauss-Jordan RREF
    let mut pivot_cols: Vec<(usize, usize)> = Vec::new();
    let mut r = 0usize;
    for col in 0..num_cols {
        if r >= num_rows {
            break;
        }
        let mut piv = None;
        for (i, row) in mat.iter().enumerate().skip(r) {
            if !row[col].is_zero() {
                piv = Some(i);
                break;
            }
        }
        let Some(piv_row) = piv else { continue };
        mat.swap(r, piv_row);

        let scale = mat[r][col].clone();
        for cell in &mut mat[r][col..=num_cols] {
            *cell = cell.div(&scale);
        }

        let piv_slice = mat[r].clone();
        for (i, row) in mat.iter_mut().enumerate() {
            if i == r || row[col].is_zero() {
                continue;
            }
            let factor = row[col].clone();
            for c_idx in col..=num_cols {
                let prod = factor.mul(&piv_slice[c_idx]);
                row[c_idx] = row[c_idx].sub(&prod);
            }
        }

        pivot_cols.push((r, col));
        r += 1;
    }

    // Check consistency on remaining zero rows
    for row in &mat[r..] {
        if !row[num_cols].is_zero() {
            return None;
        }
    }

    // Particular solution with free vars = 0
    let mut sol = vec![BigRat::zero(); num_cols];
    for &(row_idx, col_idx) in &pivot_cols {
        sol[col_idx] = mat[row_idx][num_cols].clone();
    }

    // Check if integral; if not matching const, check constant inequality too
    let mut int_sol = Vec::with_capacity(num_cols);
    for v in &sol {
        if !v.is_integer() {
            return None;
        }
        int_sol.push(v.num.clone());
    }

    if !match_const {
        let mut comb_const = BigInt::zero();
        for (c, w) in cols.iter().zip(&int_sol) {
            comb_const += &c.constant * w;
        }
        if comb_const > target.constant {
            return None;
        }
    }

    Some(int_sol)
}

/// Phase-I exact rational simplex (Bland's rule) for finding nonnegative weights
/// `w_i = w_i^+ - w_i^-`, `u_j >= 0`, `s >= 0` satisfying:
///   `sum (w_i^+ - w_i^-) E_i[a] + sum u_j I_j[a] = target[a]`
///   `sum (w_i^+ - w_i^-) E_i[c] + sum u_j I_j[c] + s = target[c]`
fn solve_cone_simplex(
    eq_hyps: &[(String, AffineForm)],
    ge_hyps: &[(String, AffineForm)],
    target: &AffineForm,
) -> Option<Vec<(String, BigInt)>> {
    let mut atoms = BTreeSet::new();
    for k in target.coeffs.keys() {
        atoms.insert(k.clone());
    }
    for (_, f) in eq_hyps.iter().chain(ge_hyps.iter()) {
        for k in f.coeffs.keys() {
            atoms.insert(k.clone());
        }
    }
    let atom_list: Vec<Vec<u8>> = atoms.into_iter().collect();
    let m = atom_list.len() + 1; // atoms + constant row
    let n_eq = eq_hyps.len();
    let n_ge = ge_hyps.len();
    let n_orig = 2 * n_eq + n_ge + 1; // w_i^+, w_i^-, u_j, s_const
    let n_total = n_orig + m; // + m artificial vars

    // Build tableau: m constraint rows + 1 Phase-I objective row (`min sum artificial`)
    // Row entries: `0..n_total` coeffs, `n_total` = RHS (made >= 0 by flipping row sign if needed)
    let mut tab = vec![vec![BigRat::zero(); n_total + 1]; m + 1];
    let mut basis = vec![0usize; m];

    for (row_idx, atom) in atom_list.iter().enumerate() {
        let mut rhs = target
            .coeffs
            .get(atom)
            .cloned()
            .unwrap_or_else(BigInt::zero);
        let flip = rhs.is_negative();
        if flip {
            rhs = -rhs;
        }
        let sign = if flip {
            BigInt::from(-1)
        } else {
            BigInt::from(1)
        };

        for (i, (_, f)) in eq_hyps.iter().enumerate() {
            let v = f.coeffs.get(atom).cloned().unwrap_or_else(BigInt::zero) * &sign;
            tab[row_idx][2 * i] = BigRat::from_int(v.clone());
            tab[row_idx][2 * i + 1] = BigRat::from_int(-v);
        }
        for (j, (_, f)) in ge_hyps.iter().enumerate() {
            let v = f.coeffs.get(atom).cloned().unwrap_or_else(BigInt::zero) * &sign;
            tab[row_idx][2 * n_eq + j] = BigRat::from_int(v);
        }
        // s_const has 0 in atom rows
        tab[row_idx][n_orig + row_idx] = BigRat::from_int(BigInt::one());
        tab[row_idx][n_total] = BigRat::from_int(rhs);
        basis[row_idx] = n_orig + row_idx;
    }

    // Constant row: `sum E_i[c] w_i + sum I_j[c] u_j + s_const = target[c]`
    {
        let row_idx = m - 1;
        let mut rhs = target.constant.clone();
        let flip = rhs.is_negative();
        if flip {
            rhs = -rhs;
        }
        let sign = if flip {
            BigInt::from(-1)
        } else {
            BigInt::from(1)
        };

        for (i, (_, f)) in eq_hyps.iter().enumerate() {
            let v = &f.constant * &sign;
            tab[row_idx][2 * i] = BigRat::from_int(v.clone());
            tab[row_idx][2 * i + 1] = BigRat::from_int(-v);
        }
        for (j, (_, f)) in ge_hyps.iter().enumerate() {
            let v = &f.constant * &sign;
            tab[row_idx][2 * n_eq + j] = BigRat::from_int(v);
        }
        tab[row_idx][2 * n_eq + n_ge] = BigRat::from_int(sign);
        tab[row_idx][n_orig + row_idx] = BigRat::from_int(BigInt::one());
        tab[row_idx][n_total] = BigRat::from_int(rhs);
        basis[row_idx] = n_orig + row_idx;
    }

    // Initialize Phase-I objective row: minimize `sum_{r=0..m} a_r`,
    // i.e. reduced cost = `c_j - sum_{r} tab[r][j]` where `c_j = 1` for artificials, `0` otherwise.
    // After eliminating basic artificials: `tab[m][j] = -sum_r tab[r][j]` for `j < n_orig`, `0` for artificials,
    // `tab[m][n_total] = -sum_r tab[r][n_total]`.
    for col in 0..n_orig {
        let mut s = BigRat::zero();
        for row in tab.iter().take(m) {
            s = s.sub(&row[col]);
        }
        tab[m][col] = s;
    }
    {
        let mut s = BigRat::zero();
        for row in tab.iter().take(m) {
            s = s.sub(&row[n_total]);
        }
        tab[m][n_total] = s;
    }

    // Bland's rule simplex iterations (bounded)
    for _iter in 0..256 {
        // Entering column: smallest index with negative reduced cost
        let entering = (0..n_total).find(|&c| tab[m][c].is_negative());
        let Some(enter_col) = entering else {
            break;
        };

        // Leaving row: minimum ratio `rhs / a_{r, enter_col}` for `a_{r, enter_col} > 0`
        let mut leaving: Option<(usize, BigRat)> = None;
        for (r_idx, row) in tab.iter().enumerate().take(m) {
            if !row[enter_col].is_zero() && !row[enter_col].is_negative() {
                let ratio = row[n_total].div(&row[enter_col]);
                let take = match &leaving {
                    None => true,
                    Some((best_r, best_ratio)) => match ratio.cmp_rat(best_ratio) {
                        std::cmp::Ordering::Less => true,
                        std::cmp::Ordering::Equal => basis[r_idx] < basis[*best_r],
                        std::cmp::Ordering::Greater => false,
                    },
                };
                if take {
                    leaving = Some((r_idx, ratio));
                }
            }
        }
        let (leave_row, _) = leaving?;

        // Pivot on `(leave_row, enter_col)`
        let piv = tab[leave_row][enter_col].clone();
        for cell in &mut tab[leave_row] {
            *cell = cell.div(&piv);
        }
        let piv_row = tab[leave_row].clone();
        for (r_idx, row) in tab.iter_mut().enumerate() {
            if r_idx == leave_row || row[enter_col].is_zero() {
                continue;
            }
            let factor = row[enter_col].clone();
            for (cell, piv_cell) in row.iter_mut().zip(&piv_row) {
                let prod = factor.mul(piv_cell);
                *cell = cell.sub(&prod);
            }
        }
        basis[leave_row] = enter_col;
    }

    // Feasibility requires Phase-I objective == 0
    if !tab[m][n_total].is_zero() {
        return None;
    }

    let mut vals = vec![BigRat::zero(); n_total];
    for (r_idx, &col_idx) in basis.iter().enumerate() {
        vals[col_idx] = tab[r_idx][n_total].clone();
    }

    let mut out = Vec::new();
    for (i, (name, _)) in eq_hyps.iter().enumerate() {
        let w = vals[2 * i].sub(&vals[2 * i + 1]);
        if !w.is_integer() {
            return None;
        }
        if !w.is_zero() {
            out.push((name.clone(), w.num));
        }
    }
    for (j, (name, _)) in ge_hyps.iter().enumerate() {
        let u = &vals[2 * n_eq + j];
        if !u.is_integer() || u.is_negative() {
            return None;
        }
        if !u.is_zero() {
            out.push((name.clone(), u.num.clone()));
        }
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    Some(out)
}

// -----------------------------------------------------------------------------
// Constraint & Affine Extraction (exact mirror of vouch-kernel::proof)
// -----------------------------------------------------------------------------

pub fn unwrap_bool_prop(prop: &VclProp) -> Option<(VclTerm, bool)> {
    let (mut term, mut truth) = match prop {
        VclProp::BoolTrue(t) => (t.clone(), true),
        VclProp::Eq(
            t,
            VclTerm::Lit {
                value: VclValue::Bool(b),
                ..
            },
        ) => (t.clone(), *b),
        VclProp::Eq(
            VclTerm::Lit {
                value: VclValue::Bool(b),
                ..
            },
            t,
        ) => (t.clone(), *b),
        VclProp::Not(inner) => {
            let (t, b) = unwrap_bool_prop(inner)?;
            (t, !b)
        }
        _ => return None,
    };

    while let VclTerm::Unary {
        op: VclUnaryOp::Not,
        expr,
        ..
    } = term
    {
        term = *expr;
        truth = !truth;
    }

    Some((term, truth))
}

pub fn extract_linear_constraint(
    prop: &VclProp,
    term_ty: &dyn Fn(&VclTerm) -> Option<VclType>,
) -> Option<LinearConstraint> {
    if let VclProp::Eq(lhs, rhs) = prop
        && term_ty(lhs) == Some(VclType::Int)
        && term_ty(rhs) == Some(VclType::Int)
    {
        let mut form = affine_of_int_term(lhs);
        let rhs_form = affine_of_int_term(rhs);
        form.add_scaled(&rhs_form, &BigInt::from(-1));
        return Some(LinearConstraint::EqZero(form));
    }

    let (inner_term, truth_val) = unwrap_bool_prop(prop)?;
    let VclTerm::Binary { op, lhs, rhs, .. } = inner_term else {
        return None;
    };
    if term_ty(&lhs) != Some(VclType::Int) || term_ty(&rhs) != Some(VclType::Int) {
        return None;
    }

    let a = affine_of_int_term(&lhs);
    let b = affine_of_int_term(&rhs);

    match (op, truth_val) {
        (VclBinOp::Eq, true) | (VclBinOp::Ne, false) => {
            let mut f = a;
            f.add_scaled(&b, &BigInt::from(-1));
            Some(LinearConstraint::EqZero(f))
        }
        (VclBinOp::Ge, true) | (VclBinOp::Lt, false) => {
            let mut f = a;
            f.add_scaled(&b, &BigInt::from(-1));
            Some(LinearConstraint::GeZero(f))
        }
        (VclBinOp::Gt, true) | (VclBinOp::Le, false) => {
            let mut f = a;
            f.add_scaled(&b, &BigInt::from(-1));
            f.constant -= BigInt::from(1);
            Some(LinearConstraint::GeZero(f))
        }
        (VclBinOp::Le, true) | (VclBinOp::Gt, false) => {
            let mut f = b;
            f.add_scaled(&a, &BigInt::from(-1));
            Some(LinearConstraint::GeZero(f))
        }
        (VclBinOp::Lt, true) | (VclBinOp::Ge, false) => {
            let mut f = b;
            f.add_scaled(&a, &BigInt::from(-1));
            f.constant -= BigInt::from(1);
            Some(LinearConstraint::GeZero(f))
        }
        _ => None,
    }
}

fn affine_of_int_term(term: &VclTerm) -> AffineForm {
    match term {
        VclTerm::Lit {
            value: VclValue::Int(n),
            ..
        } => AffineForm {
            coeffs: BTreeMap::new(),
            constant: n.clone(),
        },
        VclTerm::Unary {
            op: VclUnaryOp::Neg,
            expr,
            ..
        } => {
            let inner = affine_of_int_term(expr);
            let mut out = AffineForm::default();
            out.add_scaled(&inner, &BigInt::from(-1));
            out
        }
        VclTerm::Binary {
            op: VclBinOp::Add,
            lhs,
            rhs,
            ..
        } => {
            let mut out = affine_of_int_term(lhs);
            let r = affine_of_int_term(rhs);
            out.add_scaled(&r, &BigInt::from(1));
            out
        }
        VclTerm::Binary {
            op: VclBinOp::Sub,
            lhs,
            rhs,
            ..
        } => {
            let mut out = affine_of_int_term(lhs);
            let r = affine_of_int_term(rhs);
            out.add_scaled(&r, &BigInt::from(-1));
            out
        }
        VclTerm::Binary {
            op: VclBinOp::Mul,
            lhs,
            rhs,
            ..
        } => {
            let al = affine_of_int_term(lhs);
            let ar = affine_of_int_term(rhs);
            if al.coeffs.is_empty() {
                let mut out = AffineForm::default();
                out.add_scaled(&ar, &al.constant);
                out
            } else if ar.coeffs.is_empty() {
                let mut out = AffineForm::default();
                out.add_scaled(&al, &ar.constant);
                out
            } else {
                AffineForm::atom(canonical_term_key(term))
            }
        }
        other => AffineForm::atom(canonical_term_key(other)),
    }
}

/// Origin-free, alpha-canonical binary encoding of a `VclTerm` (matching `vouch-kernel`).
pub fn canonical_term_key(term: &VclTerm) -> Vec<u8> {
    let mut out = Vec::new();
    let mut next_idx = 0u32;
    encode_term_canon(term, &BTreeMap::new(), &mut next_idx, &mut out);
    out
}

fn push_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn push_usize(out: &mut Vec<u8>, v: usize) {
    out.extend_from_slice(&(v as u64).to_le_bytes());
}

fn push_bytes(out: &mut Vec<u8>, bytes: &[u8]) {
    push_usize(out, bytes.len());
    out.extend_from_slice(bytes);
}

fn encode_type_canon(ty: &VclType, out: &mut Vec<u8>) {
    match ty {
        VclType::Unit => out.push(0),
        VclType::Bool => out.push(1),
        VclType::Int => out.push(2),
        VclType::U64 => out.push(3),
        VclType::Tuple(ts) => {
            out.push(4);
            push_usize(out, ts.len());
            for t in ts {
                encode_type_canon(t, out);
            }
        }
        VclType::Option(t) => {
            out.push(5);
            encode_type_canon(t, out);
        }
        VclType::List(t) => {
            out.push(6);
            encode_type_canon(t, out);
        }
        VclType::Map(k, v) => {
            out.push(7);
            encode_type_canon(k, out);
            encode_type_canon(v, out);
        }
        VclType::Struct(id) => {
            out.push(8);
            push_u32(out, id.0);
        }
        VclType::Enum(id) => {
            out.push(9);
            push_u32(out, id.0);
        }
        VclType::Step { ret_ty, state_ty } => {
            out.push(10);
            encode_type_canon(ret_ty, out);
            encode_type_canon(state_ty, out);
        }
        VclType::Checked { inner, pred } => {
            out.push(11);
            encode_type_canon(inner, out);
            push_u32(out, pred.0);
        }
        VclType::I64 => out.push(12),
        VclType::U32 => out.push(13),
        VclType::U8 => out.push(14),
        VclType::Bytes => out.push(15),
    }
}

fn encode_value_canon(val: &VclValue, out: &mut Vec<u8>) {
    match val {
        VclValue::Unit => out.push(0),
        VclValue::Bool(b) => {
            out.push(1);
            out.push(u8::from(*b));
        }
        VclValue::Int(n) => {
            out.push(2);
            push_bytes(out, n.to_string().as_bytes());
        }
        VclValue::U64(u) => {
            out.push(3);
            out.extend_from_slice(&u.to_le_bytes());
        }
        VclValue::Tuple(vs) => {
            out.push(4);
            push_usize(out, vs.len());
            for v in vs {
                encode_value_canon(v, out);
            }
        }
        VclValue::Option { elem_ty, value } => {
            out.push(5);
            encode_type_canon(elem_ty, out);
            match value {
                None => out.push(0),
                Some(v) => {
                    out.push(1);
                    encode_value_canon(v, out);
                }
            }
        }
        VclValue::List { elem_ty, items } => {
            out.push(6);
            encode_type_canon(elem_ty, out);
            push_usize(out, items.len());
            for item in items {
                encode_value_canon(item, out);
            }
        }
        VclValue::Map {
            key_ty,
            val_ty,
            entries,
        } => {
            out.push(7);
            encode_type_canon(key_ty, out);
            encode_type_canon(val_ty, out);
            push_usize(out, entries.len());
            for (k, v) in entries {
                encode_value_canon(k, out);
                encode_value_canon(v, out);
            }
        }
        VclValue::Struct { id, fields } => {
            out.push(8);
            push_u32(out, id.0);
            push_usize(out, fields.len());
            for f in fields {
                encode_value_canon(f, out);
            }
        }
        VclValue::Enum {
            id,
            variant_idx,
            payload,
        } => {
            out.push(9);
            push_u32(out, id.0);
            push_usize(out, *variant_idx);
            match payload {
                None => out.push(0),
                Some(v) => {
                    out.push(1);
                    encode_value_canon(v, out);
                }
            }
        }
        VclValue::Step {
            ret_ty,
            state_ty,
            is_return,
            payload,
        } => {
            out.push(10);
            encode_type_canon(ret_ty, out);
            encode_type_canon(state_ty, out);
            out.push(u8::from(*is_return));
            encode_value_canon(payload, out);
        }
        VclValue::Checked {
            inner_ty,
            pred,
            value,
        } => {
            out.push(11);
            encode_type_canon(inner_ty, out);
            push_u32(out, pred.0);
            encode_value_canon(value, out);
        }
        VclValue::I64(i) => {
            out.push(12);
            out.extend_from_slice(&i.to_le_bytes());
        }
        VclValue::U32(u) => {
            out.push(13);
            out.extend_from_slice(&u.to_le_bytes());
        }
        VclValue::U8(u) => {
            out.push(14);
            out.push(*u);
        }
        VclValue::Bytes(bs) => {
            out.push(15);
            push_bytes(out, bs);
        }
    }
}

fn encode_pattern_canon(
    pat: &VclPattern,
    bound: &mut BTreeMap<VarId, u32>,
    next_idx: &mut u32,
    out: &mut Vec<u8>,
) {
    match pat {
        VclPattern::Wildcard => out.push(0),
        VclPattern::Bind(vid) => {
            out.push(1);
            let idx = *next_idx;
            *next_idx += 1;
            bound.insert(*vid, idx);
            push_u32(out, idx);
        }
        VclPattern::Lit(v) => {
            out.push(2);
            encode_value_canon(v, out);
        }
        VclPattern::Tuple(ps) => {
            out.push(3);
            push_usize(out, ps.len());
            for p in ps {
                encode_pattern_canon(p, bound, next_idx, out);
            }
        }
        VclPattern::OptionSome(p) => {
            out.push(4);
            encode_pattern_canon(p, bound, next_idx, out);
        }
        VclPattern::OptionNone => out.push(5),
        VclPattern::EnumVariant {
            enum_id,
            variant_idx,
            payload,
        } => {
            out.push(6);
            push_u32(out, enum_id.0);
            push_usize(out, *variant_idx);
            match payload {
                None => out.push(0),
                Some(p) => {
                    out.push(1);
                    encode_pattern_canon(p, bound, next_idx, out);
                }
            }
        }
        VclPattern::StepContinue(p) => {
            out.push(7);
            encode_pattern_canon(p, bound, next_idx, out);
        }
        VclPattern::StepReturn(p) => {
            out.push(8);
            encode_pattern_canon(p, bound, next_idx, out);
        }
    }
}

fn encode_term_canon(
    term: &VclTerm,
    bound: &BTreeMap<VarId, u32>,
    next_idx: &mut u32,
    out: &mut Vec<u8>,
) {
    match term {
        VclTerm::Lit { value, .. } => {
            out.push(0);
            encode_value_canon(value, out);
        }
        VclTerm::Var { id, .. } => {
            if let Some(idx) = bound.get(id) {
                out.push(1);
                push_u32(out, *idx);
            } else {
                out.push(2);
                push_u32(out, id.0);
            }
        }
        VclTerm::Let {
            var, ty, val, body, ..
        } => {
            out.push(3);
            encode_type_canon(ty, out);
            encode_term_canon(val, bound, next_idx, out);
            let mut inner = bound.clone();
            let idx = *next_idx;
            *next_idx += 1;
            inner.insert(*var, idx);
            encode_term_canon(body, &inner, next_idx, out);
        }
        VclTerm::Unary { op, expr, .. } => {
            out.push(4);
            out.push(match op {
                VclUnaryOp::Neg => 0,
                VclUnaryOp::Not => 1,
            });
            encode_term_canon(expr, bound, next_idx, out);
        }
        VclTerm::Binary { op, lhs, rhs, .. } => {
            out.push(5);
            out.push(*op as u8);
            encode_term_canon(lhs, bound, next_idx, out);
            encode_term_canon(rhs, bound, next_idx, out);
        }
        VclTerm::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            out.push(6);
            encode_term_canon(cond, bound, next_idx, out);
            encode_term_canon(then_branch, bound, next_idx, out);
            encode_term_canon(else_branch, bound, next_idx, out);
        }
        VclTerm::Call { callee, args, .. } => {
            out.push(7);
            push_u32(out, callee.0);
            push_usize(out, args.len());
            for a in args {
                encode_term_canon(a, bound, next_idx, out);
            }
        }
        VclTerm::TupleLit { items, .. } => {
            out.push(8);
            push_usize(out, items.len());
            for i in items {
                encode_term_canon(i, bound, next_idx, out);
            }
        }
        VclTerm::TupleProj { tuple, index, .. } => {
            out.push(9);
            push_usize(out, *index);
            encode_term_canon(tuple, bound, next_idx, out);
        }
        VclTerm::SomeLit { elem_ty, value, .. } => {
            out.push(10);
            encode_type_canon(elem_ty, out);
            encode_term_canon(value, bound, next_idx, out);
        }
        VclTerm::NoneLit { elem_ty, .. } => {
            out.push(11);
            encode_type_canon(elem_ty, out);
        }
        VclTerm::ListLit { elem_ty, items, .. } => {
            out.push(12);
            encode_type_canon(elem_ty, out);
            push_usize(out, items.len());
            for i in items {
                encode_term_canon(i, bound, next_idx, out);
            }
        }
        VclTerm::ListCons { head, tail, .. } => {
            out.push(13);
            encode_term_canon(head, bound, next_idx, out);
            encode_term_canon(tail, bound, next_idx, out);
        }
        VclTerm::MapLit {
            key_ty,
            val_ty,
            entries,
            ..
        } => {
            out.push(14);
            encode_type_canon(key_ty, out);
            encode_type_canon(val_ty, out);
            push_usize(out, entries.len());
            for (k, v) in entries {
                encode_term_canon(k, bound, next_idx, out);
                encode_term_canon(v, bound, next_idx, out);
            }
        }
        VclTerm::StructLit { id, fields, .. } => {
            out.push(15);
            push_u32(out, id.0);
            push_usize(out, fields.len());
            for f in fields {
                encode_term_canon(f, bound, next_idx, out);
            }
        }
        VclTerm::FieldProj {
            base, field_idx, ..
        } => {
            out.push(16);
            push_usize(out, *field_idx);
            encode_term_canon(base, bound, next_idx, out);
        }
        VclTerm::EnumLit {
            id,
            variant_idx,
            payload,
            ..
        } => {
            out.push(17);
            push_u32(out, id.0);
            push_usize(out, *variant_idx);
            match payload {
                None => out.push(0),
                Some(p) => {
                    out.push(1);
                    encode_term_canon(p, bound, next_idx, out);
                }
            }
        }
        VclTerm::StepContinue {
            ret_ty,
            state_ty,
            state,
            ..
        } => {
            out.push(18);
            encode_type_canon(ret_ty, out);
            encode_type_canon(state_ty, out);
            encode_term_canon(state, bound, next_idx, out);
        }
        VclTerm::StepReturn {
            ret_ty,
            state_ty,
            value,
            ..
        } => {
            out.push(19);
            encode_type_canon(ret_ty, out);
            encode_type_canon(state_ty, out);
            encode_term_canon(value, bound, next_idx, out);
        }
        VclTerm::Match {
            scrutinee, arms, ..
        } => {
            out.push(20);
            encode_term_canon(scrutinee, bound, next_idx, out);
            push_usize(out, arms.len());
            for arm in arms {
                let mut inner = bound.clone();
                encode_pattern_canon(&arm.pattern, &mut inner, next_idx, out);
                match &arm.guard {
                    None => out.push(0),
                    Some(g) => {
                        out.push(1);
                        encode_term_canon(g, &inner, next_idx, out);
                    }
                }
                encode_term_canon(&arm.body, &inner, next_idx, out);
            }
        }
        VclTerm::Container { op, .. } => {
            out.push(21);
            match op {
                VclContainerOp::ListConcat { lhs, rhs } => {
                    out.push(0);
                    encode_term_canon(lhs, bound, next_idx, out);
                    encode_term_canon(rhs, bound, next_idx, out);
                }
                VclContainerOp::ListLen { list } => {
                    out.push(1);
                    encode_term_canon(list, bound, next_idx, out);
                }
                VclContainerOp::ListGet { list, index } => {
                    out.push(2);
                    encode_term_canon(list, bound, next_idx, out);
                    encode_term_canon(index, bound, next_idx, out);
                }
                VclContainerOp::ListContains { list, elem } => {
                    out.push(3);
                    encode_term_canon(list, bound, next_idx, out);
                    encode_term_canon(elem, bound, next_idx, out);
                }
                VclContainerOp::ListPush { list, elem } => {
                    out.push(4);
                    encode_term_canon(list, bound, next_idx, out);
                    encode_term_canon(elem, bound, next_idx, out);
                }
                VclContainerOp::ListSumInt { list } => {
                    out.push(5);
                    encode_term_canon(list, bound, next_idx, out);
                }
                VclContainerOp::MapLen { map } => {
                    out.push(6);
                    encode_term_canon(map, bound, next_idx, out);
                }
                VclContainerOp::MapContains { map, key } => {
                    out.push(7);
                    encode_term_canon(map, bound, next_idx, out);
                    encode_term_canon(key, bound, next_idx, out);
                }
                VclContainerOp::MapGet { map, key } => {
                    out.push(8);
                    encode_term_canon(map, bound, next_idx, out);
                    encode_term_canon(key, bound, next_idx, out);
                }
                VclContainerOp::MapSet { map, key, val } => {
                    out.push(9);
                    encode_term_canon(map, bound, next_idx, out);
                    encode_term_canon(key, bound, next_idx, out);
                    encode_term_canon(val, bound, next_idx, out);
                }
                VclContainerOp::MapRemove { map, key } => {
                    out.push(10);
                    encode_term_canon(map, bound, next_idx, out);
                    encode_term_canon(key, bound, next_idx, out);
                }
                VclContainerOp::MapKeys { map } => {
                    out.push(11);
                    encode_term_canon(map, bound, next_idx, out);
                }
                VclContainerOp::MapValues { map } => {
                    out.push(12);
                    encode_term_canon(map, bound, next_idx, out);
                }
                VclContainerOp::BytesLen { bytes } => {
                    out.push(13);
                    encode_term_canon(bytes, bound, next_idx, out);
                }
                VclContainerOp::BytesIsEmpty { bytes } => {
                    out.push(14);
                    encode_term_canon(bytes, bound, next_idx, out);
                }
                VclContainerOp::BytesGet { bytes, index } => {
                    out.push(15);
                    encode_term_canon(bytes, bound, next_idx, out);
                    encode_term_canon(index, bound, next_idx, out);
                }
                VclContainerOp::BytesSlice { bytes, start, end } => {
                    out.push(16);
                    encode_term_canon(bytes, bound, next_idx, out);
                    encode_term_canon(start, bound, next_idx, out);
                    encode_term_canon(end, bound, next_idx, out);
                }
                VclContainerOp::BytesToList { bytes } => {
                    out.push(17);
                    encode_term_canon(bytes, bound, next_idx, out);
                }
                VclContainerOp::BytesFromList { list } => {
                    out.push(18);
                    encode_term_canon(list, bound, next_idx, out);
                }
            }
        }
        VclTerm::FoldUntil {
            coll,
            init,
            step_def,
            env_args,
            ..
        } => {
            out.push(22);
            push_u32(out, step_def.0);
            encode_term_canon(coll, bound, next_idx, out);
            encode_term_canon(init, bound, next_idx, out);
            push_usize(out, env_args.len());
            for a in env_args {
                encode_term_canon(a, bound, next_idx, out);
            }
        }
        VclTerm::ListFold {
            coll,
            init,
            step_def,
            env_args,
            ..
        } => {
            out.push(23);
            push_u32(out, step_def.0);
            encode_term_canon(coll, bound, next_idx, out);
            encode_term_canon(init, bound, next_idx, out);
            push_usize(out, env_args.len());
            for a in env_args {
                encode_term_canon(a, bound, next_idx, out);
            }
        }
        VclTerm::ListMap {
            list,
            map_def,
            env_args,
            ..
        } => {
            out.push(24);
            push_u32(out, map_def.0);
            encode_term_canon(list, bound, next_idx, out);
            push_usize(out, env_args.len());
            for a in env_args {
                encode_term_canon(a, bound, next_idx, out);
            }
        }
        VclTerm::ListFilter {
            list,
            pred_def,
            env_args,
            ..
        } => {
            out.push(25);
            push_u32(out, pred_def.0);
            encode_term_canon(list, bound, next_idx, out);
            push_usize(out, env_args.len());
            for a in env_args {
                encode_term_canon(a, bound, next_idx, out);
            }
        }
        VclTerm::MapMapValues {
            map,
            map_def,
            env_args,
            ..
        } => {
            out.push(26);
            push_u32(out, map_def.0);
            encode_term_canon(map, bound, next_idx, out);
            push_usize(out, env_args.len());
            for a in env_args {
                encode_term_canon(a, bound, next_idx, out);
            }
        }
        VclTerm::CheckedCheck {
            inner_ty,
            pred,
            expr,
            ..
        } => {
            out.push(27);
            encode_type_canon(inner_ty, out);
            push_u32(out, pred.0);
            encode_term_canon(expr, bound, next_idx, out);
        }
        VclTerm::CheckedFromProved {
            inner_ty,
            pred,
            expr,
            ..
        } => {
            out.push(28);
            encode_type_canon(inner_ty, out);
            push_u32(out, pred.0);
            encode_term_canon(expr, bound, next_idx, out);
        }
        VclTerm::CheckedValue { expr, .. } => {
            out.push(29);
            encode_term_canon(expr, bound, next_idx, out);
        }
        VclTerm::IntCast {
            expr,
            from_ty,
            to_ty,
            checked,
            ..
        } => {
            out.push(30);
            encode_type_canon(from_ty, out);
            encode_type_canon(to_ty, out);
            out.push(u8::from(*checked));
            encode_term_canon(expr, bound, next_idx, out);
        }
    }
}
