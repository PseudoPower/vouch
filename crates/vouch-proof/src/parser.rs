use crate::VpfError;
use crate::ast::*;
use crate::lexer::{Token, TokenKind, tokenize};

pub fn parse_vpf_target(src: &str) -> Result<String, VpfError> {
    let tokens = tokenize(src)?;
    let mut p = Parser::new(&tokens);
    p.expect_kind(&TokenKind::ProofModule)?;
    let _module_name = p.expect_ident()?;
    p.expect_kind(&TokenKind::For)?;
    let target_name = p.expect_ident()?;
    Ok(target_name)
}

pub fn parse_vpf(src: &str) -> Result<VpfModule, VpfError> {
    let tokens = tokenize(src)?;
    let mut p = Parser::new(&tokens);
    let m = p.parse_module()?;
    if !p.at(&TokenKind::Eof) {
        return Err(p.err_here("unexpected trailing tokens after proof_module"));
    }
    Ok(m)
}

struct Parser<'a> {
    tokens: &'a [Token],
    pos: usize,
}

impl<'a> Parser<'a> {
    fn new(tokens: &'a [Token]) -> Self {
        Self { tokens, pos: 0 }
    }

    fn peek(&self) -> &'a Token {
        self.tokens
            .get(self.pos)
            .unwrap_or_else(|| self.tokens.last().expect("tokens always has Eof"))
    }

    fn peek_nth(&self, n: usize) -> &'a Token {
        self.tokens
            .get(self.pos + n)
            .unwrap_or_else(|| self.tokens.last().expect("tokens always has Eof"))
    }

    fn cur_pos(&self) -> SpanPos {
        let t = self.peek();
        SpanPos {
            line: t.line,
            column: t.column,
        }
    }

    fn at(&self, kind: &TokenKind) -> bool {
        &self.peek().kind == kind
    }

    fn at_ident(&self, expected: &str) -> bool {
        matches!(&self.peek().kind, TokenKind::Ident(s) if s == expected)
    }

    fn bump(&mut self) -> &'a Token {
        let t = self.peek();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        t
    }

    fn err_here(&self, msg: impl Into<String>) -> VpfError {
        let t = self.peek();
        VpfError::at(msg, t.line, t.column)
    }

    fn expect_kind(&mut self, expected: &TokenKind) -> Result<&'a Token, VpfError> {
        if self.at(expected) {
            Ok(self.bump())
        } else {
            Err(self.err_here(format!(
                "expected {:?}, found {:?}",
                expected,
                self.peek().kind
            )))
        }
    }

    fn expect_ident(&mut self) -> Result<String, VpfError> {
        match &self.peek().kind {
            TokenKind::Ident(s) => {
                let s = s.clone();
                self.bump();
                Ok(s)
            }
            other => Err(self.err_here(format!("expected identifier, found {other:?}"))),
        }
    }

    fn expect_path_segment(&mut self) -> Result<String, VpfError> {
        let seg = match &self.peek().kind {
            TokenKind::Ident(s) => s.clone(),
            TokenKind::Type => "type".to_string(),
            TokenKind::Helper => "helper".to_string(),
            TokenKind::Def => "def".to_string(),
            TokenKind::Lemma => "lemma".to_string(),
            TokenKind::Theorem => "theorem".to_string(),
            TokenKind::For => "for".to_string(),
            TokenKind::By => "by".to_string(),
            TokenKind::As => "as".to_string(),
            TokenKind::In => "in".to_string(),
            TokenKind::If => "if".to_string(),
            TokenKind::Then => "then".to_string(),
            TokenKind::Else => "else".to_string(),
            TokenKind::Let => "let".to_string(),
            TokenKind::Match => "match".to_string(),
            TokenKind::Forall => "forall".to_string(),
            TokenKind::True => "true".to_string(),
            TokenKind::False => "false".to_string(),
            TokenKind::BoolTrue => "bool_true".to_string(),
            TokenKind::Map => "Map".to_string(),
            TokenKind::Some => "Some".to_string(),
            TokenKind::None => "None".to_string(),
            TokenKind::Continue => "Continue".to_string(),
            TokenKind::Return => "Return".to_string(),
            other => {
                return Err(
                    self.err_here(format!("expected theorem path segment, found {other:?}"))
                );
            }
        };
        self.bump();
        Ok(seg)
    }

    fn expect_ident_word(&mut self, word: &str) -> Result<(), VpfError> {
        if self.at_ident(word) {
            self.bump();
            Ok(())
        } else {
            Err(self.err_here(format!("expected '{word}', found {:?}", self.peek().kind)))
        }
    }

    fn expect_usize(&mut self) -> Result<usize, VpfError> {
        match &self.peek().kind {
            TokenKind::IntLit(n) => {
                let s = n.to_string();
                let pos = self.cur_pos();
                self.bump();
                s.parse::<usize>().map_err(|_| {
                    VpfError::at(
                        format!("expected non-negative index, found {s}"),
                        pos.line,
                        pos.column,
                    )
                })
            }
            other => Err(self.err_here(format!("expected integer index, found {other:?}"))),
        }
    }

    // -------------------------------------------------------------------------
    // Top-level module & declarations
    // -------------------------------------------------------------------------

    fn parse_module(&mut self) -> Result<VpfModule, VpfError> {
        self.expect_kind(&TokenKind::ProofModule)?;
        let module_name = self.expect_ident()?;
        self.expect_kind(&TokenKind::For)?;
        let target_name = self.expect_ident()?;
        self.expect_kind(&TokenKind::LBrace)?;

        let mut type_aliases = Vec::new();
        let mut helper_defs = Vec::new();
        let mut lemmas = Vec::new();
        let mut theorems = Vec::new();

        while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof) {
            match &self.peek().kind {
                TokenKind::Type => type_aliases.push(self.parse_type_alias()?),
                TokenKind::Helper => helper_defs.push(self.parse_helper_def()?),
                TokenKind::Lemma => lemmas.push(self.parse_lemma()?),
                TokenKind::Theorem => theorems.push(self.parse_theorem()?),
                other => {
                    return Err(self.err_here(format!(
                        "expected `type`, `helper`, `lemma`, or `theorem` inside proof_module, found {other:?}"
                    )));
                }
            }
        }
        self.expect_kind(&TokenKind::RBrace)?;

        Ok(VpfModule {
            module_name,
            target_name,
            type_aliases,
            helper_defs,
            lemmas,
            theorems,
        })
    }

    fn parse_type_alias(&mut self) -> Result<TypeAliasDecl, VpfError> {
        let pos = self.cur_pos();
        self.expect_kind(&TokenKind::Type)?;
        let name = self.expect_ident()?;
        self.expect_kind(&TokenKind::Eq)?;
        let ty = self.parse_type()?;
        self.expect_kind(&TokenKind::Semi)?;
        Ok(TypeAliasDecl { name, ty, pos })
    }

    fn parse_helper_def(&mut self) -> Result<HelperDefDecl, VpfError> {
        let pos = self.cur_pos();
        self.expect_kind(&TokenKind::Helper)?;
        self.expect_kind(&TokenKind::Def)?;
        let name = self.expect_ident()?;
        let params = self.parse_param_list()?;
        self.expect_kind(&TokenKind::Arrow)?;
        let ret_ty = self.parse_type()?;
        self.expect_kind(&TokenKind::ColonEq)?;
        let body = self.parse_term()?;
        self.expect_kind(&TokenKind::Semi)?;
        Ok(HelperDefDecl {
            name,
            params,
            ret_ty,
            body,
            pos,
        })
    }

    fn parse_lemma(&mut self) -> Result<LemmaAst, VpfError> {
        let pos = self.cur_pos();
        self.expect_kind(&TokenKind::Lemma)?;
        let name = self.expect_ident()?;
        let params = if self.at(&TokenKind::LParen) {
            self.parse_param_list()?
        } else {
            Vec::new()
        };
        self.expect_kind(&TokenKind::Colon)?;
        let statement = self.parse_prop()?;
        self.expect_kind(&TokenKind::By)?;
        let tactics = self.parse_tactic_block()?;
        Ok(LemmaAst {
            name,
            params,
            statement,
            tactics,
            pos,
        })
    }

    fn is_path_segment_kind(kind: &TokenKind) -> bool {
        matches!(
            kind,
            TokenKind::Ident(_)
                | TokenKind::Type
                | TokenKind::Helper
                | TokenKind::Def
                | TokenKind::Lemma
                | TokenKind::Theorem
                | TokenKind::For
                | TokenKind::By
                | TokenKind::As
                | TokenKind::In
                | TokenKind::If
                | TokenKind::Then
                | TokenKind::Else
                | TokenKind::Let
                | TokenKind::Match
                | TokenKind::Forall
                | TokenKind::True
                | TokenKind::False
                | TokenKind::BoolTrue
                | TokenKind::Map
                | TokenKind::Some
                | TokenKind::None
                | TokenKind::Continue
                | TokenKind::Return
        )
    }

    fn is_display_id_header(&self) -> bool {
        let TokenKind::Ident(prefix) = &self.peek().kind else {
            return false;
        };
        if !matches!(
            prefix.as_str(),
            "law" | "ensures" | "adapter_ok" | "checker_soundness" | "checked" | "theorem"
        ) {
            return false;
        }
        if self.peek_nth(1).kind != TokenKind::Colon
            || !Self::is_path_segment_kind(&self.peek_nth(2).kind)
        {
            return false;
        }
        let mut offset = 3usize;
        let mut saw_at = false;
        loop {
            let sep = &self.peek_nth(offset).kind;
            if matches!(
                sep,
                TokenKind::At | TokenKind::Slash | TokenKind::ColonColon
            ) && Self::is_path_segment_kind(&self.peek_nth(offset + 1).kind)
            {
                if *sep == TokenKind::At {
                    saw_at = true;
                }
                offset += 2;
            } else {
                break;
            }
        }
        saw_at
            && matches!(
                self.peek_nth(offset).kind,
                TokenKind::LParen | TokenKind::Colon
            )
    }

    fn parse_theorem(&mut self) -> Result<TheoremAst, VpfError> {
        let pos = self.cur_pos();
        self.expect_kind(&TokenKind::Theorem)?;
        let name = self.expect_ident()?;
        let theorem_id = if self.at(&TokenKind::For) {
            self.bump();
            if self.is_display_id_header() {
                let prefix = self.expect_ident()?;
                self.expect_kind(&TokenKind::Colon)?;
                let mut id = format!("{prefix}:{}", self.expect_path_segment()?);
                loop {
                    if self.at(&TokenKind::At) {
                        self.bump();
                        id.push('@');
                        id.push_str(&self.expect_path_segment()?);
                    } else if self.at(&TokenKind::Slash) {
                        self.bump();
                        id.push('/');
                        id.push_str(&self.expect_path_segment()?);
                    } else if self.at(&TokenKind::ColonColon) {
                        self.bump();
                        id.push_str("::");
                        id.push_str(&self.expect_path_segment()?);
                    } else {
                        break;
                    }
                }
                id
            } else {
                let mut parts = vec![self.expect_path_segment()?];
                while self.at(&TokenKind::ColonColon) {
                    self.bump();
                    parts.push(self.expect_path_segment()?);
                }
                parts.join("::")
            }
        } else {
            name.clone()
        };
        let params = if self.at(&TokenKind::LParen) {
            self.parse_param_list()?
        } else {
            Vec::new()
        };
        self.expect_kind(&TokenKind::Colon)?;
        let statement = self.parse_prop()?;
        self.expect_kind(&TokenKind::By)?;
        let tactics = self.parse_tactic_block()?;
        Ok(TheoremAst {
            name,
            theorem_id,
            params,
            statement,
            tactics,
            pos,
        })
    }

    fn parse_param_list(&mut self) -> Result<Vec<(String, TypeExpr)>, VpfError> {
        self.expect_kind(&TokenKind::LParen)?;
        let mut params = Vec::new();
        while !self.at(&TokenKind::RParen) {
            let pname = if self.at(&TokenKind::Underscore) {
                self.bump();
                format!("_unused_{}", params.len())
            } else {
                self.expect_ident()?
            };
            self.expect_kind(&TokenKind::Colon)?;
            let ty = self.parse_type()?;
            params.push((pname, ty));
            if self.at(&TokenKind::Comma) {
                self.bump();
            } else {
                break;
            }
        }
        self.expect_kind(&TokenKind::RParen)?;
        Ok(params)
    }

    // -------------------------------------------------------------------------
    // Types
    // -------------------------------------------------------------------------

    fn parse_type(&mut self) -> Result<TypeExpr, VpfError> {
        let pos = self.cur_pos();
        match &self.peek().kind {
            TokenKind::LParen => {
                self.bump();
                if self.at(&TokenKind::RParen) {
                    self.bump();
                    return Ok(TypeExpr::Unit);
                }
                let first = self.parse_type()?;
                if self.at(&TokenKind::RParen) {
                    self.bump();
                    return Ok(first);
                }
                let mut items = vec![first];
                while self.at(&TokenKind::Comma) {
                    self.bump();
                    if self.at(&TokenKind::RParen) {
                        break;
                    }
                    items.push(self.parse_type()?);
                }
                self.expect_kind(&TokenKind::RParen)?;
                Ok(TypeExpr::Tuple(items))
            }
            TokenKind::Map => {
                self.bump();
                self.expect_kind(&TokenKind::Lt)?;
                let k = self.parse_type()?;
                self.expect_kind(&TokenKind::Comma)?;
                let v = self.parse_type()?;
                self.expect_kind(&TokenKind::Gt)?;
                Ok(TypeExpr::Map(Box::new(k), Box::new(v)))
            }
            TokenKind::Ident(name) => {
                let name = name.clone();
                self.bump();
                match name.as_str() {
                    "Int" => Ok(TypeExpr::Int),
                    "i64" => Ok(TypeExpr::I64),
                    "u64" => Ok(TypeExpr::U64),
                    "u32" => Ok(TypeExpr::U32),
                    "u8" => Ok(TypeExpr::U8),
                    "Bytes" => Ok(TypeExpr::Bytes),
                    "Bool" | "bool" => Ok(TypeExpr::Bool),
                    "List" => {
                        self.expect_kind(&TokenKind::Lt)?;
                        let inner = self.parse_type()?;
                        self.expect_kind(&TokenKind::Gt)?;
                        Ok(TypeExpr::List(Box::new(inner)))
                    }
                    "Option" => {
                        self.expect_kind(&TokenKind::Lt)?;
                        let inner = self.parse_type()?;
                        self.expect_kind(&TokenKind::Gt)?;
                        Ok(TypeExpr::Option(Box::new(inner)))
                    }
                    "Step" => {
                        self.expect_kind(&TokenKind::Lt)?;
                        let ret_ty = self.parse_type()?;
                        self.expect_kind(&TokenKind::Comma)?;
                        let state_ty = self.parse_type()?;
                        self.expect_kind(&TokenKind::Gt)?;
                        Ok(TypeExpr::Step(Box::new(ret_ty), Box::new(state_ty)))
                    }
                    "Checked" => {
                        self.expect_kind(&TokenKind::Lt)?;
                        let inner = self.parse_type()?;
                        self.expect_kind(&TokenKind::Comma)?;
                        let pred = self.expect_ident()?;
                        self.expect_kind(&TokenKind::Gt)?;
                        Ok(TypeExpr::Checked {
                            inner: Box::new(inner),
                            pred,
                            pos,
                        })
                    }
                    _ => Ok(TypeExpr::Named(name, pos)),
                }
            }
            other => Err(self.err_here(format!("expected type, found {other:?}"))),
        }
    }

    // -------------------------------------------------------------------------
    // Propositions
    // -------------------------------------------------------------------------

    fn parse_prop(&mut self) -> Result<PropExpr, VpfError> {
        let pos = self.cur_pos();
        if self.at(&TokenKind::Forall) {
            self.bump();
            let params = if self.at(&TokenKind::LParen) {
                self.parse_param_list()?
            } else {
                let mut ps = Vec::new();
                loop {
                    let pname = self.expect_ident()?;
                    self.expect_kind(&TokenKind::Colon)?;
                    let ty = self.parse_type()?;
                    ps.push((pname, ty));
                    if self.at(&TokenKind::Comma) {
                        self.bump();
                    } else {
                        break;
                    }
                }
                ps
            };
            self.expect_kind(&TokenKind::Dot)?;
            let body = self.parse_prop()?;
            return Ok(PropExpr {
                kind: PropKind::Forall {
                    params,
                    body: Box::new(body),
                },
                pos,
            });
        }
        self.parse_prop_implies()
    }

    fn parse_prop_implies(&mut self) -> Result<PropExpr, VpfError> {
        let pos = self.cur_pos();
        let lhs = self.parse_prop_and()?;
        if self.at(&TokenKind::Implies) {
            self.bump();
            let rhs = self.parse_prop()?;
            Ok(PropExpr {
                kind: PropKind::Implies(Box::new(lhs), Box::new(rhs)),
                pos,
            })
        } else {
            Ok(lhs)
        }
    }

    fn parse_prop_and(&mut self) -> Result<PropExpr, VpfError> {
        let pos = self.cur_pos();
        let lhs = self.parse_prop_atom()?;
        if self.at(&TokenKind::AndAnd) {
            self.bump();
            let rhs = self.parse_prop_and()?;
            Ok(PropExpr {
                kind: PropKind::And(Box::new(lhs), Box::new(rhs)),
                pos,
            })
        } else {
            Ok(lhs)
        }
    }

    fn parse_prop_atom(&mut self) -> Result<PropExpr, VpfError> {
        let pos = self.cur_pos();

        if self.at(&TokenKind::Forall) {
            return self.parse_prop();
        }

        if self.at(&TokenKind::BoolTrue) {
            self.bump();
            self.expect_kind(&TokenKind::LParen)?;
            let term = self.parse_term()?;
            self.expect_kind(&TokenKind::RParen)?;
            return Ok(PropExpr {
                kind: PropKind::BoolTrue(term),
                pos,
            });
        }

        // `!(prop)` vs `!term == false`
        if self.at(&TokenKind::Bang) && self.peek_nth(1).kind == TokenKind::LParen {
            let saved = self.pos;
            self.bump(); // !
            self.bump(); // (
            if let Ok(inner) = self.parse_prop()
                && self.at(&TokenKind::RParen)
            {
                self.bump();
                if !self.is_term_continuation() {
                    return Ok(PropExpr {
                        kind: PropKind::Not(Box::new(inner)),
                        pos,
                    });
                }
            }
            self.pos = saved;
        }

        // `(prop)` — only consume as grouped prop if not followed by term operator
        if self.at(&TokenKind::LParen) {
            let saved = self.pos;
            self.bump();
            if let Ok(inner) = self.parse_prop()
                && self.at(&TokenKind::RParen)
            {
                self.bump();
                if !self.is_term_continuation() {
                    return Ok(inner);
                }
            }
            self.pos = saved;
        }

        // Otherwise parse a term and lift top-level `==` into `PropKind::Eq`, else `BoolTrue`.
        let term = self.parse_term()?;
        match term.kind {
            TermKind::Binary {
                op: BinOp::Eq,
                lhs,
                rhs,
            } => Ok(PropExpr {
                kind: PropKind::Eq(*lhs, *rhs),
                pos,
            }),
            _ => Ok(PropExpr {
                kind: PropKind::BoolTrue(term),
                pos,
            }),
        }
    }

    fn is_term_continuation(&self) -> bool {
        matches!(
            self.peek().kind,
            TokenKind::EqEq
                | TokenKind::BangEq
                | TokenKind::Lt
                | TokenKind::Le
                | TokenKind::Gt
                | TokenKind::Ge
                | TokenKind::Plus
                | TokenKind::Minus
                | TokenKind::PlusPlus
                | TokenKind::Star
                | TokenKind::Slash
                | TokenKind::Percent
                | TokenKind::Dot
                | TokenKind::Colon
        )
    }

    // -------------------------------------------------------------------------
    // Terms
    // -------------------------------------------------------------------------

    fn parse_term(&mut self) -> Result<TermExpr, VpfError> {
        let pos = self.cur_pos();
        match &self.peek().kind {
            TokenKind::If => {
                self.bump();
                let cond = self.parse_term()?;
                self.expect_kind(&TokenKind::Then)?;
                let then_branch = self.parse_term()?;
                self.expect_kind(&TokenKind::Else)?;
                let else_branch = self.parse_term()?;
                Ok(TermExpr {
                    kind: TermKind::If {
                        cond: Box::new(cond),
                        then_branch: Box::new(then_branch),
                        else_branch: Box::new(else_branch),
                    },
                    pos,
                })
            }
            TokenKind::Let => {
                self.bump();
                let name = self.expect_ident()?;
                self.expect_kind(&TokenKind::Colon)?;
                let ty = self.parse_type()?;
                self.expect_kind(&TokenKind::Eq)?;
                let val = self.parse_term()?;
                self.expect_kind(&TokenKind::In)?;
                let body = self.parse_term()?;
                Ok(TermExpr {
                    kind: TermKind::Let {
                        name,
                        ty,
                        val: Box::new(val),
                        body: Box::new(body),
                    },
                    pos,
                })
            }
            TokenKind::Match => {
                self.bump();
                let scrutinee = self.parse_term()?;
                self.expect_kind(&TokenKind::LBrace)?;
                let mut arms = Vec::new();
                while !self.at(&TokenKind::RBrace) {
                    let apos = self.cur_pos();
                    let pattern = self.parse_pattern()?;
                    self.expect_kind(&TokenKind::FatArrow)?;
                    let body = self.parse_term()?;
                    arms.push(MatchArmExpr {
                        pattern,
                        body,
                        pos: apos,
                    });
                    if self.at(&TokenKind::Comma) {
                        self.bump();
                    } else {
                        break;
                    }
                }
                self.expect_kind(&TokenKind::RBrace)?;
                Ok(TermExpr {
                    kind: TermKind::Match {
                        scrutinee: Box::new(scrutinee),
                        arms,
                    },
                    pos,
                })
            }
            _ => self.parse_term_cmp(),
        }
    }

    fn parse_term_cmp(&mut self) -> Result<TermExpr, VpfError> {
        let mut lhs = self.parse_term_add()?;
        let op = match self.peek().kind {
            TokenKind::EqEq => Some(BinOp::Eq),
            TokenKind::BangEq => Some(BinOp::Ne),
            TokenKind::Lt => Some(BinOp::Lt),
            TokenKind::Le => Some(BinOp::Le),
            TokenKind::Gt => Some(BinOp::Gt),
            TokenKind::Ge => Some(BinOp::Ge),
            _ => None,
        };
        if let Some(op) = op {
            let pos = self.cur_pos();
            self.bump();
            let rhs = self.parse_term_add()?;
            lhs = TermExpr {
                kind: TermKind::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                pos,
            };
        }
        Ok(lhs)
    }

    fn parse_term_add(&mut self) -> Result<TermExpr, VpfError> {
        let mut lhs = self.parse_term_mul()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Plus => Some(BinOp::Add),
                TokenKind::Minus => Some(BinOp::Sub),
                TokenKind::PlusPlus => Some(BinOp::Concat),
                _ => None,
            };
            let Some(op) = op else { break };
            let pos = self.cur_pos();
            self.bump();
            let rhs = self.parse_term_mul()?;
            lhs = TermExpr {
                kind: TermKind::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                pos,
            };
        }
        Ok(lhs)
    }

    fn parse_term_mul(&mut self) -> Result<TermExpr, VpfError> {
        let mut lhs = self.parse_term_unary()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Star => Some(BinOp::Mul),
                TokenKind::Slash => Some(BinOp::Div),
                TokenKind::Percent => Some(BinOp::Mod),
                _ => None,
            };
            let Some(op) = op else { break };
            let pos = self.cur_pos();
            self.bump();
            let rhs = self.parse_term_unary()?;
            lhs = TermExpr {
                kind: TermKind::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                pos,
            };
        }
        Ok(lhs)
    }

    fn fold_pos_i64(mag: u64, pos: SpanPos) -> Result<i64, VpfError> {
        i64::try_from(mag).map_err(|_| {
            VpfError::at(
                format!("i64 literal '{mag}i64' exceeds i64::MAX ({})", i64::MAX),
                pos.line,
                pos.column,
            )
        })
    }

    fn fold_neg_i64(mag: u64, pos: SpanPos) -> Result<i64, VpfError> {
        if mag == i64::MIN.unsigned_abs() {
            Ok(i64::MIN)
        } else if let Ok(v) = i64::try_from(mag) {
            Ok(-v)
        } else {
            Err(VpfError::at(
                format!(
                    "i64 literal '-{mag}i64' out of range {}..={}",
                    i64::MIN,
                    i64::MAX
                ),
                pos.line,
                pos.column,
            ))
        }
    }

    fn parse_term_unary(&mut self) -> Result<TermExpr, VpfError> {
        let pos = self.cur_pos();
        match self.peek().kind {
            TokenKind::Minus => {
                self.bump();
                if let TokenKind::I64Lit(mag) = self.peek().kind
                    && !matches!(self.peek_nth(1).kind, TokenKind::Dot)
                {
                    self.bump();
                    return Ok(TermExpr {
                        kind: TermKind::I64(Self::fold_neg_i64(mag, pos)?),
                        pos,
                    });
                }
                let expr = self.parse_term_unary()?;
                Ok(TermExpr {
                    kind: TermKind::Unary {
                        op: UnaryOp::Neg,
                        expr: Box::new(expr),
                    },
                    pos,
                })
            }
            TokenKind::Bang => {
                self.bump();
                let expr = self.parse_term_unary()?;
                Ok(TermExpr {
                    kind: TermKind::Unary {
                        op: UnaryOp::Not,
                        expr: Box::new(expr),
                    },
                    pos,
                })
            }
            _ => self.parse_term_postfix(),
        }
    }

    fn parse_term_postfix(&mut self) -> Result<TermExpr, VpfError> {
        let mut expr = self.parse_term_atom()?;
        loop {
            if self.at(&TokenKind::Dot) {
                let pos = self.cur_pos();
                self.bump();
                if self.at(&TokenKind::Hash) {
                    self.bump();
                    let index = self.expect_usize()?;
                    expr = TermExpr {
                        kind: TermKind::FieldIndex {
                            base: Box::new(expr),
                            index,
                        },
                        pos,
                    };
                } else if let TokenKind::IntLit(_) = &self.peek().kind {
                    let index = self.expect_usize()?;
                    expr = TermExpr {
                        kind: TermKind::TupleProj {
                            tuple: Box::new(expr),
                            index,
                        },
                        pos,
                    };
                } else {
                    let field = self.expect_ident()?;
                    if self.at(&TokenKind::LParen) {
                        let args = self.parse_term_arg_list()?;
                        expr = TermExpr {
                            kind: TermKind::MethodCall {
                                receiver: Box::new(expr),
                                method: field,
                                args,
                            },
                            pos,
                        };
                    } else {
                        expr = TermExpr {
                            kind: TermKind::FieldName {
                                base: Box::new(expr),
                                field,
                            },
                            pos,
                        };
                    }
                }
            } else {
                break;
            }
        }
        Ok(expr)
    }

    fn parse_term_atom(&mut self) -> Result<TermExpr, VpfError> {
        let pos = self.cur_pos();
        match &self.peek().kind {
            TokenKind::True => {
                self.bump();
                Ok(TermExpr {
                    kind: TermKind::Bool(true),
                    pos,
                })
            }
            TokenKind::False => {
                self.bump();
                Ok(TermExpr {
                    kind: TermKind::Bool(false),
                    pos,
                })
            }
            TokenKind::IntLit(n) => {
                let n = n.clone();
                self.bump();
                Ok(TermExpr {
                    kind: TermKind::Int(n),
                    pos,
                })
            }
            TokenKind::I64Lit(mag) => {
                let mag = *mag;
                self.bump();
                Ok(TermExpr {
                    kind: TermKind::I64(Self::fold_pos_i64(mag, pos)?),
                    pos,
                })
            }
            TokenKind::U64Lit(u) => {
                let u = *u;
                self.bump();
                Ok(TermExpr {
                    kind: TermKind::U64(u),
                    pos,
                })
            }
            TokenKind::U32Lit(u) => {
                let u = *u;
                self.bump();
                Ok(TermExpr {
                    kind: TermKind::U32(u),
                    pos,
                })
            }
            TokenKind::U8Lit(u) => {
                let u = *u;
                self.bump();
                Ok(TermExpr {
                    kind: TermKind::U8(u),
                    pos,
                })
            }
            TokenKind::BytesLit(b) => {
                let b = b.clone();
                self.bump();
                Ok(TermExpr {
                    kind: TermKind::Bytes(b),
                    pos,
                })
            }
            TokenKind::LParen => {
                self.bump();
                if self.at(&TokenKind::RParen) {
                    self.bump();
                    return Ok(TermExpr {
                        kind: TermKind::Unit,
                        pos,
                    });
                }
                let first = self.parse_term()?;
                if self.at(&TokenKind::Colon) {
                    self.bump();
                    let ty = self.parse_type()?;
                    self.expect_kind(&TokenKind::RParen)?;
                    return Ok(TermExpr {
                        kind: TermKind::Typed(Box::new(first), ty),
                        pos,
                    });
                }
                if self.at(&TokenKind::RParen) {
                    self.bump();
                    return Ok(first);
                }
                let mut items = vec![first];
                while self.at(&TokenKind::Comma) {
                    self.bump();
                    if self.at(&TokenKind::RParen) {
                        break;
                    }
                    items.push(self.parse_term()?);
                }
                self.expect_kind(&TokenKind::RParen)?;
                Ok(TermExpr {
                    kind: TermKind::TupleLit(items),
                    pos,
                })
            }
            TokenKind::LBracket => {
                self.bump();
                let mut items = Vec::new();
                while !self.at(&TokenKind::RBracket) {
                    items.push(self.parse_term()?);
                    if self.at(&TokenKind::Comma) {
                        self.bump();
                    } else {
                        break;
                    }
                }
                self.expect_kind(&TokenKind::RBracket)?;
                Ok(TermExpr {
                    kind: TermKind::ListLit(items),
                    pos,
                })
            }
            TokenKind::Map => {
                self.bump();
                self.expect_kind(&TokenKind::LBrace)?;
                let mut entries = Vec::new();
                while !self.at(&TokenKind::RBrace) {
                    let k = self.parse_term()?;
                    self.expect_kind(&TokenKind::Colon)?;
                    let v = self.parse_term()?;
                    entries.push((k, v));
                    if self.at(&TokenKind::Comma) {
                        self.bump();
                    } else {
                        break;
                    }
                }
                self.expect_kind(&TokenKind::RBrace)?;
                Ok(TermExpr {
                    kind: TermKind::MapLit(entries),
                    pos,
                })
            }
            TokenKind::Some => {
                self.bump();
                self.expect_kind(&TokenKind::LParen)?;
                let inner = self.parse_term()?;
                self.expect_kind(&TokenKind::RParen)?;
                Ok(TermExpr {
                    kind: TermKind::SomeLit(Box::new(inner)),
                    pos,
                })
            }
            TokenKind::None => {
                self.bump();
                Ok(TermExpr {
                    kind: TermKind::NoneLit,
                    pos,
                })
            }
            TokenKind::Continue => {
                self.bump();
                self.expect_kind(&TokenKind::LParen)?;
                let inner = self.parse_term()?;
                self.expect_kind(&TokenKind::RParen)?;
                Ok(TermExpr {
                    kind: TermKind::StepContinue(Box::new(inner)),
                    pos,
                })
            }
            TokenKind::Return => {
                self.bump();
                self.expect_kind(&TokenKind::LParen)?;
                let inner = self.parse_term()?;
                self.expect_kind(&TokenKind::RParen)?;
                Ok(TermExpr {
                    kind: TermKind::StepReturn(Box::new(inner)),
                    pos,
                })
            }
            TokenKind::At => {
                let callee = self.parse_callee_ref()?;
                let args = self.parse_term_arg_list()?;
                Ok(TermExpr {
                    kind: TermKind::Call { callee, args },
                    pos,
                })
            }
            TokenKind::Ident(name) => {
                let name = name.clone();
                self.bump();

                // Turbofish `Checked::<T, P>::from_proved(e)` / `Checked::<T, P>::check(e)`,
                // `Checked::from_proved(e)` / `Checked::check(e)`, `<Alias>::from_proved(e)`,
                // or `Enum::Variant` / `Enum::Variant(payload)`
                if self.at(&TokenKind::ColonColon) {
                    self.bump();
                    if self.at(&TokenKind::Lt) {
                        if name != "Checked" {
                            return Err(VpfError::at(
                                format!(
                                    "turbofish `::<...>` is only supported on `Checked::<T, P>::...`, found '{name}'"
                                ),
                                pos.line,
                                pos.column,
                            ));
                        }
                        self.bump();
                        let inner = self.parse_type()?;
                        self.expect_kind(&TokenKind::Comma)?;
                        let pred = self.expect_ident()?;
                        self.expect_kind(&TokenKind::Gt)?;
                        self.expect_kind(&TokenKind::ColonColon)?;
                        let method = self.expect_ident()?;
                        let is_check = match method.as_str() {
                            "check" => true,
                            "from_proved" => false,
                            other => {
                                return Err(VpfError::at(
                                    format!(
                                        "unknown `Checked` constructor '{other}'; expected `check` or `from_proved`"
                                    ),
                                    pos.line,
                                    pos.column,
                                ));
                            }
                        };
                        self.expect_kind(&TokenKind::LParen)?;
                        let arg = self.parse_term()?;
                        self.expect_kind(&TokenKind::RParen)?;
                        return Ok(TermExpr {
                            kind: TermKind::CheckedConstruct {
                                target: CheckedTargetAst::Explicit {
                                    inner: Box::new(inner),
                                    pred,
                                    pos,
                                },
                                is_check,
                                arg: Box::new(arg),
                            },
                            pos,
                        });
                    }
                    if name == "Checked" {
                        let method = self.expect_ident()?;
                        let is_check = match method.as_str() {
                            "check" => true,
                            "from_proved" => false,
                            other => {
                                return Err(VpfError::at(
                                    format!(
                                        "unknown `Checked` constructor '{other}'; expected `check` or `from_proved`"
                                    ),
                                    pos.line,
                                    pos.column,
                                ));
                            }
                        };
                        self.expect_kind(&TokenKind::LParen)?;
                        let arg = self.parse_term()?;
                        self.expect_kind(&TokenKind::RParen)?;
                        return Ok(TermExpr {
                            kind: TermKind::CheckedConstruct {
                                target: CheckedTargetAst::Inferred,
                                is_check,
                                arg: Box::new(arg),
                            },
                            pos,
                        });
                    }
                    let variant_name = self.expect_ident()?;
                    if matches!(
                        name.as_str(),
                        "Bytes" | "u8" | "u32" | "u64" | "i64" | "Int" | "int"
                    ) && self.at(&TokenKind::LParen)
                    {
                        let args = self.parse_term_arg_list()?;
                        return Ok(TermExpr {
                            kind: TermKind::PathCall {
                                ns: name,
                                method: variant_name,
                                args,
                            },
                            pos,
                        });
                    }
                    if matches!(
                        name.as_str(),
                        "Bytes" | "u8" | "u32" | "u64" | "i64" | "Int" | "int"
                    ) && self.at(&TokenKind::LParen)
                    {
                        let args = self.parse_term_arg_list()?;
                        return Ok(TermExpr {
                            kind: TermKind::PathCall {
                                ns: name,
                                method: variant_name,
                                args,
                            },
                            pos,
                        });
                    }
                    let payload = if self.at(&TokenKind::LParen) {
                        self.bump();
                        let p = self.parse_term()?;
                        self.expect_kind(&TokenKind::RParen)?;
                        Some(Box::new(p))
                    } else {
                        None
                    };
                    return Ok(TermExpr {
                        kind: TermKind::EnumLit {
                            enum_name: Some(name),
                            variant_name,
                            payload,
                        },
                        pos,
                    });
                }

                // Struct literal: `Transfer { from: a, to: b, amount: c }`
                // Disambiguate from block braces (e.g. `match x { ... }`): check `{ ident :`
                if self.at(&TokenKind::LBrace)
                    && matches!(self.peek_nth(1).kind, TokenKind::Ident(_))
                    && self.peek_nth(2).kind == TokenKind::Colon
                {
                    self.bump();
                    let mut fields = Vec::new();
                    while !self.at(&TokenKind::RBrace) {
                        let fname = self.expect_ident()?;
                        self.expect_kind(&TokenKind::Colon)?;
                        let fval = self.parse_term()?;
                        fields.push((fname, fval));
                        if self.at(&TokenKind::Comma) {
                            self.bump();
                        } else {
                            break;
                        }
                    }
                    self.expect_kind(&TokenKind::RBrace)?;
                    return Ok(TermExpr {
                        kind: TermKind::StructLit { name, fields },
                        pos,
                    });
                }

                // Special combinator & cons syntax when followed by `(`
                if self.at(&TokenKind::LParen) {
                    match name.as_str() {
                        "cons" => {
                            self.bump();
                            let head = self.parse_term()?;
                            self.expect_kind(&TokenKind::Comma)?;
                            let tail = self.parse_term()?;
                            self.expect_kind(&TokenKind::RParen)?;
                            return Ok(TermExpr {
                                kind: TermKind::ListCons {
                                    head: Box::new(head),
                                    tail: Box::new(tail),
                                },
                                pos,
                            });
                        }
                        "fold_until" => {
                            self.bump();
                            let coll = self.parse_term()?;
                            self.expect_kind(&TokenKind::Comma)?;
                            let init = self.parse_term()?;
                            self.expect_kind(&TokenKind::Comma)?;
                            let step_callee = self.parse_callee_ref()?;
                            let env_args = self.parse_optional_env_list()?;
                            self.expect_kind(&TokenKind::RParen)?;
                            return Ok(TermExpr {
                                kind: TermKind::FoldUntil {
                                    coll: Box::new(coll),
                                    init: Box::new(init),
                                    step_callee,
                                    env_args,
                                },
                                pos,
                            });
                        }
                        "list_fold" => {
                            self.bump();
                            let coll = self.parse_term()?;
                            self.expect_kind(&TokenKind::Comma)?;
                            let init = self.parse_term()?;
                            self.expect_kind(&TokenKind::Comma)?;
                            let step_callee = self.parse_callee_ref()?;
                            let env_args = self.parse_optional_env_list()?;
                            self.expect_kind(&TokenKind::RParen)?;
                            return Ok(TermExpr {
                                kind: TermKind::ListFold {
                                    coll: Box::new(coll),
                                    init: Box::new(init),
                                    step_callee,
                                    env_args,
                                },
                                pos,
                            });
                        }
                        "list_map" => {
                            self.bump();
                            let list = self.parse_term()?;
                            self.expect_kind(&TokenKind::Comma)?;
                            let map_callee = self.parse_callee_ref()?;
                            let env_args = self.parse_optional_env_list()?;
                            self.expect_kind(&TokenKind::RParen)?;
                            return Ok(TermExpr {
                                kind: TermKind::ListMap {
                                    list: Box::new(list),
                                    map_callee,
                                    env_args,
                                },
                                pos,
                            });
                        }
                        "list_filter" => {
                            self.bump();
                            let list = self.parse_term()?;
                            self.expect_kind(&TokenKind::Comma)?;
                            let pred_callee = self.parse_callee_ref()?;
                            let env_args = self.parse_optional_env_list()?;
                            self.expect_kind(&TokenKind::RParen)?;
                            return Ok(TermExpr {
                                kind: TermKind::ListFilter {
                                    list: Box::new(list),
                                    pred_callee,
                                    env_args,
                                },
                                pos,
                            });
                        }
                        "map_map_values" => {
                            self.bump();
                            let map = self.parse_term()?;
                            self.expect_kind(&TokenKind::Comma)?;
                            let map_callee = self.parse_callee_ref()?;
                            let env_args = self.parse_optional_env_list()?;
                            self.expect_kind(&TokenKind::RParen)?;
                            return Ok(TermExpr {
                                kind: TermKind::MapMapValues {
                                    map: Box::new(map),
                                    map_callee,
                                    env_args,
                                },
                                pos,
                            });
                        }
                        _ => {
                            let args = self.parse_term_arg_list()?;
                            return Ok(TermExpr {
                                kind: TermKind::Call {
                                    callee: CalleeRef::Named(name, pos),
                                    args,
                                },
                                pos,
                            });
                        }
                    }
                }

                Ok(TermExpr {
                    kind: TermKind::Var(name),
                    pos,
                })
            }
            other => Err(self.err_here(format!("expected term expression, found {other:?}"))),
        }
    }

    fn parse_callee_ref(&mut self) -> Result<CalleeRef, VpfError> {
        let pos = self.cur_pos();
        if self.at(&TokenKind::At) {
            self.bump();
            self.expect_ident_word("lifted")?;
            self.expect_kind(&TokenKind::LParen)?;
            let kind = self.expect_ident()?;
            self.expect_kind(&TokenKind::Comma)?;
            let index = self.expect_usize()?;
            self.expect_kind(&TokenKind::RParen)?;
            Ok(CalleeRef::Lifted { kind, index, pos })
        } else {
            let name = self.expect_ident()?;
            Ok(CalleeRef::Named(name, pos))
        }
    }

    fn parse_optional_env_list(&mut self) -> Result<Vec<TermExpr>, VpfError> {
        if !self.at(&TokenKind::Comma) {
            return Ok(Vec::new());
        }
        self.bump();
        self.expect_kind(&TokenKind::LBracket)?;
        let mut args = Vec::new();
        while !self.at(&TokenKind::RBracket) {
            args.push(self.parse_term()?);
            if self.at(&TokenKind::Comma) {
                self.bump();
            } else {
                break;
            }
        }
        self.expect_kind(&TokenKind::RBracket)?;
        Ok(args)
    }

    fn parse_term_arg_list(&mut self) -> Result<Vec<TermExpr>, VpfError> {
        self.expect_kind(&TokenKind::LParen)?;
        let mut args = Vec::new();
        while !self.at(&TokenKind::RParen) {
            args.push(self.parse_term()?);
            if self.at(&TokenKind::Comma) {
                self.bump();
            } else {
                break;
            }
        }
        self.expect_kind(&TokenKind::RParen)?;
        Ok(args)
    }

    // -------------------------------------------------------------------------
    // Patterns
    // -------------------------------------------------------------------------

    fn parse_pattern(&mut self) -> Result<PatternExpr, VpfError> {
        let pos = self.cur_pos();
        match &self.peek().kind {
            TokenKind::Underscore => {
                self.bump();
                Ok(PatternExpr::Wildcard)
            }
            TokenKind::True => {
                self.bump();
                Ok(PatternExpr::BoolLit(true))
            }
            TokenKind::False => {
                self.bump();
                Ok(PatternExpr::BoolLit(false))
            }
            TokenKind::IntLit(n) => {
                let n = n.clone();
                self.bump();
                Ok(PatternExpr::IntLit(n))
            }
            TokenKind::I64Lit(mag) => {
                let mag = *mag;
                self.bump();
                Ok(PatternExpr::I64Lit(Self::fold_pos_i64(mag, pos)?))
            }
            TokenKind::Minus => {
                self.bump();
                match &self.peek().kind {
                    TokenKind::IntLit(n) => {
                        let n = n.clone();
                        self.bump();
                        Ok(PatternExpr::IntLit(-n))
                    }
                    TokenKind::I64Lit(mag) => {
                        let mag = *mag;
                        self.bump();
                        Ok(PatternExpr::I64Lit(Self::fold_neg_i64(mag, pos)?))
                    }
                    other => Err(self.err_here(format!(
                        "expected integer literal after '-' in pattern, found {other:?}"
                    ))),
                }
            }
            TokenKind::U64Lit(u) => {
                let u = *u;
                self.bump();
                Ok(PatternExpr::U64Lit(u))
            }
            TokenKind::U32Lit(u) => {
                let u = *u;
                self.bump();
                Ok(PatternExpr::U32Lit(u))
            }
            TokenKind::U8Lit(u) => {
                let u = *u;
                self.bump();
                Ok(PatternExpr::U8Lit(u))
            }
            TokenKind::BytesLit(b) => {
                let b = b.clone();
                self.bump();
                Ok(PatternExpr::BytesLit(b))
            }
            TokenKind::LParen => {
                self.bump();
                if self.at(&TokenKind::RParen) {
                    self.bump();
                    return Ok(PatternExpr::UnitLit);
                }
                let first = self.parse_pattern()?;
                if self.at(&TokenKind::RParen) {
                    self.bump();
                    return Ok(first);
                }
                let mut items = vec![first];
                while self.at(&TokenKind::Comma) {
                    self.bump();
                    if self.at(&TokenKind::RParen) {
                        break;
                    }
                    items.push(self.parse_pattern()?);
                }
                self.expect_kind(&TokenKind::RParen)?;
                Ok(PatternExpr::Tuple(items))
            }
            TokenKind::Some => {
                self.bump();
                self.expect_kind(&TokenKind::LParen)?;
                let inner = self.parse_pattern()?;
                self.expect_kind(&TokenKind::RParen)?;
                Ok(PatternExpr::OptionSome(Box::new(inner)))
            }
            TokenKind::None => {
                self.bump();
                Ok(PatternExpr::OptionNone)
            }
            TokenKind::Continue => {
                self.bump();
                self.expect_kind(&TokenKind::LParen)?;
                let inner = self.parse_pattern()?;
                self.expect_kind(&TokenKind::RParen)?;
                Ok(PatternExpr::StepContinue(Box::new(inner)))
            }
            TokenKind::Return => {
                self.bump();
                self.expect_kind(&TokenKind::LParen)?;
                let inner = self.parse_pattern()?;
                self.expect_kind(&TokenKind::RParen)?;
                Ok(PatternExpr::StepReturn(Box::new(inner)))
            }
            TokenKind::Ident(name) => {
                let name = name.clone();
                self.bump();
                if self.at(&TokenKind::ColonColon) {
                    self.bump();
                    let variant_name = self.expect_ident()?;
                    let payload = if self.at(&TokenKind::LParen) {
                        self.bump();
                        let p = self.parse_pattern()?;
                        self.expect_kind(&TokenKind::RParen)?;
                        Some(Box::new(p))
                    } else {
                        None
                    };
                    Ok(PatternExpr::EnumVariant {
                        enum_name: Some(name),
                        variant_name,
                        payload,
                        pos,
                    })
                } else if self.at(&TokenKind::LParen) {
                    self.bump();
                    let p = self.parse_pattern()?;
                    self.expect_kind(&TokenKind::RParen)?;
                    Ok(PatternExpr::EnumVariant {
                        enum_name: None,
                        variant_name: name,
                        payload: Some(Box::new(p)),
                        pos,
                    })
                } else {
                    // May be a nullary enum variant (e.g. `Reject`) or a variable binding;
                    // disambiguated against `scrut_ty` in the compiler.
                    Ok(PatternExpr::Bind(name))
                }
            }
            other => Err(self.err_here(format!("expected pattern, found {other:?}"))),
        }
    }

    // -------------------------------------------------------------------------
    // Tactics
    // -------------------------------------------------------------------------

    fn parse_tactic_block(&mut self) -> Result<Vec<Tactic>, VpfError> {
        self.expect_kind(&TokenKind::LBrace)?;
        let mut tactics = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof) {
            tactics.push(self.parse_tactic()?);
        }
        self.expect_kind(&TokenKind::RBrace)?;
        Ok(tactics)
    }

    fn parse_tactic(&mut self) -> Result<Tactic, VpfError> {
        let pos = self.cur_pos();
        let kw = self.expect_ident()?;
        let kind = match kw.as_str() {
            "assume" => {
                let h = self.expect_ident()?;
                self.expect_kind(&TokenKind::Semi)?;
                TacticKind::Assume(h)
            }
            "refl" => {
                self.expect_kind(&TokenKind::Semi)?;
                TacticKind::Refl
            }
            "eval_eq" => {
                self.expect_kind(&TokenKind::Semi)?;
                TacticKind::EvalEq
            }
            "intro" => {
                let mut names = vec![self.expect_ident()?];
                while self.at(&TokenKind::Comma) {
                    self.bump();
                    names.push(self.expect_ident()?);
                }
                self.expect_kind(&TokenKind::Semi)?;
                TacticKind::Intro(names)
            }
            "split_and" => {
                let left = self.parse_tactic_block()?;
                let right = self.parse_tactic_block()?;
                if self.at(&TokenKind::Semi) {
                    self.bump();
                }
                TacticKind::SplitAnd { left, right }
            }
            "destruct_and" => {
                let hyp = self.expect_ident()?;
                self.expect_kind(&TokenKind::As)?;
                self.expect_kind(&TokenKind::LParen)?;
                let left_name = self.expect_ident()?;
                self.expect_kind(&TokenKind::Comma)?;
                let right_name = self.expect_ident()?;
                self.expect_kind(&TokenKind::RParen)?;
                self.expect_kind(&TokenKind::Semi)?;
                TacticKind::DestructAnd {
                    hyp,
                    left_name,
                    right_name,
                }
            }
            "have" => {
                let name = self.expect_ident()?;
                self.expect_kind(&TokenKind::Colon)?;
                let prop = self.parse_prop()?;
                self.expect_kind(&TokenKind::By)?;
                let proof = self.parse_tactic_block()?;
                if self.at(&TokenKind::Semi) {
                    self.bump();
                }
                TacticKind::Have { name, prop, proof }
            }
            "specialize" => {
                let hyp = self.expect_ident()?;
                let args = self.parse_term_arg_list()?;
                let as_name = if self.at(&TokenKind::As) {
                    self.bump();
                    Some(self.expect_ident()?)
                } else {
                    None
                };
                self.expect_kind(&TokenKind::Semi)?;
                TacticKind::Specialize { hyp, args, as_name }
            }
            "mp" => {
                let imp_hyp = self.expect_ident()?;
                let ant_hyp = self.expect_ident()?;
                let as_name = if self.at(&TokenKind::As) {
                    self.bump();
                    Some(self.expect_ident()?)
                } else {
                    None
                };
                self.expect_kind(&TokenKind::Semi)?;
                TacticKind::Mp {
                    imp_hyp,
                    ant_hyp,
                    as_name,
                }
            }
            "use_lemma" => {
                let name = self.expect_ident()?;
                let args = self.parse_term_arg_list()?;
                let as_name = if self.at(&TokenKind::As) {
                    self.bump();
                    Some(self.expect_ident()?)
                } else {
                    None
                };
                self.expect_kind(&TokenKind::Semi)?;
                TacticKind::UseLemma {
                    name,
                    args,
                    as_name,
                }
            }
            "apply_lemma" => {
                let name = self.expect_ident()?;
                let args = self.parse_term_arg_list()?;
                self.expect_kind(&TokenKind::Semi)?;
                TacticKind::ApplyLemma { name, args }
            }
            "unfold" => {
                let callee = self.parse_callee_ref()?;
                let args = self.parse_term_arg_list()?;
                let mut precond_hyps = Vec::new();
                if self.at_ident("using") {
                    self.bump();
                    if self.at(&TokenKind::LParen) {
                        self.bump();
                        while !self.at(&TokenKind::RParen) {
                            precond_hyps.push(self.expect_ident()?);
                            if self.at(&TokenKind::Comma) {
                                self.bump();
                            } else {
                                break;
                            }
                        }
                        self.expect_kind(&TokenKind::RParen)?;
                    } else {
                        precond_hyps.push(self.expect_ident()?);
                    }
                }
                let mut as_name = None;
                let mut in_hyp = None;
                if self.at(&TokenKind::As) {
                    self.bump();
                    as_name = Some(self.expect_ident()?);
                } else if self.at(&TokenKind::In) {
                    self.bump();
                    in_hyp = Some(self.expect_ident()?);
                }
                self.expect_kind(&TokenKind::Semi)?;
                TacticKind::Unfold {
                    callee,
                    args,
                    precond_hyps,
                    as_name,
                    in_hyp,
                }
            }
            "reduce" => {
                let fresh_hyps = self.parse_optional_using_hyps()?;
                self.expect_kind(&TokenKind::Semi)?;
                TacticKind::Reduce { fresh_hyps }
            }
            "reduce_hyp" => {
                let hyp = self.expect_ident()?;
                let fresh_hyps = self.parse_optional_using_hyps()?;
                self.expect_kind(&TokenKind::Semi)?;
                TacticKind::ReduceHyp { hyp, fresh_hyps }
            }
            "rewrite" => {
                let reverse = if self.at(&TokenKind::LeftArrow) {
                    self.bump();
                    true
                } else {
                    false
                };
                let hyp = self.expect_ident()?;
                let in_hyp = if self.at(&TokenKind::In) {
                    self.bump();
                    Some(self.expect_ident()?)
                } else {
                    None
                };
                self.expect_kind(&TokenKind::Semi)?;
                TacticKind::Rewrite {
                    hyp,
                    reverse,
                    in_hyp,
                }
            }
            "bool_eq_elim" => {
                let hyp = self.expect_ident()?;
                let as_name = if self.at(&TokenKind::As) {
                    self.bump();
                    Some(self.expect_ident()?)
                } else {
                    None
                };
                self.expect_kind(&TokenKind::Semi)?;
                TacticKind::BoolEqElim { hyp, as_name }
            }
            "inject_ctor" => {
                let hyp = self.expect_ident()?;
                let as_name = if self.at(&TokenKind::As) {
                    self.bump();
                    Some(self.expect_ident()?)
                } else {
                    None
                };
                self.expect_kind(&TokenKind::Semi)?;
                TacticKind::InjectCtor { hyp, as_name }
            }
            "checked_pred" => {
                let term = self.parse_term()?;
                let as_name = if self.at(&TokenKind::As) {
                    self.bump();
                    Some(self.expect_ident()?)
                } else {
                    None
                };
                self.expect_kind(&TokenKind::Semi)?;
                TacticKind::CheckedPred { term, as_name }
            }
            "case_split" => {
                let cond = self.parse_term()?;
                let (mut true_hyp, mut false_hyp) = if self.at(&TokenKind::As) {
                    self.bump();
                    self.expect_kind(&TokenKind::LParen)?;
                    let ht = self.expect_ident()?;
                    self.expect_kind(&TokenKind::Comma)?;
                    let hf = self.expect_ident()?;
                    self.expect_kind(&TokenKind::RParen)?;
                    (Some(ht), Some(hf))
                } else {
                    (None, None)
                };
                self.expect_kind(&TokenKind::LBrace)?;
                let mut then_tactics = None;
                let mut else_tactics = None;
                while !self.at(&TokenKind::RBrace) {
                    if self.at(&TokenKind::True) {
                        self.bump();
                        if self.at(&TokenKind::As) {
                            self.bump();
                            true_hyp = Some(self.expect_ident()?);
                        }
                        self.expect_kind(&TokenKind::FatArrow)?;
                        then_tactics = Some(self.parse_tactic_block()?);
                    } else if self.at(&TokenKind::False) {
                        self.bump();
                        if self.at(&TokenKind::As) {
                            self.bump();
                            false_hyp = Some(self.expect_ident()?);
                        }
                        self.expect_kind(&TokenKind::FatArrow)?;
                        else_tactics = Some(self.parse_tactic_block()?);
                    } else {
                        return Err(self.err_here("expected `true` or `false` arm in `case_split`"));
                    }
                    if self.at(&TokenKind::Comma) {
                        self.bump();
                    }
                }
                self.expect_kind(&TokenKind::RBrace)?;
                if self.at(&TokenKind::Semi) {
                    self.bump();
                }
                let then_tactics = then_tactics.ok_or_else(|| {
                    VpfError::at("case_split missing `true` branch", pos.line, pos.column)
                })?;
                let else_tactics = else_tactics.ok_or_else(|| {
                    VpfError::at("case_split missing `false` branch", pos.line, pos.column)
                })?;
                TacticKind::CaseSplit {
                    cond,
                    true_hyp: true_hyp.unwrap_or_else(|| "h_true".to_string()),
                    then_tactics,
                    false_hyp: false_hyp.unwrap_or_else(|| "h_false".to_string()),
                    else_tactics,
                }
            }
            "match_split" => {
                let scrutinee = self.parse_term()?;
                self.expect_kind(&TokenKind::LBrace)?;
                let mut arms = Vec::new();
                while !self.at(&TokenKind::RBrace) {
                    let apos = self.cur_pos();
                    let pattern = self.parse_pattern()?;
                    let eq_hyp_name = if self.at(&TokenKind::As) {
                        self.bump();
                        self.expect_ident()?
                    } else {
                        format!("h_arm_{}", arms.len())
                    };
                    self.expect_kind(&TokenKind::FatArrow)?;
                    let tactics = self.parse_tactic_block()?;
                    arms.push(MatchSplitArmAst {
                        pattern,
                        eq_hyp_name,
                        tactics,
                        pos: apos,
                    });
                    if self.at(&TokenKind::Comma) {
                        self.bump();
                    }
                }
                self.expect_kind(&TokenKind::RBrace)?;
                if self.at(&TokenKind::Semi) {
                    self.bump();
                }
                TacticKind::MatchSplit { scrutinee, arms }
            }
            "list_induct" => {
                let var = self.expect_ident()?;
                self.expect_kind(&TokenKind::LBrace)?;
                let mut base = None;
                let mut step = None;
                while !self.at(&TokenKind::RBrace) {
                    if self.at_ident("base") {
                        self.bump();
                        self.expect_kind(&TokenKind::FatArrow)?;
                        base = Some(self.parse_tactic_block()?);
                    } else if self.at_ident("step") {
                        self.bump();
                        self.expect_kind(&TokenKind::LParen)?;
                        let head_name = self.expect_ident()?;
                        self.expect_kind(&TokenKind::Comma)?;
                        let tail_name = self.expect_ident()?;
                        self.expect_kind(&TokenKind::Comma)?;
                        let ih_name = self.expect_ident()?;
                        self.expect_kind(&TokenKind::RParen)?;
                        self.expect_kind(&TokenKind::FatArrow)?;
                        let body = self.parse_tactic_block()?;
                        step = Some((head_name, tail_name, ih_name, body));
                    } else {
                        return Err(self.err_here("expected `base` or `step` in `list_induct`"));
                    }
                    if self.at(&TokenKind::Comma) {
                        self.bump();
                    }
                }
                self.expect_kind(&TokenKind::RBrace)?;
                if self.at(&TokenKind::Semi) {
                    self.bump();
                }
                let base = base.ok_or_else(|| {
                    VpfError::at("list_induct missing `base` case", pos.line, pos.column)
                })?;
                let (head_name, tail_name, ih_name, step) = step.ok_or_else(|| {
                    VpfError::at("list_induct missing `step` case", pos.line, pos.column)
                })?;
                TacticKind::ListInduct {
                    var,
                    base,
                    head_name,
                    tail_name,
                    ih_name,
                    step,
                }
            }
            "map_induct" => {
                let var = self.expect_ident()?;
                self.expect_kind(&TokenKind::LBrace)?;
                let mut base = None;
                let mut step = None;
                while !self.at(&TokenKind::RBrace) {
                    if self.at_ident("base") {
                        self.bump();
                        self.expect_kind(&TokenKind::FatArrow)?;
                        base = Some(self.parse_tactic_block()?);
                    } else if self.at_ident("step") {
                        self.bump();
                        self.expect_kind(&TokenKind::LParen)?;
                        let rest_name = self.expect_ident()?;
                        self.expect_kind(&TokenKind::Comma)?;
                        let key_name = self.expect_ident()?;
                        self.expect_kind(&TokenKind::Comma)?;
                        let val_name = self.expect_ident()?;
                        self.expect_kind(&TokenKind::Comma)?;
                        let fresh_name = self.expect_ident()?;
                        self.expect_kind(&TokenKind::Comma)?;
                        let ih_name = self.expect_ident()?;
                        self.expect_kind(&TokenKind::RParen)?;
                        self.expect_kind(&TokenKind::FatArrow)?;
                        let body = self.parse_tactic_block()?;
                        step = Some((rest_name, key_name, val_name, fresh_name, ih_name, body));
                    } else {
                        return Err(self.err_here("expected `base` or `step` in `map_induct`"));
                    }
                    if self.at(&TokenKind::Comma) {
                        self.bump();
                    }
                }
                self.expect_kind(&TokenKind::RBrace)?;
                if self.at(&TokenKind::Semi) {
                    self.bump();
                }
                let base = base.ok_or_else(|| {
                    VpfError::at("map_induct missing `base` case", pos.line, pos.column)
                })?;
                let (rest_name, key_name, val_name, fresh_name, ih_name, step) =
                    step.ok_or_else(|| {
                        VpfError::at("map_induct missing `step` case", pos.line, pos.column)
                    })?;
                TacticKind::MapInduct {
                    var,
                    base,
                    rest_name,
                    key_name,
                    val_name,
                    fresh_name,
                    ih_name,
                    step,
                }
            }
            "lia" => {
                let explicit_weights = if self.at(&TokenKind::LBracket) {
                    self.bump();
                    let mut weights = Vec::new();
                    while !self.at(&TokenKind::RBracket) {
                        let h = self.expect_ident()?;
                        self.expect_kind(&TokenKind::Star)?;
                        let neg = if self.at(&TokenKind::Minus) {
                            self.bump();
                            true
                        } else {
                            false
                        };
                        let w = match &self.peek().kind {
                            TokenKind::IntLit(n) => {
                                let mut v = n.clone();
                                self.bump();
                                if neg {
                                    v = -v;
                                }
                                v
                            }
                            other => {
                                return Err(self.err_here(format!(
                                    "expected integer weight in `lia [...]`, found {other:?}"
                                )));
                            }
                        };
                        weights.push((h, w));
                        if self.at(&TokenKind::Comma) {
                            self.bump();
                        } else {
                            break;
                        }
                    }
                    self.expect_kind(&TokenKind::RBracket)?;
                    Some(weights)
                } else {
                    None
                };
                self.expect_kind(&TokenKind::Semi)?;
                TacticKind::Lia { explicit_weights }
            }
            "contradiction" => {
                let hyp_a = self.expect_ident()?;
                let hyp_b = if self.at(&TokenKind::Comma) {
                    self.bump();
                    Some(self.expect_ident()?)
                } else {
                    None
                };
                self.expect_kind(&TokenKind::Semi)?;
                TacticKind::Contradiction { hyp_a, hyp_b }
            }
            other => {
                return Err(VpfError::at(
                    format!("unknown tactic '{other}'"),
                    pos.line,
                    pos.column,
                ));
            }
        };
        Ok(Tactic { kind, pos })
    }

    fn parse_optional_using_hyps(&mut self) -> Result<Vec<String>, VpfError> {
        if !self.at_ident("using") {
            return Ok(Vec::new());
        }
        self.bump();
        let mut hyps = vec![self.expect_ident()?];
        while self.at(&TokenKind::Comma) {
            self.bump();
            hyps.push(self.expect_ident()?);
        }
        Ok(hyps)
    }
}
