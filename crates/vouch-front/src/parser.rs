use crate::ast::*;
use crate::lexer::{Token, TokenKind};
use crate::span::{DiagCode, Diagnostic, Span};

pub struct Parser {
    tokens: Vec<Token>,
    pos: usize,
}

impl Parser {
    pub fn new(tokens: Vec<Token>) -> Self {
        Self { tokens, pos: 0 }
    }

    pub fn parse_file(&mut self) -> Result<FileAst, Diagnostic> {
        let mut items = Vec::new();
        while !self.at(&TokenKind::Eof) {
            items.push(self.parse_item()?);
        }
        Ok(FileAst { items })
    }

    fn peek(&self) -> &Token {
        &self.tokens[self.pos.min(self.tokens.len() - 1)]
    }

    fn peek_nth(&self, offset: usize) -> &Token {
        let idx = (self.pos + offset).min(self.tokens.len() - 1);
        &self.tokens[idx]
    }

    fn at(&self, kind: &TokenKind) -> bool {
        &self.peek().kind == kind
    }

    fn bump(&mut self) -> Token {
        let tok = self.peek().clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn expect(&mut self, expected: &TokenKind, msg: &str) -> Result<Token, Diagnostic> {
        if self.at(expected) {
            Ok(self.bump())
        } else {
            Err(Diagnostic::new(
                DiagCode::E0102ParseError,
                format!("{msg}, found {:?}", self.peek().kind),
                Some(self.peek().span),
            ))
        }
    }

    fn expect_ident(&mut self, msg: &str) -> Result<(String, Span), Diagnostic> {
        match &self.peek().kind {
            TokenKind::Ident(s) => {
                let name = s.clone();
                let span = self.bump().span;
                Ok((name, span))
            }
            _ => Err(Diagnostic::new(
                DiagCode::E0102ParseError,
                format!("{msg}, found {:?}", self.peek().kind),
                Some(self.peek().span),
            )),
        }
    }

    fn parse_optional_version(&mut self) -> Result<Option<String>, Diagnostic> {
        if self.at(&TokenKind::At) {
            self.bump();
            let (ver, _) = self.expect_ident("expected version identifier after '@'")?;
            Ok(Some(ver))
        } else {
            Ok(None)
        }
    }

    fn parse_item(&mut self) -> Result<ItemAst, Diagnostic> {
        let start_span = self.peek().span;

        let mut attr_det: Option<(Determinism, Span)> = None;
        if self.at(&TokenKind::At) {
            let at_tok = self.bump();
            let (attr_name, attr_span) = self.expect_ident("expected attribute name after '@'")?;
            let full_attr_span = at_tok.span.merge(attr_span);
            match attr_name.as_str() {
                "deterministic" => attr_det = Some((Determinism::Deterministic, full_attr_span)),
                "nondet" => attr_det = Some((Determinism::Nondet, full_attr_span)),
                other => {
                    return Err(Diagnostic::new(
                        DiagCode::E0103UnsupportedSyntax,
                        format!("unsupported attribute '@{other}' in S0 scalar subset"),
                        Some(full_attr_span),
                    ));
                }
            }
        }

        let vis = if self.at(&TokenKind::Pub) {
            self.bump();
            Visibility::Public
        } else {
            Visibility::Private
        };

        match &self.peek().kind {
            TokenKind::Contract => {
                let determinism = attr_det
                    .map(|(d, _)| d)
                    .unwrap_or(Determinism::Deterministic);
                self.parse_contract(start_span, determinism, vis)
                    .map(ItemAst::Contract)
            }
            TokenKind::Spec => {
                if let Some((_, attr_span)) = attr_det {
                    return Err(Diagnostic::new(
                        DiagCode::E0102ParseError,
                        "`spec` is always @deterministic and does not take determinism attributes",
                        Some(attr_span),
                    ));
                }
                self.parse_spec(start_span, vis).map(ItemAst::Spec)
            }
            TokenKind::Total | TokenKind::Pure | TokenKind::Fn => {
                if let Some((_, attr_span)) = attr_det {
                    return Err(Diagnostic::new(
                        DiagCode::E0102ParseError,
                        "determinism attributes belong on `contract`, not `fn`",
                        Some(attr_span),
                    ));
                }
                self.parse_fn(start_span, vis).map(ItemAst::Function)
            }
            TokenKind::Law => {
                if vis == Visibility::Public || attr_det.is_some() {
                    return Err(Diagnostic::new(
                        DiagCode::E0102ParseError,
                        "`law` does not take visibility or determinism attributes",
                        Some(start_span),
                    ));
                }
                self.parse_law(start_span).map(ItemAst::Law)
            }
            TokenKind::Decision => {
                if vis == Visibility::Public || attr_det.is_some() {
                    return Err(Diagnostic::new(
                        DiagCode::E0102ParseError,
                        "`decision` does not take visibility or determinism attributes",
                        Some(start_span),
                    ));
                }
                self.parse_decision(start_span).map(ItemAst::Decision)
            }
            _ => Err(Diagnostic::new(
                DiagCode::E0102ParseError,
                format!(
                    "expected top-level item (`contract`, `spec`, `fn`, `law`, `decision`), found {:?}",
                    self.peek().kind
                ),
                Some(self.peek().span),
            )),
        }
    }

    fn parse_params(&mut self) -> Result<Vec<ParamAst>, Diagnostic> {
        self.expect(&TokenKind::LParen, "expected '(' to start parameter list")?;
        let mut params = Vec::new();
        while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
            let (name, name_span) = self.expect_ident("expected parameter name")?;
            self.expect(&TokenKind::Colon, "expected ':' after parameter name")?;
            let ty = self.parse_type()?;
            let span = name_span.merge(ty.span);
            params.push(ParamAst {
                name,
                name_span,
                ty,
                span,
            });
            if self.at(&TokenKind::Comma) {
                self.bump();
            } else {
                break;
            }
        }
        self.expect(&TokenKind::RParen, "expected ')' after parameter list")?;
        Ok(params)
    }

    fn parse_type(&mut self) -> Result<TypeAst, Diagnostic> {
        let (name, span) = self.expect_ident("expected type name")?;
        if self.at(&TokenKind::Lt) {
            return Err(Diagnostic::new(
                DiagCode::E0103UnsupportedSyntax,
                format!(
                    "generic container type '{name}<...>' is scheduled for S0.3 (not enabled in S0.1/S0.2 scalar subset)"
                ),
                Some(span),
            ));
        }
        Ok(TypeAst { name, span })
    }

    fn parse_contract(
        &mut self,
        start_span: Span,
        determinism: Determinism,
        vis: Visibility,
    ) -> Result<ContractAst, Diagnostic> {
        self.expect(&TokenKind::Contract, "expected 'contract'")?;
        let (name, name_span) = self.expect_ident("expected contract name")?;
        let version = self.parse_optional_version()?;
        let params = self.parse_params()?;
        self.expect(&TokenKind::Arrow, "expected '->' and return type")?;
        let ret_ty = self.parse_type()?;

        let mut end_span = ret_ty.span;
        let mut requires = Vec::new();
        let mut ensures = Vec::new();

        loop {
            if self.at(&TokenKind::Requires) {
                self.bump();
                let req = self.parse_expr()?;
                end_span = req.span();
                if self.at(&TokenKind::Semi) {
                    end_span = self.bump().span;
                }
                requires.push(req);
            } else if self.at(&TokenKind::Ensures) {
                let ens_tok = self.bump();
                self.expect(
                    &TokenKind::Pipe,
                    "expected '|result|' binder after 'ensures'",
                )?;
                let (binder, binder_span) =
                    self.expect_ident("expected result binder name inside '|...|'")?;
                self.expect(&TokenKind::Pipe, "expected closing '|' after binder")?;
                let expr = self.parse_expr()?;
                let mut span = ens_tok.span.merge(expr.span());
                if self.at(&TokenKind::Semi) {
                    span = span.merge(self.bump().span);
                }
                end_span = span;
                ensures.push(EnsuresAst {
                    binder,
                    binder_span,
                    expr,
                    span,
                });
            } else {
                break;
            }
        }

        Ok(ContractAst {
            determinism,
            vis,
            name,
            name_span,
            version,
            params,
            ret_ty,
            requires,
            ensures,
            span: start_span.merge(end_span),
        })
    }

    fn parse_spec(&mut self, start_span: Span, vis: Visibility) -> Result<SpecAst, Diagnostic> {
        self.expect(&TokenKind::Spec, "expected 'spec'")?;
        let (name, name_span) = self.expect_ident("expected spec name")?;
        let version = self.parse_optional_version()?;
        let params = self.parse_params()?;
        self.expect(&TokenKind::Arrow, "expected '->' and return type")?;
        let ret_ty = self.parse_type()?;

        let mut requires = Vec::new();
        while self.at(&TokenKind::Requires) {
            self.bump();
            let req = self.parse_expr()?;
            if self.at(&TokenKind::Semi) {
                self.bump();
            }
            requires.push(req);
        }

        let body = self.parse_block_expr()?;
        let span = start_span.merge(body.span());
        Ok(SpecAst {
            vis,
            name,
            name_span,
            version,
            params,
            ret_ty,
            requires,
            body,
            span,
        })
    }

    fn parse_fn(&mut self, start_span: Span, vis: Visibility) -> Result<FnAst, Diagnostic> {
        let flavor = if self.at(&TokenKind::Total) {
            self.bump();
            FnFlavor::Total
        } else if self.at(&TokenKind::Pure) {
            self.bump();
            FnFlavor::Pure
        } else {
            FnFlavor::Plain
        };
        self.expect(&TokenKind::Fn, "expected 'fn'")?;
        let (name, name_span) = self.expect_ident("expected function name")?;
        let version = self.parse_optional_version()?;
        let params = self.parse_params()?;
        self.expect(&TokenKind::Arrow, "expected '->' and return type")?;
        let ret_ty = self.parse_type()?;

        let implements = if self.at(&TokenKind::Implements) {
            let imp_tok = self.bump();
            let (cname, cspan) = self.expect_ident("expected contract name after 'implements'")?;
            let ver = self.parse_optional_version()?;
            if let TokenKind::Ident(kw) = &self.peek().kind
                && kw == "via"
            {
                return Err(Diagnostic::new(
                    DiagCode::E0103UnsupportedSyntax,
                    "`implements ... via` state observation is scheduled for S1",
                    Some(self.peek().span),
                ));
            }
            Some(ImplementsAst {
                contract_name: cname,
                version: ver,
                span: imp_tok.span.merge(cspan),
            })
        } else {
            None
        };

        let mut requires = Vec::new();
        while self.at(&TokenKind::Requires) {
            self.bump();
            let req = self.parse_expr()?;
            if self.at(&TokenKind::Semi) {
                self.bump();
            }
            requires.push(req);
        }

        let body = self.parse_block_expr()?;
        let span = start_span.merge(body.span());
        Ok(FnAst {
            vis,
            flavor,
            name,
            name_span,
            version,
            params,
            ret_ty,
            implements,
            requires,
            body,
            span,
        })
    }

    fn parse_law(&mut self, start_span: Span) -> Result<LawAst, Diagnostic> {
        self.expect(&TokenKind::Law, "expected 'law'")?;
        let (name, name_span) = self.expect_ident("expected law name")?;
        let params = self.parse_params()?;
        self.expect(&TokenKind::For, "expected 'for <contract>' in law")?;
        let (target_contract, target_span) =
            self.expect_ident("expected target contract name after 'for'")?;
        let target_version = self.parse_optional_version()?;

        let mut requires = Vec::new();
        while self.at(&TokenKind::Requires) {
            self.bump();
            let req = self.parse_expr()?;
            if self.at(&TokenKind::Semi) {
                self.bump();
            }
            requires.push(req);
        }

        let body = self.parse_block_expr()?;
        let span = start_span.merge(body.span());
        Ok(LawAst {
            name,
            name_span,
            params,
            target_contract,
            target_version,
            target_span,
            requires,
            body,
            span,
        })
    }

    fn parse_decision(&mut self, start_span: Span) -> Result<DecisionAst, Diagnostic> {
        self.expect(&TokenKind::Decision, "expected 'decision'")?;
        let (name, name_span) = self.expect_ident("expected decision ID")?;
        self.expect(&TokenKind::For, "expected 'for <contract>' in decision")?;
        let (target_contract, target_span) =
            self.expect_ident("expected target contract name after 'for'")?;
        let target_version = self.parse_optional_version()?;
        self.expect(&TokenKind::LBrace, "expected '{' in decision body")?;

        let mut inputs: Option<Vec<ExprAst>> = None;
        let mut expect: Option<ExprAst> = None;
        let mut rationale: Option<String> = None;

        while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof) {
            let (field, fspan) =
                self.expect_ident("expected field (`input`, `expect`, `rationale`)")?;
            self.expect(&TokenKind::Colon, "expected ':' after decision field")?;
            match field.as_str() {
                "input" => {
                    if self.at(&TokenKind::LParen) {
                        self.bump();
                        let mut list = Vec::new();
                        while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
                            list.push(self.parse_expr()?);
                            if self.at(&TokenKind::Comma) {
                                self.bump();
                            } else {
                                break;
                            }
                        }
                        self.expect(&TokenKind::RParen, "expected ')' after decision input")?;
                        inputs = Some(list);
                    } else {
                        inputs = Some(vec![self.parse_expr()?]);
                    }
                }
                "expect" => {
                    expect = Some(self.parse_expr()?);
                }
                "rationale" => match &self.peek().kind {
                    TokenKind::StringLit(s) => {
                        rationale = Some(s.clone());
                        self.bump();
                    }
                    _ => {
                        return Err(Diagnostic::new(
                            DiagCode::E0102ParseError,
                            "expected string literal for `rationale`",
                            Some(self.peek().span),
                        ));
                    }
                },
                other => {
                    return Err(Diagnostic::new(
                        DiagCode::E0102ParseError,
                        format!("unknown decision field '{other}'"),
                        Some(fspan),
                    ));
                }
            }
            if self.at(&TokenKind::Comma) {
                self.bump();
            }
        }
        let end_tok = self.expect(&TokenKind::RBrace, "expected '}' closing decision")?;

        let inputs = inputs.ok_or_else(|| {
            Diagnostic::new(
                DiagCode::E0102ParseError,
                "decision missing `input:` field",
                Some(start_span.merge(end_tok.span)),
            )
        })?;
        let expect = expect.ok_or_else(|| {
            Diagnostic::new(
                DiagCode::E0102ParseError,
                "decision missing `expect:` field",
                Some(start_span.merge(end_tok.span)),
            )
        })?;

        Ok(DecisionAst {
            name,
            name_span,
            target_contract,
            target_version,
            target_span,
            inputs,
            expect,
            rationale,
            span: start_span.merge(end_tok.span),
        })
    }

    fn parse_block_expr(&mut self) -> Result<ExprAst, Diagnostic> {
        let lbrace = self.expect(&TokenKind::LBrace, "expected '{'")?;
        let mut stmts = Vec::new();
        let mut tail: Option<Box<ExprAst>> = None;

        while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof) {
            if self.at(&TokenKind::Let) {
                let let_tok = self.bump();
                let mutable = if self.at(&TokenKind::Mut) {
                    self.bump();
                    true
                } else {
                    false
                };
                let (name, name_span) = self.expect_ident("expected variable name after 'let'")?;
                let ty = if self.at(&TokenKind::Colon) {
                    self.bump();
                    Some(self.parse_type()?)
                } else {
                    None
                };
                self.expect(&TokenKind::Eq, "expected '=' in let binding")?;
                let value = self.parse_expr()?;
                let semi = self.expect(&TokenKind::Semi, "expected ';' after let binding")?;
                stmts.push(StmtAst::Let {
                    mutable,
                    name,
                    name_span,
                    ty,
                    value,
                    span: let_tok.span.merge(semi.span),
                });
                continue;
            }

            // Assignment `ident = expr;`
            if matches!(self.peek().kind, TokenKind::Ident(_))
                && self.peek_nth(1).kind == TokenKind::Eq
            {
                let (name, name_span) = self.expect_ident("expected variable name")?;
                self.bump(); // `=`
                let value = self.parse_expr()?;
                let semi = self.expect(&TokenKind::Semi, "expected ';' after assignment")?;
                stmts.push(StmtAst::Assign {
                    name,
                    name_span,
                    value,
                    span: name_span.merge(semi.span),
                });
                continue;
            }

            let expr = self.parse_expr()?;
            if self.at(&TokenKind::Semi) {
                let semi = self.bump();
                let span = expr.span().merge(semi.span);
                stmts.push(StmtAst::Expr { expr, span });
            } else if self.at(&TokenKind::RBrace) {
                tail = Some(Box::new(expr));
                break;
            } else if matches!(expr, ExprAst::If { .. } | ExprAst::Block { .. }) {
                let span = expr.span();
                stmts.push(StmtAst::Expr { expr, span });
            } else {
                return Err(Diagnostic::new(
                    DiagCode::E0102ParseError,
                    format!("expected ';' or '}}', found {:?}", self.peek().kind),
                    Some(self.peek().span),
                ));
            }
        }

        let rbrace = self.expect(&TokenKind::RBrace, "expected '}'")?;
        Ok(ExprAst::Block {
            stmts,
            tail,
            span: lbrace.span.merge(rbrace.span),
        })
    }

    pub fn parse_expr(&mut self) -> Result<ExprAst, Diagnostic> {
        if self.at(&TokenKind::Return) {
            let ret_tok = self.bump();
            let val = self.parse_expr()?;
            let span = ret_tok.span.merge(val.span());
            return Ok(ExprAst::Return {
                value: Box::new(val),
                span,
            });
        }
        self.parse_or()
    }

    fn parse_or(&mut self) -> Result<ExprAst, Diagnostic> {
        let mut lhs = self.parse_and()?;
        while self.at(&TokenKind::OrOr) {
            self.bump();
            let rhs = self.parse_and()?;
            let span = lhs.span().merge(rhs.span());
            lhs = ExprAst::Binary {
                op: BinOp::Or,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<ExprAst, Diagnostic> {
        let mut lhs = self.parse_cmp()?;
        while self.at(&TokenKind::AndAnd) {
            self.bump();
            let rhs = self.parse_cmp()?;
            let span = lhs.span().merge(rhs.span());
            lhs = ExprAst::Binary {
                op: BinOp::And,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self) -> Result<ExprAst, Diagnostic> {
        let lhs = self.parse_add()?;
        let op = match &self.peek().kind {
            TokenKind::EqEq => Some(BinOp::Eq),
            TokenKind::BangEq => Some(BinOp::Ne),
            TokenKind::Lt => Some(BinOp::Lt),
            TokenKind::Le => Some(BinOp::Le),
            TokenKind::Gt => Some(BinOp::Gt),
            TokenKind::Ge => Some(BinOp::Ge),
            _ => None,
        };
        if let Some(op) = op {
            self.bump();
            let rhs = self.parse_add()?;
            if matches!(
                self.peek().kind,
                TokenKind::EqEq
                    | TokenKind::BangEq
                    | TokenKind::Lt
                    | TokenKind::Le
                    | TokenKind::Gt
                    | TokenKind::Ge
            ) {
                return Err(Diagnostic::new(
                    DiagCode::E0102ParseError,
                    "chained comparison operators require explicit '&&'",
                    Some(self.peek().span),
                ));
            }
            let span = lhs.span().merge(rhs.span());
            Ok(ExprAst::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            })
        } else {
            Ok(lhs)
        }
    }

    fn parse_add(&mut self) -> Result<ExprAst, Diagnostic> {
        let mut lhs = self.parse_mul()?;
        loop {
            let op = match &self.peek().kind {
                TokenKind::Plus => Some(BinOp::Add),
                TokenKind::Minus => Some(BinOp::Sub),
                _ => None,
            };
            if let Some(op) = op {
                self.bump();
                let rhs = self.parse_mul()?;
                let span = lhs.span().merge(rhs.span());
                lhs = ExprAst::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                    span,
                };
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<ExprAst, Diagnostic> {
        let mut lhs = self.parse_unary()?;
        loop {
            let op = match &self.peek().kind {
                TokenKind::Star => Some(BinOp::Mul),
                TokenKind::Slash => Some(BinOp::Div),
                TokenKind::Percent => Some(BinOp::Mod),
                _ => None,
            };
            if let Some(op) = op {
                self.bump();
                let rhs = self.parse_unary()?;
                let span = lhs.span().merge(rhs.span());
                lhs = ExprAst::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                    span,
                };
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<ExprAst, Diagnostic> {
        if self.at(&TokenKind::Minus) {
            let tok = self.bump();
            let inner = self.parse_unary()?;
            let span = tok.span.merge(inner.span());
            return Ok(ExprAst::Unary {
                op: UnaryOp::Neg,
                expr: Box::new(inner),
                span,
            });
        }
        if self.at(&TokenKind::Bang) {
            let tok = self.bump();
            let inner = self.parse_unary()?;
            let span = tok.span.merge(inner.span());
            return Ok(ExprAst::Unary {
                op: UnaryOp::Not,
                expr: Box::new(inner),
                span,
            });
        }
        self.parse_primary()
    }

    fn parse_primary(&mut self) -> Result<ExprAst, Diagnostic> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::IntLit(n) => {
                self.bump();
                Ok(ExprAst::IntLit {
                    value: n,
                    span: tok.span,
                })
            }
            TokenKind::U64Lit(u) => {
                self.bump();
                Ok(ExprAst::U64Lit {
                    value: u,
                    span: tok.span,
                })
            }
            TokenKind::True => {
                self.bump();
                Ok(ExprAst::BoolLit {
                    value: true,
                    span: tok.span,
                })
            }
            TokenKind::False => {
                self.bump();
                Ok(ExprAst::BoolLit {
                    value: false,
                    span: tok.span,
                })
            }
            TokenKind::LParen => {
                self.bump();
                let expr = self.parse_expr()?;
                let rparen = self.expect(&TokenKind::RParen, "expected ')'")?;
                // Preserve inner expr, updating outer span only if helpful
                let _ = tok.span.merge(rparen.span);
                Ok(expr)
            }
            TokenKind::LBrace => self.parse_block_expr(),
            TokenKind::If => self.parse_if_expr(),
            TokenKind::Ident(name) => {
                self.bump();
                if self.at(&TokenKind::LParen) {
                    self.bump();
                    let mut args = Vec::new();
                    while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
                        args.push(self.parse_expr()?);
                        if self.at(&TokenKind::Comma) {
                            self.bump();
                        } else {
                            break;
                        }
                    }
                    let rparen = self.expect(&TokenKind::RParen, "expected ')' after arguments")?;
                    Ok(ExprAst::Call {
                        callee: name,
                        callee_span: tok.span,
                        args,
                        span: tok.span.merge(rparen.span),
                    })
                } else {
                    Ok(ExprAst::Var {
                        name,
                        span: tok.span,
                    })
                }
            }
            _ => Err(Diagnostic::new(
                DiagCode::E0102ParseError,
                format!("expected expression, found {:?}", tok.kind),
                Some(tok.span),
            )),
        }
    }

    fn parse_if_expr(&mut self) -> Result<ExprAst, Diagnostic> {
        let if_tok = self.expect(&TokenKind::If, "expected 'if'")?;
        let cond = self.parse_expr()?;
        let then_branch = self.parse_block_expr()?;
        if self.at(&TokenKind::Else) {
            self.bump();
            let else_branch = if self.at(&TokenKind::If) {
                self.parse_if_expr()?
            } else {
                self.parse_block_expr()?
            };
            let span = if_tok.span.merge(else_branch.span());
            Ok(ExprAst::If {
                cond: Box::new(cond),
                then_branch: Box::new(then_branch),
                else_branch: Some(Box::new(else_branch)),
                span,
            })
        } else {
            let span = if_tok.span.merge(then_branch.span());
            Ok(ExprAst::If {
                cond: Box::new(cond),
                then_branch: Box::new(then_branch),
                else_branch: None,
                span,
            })
        }
    }
}
