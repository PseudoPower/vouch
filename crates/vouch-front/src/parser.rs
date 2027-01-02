use num_traits::ToPrimitive;

use crate::ast::*;
use crate::lexer::{Token, TokenKind};
use crate::span::{DiagCode, Diagnostic, Span};

pub struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    allow_brace_lit: bool,
}

impl Parser {
    pub fn new(tokens: Vec<Token>) -> Self {
        Self {
            tokens,
            pos: 0,
            allow_brace_lit: true,
        }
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

    fn parse_ident_path(&mut self, msg: &str) -> Result<(Vec<String>, String, Span), Diagnostic> {
        let (first, first_span) = self.expect_ident(msg)?;
        let mut prefix = Vec::new();
        let mut current = first;
        let mut end_span = first_span;
        while self.at(&TokenKind::ColonColon) {
            self.bump();
            let (next, next_span) = self.expect_ident("expected identifier after '::' in path")?;
            prefix.push(current);
            current = next;
            end_span = next_span;
        }
        Ok((prefix, current, first_span.merge(end_span)))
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

    fn parse_verify_attr(
        &mut self,
        at_span: Span,
        name_span: Span,
    ) -> Result<VerifyAttrAst, Diagnostic> {
        if !self.at(&TokenKind::LParen) {
            return Err(Diagnostic::new(
                DiagCode::E0216InvalidVerifyAttr,
                format!(
                    "`@verify` requires parenthesized arguments `(witness = <fn>, fallback = <fn>)`, found {:?}",
                    self.peek().kind
                ),
                Some(at_span.merge(name_span)),
            ));
        }
        self.bump();
        let mut entries = Vec::new();
        while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
            let (key, key_span) =
                self.expect_ident("expected `@verify` attribute key (`witness` or `fallback`)")?;
            self.expect(&TokenKind::Eq, "expected '=' after `@verify` attribute key")?;
            let (prefix, last, value_span) = self.parse_ident_path(
                "expected function identifier after '=' in `@verify` attribute",
            )?;
            let value = if prefix.is_empty() {
                last
            } else {
                format!("{}::{last}", prefix.join("::"))
            };
            let entry_span = key_span.merge(value_span);
            entries.push(VerifyAttrEntryAst {
                key,
                key_span,
                value,
                value_span,
                span: entry_span,
            });
            if self.at(&TokenKind::Comma) {
                self.bump();
            } else {
                break;
            }
        }
        let rp = self.expect(
            &TokenKind::RParen,
            "expected ')' closing `@verify(...)` attribute",
        )?;
        Ok(VerifyAttrAst {
            entries,
            span: at_span.merge(rp.span),
        })
    }

    fn parse_item(&mut self) -> Result<ItemAst, Diagnostic> {
        let start_span = self.peek().span;

        let mut attr_det: Option<(Determinism, Span)> = None;
        let mut attr_verify: Option<VerifyAttrAst> = None;
        while self.at(&TokenKind::At) {
            let at_tok = self.bump();
            let (attr_name, attr_span) = self.expect_ident("expected attribute name after '@'")?;
            let full_attr_span = at_tok.span.merge(attr_span);
            match attr_name.as_str() {
                "deterministic" => {
                    if attr_det.is_some() {
                        return Err(Diagnostic::new(
                            DiagCode::E0102ParseError,
                            "duplicate determinism attribute on item",
                            Some(full_attr_span),
                        ));
                    }
                    attr_det = Some((Determinism::Deterministic, full_attr_span));
                }
                "nondet" => {
                    if attr_det.is_some() {
                        return Err(Diagnostic::new(
                            DiagCode::E0102ParseError,
                            "duplicate determinism attribute on item",
                            Some(full_attr_span),
                        ));
                    }
                    attr_det = Some((Determinism::Nondet, full_attr_span));
                }
                "verify" => {
                    let parsed = self.parse_verify_attr(at_tok.span, attr_span)?;
                    if attr_verify.is_some() {
                        return Err(Diagnostic::new(
                            DiagCode::E0216InvalidVerifyAttr,
                            "duplicate `@verify` attribute on item",
                            Some(parsed.span),
                        ));
                    }
                    attr_verify = Some(parsed);
                }
                other => {
                    return Err(Diagnostic::new(
                        DiagCode::E0103UnsupportedSyntax,
                        format!("unsupported attribute '@{other}'"),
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
            TokenKind::Mod => {
                if let Some(v) = attr_verify {
                    return Err(Diagnostic::new(
                        DiagCode::E0216InvalidVerifyAttr,
                        "`@verify` attribute is only allowed on candidate `fn` declarations, not `mod`",
                        Some(v.span),
                    ));
                }
                if let Some((_, s)) = attr_det {
                    return Err(Diagnostic::new(
                        DiagCode::E0102ParseError,
                        "`mod` does not take determinism attributes",
                        Some(s),
                    ));
                }
                self.parse_mod_decl(start_span, vis).map(ItemAst::Mod)
            }
            TokenKind::Use => {
                if let Some(v) = attr_verify {
                    return Err(Diagnostic::new(
                        DiagCode::E0216InvalidVerifyAttr,
                        "`@verify` attribute is only allowed on candidate `fn` declarations, not `use`",
                        Some(v.span),
                    ));
                }
                if let Some((_, s)) = attr_det {
                    return Err(Diagnostic::new(
                        DiagCode::E0102ParseError,
                        "`use` does not take determinism attributes",
                        Some(s),
                    ));
                }
                self.parse_use_decl(start_span, vis).map(ItemAst::Use)
            }
            TokenKind::Type => {
                if let Some(v) = attr_verify {
                    return Err(Diagnostic::new(
                        DiagCode::E0216InvalidVerifyAttr,
                        "`@verify` attribute is only allowed on candidate `fn` declarations, not `type`",
                        Some(v.span),
                    ));
                }
                if let Some((_, s)) = attr_det {
                    return Err(Diagnostic::new(
                        DiagCode::E0102ParseError,
                        "`type` alias does not take determinism attributes",
                        Some(s),
                    ));
                }
                self.parse_type_alias(start_span, vis)
                    .map(ItemAst::TypeAlias)
            }
            TokenKind::Struct => {
                if let Some(v) = attr_verify {
                    return Err(Diagnostic::new(
                        DiagCode::E0216InvalidVerifyAttr,
                        "`@verify` attribute is only allowed on candidate `fn` declarations, not `struct`",
                        Some(v.span),
                    ));
                }
                if let Some((_, s)) = attr_det {
                    return Err(Diagnostic::new(
                        DiagCode::E0102ParseError,
                        "`struct` does not take determinism attributes",
                        Some(s),
                    ));
                }
                self.parse_struct_decl(start_span, vis).map(ItemAst::Struct)
            }
            TokenKind::Enum => {
                if let Some(v) = attr_verify {
                    return Err(Diagnostic::new(
                        DiagCode::E0216InvalidVerifyAttr,
                        "`@verify` attribute is only allowed on candidate `fn` declarations, not `enum`",
                        Some(v.span),
                    ));
                }
                if let Some((_, s)) = attr_det {
                    return Err(Diagnostic::new(
                        DiagCode::E0102ParseError,
                        "`enum` does not take determinism attributes",
                        Some(s),
                    ));
                }
                self.parse_enum_decl(start_span, vis).map(ItemAst::Enum)
            }
            TokenKind::Contract => {
                if let Some(v) = attr_verify {
                    return Err(Diagnostic::new(
                        DiagCode::E0216InvalidVerifyAttr,
                        "`@verify` attribute is only allowed on candidate `fn` declarations, not `contract`",
                        Some(v.span),
                    ));
                }
                let determinism = attr_det
                    .map(|(d, _)| d)
                    .unwrap_or(Determinism::Deterministic);
                self.parse_contract(start_span, determinism, vis)
                    .map(ItemAst::Contract)
            }
            TokenKind::Spec => {
                if let Some(v) = attr_verify {
                    return Err(Diagnostic::new(
                        DiagCode::E0216InvalidVerifyAttr,
                        "`@verify` attribute is only allowed on candidate `fn` declarations, not `spec`",
                        Some(v.span),
                    ));
                }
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
                self.parse_fn(start_span, vis, attr_verify)
                    .map(ItemAst::Function)
            }
            TokenKind::Law => {
                if let Some(v) = attr_verify {
                    return Err(Diagnostic::new(
                        DiagCode::E0216InvalidVerifyAttr,
                        "`@verify` attribute is only allowed on candidate `fn` declarations, not `law`",
                        Some(v.span),
                    ));
                }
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
                if let Some(v) = attr_verify {
                    return Err(Diagnostic::new(
                        DiagCode::E0216InvalidVerifyAttr,
                        "`@verify` attribute is only allowed on candidate `fn` declarations, not `decision`",
                        Some(v.span),
                    ));
                }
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
                    "expected top-level item (`mod`, `use`, `type`, `struct`, `enum`, `contract`, `spec`, `fn`, `law`, `decision`), found {:?}",
                    self.peek().kind
                ),
                Some(self.peek().span),
            )),
        }
    }

    fn parse_mod_decl(
        &mut self,
        start_span: Span,
        vis: Visibility,
    ) -> Result<ModDeclAst, Diagnostic> {
        self.expect(&TokenKind::Mod, "expected 'mod'")?;
        let (name, name_span) = self.expect_ident("expected module name after `mod`")?;
        if self.at(&TokenKind::Semi) {
            let semi = self.bump();
            return Ok(ModDeclAst {
                vis,
                name,
                name_span,
                items: None,
                span: start_span.merge(semi.span),
            });
        }
        if self.at(&TokenKind::LBrace) {
            self.bump();
            let mut items = Vec::new();
            while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof) {
                items.push(self.parse_item()?);
            }
            let rb = self.expect(&TokenKind::RBrace, "expected '}' closing inline module")?;
            return Ok(ModDeclAst {
                vis,
                name,
                name_span,
                items: Some(items),
                span: start_span.merge(rb.span),
            });
        }
        Err(Diagnostic::new(
            DiagCode::E0102ParseError,
            format!(
                "expected '{{' or ';' after module name '{name}', found {:?}",
                self.peek().kind
            ),
            Some(self.peek().span),
        ))
    }

    fn parse_use_decl(
        &mut self,
        start_span: Span,
        vis: Visibility,
    ) -> Result<UseDeclAst, Diagnostic> {
        self.expect(&TokenKind::Use, "expected 'use'")?;
        let mut path = vec![self.expect_ident("expected module or item name after `use`")?];
        let mut group: Option<Vec<UseItemAst>> = None;
        let mut alias: Option<(String, Span)> = None;

        while self.at(&TokenKind::ColonColon) {
            self.bump();
            if self.at(&TokenKind::Star) {
                let star = self.bump();
                return Err(Diagnostic::new(
                    DiagCode::E0103UnsupportedSyntax,
                    "wildcard `use ...::*` imports are not supported; import items explicitly",
                    Some(star.span),
                ));
            }
            if self.at(&TokenKind::LBrace) {
                let lb = self.bump();
                let mut items = Vec::new();
                while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof) {
                    if self.at(&TokenKind::Star) {
                        let star = self.bump();
                        return Err(Diagnostic::new(
                            DiagCode::E0103UnsupportedSyntax,
                            "wildcard `use ...::*` imports are not supported; import items explicitly",
                            Some(star.span),
                        ));
                    }
                    let (iname, ispan) =
                        self.expect_ident("expected item name inside `use { ... }`")?;
                    if self.at(&TokenKind::ColonColon) {
                        return Err(Diagnostic::new(
                            DiagCode::E0103UnsupportedSyntax,
                            "nested path trees inside `use { ... }` are not supported; use separate `use` declarations",
                            Some(self.peek().span),
                        ));
                    }
                    let item_alias = if self.at(&TokenKind::As) {
                        self.bump();
                        Some(self.expect_ident("expected alias name after `as`")?)
                    } else {
                        None
                    };
                    let end = item_alias.as_ref().map(|(_, s)| *s).unwrap_or(ispan);
                    items.push(UseItemAst {
                        name: iname,
                        name_span: ispan,
                        alias: item_alias,
                        span: ispan.merge(end),
                    });
                    if self.at(&TokenKind::Comma) {
                        self.bump();
                    } else {
                        break;
                    }
                }
                let rb = self.expect(&TokenKind::RBrace, "expected '}' closing `use { ... }`")?;
                if items.is_empty() {
                    return Err(Diagnostic::new(
                        DiagCode::E0102ParseError,
                        "empty import group `use ...::{}` is not allowed",
                        Some(lb.span.merge(rb.span)),
                    ));
                }
                group = Some(items);
                break;
            }
            path.push(self.expect_ident("expected identifier after '::' in `use` path")?);
        }

        if group.is_none() && self.at(&TokenKind::As) {
            self.bump();
            alias = Some(self.expect_ident("expected alias name after `as`")?);
        }
        let semi = self.expect(&TokenKind::Semi, "expected ';' after `use` declaration")?;
        let tree = match group {
            Some(items) => UseTreeAst::Group {
                prefix: path,
                items,
            },
            None => UseTreeAst::Single { path, alias },
        };
        Ok(UseDeclAst {
            vis,
            tree,
            span: start_span.merge(semi.span),
        })
    }

    fn parse_type_alias(
        &mut self,
        start_span: Span,
        vis: Visibility,
    ) -> Result<TypeAliasAst, Diagnostic> {
        self.expect(&TokenKind::Type, "expected 'type'")?;
        let (name, name_span) = self.expect_ident("expected type alias name")?;
        self.expect(&TokenKind::Eq, "expected '=' in type alias")?;
        let target = self.parse_type()?;
        let mut end = target.span();
        if self.at(&TokenKind::Semi) {
            end = self.bump().span;
        }
        Ok(TypeAliasAst {
            vis,
            name,
            name_span,
            target,
            span: start_span.merge(end),
        })
    }

    fn parse_struct_decl(
        &mut self,
        start_span: Span,
        vis: Visibility,
    ) -> Result<StructDeclAst, Diagnostic> {
        self.expect(&TokenKind::Struct, "expected 'struct'")?;
        let (name, name_span) = self.expect_ident("expected struct name")?;
        self.expect(&TokenKind::LBrace, "expected '{' in struct declaration")?;
        let mut fields = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof) {
            if self.at(&TokenKind::Pub) {
                self.bump();
            }
            let (fname, fspan) = self.expect_ident("expected struct field name")?;
            self.expect(&TokenKind::Colon, "expected ':' after field name")?;
            let fty = self.parse_type()?;
            fields.push(FieldDeclAst {
                name: fname,
                name_span: fspan,
                span: fspan.merge(fty.span()),
                ty: fty,
            });
            if self.at(&TokenKind::Comma) {
                self.bump();
            } else {
                break;
            }
        }
        let end_tok = self.expect(&TokenKind::RBrace, "expected '}' closing struct")?;
        Ok(StructDeclAst {
            vis,
            name,
            name_span,
            fields,
            span: start_span.merge(end_tok.span),
        })
    }

    fn parse_enum_decl(
        &mut self,
        start_span: Span,
        vis: Visibility,
    ) -> Result<EnumDeclAst, Diagnostic> {
        self.expect(&TokenKind::Enum, "expected 'enum'")?;
        let (name, name_span) = self.expect_ident("expected enum name")?;
        self.expect(&TokenKind::LBrace, "expected '{' in enum declaration")?;
        let mut variants = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof) {
            let (vname, vspan) = self.expect_ident("expected enum variant name")?;
            let mut end = vspan;
            let payload = if self.at(&TokenKind::LParen) {
                let lp = self.bump();
                let mut ptys = Vec::new();
                while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
                    ptys.push(self.parse_type()?);
                    if self.at(&TokenKind::Comma) {
                        self.bump();
                    } else {
                        break;
                    }
                }
                let rp = self.expect(&TokenKind::RParen, "expected ')' in enum variant")?;
                end = rp.span;
                if ptys.len() == 1 {
                    Some(ptys.into_iter().next().unwrap())
                } else {
                    Some(TypeAst::Tuple {
                        elems: ptys,
                        span: lp.span.merge(rp.span),
                    })
                }
            } else {
                None
            };
            variants.push(VariantDeclAst {
                name: vname,
                name_span: vspan,
                payload,
                span: vspan.merge(end),
            });
            if self.at(&TokenKind::Comma) {
                self.bump();
            } else {
                break;
            }
        }
        let end_tok = self.expect(&TokenKind::RBrace, "expected '}' closing enum")?;
        Ok(EnumDeclAst {
            vis,
            name,
            name_span,
            variants,
            span: start_span.merge(end_tok.span),
        })
    }

    fn parse_params(&mut self) -> Result<Vec<ParamAst>, Diagnostic> {
        self.expect(&TokenKind::LParen, "expected '(' to start parameter list")?;
        let mut params = Vec::new();
        while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
            let (mode, mode_span) = if self.at(&TokenKind::InOut) {
                let tok = self.bump();
                (ParamMode::InOut, Some(tok.span))
            } else {
                (ParamMode::In, None)
            };
            let (name, name_span) = self.expect_ident("expected parameter name")?;
            self.expect(&TokenKind::Colon, "expected ':' after parameter name")?;
            let ty = self.parse_type()?;
            let start = mode_span.unwrap_or(name_span);
            let span = start.merge(ty.span());
            params.push(ParamAst {
                mode,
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
        if self.at(&TokenKind::LParen) {
            let lp = self.bump();
            let mut elems = Vec::new();
            while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
                elems.push(self.parse_type()?);
                if self.at(&TokenKind::Comma) {
                    self.bump();
                } else {
                    break;
                }
            }
            let rp = self.expect(&TokenKind::RParen, "expected ')' closing tuple type")?;
            return Ok(TypeAst::Tuple {
                elems,
                span: lp.span.merge(rp.span),
            });
        }

        let (module_path, name, start_span) = self.parse_ident_path("expected type name")?;
        if self.at(&TokenKind::Lt) {
            self.bump();
            let mut args = Vec::new();
            while !self.at(&TokenKind::Gt) && !self.at(&TokenKind::Eof) {
                args.push(self.parse_type()?);
                if self.at(&TokenKind::Comma) {
                    self.bump();
                } else {
                    break;
                }
            }
            let gt = self.expect(
                &TokenKind::Gt,
                "expected '>' closing generic type arguments",
            )?;
            Ok(TypeAst::Named {
                module_path,
                name,
                args,
                span: start_span.merge(gt.span),
            })
        } else {
            Ok(TypeAst::Named {
                module_path,
                name,
                args: vec![],
                span: start_span,
            })
        }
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

        let mut end_span = ret_ty.span();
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
            let req = self.parse_expr_no_brace()?;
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

    fn parse_fn(
        &mut self,
        start_span: Span,
        vis: Visibility,
        verify: Option<VerifyAttrAst>,
    ) -> Result<FnAst, Diagnostic> {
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
            let (cpath, cname, cspan) =
                self.parse_ident_path("expected contract name after 'implements'")?;
            let ver = self.parse_optional_version()?;
            let mut end_span = cspan;
            let contract_args = if self.at(&TokenKind::LParen) {
                self.bump();
                let mut cargs = Vec::new();
                while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
                    cargs.push(self.parse_expr_with_brace(true)?);
                    if self.at(&TokenKind::Comma) {
                        self.bump();
                    } else {
                        break;
                    }
                }
                let rp = self.expect(
                    &TokenKind::RParen,
                    "expected ')' after contract arguments in `implements`",
                )?;
                end_span = rp.span;
                Some(cargs)
            } else {
                None
            };
            let via = if self.at(&TokenKind::Via) {
                let via_tok = self.bump();
                self.expect(&TokenKind::Pipe, "expected '|ret|' binder after 'via'")?;
                let (ret_binder, ret_binder_span) =
                    self.expect_ident("expected return binder name inside '|...|'")?;
                self.expect(&TokenKind::Pipe, "expected closing '|' after 'via' binder")?;
                self.expect(&TokenKind::LBrace, "expected '{' to start `via` arms")?;
                let arms = self.parse_match_arms()?;
                let rb = self.expect(&TokenKind::RBrace, "expected '}' closing `via` clause")?;
                let via_span = via_tok.span.merge(rb.span);
                end_span = rb.span;
                Some(ViaClauseAst {
                    ret_binder,
                    ret_binder_span,
                    arms,
                    span: via_span,
                })
            } else {
                None
            };
            Some(ImplementsAst {
                contract_path: cpath,
                contract_name: cname,
                contract_span: cspan,
                version: ver,
                contract_args,
                via,
                span: imp_tok.span.merge(end_span),
            })
        } else {
            None
        };

        let mut requires = Vec::new();
        while self.at(&TokenKind::Requires) {
            self.bump();
            let req = self.parse_expr_no_brace()?;
            if self.at(&TokenKind::Semi) {
                self.bump();
            }
            requires.push(req);
        }

        let body = self.parse_block_expr()?;
        let span = start_span.merge(body.span());
        Ok(FnAst {
            verify,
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
        let (target_path, target_contract, target_span) =
            self.parse_ident_path("expected target contract name after 'for'")?;
        let target_version = self.parse_optional_version()?;

        let mut requires = Vec::new();
        while self.at(&TokenKind::Requires) {
            self.bump();
            let req = self.parse_expr_no_brace()?;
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
            target_path,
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
        let (target_path, target_contract, target_span) =
            self.parse_ident_path("expected target contract name after 'for'")?;
        let target_version = self.parse_optional_version()?;
        self.expect(&TokenKind::LBrace, "expected '{' in decision body")?;

        let mut inputs: Option<Vec<ExprAst>> = None;
        let mut expect_exact: Option<DecisionExpectAst> = None;
        let mut expect_where: Option<DecisionExpectAst> = None;
        let mut rationale: Option<String> = None;

        while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof) {
            let (field, fspan) = self
                .expect_ident("expected field (`input`, `expect`, `expect_where`, `rationale`)")?;
            self.expect(&TokenKind::Colon, "expected ':' after decision field")?;
            match field.as_str() {
                "input" => {
                    if self.at(&TokenKind::LParen) {
                        self.bump();
                        let mut list = Vec::new();
                        while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
                            list.push(self.parse_expr_with_brace(true)?);
                            if self.at(&TokenKind::Comma) {
                                self.bump();
                            } else {
                                break;
                            }
                        }
                        self.expect(&TokenKind::RParen, "expected ')' after decision input")?;
                        inputs = Some(list);
                    } else {
                        inputs = Some(vec![self.parse_expr_with_brace(true)?]);
                    }
                }
                "expect" => {
                    let expr = self.parse_expr_with_brace(true)?;
                    let field_span = fspan.merge(expr.span());
                    if expect_where.is_some() {
                        return Err(Diagnostic::new(
                            DiagCode::E0102ParseError,
                            "decision cannot specify both `expect:` and `expect_where:`",
                            Some(field_span),
                        ));
                    }
                    if expect_exact.is_some() {
                        return Err(Diagnostic::new(
                            DiagCode::E0102ParseError,
                            "duplicate `expect:` field in decision",
                            Some(field_span),
                        ));
                    }
                    expect_exact = Some(DecisionExpectAst::Exact(expr));
                }
                "expect_where" => {
                    self.expect(
                        &TokenKind::Pipe,
                        "expected '|result|' binder after `expect_where:`",
                    )?;
                    let (binder, binder_span) = self.expect_ident(
                        "expected result binder name inside '|...|' in `expect_where`",
                    )?;
                    self.expect(
                        &TokenKind::Pipe,
                        "expected closing '|' after `expect_where` binder",
                    )?;
                    let predicate = self.parse_expr_with_brace(true)?;
                    let field_span = fspan.merge(predicate.span());
                    if expect_exact.is_some() {
                        return Err(Diagnostic::new(
                            DiagCode::E0102ParseError,
                            "decision cannot specify both `expect:` and `expect_where:`",
                            Some(field_span),
                        ));
                    }
                    if expect_where.is_some() {
                        return Err(Diagnostic::new(
                            DiagCode::E0102ParseError,
                            "duplicate `expect_where:` field in decision",
                            Some(field_span),
                        ));
                    }
                    expect_where = Some(DecisionExpectAst::Where {
                        binder,
                        binder_span,
                        predicate,
                        span: field_span,
                    });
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
        let expect = expect_exact.or(expect_where).ok_or_else(|| {
            Diagnostic::new(
                DiagCode::E0102ParseError,
                "decision missing `expect:` or `expect_where:` field",
                Some(start_span.merge(end_tok.span)),
            )
        })?;

        Ok(DecisionAst {
            name,
            name_span,
            target_path,
            target_contract,
            target_version,
            target_span,
            inputs,
            expect,
            rationale,
            span: start_span.merge(end_tok.span),
        })
    }

    fn fold_pos_i64(mag: u64, span: Span) -> Result<i64, Diagnostic> {
        i64::try_from(mag).map_err(|_| {
            Diagnostic::new(
                DiagCode::E0102ParseError,
                format!("i64 literal '{mag}i64' exceeds i64::MAX ({})", i64::MAX),
                Some(span),
            )
        })
    }

    fn fold_neg_i64(mag: u64, span: Span) -> Result<i64, Diagnostic> {
        if mag == i64::MIN.unsigned_abs() {
            Ok(i64::MIN)
        } else if let Ok(pos) = i64::try_from(mag) {
            Ok(-pos)
        } else {
            Err(Diagnostic::new(
                DiagCode::E0102ParseError,
                format!(
                    "i64 literal '-{mag}i64' out of range {}..={}",
                    i64::MIN,
                    i64::MAX
                ),
                Some(span),
            ))
        }
    }

    fn parse_pattern(&mut self) -> Result<PatternAst, Diagnostic> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::True => {
                self.bump();
                Ok(PatternAst::BoolLit(true, tok.span))
            }
            TokenKind::False => {
                self.bump();
                Ok(PatternAst::BoolLit(false, tok.span))
            }
            TokenKind::IntLit(n) => {
                self.bump();
                Ok(PatternAst::IntLit(n, tok.span))
            }
            TokenKind::I64Lit(mag) => {
                self.bump();
                Ok(PatternAst::I64Lit(
                    Self::fold_pos_i64(mag, tok.span)?,
                    tok.span,
                ))
            }
            TokenKind::Minus => {
                let m = self.bump();
                match self.peek().kind.clone() {
                    TokenKind::IntLit(n) => {
                        let it = self.bump();
                        Ok(PatternAst::IntLit(-n, m.span.merge(it.span)))
                    }
                    TokenKind::I64Lit(mag) => {
                        let it = self.bump();
                        let sp = m.span.merge(it.span);
                        Ok(PatternAst::I64Lit(Self::fold_neg_i64(mag, sp)?, sp))
                    }
                    _ => Err(Diagnostic::new(
                        DiagCode::E0102ParseError,
                        "expected integer literal after '-' in pattern",
                        Some(self.peek().span),
                    )),
                }
            }
            TokenKind::U64Lit(u) => {
                self.bump();
                Ok(PatternAst::U64Lit(u, tok.span))
            }
            TokenKind::U32Lit(u) => {
                self.bump();
                Ok(PatternAst::U32Lit(u, tok.span))
            }
            TokenKind::U8Lit(u) => {
                self.bump();
                Ok(PatternAst::U8Lit(u, tok.span))
            }
            TokenKind::BytesLit(b) => {
                self.bump();
                Ok(PatternAst::BytesLit(b, tok.span))
            }
            TokenKind::LParen => {
                let lp = self.bump();
                let mut sub = Vec::new();
                while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
                    sub.push(self.parse_pattern()?);
                    if self.at(&TokenKind::Comma) {
                        self.bump();
                    } else {
                        break;
                    }
                }
                let rp = self.expect(&TokenKind::RParen, "expected ')' closing tuple pattern")?;
                if sub.len() == 1 {
                    Ok(sub.into_iter().next().unwrap())
                } else {
                    Ok(PatternAst::Tuple(sub, lp.span.merge(rp.span)))
                }
            }
            TokenKind::Ident(s) if s == "_" => {
                self.bump();
                Ok(PatternAst::Wildcard(tok.span))
            }
            TokenKind::Ident(first) => {
                self.bump();
                let mut qualifier = Vec::new();
                let mut name = first;
                let mut end_span = tok.span;
                while self.at(&TokenKind::ColonColon) {
                    self.bump();
                    let (vname, vspan) =
                        self.expect_ident("expected variant or type name after '::' in pattern")?;
                    qualifier.push(name);
                    name = vname;
                    end_span = tok.span.merge(vspan);
                }

                let payload = if self.at(&TokenKind::LParen) {
                    let lp = self.bump();
                    let mut inner = Vec::new();
                    while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
                        inner.push(self.parse_pattern()?);
                        if self.at(&TokenKind::Comma) {
                            self.bump();
                        } else {
                            break;
                        }
                    }
                    let rp =
                        self.expect(&TokenKind::RParen, "expected ')' closing variant pattern")?;
                    end_span = end_span.merge(rp.span);
                    if inner.len() == 1 {
                        Some(Box::new(inner.into_iter().next().unwrap()))
                    } else {
                        Some(Box::new(PatternAst::Tuple(inner, lp.span.merge(rp.span))))
                    }
                } else {
                    None
                };

                Ok(PatternAst::Path {
                    qualifier,
                    name,
                    payload,
                    span: end_span,
                })
            }
            _ => Err(Diagnostic::new(
                DiagCode::E0102ParseError,
                format!("expected pattern, found {:?}", tok.kind),
                Some(tok.span),
            )),
        }
    }

    fn parse_block_expr(&mut self) -> Result<ExprAst, Diagnostic> {
        let prev_allow = self.allow_brace_lit;
        self.allow_brace_lit = true;
        let res = self.parse_block_expr_inner();
        self.allow_brace_lit = prev_allow;
        res
    }

    fn parse_block_expr_inner(&mut self) -> Result<ExprAst, Diagnostic> {
        let lbrace = self.expect(&TokenKind::LBrace, "expected '{'")?;
        let mut stmts = Vec::new();
        let mut tail: Option<Box<ExprAst>> = None;

        while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof) {
            if self.at(&TokenKind::While) || self.at(&TokenKind::Loop) {
                return Err(Diagnostic::new(
                    DiagCode::E0103UnsupportedSyntax,
                    "unbounded `while`/`loop` is rejected in S0/K0; use `for x in collection` or `fold`",
                    Some(self.peek().span),
                ));
            }

            if self.at(&TokenKind::For) {
                let for_tok = self.bump();
                let pat = self.parse_pattern()?;
                self.expect(&TokenKind::In, "expected 'in' in `for` loop")?;
                let iter = self.parse_expr_no_brace()?;
                let body_block = self.parse_block_expr()?;
                let bspan = body_block.span();
                let ExprAst::Block {
                    stmts: mut body_stmts,
                    tail: body_tail,
                    ..
                } = body_block
                else {
                    unreachable!()
                };
                if let Some(bt) = body_tail {
                    let s = bt.span();
                    body_stmts.push(StmtAst::Expr { expr: *bt, span: s });
                }
                stmts.push(StmtAst::For {
                    pattern: pat,
                    iter,
                    body: body_stmts,
                    span: for_tok.span.merge(bspan),
                });
                continue;
            }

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
                let value = self.parse_expr_with_brace(true)?;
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

            if matches!(self.peek().kind, TokenKind::Ident(_))
                && self.peek_nth(1).kind == TokenKind::Eq
            {
                let (name, name_span) = self.expect_ident("expected variable name")?;
                self.bump();
                let value = self.parse_expr_with_brace(true)?;
                let semi = self.expect(&TokenKind::Semi, "expected ';' after assignment")?;
                stmts.push(StmtAst::Assign {
                    name,
                    name_span,
                    value,
                    span: name_span.merge(semi.span),
                });
                continue;
            }

            let expr = self.parse_expr_with_brace(true)?;
            if self.at(&TokenKind::Semi) {
                let semi = self.bump();
                let span = expr.span().merge(semi.span);
                stmts.push(StmtAst::Expr { expr, span });
            } else if self.at(&TokenKind::RBrace) {
                tail = Some(Box::new(expr));
                break;
            } else if matches!(
                expr,
                ExprAst::If { .. } | ExprAst::Match { .. } | ExprAst::Block { .. }
            ) {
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
        self.parse_expr_with_brace(true)
    }

    fn parse_expr_no_brace(&mut self) -> Result<ExprAst, Diagnostic> {
        self.parse_expr_with_brace(false)
    }

    fn parse_expr_with_brace(&mut self, allow_brace: bool) -> Result<ExprAst, Diagnostic> {
        let prev = self.allow_brace_lit;
        self.allow_brace_lit = allow_brace;
        let res = self.parse_expr_current();
        self.allow_brace_lit = prev;
        res
    }

    fn parse_expr_current(&mut self) -> Result<ExprAst, Diagnostic> {
        if self.at(&TokenKind::Return) {
            let ret_tok = self.bump();
            let val = self.parse_expr_current()?;
            let span = ret_tok.span.merge(val.span());
            return Ok(ExprAst::Return {
                value: Box::new(val),
                span,
            });
        }

        if self.at(&TokenKind::Forall) || self.at(&TokenKind::Exists) {
            let qtok = self.bump();
            let kind = if qtok.kind == TokenKind::Forall {
                QuantifierKind::Forall
            } else {
                QuantifierKind::Exists
            };
            let pat = self.parse_pattern()?;
            self.expect(&TokenKind::In, "expected 'in' after quantifier pattern")?;
            let coll = self.parse_expr_no_brace()?;
            self.expect(&TokenKind::Colon, "expected ':' after quantifier domain")?;
            let body = self.parse_expr_current()?;
            let span = qtok.span.merge(body.span());
            return Ok(ExprAst::Quantifier {
                kind,
                pattern: pat,
                coll: Box::new(coll),
                body: Box::new(body),
                span,
            });
        }

        if self.at(&TokenKind::Pipe) {
            return self.parse_closure_expr();
        }

        self.parse_or()
    }

    fn parse_closure_expr(&mut self) -> Result<ExprAst, Diagnostic> {
        let p1 = self.expect(&TokenKind::Pipe, "expected '|' starting closure")?;
        let mut params = Vec::new();
        while !self.at(&TokenKind::Pipe) && !self.at(&TokenKind::Eof) {
            let (name, span) = self.expect_ident("expected closure parameter name")?;
            params.push(ClosureParamAst { name, span });
            if self.at(&TokenKind::Comma) {
                self.bump();
            } else {
                break;
            }
        }
        self.expect(
            &TokenKind::Pipe,
            "expected closing '|' after closure parameters",
        )?;
        let body = self.parse_expr_current()?;
        let span = p1.span.merge(body.span());
        Ok(ExprAst::Closure {
            params,
            body: Box::new(body),
            span,
        })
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
                TokenKind::PlusPlus => Some(BinOp::Concat),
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
            if let TokenKind::I64Lit(mag) = self.peek().kind
                && !matches!(self.peek_nth(1).kind, TokenKind::Dot | TokenKind::Question)
            {
                let lit_tok = self.bump();
                let span = tok.span.merge(lit_tok.span);
                return Ok(ExprAst::I64Lit {
                    value: Self::fold_neg_i64(mag, span)?,
                    span,
                });
            }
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
        self.parse_postfix()
    }

    fn parse_postfix(&mut self) -> Result<ExprAst, Diagnostic> {
        let mut expr = self.parse_primary()?;
        loop {
            if self.at(&TokenKind::Dot) {
                self.bump();
                let tok = self.peek().clone();
                match tok.kind {
                    TokenKind::IntLit(n) => {
                        self.bump();
                        let idx = n.to_usize().ok_or_else(|| {
                            Diagnostic::new(
                                DiagCode::E0102ParseError,
                                "invalid tuple index",
                                Some(tok.span),
                            )
                        })?;
                        let span = expr.span().merge(tok.span);
                        expr = ExprAst::TupleIndex {
                            base: Box::new(expr),
                            index: idx,
                            span,
                        };
                    }
                    TokenKind::Ident(field_or_method) => {
                        self.bump();
                        if self.at(&TokenKind::LParen) {
                            self.bump();
                            let mut args = Vec::new();
                            while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
                                args.push(self.parse_expr_with_brace(true)?);
                                if self.at(&TokenKind::Comma) {
                                    self.bump();
                                } else {
                                    break;
                                }
                            }
                            let rp = self.expect(
                                &TokenKind::RParen,
                                "expected ')' closing method call arguments",
                            )?;
                            let span = expr.span().merge(rp.span);
                            expr = ExprAst::MethodCall {
                                receiver: Box::new(expr),
                                method: field_or_method,
                                method_span: tok.span,
                                args,
                                span,
                            };
                        } else {
                            let span = expr.span().merge(tok.span);
                            expr = ExprAst::Field {
                                base: Box::new(expr),
                                field: field_or_method,
                                field_span: tok.span,
                                span,
                            };
                        }
                    }
                    _ => {
                        return Err(Diagnostic::new(
                            DiagCode::E0102ParseError,
                            "expected field name, method name, or tuple index after '.'",
                            Some(tok.span),
                        ));
                    }
                }
            } else if self.at(&TokenKind::Question) {
                let q = self.bump();
                let span = expr.span().merge(q.span);
                expr = ExprAst::Try {
                    expr: Box::new(expr),
                    span,
                };
            } else {
                break;
            }
        }
        Ok(expr)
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
            TokenKind::I64Lit(mag) => {
                self.bump();
                Ok(ExprAst::I64Lit {
                    value: Self::fold_pos_i64(mag, tok.span)?,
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
            TokenKind::U32Lit(u) => {
                self.bump();
                Ok(ExprAst::U32Lit {
                    value: u,
                    span: tok.span,
                })
            }
            TokenKind::U8Lit(u) => {
                self.bump();
                Ok(ExprAst::U8Lit {
                    value: u,
                    span: tok.span,
                })
            }
            TokenKind::BytesLit(b) => {
                self.bump();
                Ok(ExprAst::BytesLit {
                    value: b,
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
                let lp = self.bump();
                if self.at(&TokenKind::RParen) {
                    let rp = self.bump();
                    return Ok(ExprAst::Tuple {
                        items: vec![],
                        span: lp.span.merge(rp.span),
                    });
                }
                let first = self.parse_expr_with_brace(true)?;
                if self.at(&TokenKind::Comma) {
                    self.bump();
                    let mut items = vec![first];
                    while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
                        items.push(self.parse_expr_with_brace(true)?);
                        if self.at(&TokenKind::Comma) {
                            self.bump();
                        } else {
                            break;
                        }
                    }
                    let rp = self.expect(&TokenKind::RParen, "expected ')' closing tuple")?;
                    Ok(ExprAst::Tuple {
                        items,
                        span: lp.span.merge(rp.span),
                    })
                } else {
                    self.expect(&TokenKind::RParen, "expected ')'")?;
                    Ok(first)
                }
            }
            TokenKind::LBracket => {
                let lb = self.bump();
                let mut items = Vec::new();
                while !self.at(&TokenKind::RBracket) && !self.at(&TokenKind::Eof) {
                    items.push(self.parse_expr_with_brace(true)?);
                    if self.at(&TokenKind::Comma) {
                        self.bump();
                    } else {
                        break;
                    }
                }
                let rb = self.expect(&TokenKind::RBracket, "expected ']' closing list literal")?;
                Ok(ExprAst::ListLit {
                    items,
                    span: lb.span.merge(rb.span),
                })
            }
            TokenKind::LBrace => self.parse_block_expr(),
            TokenKind::If => self.parse_if_expr(),
            TokenKind::Match => self.parse_match_expr(),
            TokenKind::Ident(name) => {
                self.bump();
                if self.at(&TokenKind::ColonColon) {
                    let mut segs = vec![(name, tok.span)];
                    while self.at(&TokenKind::ColonColon) {
                        self.bump();
                        if self.at(&TokenKind::Lt) {
                            let lt_tok = self.bump();
                            let mut type_args = Vec::new();
                            while !self.at(&TokenKind::Gt) && !self.at(&TokenKind::Eof) {
                                type_args.push(self.parse_type()?);
                                if self.at(&TokenKind::Comma) {
                                    self.bump();
                                } else {
                                    break;
                                }
                            }
                            let gt_tok = self.expect(
                                &TokenKind::Gt,
                                "expected '>' closing turbofish type arguments",
                            )?;
                            if type_args.is_empty() {
                                return Err(Diagnostic::new(
                                    DiagCode::E0102ParseError,
                                    "expected at least one type argument inside '::<...>'",
                                    Some(lt_tok.span.merge(gt_tok.span)),
                                ));
                            }
                            self.expect(
                                &TokenKind::ColonColon,
                                "expected '::' after turbofish type arguments",
                            )?;
                            let (mname, mspan) =
                                self.expect_ident("expected method name after turbofish '::'")?;
                            let (args, rp_span) = self.parse_call_args()?;
                            let qualifier = segs.into_iter().map(|(s, _)| s).collect();
                            return Ok(ExprAst::PathCall {
                                qualifier,
                                type_args,
                                name: mname,
                                name_span: mspan,
                                args,
                                span: tok.span.merge(rp_span),
                            });
                        }
                        let (seg, seg_span) =
                            self.expect_ident("expected identifier after '::'")?;
                        segs.push((seg, seg_span));
                    }
                    let (last_name, last_span) = segs.pop().unwrap();
                    let qualifier: Vec<String> = segs.into_iter().map(|(s, _)| s).collect();
                    if self.at(&TokenKind::LParen) {
                        let (args, rp_span) = self.parse_call_args()?;
                        Ok(ExprAst::PathCall {
                            qualifier,
                            type_args: vec![],
                            name: last_name,
                            name_span: last_span,
                            args,
                            span: tok.span.merge(rp_span),
                        })
                    } else if self.allow_brace_lit && self.at(&TokenKind::LBrace) {
                        self.bump();
                        let mut entries = Vec::new();
                        while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof) {
                            let k = self.parse_expr_with_brace(true)?;
                            self.expect(
                                &TokenKind::Colon,
                                "expected ':' in struct/map initializer",
                            )?;
                            let v = self.parse_expr_with_brace(true)?;
                            entries.push((k, v));
                            if self.at(&TokenKind::Comma) {
                                self.bump();
                            } else {
                                break;
                            }
                        }
                        let rb = self.expect(
                            &TokenKind::RBrace,
                            "expected '}' closing struct/map initializer",
                        )?;
                        Ok(ExprAst::BraceInit {
                            module_path: qualifier,
                            type_name: last_name,
                            type_span: last_span,
                            entries,
                            span: tok.span.merge(rb.span),
                        })
                    } else {
                        Ok(ExprAst::PathUnit {
                            qualifier,
                            name: last_name,
                            span: tok.span.merge(last_span),
                        })
                    }
                } else if name == "old" && self.at(&TokenKind::LParen) {
                    self.bump();
                    let inner = self.parse_expr_with_brace(true)?;
                    let rp =
                        self.expect(&TokenKind::RParen, "expected ')' after `old(...)` argument")?;
                    Ok(ExprAst::Old {
                        expr: Box::new(inner),
                        span: tok.span.merge(rp.span),
                    })
                } else if self.at(&TokenKind::LParen) {
                    let (args, rp_span) = self.parse_call_args()?;
                    Ok(ExprAst::PathCall {
                        qualifier: Vec::new(),
                        type_args: vec![],
                        name,
                        name_span: tok.span,
                        args,
                        span: tok.span.merge(rp_span),
                    })
                } else if self.allow_brace_lit && self.at(&TokenKind::LBrace) {
                    self.bump();
                    let mut entries = Vec::new();
                    while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof) {
                        let k = self.parse_expr_with_brace(true)?;
                        self.expect(&TokenKind::Colon, "expected ':' in struct/map initializer")?;
                        let v = self.parse_expr_with_brace(true)?;
                        entries.push((k, v));
                        if self.at(&TokenKind::Comma) {
                            self.bump();
                        } else {
                            break;
                        }
                    }
                    let rb = self.expect(
                        &TokenKind::RBrace,
                        "expected '}' closing struct/map initializer",
                    )?;
                    Ok(ExprAst::BraceInit {
                        module_path: Vec::new(),
                        type_name: name,
                        type_span: tok.span,
                        entries,
                        span: tok.span.merge(rb.span),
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
        let cond = self.parse_expr_no_brace()?;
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

    fn parse_call_args(&mut self) -> Result<(Vec<CallArgAst>, Span), Diagnostic> {
        self.expect(&TokenKind::LParen, "expected '('")?;
        let mut args = Vec::new();
        while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
            let inout_span = if self.at(&TokenKind::InOut) {
                Some(self.bump().span)
            } else {
                None
            };
            let expr = self.parse_expr_with_brace(true)?;
            let span = match inout_span {
                Some(s) => s.merge(expr.span()),
                None => expr.span(),
            };
            args.push(CallArgAst {
                is_inout: inout_span.is_some(),
                expr,
                span,
            });
            if self.at(&TokenKind::Comma) {
                self.bump();
            } else {
                break;
            }
        }
        let rp = self.expect(&TokenKind::RParen, "expected ')' after arguments")?;
        Ok((args, rp.span))
    }

    fn parse_match_expr(&mut self) -> Result<ExprAst, Diagnostic> {
        let mtok = self.expect(&TokenKind::Match, "expected 'match'")?;
        let scrutinee = self.parse_expr_no_brace()?;
        self.expect(&TokenKind::LBrace, "expected '{' in `match`")?;
        let arms = self.parse_match_arms()?;
        let rb = self.expect(&TokenKind::RBrace, "expected '}' closing `match`")?;
        Ok(ExprAst::Match {
            scrutinee: Box::new(scrutinee),
            arms,
            span: mtok.span.merge(rb.span),
        })
    }

    fn parse_match_arms(&mut self) -> Result<Vec<MatchArmAst>, Diagnostic> {
        let mut arms = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof) {
            let pat = self.parse_pattern()?;
            let guard = if self.at(&TokenKind::If) {
                self.bump();
                Some(self.parse_expr_with_brace(true)?)
            } else {
                None
            };
            self.expect(&TokenKind::FatArrow, "expected '=>' in match arm")?;
            let body = if self.at(&TokenKind::LBrace) {
                self.parse_block_expr()?
            } else {
                self.parse_expr_with_brace(true)?
            };
            let is_block = matches!(
                body,
                ExprAst::Block { .. } | ExprAst::If { .. } | ExprAst::Match { .. }
            );
            let span = pat.span().merge(body.span());
            arms.push(MatchArmAst {
                pattern: pat,
                guard,
                body,
                span,
            });
            if self.at(&TokenKind::Comma) {
                self.bump();
            } else if !is_block && !self.at(&TokenKind::RBrace) {
                return Err(Diagnostic::new(
                    DiagCode::E0102ParseError,
                    "expected ',' or '}' after match arm",
                    Some(self.peek().span),
                ));
            }
        }
        Ok(arms)
    }
}
