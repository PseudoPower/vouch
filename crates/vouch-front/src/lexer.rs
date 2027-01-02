use num_bigint::BigInt;

use crate::span::{DiagCode, Diagnostic, FileId, Span};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    // Keywords
    Pub,
    Mod,
    Use,
    As,
    Type,
    Struct,
    Enum,
    Contract,
    Spec,
    Fn,
    Pure,
    Total,
    Requires,
    Ensures,
    Implements,
    Via,
    InOut,
    Law,
    Decision,
    For,
    In,
    Forall,
    Exists,
    Match,
    While,
    Loop,
    Let,
    Mut,
    If,
    Else,
    Return,
    True,
    False,

    // Literals & identifiers
    Ident(String),
    IntLit(BigInt),
    I64Lit(u64),
    U64Lit(u64),
    U32Lit(u32),
    U8Lit(u8),
    StringLit(String),
    BytesLit(Vec<u8>),

    // Punctuation & operators
    At,         // @
    Arrow,      // ->
    FatArrow,   // =>
    ColonColon, // ::
    PlusPlus,   // ++
    Dot,        // .
    LParen,     // (
    RParen,     // )
    LBrace,     // {
    RBrace,     // }
    LBracket,   // [
    RBracket,   // ]
    Comma,      // ,
    Colon,      // :
    Semi,       // ;
    Question,   // ?
    Pipe,       // |
    OrOr,       // ||
    AndAnd,     // &&
    Eq,         // =
    EqEq,       // ==
    Bang,       // !
    BangEq,     // !=
    Lt,         // <
    Le,         // <=
    Gt,         // >
    Ge,         // >=
    Plus,       // +
    Minus,      // -
    Star,       // *
    Slash,      // /
    Percent,    // %

    Eof,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

pub fn lex(file_id: FileId, src: &str) -> Result<Vec<Token>, Diagnostic> {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut tokens = Vec::new();

    while i < len {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }

        // Line comment `// ...`
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            i += 2;
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }

        // Nested block comment `/* ... */`
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
            let start = i;
            i += 2;
            let mut depth = 1usize;
            while i < len && depth > 0 {
                if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                } else if i + 1 < len && bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            if depth != 0 {
                return Err(Diagnostic::new(
                    DiagCode::E0101LexError,
                    "unterminated block comment",
                    Some(Span::new(file_id, start as u32, len as u32)),
                ));
            }
            continue;
        }

        let start = i;

        // Byte string literal `b"..."`
        if b == b'b' && i + 1 < len && bytes[i + 1] == b'"' {
            i += 2;
            let mut buf = Vec::new();
            let mut closed = false;
            while i < len {
                let ch = bytes[i];
                if ch == b'"' {
                    i += 1;
                    closed = true;
                    break;
                } else if ch == b'\\' {
                    i += 1;
                    if i >= len {
                        break;
                    }
                    let esc = bytes[i];
                    i += 1;
                    match esc {
                        b'n' => buf.push(b'\n'),
                        b'r' => buf.push(b'\r'),
                        b't' => buf.push(b'\t'),
                        b'0' => buf.push(0),
                        b'\\' => buf.push(b'\\'),
                        b'"' => buf.push(b'"'),
                        b'\'' => buf.push(b'\''),
                        b'x' => {
                            if i + 2 > len
                                || !bytes[i].is_ascii_hexdigit()
                                || !bytes[i + 1].is_ascii_hexdigit()
                            {
                                return Err(Diagnostic::new(
                                    DiagCode::E0101LexError,
                                    "invalid `\\xHH` hex escape in byte string literal",
                                    Some(Span::new(file_id, start as u32, (i + 2).min(len) as u32)),
                                ));
                            }
                            let hex = &src[i..i + 2];
                            let byte = u8::from_str_radix(hex, 16).map_err(|_| {
                                Diagnostic::new(
                                    DiagCode::E0101LexError,
                                    format!("invalid hex escape '\\x{hex}' in byte string literal"),
                                    Some(Span::new(file_id, start as u32, (i + 2) as u32)),
                                )
                            })?;
                            buf.push(byte);
                            i += 2;
                        }
                        other => {
                            return Err(Diagnostic::new(
                                DiagCode::E0101LexError,
                                format!("unsupported byte string escape '\\{}'", other as char),
                                Some(Span::new(file_id, start as u32, i as u32)),
                            ));
                        }
                    }
                } else if (0x20..=0x7e).contains(&ch) {
                    buf.push(ch);
                    i += 1;
                } else {
                    return Err(Diagnostic::new(
                        DiagCode::E0101LexError,
                        "byte string literal only permits ASCII printable characters and escapes",
                        Some(Span::new(file_id, start as u32, (i + 1) as u32)),
                    ));
                }
            }
            if !closed {
                return Err(Diagnostic::new(
                    DiagCode::E0101LexError,
                    "unterminated byte string literal",
                    Some(Span::new(file_id, start as u32, i as u32)),
                ));
            }
            tokens.push(Token {
                kind: TokenKind::BytesLit(buf),
                span: Span::new(file_id, start as u32, i as u32),
            });
            continue;
        }

        // String literal
        if b == b'"' {
            i += 1;
            let mut buf = String::new();
            let mut closed = false;
            while i < len {
                let ch = src[i..].chars().next().unwrap();
                i += ch.len_utf8();
                if ch == '"' {
                    closed = true;
                    break;
                } else if ch == '\\' {
                    if i >= len {
                        break;
                    }
                    let esc = src[i..].chars().next().unwrap();
                    i += esc.len_utf8();
                    match esc {
                        'n' => buf.push('\n'),
                        'r' => buf.push('\r'),
                        't' => buf.push('\t'),
                        '\\' => buf.push('\\'),
                        '"' => buf.push('"'),
                        other => {
                            return Err(Diagnostic::new(
                                DiagCode::E0101LexError,
                                format!("unsupported string escape '\\{other}'"),
                                Some(Span::new(file_id, start as u32, i as u32)),
                            ));
                        }
                    }
                } else {
                    buf.push(ch);
                }
            }
            if !closed {
                return Err(Diagnostic::new(
                    DiagCode::E0101LexError,
                    "unterminated string literal",
                    Some(Span::new(file_id, start as u32, i as u32)),
                ));
            }
            tokens.push(Token {
                kind: TokenKind::StringLit(buf),
                span: Span::new(file_id, start as u32, i as u32),
            });
            continue;
        }

        // Integer / u64 literal
        if b.is_ascii_digit() {
            let mut digits = String::new();
            while i < len && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                if bytes[i] != b'_' {
                    digits.push(bytes[i] as char);
                }
                i += 1;
            }
            let mut suffix = String::new();
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                suffix.push(bytes[i] as char);
                i += 1;
            }
            let span = Span::new(file_id, start as u32, i as u32);
            if digits.is_empty() {
                return Err(Diagnostic::new(
                    DiagCode::E0101LexError,
                    "empty integer literal",
                    Some(span),
                ));
            }
            if suffix.is_empty() {
                let n = digits.parse::<BigInt>().map_err(|_| {
                    Diagnostic::new(
                        DiagCode::E0101LexError,
                        "invalid integer literal",
                        Some(span),
                    )
                })?;
                tokens.push(Token {
                    kind: TokenKind::IntLit(n),
                    span,
                });
            } else if suffix == "u64" {
                let u = digits.parse::<u64>().map_err(|_| {
                    Diagnostic::new(
                        DiagCode::E0101LexError,
                        format!("u64 literal '{digits}u64' out of range 0..={}", u64::MAX),
                        Some(span),
                    )
                })?;
                tokens.push(Token {
                    kind: TokenKind::U64Lit(u),
                    span,
                });
            } else if suffix == "u32" {
                let u = digits.parse::<u32>().map_err(|_| {
                    Diagnostic::new(
                        DiagCode::E0101LexError,
                        format!("u32 literal '{digits}u32' out of range 0..={}", u32::MAX),
                        Some(span),
                    )
                })?;
                tokens.push(Token {
                    kind: TokenKind::U32Lit(u),
                    span,
                });
            } else if suffix == "u8" {
                let u = digits.parse::<u8>().map_err(|_| {
                    Diagnostic::new(
                        DiagCode::E0101LexError,
                        format!("u8 literal '{digits}u8' out of range 0..={}", u8::MAX),
                        Some(span),
                    )
                })?;
                tokens.push(Token {
                    kind: TokenKind::U8Lit(u),
                    span,
                });
            } else if suffix == "i64" {
                let mag = digits.parse::<u64>().map_err(|_| {
                    Diagnostic::new(
                        DiagCode::E0101LexError,
                        format!(
                            "i64 literal '{digits}i64' out of range {}..={}",
                            i64::MIN,
                            i64::MAX
                        ),
                        Some(span),
                    )
                })?;
                if mag > i64::MIN.unsigned_abs() {
                    return Err(Diagnostic::new(
                        DiagCode::E0101LexError,
                        format!(
                            "i64 literal '{digits}i64' out of range {}..={}",
                            i64::MIN,
                            i64::MAX
                        ),
                        Some(span),
                    ));
                }
                tokens.push(Token {
                    kind: TokenKind::I64Lit(mag),
                    span,
                });
            } else {
                return Err(Diagnostic::new(
                    DiagCode::E0101LexError,
                    format!("unsupported integer suffix '{suffix}'"),
                    Some(span),
                ));
            }
            continue;
        }

        // Identifier / keyword
        if b.is_ascii_alphabetic() || b == b'_' {
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let ident = &src[start..i];
            let span = Span::new(file_id, start as u32, i as u32);
            let kind = match ident {
                "pub" => TokenKind::Pub,
                "mod" => TokenKind::Mod,
                "use" => TokenKind::Use,
                "as" => TokenKind::As,
                "type" => TokenKind::Type,
                "struct" => TokenKind::Struct,
                "enum" => TokenKind::Enum,
                "contract" => TokenKind::Contract,
                "spec" => TokenKind::Spec,
                "fn" => TokenKind::Fn,
                "pure" => TokenKind::Pure,
                "total" => TokenKind::Total,
                "requires" => TokenKind::Requires,
                "ensures" => TokenKind::Ensures,
                "implements" => TokenKind::Implements,
                "via" => TokenKind::Via,
                "inout" => TokenKind::InOut,
                "law" => TokenKind::Law,
                "decision" => TokenKind::Decision,
                "for" => TokenKind::For,
                "in" => TokenKind::In,
                "forall" => TokenKind::Forall,
                "exists" => TokenKind::Exists,
                "match" => TokenKind::Match,
                "while" => TokenKind::While,
                "loop" => TokenKind::Loop,
                "let" => TokenKind::Let,
                "mut" => TokenKind::Mut,
                "if" => TokenKind::If,
                "else" => TokenKind::Else,
                "return" => TokenKind::Return,
                "true" => TokenKind::True,
                "false" => TokenKind::False,
                _ => TokenKind::Ident(ident.to_string()),
            };
            tokens.push(Token { kind, span });
            continue;
        }

        // Two-char punctuation
        let two = if i + 1 < len {
            Some((bytes[i], bytes[i + 1]))
        } else {
            None
        };
        if let Some(pair) = two {
            let kind = match pair {
                (b'-', b'>') => Some(TokenKind::Arrow),
                (b'=', b'>') => Some(TokenKind::FatArrow),
                (b':', b':') => Some(TokenKind::ColonColon),
                (b'+', b'+') => Some(TokenKind::PlusPlus),
                (b'|', b'|') => Some(TokenKind::OrOr),
                (b'&', b'&') => Some(TokenKind::AndAnd),
                (b'=', b'=') => Some(TokenKind::EqEq),
                (b'!', b'=') => Some(TokenKind::BangEq),
                (b'<', b'=') => Some(TokenKind::Le),
                (b'>', b'=') => Some(TokenKind::Ge),
                _ => None,
            };
            if let Some(kind) = kind {
                i += 2;
                tokens.push(Token {
                    kind,
                    span: Span::new(file_id, start as u32, i as u32),
                });
                continue;
            }
        }

        // Single-char punctuation
        let single = match b {
            b'@' => Some(TokenKind::At),
            b'.' => Some(TokenKind::Dot),
            b'(' => Some(TokenKind::LParen),
            b')' => Some(TokenKind::RParen),
            b'{' => Some(TokenKind::LBrace),
            b'}' => Some(TokenKind::RBrace),
            b'[' => Some(TokenKind::LBracket),
            b']' => Some(TokenKind::RBracket),
            b',' => Some(TokenKind::Comma),
            b':' => Some(TokenKind::Colon),
            b';' => Some(TokenKind::Semi),
            b'?' => Some(TokenKind::Question),
            b'|' => Some(TokenKind::Pipe),
            b'=' => Some(TokenKind::Eq),
            b'!' => Some(TokenKind::Bang),
            b'<' => Some(TokenKind::Lt),
            b'>' => Some(TokenKind::Gt),
            b'+' => Some(TokenKind::Plus),
            b'-' => Some(TokenKind::Minus),
            b'*' => Some(TokenKind::Star),
            b'/' => Some(TokenKind::Slash),
            b'%' => Some(TokenKind::Percent),
            _ => None,
        };
        if let Some(kind) = single {
            i += 1;
            tokens.push(Token {
                kind,
                span: Span::new(file_id, start as u32, i as u32),
            });
            continue;
        }

        let ch = src[i..].chars().next().unwrap();
        let end = i + ch.len_utf8();
        return Err(Diagnostic::new(
            DiagCode::E0101LexError,
            format!("unexpected character '{ch}'"),
            Some(Span::new(file_id, start as u32, end as u32)),
        ));
    }

    tokens.push(Token {
        kind: TokenKind::Eof,
        span: Span::new(file_id, len as u32, len as u32),
    });
    Ok(tokens)
}
