use num_bigint::BigInt;

use crate::VpfError;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    // Keywords
    ProofModule,
    For,
    Type,
    Helper,
    Def,
    Lemma,
    Theorem,
    By,
    As,
    In,
    If,
    Then,
    Else,
    Let,
    Match,
    Forall,
    True,
    False,
    BoolTrue,
    Map,
    Some,
    None,
    Continue,
    Return,

    // Identifiers & Literals
    Ident(String),
    IntLit(BigInt),
    I64Lit(u64),
    U64Lit(u64),
    U32Lit(u32),
    U8Lit(u8),
    BytesLit(Vec<u8>),

    // Punctuation & Operators
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Comma,
    Semi,
    Colon,
    ColonColon,
    Dot,
    FatArrow,   // =>
    Implies,    // ==>
    Arrow,      // ->
    LeftArrow,  // <-
    ColonEq,    // :=
    Eq,         // =
    EqEq,       // ==
    BangEq,     // !=
    Lt,         // <
    Le,         // <=
    Gt,         // >
    Ge,         // >=
    PlusPlus,   // ++
    Plus,       // +
    Minus,      // -
    Star,       // *
    Slash,      // /
    Percent,    // %
    AndAnd,     // &&
    Bang,       // !
    Hash,       // #
    At,         // @
    Underscore, // _

    Eof,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub line: usize,
    pub column: usize,
}

pub fn tokenize(src: &str) -> Result<Vec<Token>, VpfError> {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut col = 1usize;
    let mut tokens = Vec::new();

    while i < len {
        let b = bytes[i];

        // Whitespace
        if b == b' ' || b == b'\t' || b == b'\r' {
            i += 1;
            col += 1;
            continue;
        }
        if b == b'\n' {
            i += 1;
            line += 1;
            col = 1;
            continue;
        }

        // Line comment: // ...
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            i += 2;
            col += 2;
            while i < len && bytes[i] != b'\n' {
                i += 1;
                col += 1;
            }
            continue;
        }

        // Block comment: /* ... */ (supports nesting)
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
            let start_line = line;
            let start_col = col;
            i += 2;
            col += 2;
            let mut depth = 1usize;
            while i < len && depth > 0 {
                if bytes[i] == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                    col += 2;
                } else if bytes[i] == b'*' && i + 1 < len && bytes[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                    col += 2;
                } else if bytes[i] == b'\n' {
                    i += 1;
                    line += 1;
                    col = 1;
                } else {
                    i += 1;
                    col += 1;
                }
            }
            if depth > 0 {
                return Err(VpfError::at(
                    "unterminated block comment",
                    start_line,
                    start_col,
                ));
            }
            continue;
        }

        let tok_line = line;
        let tok_col = col;

        // Byte string literal `b"..."`
        if b == b'b' && i + 1 < len && bytes[i + 1] == b'"' {
            i += 2;
            col += 2;
            let mut buf = Vec::new();
            let mut closed = false;
            while i < len {
                let ch = bytes[i];
                if ch == b'"' {
                    i += 1;
                    col += 1;
                    closed = true;
                    break;
                } else if ch == b'\\' {
                    i += 1;
                    col += 1;
                    if i >= len {
                        break;
                    }
                    let esc = bytes[i];
                    i += 1;
                    col += 1;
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
                                return Err(VpfError::at(
                                    "invalid `\\xHH` hex escape in byte string literal",
                                    tok_line,
                                    tok_col,
                                ));
                            }
                            let hex = &src[i..i + 2];
                            let byte = u8::from_str_radix(hex, 16).map_err(|_| {
                                VpfError::at(
                                    format!("invalid hex escape '\\x{hex}' in byte string literal"),
                                    tok_line,
                                    tok_col,
                                )
                            })?;
                            buf.push(byte);
                            i += 2;
                            col += 2;
                        }
                        other => {
                            return Err(VpfError::at(
                                format!("unsupported byte string escape '\\{}'", other as char),
                                tok_line,
                                tok_col,
                            ));
                        }
                    }
                } else if (0x20..=0x7e).contains(&ch) {
                    buf.push(ch);
                    i += 1;
                    col += 1;
                } else {
                    return Err(VpfError::at(
                        "byte string literal only permits ASCII printable characters and escapes",
                        tok_line,
                        tok_col,
                    ));
                }
            }
            if !closed {
                return Err(VpfError::at(
                    "unterminated byte string literal",
                    tok_line,
                    tok_col,
                ));
            }
            tokens.push(Token {
                kind: TokenKind::BytesLit(buf),
                line: tok_line,
                column: tok_col,
            });
            continue;
        }

        // Multi-character operators (longest match first)
        if b == b'=' && i + 2 < len && bytes[i + 1] == b'=' && bytes[i + 2] == b'>' {
            tokens.push(Token {
                kind: TokenKind::Implies,
                line: tok_line,
                column: tok_col,
            });
            i += 3;
            col += 3;
            continue;
        }

        if i + 1 < len {
            let two = (b, bytes[i + 1]);
            let two_tok = match two {
                (b':', b':') => Some(TokenKind::ColonColon),
                (b':', b'=') => Some(TokenKind::ColonEq),
                (b'=', b'>') => Some(TokenKind::FatArrow),
                (b'-', b'>') => Some(TokenKind::Arrow),
                (b'<', b'-') => Some(TokenKind::LeftArrow),
                (b'=', b'=') => Some(TokenKind::EqEq),
                (b'!', b'=') => Some(TokenKind::BangEq),
                (b'<', b'=') => Some(TokenKind::Le),
                (b'>', b'=') => Some(TokenKind::Ge),
                (b'+', b'+') => Some(TokenKind::PlusPlus),
                (b'&', b'&') => Some(TokenKind::AndAnd),
                _ => None,
            };
            if let Some(kind) = two_tok {
                tokens.push(Token {
                    kind,
                    line: tok_line,
                    column: tok_col,
                });
                i += 2;
                col += 2;
                continue;
            }
        }

        // Single-character punctuation/operators
        let single_tok = match b {
            b'(' => Some(TokenKind::LParen),
            b')' => Some(TokenKind::RParen),
            b'{' => Some(TokenKind::LBrace),
            b'}' => Some(TokenKind::RBrace),
            b'[' => Some(TokenKind::LBracket),
            b']' => Some(TokenKind::RBracket),
            b',' => Some(TokenKind::Comma),
            b';' => Some(TokenKind::Semi),
            b':' => Some(TokenKind::Colon),
            b'.' => Some(TokenKind::Dot),
            b'=' => Some(TokenKind::Eq),
            b'<' => Some(TokenKind::Lt),
            b'>' => Some(TokenKind::Gt),
            b'+' => Some(TokenKind::Plus),
            b'-' => Some(TokenKind::Minus),
            b'*' => Some(TokenKind::Star),
            b'/' => Some(TokenKind::Slash),
            b'%' => Some(TokenKind::Percent),
            b'!' => Some(TokenKind::Bang),
            b'#' => Some(TokenKind::Hash),
            b'@' => Some(TokenKind::At),
            _ => None,
        };
        if let Some(kind) = single_tok {
            tokens.push(Token {
                kind,
                line: tok_line,
                column: tok_col,
            });
            i += 1;
            col += 1;
            continue;
        }

        // Integer / fixed-width numeric literal
        if b.is_ascii_digit() {
            let start = i;
            while i < len && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                i += 1;
                col += 1;
            }
            let num_str: String = src[start..i].chars().filter(|&c| c != '_').collect();
            if i + 3 <= len && &src[i..i + 3] == "u64" {
                let next_is_ident = i + 3 < len && is_ident_continue(bytes[i + 3]);
                if !next_is_ident {
                    i += 3;
                    col += 3;
                    let val = num_str.parse::<u64>().map_err(|e| {
                        VpfError::at(
                            format!("invalid u64 literal '{num_str}u64': {e}"),
                            tok_line,
                            tok_col,
                        )
                    })?;
                    tokens.push(Token {
                        kind: TokenKind::U64Lit(val),
                        line: tok_line,
                        column: tok_col,
                    });
                    continue;
                }
            }
            if i + 3 <= len && &src[i..i + 3] == "i64" {
                let next_is_ident = i + 3 < len && is_ident_continue(bytes[i + 3]);
                if !next_is_ident {
                    i += 3;
                    col += 3;
                    let val = num_str.parse::<u64>().map_err(|e| {
                        VpfError::at(
                            format!("invalid i64 literal '{num_str}i64': {e}"),
                            tok_line,
                            tok_col,
                        )
                    })?;
                    tokens.push(Token {
                        kind: TokenKind::I64Lit(val),
                        line: tok_line,
                        column: tok_col,
                    });
                    continue;
                }
            }
            if i + 3 <= len && &src[i..i + 3] == "u32" {
                let next_is_ident = i + 3 < len && is_ident_continue(bytes[i + 3]);
                if !next_is_ident {
                    i += 3;
                    col += 3;
                    let val = num_str.parse::<u32>().map_err(|e| {
                        VpfError::at(
                            format!("invalid u32 literal '{num_str}u32': {e}"),
                            tok_line,
                            tok_col,
                        )
                    })?;
                    tokens.push(Token {
                        kind: TokenKind::U32Lit(val),
                        line: tok_line,
                        column: tok_col,
                    });
                    continue;
                }
            }
            if i + 2 <= len && &src[i..i + 2] == "u8" {
                let next_is_ident = i + 2 < len && is_ident_continue(bytes[i + 2]);
                if !next_is_ident {
                    i += 2;
                    col += 2;
                    let val = num_str.parse::<u8>().map_err(|e| {
                        VpfError::at(
                            format!("invalid u8 literal '{num_str}u8': {e}"),
                            tok_line,
                            tok_col,
                        )
                    })?;
                    tokens.push(Token {
                        kind: TokenKind::U8Lit(val),
                        line: tok_line,
                        column: tok_col,
                    });
                    continue;
                }
            }
            let val = num_str.parse::<BigInt>().map_err(|e| {
                VpfError::at(
                    format!("invalid integer literal '{num_str}': {e}"),
                    tok_line,
                    tok_col,
                )
            })?;
            tokens.push(Token {
                kind: TokenKind::IntLit(val),
                line: tok_line,
                column: tok_col,
            });
            continue;
        }

        // Identifiers & keywords (allow `$` inside identifiers for e.g. `sum$body`, `lifted$fold$1000`)
        if is_ident_start(b) {
            let start = i;
            while i < len && is_ident_continue(bytes[i]) {
                i += 1;
                col += 1;
            }
            let text = &src[start..i];
            let kind = match text {
                "_" => TokenKind::Underscore,
                "proof_module" => TokenKind::ProofModule,
                "for" => TokenKind::For,
                "type" => TokenKind::Type,
                "helper" => TokenKind::Helper,
                "def" => TokenKind::Def,
                "lemma" => TokenKind::Lemma,
                "theorem" => TokenKind::Theorem,
                "by" => TokenKind::By,
                "as" => TokenKind::As,
                "in" => TokenKind::In,
                "if" => TokenKind::If,
                "then" => TokenKind::Then,
                "else" => TokenKind::Else,
                "let" => TokenKind::Let,
                "match" => TokenKind::Match,
                "forall" => TokenKind::Forall,
                "true" => TokenKind::True,
                "false" => TokenKind::False,
                "bool_true" => TokenKind::BoolTrue,
                "Map" => TokenKind::Map,
                "Some" => TokenKind::Some,
                "None" => TokenKind::None,
                "Continue" => TokenKind::Continue,
                "Return" => TokenKind::Return,
                other => TokenKind::Ident(other.to_string()),
            };
            tokens.push(Token {
                kind,
                line: tok_line,
                column: tok_col,
            });
            continue;
        }

        // Unknown character
        let ch = src[i..].chars().next().unwrap_or('?');
        return Err(VpfError::at(
            format!("unexpected character '{ch}'"),
            tok_line,
            tok_col,
        ));
    }

    tokens.push(Token {
        kind: TokenKind::Eof,
        line,
        column: col,
    });
    Ok(tokens)
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn is_ident_continue(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'$'
}
