#![forbid(unsafe_code)]

pub mod ast;
pub mod lexer;
mod modules;
pub mod parser;
pub mod sema;
pub mod span;
pub mod verify;

pub use verify::{collect_fn_callees, collect_type_predicates, collect_type_predicates_with_decls};

use ast::FileAst;
use parser::Parser;
use sema::{TypedProgram, resolve_with_sources};
use span::{Diagnostic, FileId, SourceMap};

pub fn parse_source(file_id: FileId, src: &str) -> Result<FileAst, Diagnostic> {
    let tokens = lexer::lex(file_id, src)?;
    let mut parser = Parser::new(tokens);
    parser.parse_file()
}

pub fn check_sources(
    sources: &[(String, String)],
) -> (SourceMap, Result<TypedProgram, Vec<Diagnostic>>) {
    let mut sm = SourceMap::new();
    let mut asts = Vec::new();
    let mut diags = Vec::new();

    for (name, content) in sources {
        let fid = sm.add_file(name.clone(), content.clone());
        match parse_source(fid, content) {
            Ok(ast) => asts.push(ast),
            Err(d) => diags.push(d),
        }
    }

    if !diags.is_empty() {
        return (sm, Err(diags));
    }

    let res = resolve_with_sources(&asts, Some(&sm));
    (sm, res)
}
