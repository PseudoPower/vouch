use std::fmt;

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct FileId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Span {
    pub file_id: FileId,
    pub start: u32,
    pub end: u32,
}

impl Span {
    pub fn new(file_id: FileId, start: u32, end: u32) -> Self {
        Self {
            file_id,
            start,
            end,
        }
    }

    pub fn merge(self, other: Span) -> Span {
        debug_assert_eq!(self.file_id, other.file_id);
        Span {
            file_id: self.file_id,
            start: self.start.min(other.start),
            end: self.end.max(other.end),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct LineCol {
    pub line: usize,
    pub column: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SourceLocation {
    pub file: String,
    pub line: usize,
    pub column: usize,
    pub start: u32,
    pub end: u32,
    pub snippet: String,
}

#[derive(Debug, Clone)]
pub struct SourceFile {
    pub id: FileId,
    pub name: String,
    pub src: String,
    line_starts: Vec<u32>,
}

impl SourceFile {
    pub fn new(id: FileId, name: impl Into<String>, src: impl Into<String>) -> Self {
        let name = name.into();
        let src = src.into();
        let mut line_starts = vec![0u32];
        for (idx, b) in src.bytes().enumerate() {
            if b == b'\n' {
                line_starts.push((idx + 1) as u32);
            }
        }
        Self {
            id,
            name,
            src,
            line_starts,
        }
    }

    pub fn line_col(&self, offset: u32) -> LineCol {
        let clamped = offset.min(self.src.len() as u32);
        let line_idx = match self.line_starts.binary_search(&clamped) {
            Ok(i) => i,
            Err(i) => i.saturating_sub(1),
        };
        let line_start = self.line_starts[line_idx];
        let slice = &self.src[line_start as usize..clamped as usize];
        let col = slice.chars().count() + 1;
        LineCol {
            line: line_idx + 1,
            column: col,
        }
    }

    pub fn line_text(&self, line_1based: usize) -> &str {
        if line_1based == 0 || line_1based > self.line_starts.len() {
            return "";
        }
        let start = self.line_starts[line_1based - 1] as usize;
        let end = if line_1based < self.line_starts.len() {
            (self.line_starts[line_1based] as usize).saturating_sub(1)
        } else {
            self.src.len()
        };
        self.src[start..end].trim_end_matches('\r')
    }
}

#[derive(Debug, Clone, Default)]
pub struct SourceMap {
    files: Vec<SourceFile>,
}

impl SourceMap {
    pub fn new() -> Self {
        Self { files: Vec::new() }
    }

    pub fn add_file(&mut self, name: impl Into<String>, src: impl Into<String>) -> FileId {
        let id = FileId(self.files.len() as u32);
        self.files.push(SourceFile::new(id, name, src));
        id
    }

    pub fn file(&self, id: FileId) -> Option<&SourceFile> {
        self.files.get(id.0 as usize)
    }

    pub fn snippet_text(&self, span: Span) -> Option<&str> {
        let file = self.file(span.file_id)?;
        let start = (span.start as usize).min(file.src.len());
        let end = (span.end as usize).min(file.src.len()).max(start);
        Some(&file.src[start..end])
    }

    pub fn locate(&self, span: Span) -> Option<SourceLocation> {
        let file = self.file(span.file_id)?;
        let lc = file.line_col(span.start);
        Some(SourceLocation {
            file: file.name.clone(),
            line: lc.line,
            column: lc.column,
            start: span.start,
            end: span.end,
            snippet: file.line_text(lc.line).to_string(),
        })
    }

    pub fn format_diagnostic(&self, diag: &Diagnostic) -> String {
        if let Some(span) = diag.span
            && let Some(loc) = self.locate(span)
        {
            return format!(
                "error[{}]: {}\n  --> {}:{}:{}\n   |\n{:>2} | {}",
                diag.code.as_str(),
                diag.message,
                loc.file,
                loc.line,
                loc.column,
                loc.line,
                loc.snippet
            );
        }
        format!("error[{}]: {}", diag.code.as_str(), diag.message)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum DiagCode {
    E0001IoOrCli,
    E0002InvalidDomain,
    E0101LexError,
    E0102ParseError,
    E0103UnsupportedSyntax,
    E0201DuplicateSymbol,
    E0202UnknownSymbol,
    E0203TypeMismatch,
    E0204ArityMismatch,
    E0205AbstractContractCall,
    E0206SignatureMismatch,
    E0207CandidateExtraRequires,
    E0208DanglingLaw,
    E0209UnsupportedNondetCalls,
    E0210VersionMismatch,
    E0211ImmutableAssignment,
    E0212NonExhaustiveMatch,
    E0213InOutAliasing,
    E0214InvalidInOut,
    E0215InvalidViaClause,
    E0216InvalidVerifyAttr,
    E0217InvalidCheckedType,
    E0218ModuleVisibility,
    E0219ModuleCycle,
    E0301KernelAdmission,
}

impl DiagCode {
    pub fn as_str(self) -> &'static str {
        match self {
            DiagCode::E0001IoOrCli => "E0001",
            DiagCode::E0002InvalidDomain => "E0002",
            DiagCode::E0101LexError => "E0101",
            DiagCode::E0102ParseError => "E0102",
            DiagCode::E0103UnsupportedSyntax => "E0103",
            DiagCode::E0201DuplicateSymbol => "E0201",
            DiagCode::E0202UnknownSymbol => "E0202",
            DiagCode::E0203TypeMismatch => "E0203",
            DiagCode::E0204ArityMismatch => "E0204",
            DiagCode::E0205AbstractContractCall => "E0205",
            DiagCode::E0206SignatureMismatch => "E0206",
            DiagCode::E0207CandidateExtraRequires => "E0207",
            DiagCode::E0208DanglingLaw => "E0208",
            DiagCode::E0209UnsupportedNondetCalls => "E0209",
            DiagCode::E0210VersionMismatch => "E0210",
            DiagCode::E0211ImmutableAssignment => "E0211",
            DiagCode::E0212NonExhaustiveMatch => "E0212",
            DiagCode::E0213InOutAliasing => "E0213",
            DiagCode::E0214InvalidInOut => "E0214",
            DiagCode::E0215InvalidViaClause => "E0215",
            DiagCode::E0216InvalidVerifyAttr => "E0216",
            DiagCode::E0217InvalidCheckedType => "E0217",
            DiagCode::E0218ModuleVisibility => "E0218",
            DiagCode::E0219ModuleCycle => "E0219",
            DiagCode::E0301KernelAdmission => "E0301",
        }
    }
}

impl fmt::Display for DiagCode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.as_str())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Diagnostic {
    pub code: DiagCode,
    pub message: String,
    pub span: Option<Span>,
}

impl Diagnostic {
    pub fn new(code: DiagCode, message: impl Into<String>, span: Option<Span>) -> Self {
        Self {
            code,
            message: message.into(),
            span,
        }
    }
}
