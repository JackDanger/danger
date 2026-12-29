//! `danger digest FILE.dg`: a digest of what a program says, not of how it is written.
//!
//! The semantic digest is the SHA-256 of the file's tokens, one per line with its kind, after the
//! items its `use` lines take from other files are put in. Comments, blank lines, indentation and
//! line breaks change no token, so they change no digest: a pin can record both digests, key its
//! gate results by the semantic one, and keep them when only the comments of the pinned file move.

use std::path::Path;
use std::process::ExitCode;

use crate::lexer::{Kind, Token};

/// The canonical text of `tokens` that the semantic digest hashes.
fn canonical(tokens: &[Token]) -> String {
    let mut out = String::with_capacity(tokens.len() * 6);
    for t in tokens {
        out.push(match t.kind {
            Kind::Ident => 'i',
            Kind::Literal => 'l',
            Kind::Lifetime => 't',
            Kind::Punct => 'p',
        });
        out.push_str(&t.text);
        out.push('\n');
    }
    out
}

/// The semantic digest of `text`, read as the file `file`.
pub fn semantic(text: &str, file: &Path) -> Result<String, String> {
    let tokens = crate::lexer::lex(text).map_err(|e| format!("{}:{}: {}", file.display(), e.line, e.message))?;
    let tokens = crate::imports::resolve(tokens, file).map_err(|e| format!("{}:{}: {}", file.display(), e.line, e.message))?;
    Ok(crate::cli::toolchain::sha256_bytes(canonical(&tokens).as_bytes()))
}

/// `danger digest FILE.dg.. [--json]`: both digests of each file.
pub(crate) fn run(options: &[std::ffi::OsString]) -> Result<ExitCode, String> {
    let args: Vec<String> = options.iter().map(|a| a.to_string_lossy().into_owned()).collect();
    let json = args.iter().any(|a| a == "--json" || a == "--brief");
    if let Some(bad) = args.iter().find(|a| a.starts_with('-') && !matches!(a.as_str(), "--json" | "--brief")) {
        return Err(format!("unknown option `{bad}`. See `danger help digest`."));
    }
    let files: Vec<&String> = args.iter().filter(|a| !a.starts_with('-')).collect();
    if files.is_empty() {
        return Err("usage: danger digest FILE.dg.. [--json]".into());
    }
    let q = crate::cli::quoted;
    let mut rows = Vec::new();
    for f in files {
        let path = Path::new(f);
        let bytes = std::fs::read(path).map_err(|e| format!("cannot read {f}: {e}"))?;
        let text = String::from_utf8(bytes.clone()).map_err(|_| format!("{f} is not UTF-8"))?;
        let semantic = semantic(&text, path)?;
        let raw = crate::cli::toolchain::sha256_bytes(&bytes);
        if json {
            rows.push(format!("{{\"file\":{},\"semantic\":{},\"bytes\":{}}}", q(f), q(&semantic), q(&raw)));
        } else {
            println!("{semantic}  {f}  (semantic)\n{raw}  {f}  (bytes)");
        }
    }
    if json {
        println!("{{\"version\":1,\"command\":\"digest\",\"files\":[{}]}}", rows.join(","));
    }
    Ok(ExitCode::SUCCESS)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn comments_and_layout_change_no_semantic_digest() {
        let p = Path::new("x.dg");
        let a = semantic("const A: u64 = 1; // one\n/* f */ fn f() -> u64 { A }\n", p).unwrap();
        let b = semantic("/// the constant\nconst A: u64 =\n    1;\n\nfn f() -> u64 {A}", p).unwrap();
        assert_eq!(a, b);
        // A literal, a name or an operator does.
        assert_ne!(a, semantic("const A: u64 = 2; fn f() -> u64 { A }", p).unwrap());
        assert_ne!(a, semantic("const A: u64 = 1; fn g() -> u64 { A }", p).unwrap());
        assert_ne!(semantic("fn f() -> bool { 1 < 2 }", p).unwrap(), semantic("fn f() -> bool { 1 <= 2 }", p).unwrap());
        // And so does what a string says, comments inside it included.
        assert_ne!(semantic("const S: &str = \"a\";", p).unwrap(), semantic("const S: &str = \"a // b\";", p).unwrap());
    }
}
