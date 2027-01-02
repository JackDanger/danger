//! What a panic does in a Cargo program. Cargo's default lets a caller catch it. Danger's default
//! aborts, and `[package.metadata.danger] panic = "unwind"` or `#![panic(unwind)]` asks for the rest.

use super::json::Json;
use super::metadata::Graph;
use super::tokens::{Kind, Tokens};
use super::{is_immutable_package, Request, Unit};
use crate::backend::Backend;
use std::path::{Path, PathBuf};

pub(crate) const SETTING: &str = "[package.metadata.danger]\n  panic = \"unwind\"";
const ATTRIBUTE: &str = "#![panic(unwind)]";
const MOST_USES_SHOWN: usize = 3;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Setting {
    Abort,
    Unwind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Panics {
    Abort,
    /// Only the crates whose root says `#![panic(unwind)]` unwind. The others are barriers.
    UnwindMarked,
    /// Every crate of the program unwinds, as in a Cargo build.
    UnwindAll,
}

impl Panics {
    pub fn flag(self) -> &'static str {
        match self {
            Panics::Abort => "",
            Panics::UnwindMarked => " --panic-unwind",
            Panics::UnwindAll => " --panic-unwind-all",
        }
    }
}

pub(super) fn setting(manifest: &Json) -> Result<Option<Setting>, String> {
    let value = manifest.get("metadata").get("danger").get("panic");
    if value.is_null() {
        return Ok(None);
    }
    match value.str() {
        Some("unwind") => Ok(Some(Setting::Unwind)),
        Some("abort") => Ok(Some(Setting::Abort)),
        _ => Err("package.metadata.danger.panic takes \"unwind\" or \"abort\"".into()),
    }
}

/// Whether the workspace's profile already asks Cargo itself to abort on a panic.
fn profile_aborts(manifest: &str, release: bool) -> bool {
    let table = if release { "[profile.release]" } else { "[profile.dev]" };
    let mut inside = false;
    for line in manifest.lines() {
        let line = line.split('#').next().unwrap_or_default().trim();
        if line.starts_with('[') {
            inside = line == table;
        } else if inside {
            if let Some((key, value)) = line.split_once('=') {
                if key.trim() == "panic" {
                    return matches!(value.trim(), "\"abort\"" | "'abort'");
                }
            }
        }
    }
    false
}

pub(crate) fn has_attribute(text: &str) -> bool {
    let Ok(tokens) = Tokens::rattle(text) else { return false };
    let mut at = 0;
    while at < tokens.len() {
        if tokens.kind(at) == Some(Kind::InnerDoc) {
            at += 1;
            continue;
        }
        if !(tokens.is_punct(at, b'#') && tokens.is_punct(at + 1, b'!') && tokens.kind(at + 2) == Some(Kind::Open(b'['))) {
            return false;
        }
        let end = tokens.partner[at + 2];
        if end == at + 7
            && tokens.is_ident(at + 3, "panic")
            && tokens.kind(at + 4) == Some(Kind::Open(b'('))
            && tokens.is_ident(at + 5, "unwind")
            && tokens.kind(at + 6) == Some(Kind::Close(b'('))
        {
            return true;
        }
        at = end + 1;
    }
    false
}

#[derive(Debug, PartialEq, Eq)]
struct Use {
    line: usize,
    what: &'static str,
}

/// The end of an item that only a test build compiles, when one starts at `index`.
fn test_item_end(tokens: &Tokens, index: usize) -> Option<usize> {
    if !(tokens.is_punct(index, b'#') && tokens.kind(index + 1) == Some(Kind::Open(b'['))) {
        return None;
    }
    let close = tokens.partner[index + 1];
    let is_test = (tokens.is_ident(index + 2, "test") && close == index + 3)
        || (tokens.is_ident(index + 2, "cfg") && tokens.is_ident(index + 4, "test") && close == index + 6);
    if !is_test {
        return None;
    }
    let mut at = close + 1;
    while at < tokens.len() {
        match tokens.kind(at) {
            Some(Kind::Open(b'{')) => return Some(tokens.partner[at]),
            Some(Kind::Open(_)) => at = tokens.partner[at] + 1,
            _ if tokens.is_punct(at, b';') => return Some(at),
            _ => at += 1,
        }
    }
    Some(tokens.len())
}

/// Calls that only mean something when a panic unwinds: `catch_unwind(..)`, and a thread's
/// `join()` whose result is not passed on at once by `unwrap` or `expect`.
fn uses(text: &str) -> Vec<Use> {
    let Ok(tokens) = Tokens::lex(text) else { return Vec::new() };
    let threads = (0..tokens.len()).any(|i| matches!(tokens.spelling(i), "thread" | "JoinHandle" | "ScopedJoinHandle"));
    let mut found = Vec::new();
    let mut at = 0;
    while at < tokens.len() {
        if let Some(end) = test_item_end(&tokens, at) {
            at = end + 1;
            continue;
        }
        let called = tokens.kind(at + 1) == Some(Kind::Open(b'('));
        let defined = at > 0 && tokens.is_ident(at - 1, "fn");
        let what = if tokens.is_ident(at, "catch_unwind") && called && !defined {
            Some("catch_unwind")
        } else if threads
            && tokens.is_ident(at, "join")
            && called
            && at > 0
            && tokens.is_punct(at - 1, b'.')
            && tokens.partner[at + 1] == at + 2
            && !(tokens.is_punct(at + 3, b'.') && matches!(tokens.spelling(at + 4), "unwrap" | "expect"))
        {
            Some("the result of a thread's join")
        } else {
            None
        };
        if let Some(what) = what {
            let line = text[..tokens.list[at].start].matches('\n').count() + 1;
            found.push(Use { line, what });
        }
        at += 1;
    }
    found
}

fn sources(folder: &Path, files: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(folder) else { return };
    for entry in entries.flatten() {
        let path = entry.path();
        let stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or_default();
        if matches!(stem, "test" | "tests" | "benches" | "examples" | "target") {
            continue;
        }
        match entry.file_type() {
            Ok(kind) if kind.is_dir() => sources(&path, files),
            Ok(kind) if kind.is_file() && path.extension().is_some_and(|e| e == "rs") => files.push(path),
            _ => {}
        }
    }
}

/// The warning for a program that aborts where Cargo's would go on, or nothing. It reads only the
/// workspace's own crates: a dependency that mentions `catch_unwind` says nothing about this program.
fn warning(graph: &Graph, units: &[Unit]) -> Option<String> {
    let mut files = Vec::new();
    for unit in units.iter().filter(|unit| !is_immutable_package(&unit.package)) {
        if let Some(folder) = unit.target.root.parent() {
            sources(folder, &mut files);
        }
    }
    files.sort();
    files.dedup();
    let base = graph.manifest.parent().unwrap_or(Path::new(""));
    let mut places = Vec::new();
    for file in &files {
        let Ok(text) = std::fs::read_to_string(file) else { continue };
        let shown = file.strip_prefix(base).unwrap_or(file);
        places.extend(uses(&text).into_iter().map(|found| format!("  {}:{}: {}", shown.display(), found.line, found.what)));
    }
    if places.is_empty() {
        return None;
    }
    let more = places.len().saturating_sub(MOST_USES_SHOWN);
    places.truncate(MOST_USES_SHOWN);
    if more > 0 {
        places.push(format!("  and {more} more"));
    }
    Some(format!(
        "danger: warning: a panic ends this whole program, and it has code that expects to survive one:\n{}\n\
         To unwind as Cargo does, add this to Cargo.toml:\n  {SETTING}\n\
         To keep aborting without this warning, set panic = \"abort\" there.",
        places.join("\n")
    ))
}

pub(super) fn resolve_for_check(graph: &Graph, units: &[Unit]) -> Result<Panics, String> {
    let marked = units
        .iter()
        .filter(|unit| !is_immutable_package(&unit.package))
        .find(|unit| std::fs::read_to_string(&unit.target.root).is_ok_and(|text| has_attribute(&text)));
    match (graph.panic, marked) {
        (Some(Setting::Abort), Some(unit)) => Err(format!(
            "{} says {ATTRIBUTE}, and package.metadata.danger.panic says \"abort\". Keep one.",
            unit.target.root.display()
        )),
        (Some(Setting::Unwind), _) => Ok(Panics::UnwindAll),
        (None, Some(_)) => Ok(Panics::UnwindMarked),
        (Some(Setting::Abort) | None, None) => Ok(Panics::Abort),
    }
}

pub(super) fn resolve(graph: &Graph, units: &[Unit], request: &Request) -> Result<Panics, String> {
    let marked = units
        .iter()
        .filter(|unit| !is_immutable_package(&unit.package))
        .find(|unit| std::fs::read_to_string(&unit.target.root).is_ok_and(|text| has_attribute(&text)));
    let (panics, source) = match (graph.panic, marked) {
        (Some(Setting::Abort), Some(unit)) => {
            return Err(format!("{} says {ATTRIBUTE}, and package.metadata.danger.panic says \"abort\". Keep one.", unit.target.root.display()));
        }
        (Some(Setting::Unwind), _) => (Panics::UnwindAll, "package.metadata.danger.panic = \"unwind\"".to_string()),
        (None, Some(unit)) => (Panics::UnwindMarked, format!("{ATTRIBUTE} in {}", unit.target.root.display())),
        (Some(Setting::Abort), None) => return Ok(Panics::Abort),
        (None, None) => {
            let manifest = std::fs::read_to_string(graph.workspace_root.join("Cargo.toml")).unwrap_or_default();
            if !request.lib && !profile_aborts(&manifest, request.release) {
                if let Some(warning) = warning(graph, units) {
                    eprintln!("{warning}");
                }
            }
            return Ok(Panics::Abort);
        }
    };
    if request.lib && panics == Panics::UnwindAll {
        return Ok(Panics::Abort);
    }
    refuse(request.backend, request.verdict, request.lib, panics, &source)?;
    Ok(panics)
}

pub(crate) fn refuse(backend: Backend, verdict: bool, library: bool, panics: Panics, source: &str) -> Result<(), String> {
    if !matches!(backend, Backend::Llvm | Backend::Rattle | Backend::RattleO3 | Backend::Rustc) {
        return Err(format!(
            "this program asks for unwinding ({source}), and the {} back end always aborts on a panic. Use --backend rattle, --backend rattle-o3, or --backend llvm.",
            backend.name()
        ));
    }
    if verdict {
        if panics == Panics::UnwindAll {
            return Err(format!(
                "this program asks for Rust-style unwinding ({source}), which uses `--unwind-as-rust` and cannot carry a verdict. Use `#![panic(unwind)]` for a strict-barrier verdict, or pass `--unproved`."
            ));
        }
        if backend == Backend::Llvm {
            return Err(format!(
                "this program asks for unwinding ({source}), and `--verdict` with unwinding is supported on `--backend rattle` and `--backend rattle-o3`. Pass `--unproved` for LLVM."
            ));
        }
    }
    if library {
        return Err(format!("a library check compiles for abort ({source}). The program that links the library chooses unwinding."));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{has_attribute, profile_aborts, refuse, setting, uses, Json, Panics, Setting};
    use crate::backend::Backend;

    fn found(text: &str) -> Vec<(usize, &'static str)> {
        uses(text).into_iter().map(|u| (u.line, u.what)).collect()
    }

    #[test]
    fn reads_the_manifest_setting() {
        let read = |text: &str| setting(&Json::parse(text).unwrap());
        assert_eq!(read(r#"{"metadata":{"danger":{"panic":"unwind"}}}"#), Ok(Some(Setting::Unwind)));
        assert_eq!(read(r#"{"metadata":{"danger":{"panic":"abort"}}}"#), Ok(Some(Setting::Abort)));
        assert_eq!(read(r#"{"metadata":null}"#), Ok(None));
        assert!(read(r#"{"metadata":{"danger":{"panic":true}}}"#).is_err());
    }

    #[test]
    fn finds_the_attribute_only_where_it_applies() {
        assert!(has_attribute("//! A server.\n#![allow(dead_code)]\n#![panic(unwind)]\nfn main() {}"));
        assert!(has_attribute("\u{FEFF}//! A server.\n#![panic(unwind)]\nfn main() {}"));
        assert!(!has_attribute("#![panic[unwind]]\nfn main() {}"));
        assert!(!has_attribute("#![panic{unwind}]\nfn main() {}"));
        assert!(!has_attribute("fn main() { println!(\"#![panic(unwind)]\"); }"));
        assert!(!has_attribute("// #![panic(unwind)]\nfn main() {}"));
        assert!(!has_attribute("#![panic(abort)]\nfn main() {}"));
    }

    #[test]
    fn warns_about_code_that_survives_a_panic() {
        assert_eq!(found("fn f() {\n    let r = std::panic::catch_unwind(|| 1);\n}"), [(2, "catch_unwind")]);
        assert_eq!(found("use std::thread;\nfn f(h: thread::JoinHandle<()>) { if h.join().is_err() {} }"), [(2, "the result of a thread's join")]);
        assert_eq!(found("use std::thread;\nfn f(h: thread::JoinHandle<()>) { let _ = h.join(); }").len(), 1);
    }

    #[test]
    fn stays_quiet_without_a_reason() {
        for text in [
            "use std::thread;\nfn f(h: thread::JoinHandle<()>) { h.join().unwrap(); }",
            "use std::thread;\nfn f(h: thread::JoinHandle<()>) { h.join().expect(\"worker\"); }",
            "use std::thread;\nfn f(v: Vec<String>) -> String { v.join(\",\") }",
            "fn f(g: Group) { g.join(); }",
            "use std::panic::catch_unwind;",
            "fn f() { log(\"catch_unwind(x)\"); } // catch_unwind(x)",
            "fn catch_unwind(x: u8) {}",
            "#[cfg(test)]\nmod tests { fn f() { std::panic::catch_unwind(|| 1); } }",
            "#[test]\nfn f() { std::panic::catch_unwind(|| 1); }",
        ] {
            assert_eq!(found(text), [], "{text}");
        }
    }

    #[test]
    fn a_profile_that_aborts_needs_no_warning() {
        let manifest = "[profile.release]\npanic = \"abort\" # small\n[profile.dev]\npanic = 'unwind'\n";
        assert!(profile_aborts(manifest, true));
        assert!(!profile_aborts(manifest, false));
        assert!(!profile_aborts("[dependencies]\npanic = \"abort\"\n", true));
    }

    #[test]
    fn refuse_matrix_covers_backends_verdicts_and_modes() {
        for backend in [Backend::Rattle, Backend::RattleO3, Backend::Llvm, Backend::Rustc] {
            assert!(refuse(backend, false, false, Panics::UnwindMarked, "attr").is_ok());
            assert!(refuse(backend, false, false, Panics::UnwindAll, "manifest").is_ok());
            assert!(refuse(backend, false, true, Panics::UnwindMarked, "attr").is_err());
            assert!(refuse(backend, true, false, Panics::UnwindAll, "manifest").is_err());
        }
        assert!(refuse(Backend::Rattle, true, false, Panics::UnwindMarked, "attr").is_ok());
        assert!(refuse(Backend::RattleO3, true, false, Panics::UnwindMarked, "attr").is_ok());
        assert!(refuse(Backend::Llvm, true, false, Panics::UnwindMarked, "attr").is_err());
        assert!(refuse(Backend::Go, false, false, Panics::UnwindMarked, "attr").is_err());
    }

    #[test]
    fn has_attribute_accepts_rattle_symbols_and_spaced_inner_attr() {
        assert!(has_attribute("#![panic(unwind)]\nfn f(a: u64, b: u64) requires { a ≤ b } { ghost { a ≡ b }; }\n"));
        assert!(has_attribute("#! [panic(unwind)]\nfn main() {}\n"));
        assert!(has_attribute("#!/*comment*/[panic(unwind)]\nfn main() {}\n"));
        assert!(!has_attribute("#!/usr/bin/env rattle\nfn main() {}\n"));
        assert!(has_attribute("#!/usr/bin/env rattle\n#![panic(unwind)]\nfn main() {}\n"));
        assert!(has_attribute("\u{FEFF}//! doc\n#![doc = \"a]b\"]\n#![panic(unwind)]\nfn main() {}\n"));
    }
}
