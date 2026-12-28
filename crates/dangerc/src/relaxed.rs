//! What a pass of the MIR explorer says about weak orderings.
//!
//! The explorer runs each operation as weak as the program wrote it. `covered` has the models whose
//! pass stands. No random program was in Rust, so a Rust program with a relaxed ordering is refused a
//! pass.

use crate::ast::Tokens;
use crate::backend::ExploreOutput;
use crate::cli::report::{Case, Outcome};
use crate::covered::Withheld;
use crate::{Invocation, Source};
use std::path::{Path, PathBuf};

/// What stands before the way out of a refusal.
pub(crate) const NEXT: &str = "Next: ";

const UPDATES: &[&str] = &["fetch", "swap", "cas", "cas_weak"];

/// Rust's orderings are values, so this reads names: `Relaxed` anywhere, and a lone `Acquire` or
/// `Release` in the arguments of a read-modify-write.
fn in_rust(tokens: &Tokens) -> bool {
    let word = |i: usize| tokens.get(i).map_or("", |t| t.text.as_str());
    (0..tokens.len()).any(|i| {
        if word(i) == "Relaxed" || (word(i) == "@" && word(i + 1) == "relaxed") {
            return true;
        }
        if UPDATES.contains(&word(i)) && word(i + 1) == "@" && matches!(word(i + 2), "acquire" | "release") {
            return true;
        }
        let exchange = word(i).starts_with("compare_exchange") || word(i) == "fetch_update";
        if word(i + 1) != "(" || !(exchange || word(i) == "swap" || word(i).starts_with("fetch_")) {
            return false;
        }
        let mut depth = 0;
        for j in i + 1..tokens.len() {
            match word(j) {
                "(" => depth += 1,
                ")" => depth -= 1,
                "Acquire" | "Release" => return !exchange || word(j + 1) == ",",
                "AcqRel" | "SeqCst" => return false,
                _ => {}
            }
            if depth == 0 {
                break;
            }
        }
        false
    })
}

fn refuse(output: &mut ExploreOutput, why: &str) {
    withhold(output, &Withheld {
        why: why.to_owned(),
        how: "The MIR explorer was compared on models alone, so it may not run every order that these allow. A failure that it finds is real.",
        next: "write acquire on loads, release on stores and acqrel on updates, and check again".to_owned(),
    });
}

/// Turns a pass into a refusal that says what the pass does not cover and what to do.
fn withhold(output: &mut ExploreOutput, Withheld { why, how, next }: &Withheld) {
    let start = output.stdout.rfind("\nRESULT: ").map_or(0, |i| i + 1);
    output.stdout.replace_range(start..start + "RESULT: PASS".len(), "RESULT: REFUSED");
    if !output.stdout.ends_with('\n') {
        output.stdout.push('\n');
    }
    output.stdout.push_str(&format!("  No failure was found, but {why}.\n  {how}\n  {NEXT}{next}.\n"));
    output.exit_code = crate::cli::report::REFUSED.into();
}

fn passed(inv: &Invocation, output: &ExploreOutput) -> bool {
    !inv.scripted_replay() && Outcome::read(output).status == "pass"
}

/// Keeps a model's pass only if the explorer was compared on everything in the model.
pub(crate) fn judge(output: &mut ExploreOutput, inv: &Invocation, source: &Source, case: &Case) {
    if !passed(inv, output) {
        return;
    }
    if let Some(withheld) = crate::covered::withheld(output, &source.program, &source.file, &source.text, case.spec.is_some(), inv) {
        withhold(output, &withheld);
    }
}

/// The same for a program whose sources are Rust or Rattle, where only the names can be read.
pub(crate) fn judge_sources(output: &mut ExploreOutput, inv: &Invocation, sources: &[PathBuf]) {
    if !passed(inv, output) {
        return;
    }
    if let Some(path) = weak_source(sources) {
        return refuse(output, &format!("{} uses relaxed orderings", path.display()));
    }
    let chooses = |path: &&PathBuf| std::fs::read_to_string(path).is_ok_and(|text| crate::lexer::lex(&text).is_ok_and(|tokens| crate::covered::chooses(&tokens)));
    if let Some(path) = sources.iter().find(chooses) {
        withhold(output, &Withheld {
            why: format!("{} has a `choose`, and the installed explorer may try only one of its values", path.display()),
            how: "A failure that it finds is real.",
            next: "write the choice in a .dg model, and check that with --explorer local".to_owned(),
        });
    }
}

/// A model that names the package's own modules can reach the relaxed accesses in them. Which of
/// them it runs is not known, so a pass is refused.
pub(crate) fn judge_package(output: &mut ExploreOutput, inv: &Invocation, source: &Source, sources: &[PathBuf]) {
    let outside = |text: &str| crate::lexer::lex(text).is_ok_and(|all| all.iter().any(|t| t.is("crate") || t.is("super")));
    if !passed(inv, output) || !outside(&source.text) {
        return;
    }
    if let Some(path) = weak_source(sources) {
        refuse(output, &format!("the model uses its package's Rust, and {} uses relaxed orderings", path.display()));
    }
}

fn weak_source(sources: &[PathBuf]) -> Option<&PathBuf> {
    sources.iter().find(|path| {
        std::fs::read_to_string(path).is_ok_and(|text| match crate::lexer::lex(&text) {
            Ok(tokens) => in_rust(&tokens),
            Err(_) => text.contains("Relaxed"),
        })
    })
}

/// The package's own Rust and Rattle sources.
pub(crate) fn sources(folder: &Path) -> Vec<PathBuf> {
    files(folder, &["rs", "rt"])
}

fn files(folder: &Path, kinds: &[&str]) -> Vec<PathBuf> {
    let mut found = Vec::new();
    let mut folders = vec![folder.to_owned()];
    while let Some(folder) = folders.pop() {
        for entry in std::fs::read_dir(folder).into_iter().flatten().flatten() {
            let path = entry.path();
            if path.is_dir() && !path.is_symlink() {
                folders.push(path);
            } else if path.extension().is_some_and(|e| kinds.iter().any(|k| e == *k)) {
                found.push(path);
            }
        }
    }
    found.sort();
    found
}
