//! Rattle's machine has no relaxed mode: it runs a `relaxed` access as acquire or release, and each
//! half of a read-modify-write as both. The MIR explorer therefore finds real failures in a program
//! that uses them, but its pass may rest on an order the hardware does not keep.
//!
//! A pass stands only when the local checker shows the program robust: then every behavior is
//! sequentially consistent and the orderings make no difference. A race that involves a release or
//! acquire access instead is not enough, because the behaviors it opens can hold relaxed races
//! that no sequentially consistent run shows.

use crate::ast::{walk, Op, Ordering, Program, Tokens};
use crate::backend::ExploreOutput;
use crate::cli::report::{Case, Outcome};
use crate::unseen::Withheld;
use crate::{cargo, search, Invocation, Source};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

/// What stands before the way out of a refusal.
pub(crate) const NEXT: &str = "Next: ";

fn both(order: Ordering) -> bool {
    order.acquires() && order.releases()
}

/// Whether MIR gives the operation an order it was not written with.
fn strengthened(op: &Op) -> bool {
    match op {
        Op::Load { order, .. } | Op::Store { order, .. } => *order == Ordering::Relaxed,
        Op::Swap { order, .. } | Op::Fetch { order, .. } => !both(*order),
        Op::Cas { success, failure, .. } => !both(*success) || *failure == Ordering::Relaxed,
        Op::Fence | Op::Choose(_) => false,
    }
}

/// The shared items some operation in a process accesses in a way MIR strengthens.
pub(crate) fn places(program: &Program) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    for proc in &program.procs {
        walk(&proc.body, &mut |s| {
            if let Some(op) = s.op().filter(|op| strengthened(op)) {
                found.extend(op.place().map(|place| place.name.clone()));
            }
        });
    }
    found
}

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
        how: "The MIR explorer runs `relaxed` as acquire or release, so the order this pass relied on may not exist on the hardware.",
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

/// Keeps a model's pass only if the explorer saw all that its claims speak of, and the local checker
/// shows that its weak accesses make no difference. `package` is the folder of the model's package.
pub(crate) fn judge(output: &mut ExploreOutput, inv: &Invocation, source: &Source, case: &Case, package: Option<&Path>) {
    if !passed(inv, output) {
        return;
    }
    let mode = if inv.fine || inv.passthrough.iter().any(|a| a == "--fine") { "fine" } else { case.mode };
    let own = source.file.canonicalize().ok();
    let others: Vec<PathBuf> = package.map(|p| files(&p.join("src"), &["rs", "rt", "dg"])).unwrap_or_default().into_iter().filter(|p| p.canonicalize().ok() != own).collect();
    if let Some(withheld) = crate::unseen::withheld(output, &source.program, &source.text, case.spec.is_some(), mode, &others) {
        return withhold(output, &withheld);
    }
    if case.spec.is_some() {
        return;
    }
    let places = places(&source.program);
    let rust = source.program.rust_items.iter().any(|item| !item.inlined && in_rust(&item.body));
    if places.is_empty() && !rust {
        return;
    }
    let what = if places.is_empty() {
        "a Rust function in it uses relaxed orderings".to_string()
    } else {
        let names: Vec<String> = places.iter().map(|p| format!("`{p}`")).collect();
        format!("it uses accesses weaker than acquire and release on {}", names.join(", "))
    };
    if let Some(reason) = cargo::models::reason(&source.program) {
        return refuse(output, &format!("{what}, and the local checker cannot rule out a race on them because {reason}"));
    }
    match (rust, robust(inv, source, case)) {
        (false, Ok(true)) => output.stdout.push_str(
            "  The local checker finds the program robust, so running `relaxed` as acquire or release changes no behavior.\n",
        ),
        (false, Err(message)) => refuse(output, &format!("{what}, and the local checker could not rule out a race: {message}")),
        _ => refuse(output, &what),
    }
}

fn robust(inv: &Invocation, source: &Source, case: &Case) -> Result<bool, String> {
    let _lock = crate::home::lock(&source.crate_dir)?;
    source.generate(case.model.as_deref())?;
    let binary = source.build_checker(&case.variants)?;
    let mut local = inv.clone();
    local.passthrough = vec!["--no-liveness".into()];
    let output = search::local(&binary, source, &local, case, search::Show::Nothing, None)?;
    match Outcome::read(&output).status {
        "pass" => Ok(true),
        "refused" | "fail" => Ok(false),
        other => Err(format!("its run ended {other}")),
    }
}

/// The same for a program whose sources are Rust or Rattle, where only the names can be read.
pub(crate) fn judge_sources(output: &mut ExploreOutput, inv: &Invocation, sources: &[PathBuf]) {
    if !passed(inv, output) {
        return;
    }
    if let Some(path) = weak_source(sources) {
        refuse(output, &format!("{} uses relaxed orderings", path.display()));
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Verdict;

    #[test]
    fn an_old_toolchain_passes_neither_a_spec_nor_state_behind_a_release() {
        let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/mixed_cargo/src/work_queue.dg");
        let source = Source::load(&file).unwrap();
        let sees = "- claims see what a process does between its operations\n";
        let tries = "- every value that a `choose` allows is tried\n";
        for (said, fine, model, spec) in [
            (String::new(), false, "refused", "refused"),
            (String::new(), true, "pass", "refused"),
            (sees.to_owned(), false, "pass", "refused"),
            (format!("{sees}{tries}"), false, "pass", "pass"),
            (format!("{sees}{tries}"), true, "pass", "pass"),
        ] {
            for (name, status) in [(None, model), (Some("WorkAccounting".to_owned()), spec)] {
                let case = Case { mode: "coarse", variants: Vec::new(), model: None, spec: name, expected: Verdict::Pass };
                let mut output = ExploreOutput { exit_code: 0, stdout: format!("{said}RESULT: PASS, 4 states\n"), stderr: String::new(), report: None };
                judge(&mut output, &Invocation { fine, ..Invocation::default() }, &source, &case, None);
                assert_eq!(Outcome::read(&output).status, status, "{:?}, fine: {fine}: {}", case.spec, output.stdout);
            }
        }
    }
}
