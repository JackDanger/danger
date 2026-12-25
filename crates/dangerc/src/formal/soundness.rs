//! Holds every proof the engines accept against an exhaustive run of the program.

#[path = "../../tests/support/programs.rs"]
mod programs;

use super::{Severity, unbounded};
use crate::{lexer, parser};
use programs::{Outcome, Program, Rng};
use std::sync::atomic::{AtomicU64, Ordering};

/// `DANGER_SOUNDNESS_PROGRAMS` and `DANGER_SOUNDNESS_SEED` widen the search.
fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).ok().map_or(default, |v| v.parse().unwrap())
}

fn sweep(name: &str, count: u64, assigns: bool, proves: impl Fn(&str) -> bool + Sync) -> u64 {
    assert!(
        std::process::Command::new("z3").arg("--version").output().is_ok_and(|o| o.status.success()),
        "install z3 and put it on PATH: without it this test checks nothing"
    );
    let first = setting("DANGER_SOUNDNESS_SEED", 4000);
    let (next, accepted, unfinished) = (AtomicU64::new(first), AtomicU64::new(0), AtomicU64::new(0));
    let workers = std::thread::available_parallelism().map_or(2, |n| n.get().min(6));
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let seed = next.fetch_add(1, Ordering::Relaxed);
                    if seed >= first + count {
                        return;
                    }
                    let program = Program::random(&mut Rng::new(seed), assigns);
                    if !program.starts_true() {
                        continue;
                    }
                    let source = program.source();
                    if !proves(&source) {
                        continue;
                    }
                    accepted.fetch_add(1, Ordering::Relaxed);
                    match program.run(true, 60_000) {
                        Outcome::Broken => panic!("{name}, seed {seed}: proved, and a run breaks it\n{source}"),
                        Outcome::Unfinished => drop(unfinished.fetch_add(1, Ordering::Relaxed)),
                        Outcome::Holds { .. } => {}
                    }
                }
            });
        }
    });
    let accepted = accepted.into_inner();
    println!("{name}: {count} programs, {accepted} proved, {} of them run in part", unfinished.into_inner());
    accepted
}

#[test]
fn scalar_proofs_hold_in_every_run() {
    let count = setting("DANGER_SOUNDNESS_PROGRAMS", 5000);
    let accepted = sweep("scalar", count, false, |source| {
        let program = parser::parse(lexer::lex(source).unwrap()).unwrap_or_else(|e| panic!("{e:?}\n{source}"));
        let findings = unbounded::analyze_with_smt("random", &program, Some(&unbounded::lower_program(&program)));
        findings.iter().any(|f| f.severity == Severity::Pass) && findings.iter().all(|f| f.severity != Severity::Error)
    });
    assert!(accepted * 50 > count, "too few proofs to mean anything: {accepted} of {count}");
}
