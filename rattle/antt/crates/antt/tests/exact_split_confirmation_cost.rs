// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: a definition by clauses with an EXACT deep split, the n+1 clauses `t z`, `t (s z)`, …, `t (sⁿ y)`: what
//! compiling it and matches §13's check of its clauses cost. Two bounds: on the steps, and a loose backstop on processor time at
//! n = 200 for work the step count does not see.
//! A second test doubles n and asks that the check's
//! steps grow no faster than the text.

use std::time::{Duration, Instant};

use antt_elab::session::{Status, check_file};

/// The processor time this thread has used, where `/proc` reports it. Unlike the wall clock it
/// stands still while the thread waits its turn on a busy machine.
fn on_cpu() -> Option<Duration> {
    let line = std::fs::read_to_string("/proc/thread-self/schedstat").ok()?;
    Some(Duration::from_nanos(
        line.split_whitespace().next()?.parse().ok()?,
    ))
}

fn exact_split(n: usize) -> String {
    let pat = |j: usize, inner: &str| {
        if j == 0 {
            inner.to_string()
        } else {
            format!("({}s {inner}{})", "s (".repeat(j - 1), ")".repeat(j - 1))
        }
    };
    let mut src = String::from("data N : Type 0 where\n  z : N\n  s : N → N\nabbrev t : N → N\n");
    for j in 0..n {
        src.push_str(&format!("t {} = z\n", pat(j, "z")));
    }
    src.push_str(&format!("t {} = y\n", pat(n, "y")));
    src
}

#[test]
fn an_exact_deep_split_is_compiled_and_checked_at_a_bounded_cost() {
    antt_terms::with_large_stack(|_| {
        // the counted part, at 125 deep
        let src = exact_split(125);
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = c.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
        assert!(
            d.steps.elaboration < 120_000,
            "elaboration steps {} (measured: 93,588)",
            d.steps.elaboration
        );
        // (the kernel's figure holds the clause check's own tasks)
        assert!(
            d.steps.kernel < 85_000,
            "kernel steps {} (67,706 when the bound was set)",
            d.steps.kernel
        );
        // the uncounted part, at 200 deep: about a second
        let src = exact_split(200);
        let (used, started) = (on_cpu(), Instant::now());
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let elapsed = match (used, on_cpu()) {
            (Some(then), Some(now)) => now.saturating_sub(then),
            _ => started.elapsed(),
        };
        let d = c.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
        println!(
            "exact split, 200 deep: {} elaboration + {} kernel steps, {elapsed:?}",
            d.steps.elaboration, d.steps.kernel
        );
        assert!(
            d.steps.elaboration < 300_000,
            "elaboration steps {} (measured: 224,688)",
            d.steps.elaboration
        );
        assert!(
            elapsed.as_secs() < 30,
            "[needs a calm machine] an exact split 200 deep took {elapsed:?} of processor time: uncounted work in the clause compiler or in its check has grown"
        );
    });
}

/// Clause j writes j constructors, so the family's text grows with the square of n, and the check of its clauses may grow no faster.
#[test]
fn the_check_of_an_exact_deep_split_grows_no_faster_than_its_text() {
    use antt_elab::elab::Phase;
    let confirmation = |n: usize| {
        antt_terms::with_large_stack(move |_| {
            let c = check_file(&exact_split(n), antt_terms::StackBudget::UNLIMITED);
            let d = c.decls.iter().find(|d| d.name == "t").expect("t");
            assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
            let at = (Phase::ALL.iter().position(|p| *p == Phase::Confirmation)).expect("a phase");
            d.steps.phases.0[at]
        })
    };
    let (small, large) = (confirmation(64), confirmation(128));
    assert!(
        10 * large <= 42 * small,
        "the check of the clauses of an exact split: {small} steps at 64 deep, {large} at 128: more than 4.2 times as many, and the text is four times as long. Is something made again at each level of a nested pattern? See `Collect::pat` and `Collect::con_pat` in the elaborator"
    );
}

/// Arguments that all name one argument of a long type: the check reads that type once for a clause, and not once for each of them.
#[test]
fn the_check_reads_the_type_of_an_argument_once_for_a_clause() {
    use antt_elab::elab::Phase;
    let confirmation = |n: usize| {
        let long = format!("({}N)", "N → ".repeat(200));
        let names: String = (0..n).map(|k| format!("h{k} ")).collect();
        let src = format!(
            "data N : Type 0 where\n  z : N\n  s : N → N\nP : {long} → Type 0\nP b = N\nt : (b : {long}) ({names}: P b) → N → N\nt b {names}z = z\nt b {names}(s y) = y\n"
        );
        antt_terms::with_large_stack(move |_| {
            let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let d = c.decls.iter().find(|d| d.name == "t").expect("t");
            assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
            let at = (Phase::ALL.iter().position(|p| *p == Phase::Confirmation)).expect("a phase");
            d.steps.phases.0[at]
        })
    };
    let (few, many) = (confirmation(10), confirmation(50));
    // (the 40 more arguments take fewer steps each than the long type has arrows)
    assert!(
        many - few < 40 * 200,
        "{few} steps with 10 such arguments, {many} with 50: see `stated::closed` in the elaborator"
    );
}
