// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! To read a blank's candidate with definitions unfolded takes a few times as long as to read it
//! folded, however deep it is. Nothing in the unifier's scan counts a step, so no limit ends a slow one,
//! and only time shows it. Linux only: each run is bounded by `ulimit -v` and `timeout`.
#![cfg(target_os = "linux")]

mod common;

use std::path::Path;
use std::process::Command;

/// How many times as long the wrapped chain may take at [`DEPTH`]. A scan in proportion to the depth
/// takes a few times as long; one that walks the rest of the chain at every node, some thirty.
const MOST: f64 = 18.0;

const DEPTH: usize = 8_000;

/// [`DEPTH`] eliminations, each the scrutinee of the next, stuck on `bottom`. Wrapped in `const · n0`
/// it shows the unifier an occurrence of the blank that it is solving, so that it reads the
/// candidate again with definitions unfolded. All else is the same with and without the wrap.
fn chain(bottom: &str, before: &str, after: &str, wrapped: bool) -> String {
    let links = format!(
        "{}{bottom}{}",
        "(pick ".repeat(DEPTH),
        " zero)".repeat(DEPTH)
    );
    let candidate = if wrapped {
        format!("(const {links} n0)")
    } else {
        links
    };
    format!(
        "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data P : ℕ → Type 0 where
  mk : (k : ℕ) → P k

abbrev pick : ℕ → ℕ → ℕ
pick zero a = zero
pick (suc n) a = a

abbrev const : ℕ → ℕ → ℕ
const a b = a

abbrev c : ℕ → ℕ
c v =
  let n0 : ℕ = _ in
{before}  let q : P n0 = mk (suc {candidate}) in
{after}  zero
"
    )
}

/// The user and system seconds of `antt report` on `text`.
fn processor_seconds(text: &Path) -> f64 {
    let run = format!(
        "ulimit -v 16000000; timeout 300 '{}' report --no-cache '{}' > /dev/null; echo $?; times",
        common::antt_program(),
        text.display()
    );
    let out = Command::new("sh")
        .arg("-c")
        .arg(run)
        .output()
        .expect("sh runs");
    let said = String::from_utf8_lossy(&out.stdout);
    let mut lines = said.lines();
    assert_eq!(
        lines.next(),
        Some("0"),
        "{}: antt did not accept it",
        text.display()
    );
    // (the shell's own times, then its children's: `0m1.234s 0m0.056s`)
    (lines
        .nth(1)
        .expect("the children's times")
        .split_whitespace())
    .map(|t| {
        let (m, s) = (t.trim_end_matches('s').split_once('m')).expect("minutes and seconds");
        m.parse::<f64>().expect("minutes") * 60.0 + s.parse::<f64>().expect("seconds")
    })
    .sum()
}

#[test]
fn a_deep_candidate_read_unfolded_takes_a_few_times_as_long_as_read_folded() {
    let dir = std::env::temp_dir().join(format!("antt-a-deep-candidate-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory");
    common::scratch_project(&dir);
    let mut wrong = Vec::new();
    // (stuck on another blank, which is decided afterward; stuck on nothing that can be solved)
    let blank = (
        "n1",
        "  let n1 : ℕ = _ in\n",
        "  let z : P n1 = mk zero in\n",
    );
    for (bottom, before, after) in [blank, ("v", "", "")] {
        let took = |wrapped: bool| {
            let text = dir.join(format!("chain-{bottom}-{wrapped}.antt"));
            common::write(&text, chain(bottom, before, after, wrapped)).expect("written");
            // (the smaller of two: other work on the machine only ever adds)
            processor_seconds(&text).min(processor_seconds(&text))
        };
        let (folded, unfolded) = (took(false), took(true));
        let line = format!(
            "stuck on {bottom}: read folded {folded:.2} s; read unfolded too {unfolded:.2} s; {:.1} times",
            unfolded / folded
        );
        println!("{line}");
        if unfolded > MOST * folded {
            wrong.push(line);
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        wrong.is_empty(),
        "A chain of {DEPTH} stuck eliminations takes over {MOST} times as long to check when the \
         unifier has to read it with definitions unfolded. Does something in its scan of a \
         candidate (Scan::go) walk down the rest of the chain at every node?\n{}",
        wrong.join("\n")
    );
}
