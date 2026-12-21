// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Contexts share what they know of how goals are shown (`antt_elab::elab::Display`: which binders are hidden, which are
//! hypotheses that no pattern names). A nest of matches adds to that at each match and every context keeps its own. It lives
//! outside the value store, so no limit sees it. Copied whole at every match it costs the square of the nest's depth: 32,768
//! matches with eight recursive fields each, admitted, took 7.3 GB. So this test reads the process's own peak memory.
//!
//! Its own test binary with ONE test, so that nothing else moves that peak.

/// The most memory the process has held so far, in bytes (`VmHWM` in `/proc/self/status`); `None`
/// where there is no such file.
fn peak_memory() -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let line = status.lines().find(|l| l.starts_with("VmHWM:"))?;
    let kib: u64 = line.split_whitespace().nth(1)?.parse().ok()?;
    Some(kib * 1024)
}

/// 8,192 such matches. The process peaks at 688 MB, and in proportion at other depths: 366 MB at half, 1,320 MB at twice. Where the peak
/// cannot be read the test says so and checks nothing.
#[test]
fn a_deep_nest_of_matches_with_many_hypotheses_takes_memory_in_proportion() {
    antt_process_sys::no_huge_pages(); // as antt does when it starts: where a machine hands them out, they raise the peak
    const DEPTH: usize = 8_192;
    let src = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata T8 : Type 0 where\n  leaf : T8\n  node : T8 → T8 → T8 → T8 → T8 → T8 → T8 → T8 → T8\n\nabbrev f : T8 → ℕ\nf t = {}zero{}\n",
        "elim (node t t t t t t t t) [ leaf ↦ zero | node a b c d e g h i ↦ ".repeat(DEPTH),
        " ]".repeat(DEPTH)
    );
    antt_terms::with_large_stack(move |stack| {
        let opts = antt_elab::session::CheckOptions::on(stack);
        let checked = antt_elab::session::check_file_with(&src, opts);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let admitted =
            |d: &antt_elab::session::DeclReport| d.status == antt_elab::session::Status::Admitted;
        assert!(checked.decls.iter().all(admitted), "the nest is well typed");
    });
    let Some(peak) = peak_memory() else {
        println!("no /proc/self/status here: nothing measured");
        return;
    };
    println!("{DEPTH} matches with eight recursive fields: the process peaked at {peak} bytes");
    assert!(
        peak < 900 << 20,
        "checking {DEPTH} nested matches with eight recursive fields each took the process to {peak} bytes, over the ceiling of 900 MiB: something is copied whole at every match again. Look at `Cx::displaying` and the collections of `Display` (crates/antt-elab/src/elab/mod.rs)."
    );
}
