// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The parallel checker's determinism oracle (`docs/parallelism.md`, stage two): a file loaded
//! with its checking phase on ONE thread in file order, on several threads taking the lowest
//! ready item, and on several threads under a CHAOS schedule (a random ready item each time, a
//! random pause before each check, several seeds) must be observationally identical — outcome
//! and error text, every admitted item's content hashes and dependency trace, every definition's
//! normal form, and the refs the editor sees — on every fixture, the benchmark files and the
//! workload library. The schedule decides only WHEN each item's check runs; this is the test
//! that nothing else leaks through (a scratch handle published, an id minted by arrival, a
//! duplicate decided by who got there first).

#[path = "common/core_text.rs"]
mod core_text;

use antt_terms::StackBudget;
use antt_terms::globals::ItemRef;
use antt_terms::trace::{ReadKind, Trace};
use antt_text::digest::HashedAsStored as _;
use antt_text::{Pool, Schedule};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

fn antt_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<_> = entries.filter_map(Result::ok).map(|e| e.path()).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            walk(&p, out);
        } else if p.extension().is_some_and(|e| e == "antt") {
            out.push(p);
        }
    }
}

/// In order: a kernel gives what a check read as a set.
fn sorted<X: Ord>(reads: impl IntoIterator<Item = X>) -> Vec<X> {
    let mut all = Vec::from_iter(reads);
    all.sort();
    all
}

fn reads(trace: &Trace) -> Vec<(ItemRef, ReadKind)> {
    sorted(trace.reads.iter().map(|r| (r.item(), r.kind)))
}

/// Everything observable about loading `src` on `pool` under `schedule`.
/// `stack` is the calling thread's stack budget (the pool's threads have their own): a normal form
/// too deep to take is then an `Err` among what is observed, and not a stack overflow, which names
/// no file.
fn observe(src: &str, pool: &Pool, schedule: Schedule, stack: StackBudget) -> String {
    let mut session = core_text::session(stack);
    let mut out = String::new();
    match session.load_on(src, pool, schedule) {
        Ok(o) => writeln!(out, "ok: {o:?}").unwrap(),
        Err(e) => writeln!(out, "err: {e}").unwrap(),
    }
    for (i, d) in session
        .globals()
        .defs()
        .iter()
        .enumerate()
        .filter_map(|(i, d)| Some((i, d?)))
    {
        let id = antt_terms::syntax::DefId(i as u32);
        let (iface_hash, body_hash) = (
            session.globals().iface_hash(id),
            session.globals().body_hash(id),
        );
        writeln!(
            out,
            "def {} {iface_hash:?} {body_hash:?} {:?} {:?}",
            d.name,
            reads(&d.trace),
            d.mentions
        )
        .unwrap();
        if !session
            .globals()
            .is_prelude(antt_terms::syntax::DefId(i as u32))
        {
            writeln!(
                out,
                "  nf {:?}",
                session.normal_form(&d.name, core_text::BY)
            )
            .unwrap();
        }
    }
    for d in session.globals().datas().iter().flatten() {
        writeln!(
            out,
            "data {} {:?} {:?} {:?}",
            d.sorts[0].name,
            session.globals().data_hash(d.id).expect("held"),
            reads(&d.trace),
            d.mentions
        )
        .unwrap();
    }
    for d in session.globals().records().iter().flatten() {
        writeln!(
            out,
            "record {} {:?} {:?} {:?}",
            d.name,
            session.globals().record_hash(d.id).expect("held"),
            reads(&d.trace),
            d.mentions
        )
        .unwrap();
    }
    writeln!(out, "refs {:?}", session.refs()).unwrap();
    // every --timings column but the microseconds: an admitted item's steps and peak store
    // bytes are a function of its check, not of when it ran (a stack-refused item's would not be
    // — they are the count and the store's size when the probe fired — but timings record
    // admitted items only)
    writeln!(
        out,
        "timed {:?}",
        session
            .timings()
            .iter()
            .map(|t| (
                &t.name,
                t.steps,
                sorted(&t.interfaces),
                sorted(&t.bodies),
                t.peak_store_bytes,
                &t.store_census
            ))
            .collect::<Vec<_>>()
    )
    .unwrap();
    out
}

#[test]
fn every_schedule_gives_the_sequential_observations() {
    let root = antt_root();
    let mut files = Vec::new();
    walk(&root.join("fixtures"), &mut files);
    walk(&root.join("bench"), &mut files);
    // left out: the full normal forms of their definitions overflow a debug build's stack
    files.retain(|f| !f.ends_with("nat-rec.core.antt") && !f.ends_with("negpath.core.antt"));
    // and bench/cross/ (the cross-system comparison's inputs: Church numerals to ten million) likewise
    let cross = root.join("bench").join("cross");
    files.retain(|f| !f.starts_with(&cross));
    assert!(
        files.len() > 100,
        "fixture tree not found from {}",
        root.display()
    );
    let failures = antt_terms::with_large_stack(move |stack| {
        // the pools are made once and serve every file: the same threads checking load after
        // load, for session after session, is itself part of what is under test
        let alone = Pool::new(0);
        let three = Pool::new(2);
        let six = Pool::new(5);
        let sixteen = Pool::new(15);
        let mut failures = String::new();
        for f in &files {
            let src = std::fs::read_to_string(f).unwrap_or_else(|e| panic!("{}: {e}", f.display()));
            let sequential = observe(&src, &alone, Schedule::Fifo, stack);
            let others = [
                (&three, Schedule::Fifo),
                (&sixteen, Schedule::Fifo),
                (
                    &three,
                    Schedule::Chaos {
                        seed: 1,
                        max_pause_micros: 200,
                    },
                ),
                (
                    &six,
                    Schedule::Chaos {
                        seed: 0x9e37_79b9,
                        max_pause_micros: 50,
                    },
                ),
                (
                    &sixteen,
                    Schedule::Chaos {
                        seed: 42,
                        max_pause_micros: 0,
                    },
                ),
            ];
            for (pool, schedule) in others {
                let other = observe(&src, pool, schedule, stack);
                if other != sequential {
                    let line = sequential
                        .lines()
                        .zip(other.lines())
                        .position(|(a, b)| a != b)
                        .map_or("(length differs)".to_string(), |k| {
                            format!(
                                "first difference at line {k}:\n  -j 1:  {}\n  other: {}",
                                sequential.lines().nth(k).unwrap_or(""),
                                other.lines().nth(k).unwrap_or("")
                            )
                        });
                    writeln!(
                        failures,
                        "{} on {} thread(s) under {schedule:?}: {line}",
                        f.display(),
                        pool.helpers() + 1
                    )
                    .unwrap();
                }
            }
        }
        failures
    });
    assert!(
        failures.is_empty(),
        "a schedule changed something observable:\n{failures}"
    );
}
