// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The incremental oracle's edits, made under a HOST.
//!
//! `crates/antt/tests/incremental_oracle.rs` holds a cached check to a fresh one after each of some sixty kinds of edit, over FILES. A host, such as
//! Rattle, builds its modules through the surface builder, places what it builds as it likes, and leans on the same cache: on the
//! records of its groups. That oracle has no host, and cannot have one: what turns a text into calls of the builder is this crate's own test
//! code (`tests/build.rs`, `tests/entry.rs`). So the edits come here, as data: the oracle writes every edit of its `incr` fixture to the
//! fixture's `EDITS.jsonl`, and holds that file to what it would write today (`the_edits_of_the_fixture_are_written_down`).
//!
//! For each edit, and each module that the edit can reach (the edited one, and those that reach it by their `use` lines): the module is built
//! through the builder WARM, from the records of the run before the edit, and COLD, from none. The two must agree: each declaration's
//! status, its errors word for word and their places, its place, notes, goals, obligations and steps, and the kernel's items. So must a
//! third run, from what the warm run hands on, which must make no record anew. With no edit every record must be used.
//!
//! What it does not hold: a built module's CHECKED FILE after an edit (the driver drives an entry, and not a plug-in's `fill`); a host's
//! module that imports another host's (the imports are texts); any tree but the fixture.

use super::build::AtTickets;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

pub(super) struct Edit {
    pub kind: String,
    pub site: String,
    pub file: String,
    pub range: std::ops::Range<usize>,
    pub text: String,
}

pub(super) fn fixture() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/surface/libraries/incr")
}

pub(super) fn edits() -> Vec<Edit> {
    let written = std::fs::read_to_string(fixture().join("EDITS.jsonl")).expect("the edits");
    (written.lines())
        .map(|line| {
            let v: serde_json::Value = serde_json::from_str(line).expect("a line is an object");
            let text = |key: &str| v[key].as_str().expect("a text").to_string();
            let number = |key: &str| v[key].as_u64().expect("a number") as usize;
            Edit {
                kind: text("kind"),
                site: text("site"),
                file: text("file"),
                range: number("start")..number("end"),
                text: text("text"),
            }
        })
        .collect()
}

pub(super) fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).expect("a folder");
    for entry in std::fs::read_dir(from).expect("a folder") {
        let entry = entry.expect("an entry");
        match entry.file_type().expect("a kind").is_dir() {
            true => copy_dir(&entry.path(), &to.join(entry.file_name())),
            false => _ = std::fs::copy(entry.path(), to.join(entry.file_name())).expect("copied"),
        }
    }
}

pub(super) fn texts_under(dir: &Path, found: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = (std::fs::read_dir(dir).expect("a folder"))
        .map(|e| e.expect("an entry").path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            texts_under(&path, found);
        } else if path.extension().is_some_and(|e| e == "antt") {
            found.push(path);
        }
    }
}

/// A module of the copy as it was before any edit.
struct Before {
    src: String,
    module: String,
    /// the modules that it reaches
    reaches: Vec<String>,
    packs: Vec<Vec<u8>>,
    made: usize,
}

/// What a thread has to say of its share of the edits.
#[derive(Default)]
struct Tally {
    wrong: Vec<String>,
    kinds: std::collections::BTreeSet<String>,
    /// edits made; modules held warm against cold; modules that neither run could drive
    made: usize,
    held: usize,
    undriven: usize,
    /// groups that the warm runs installed, of those that had a record
    installed: usize,
    could: usize,
}

/// The edits of the fixture, with what the host builds placed as `how` says: every one, or with `one_in` 3 every third. All four ways whole take an
/// hour and a half of one processor, which is too much for the whole gate, which runs on trunk after landings: so three of them make every third edit
/// there, and every edit where ANTT_EDITS_ALL is set, as the nightly run sets it. (A landing's own gate leaves these tests out:
/// tools/par-tests/landing-skip-tests.txt.) ANTT_EDITS_THREADS threads (6) share the edits, each over a copy of the fixture of its own.
fn the_edits_under_a_host(how: AtTickets, one_in: usize) {
    let one_in = match std::env::var_os("ANTT_EDITS_ALL") {
        Some(_) => 1,
        None => one_in,
    };
    let threads = std::env::var("ANTT_EDITS_THREADS").ok();
    let threads: usize = threads.and_then(|n| n.parse().ok()).unwrap_or(6).max(1);
    let shares: Vec<_> = (0..threads)
        .map(|share| {
            let (first, step) = (share * one_in, threads * one_in);
            std::thread::spawn(move || a_share_of_the_edits(how, first, step, false))
        })
        .collect();
    let mut all = Tally::default();
    for share in shares {
        let t = share.join().expect("a thread of the test's own");
        all.wrong.extend(t.wrong);
        all.kinds.extend(t.kinds);
        all.made += t.made;
        all.held += t.held;
        all.undriven += t.undriven;
        all.installed += t.installed;
        all.could += t.could;
    }
    eprintln!(
        "EDITS-UNDER-A-HOST {how:?}: {} edits of {} kinds; {} modules held warm against cold, {} not driven; {} groups installed of {} that had a record",
        all.made,
        all.kinds.len(),
        all.held,
        all.undriven,
        all.installed,
        all.could
    );
    // (so that it cannot pass by making no edit, or by using no record)
    assert!(all.made > 500 && all.kinds.len() > 35 && all.held > all.made);
    assert!(all.installed * 2 > all.could);
    let shown: Vec<&String> = all.wrong.iter().take(20).collect();
    assert!(
        all.wrong.is_empty(),
        "{} of them:\n{shown:#?}",
        all.wrong.len()
    );
}

/// The edit number `first`, and each `step`th after it. `blind`: after an edit no read of a record is asked about
/// ([`crate::incr::NO_READ_IS_ASKED`]).
fn a_share_of_the_edits(how: AtTickets, first: usize, step: usize, blind: bool) -> Tally {
    super::with_large_stack(move |stack| {
        let own = format!("antt-edits-{}-{how:?}-{first}-{blind}", std::process::id());
        let scratch = std::env::temp_dir().join(own);
        let _ = std::fs::remove_dir_all(&scratch);
        let tree = scratch.join("tree");
        copy_dir(&fixture(), &tree);
        // (The imports of a driven module are texts, and come from checked files, warm and cold alike. The oracle itself holds those.)
        super::entry::IMPORTS_FROM.set(Some(scratch.join("cache")));
        let run = |path: &Path, src: &str, packs: &[Vec<u8>]| {
            let packs: Vec<&[u8]> = packs.iter().map(Vec::as_slice).collect();
            super::entry::at_tickets(path, src, stack, Some(how), &packs)
        };
        let mut files = Vec::new();
        texts_under(&tree.join("src"), &mut files);
        let mut before: BTreeMap<PathBuf, Before> = BTreeMap::new();
        for path in files {
            let src = std::fs::read_to_string(&path).expect("read");
            let first = run(&path, &src, &[]);
            let first = first.unwrap_or_else(|| panic!("{}: not driven", path.display()));
            // with no edit every record is used
            let again = run(&path, &src, &first.packs).expect("what drove once drives again");
            let all_used = (0, first.records.0);
            assert_eq!(again.records, all_used, "{}: with no edit", path.display());
            let told = Before {
                src,
                module: first.module,
                reaches: first.imported,
                packs: first.packs,
                made: first.records.0,
            };
            before.insert(path, told);
        }
        let mut t = Tally::default();
        for edit in edits().into_iter().skip(first).step_by(step) {
            let edited = tree.join(&edit.file);
            let of = &before[&edited];
            let mut after = of.src.clone();
            after.replace_range(edit.range.clone(), &edit.text);
            std::fs::write(&edited, &after).expect("written");
            t.made += 1;
            t.kinds.insert(edit.kind.clone());
            for (path, b) in &before {
                if *path != edited && !b.reaches.contains(&of.module) {
                    continue;
                }
                let src = if *path == edited { &after } else { &b.src };
                // (Cold goes first, and writes the imports' checked files anew. Only the warm run is blind, so only the records are.)
                let cold = run(path, src, &[]);
                crate::incr::NO_READ_IS_ASKED.set(blind);
                let warm = run(path, src, &b.packs);
                crate::incr::NO_READ_IS_ASKED.set(false);
                let (Some(cold), Some(warm)) = (&cold, &warm) else {
                    // (a text that does not parse, say, is driven by neither)
                    assert_eq!(
                        cold.is_some(),
                        warm.is_some(),
                        "{} {}",
                        edit.kind,
                        edit.site
                    );
                    t.undriven += 1;
                    continue;
                };
                t.held += 1;
                assert_eq!(cold.records.1, 0, "a cold run installs nothing");
                t.installed += warm.records.1;
                t.could += b.made;
                let all = |r: &super::entry::AtTickets| {
                    let (statuses, errors) = (r.statuses.clone(), r.errors.clone());
                    let mut kernel = r.kernel.clone();
                    if std::env::var_os("ANTT_TEST_DRAWS").is_some() {
                        kernel.sort();
                    }
                    (statuses, errors, r.said.clone(), kernel)
                };
                if all(warm) != all(cold) {
                    let said = (warm.said.iter().zip(&cold.said)).find(|(w, c)| w != c);
                    let status = (warm.statuses.iter().zip(&cold.statuses)).find(|(w, c)| w != c);
                    t.wrong.push(format!(
                        "{} at {} in {}, as {} sees it: {status:?} {said:.300?}",
                        edit.kind, edit.site, edit.file, b.module
                    ));
                    continue;
                }
                // What the warm run hands on is as good as what the cold one does: a run from the warm run's packs agrees too, and makes
                // no record anew. (A record that was installed is written out again. Were it spoiled on the way, this run would agree
                // and the next be poisoned.)
                let next = run(path, src, &warm.packs).expect("what drove once drives again");
                if all(&next) != all(cold) || next.records != (0, cold.records.0) {
                    let said = (next.said.iter().zip(&cold.said)).find(|(n, c)| n != c);
                    t.wrong.push(format!(
                        "{} at {} in {}, as {} sees it, from what the warm run handed on: {:?} for {:?} {said:.300?}",
                        edit.kind,
                        edit.site,
                        edit.file,
                        b.module,
                        next.records,
                        (0, cold.records.0)
                    ));
                }
            }
            std::fs::write(&edited, &of.src).expect("put back");
        }
        super::entry::IMPORTS_FROM.set(None);
        let _ = std::fs::remove_dir_all(&scratch);
        t
    })
}

#[test]
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
fn every_edit_with_a_ticket_for_each_place() {
    the_edits_under_a_host(AtTickets::Each, 1);
}

/// No ticket: a host that places what it builds at ranges of its text.
#[test]
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
fn every_third_edit_at_ranges_of_a_hosts_text() {
    the_edits_under_a_host(AtTickets::Ranges, 3);
}

#[test]
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
fn every_third_edit_with_one_ticket_for_each_group() {
    the_edits_under_a_host(AtTickets::One, 3);
}

/// An author's right sides under a host's signatures and patterns: Rattle's shape.
#[test]
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
fn every_third_edit_with_written_bodies_under_tickets() {
    the_edits_under_a_host(AtTickets::AllButBodies, 3);
}

/// The control: these tests would see a record that is used when it should not be. With no read of a record asked about, in a fortieth of the
/// edits warm and cold part.
#[test]
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
fn a_record_that_is_used_though_what_it_read_has_changed_is_seen() {
    let blind = std::thread::spawn(|| a_share_of_the_edits(AtTickets::Each, 0, 40, true));
    let t = blind.join().expect("the runs themselves go through");
    eprintln!(
        "EDITS-UNDER-A-HOST the control: {} edits, {} modules held; warm and cold part in {}: the first: {:.300?}",
        t.made,
        t.held,
        t.wrong.len(),
        t.wrong.first()
    );
    assert!(!t.wrong.is_empty(), "nothing was seen");
}
