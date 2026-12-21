// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a caller of `Terms::draft` and `Terms::write_draft` cannot do to the arena.

use crate::syntax::{ArenaCapacity, ConRef, DataId, Draft, Terms, Tm, TmId};
use std::panic::{AssertUnwindSafe, catch_unwind};

fn refused<T>(work: impl FnOnce() -> T) -> bool {
    catch_unwind(AssertUnwindSafe(work)).is_err()
}

fn con(ts: &Terms, to: &mut Draft, args: &[TmId]) -> TmId {
    let (data, args) = (DataId(0), ts.draft_args(to, args));
    ts.draft(to, Tm::Con(ConRef { data, con: 0 }, args))
}

fn names_older_nodes(ts: &Terms) -> bool {
    let all = 0..ts.final_lengths()[0] as u32;
    all.map(|k| ts.nth(k))
        .all(|t| ts.children(t).iter().all(|c| *c < t))
}

#[test]
fn it_is_what_add_would_have_made() {
    let (ts, mut it) = (Terms::new(), Draft::default());
    let old = ts.add(Tm::I0);
    let leaf = ts.draft(&mut it, Tm::I1);
    let (pair, x) = (con(&ts, &mut it, &[old, leaf]), ts.name("x"));
    let fields = ts.draft_fields(&mut it, &[(x, pair)]);
    let record = ts.draft(&mut it, Tm::Rec(fields));
    // (another node comes between the drafting and the writing)
    ts.add(Tm::Prf);
    let at = ts.write_draft(&mut it);
    assert_eq!(ts.children(at.tm(record)), [at.tm(pair)]);
    assert_eq!(ts.children(at.tm(pair)), [old, at.tm(leaf)]);
    assert_eq!((ts.get(at.tm(leaf)), at.tm(old)), (Tm::I1, old));
    assert!(names_older_nodes(&ts));
}

#[test]
fn its_handles_name_nothing_outside_it() {
    let (ts, mut it, mut other) = (Terms::new(), Draft::default(), Draft::default());
    let leaf = ts.draft(&mut it, Tm::I1);
    let run = ts.draft_args(&mut it, &[leaf]);
    assert!(refused(|| ts.add(Tm::InS(leaf))));
    assert!(refused(|| ts.add(Tm::Spec(run))));
    assert!(refused(|| ts.args(&[leaf])));
    assert!(refused(|| ts.get(leaf)));
    assert!(refused(|| ts.draft(&mut other, Tm::InS(leaf))));
    assert!(refused(|| ts.draft(&mut other, Tm::Spec(run))));
    ts.write_draft(&mut it);
    assert!(refused(|| ts.draft(&mut it, Tm::InS(leaf))));
    assert!(refused(|| ts.draft_args(&mut it, &[leaf])));
}

#[test]
fn its_handles_are_not_a_regions() {
    let (ts, mut it) = (Terms::new(), Draft::default());
    let region = ts.scratch();
    let (scratch, leaf) = (ts.add(Tm::I0), ts.draft(&mut it, Tm::I1));
    assert!(refused(|| ts.add(Tm::InS(leaf))));
    assert!(refused(|| ts.draft(&mut it, Tm::InS(scratch))));
    drop(region);
    assert!(refused(|| ts.draft(&mut it, Tm::InS(scratch))));
}

#[test]
fn where_another_draft_was_written_gives_older_things_or_nothing() {
    let (ts, mut it, mut other) = (Terms::new(), Draft::default(), Draft::default());
    ts.draft(&mut other, Tm::I0);
    let elsewhere = ts.write_draft(&mut other);
    let all = [Tm::I0, Tm::I1, Tm::Prf].map(|t| ts.draft(&mut it, t));
    let run = ts.draft_args(&mut it, &all);
    assert_eq!(ts.get(elsewhere.tm(all[0])), Tm::I0);
    assert!(refused(|| ts.add(Tm::InS(elsewhere.tm(all[2])))));
    assert!(refused(|| ts.add(Tm::Spec(elsewhere.args(run)))));
    assert!(names_older_nodes(&ts));
}

#[test]
fn it_belongs_to_one_arena_and_to_no_task_or_open_region() {
    let (ts, another, mut it) = (Terms::new(), Terms::new(), Draft::default());
    ts.draft(&mut it, Tm::I1);
    assert!(refused(|| another.draft(&mut it, Tm::I0)));
    assert!(refused(|| another.write_draft(&mut it)));
    assert!(refused(|| Terms::over(ts.shared()).draft(&mut it, Tm::I0)));
    let region = ts.scratch();
    assert!(refused(|| ts.write_draft(&mut it)));
    drop(region);
    ts.write_draft(&mut it);
}

#[test]
fn a_full_arena_takes_none_of_it() {
    let mut first = Terms::with_capacity(ArenaCapacity::with_nodes(0)).expect("room");
    let (ts, mut it) = (first.hand(), Draft::default());
    let (before, mut last) = (ts.final_lengths(), ts.draft(&mut it, Tm::I1));
    let first_of_them = last;
    last = con(&ts, &mut it, &[last]);
    for _ in 0..1 << 16 {
        last = ts.draft(&mut it, Tm::InS(last));
    }
    assert!(refused(|| ts.write_draft(&mut it)));
    assert_eq!(
        (ts.final_lengths(), first.final_lengths()),
        (before, before)
    );
    assert!(refused(|| ts.draft(&mut it, Tm::InS(first_of_them))));
    let leaf = ts.draft(&mut it, Tm::I0);
    let at = ts.write_draft(&mut it);
    assert_eq!(first.get(at.tm(leaf)), Tm::I0);
    assert!(names_older_nodes(&ts));
}
