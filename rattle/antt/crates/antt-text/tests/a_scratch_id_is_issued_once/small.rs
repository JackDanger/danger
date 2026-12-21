// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Small programs, one property each.

use crate::common::*;
use antt_terms::data::{DataSig, FieldSig, SortSig};
use antt_terms::globals::{PreparedItem, TaskCost};
use antt_terms::level::{Level, LevelParam};
use antt_terms::record::RecordSig;
use antt_terms::store::{Limits, Resource, ResourceLimitExceeded};
use antt_terms::syntax::{
    ArenaCapacity, ArenaFull, ArenaTable, Args, ConRef, DataId, DefId, Fields, Ix, LevelArgs,
    LevelId, LitId, Name, Terms, Tm, TmId,
};
use antt_terms::{Globals, StackBudget};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicBool, Ordering};

/// One of each thing an arena hands out while a term is built.
#[derive(Clone, Copy, Debug)]
struct Sample {
    /// `Type 0`
    leaf: TmId,
    /// `[⊤ ↦ Type 0]`: a node that every reader in [`READERS`] answers for
    system: TmId,
    /// `Type 0, [⊤ ↦ Type 0]`
    args: Args,
    /// `a: Type 0; b: [⊤ ↦ Type 0]`
    fields: Fields,
    /// `{0, 1}`
    levels: LevelArgs,
}

fn sample(ts: &Terms) -> Sample {
    let leaf = universe(ts, 0);
    let top = ts.add(Tm::CofTop);
    let system = ts.add(Tm::Sys(ts.args(&[top, leaf])));
    Sample {
        leaf,
        system,
        args: ts.args(&[leaf, system]),
        fields: ts.fields(&[(ts.name("a"), leaf), (ts.name("b"), system)]),
        levels: ts.level_args(&[constant(ts, 0), constant(ts, 1)]),
    }
}

/// Runs `check` in the three states in which the driver can be shown something that has outlived
/// its region: with no region open, with the next region open, and with the next region sealed. Each
/// time `check` is given the state in words and a new sample that can be built on there, for its
/// controls. From the second state on, the next region's rows lie exactly where the old one's lay,
/// which is where a position that was taken for an id would find them.
fn in_every_state(ts: &Terms, check: impl Fn(&str, Sample)) {
    check("with no region open", sample(ts));
    let next = ts.scratch();
    check("with the next region open", sample(ts));
    next.seal();
    check("with the next region sealed", sample(ts));
}

/// The tables of forms are what the tests below walk. Each entry must build the form it is listed
/// as, once. This fails if an entry is put in the wrong table or listed twice.
#[test]
fn the_tables_of_forms_list_each_form_once_in_its_place() {
    let ts = small_arena();
    let (s, x) = (sample(&ts), ts.name("x"));
    let mut listed: Vec<(&str, &str, Tm)> = Vec::new();
    for &(form, n, node) in DIRECT {
        listed.push(("DIRECT", form, node(x, &vec![s.leaf; n])));
    }
    for &(form, n, node) in OVER_ARGS {
        listed.push(("OVER_ARGS", form, node(ts.args(&vec![s.leaf; n]))));
    }
    for &(form, node) in OVER_FIELDS {
        listed.push(("OVER_FIELDS", form, node(s.fields)));
    }
    for &(form, node) in OVER_LEVELS {
        listed.push(("OVER_LEVELS", form, node(s.levels)));
    }
    for &(table, form, node) in &listed {
        assert_eq!(table_of(node), table, "{form}");
        assert!(
            format!("{node:?}").starts_with(&format!("{form}(")),
            "{form}: {node:?}"
        );
        ts.add(node);
    }
    let mut names: Vec<&str> = listed.iter().map(|l| l.1).collect();
    names.sort_unstable();
    names.dedup();
    assert_eq!(names.len(), listed.len(), "a form is listed twice");
}

/// A public call that reads the node behind a term handle.
type Reader = (&'static str, fn(&Terms, TmId));
const READERS: &[Reader] = &[
    ("get", |ts, t| ignore(ts.get(t))),
    ("children", |ts, t| ignore(ts.children(t))),
    ("each_child", |ts, t| ts.each_child(t, &mut |_| ())),
    ("children_under", |ts, t| ignore(ts.children_under(t))),
    ("shape", |ts, t| ignore(ts.shape(t))),
    ("map_shape", |ts, t| ignore(ts.map_shape(t, &mut |c, _| c))),
    ("shift", |ts, t| ignore(ts.shift(t, 0, 1))),
    ("rebuild_free_vars", |ts, t| {
        ignore(ts.rebuild_free_vars::<()>(t, &mut |_, v, _, _| Ok(v)))
    }),
    ("ext_parts", |ts, t| ignore(ts.ext_parts(t))),
    ("ext_cof_closed", |ts, t| ignore(ts.ext_cof_closed(t, 0))),
    ("fold_cof", |ts, t| {
        ignore(ts.fold_cof(t, |_| Ok::<(), ()>(()), |_, (), ()| ()))
    }),
    ("as_path_boundary", |ts, t| ignore(ts.as_path_boundary(t))),
    ("bdry_parts", |ts, t| ignore(ts.bdry_parts(t))),
    ("sys_parts", |ts, t| ignore(ts.sys_parts(t))),
    ("for_each_reachable", |ts, t| {
        ts.for_each_reachable(&[t], |_, _| ())
    }),
];

/// A term handle made in a region names nothing once the region is dropped: every reader refuses
/// it, in words that say it is a scratch handle, whether or not another region has been opened
/// since. Every reader answers for the handle while its region stands, and for a live handle
/// afterward.
///
/// This fails if a dropped region's ids are issued again (the next region's sample then lies under
/// the old handles and the readers answer), or if a reader reaches the table by position.
#[test]
fn a_term_handle_that_outlives_its_region_is_refused_by_every_reader() {
    let ts = small_arena();
    let region = ts.scratch();
    let old = sample(&ts);
    for (_, read) in READERS {
        read(&ts, old.system);
    }
    drop(region);
    in_every_state(&ts, |state, live| {
        for (reader, read) in READERS {
            read(&ts, live.system);
            refused_as_scratch(&format!("{reader} {state}"), || read(&ts, old.system));
        }
    });
}

/// `add` refuses `t` as a child, in every form and at every position, and so do `args`, `fields` and
/// the two helpers for path types. The same calls on `good` alone are accepted.
fn nothing_is_built_on(ts: &Terms, t: TmId, good: TmId, state: &str) {
    let x = ts.name("x");
    for &(form, n, node) in DIRECT {
        ts.add(node(x, &vec![good; n]));
        for at in 0..n {
            let mut children = vec![good; n];
            children[at] = t;
            let what = format!("add of {form} with the handle as child {at}, {state}");
            refused(&what, || ts.add(node(x, &children)));
        }
    }
    ts.args(&[good, good]);
    refused(&format!("args {state}"), || ts.args(&[good, t]));
    ts.fields(&[(x, good), (x, good)]);
    refused(&format!("fields {state}"), || {
        ts.fields(&[(x, good), (x, t)])
    });
    ts.pathp(x, good, good, good);
    ts.papp(good, good);
    for at in 0..3 {
        let mut k = [good; 3];
        k[at] = t;
        refused(&format!("pathp, part {at}, {state}"), || {
            ts.pathp(x, k[0], k[1], k[2])
        });
    }
    for at in 0..2 {
        let mut k = [good; 2];
        k[at] = t;
        refused(&format!("papp, part {at}, {state}"), || ts.papp(k[0], k[1]));
    }
}

/// Nothing can be built on a term handle whose region is gone ([`nothing_is_built_on`]).
///
/// This fails if `add` leaves one position of one form unchecked, or if ids are issued again.
#[test]
fn nothing_can_be_built_on_a_term_handle_that_outlives_its_region() {
    let ts = small_arena();
    let region = ts.scratch();
    let old = sample(&ts).leaf;
    drop(region);
    in_every_state(&ts, |state, live| {
        nothing_is_built_on(&ts, old, live.leaf, state)
    });
}

/// A run of `t`s of each length that the forms of [`OVER_ARGS`] take, in their order.
fn a_run_for_each_form(ts: &Terms, t: TmId) -> Vec<Args> {
    OVER_ARGS.iter().map(|f| ts.args(&vec![t; f.1])).collect()
}

/// `add` refuses a node of any form over `runs`' runs or over `args` ([`a_run_for_each_form`]). The
/// same calls on `good`'s runs are accepted.
fn no_node_is_built_over(ts: &Terms, runs: Sample, args: &[Args], good: Sample, state: &str) {
    let at = |form: &str| format!("add of {form} {state}");
    let good_args = a_run_for_each_form(ts, good.leaf);
    for ((&(form, _, node), &run), good_run) in OVER_ARGS.iter().zip(args).zip(good_args) {
        ts.add(node(good_run));
        refused(&at(form), || ts.add(node(run)));
    }
    for &(form, node) in OVER_FIELDS {
        ts.add(node(good.fields));
        refused(&at(form), || ts.add(node(runs.fields)));
    }
    for &(form, node) in OVER_LEVELS {
        ts.add(node(good.levels));
        refused(&at(form), || ts.add(node(runs.levels)));
    }
}

/// The three kinds of run handle (`Args`, `Fields`, `LevelArgs`) go the way of term handles: one
/// made in a region cannot be read once the region is dropped, and no form of node can be built
/// over it.
///
/// This fails if a run table's ids are issued again, or if `add` takes a run of some form on trust.
#[test]
fn a_run_that_outlives_its_region_is_refused() {
    let ts = small_arena();
    let region = ts.scratch();
    let old = sample(&ts);
    let old_args = a_run_for_each_form(&ts, old.leaf);
    drop(region);
    in_every_state(&ts, |state, live| {
        let at = |call: &str| format!("{call} {state}");
        ts.arg(live.args, 1);
        refused_as_scratch(&at("arg"), || ts.arg(old.args, 1));
        ts.arg_vec(live.args);
        refused_as_scratch(&at("arg_vec"), || ts.arg_vec(old.args));
        refused_as_scratch(&at("ext_app_parts"), || ts.ext_app_parts(old.args));
        ts.field(live.fields, 1);
        refused_as_scratch(&at("field"), || ts.field(old.fields, 1));
        ts.level_arg_id(live.levels, 1);
        refused_as_scratch(&at("level_arg_id"), || ts.level_arg_id(old.levels, 1));
        ts.level_arg(live.levels, 1);
        refused_as_scratch(&at("level_arg"), || ts.level_arg(old.levels, 1));
        no_node_is_built_over(&ts, old, &old_args, live, state);
    });
}

/// An EMPTY run names nothing, so nothing about it can go stale: one kept past its region still
/// reads as empty, a scratch node may be built over it, and the copy that [`keep`] makes of that node
/// is a final node over an empty run. A final node cannot be built over it directly, as over any
/// scratch run.
///
/// This fails if an empty run is ever read as anything but empty.
#[test]
fn an_empty_run_that_outlives_its_region_is_still_empty() {
    let ts = small_arena();
    let region = ts.scratch();
    sample(&ts);
    let (args, fields, levels) = (ts.args(&[]), ts.fields(&[]), ts.level_args(&[]));
    drop(region);
    refused("a final node over a scratch run", || {
        ts.add(Tm::Con(SOME_CON, args))
    });
    refused("a final node over a scratch run", || {
        ts.add(Tm::RecTy(fields))
    });
    refused("a final node over a scratch run", || {
        ts.add(Tm::Def(DefId(0), levels))
    });
    let next = ts.scratch();
    sample(&ts);
    assert_eq!(ts.arg_vec(args), vec![]);
    let mut held = [
        ts.add(Tm::Con(SOME_CON, args)),
        ts.add(Tm::RecTy(fields)),
        ts.add(Tm::Def(DefId(0), levels)),
    ];
    let before = rendering(&ts, &held);
    keep(&ts, next, &mut held);
    assert_eq!(rendering(&ts, &held), before);
    assert!(held.iter().all(|&t| ts.children(t).is_empty()));
}

/// The public API is enough for a caller to keep part of a region ([`keep`]). The copies say what the
/// originals said, share what they shared (nodes and runs), and stand one after another, in the
/// originals' order, from where the final tables ended. Nothing else is written. After the guard's
/// end every handle of the region is refused, those of the copied terms too, and the copies read on.
///
/// This fails if a sealed region cannot be read in full, if what is added under the seal is not
/// final or is not the only thing written, or if the guard's end leaves a sealed region readable.
#[test]
fn what_is_copied_under_the_seal_survives_with_its_sharing_and_order_and_the_rest_does_not() {
    let ts = small_arena();
    // a final term and a final run, which the copied terms name and which are left alone
    let outside = universe(&ts, 7);
    let run_outside = ts.args(&[outside, outside]);
    let lengths_before = ts.final_lengths();
    let region = ts.scratch();
    let x = ts.name("x");
    let junk_1 = ts.add(Tm::I0);
    let leaf = universe(&ts, 0);
    let junk_2 = ts.add(Tm::App(leaf, junk_1));
    ts.args(&[junk_1, junk_2, leaf]);
    let arrow = ts.add(Tm::Pi(x, leaf, leaf)); // the leaf twice
    let run = ts.args(&[arrow, leaf, outside]);
    let (con_1, con_2) = (
        ts.add(Tm::Con(SOME_CON, run)),
        ts.add(Tm::Con(SOME_CON, run)),
    ); // one run twice
    let fields = ts.fields(&[(ts.name("a"), con_1), (ts.name("b"), con_2)]);
    let (record_type, record) = (ts.add(Tm::RecTy(fields)), ts.add(Tm::Rec(fields))); // again
    let levels = ts.level_args(&[constant(&ts, 3), constant(&ts, 4)]);
    let (def_1, def_2) = (
        ts.add(Tm::Def(DefId(0), levels)),
        ts.add(Tm::Def(DefId(1), levels)),
    );
    let junk_3 = ts.add(Tm::The(record, record_type));
    let over_the_final_run = ts.add(Tm::Con(SOME_CON, run_outside));
    let over_an_empty_run = ts.add(Tm::Con(SOME_CON, ts.args(&[])));
    let first = ts.add(Tm::The(record_type, record));
    let second = ts.add(Tm::App(def_1, def_2));
    let third = ts.add(Tm::App(over_the_final_run, over_an_empty_run));
    let reached = [
        leaf,
        arrow,
        con_1,
        con_2,
        record_type,
        record,
        def_1,
        def_2,
        over_the_final_run,
        over_an_empty_run,
        first,
        second,
        third,
    ];
    let dropped = [junk_1, junk_2, junk_3];

    // (given out of their order, and one of them twice)
    let mut held = vec![second, first, second, outside, third];
    let said = rendering(&ts, &held);
    let (copied, copies): (Vec<TmId>, Vec<TmId>) = keep(&ts, region, &mut held).into_iter().unzip();

    assert_eq!(
        rendering(&ts, &held),
        said,
        "the copies say and share what the originals did"
    );
    assert_eq!(held[3], outside, "a final handle is left as it is");
    assert_eq!(held[0], held[2]);
    assert_eq!(copied, reached, "what is reached is copied, oldest first");
    let places: Vec<usize> = copies.iter().map(|c| c.index() as usize).collect();
    let expected: Vec<usize> = (lengths_before[0]..).take(reached.len()).collect();
    assert_eq!(places, expected, "the copies are final, one after another");
    assert_eq!(
        [held[1], held[0], held[4]],
        [copies[10], copies[11], copies[12]],
        "the handles given are rewritten"
    );
    // one run stays one run
    let run_of = |t: TmId| match ts.get(t) {
        Tm::Con(_, run) => run,
        other => panic!("{other:?}"),
    };
    assert_eq!(run_of(copies[2]), run_of(copies[3]));
    assert_eq!(
        run_of(copies[8]),
        run_outside,
        "a final run is left as it is"
    );
    assert!(run_of(copies[9]).is_empty());
    // and the final tables grew by the nodes and the three scratch runs that were reached, no more
    let grown: Vec<usize> = (ts.final_lengths().iter().zip(lengths_before))
        .map(|(now, before)| now - before)
        .collect();
    assert_eq!(
        grown,
        [reached.len(), 2, 2, 3],
        "nodes, fields, level arguments, arguments"
    );
    for old in reached.into_iter().chain(dropped) {
        refused_as_scratch("a handle of the region after the guard's end", || {
            ts.get(old)
        });
    }
}

/// A caller that sets out to copy a handle of an EARLIER region learns of it in the arena's words
/// before it has copied anything: the handle has no place among the terms written
/// (`Terms::written_index`) and cannot be read. The guard ends with the refusal, and the arena goes on.
///
/// This fails if ids are issued again: the caller then copies whatever the new region holds under
/// the old handle, and goes on to submit a term that it did not build.
#[test]
fn keep_refuses_a_handle_of_an_earlier_region() {
    let ts = small_arena();
    let earlier = ts.scratch();
    let old = sample(&ts).system;
    drop(earlier);
    let lengths = ts.final_lengths();
    let region = ts.scratch();
    let live = sample(&ts).system;
    let mut held = [live, old];
    refused_as_scratch("keep", || keep(&ts, region, &mut held));
    assert_eq!(held, [live, old]);
    assert_eq!(ts.final_lengths(), lengths);
    refused_as_scratch("the region went with the refusal", || ts.get(live));
    let again = ts.scratch();
    let mut held = [sample(&ts).system];
    keep(&ts, again, &mut held);
    assert!(matches!(ts.get(held[0]), Tm::Sys(_)));
}

/// An arena that is dropped gives back the ids that it drew and did not issue, so arenas that come
/// and go one at a time spend one id for each term they add: a million of them, task arenas and
/// regions of the driver in turn, with one term each, spend a million ids of the session's 2³¹.
/// Arenas that draw in turn cannot give back, nor lengthen the stretch of ids they hold. Each new
/// stretch is twice as long as the last and the first is of 64, so they spend under three ids for
/// each that they issue, or 64.
///
/// This fails if an arena's end loses what it drew ahead. At a thousand ids an arena, two million
/// arenas would spend them all, and every arena of the session would be refused from then on.
#[test]
fn arenas_spend_few_ids_besides_those_they_issue() {
    let ts = small_arena();
    let one_term_in = |k: u32| {
        if k.is_multiple_of(2) {
            Terms::over(ts.shared()).add(Tm::I0)
        } else {
            let _region = ts.scratch();
            ts.add(Tm::I0)
        }
    };
    let spent_since = |first: TmId| one_term_in(0).index() - first.index();
    let first = one_term_in(0);
    (1..1_000_000).for_each(|k| ignore(one_term_in(k)));
    assert_eq!(spent_since(first), 1_000_000);

    for terms_each in [1, 10_000] {
        let first = one_term_in(0);
        let (a, b) = (Terms::over(ts.shared()), Terms::over(ts.shared()));
        (0..terms_each).for_each(|_| ignore((a.add(Tm::I0), b.add(Tm::I0))));
        drop((a, b));
        let spent = spent_since(first);
        assert!(
            spent <= 1 + 2 * (3 * terms_each).max(64),
            "{terms_each} terms each: {spent}"
        );
    }
}

/// An arena counts and places its own terms, whatever other arenas of the session draw meanwhile:
/// here another arena adds a term between every two, so that the handles' own numbers have gaps.
/// `Terms::nodes_written` rises by one for each term added. `Terms::len` lies above every handle
/// issued so far and at or below the next. `Terms::written_index` numbers an arena's scratch terms
/// 0, 1, 2, … in the order they were added since its scratch was last empty. It answers `None` for
/// a final handle, for another arena's, and for one whose region is gone, and the next region
/// counts from 0.
///
/// This fails if a count or an index is worked out from a handle's number, or outlives the term.
#[test]
fn an_arena_counts_and_places_its_own_terms_whatever_others_draw() {
    fn a_thousand_in_turn(ts: &Terms, other: &Terms) -> Vec<TmId> {
        let (mut added, at_first) = (Vec::<TmId>::new(), ts.nodes_written());
        for _ in 0..1_000 {
            other.add(Tm::I1);
            let place = ts.len();
            assert!(
                added
                    .last()
                    .is_none_or(|last| (last.index() as usize) < place)
            );
            added.push(ts.add(Tm::I0));
            assert!(place <= added[added.len() - 1].index() as usize);
            assert_eq!(ts.nodes_written() - at_first, added.len());
        }
        added
    }
    let ts = small_arena();
    let task = Terms::over(ts.shared());
    let finals = a_thousand_in_turn(&ts, &task);
    let region = ts.scratch();
    let ours = a_thousand_in_turn(&ts, &task);
    assert!(
        ours[999].index() - ours[0].index() > 999,
        "the handles have gaps"
    );
    let other = Terms::over(ts.shared());
    let theirs = a_thousand_in_turn(&other, &ts);
    for k in 0..1_000 {
        assert_eq!(
            (ts.written_index(ours[k]), other.written_index(theirs[k])),
            (Some(k), Some(k))
        );
        assert_eq!(
            (ts.written_index(theirs[k]), other.written_index(ours[k])),
            (None, None)
        );
        assert_eq!(
            (ts.written_index(finals[k]), other.written_index(finals[k])),
            (None, None)
        );
    }
    drop(region);
    assert!(ours.iter().all(|&t| ts.written_index(t).is_none()));
    let _next = ts.scratch();
    assert_eq!(ts.written_index(ts.add(Tm::I0)), Some(0));
}

/// There is one region. Opening it while it is open or sealed is refused in words and disturbs
/// nothing: the first guard still stands, the region is open or sealed as it was, and what was built
/// in it can be read and copied. A task's arena has no region to open.
///
/// This fails if the second call hands out a guard (dropping that guard would drop the region under
/// the first), or if the refusal opens, closes or empties the region.
#[test]
fn a_second_region_while_one_is_open_is_refused() {
    let ts = small_arena();
    let region = ts.scratch();
    let built = sample(&ts).system;
    for sealed in [false, true] {
        let said = words(&*outcome(|| ignore(ts.scratch())).expect_err("a second region"));
        assert!(said.contains("open already"), "{said}");
        assert!(matches!(ts.get(built), Tm::Sys(_)));
        assert_eq!(is_scratch(ts.add(Tm::I0)), !sealed, "what is added to");
        region.seal();
    }
    let mut held = [built];
    keep(&ts, region, &mut held);
    assert!(matches!(ts.get(held[0]), Tm::Sys(_)));

    let task = Terms::over(ts.shared());
    let said = words(&*outcome(|| ignore(task.scratch())).expect_err("a region in a task's arena"));
    assert!(said.contains("this is a task's arena"), "{said}");
}

/// The readers that also build: each makes a new term that shares leaves with the one it read.
const BUILD_ON_WHAT_THEY_READ: [&str; 3] = ["map_shape", "shift", "rebuild_free_vars"];

/// `ScratchRegion::seal`: from then until the guard ends, what is added (nodes and runs) is final, is
/// written where the final tables ended, and is counted as final. Everything in the region reads as it
/// did and keeps its place among the terms written there. Sealing again changes nothing. After the
/// guard's end the region's handles are refused, and what was added under the seal reads on.
///
/// This fails if the seal does nothing, empties the region, or is undone by a second seal; or if the
/// guard's end spares a sealed region, or takes with it what was added under the seal.
#[test]
fn under_the_seal_what_is_added_is_final_and_the_region_still_reads() {
    let ts = small_arena();
    let region = ts.scratch();
    let built = sample(&ts);
    assert!(built.args.is_scratch() && built.fields.is_scratch() && built.levels.is_scratch());
    let said = rendering(&ts, &[built.system]);
    let mut added = Vec::new();
    for _ in 0..2 {
        region.seal();
        let lengths = ts.final_lengths();
        assert_eq!([ts.len(), ts.nodes_written()], [lengths[0]; 2]);
        let new = sample(&ts);
        assert_eq!(new.leaf.index() as usize, lengths[0]);
        assert!(!is_scratch(new.system));
        assert!(!new.args.is_scratch() && !new.fields.is_scratch() && !new.levels.is_scratch());
        let grown: Vec<usize> = (ts.final_lengths().iter().zip(lengths))
            .map(|(now, before)| now - before)
            .collect();
        assert_eq!(
            grown,
            [3, 2, 2, 4],
            "nodes, fields, level arguments, arguments"
        );
        assert_eq!([ts.len(), ts.nodes_written()], [lengths[0] + 3; 2]);
        assert_eq!(ts.written_index(new.leaf), None);
        added.push(new.system);

        for (reader, read) in READERS {
            if !BUILD_ON_WHAT_THEY_READ.contains(reader) {
                read(&ts, built.system);
            }
        }
        assert_eq!(rendering(&ts, &[built.system]), said);
        assert_eq!(ts.arg_vec(built.args), [built.leaf, built.system]);
        assert_eq!(ts.field(built.fields, 1).1, built.system);
        assert_eq!(ts.level_arg(built.levels, 1), Level::constant(1));
        assert_eq!(
            [built.leaf, built.system].map(|t| ts.written_index(t)),
            [Some(0), Some(2)]
        );
    }
    drop(region);
    refused_as_scratch("a term of the region after the guard's end", || {
        ts.get(built.system)
    });
    refused_as_scratch("a run of the region after the guard's end", || {
        ts.arg(built.args, 0)
    });
    assert_eq!(ts.written_index(built.leaf), None);
    for new in added {
        assert_eq!(rendering(&ts, &[new]), said);
    }
}

/// A final node or run names final things only. So under the seal, where what is added is final,
/// nothing can be built on what is in the region, alive and readable though it is: `add` refuses a
/// term of the region as a child, in every form and at every position, and a run of the region under
/// every form, be it empty or a run of final terms; `args`, `fields` and the helpers for path types
/// refuse its terms; and so do the arena's own calls that share leaves with the term they read. A
/// caller copies children first.
///
/// This fails if anything final can come to name something scratch: it would name nothing once the
/// region is dropped.
#[test]
fn under_the_seal_nothing_final_can_name_what_is_in_the_region() {
    let ts = small_arena();
    let older = sample(&ts);
    let region = ts.scratch();
    let inside = sample(&ts);
    let args_inside = a_run_for_each_form(&ts, inside.leaf);
    let of_final_terms = Sample {
        args: ts.args(&[older.leaf, older.system]),
        fields: ts.fields(&[(ts.name("a"), older.leaf)]),
        ..inside
    };
    let args_of_final_terms = a_run_for_each_form(&ts, older.leaf);
    let (no_args, no_fields, no_levels) = (ts.args(&[]), ts.fields(&[]), ts.level_args(&[]));
    region.seal();
    let (state, outside) = ("under the seal", sample(&ts));
    nothing_is_built_on(&ts, inside.leaf, outside.leaf, state);
    no_node_is_built_over(&ts, inside, &args_inside, outside, state);
    no_node_is_built_over(&ts, of_final_terms, &args_of_final_terms, outside, state);
    let over_nothing = [
        Tm::Con(SOME_CON, no_args),
        Tm::RecTy(no_fields),
        Tm::Def(DefId(0), no_levels),
    ];
    for node in over_nothing {
        refused("a final node over an empty run of the region", || {
            ts.add(node)
        });
    }
    for (reader, read) in READERS {
        if BUILD_ON_WHAT_THEY_READ.contains(reader) {
            read(&ts, outside.system);
            refused(&format!("{reader} {state}"), || read(&ts, inside.system));
        }
    }
}

// ---------------------------------------------------------------------------------- task arenas

/// A sample, with a name, a level and a literal that the session's tables do not hold yet, so that
/// a task's arena mints them in its own scratch. `tag` tells one arena's values from another's.
#[derive(Clone, Copy, Debug)]
struct Minted {
    sample: Sample,
    name: Name,
    level: LevelId,
    lit: LitId,
}

fn mint(task: &Terms, tag: u32) -> Minted {
    Minted {
        sample: sample(task),
        name: task.name(&format!("minted-{tag}")),
        level: task.level(Level::param(LevelParam(tag), 1)),
        lit: task.lit(literal(&tag.to_le_bytes())).0,
    }
}

/// Every way of showing `here` what another arena made, `theirs`, is refused, the reads in words
/// that contain `reads_say`. `own` is alive in `here` and is what the controls use.
fn refuses_all_of(here: &Terms, theirs: Minted, own: Sample, state: &str, reads_say: &str) {
    let (x, live, their) = (here.name("x"), own.leaf, theirs.sample);
    let at = |call: &str| format!("{call} {state}");
    for (reader, read) in READERS {
        read(here, own.system);
        refused_saying(reads_say, &at(reader), || read(here, their.system));
    }
    refused_saying(reads_say, &at("arg"), || here.arg(their.args, 0));
    refused_saying(reads_say, &at("arg_vec"), || here.arg_vec(their.args));
    refused_saying(reads_say, &at("field"), || here.field(their.fields, 0));
    refused_saying(reads_say, &at("level_arg_id"), || {
        here.level_arg_id(their.levels, 0)
    });
    refused_saying(reads_say, &at("name_str"), || here.name_str(theirs.name));
    refused_saying(reads_say, &at("get_level"), || here.get_level(theirs.level));
    refused_saying(reads_say, &at("with_level"), || {
        here.with_level(theirs.level, |_| ())
    });
    refused_saying(reads_say, &at("get_lit"), || here.get_lit(theirs.lit));
    refused_saying(reads_say, &at("with_lit"), || {
        here.with_lit(theirs.lit, |_| ())
    });
    let nodes = [
        ("add, a term", Tm::The(live, their.leaf)),
        ("add, an argument run", Tm::Con(SOME_CON, their.args)),
        ("add, a field run", Tm::RecTy(their.fields)),
        ("add, a level-argument run", Tm::Def(DefId(0), their.levels)),
        ("add, a binder's name", Tm::Lam(theirs.name, live)),
        ("add, a field's name", Tm::Proj(live, theirs.name)),
        ("add, a level", Tm::Type(theirs.level)),
        ("add, a literal", Tm::Lit(theirs.lit)),
    ];
    for (part, node) in nodes {
        refused(&at(part), || here.add(node));
    }
    refused(&at("args"), || here.args(&[live, their.leaf]));
    refused(&at("fields, the term"), || here.fields(&[(x, their.leaf)]));
    refused(&at("fields, the name"), || {
        here.fields(&[(theirs.name, live)])
    });
    refused(&at("level_args"), || here.level_args(&[theirs.level]));
}

/// What a task's arena makes is refused by the DRIVER, at once and however far the driver has grown
/// since, in its final tables or in its region.
///
/// This fails if a task's arena numbers what it makes from the length of its snapshot: the driver
/// then refuses such a handle only until it has grown past that number, and from then on reads it
/// as a node of its own (the second and third rounds answer). It also fails if the driver's region
/// and a task's arena draw their ids from separate counters (the third round).
#[test]
fn the_driver_refuses_a_task_arenas_handles_however_far_it_grows() {
    let ts = small_arena();
    let task = Terms::over(ts.shared());
    let theirs = mint(&task, 1);
    refuses_all_of(&ts, theirs, sample(&ts), "at once", "SCRATCH handle");
    let grow = || {
        for _ in 0..100_000 {
            let t = ts.add(Tm::I0);
            ts.args(&[t]);
            ts.fields(&[(ts.name("x"), t)]);
            ts.level_args(&[constant(&ts, 0)]);
        }
    };
    grow();
    // (what the driver interns is final whether or not its region is open)
    (100..600).for_each(|tag| ignore(mint(&ts, tag)));
    refuses_all_of(
        &ts,
        theirs,
        sample(&ts),
        "after 100,000 final nodes and runs",
        "SCRATCH handle",
    );
    let region = ts.scratch();
    grow();
    refuses_all_of(
        &ts,
        theirs,
        sample(&ts),
        "after 100,000 nodes and runs in its region",
        "SCRATCH handle",
    );
    drop(region);
    // and the task's arena still reads them
    assert!(matches!(task.get(theirs.sample.system), Tm::Sys(_)));
}

/// Task arenas over one session refuse each other's terms, runs, names, levels and literals: two
/// that are alive together, and one opened after the other is gone. Each has made as much as the
/// other, so that every row of the one has a row of the other in the same place.
///
/// This fails if each arena counts its scratch ids for itself: the same ids then name rows in both.
#[test]
fn task_arenas_refuse_each_others_handles() {
    let ts = small_arena();
    let (a, b) = (Terms::over(ts.shared()), Terms::over(ts.shared()));
    let (of_a, of_b) = (mint(&a, 1), mint(&b, 2));
    refuses_all_of(&b, of_a, of_b.sample, "in a sibling", "SCRATCH handle");
    refuses_all_of(&a, of_b, of_a.sample, "in a sibling", "SCRATCH handle");
    drop(a);
    refuses_all_of(
        &b,
        of_a,
        of_b.sample,
        "in a sibling, its arena gone",
        "SCRATCH handle",
    );
    let c = Terms::over(ts.shared());
    let of_c = mint(&c, 3);
    refuses_all_of(&c, of_a, of_c.sample, "in a later arena", "SCRATCH handle");
}

/// A task's arena sees the final tables as they were published when it was opened. What the driver
/// has made final since (terms, runs, a name, a level, a literal) is refused there in words, before
/// it is published and after, and an arena opened after the publication reads it. A driver refuses
/// in the same words a final handle past what it has written, which only another session can have
/// issued.
///
/// This fails if a task's arena reads past its snapshot, or if a refusal is the table's own panic
/// about an index.
#[test]
fn a_final_handle_past_what_an_arena_sees_is_refused_in_words() {
    let mut g = session();
    let task = Terms::over(g.terms().shared());
    let own = sample(&task);
    let late = mint(g.terms(), 1);
    for state in ["before it is published", "after it is published"] {
        refuses_all_of(&task, late, own, state, "this arena sees");
        g.discard_open_terms();
        g.terms().settle();
    }
    let newer = Terms::over(g.terms().shared());
    let said = rendering(g.terms(), &[late.sample.system]);
    assert_eq!(rendering(&newer, &[late.sample.system]), said);
    assert_eq!(newer.name_str(late.name), g.terms().name_str(late.name));

    let emptier = Terms::with_capacity(ArenaCapacity::SMALL).expect("an arena is reserved");
    let state = "in a driver that has written less";
    refuses_all_of(&emptier, late, sample(&emptier), state, "this arena sees");
}

// ---------------------------------------------------------------------------------------- doors

/// The places where a data signature holds a term.
const PLACES_IN_A_DATA_SIGNATURE: [&str; 8] = [
    "a parameter's type",
    "an index's type",
    "a field's type",
    "a recursive field's domain",
    "a recursive field's index",
    "a target index",
    "a face's cofibration",
    "a face's term",
];

/// `data X … : Type 2 where c : … → X …` with `t` in the given place and final terms elsewhere.
fn data_holding(g: &Globals, place: usize, t: TmId) -> DataSig {
    let ts = g.terms();
    let ty = universe(ts, 0);
    let (mut params, mut indices, mut con) = (vec![], vec![], constructor("c"));
    let recursive = |doms, indices| FieldSig::Rec {
        name: "r".into(),
        doms,
        sort: 0,
        indices,
    };
    match place {
        0 => params.push(("P".to_string(), t)),
        1 => {
            indices.push(("i".to_string(), t));
            con.target_indices.push(ty);
        }
        2 => con.fields.push(FieldSig::Ext {
            name: "a".into(),
            ty: t,
        }),
        3 => con
            .fields
            .push(recursive(vec![("d".to_string(), t)], vec![])),
        4 => {
            indices.push(("i".to_string(), universe(ts, 1)));
            con.fields.push(recursive(vec![], vec![t]));
            con.target_indices.push(ty);
        }
        5 => {
            indices.push(("i".to_string(), universe(ts, 1)));
            con.target_indices.push(t);
        }
        6 | 7 => {
            con.dims.push("i".into());
            let at_zero = ts.add(Tm::CofEq(ts.add(Tm::Var(Ix(0))), ts.add(Tm::I0)));
            con.boundary
                .push(if place == 6 { (t, ty) } else { (at_zero, t) });
        }
        _ => unreachable!(),
    }
    DataSig {
        level_names: vec![],
        level: Level::constant(2),
        params,
        sorts: vec![SortSig {
            name: "X".into(),
            indices,
        }],
        cons: vec![con],
    }
}

/// `record R … : Type 2 where …` with `t` as its parameter's type or as its field's.
fn record_holding(as_parameter: bool, t: TmId) -> RecordSig {
    let held = vec![("p".to_string(), t)];
    RecordSig {
        name: "R".into(),
        level_names: vec![],
        level: Level::constant(2),
        params: if as_parameter { held.clone() } else { vec![] },
        fields: if as_parameter { vec![] } else { held },
    }
}

/// A call that hands the session a term, named, taking the term to hand it.
type Door = (String, Box<dyn Fn(&mut Globals, TmId)>);

/// Every one-shot door and every `prepare_…` door, once for each place where what it takes holds a
/// term.
fn doors() -> Vec<Door> {
    let door = |name: &str, call: fn(&mut Globals, TmId)| -> Door { (name.into(), Box::new(call)) };
    let mut doors = vec![
        door("add_definition, the type", |g, t| {
            let body = universe(g.terms(), 0);
            ignore(g.add_definition("x", &[], t, body))
        }),
        door("add_definition, the body", |g, t| {
            let ty = universe(g.terms(), 1);
            ignore(g.add_definition("x", &[], ty, t))
        }),
        door("add_assumed_definition", |g, t| {
            ignore(g.add_assumed_definition("x", &[], t))
        }),
        door("prepare_definition, the type", |g, t| {
            let body = universe(g.terms(), 0);
            ignore(g.prepare_definition("x", &[], t, body))
        }),
        door("prepare_definition, the body", |g, t| {
            let ty = universe(g.terms(), 1);
            ignore(g.prepare_definition("x", &[], ty, t))
        }),
        door("prepare_assumed_definition", |g, t| {
            ignore(g.prepare_assumed_definition("x", &[], t))
        }),
        door("add_record, a parameter's type", |g, t| {
            ignore(g.add_record(&record_holding(true, t)))
        }),
        door("add_record, a field's type", |g, t| {
            ignore(g.add_record(&record_holding(false, t)))
        }),
        door("prepare_record, a parameter's type", |g, t| {
            ignore(g.prepare_record(&record_holding(true, t)))
        }),
        door("prepare_record, a field's type", |g, t| {
            ignore(g.prepare_record(&record_holding(false, t)))
        }),
    ];
    for (place, name) in PLACES_IN_A_DATA_SIGNATURE.iter().enumerate() {
        doors.push((
            format!("add_data, {name}"),
            Box::new(move |g, t| ignore(g.add_data(&data_holding(g, place, t)))),
        ));
        doors.push((
            format!("prepare_data, {name}"),
            Box::new(move |g, t| ignore(g.prepare_data(data_holding(g, place, t)))),
        ));
    }
    doors
}

/// `item` alone in a load, which admits it.
fn loaded(g: &mut Globals, item: PreparedItem) {
    let load = g.begin_checking(&[&item]);
    let checked = load.worker(StackBudget::UNLIMITED).check(item);
    checked.verdict.expect("an honest item is admitted");
    assert_eq!(g.finish_checking(load), 1);
}

/// The session admits an honest item of each kind, one of them built in a region and copied out of
/// it and one of them in a load, and has taken nothing on trust.
fn goes_on(g: &mut Globals) {
    let region = g.terms().scratch();
    let mut held = [universe(g.terms(), 1), universe(g.terms(), 0)];
    keep(g.terms(), region, &mut held);
    (g.add_definition("honest", &[], held[0], held[1])).expect("an honest definition is admitted");
    let (ty, body) = (universe(g.terms(), 1), universe(g.terms(), 0));
    let prepared = g.prepare_definition("honest-in-two-steps", &[], ty, body);
    loaded(g, PreparedItem::Def(prepared));
    let field = universe(g.terms(), 0);
    (g.add_data(&data_holding(g, 2, field))).expect("an honest data declaration is admitted");
    (g.add_record(&record_holding(false, field))).expect("an honest record is admitted");
    assert!(
        g.trust_report().is_clean_under::<crate::judged::Decides>(),
        "{:?}",
        g.trust_report()
    );
}

/// Every door refuses a scratch handle in words, whether its region has been dropped or it is alive
/// in a task's arena, as a root or anywhere in a signature. Nothing is installed, a one-shot door spends the id that its
/// candidate was to get, a `prepare_…` door keeps the id that it took, which `abandon_prepared` spends,
/// the trust report stays clean, and the session then goes on to admit honest items.
/// The same call with a final handle to the same term is not refused (what the checker
/// then makes of the item is not the point). All this in a new session and in one that has admitted
/// a definition, where a door closes its item's block without walking it.
///
/// This fails if a door reads a scratch handle as a position in the final tables, lets one into a
/// block, hands the refused call's id to a later item, or leaves the arena half closed when it refuses.
#[test]
fn every_door_refuses_a_scratch_handle_and_the_session_goes_on() {
    let origins = ["a region that has been dropped", "a task's arena"];
    for (door, call) in doors() {
        let mut g = session();
        let final_handle = universe(g.terms(), 0);
        call(&mut g, final_handle);

        for (origin, used) in origins.into_iter().flat_map(|o| [(o, false), (o, true)]) {
            let mut g = session();
            if used {
                let [ty, body] = [1, 0].map(|n| universe(g.terms(), n));
                g.add_definition("earlier", &[], ty, body)
                    .expect("well typed");
            }
            let task = Terms::over(g.terms().shared());
            let scratch_handle = if origin == "a task's arena" {
                universe(&task, 0)
            } else {
                let _region = g.terms().scratch();
                universe(g.terms(), 0)
            };
            let rows = |g: &Globals| [g.defs().len(), g.datas().len(), g.records().len()];
            let held = |g: &Globals| g.item_refs().collect::<Vec<_>>();
            let (before, mut expected) = (held(&g), rows(&g));
            let what = format!("{door}, given a handle of {origin}");
            refused(&what, || call(&mut g, scratch_handle));
            assert_eq!(held(&g), before, "{what}");
            if door.starts_with("prepare") {
                assert_eq!(rows(&g), expected, "{what}");
                g.abandon_prepared();
            }
            for (kind, of_kind) in ["def", "data", "record"].iter().enumerate() {
                let (_, what_it_takes) = door.split_once('_').expect("a door's name");
                let assumed = kind == 0 && what_it_takes.starts_with("assumed");
                expected[kind] += usize::from(what_it_takes.starts_with(of_kind) || assumed);
            }
            assert_eq!(rows(&g), expected, "{what}");
            assert_eq!(g.next_data_id().0 as usize, expected[1], "{what}");
            assert!(
                g.trust_report().is_clean_under::<crate::judged::Decides>(),
                "{what}"
            );
            goes_on(&mut g);
        }
    }
}

/// The guard borrows the arena, so a door, which takes the session exclusively, cannot be called
/// while a guard is alive. Safe Rust can still LEAK a guard (`std::mem::forget`), which ends the
/// borrow and never drops the region. That costs the caller the region's handles and not the
/// session: a call that takes the session exclusively knows that no guard can be alive when it is
/// entered, and drops a region that it finds open or sealed. So after a leak, of an open region or
/// of a sealed one, every door refuses in words what was built in the leaked region, and so does the
/// arena from then on; the region can be opened again, which until then is refused; and what was
/// built or prepared before the leak is admitted.
///
/// This fails if a door leaves the leaked region as it finds it. If the region is open, the door
/// then panics over its own bookkeeping, in words that blame the kernel, and so does every door after
/// it. If it is sealed, the region can never be opened again.
#[test]
fn a_leaked_guard_costs_its_handles_and_not_the_session() {
    let doors = doors();
    // the calls that are given no term to build on: each is run on what was made before the leak
    type Other = (
        &'static str,
        fn(&mut Globals) -> Box<dyn FnOnce(&mut Globals)>,
    );
    let others: [Other; 11] = [
        ("discard_open_terms", |_| {
            Box::new(|g| g.discard_open_terms())
        }),
        ("abandon_prepared", |_| Box::new(|g| g.abandon_prepared())),
        ("set_limits", |_| Box::new(|g| g.set_limits(g.limits()))),
        ("bind_native_literals", |_| {
            Box::new(|g| ignore(g.bind_native_literals(literal(&[]).ext, SOME_SORT)))
        }),
        ("bind_native_op", |_| {
            Box::new(|g| ignore(g.bind_native_op(literal(&[]).ext, 0, DefId(0))))
        }),
        ("begin_checking", |_| {
            Box::new(|g| {
                let checking = g.begin_checking(&[]);
                g.finish_checking(checking);
            })
        }),
        ("finish_checking", |g| {
            let [ty, body] = [1, 0].map(|n| universe(g.terms(), n));
            let item = PreparedItem::Def(g.prepare_definition("loaded", &[], ty, body));
            let checking = g.begin_checking(&[&item]);
            let checked = checking.worker(StackBudget::UNLIMITED).check(item);
            checked.verdict.expect("well typed");
            Box::new(|g| assert_eq!(g.finish_checking(checking), 1))
        }),
        ("a load of a definition", |g| {
            let [ty, body] = [1, 0].map(|n| universe(g.terms(), n));
            let prepared = g.prepare_definition("prepared", &[], ty, body);
            Box::new(|g| loaded(g, PreparedItem::Def(prepared)))
        }),
        ("a load of a data declaration", |g| {
            let field = universe(g.terms(), 0);
            let mut sig = data_holding(g, 2, field);
            (sig.sorts[0].name, sig.cons[0].name) = ("Prepared".into(), "prepared".into());
            let prepared = g.prepare_data(sig);
            Box::new(|g| loaded(g, PreparedItem::Data(prepared)))
        }),
        ("a load of a record", |g| {
            let mut sig = record_holding(false, universe(g.terms(), 0));
            sig.name = "Prepared".into();
            let prepared = g.prepare_record(&sig);
            Box::new(|g| loaded(g, PreparedItem::Record(prepared)))
        }),
        ("add_definition", |g| {
            let [ty, body] = [1, 0].map(|n| universe(g.terms(), n));
            Box::new(move |g| ignore(g.add_definition("x", &[], ty, body).expect("well typed")))
        }),
    ];
    for (state, sealed) in [("open", false), ("sealed", true)] {
        let leaked = |g: &mut Globals| {
            let region = g.terms().scratch();
            let stray = universe(g.terms(), 0);
            if sealed {
                region.seal();
            }
            #[expect(
                clippy::mem_forget,
                reason = "the test asks what the kernel does after a leak"
            )]
            std::mem::forget(region);
            assert!(matches!(g.terms().get(stray), Tm::Type(_)));
            let added = g.terms().add(Tm::I0);
            assert_eq!(
                is_scratch(added),
                !sealed,
                "a leak leaves the region {state}"
            );
            let said = words(&*outcome(|| drop(g.terms().scratch())).expect_err("a second region"));
            assert!(said.contains("open already"), "{said}");
            stray
        };
        let recovered = |g: &mut Globals, stray: TmId, what: &str| {
            refused_as_scratch(what, || g.terms().get(stray));
            drop(g.terms().scratch());
            g.abandon_prepared(); // (a `prepare_…` door that refuses keeps its id)
            goes_on(g);
        };
        for (door, call) in &doors {
            let what = format!("{door} after the guard of the {state} region was leaked");
            let mut g = session();
            let stray = leaked(&mut g);
            refused(&what, || call(&mut g, stray));
            recovered(&mut g, stray, &what);
        }
        for (door, before_the_leak) in others {
            let what = format!("{door} after the guard of the {state} region was leaked");
            let mut g = session();
            let call = before_the_leak(&mut g);
            let stray = leaked(&mut g);
            call(&mut g);
            recovered(&mut g, stray, &what);
        }
    }
}

/// What a check costs, and so what it comes to at a step limit, is the same whatever other arenas
/// of the session draw ids while it runs. The item is one whose check, with debug assertions, builds many
/// terms in its task's arena: `data X where leaf : X; node : X → X → X; p : (i : 𝕀) → X [i = 0 ↦ a full tree]`.
/// It is checked alone, and beside a thread that keeps adding terms to task arenas of its own, as
/// another worker of a parallel load would.
///
/// It would fail if something counted the terms an arena had built by the difference of two ids. An
/// arena that cannot lengthen its stretch of ids, because another has drawn since, goes on in a new
/// stretch further up, so the difference takes in the other arena's ids. The one such
/// charge in a task is made where what the kernel derived is checked again, in a store of its own whose
/// steps no figure shows. So that charge cannot make the test fail. It holds that a check's
/// steps and verdict are the same beside a sibling.
#[test]
fn a_checks_steps_and_verdict_do_not_depend_on_what_other_arenas_draw() {
    fn full_tree(ts: &Terms, own: DataId, depth: u32) -> TmId {
        let (con, subtrees) = match depth {
            0 => (0, vec![]),
            _ => (
                1,
                vec![full_tree(ts, own, depth - 1), full_tree(ts, own, depth - 1)],
            ),
        };
        ts.add(Tm::Con(ConRef { data: own, con }, ts.args(&subtrees)))
    }
    let check = |max_steps: u64, beside_a_sibling: bool| -> (bool, u64) {
        // (prepared under the default limit: deriving this declaration writes more terms than its check takes steps, since what is
        // derived is no longer checked again in the task's own books)
        let mut g = crate::judged::judged(Globals::with_limits(session().limits()));
        let (ts, own) = (g.terms(), g.next_data_id());
        let (mut node, mut p) = (constructor("node"), constructor("p"));
        node.fields = (["l", "r"].into_iter())
            .map(|name| FieldSig::Rec {
                name: name.into(),
                doms: vec![],
                sort: 0,
                indices: vec![],
            })
            .collect();
        p.dims.push("i".into());
        let at_zero = ts.add(Tm::CofEq(ts.add(Tm::Var(Ix(0))), ts.add(Tm::I0)));
        p.boundary.push((at_zero, full_tree(ts, own, 10)));
        let item = PreparedItem::Data(g.prepare_data(DataSig {
            level_names: vec![],
            level: Level::constant(1),
            params: vec![],
            sorts: vec![SortSig {
                name: "X".into(),
                indices: vec![],
            }],
            cons: vec![constructor("leaf"), node, p],
        }));
        g.set_limits(session().limits().with_max_steps(max_steps));
        let checking = g.begin_checking(&[&item]);
        let shared = g.terms().shared();
        let (drawing, done) = (AtomicBool::new(false), AtomicBool::new(false));
        let outcome = std::thread::scope(|scope| {
            if beside_a_sibling {
                scope.spawn(|| {
                    while !done.load(Ordering::Relaxed) {
                        let sibling = Terms::over(shared);
                        (0..100).for_each(|_| ignore(sibling.add(Tm::I0)));
                        drawing.store(true, Ordering::Relaxed);
                    }
                });
                while !drawing.load(Ordering::Relaxed) {
                    std::hint::spin_loop();
                }
            }
            // (the sibling is told to stop even if the check panics: the scope waits for it)
            let check = || checking.worker(StackBudget::UNLIMITED).check(item);
            let outcome = catch_unwind(AssertUnwindSafe(check));
            done.store(true, Ordering::Relaxed);
            outcome.unwrap_or_else(|panic| std::panic::resume_unwind(panic))
        });
        g.finish_checking(checking);
        (outcome.verdict.is_ok(), outcome.cost.steps)
    };
    let (admitted, steps) = check(Limits::DEFAULT_MAX_STEPS, false);
    assert!(admitted);
    // (a limit that the check meets if it is charged a tenth more)
    for max_steps in [Limits::DEFAULT_MAX_STEPS, steps + steps / 10] {
        for beside_a_sibling in [false, true, true, true] {
            assert_eq!(check(max_steps, beside_a_sibling), (true, steps));
        }
    }
}

// ---------------------------------------------------------------------------------- full tables

/// A table, an arena that has room for 8 entries in it, and a call that adds `n` entries to it
/// over `t`.
type Adds = (ArenaTable, ArenaCapacity, fn(&Terms, TmId, usize));
fn a_small_arena_for_each_table() -> [Adds; 4] {
    let roomy = ArenaCapacity {
        nodes: 64,
        runs: 64,
        interned: 1 << 10,
    };
    let (few_nodes, short_runs) = (
        ArenaCapacity { nodes: 8, ..roomy },
        ArenaCapacity { runs: 8, ..roomy },
    );
    [
        (ArenaTable::Nodes, few_nodes, |ts, t, n| {
            ignore((0..n).fold(t, |t, _| ts.add(Tm::InS(t))))
        }),
        (ArenaTable::Args, short_runs, |ts, t, n| {
            ignore(ts.args(&vec![t; n]))
        }),
        (ArenaTable::Fields, short_runs, |ts, t, n| {
            ignore(ts.fields(&vec![(ts.name("x"), t); n]))
        }),
        (ArenaTable::LevelArgs, short_runs, |ts, _, n| {
            ignore(ts.level_args(&vec![constant(ts, 0); n]))
        }),
    ]
}

/// The table that a full arena's refusal names.
fn table_named(refusal: &(dyn std::any::Any + Send)) -> ArenaTable {
    match refusal.downcast_ref::<ResourceLimitExceeded>() {
        Some(ResourceLimitExceeded {
            resource: Resource::TermArena(ArenaFull::Table { table, .. }),
            ..
        }) => *table,
        _ => panic!("not a full table's refusal: {}", words(refusal)),
    }
}

/// Each of a region's four tables, and of a task arena's, holds exactly as many entries as the arena
/// reserved for the final table of its kind, so `--arena-nodes` stops a caller that writes nodes or
/// runs without end. The refusal is the arena's own and names the table. What was written still
/// reads, and once the guard has ended the next region has the room again.
///
/// This fails if a scratch table grows past the capacity of the final table of its kind, refuses
/// before it, or keeps its entries when its region is dropped.
#[test]
fn a_region_holds_as_much_as_the_arena_has_room_for_and_no_more() {
    for (table, capacity, add) in a_small_arena_for_each_table() {
        let ts = Terms::with_capacity(capacity).expect("a tiny arena is reserved");
        let fills = |ts: &Terms, whose: &str| {
            let built = universe(ts, 0); // (one of the eight nodes)
            add(ts, built, if table == ArenaTable::Nodes { 7 } else { 8 });
            let refusal = outcome(|| add(ts, built, 1)).expect_err("no room");
            assert_eq!(table_named(&*refusal), table, "{whose}");
            assert!(matches!(ts.get(built), Tm::Type(_)), "{whose}, {table:?}");
        };
        for whose in ["the first region", "the next region"] {
            let _region = ts.scratch();
            fills(&ts, whose);
        }
        fills(&Terms::over(ts.shared()), "a task's arena");
        assert_eq!(ts.final_lengths(), [0; 4], "{table:?}");
    }
}

/// A final table that has no room for what is added under the seal raises the arena's resource
/// limit, naming the table, as it does with no region. The region stays sealed and reads as it did,
/// and there is still room for less. (What a caller had copied by then stays, as nodes that nothing
/// names: the kernel takes nothing final back.)
///
/// This fails if the refusal opens, closes or empties the region.
#[test]
fn a_table_that_fills_under_the_seal_is_refused_as_ever_and_the_region_stands() {
    for (table, capacity, add) in a_small_arena_for_each_table() {
        let ts = Terms::with_capacity(capacity).expect("a tiny arena is reserved");
        let outside = universe(&ts, 0);
        let region = ts.scratch();
        let built = sample(&ts).system;
        let said = rendering(&ts, &[built]);
        region.seal();
        let refusal = outcome(|| add(&ts, outside, 9)).expect_err("no room");
        assert_eq!(table_named(&*refusal), table);
        assert_eq!(rendering(&ts, &[built]), said, "{table:?}");
        let still_sealed = match table {
            ArenaTable::Nodes => !ts.args(&[outside]).is_scratch(),
            _ => !is_scratch(ts.add(Tm::I0)),
        };
        assert!(still_sealed, "{table:?}");
        // (what is added is final with the region closed too: only a region in use refuses a second)
        let said = words(&*outcome(|| ignore(ts.scratch())).expect_err("a second region"));
        assert!(said.contains("open already"), "{table:?}: {said}");
        drop(region);
        refused_as_scratch("a handle of the region after the guard's end", || {
            ts.get(built)
        });
    }
}

/// The program that showed the fault, call for call, with a region where it
/// had `mark` and `discard_to`. It builds `(A : Type 0) → A`, drops it, builds
/// `(A : Type 0) → (A : Type 0) → Type 0`, and gives the door the handle it kept of the first. With
/// the fault the second term took the first one's number, and the door checked it and installed it
/// under the caller's name, without a word.
///
/// This fails if the two terms get one number, or if the door takes the handle that was kept.
#[test]
fn the_program_that_had_another_term_installed_is_refused() {
    let mut g = session();
    let ts = g.terms();
    let (t0, t1, a) = (universe(ts, 0), universe(ts, 1), ts.name("A"));
    let region = ts.scratch();
    let v = ts.add(Tm::Var(Ix(0)));
    let meant = ts.add(Tm::Pi(a, t0, v));
    drop(region);
    let region = ts.scratch();
    let x = ts.add(Tm::Pi(a, t0, t0));
    let other = ts.add(Tm::Pi(a, t0, x));
    assert_ne!(meant, other, "one number for two terms");
    drop(region);
    let (before, rows) = (g.item_refs().count(), g.defs().len());
    refused_as_scratch("add_definition, given the handle that was kept", || {
        g.add_definition("what-I-meant", &[], t1, meant)
    });
    assert_eq!(g.item_refs().count(), before, "something was installed");
    assert_eq!(g.defs().len(), rows + 1, "the candidate's id is spent");
    goes_on(&mut g);
}

// ---------------------------------------------------------------------- hands

fn two_hands(g: &mut Globals) -> (Globals, Globals) {
    (g.hand(), g.hand())
}

/// A hand's door, given another hand's live scratch handle whose number this hand's own leaked region
/// holds too: refused in words, and the hand goes on.
#[test]
fn every_door_of_a_hand_refuses_another_hands_handle() {
    for (door, call) in doors() {
        for leak in [false, true] {
            let mut g = session();
            let (other, mut here) = two_hands(&mut g);
            let theirs = other.terms().scratch();
            let handle = universe(other.terms(), 0);
            assert!(is_scratch(handle));
            if leak {
                let mine = here.terms().scratch();
                assert_eq!(universe(here.terms(), 1), handle, "the numbers coincide");
                #[expect(
                    clippy::mem_forget,
                    reason = "the test asks what the kernel does after a leak"
                )]
                std::mem::forget(mine);
            }
            let what = format!("{door} on a hand, leak {leak}");
            refused(&what, || call(&mut here, handle));
            here.abandon_prepared();
            assert!(
                here.trust_report()
                    .is_clean_under::<crate::judged::Decides>(),
                "{what}"
            );
            drop(theirs);
            goes_on(&mut here);
        }
    }
}

/// The same for the doors of a promise, and for `judge`.
#[test]
fn the_doors_of_a_promise_refuse_another_hands_handle() {
    use antt_terms::globals::Statement;
    let cost = &mut TaskCost::default();
    for leak in [false, true] {
        let mut g = session();
        let (ty_big, ty_small) = (universe(g.terms(), 1), universe(g.terms(), 0));
        g.begin_group();
        let top = g.terms().add(Tm::CofTop);
        g.add_symbol(cost, "sym", top).expect("symbol");
        g.add_owing(cost, "owed", &[], ty_big).expect("owing");
        let p = g.promise().expect("free");
        let (other, mut here) = two_hands(&mut g);
        let region = other.terms().scratch();
        let theirs: Vec<TmId> = (0..32).map(|_| universe(other.terms(), 0)).collect();
        let mut next = theirs.iter().copied();
        let mut shown = |here: &Globals| -> TmId {
            let t = next.next().expect("enough");
            if leak {
                let mine = here.terms().scratch();
                loop {
                    let m = universe(here.terms(), 5);
                    assert!(m.index() <= t.index(), "the numbers coincide");
                    if m == t {
                        break;
                    }
                }
                #[expect(
                    clippy::mem_forget,
                    reason = "the test asks what the kernel does after a leak"
                )]
                std::mem::forget(mine);
            }
            t
        };
        let holds = |here: &Globals, ty, tm| {
            here.judge(&[], Statement::Holds { ty, tm })
                .map(|it| it.is_some())
        };
        let t = shown(&here);
        assert!(
            outcome(|| holds(&here, t, ty_small)).is_err(),
            "judge, the type"
        );
        assert!(
            outcome(|| holds(&here, ty_big, t)).is_err(),
            "judge, the term"
        );
        here.discard_open_terms();
        here.begin_group();
        let t = shown(&here);
        refused("add_symbol", || ignore(here.add_symbol(cost, "s2", t)));
        let t = shown(&here);
        refused("add_owing", || ignore(here.add_owing(cost, "o2", &[], t)));
        let t = shown(&here);
        refused("add_sealed", || {
            ignore(here.add_sealed_definition(cost, "o3", &[], t))
        });
        here.end_group(false);
        here.begin(p);
        let t = shown(&here);
        assert!(
            outcome(|| ignore(here.keep(cost, t, Some(ty_small)))).is_err(),
            "keep, the type"
        );
        let t = shown(&here);
        refused("keep, the body", || {
            ignore(here.keep(cost, ty_big, Some(t)))
        });
        (here.keep(cost, ty_big, Some(ty_small))).expect("an honest body");
        let kept = here.done().expect("done");
        drop(region);
        drop(other);
        drop(here);
        kept.install().expect("installed");
        assert!(g.trust_report().is_clean_under::<crate::judged::Decides>());
        g.mentions_cover_traces().expect("whole");
    }
}

/// Nothing final can be built over another hand's handle, whatever this hand holds under its number.
#[test]
fn no_final_node_or_run_names_another_hands_handle() {
    let mut g = session();
    let (other, here) = two_hands(&mut g);
    let _theirs = other.terms().scratch();
    let theirs = sample(other.terms());
    let ts = here.terms();
    let x = ts.name("x");
    let con = ConRef {
        data: DataId(0),
        con: 0,
    };
    let check = |state: &str, ts: &Terms| {
        let what = |w: &str| format!("{w}, {state}");
        for t in [theirs.leaf, theirs.system] {
            refused(&what("a child"), || ts.add(Tm::Lam(x, t)));
            refused(&what("a second child"), || {
                ts.add(Tm::App(universe(ts, 0), t))
            });
            refused(&what("an argument"), || ts.args(&[t]));
            refused(&what("a field"), || ts.fields(&[(x, t)]));
        }
        refused(&what("a run of arguments"), || {
            ts.add(Tm::Con(con, theirs.args))
        });
        refused(&what("a run of arguments"), || ts.add(Tm::Sys(theirs.args)));
        refused(&what("a run of fields"), || ts.add(Tm::Rec(theirs.fields)));
        refused(&what("a run of fields"), || {
            ts.add(Tm::RecTy(theirs.fields))
        });
    };
    check("no region", ts);
    let region = ts.scratch();
    let mine = sample(ts);
    assert_eq!(mine.leaf, theirs.leaf, "the numbers coincide");
    assert_eq!(mine.args, theirs.args, "the runs coincide");
    region.seal();
    check("under the seal over a region that holds those numbers", ts);
    drop(region);
    check("after that region", ts);
}

/// Eight hands on threads, each building in regions whose ids coincide with the others', each installs what it built.
#[test]
fn hands_on_threads_each_install_what_they_built() {
    let mut g = session();
    let hands: Vec<Globals> = (0..8).map(|_| g.hand()).collect();
    let work = |k: u32, mut hand: Globals| {
        let mut mine = Vec::new();
        for i in 0..300u32 {
            let n = k * 40 + i % 30;
            let region = hand.terms().scratch();
            let ts = hand.terms();
            for _ in 0..(i % 70) {
                ts.add(Tm::I0);
            }
            let x = ts.name("x");
            let (a, b) = (universe(ts, n), universe(ts, n));
            let ty = ts.add(Tm::Pi(x, a, b));
            let body = ts.add(Tm::Lam(x, ts.add(Tm::Var(Ix(0)))));
            let mut held = [ty, body];
            keep(ts, region, &mut held);
            let id = hand
                .add_definition(&format!("h{k}.{i}"), &[], held[0], held[1])
                .expect("well typed");
            mine.push((id, n));
        }
        mine
    };
    let made: Vec<(DefId, u32)> = std::thread::scope(|s| {
        let work = &work;
        let running: Vec<_> = (hands.into_iter().enumerate())
            .map(|(k, hand)| s.spawn(move || work(k as u32, hand)))
            .collect();
        running
            .into_iter()
            .flat_map(|r| r.join().unwrap())
            .collect()
    });
    let ts = g.terms();
    for (id, n) in made {
        let def = g.def(id).expect("installed");
        let Tm::Pi(_, a, b) = ts.get(def.ty) else {
            panic!("not what was built")
        };
        for t in [a, b] {
            let Tm::Type(l) = ts.get(t) else {
                panic!("not what was built")
            };
            assert_eq!(ts.level(Level::constant(n)), l, "another hand's term");
        }
    }
    assert!(g.trust_report().is_clean_under::<crate::judged::Decides>());
    g.mentions_cover_traces().expect("whole");
}
