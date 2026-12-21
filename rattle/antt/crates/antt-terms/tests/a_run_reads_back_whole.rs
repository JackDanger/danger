// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The term arena keeps a node's many parts in a RUN: arguments (`Terms::args`), named fields
//! (`Terms::fields`) and level arguments (`Terms::level_args`). The law of a run: what was put in
//! comes out, as long as it was and in its order. It is held here on both sides of 2⁸ and 2¹⁶, just
//! past 2¹⁷ and at 2²⁰, in each of the three places where a run can be written.

use antt_terms::level::Level;
use antt_terms::syntax::{Ix, Terms, Tm};

const LENGTHS: [usize; 10] = [
    0,
    1,
    255,
    256,
    257,
    65_535,
    65_536,
    65_537,
    131_074,
    1 << 20,
];

/// The first place of a run of `n`, the last, and every 997th between.
fn places(n: usize) -> impl Iterator<Item = usize> {
    (0..n).step_by(997).chain(n.checked_sub(1))
}

/// The law, for runs that `ts` writes now. Entries repeat every 1,009 places (levels: every 61).
/// Neither number divides a power of two, so an entry differs from the one 2⁸, 2¹⁶ or 2¹⁷ places
/// before it, and a length or an index cut to fewer bits gives a wrong answer. `scratch`: whether the
/// runs are to be scratch ones. `a_task` opens a second reader, where another arena can read them.
fn law(ts: &Terms, place: &str, scratch: bool, a_task: Option<&dyn Fn() -> Terms>) {
    let nodes: Vec<_> = (0..1_009).map(|i| ts.add(Tm::Var(Ix(i)))).collect();
    let names: Vec<_> = (0..1_009).map(|i| ts.name(&format!("f{i}"))).collect();
    let levels: Vec<_> = (0..61).map(|k| ts.level(Level::constant(k))).collect();
    for n in LENGTHS {
        let what = format!("{place}, {n} entries");
        // (whether it is scratch, its length, whether it is empty)
        let due = (scratch, n, n == 0);

        let args: Vec<_> = (0..n).map(|i| nodes[i % nodes.len()]).collect();
        let run = ts.args(&args);
        let made = (run.is_scratch(), run.len(), run.is_empty());
        assert_eq!(
            made, due,
            "{what}: (is_scratch, len, is_empty) of the run that args made"
        );
        let system = (n % 2 == 0).then(|| ts.add(Tm::Sys(run)));

        let fields: Vec<_> = (0..n)
            .map(|i| (names[i % names.len()], nodes[(i + 1) % nodes.len()]))
            .collect();
        let field_run = ts.fields(&fields);
        let made = (
            field_run.is_scratch(),
            field_run.len(),
            field_run.is_empty(),
        );
        assert_eq!(
            made, due,
            "{what}: (is_scratch, len, is_empty) of the run that fields made"
        );

        let level_args: Vec<_> = (0..n).map(|i| levels[i % levels.len()]).collect();
        let level_run = ts.level_args(&level_args);
        let made = (
            level_run.is_scratch(),
            level_run.len(),
            level_run.is_empty(),
        );
        assert_eq!(
            made, due,
            "{what}: (is_scratch, len, is_empty) of the run that level_args made"
        );

        // (`settle` publishes every run, but of the nodes only those below the arena's open segment,
        // and the system's node lies in it: a task does not see it)
        let task = a_task.map(|open| open());
        let readers = [
            Some((ts, "its writer", system)),
            task.as_ref().map(|t| (t, "a task", None)),
        ];
        for (ts, who, system) in readers.into_iter().flatten() {
            let what = format!("{what}, read by {who}");
            // (not assert_eq!, which would print both sides: up to two million handles)
            assert!(
                ts.arg_vec(run) == args,
                "{what}: arg_vec is not what was put in"
            );
            for i in places(n) {
                assert_eq!(ts.arg(run, i), args[i], "{what}: arg {i}");
                assert_eq!(ts.field(field_run, i), fields[i], "{what}: field {i}");
                let level = ts.level_arg_id(level_run, i);
                assert_eq!(level, level_args[i], "{what}: level_arg_id {i}");
            }
            if let Some(system) = system {
                // (a system's run is a cofibration and a term for each clause; nothing here is typed)
                let clauses: Vec<_> = args.chunks(2).map(|c| (c[0], c[1])).collect();
                assert!(
                    ts.children(system) == args,
                    "{what}: children is not what was put in"
                );
                assert!(
                    ts.sys_parts(system) == clauses,
                    "{what}: sys_parts is not what was put in"
                );
            }
        }
    }
}

/// The driver writes final runs. A task opened after they are published reads them through its
/// snapshot of the shared tables, as every parallel check does.
#[test]
fn in_the_final_tables() {
    let ts = Terms::new();
    let a_task_opened_now = || {
        ts.settle();
        Terms::over(ts.shared())
    };
    law(&ts, "the final tables", false, Some(&a_task_opened_now));
}

#[test]
fn in_the_drivers_scratch_region() {
    let ts = Terms::new();
    let region = ts.scratch();
    law(&ts, "the driver's scratch region", true, None);
    drop(region);
}

#[test]
fn in_a_tasks_arena() {
    let driver = Terms::new();
    law(&Terms::over(driver.shared()), "a task's arena", true, None);
}
