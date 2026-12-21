// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a run took on trust, told by module ([`on_trust_of`]), held to the kernel's own list over each way in: a module's
//! checked file and a group's record here; a record that is declined after its items came in (`tests::faults`), a part (`tests::carried`)
//! and a module that was opened for nothing (`tests::modules`) where those have their harnesses, through [`by_module`]. Then what stands
//! with no body ([`assumed_of`]), and the maker of a module's report.

use super::axioms::{Room, over, run_over};
use crate::elab::Table;
use crate::session::{
    CheckOptions, CheckedFile, DeclReport, LibraryChecked, ListedAxiom, ModuleOrigin, ModuleReport,
    OnTrust, Status, Verdict, assumed_of, axioms_of, on_trust_of,
};
use antt_terms::Globals;
use antt_terms::globals::ItemRef;
use antt_terms::syntax::{DataId, DefId, RecordId};

/// [`on_trust_of`] as pairs of a module and a name. It is held to the kernel's own list name by name, to the kernel's own count, and each
/// entry's item to what the kernel holds under the entry's whole name.
pub(super) fn by_module(globals: &Globals, table: &Table) -> Vec<(String, String)> {
    let listed = on_trust_of(globals, table);
    let whole: Vec<String> = listed.iter().map(OnTrust::whole_name).collect();
    let mut kernels = globals.trust_report().on_trust;
    kernels.sort();
    let kernels: Vec<String> = kernels.iter().map(|name| name.to_string()).collect();
    assert_eq!(whole, kernels);
    assert_eq!(listed.len(), globals.admitted_on_trust());
    for on in &listed {
        let so_named = antt_text::session::items_named(globals, &on.whole_name());
        assert!(so_named.contains(&on.item), "{on:?}: {so_named:?}");
    }
    (listed.into_iter().map(|on| (on.module, on.name))).collect()
}

/// The name of `lib.Low` begins that of its child `lib.Low.Kid`, and the names of its own items hold dots. `proved` stands between two other
/// declarations, so that with it edited the records around it come in apart.
const LOW: &str = "pub mod Kid\n\npub data Two : Type 0 where\n  ff : Two\n  tt : Two\n\npub record R : Type 0 where\n  pub x : Two\n\npub proved : Two\nproved = tt\n\npub keep : Two → Two\nkeep t = go t\n  where\n    go : Two → Two\n    go u = u\n";
const KID: &str = "from lib.Low use Two, tt\n\npub y : Two\ny = tt\n";
const TOP: &str = "from lib.Low use Two, keep\nfrom lib.Low.Kid use y\n\npub z : Two\nz = keep y\n";
const ALL: [&str; 3] = ["lib.Low", "lib.Low.Kid", "lib.Top"];

fn texts() -> [(&'static str, &'static str); 3] {
    [("lib.Low", LOW), ("lib.Low.Kid", KID), ("lib.Top", TOP)]
}

fn told(c: &LibraryChecked) -> Vec<(String, String)> {
    by_module(&c.globals, &c.table)
}

/// The names that are told as `module`'s.
fn of<'t>(told: &'t [(String, String)], module: &str) -> Vec<&'t str> {
    let its = told.iter().filter(|(m, _)| m == module);
    its.map(|(_, name)| name.as_str()).collect()
}

/// A run that loads every module from its checked file. Each item is told as its own module's: as many as the module's report says came in,
/// those with dots in their names too, and the child's are not the parent's. A run that checks everything tells of nothing.
#[test]
fn what_a_checked_file_brings_is_told_as_its_modules() {
    let room = Room::new("on-trust-file");
    let cold = run_over(&texts(), &ALL, over(room.0.join("c"), true));
    assert!(cold.accepted(), "PREMISE");
    assert_eq!(told(&cold), []);
    let warm = run_over(&texts(), &ALL, over(room.0.join("c"), true));
    let told = told(&warm);
    for m in &warm.modules {
        let ModuleOrigin::Artifact { items, .. } = m.origin else {
            panic!("PREMISE: {} was not loaded: {:?}", m.name, m.origin)
        };
        assert_eq!(of(&told, &m.name).len(), items, "{}: {told:?}", m.name);
    }
    let modules: Vec<&str> = warm.modules.iter().map(|m| &*m.name).collect();
    assert_eq!(modules, ALL, "PREMISE");
    for name in [
        "Two",
        "Two.NoConfusion",
        "R",
        "R.x",
        "proved",
        "keep",
        "keep.@where.go",
    ] {
        assert!(of(&told, "lib.Low").contains(&name), "{name}: {told:?}");
    }
    assert!(of(&told, "lib.Low.Kid").contains(&"y") && of(&told, "lib.Top").contains(&"z"));
    assert!(!of(&told, "lib.Low").contains(&"Kid.y"), "{told:?}");
}

/// An edit in the middle of a module. What stands before and after it comes from the records, in two loads with this run's own check
/// between them, and is told as the module's. What this run checked is not told.
#[test]
fn what_a_record_brings_is_told_as_its_modules() {
    let room = Room::new("on-trust-record");
    run_over(&texts(), &ALL, over(room.0.join("c"), true));
    let low = LOW.replace("proved = tt", "proved = ff");
    let mut edited = texts();
    edited[0].1 = &low;
    let c = run_over(&edited, &ALL, over(room.0.join("c"), true));
    assert!(c.accepted(), "PREMISE");
    let report = c.module("lib.Low").expect("reported");
    let reused: Vec<(&str, bool)> = (report.decls.iter().map(|d| (&*d.name, d.reused))).collect();
    assert_eq!(
        reused,
        [
            ("Two", true),
            ("R", true),
            ("proved", false),
            ("keep", true)
        ],
        "PREMISE"
    );
    let told = told(&c);
    let lows = of(&told, "lib.Low");
    for name in [
        "Two",
        "Two.NoConfusion",
        "R",
        "R.x",
        "keep",
        "keep.@where.go",
    ] {
        assert!(lows.contains(&name), "{name}: {told:?}");
    }
    assert!(!lows.iter().any(|name| name.contains("proved")), "{told:?}");
    assert!(c.globals.lookup("lib.Low.proved").is_some(), "PREMISE");
    assert!(of(&told, "lib.Low.Kid").contains(&"y") && of(&told, "lib.Top").contains(&"z"));
    let listed = ALL.iter().map(|m| of(&told, m).len()).sum::<usize>();
    assert_eq!(listed, told.len(), "{told:?}");
}

/// An item on trust of which no module is noted, or a module whose name does not begin the item's, is a panic, in every build.
#[test]
fn an_item_on_trust_with_no_module_noted_is_a_panic() {
    let room = Room::new("on-trust-unnoted");
    run_over(&texts(), &ALL, over(room.0.join("c"), true));
    let warm = run_over(&texts(), &ALL, over(room.0.join("c"), true));
    assert!(!told(&warm).is_empty(), "PREMISE");
    let said = |table: &Table| {
        let asked = std::panic::AssertUnwindSafe(|| on_trust_of(&warm.globals, table));
        let said = std::panic::catch_unwind(asked).expect_err("it panics");
        *said.downcast::<String>().expect("words")
    };
    let unnoted = said(&Table::default());
    assert!(
        unnoted.contains("no module's checked file, record or part is noted as having brought it"),
        "{unnoted}"
    );
    let mut anothers = Table::default();
    anothers.took_on_trust("lib.Else", &warm.globals.item_refs().collect::<Vec<_>>());
    let anothers = said(&anothers);
    assert!(
        anothers.contains("brought by the module `lib.Else`, whose name does not begin its own"),
        "{anothers}"
    );
}

/// The notes by themselves: an item is found by the load between whose two readings its id lies, of its own kind of item; loads of one module in
/// a row, or apart; a load that brought nothing.
#[test]
fn an_item_is_found_by_the_load_that_brought_it() {
    let mut table = Table::default();
    let def = |d| ItemRef::Def(DefId(d));
    table.took_on_trust("A", &[def(5), def(6), def(7)]);
    table.took_on_trust("A", &[def(8), ItemRef::Data(DataId(1))]);
    table.took_on_trust("A", &[def(12), ItemRef::Record(RecordId(0))]);
    table.took_on_trust("B", &[]);
    table.took_on_trust("B", &[def(13)]);
    let defs: Vec<Option<&str>> = (4..=14)
        .map(|d| table.taken_on_trust_with(ItemRef::Def(DefId(d))))
        .collect();
    let (a, b) = (Some("A"), Some("B"));
    assert_eq!(defs, [None, a, a, a, a, None, None, None, a, b, None]);
    let datas = [0, 1, 2].map(|x| table.taken_on_trust_with(ItemRef::Data(DataId(x))));
    assert_eq!(datas, [None, a, None]);
    let records = [0, 1].map(|r| table.taken_on_trust_with(ItemRef::Record(RecordId(r))));
    assert_eq!(records, [a, None]);
}

fn pairs(listed: Vec<ListedAxiom>) -> Vec<(String, String)> {
    listed.into_iter().map(|a| (a.module, a.name)).collect()
}

fn owned(pairs: &[(&str, &str)]) -> Vec<(String, String)> {
    (pairs.iter().map(|(m, n)| (m.to_string(), n.to_string()))).collect()
}

/// What stands with no body, by module: the axioms, and under the flag what has holes and stands in by its signature. Its whole names are
/// the kernel's list. Of a module that is left unopened the kernel holds nothing, and the reports still tell.
#[test]
fn what_stands_with_no_body_is_told_by_module() {
    let m = "pub data Two : Type 0 where\n  ff : Two\n  tt : Two\n\naxiom pub a : Two\n\npub h : Two\nh = ?\n\npub whole : Two\nwhole = tt\n";
    let n = "from lib.M use Two\n\naxiom pub b : Two\n";
    let both = ["lib.M", "lib.N"];
    let c = run_over(&[("lib.M", m), ("lib.N", n)], &both, |opts| CheckOptions {
        allow_holes: true,
        ..opts
    });
    let assumed = assumed_of(&c.modules);
    let whole: Vec<String> = assumed.iter().map(ListedAxiom::whole_name).collect();
    let kernels = crate::session::trust_but_for_idle_axioms(&c.globals).assumed;
    let kernels: Vec<String> = kernels.iter().map(|name| name.to_string()).collect();
    assert_eq!(whole, kernels);
    assert_eq!(
        pairs(assumed),
        owned(&[("lib.M", "a"), ("lib.M", "h"), ("lib.N", "b")])
    );
    assert_eq!(
        pairs(axioms_of(&c.modules)),
        owned(&[("lib.M", "a"), ("lib.N", "b")])
    );
    // over a cache, with nothing opened
    let m = m.replace("h = ?", "h = ff");
    let texts = [("lib.M", &*m), ("lib.N", n)];
    let room = Room::new("on-trust-assumed");
    run_over(&texts, &both, over(room.0.join("c"), false));
    let warm = run_over(&texts, &both, over(room.0.join("c"), false));
    assert!(
        crate::session::trust_but_for_idle_axioms(&warm.globals)
            .assumed
            .is_empty(),
        "PREMISE: nothing is opened"
    );
    assert_eq!(
        pairs(assumed_of(&warm.modules)),
        owned(&[("lib.M", "a"), ("lib.N", "b")])
    );
}

/// A report that is made by hand has its module's name and says nothing else; what it is to say is set afterward.
#[test]
fn a_report_made_by_hand_has_its_modules_name_and_nothing_else() {
    let m = ModuleReport::new("lib.M".to_string());
    assert_eq!((&*m.name, m.file), ("lib.M", crate::scope::FileId(0)));
    assert!(m.path.is_none() && m.library.is_none() && m.plugin.is_none() && m.src.is_empty());
    assert!(m.decls.is_empty() && m.group_records.is_empty() && m.stopped.is_none());
    assert_eq!(
        (&m.origin, &m.checked_file, &m.checked_file_at),
        (&ModuleOrigin::Source, &CheckedFile::NotFound, &None)
    );
    assert!(m.caught.is_empty() && m.walked.is_empty() && m.unused.is_empty());
    assert!(m.handles.is_empty());
    assert_eq!((m.accepted(), m.verdict()), (true, Verdict::Accepted));
    let (kind, at) = (crate::report::DeclKind::Definition, Default::default());
    let refused = ModuleReport {
        decls: vec![DeclReport::new("x".to_string(), kind, at, Status::Rejected)],
        ..ModuleReport::new("lib.M".to_string())
    };
    assert_eq!((&*refused.name, refused.accepted()), ("lib.M", false));
}
