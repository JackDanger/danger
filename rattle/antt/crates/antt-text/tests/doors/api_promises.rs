// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the kernel's public Rust API promises a caller beyond its refusals, which
//! `api_refusals.rs` holds. This file stands outside the crate too, so the compiler holds it to
//! public items. Each test is named for the promise, those on content hashes together with their
//! module.

use crate::common;
use crate::judged::{Decides, judged};
use common::Words;
use common::digest::Hashed;
use common::hash::Digest;

use antt_terms::data::{ConSig, SortSig};
use antt_terms::globals::{ItemRef, PreparedItem};
use antt_terms::interval::{Clause, CofVar};
use antt_terms::level::{Level, LevelParam};
use antt_terms::native::{ExtensionRef, NativeExtension, NativeRegistry};
use antt_terms::record::RecordSig;
use antt_terms::syntax::{ConRef, DataId, MetaId, SortRef, Terms, Tm, TmId};
use antt_terms::trust::TrustedAdmission;
use antt_terms::{ErrorKind, Globals, StackBudget};
use common::*;

// ---- the session's report ----

/// What came in on trust is named in the session's report, whatever its kind: "Definitions, data
/// declarations (by their first sort) and records installed WITHOUT a check" (`TrustReport`).
#[test]
fn what_came_in_on_trust_is_reported_whatever_its_kind() {
    type Prepare = fn(&mut Globals) -> PreparedItem;
    let kinds: [(&str, Prepare); 3] = [
        ("A", |g| {
            let ts = g.terms();
            let (type1, type0) = (universe(ts, Level::constant(1)), universe(ts, zero()));
            PreparedItem::Def(g.prepare_definition("A", &[], type1, type0))
        }),
        ("D", |g| {
            PreparedItem::Data(g.prepare_data(plain("D", vec![constant("c")])))
        }),
        ("R", |g| {
            PreparedItem::Record(g.prepare_record(&empty_record("R")))
        }),
    ];
    for (name, prepare) in kinds {
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        assert!(g.trust_report().is_clean_under::<Decides>());
        let item = prepare(&mut g);
        let checking = g.begin_checking(&[&item]);
        checking
            .worker(StackBudget::UNLIMITED)
            .admit_trusted(TrustedAdmission::granted_by_the_user(), item)
            .expect("well scoped");
        assert_eq!(g.finish_checking(checking), 1);
        let report = g.trust_report();
        let on_trust: Vec<&str> = report.on_trust.iter().map(|n| &**n).collect();
        assert_eq!(on_trust, [name]);
        assert!(!report.is_clean_under::<Decides>());
        assert_eq!(g.admitted_on_trust(), 1);
    }
}

/// Six items on trust in one load, two of each kind, one declaration of two sorts, admitted last to first.
/// The report lists "definitions, data declarations (by their first sort) and records"
/// (`TrustReport::on_trust`), each kind in the order prepared.
/// (Within a kind the names now fall in the alphabet, now rise.)
#[test]
fn the_report_lists_what_came_in_on_trust_by_kind_and_then_in_order() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let definition = |g: &mut Globals, name: &str| {
        let ts = g.terms();
        let (type1, type0) = (universe(ts, Level::constant(1)), universe(ts, zero()));
        PreparedItem::Def(g.prepare_definition(name, &[], type1, type0))
    };
    let sort = |name: &str| SortSig {
        name: name.into(),
        indices: vec![],
    };
    let items = [
        PreparedItem::Record(g.prepare_record(&empty_record("B"))),
        PreparedItem::Data(g.prepare_data(data(vec![sort("K"), sort("E")], vec![]))),
        definition(&mut g, "Z"),
        PreparedItem::Data(g.prepare_data(plain("M", vec![constant("c")]))),
        PreparedItem::Record(g.prepare_record(&empty_record("A"))),
        definition(&mut g, "Y"),
    ];
    let checking = g.begin_checking(&items.iter().collect::<Vec<_>>());
    let fresh = || checking.worker(StackBudget::UNLIMITED);
    for item in items.into_iter().rev() {
        fresh()
            .admit_trusted(TrustedAdmission::granted_by_the_user(), item)
            .expect("well scoped");
    }
    assert_eq!(g.finish_checking(checking), 6);
    let report = g.trust_report();
    let on_trust: Vec<&str> = report.on_trust.iter().map(|n| &**n).collect();
    assert_eq!(
        on_trust,
        ["Z", "Y", "K", "M", "B", "A"],
        "the report's on_trust"
    );
    assert_eq!(g.admitted_on_trust(), 6);
}

/// One worker for the load, or a new one for each item: the same verdicts in the same words, and the same session
/// afterward. Six items on trust, each after a check through the same worker: one is ill typed, which
/// no door on trust minds; the last two are refused, for a name that is taken and for an open term.
/// (That the worker's arena is emptied between a check and an admission cannot be seen from outside.)
#[test]
fn a_workers_door_on_trust() {
    let session = |through_a_worker: bool| {
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let ts = g.terms();
        let (type1, type0) = (universe(ts, Level::constant(1)), universe(ts, zero()));
        let open = var(ts, 0);
        let checked = |g: &mut Globals, name: &str| {
            PreparedItem::Def(g.prepare_definition(name, &[], type1, type0))
        };
        let items = [
            checked(&mut g, "C1"),
            PreparedItem::Def(g.prepare_definition("ill-typed", &[], type0, type0)),
            checked(&mut g, "C2"),
            PreparedItem::Data(g.prepare_data(plain("D", vec![constant("c")]))),
            checked(&mut g, "C3"),
            PreparedItem::Record(g.prepare_record(&empty_record("R"))),
            checked(&mut g, "C4"),
            PreparedItem::Def(g.prepare_assumed_definition("H", &[], type0)),
            checked(&mut g, "C5"),
            PreparedItem::Def(g.prepare_definition("D", &[], type1, type0)),
            checked(&mut g, "C6"),
            PreparedItem::Def(g.prepare_definition("open", &[], type1, open)),
        ];
        let checking = g.begin_checking(&items.iter().collect::<Vec<_>>());
        let grant = TrustedAdmission::granted_by_the_user;
        let mut worker = checking.worker(StackBudget::UNLIMITED);
        let fresh = || checking.worker(StackBudget::UNLIMITED);
        let verdicts: Vec<_> = (items.into_iter().enumerate())
            .map(|(k, item)| match (through_a_worker, k % 2 == 0) {
                (true, true) => worker.check(item).verdict,
                (true, false) => worker.admit_trusted(grant(), item),
                (false, true) => fresh().check(item).verdict,
                (false, false) => fresh().admit_trusted(grant(), item),
            })
            .map(|verdict| verdict.map_err(|e| (e.kind, e.words())))
            .collect();
        let installed = g.finish_checking(checking);
        let hashes: Vec<Digest> = (g.defs().iter().flatten())
            .map(|d| g.lookup(&d.name).expect("held"))
            .flat_map(|d| [g.iface_hash(d), g.body_hash(d)])
            .flatten()
            .chain((g.datas().iter().flatten()).map(|d| g.data_hash(d.id).expect("held")))
            .chain((g.records().iter().flatten()).map(|r| g.record_hash(r.id).expect("held")))
            .collect();
        (verdicts, installed, g.trust_report(), hashes)
    };
    let (verdicts, installed, report, hashes) = session(false);
    let refused: Vec<_> = (verdicts.iter().enumerate())
        .filter_map(|(k, v)| v.as_ref().err().map(|e| (k, e.0)))
        .collect();
    let due = [
        (9, ErrorKind::DuplicateDefinition),
        (11, ErrorKind::UnboundVariable),
    ];
    assert_eq!(refused, due, "what the checker's doors refuse");
    assert_eq!(installed, 9, "the items before the first that is refused");
    let on_trust: Vec<&str> = report.on_trust.iter().map(|n| &**n).collect();
    assert_eq!(
        on_trust,
        ["ill-typed", "H", "D", "R"],
        "the report's on_trust"
    );
    let by_a_worker = session(true);
    assert_eq!(
        by_a_worker.0, verdicts,
        "the verdicts (left: through a worker)"
    );
    assert_eq!(
        by_a_worker.1, installed,
        "installed (left: through a worker)"
    );
    assert_eq!(by_a_worker.2, report, "the report (left: through a worker)");
    assert_eq!(by_a_worker.3, hashes, "the hashes (left: through a worker)");
}

/// An extension that contributes nothing.
#[derive(Debug)]
struct Idle;

impl NativeExtension for Idle {
    fn name(&self) -> &'static str {
        "idle"
    }
    fn summary(&self) -> &'static str {
        "nothing"
    }
}

/// `TrustReport::is_clean`: "Whether this session's kernel checked everything it admitted, and runs
/// no native code". A session with an extension enabled, and nothing else to report. The twin: a
/// fresh session.
#[test]
fn a_session_with_an_extension_enabled_is_not_clean() {
    static EXTENSIONS: [ExtensionRef; 1] = [&Idle];
    assert!(
        judged(Globals::on(antt_terms::StackBudget::UNLIMITED))
            .trust_report()
            .is_clean_under::<Decides>()
    );
    let idle = NativeRegistry::new(&EXTENSIONS).select("idle");
    let g = judged(
        Globals::on(antt_terms::StackBudget::UNLIMITED)
            .with_natives(idle.expect("in the registry")),
    );
    let report = g.trust_report();
    assert_eq!(report.native_extensions, ["idle"]);
    assert!(!report.is_clean_under::<Decides>());
}

// ---- clauses ----

/// Two clauses are equal when their equations and their cofibration variables are (`Clause`:
/// "Equality and `Debug` are those of the two slices").
#[test]
fn two_clauses_that_differ_in_a_cofibration_variable() {
    let of = |v| Clause::default().with_var(CofVar::Bound(v));
    assert_eq!(of(0), of(0));
    assert_ne!(of(0), of(1));
}

// ---- content hashes ----
// They are antt-text's, made from the kernel's public API.
// By `digest::hash_term`, two terms "give one stream exactly if they are one tree up to
// α-equivalence". So declarations that differ in more than a binder's
// name differ in their hashes, and one has one hash in every session: each test's control.

mod content_hashes_tell_apart {
    use super::*;

    /// The hashes of the interface and of the body of `f {α β} : Type (l + 1) = Type l`, in a
    /// session of its own.
    fn of_the_universe(l: Level) -> (Digest, Digest) {
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let ts = g.terms();
        let (ty, body) = (universe(ts, l.plus(1).expect("small")), universe(ts, l));
        let f = g.add_definition("f", &["α", "β"], ty, body).expect("f");
        (g.iface_hash(f).expect("f"), g.body_hash(f).expect("f"))
    }

    /// `Type α` and `Type β`.
    #[test]
    fn two_definitions_that_differ_in_which_level_parameter_they_name() {
        let at_alpha = of_the_universe(alpha());
        assert_eq!(at_alpha, of_the_universe(alpha()));
        let at_beta = of_the_universe(Level::param(LevelParam(1), 0));
        assert_ne!(at_alpha.0, at_beta.0);
        assert_ne!(at_alpha.1, at_beta.1);
    }

    /// `Type (2 ⊔ α)` and `Type (2 ⊔ (α + 1))`: the constant and the parameter are the same.
    #[test]
    fn two_definitions_that_differ_in_what_they_add_to_a_level_parameter() {
        let two_or = |n| Level::constant(2).max(&Level::param(LevelParam(0), n));
        let (plain, raised) = (of_the_universe(two_or(0)), of_the_universe(two_or(1)));
        assert_eq!(plain, of_the_universe(two_or(0)));
        assert_ne!(plain.0, raised.0);
        assert_ne!(plain.1, raised.1);
    }

    /// `f : Type 1 = Type 0` and `f {α} : Type 1 = Type 0`. "The content hash of definition `d`'s interface: its
    /// level arity, its type" (`DigestsOf::iface_hash`): a reference to the one takes
    /// no level, to the other one.
    #[test]
    fn two_definitions_that_differ_in_how_many_level_parameters_they_have() {
        let interface = |levels: &[&str]| {
            let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
            let ts = g.terms();
            let (ty, body) = (universe(ts, Level::constant(1)), universe(ts, zero()));
            let f = g.add_definition("f", levels, ty, body).expect("f");
            g.iface_hash(f).expect("f")
        };
        assert_eq!(interface(&[]), interface(&[]));
        assert_ne!(interface(&[]), interface(&["α"]));
    }

    /// A hash is asked for by id, of the session that holds the definition. An id that another session issued gets the
    /// definition of that number HERE, or nothing. So no call hashes one session's definition over another's terms.
    #[test]
    fn a_hash_is_asked_of_the_session_that_holds_the_definition() {
        // `f : Type (l + 1) = Type l`, in a session of its own
        let session = |l: u32| {
            let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
            let ts = g.terms();
            let (ty, body) = (
                universe(ts, Level::constant(l + 1)),
                universe(ts, Level::constant(l)),
            );
            let f = g.add_definition("f", &[], ty, body).expect("f");
            (g, f)
        };
        let ((g0, f0), (g1, f1)) = (session(0), session(1));
        assert_eq!(f0, f1, "the two have one number");
        // (asked with the other's id first, before either has made a hash)
        let crossed = (g0.iface_hash(f1).expect("f"), g1.iface_hash(f0).expect("f"));
        let fresh = |l| {
            let (g, f) = session(l);
            g.iface_hash(f).expect("f")
        };
        assert_eq!(crossed, (fresh(0), fresh(1)));
        assert_ne!(crossed.0, crossed.1);
        assert_eq!(g0.iface_hash(antt_terms::syntax::DefId(u32::MAX)), None);
        assert_eq!(g0.body_hash(antt_terms::syntax::DefId(u32::MAX)), None);
    }

    /// The type of a field.
    #[derive(Clone, Copy)]
    enum Of {
        Two,
        Circle,
    }

    /// The hash of `record R {levels} : Type 0` with the fields given, in a session of its own.
    fn of_the_record(levels: &[&str], fields: &[(&str, Of)]) -> Digest {
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let (two, circle) = (two(&mut g), circle(&mut g));
        let ts = g.terms();
        let field = |&(f, of): &(&str, Of)| {
            let data = match of {
                Of::Two => two,
                Of::Circle => circle,
            };
            (f.into(), sort(ts, data, &[], &[]))
        };
        let sig = RecordSig {
            level_names: levels.iter().map(|&l| l.into()).collect(),
            fields: fields.iter().map(field).collect(),
            ..empty_record("R")
        };
        let r = g.add_record(&sig).expect("R");
        g.record_hash(r).expect("R")
    }

    /// `{p : Two}` and `{p : S¹}`.
    #[test]
    fn two_records_that_differ_in_the_type_of_a_field() {
        let at = |of| of_the_record(&[], &[("p", of)]);
        assert_eq!(at(Of::Two), at(Of::Two));
        assert_ne!(at(Of::Two), at(Of::Circle));
    }

    /// `{a : Two; b : Two}` and `{b : Two; a : Two}`: `r.a` is the first field of the one and the
    /// second of the other ("fields are projected by name", `syntax::Name`).
    #[test]
    fn two_records_that_differ_in_which_field_bears_which_name() {
        let named = |f, g| of_the_record(&[], &[(f, Of::Two), (g, Of::Two)]);
        assert_eq!(named("a", "b"), named("a", "b"));
        assert_ne!(named("a", "b"), named("b", "a"));
    }

    /// `record R : Type 0` and `record R {α} : Type 0`, with no field.
    #[test]
    fn two_records_that_differ_in_how_many_level_parameters_they_have() {
        assert_eq!(of_the_record(&[], &[]), of_the_record(&[], &[]));
        assert_ne!(of_the_record(&[], &[]), of_the_record(&["α"], &[]));
    }

    /// `digest::hash_term` asked directly, of terms that differ in one node or in where a node's parts
    /// end. The tests above compare digests of admitted items, and no admitted item holds a
    /// metavariable.
    #[test]
    fn two_terms_that_differ_in_one_node_or_in_where_its_parts_end() {
        let g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let ts = g.terms();
        let hash = |t| digest::hash_term(ts, &g, t);
        let [a, b, c, d, e] = [0, 1, 2, 3, 4].map(|i| var(ts, i));
        let meta = |n| ts.add(Tm::Meta(MetaId(n)));
        let field = |f| ts.add(Tm::Proj(a, ts.name(f)));
        let system = |parts: &[TmId]| ts.add(Tm::Sys(ts.args(parts)));
        // (the two systems have the same nodes in the same order: only the counts of parts differ)
        let inner_of_four = || system(&[system(&[a, b, c, d]), e]);
        for (what, one, again, other) in [
            ("an index", a, var(ts, 0), b),
            ("a metavariable", meta(0), meta(0), meta(1)),
            ("a field's name", field("a"), field("a"), field("b")),
            (
                "where a system's parts end",
                inner_of_four(),
                inner_of_four(),
                system(&[system(&[a, b]), c, d, e]),
            ),
        ] {
            assert_eq!(hash(one), hash(again), "{what}");
            assert_ne!(hash(one), hash(other), "{what}");
        }
    }
}

// ---- what is installed is published ----
// What the driver builds is published "when it becomes final: at each admission"
// (`docs/parallelism.md`, "The writer"), so an arena opened over the shared tables after a door has
// answered (`Terms::over`) holds what that door installed, and reads it.

/// The type of `Two`'s eliminator, after `Globals::add_data`, with nothing admitted since.
#[test]
fn a_data_declaration_is_published_when_it_is_installed() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let two = two(&mut g);
    let eliminator = g.data(two).expect("Two").sorts[0].elim_ty;
    let opened_after = Terms::over(g.terms().shared());
    assert!(matches!(opened_after.get(eliminator), Tm::Pi(..)));
}

/// The type of `R`'s former, after `Globals::add_record`, with nothing admitted since.
#[test]
fn a_record_is_published_when_it_is_installed() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let r = g.add_record(&empty_record("R")).expect("R");
    let former = g.record(r).expect("R").formation_ty;
    let opened_after = Terms::over(g.terms().shared());
    assert!(matches!(opened_after.get(former), Tm::Type(_)));
}

// ---- the built-in prelude ----

/// A new session holds the prelude's seven definitions and nothing else. This file links the kernel as other crates
/// do, where the reader of the prelude's text knows none of the forms that the unit tests' notation adds.
#[test]
fn a_new_session_holds_the_seven_built_in_definitions() {
    let g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let names = ["Prim.Fiber", "Prim.IsContr", "Prim.Equiv"];
    let kan = ["hcom:V", "coe:V/along", "coe:V/across", "hcom:composite"];
    for name in names.into_iter().chain(kan) {
        assert!(g.lookup(name).is_some_and(|d| g.is_prelude(d)), "{name}");
    }
    assert_eq!(g.item_refs().count(), 7);
}

// ---- what an item mentions, and what a name finds ----

/// "Every other item its terms mention" (`PreparedItem::mentions`): each form that names an item, alone in
/// a body whose type names nothing. A node that lies in the item's block and is no part of its terms is
/// not mentioned. Then a body that names two items, the later first and one of them twice: "each once,
/// in id order" (`PreparedDef::mentions`).
#[test]
fn each_form_that_names_an_item_is_a_mention_of_it() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let ts = g.terms();
    let (type1, type0) = (universe(ts, Level::constant(1)), universe(ts, zero()));
    let a = g.add_definition("A", &[], type1, type0).expect("A");
    let b = g.add_definition("B", &[], type1, type0).expect("B");
    let unused = g
        .add_definition("unused", &[], type1, type0)
        .expect("unused");
    let (two, s1) = (two(&mut g), circle(&mut g));
    let r = g.add_record(&empty_record("R")).expect("R");
    /// What a body is, the body, and the items that it mentions.
    type Body<'a> = (&'a str, &'a dyn Fn(&Terms) -> Tm, &'a [ItemRef]);
    let forms: [Body; 7] = [
        (
            "a definition",
            &|ts| Tm::Def(a, levels(ts, &[])),
            &[ItemRef::Def(a)],
        ),
        (
            "a sort",
            &|ts| Tm::DataTy(SortRef { data: two, sort: 0 }, levels(ts, &[])),
            &[ItemRef::Data(two)],
        ),
        (
            "an eliminator",
            &|ts| Tm::Elim(SortRef { data: two, sort: 0 }, levels(ts, &[zero()])),
            &[ItemRef::Data(two)],
        ),
        (
            "a constructor",
            &|ts| Tm::Con(ConRef { data: two, con: 1 }, ts.args(&[])),
            &[ItemRef::Data(two)],
        ),
        (
            "a path constructor",
            &|ts| Tm::PathCon(ConRef { data: s1, con: 1 }, levels(ts, &[])),
            &[ItemRef::Data(s1)],
        ),
        (
            "a record",
            &|ts| Tm::RecordTy(r, levels(ts, &[])),
            &[ItemRef::Record(r)],
        ),
        (
            "B applied to A and to B",
            &|ts| {
                let of = |d| ts.add(Tm::Def(d, levels(ts, &[])));
                Tm::App(ts.add(Tm::App(of(b), of(a))), of(b))
            },
            &[ItemRef::Def(a), ItemRef::Def(b)],
        ),
    ];
    for (name, form, items) in forms {
        let ts = g.terms();
        let no_part_of_it = ts.add(Tm::Def(unused, levels(ts, &[])));
        let (ty, body) = (universe(ts, zero()), ts.add(form(ts)));
        let prepared = g.prepare_definition("mentions", &[], ty, body);
        assert!(
            prepared.block().contains(no_part_of_it),
            "{name}: the stray node is outside the block"
        );
        assert_eq!(prepared.mentions(), items, "a body that is {name}");
        g.abandon_prepared();
    }
}

/// `con_of_sort`: "The constructor of sort `sort` named `name`", and "`None` if the sort is not installed or has
/// no such constructor". In `data A, B` with `a : A` and `b : B`, the sister sort's constructor is none of `A`'s.
#[test]
fn a_sister_sorts_constructor_is_not_found_under_a_sort() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let named = |name: &str| SortSig {
        name: name.into(),
        indices: vec![],
    };
    let b = ConSig {
        sort: 1,
        ..constant("b")
    };
    let sig = data(vec![named("A"), named("B")], vec![constant("a"), b]);
    let declared = g.add_data(&sig).expect("A, B");
    let found = |data, sort, name| g.con_of_sort(SortRef { data, sort }, name).map(|c| c.con);
    assert_eq!(
        [("a", 0), ("b", 0), ("a", 1), ("b", 1)].map(|(name, sort)| found(declared, sort, name)),
        [Some(0), None, None, Some(1)]
    );
    assert_eq!(
        found(declared, 2, "a"),
        None,
        "a sort that the declaration does not have"
    );
    let not_installed = DataId(declared.0 + 1);
    assert_eq!(
        found(not_installed, 0, "a"),
        None,
        "a declaration that is not installed"
    );
}
