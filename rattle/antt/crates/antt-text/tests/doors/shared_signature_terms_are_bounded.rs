// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The terms of a data declaration's signature are read and copied when the declaration is
//! prepared, before any task counts anything. A Rust caller, like the reader of a cache artifact,
//! builds terms with no parser in front, so a small signature can ask for far more than its size:
//! many fields sharing one type, recursive fields under many parameters. Such a declaration is
//! refused as a resource limit by the door it is submitted to, and the session goes on.

use crate::common;
use crate::judged::judged;
use common::Words;

use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::globals::PreparedItem;
use antt_terms::level::{Level, LevelParam};
use antt_terms::store::Limits;
use antt_terms::syntax::{ArenaCapacity, ConRef, Ix, Terms, Tm, TmId};
use antt_terms::{Error, ErrorKind, Globals};
use common::{loaded, promptly};

fn constructor(name: &str, fields: Vec<FieldSig>) -> ConSig {
    ConSig {
        name: name.into(),
        fields,
        sort: 0,
        target_indices: vec![],
        dims: vec![],
        boundary: vec![],
    }
}

fn recursive(name: String) -> FieldSig {
    FieldSig::Rec {
        name,
        doms: vec![],
        sort: 0,
        indices: vec![],
    }
}

/// `data X params : Type 1 where cons`.
fn declaration(params: Vec<(String, TmId)>, cons: Vec<ConSig>) -> DataSig {
    DataSig {
        level_names: vec![],
        level: Level::constant(1),
        params,
        sorts: vec![SortSig {
            name: "X".into(),
            indices: vec![],
        }],
        cons,
    }
}

/// `data X : Type 1 where c : (x₀ … : T) → X` with `fields` fields, all of the one type `t`.
fn sharing(fields: usize, t: TmId) -> DataSig {
    let fields = (0..fields).map(|k| FieldSig::Ext {
        name: format!("x{k}"),
        ty: t,
    });
    declaration(vec![], vec![constructor("c", fields.collect())])
}

fn type0(ts: &Terms) -> TmId {
    ts.add(Tm::Type(ts.level(Level::constant(0))))
}

/// A balanced tree of arrows over `Type 0`, `levels` deep: 2^(levels + 1) - 1 terms, none shared.
/// (Shallow, because the typed check that follows preparation recurses on a type's nesting.)
fn bushy(ts: &Terms, levels: u32) -> TmId {
    if levels == 0 {
        return type0(ts);
    }
    let (a, b) = (bushy(ts, levels - 1), bushy(ts, levels - 1));
    ts.add(Tm::Pi(ts.name("_"), a, b))
}

/// `record { f₀ … : Type 0 }` with `fields` fields: one term over that many entries.
fn wide(ts: &Terms, fields: usize) -> TmId {
    let fs: Vec<_> = (0..fields)
        .map(|k| (ts.name(&format!("f{k}")), type0(ts)))
        .collect();
    ts.add(Tm::RecTy(ts.fields(&fs)))
}

/// Both ways of submitting the declaration `sig` builds, each in a session of its own under
/// `limits`, refuse it as a resource limit, and the session then admits a small declaration. The
/// refusals come back. (Which limit is reported is not the point: where the typed check of the
/// signature meets its task's limit first, that one is. What shows that preparation stopped is
/// that it returned, underived, instead of unwinding with the arena full.)
fn refusals(limits: Limits, sig: impl Fn(&Globals) -> DataSig) -> [Error; 2] {
    let goes_on = |g: &mut Globals| {
        let honest = sharing(1, type0(g.terms()));
        g.add_data(&honest).expect("the session goes on");
    };
    let mut g = judged(Globals::with_limits(limits));
    let one_shot = g
        .add_data(&sig(&g))
        .expect_err("refused by the one-shot door");
    goes_on(&mut g);

    let mut g = judged(Globals::with_limits(limits));
    let prepared = g.prepare_data(sig(&g));
    assert!(!prepared.derived());
    let split = loaded(&mut g, [PreparedItem::Data(prepared)]).expect_err("refused when submitted");
    g.discard_open_terms();
    goes_on(&mut g);
    for refusal in [&one_shot, &split] {
        assert_eq!(
            refusal.kind,
            ErrorKind::ResourceLimit,
            "{}",
            refusal.words()
        );
    }
    [one_shot, split]
}

/// An arena with room for a few times the step limit and no more. Preparation that stops at the
/// limit fits. Preparation that goes on fills the arena, which ends the session instead of refusing
/// the declaration.
fn little_room(max_steps: u64) -> Limits {
    let room = 6 * max_steps as usize;
    Limits::on(antt_terms::StackBudget::UNLIMITED)
        .with_max_steps(max_steps)
        .with_arena(ArenaCapacity {
            nodes: room,
            runs: room,
            interned: 1 << 16,
        })
}

#[test]
fn fields_sharing_a_large_type_are_refused_before_the_arena_fills() {
    // 5,000 copies of 1,023 terms
    refusals(little_room(100_000), |g| {
        sharing(5_000, bushy(g.terms(), 9))
    });
}

#[test]
fn fields_sharing_a_wide_type_are_refused_before_the_arena_fills() {
    // 5,000 copies of one term over 10,000 entries
    refusals(little_room(100_000), |g| {
        sharing(5_000, wide(g.terms(), 10_000))
    });
}

/// `data X (P₀ … : Type 0) : Type 1 where c : X P̄ → … → X P̄ → X P̄`, as many recursive fields as
/// parameters.
fn recursive_fields_under_parameters(g: &Globals, each: usize) -> DataSig {
    let t = type0(g.terms());
    declaration(
        (0..each).map(|k| (format!("P{k}"), t)).collect(),
        vec![
            constructor("first", vec![]),
            constructor("c", (0..each).map(|k| recursive(format!("x{k}"))).collect()),
            constructor("last", vec![]),
        ],
    )
}

/// A recursive field's type spells the sort out at all the parameters, with nothing copied.
#[test]
fn recursive_fields_under_many_parameters_are_refused_before_the_arena_fills() {
    // 2,000 fields of 4,001 terms each
    refusals(little_room(100_000), |g| {
        recursive_fields_under_parameters(g, 2_000)
    });
}

#[test]
fn the_refusal_names_the_constructor_whose_fields_grew() {
    // 500 fields of 1,001 terms each: the typed check of this signature is well within the limit,
    // so the derivation's refusal is the one reported
    let limits = Limits::on(antt_terms::StackBudget::UNLIMITED).with_max_steps(100_000);
    for refusal in refusals(limits, |g| recursive_fields_under_parameters(g, 500)) {
        assert!(
            refusal.words().contains("at constructor `c`"),
            "{}",
            refusal.words()
        );
    }
}

/// `data X : Type 1 where leaf : X; tag : Type 0 → X → X; p : (i : 𝕀) → X [i = 0 ↦ tag e leaf]`, `e`
/// holding 200 redexes that share one λ over one term of 20,000 entries. The derivation contracts no
/// redex, so the shared body is not copied out once for each (which was a dozen terms and 40,000
/// entries a redex, eight million in all). It is derived within a limit of 100,000 terms and as
/// many entries, in 1,318 terms. The check that follows refuses it: the face is junk.
#[test]
fn redexes_that_share_a_wide_body_are_not_copied_out() {
    let limits = little_room(100_000);
    let sig = |g: &Globals| {
        let (ts, own) = (g.terms(), g.next_data_id());
        let t = type0(ts);
        let apply =
            |con: u32, args: &[TmId]| ts.add(Tm::Con(ConRef { data: own, con }, ts.args(args)));
        let body = ts.add(Tm::Sys(ts.args(&vec![t; 20_000])));
        let lam = ts.add(Tm::Lam(ts.name("_"), body));
        let e = (0..200).fold(t, |acc, _| {
            let redex = ts.add(Tm::App(lam, type0(ts)));
            ts.add(Tm::App(acc, redex))
        });
        let mut p = constructor("p", vec![]);
        p.dims = vec!["i".into()];
        let at_zero = ts.add(Tm::CofEq(ts.add(Tm::Var(Ix(0))), ts.add(Tm::I0)));
        p.boundary = vec![(at_zero, apply(1, &[e, apply(0, &[])]))];
        let tagged = FieldSig::Ext {
            name: "a".into(),
            ty: t,
        };
        declaration(
            vec![],
            vec![
                constructor("leaf", vec![]),
                constructor("tag", vec![tagged, recursive("x".into())]),
                p,
            ],
        )
    };
    let mut g = judged(Globals::with_limits(limits));
    let sig = sig(&g);
    let terms = g.terms().len();
    let prepared = g.prepare_data(sig);
    assert!(prepared.derived());
    let built = g.terms().len() - terms;
    assert!(built < 10_000, "the derivation built {built} terms");
    loaded(&mut g, [PreparedItem::Data(prepared)])
        .expect_err("the face is junk, and the check refuses it");
}

/// A hundred thousand fields share a type of a million nodes. The scope walk remembers what it has
/// learned about a node, so this is refused in about a second. Walking the type once per field is
/// 10¹¹ visits.
#[test]
fn fields_sharing_a_very_large_type_are_refused_promptly() {
    promptly(
        "is the scope walk visiting the type once per field?",
        || {
            let limits = Limits::on(antt_terms::StackBudget::UNLIMITED).with_max_steps(100_000);
            refusals(limits, |g| sharing(100_000, bushy(g.terms(), 19)));
        },
    );
}

/// `data X {ℓ₀ …} : Type 0 where leaf : X; node : X → X → X; seg : (i : 𝕀) → X;
/// p : (i : 𝕀) → X [i = 0 ↦ m]`, with a million level parameters and `m` sixteen levels of
/// `node m m` over ONE `seg{ℓ̄} 0`. The walk of the face meets that node 65,536 times, well within
/// the step limit, and compares its level arguments once. Comparing them at every visit is 6.5·10¹⁰
/// comparisons.
#[test]
fn a_shared_path_constructor_under_many_level_parameters_is_prepared_promptly() {
    promptly(
        "are a shared node's level arguments compared at every visit?",
        || {
            const LEVELS: u32 = 1_000_000;
            let mut g = judged(Globals::with_limits(
                Limits::on(antt_terms::StackBudget::UNLIMITED).with_arena(ArenaCapacity {
                    nodes: 1 << 24,
                    runs: 1 << 24,
                    interned: 1 << 21,
                }),
            ));
            let (ts, own) = (g.terms(), g.next_data_id());
            let levels: Vec<_> = (0..LEVELS)
                .map(|k| ts.level(Level::param(LevelParam(k), 0)))
                .collect();
            let seg = ts.add(Tm::PathCon(
                ConRef { data: own, con: 2 },
                ts.level_args(&levels),
            ));
            let seg_0 = ts.add(Tm::App(seg, ts.add(Tm::I0)));
            let face = (0..16).fold(seg_0, |m, _| {
                ts.add(Tm::Con(ConRef { data: own, con: 1 }, ts.args(&[m, m])))
            });
            let path = |name: &str, boundary: Vec<(TmId, TmId)>| ConSig {
                dims: vec!["i".into()],
                boundary,
                ..constructor(name, vec![])
            };
            let at_zero = ts.add(Tm::CofEq(ts.add(Tm::Var(Ix(0))), ts.add(Tm::I0)));
            let sig = DataSig {
                level_names: (0..LEVELS).map(|k| format!("l{k}")).collect(),
                level: Level::constant(0),
                ..declaration(
                    vec![],
                    vec![
                        constructor("leaf", vec![]),
                        constructor("node", vec![recursive("l".into()), recursive("r".into())]),
                        path("seg", vec![]),
                        path("p", vec![(at_zero, face)]),
                    ],
                )
            };
            assert!(g.prepare_data(sig).derived());
        },
    );
}

/// `record R : Type 1` with `fields` fields, all of the one type `t`.
fn record_sharing(fields: usize, t: TmId) -> antt_terms::record::RecordSig {
    antt_terms::record::RecordSig {
        name: "R".into(),
        level_names: vec![],
        level: Level::constant(1),
        params: vec![],
        fields: (0..fields).map(|k| (format!("x{k}"), t)).collect(),
    }
}

/// The door answers (a verdict, not an unwinding with the arena full), and the session goes on.
fn the_record_door_answers(
    limits: Limits,
    sig: impl Fn(&Globals) -> antt_terms::record::RecordSig,
) {
    let mut g = judged(Globals::with_limits(limits));
    let sig = sig(&g);
    _ = g.add_record(&sig);
    let honest = sharing(1, type0(g.terms()));
    g.add_data(&honest).expect("the session goes on");
}

/// `record R (P₀ … : Type 0) : Type 1` with `fields` fields, all of the one type `t`.
fn record_over(ts: &Terms, params: usize, fields: usize, t: TmId) -> antt_terms::record::RecordSig {
    antt_terms::record::RecordSig {
        params: (0..params).map(|k| (format!("P{k}"), type0(ts))).collect(),
        ..record_sharing(fields, t)
    }
}

/// [`bushy`] with the variable `leaf` at every leaf: free, if `leaf` is `levels` or more.
fn bushy_over(ts: &Terms, levels: u32, leaf: u32) -> TmId {
    if levels == 0 {
        return ts.add(Tm::Var(Ix(leaf)));
    }
    let (a, b) = (
        bushy_over(ts, levels - 1, leaf),
        bushy_over(ts, levels - 1, leaf),
    );
    ts.add(Tm::Pi(ts.name("_"), a, b))
}

#[test]
fn a_records_fields_share_a_large_open_type() {
    // 5,000 walks over 1,023 terms
    the_record_door_answers(little_room(100_000), |g| {
        record_over(g.terms(), 10, 5_000, bushy_over(g.terms(), 9, 9))
    });
}

#[test]
fn a_records_fields_share_a_wide_open_type() {
    // 5,000 walks over one term of 10,000 entries
    the_record_door_answers(little_room(100_000), |g| {
        let ts = g.terms();
        let (p, t) = (ts.add(Tm::Var(Ix(0))), type0(ts));
        let fs: Vec<_> = (0..10_000)
            .map(|k| (ts.name(&format!("f{k}")), if k == 0 { p } else { t }))
            .collect();
        record_over(ts, 1, 5_000, ts.add(Tm::RecTy(ts.fields(&fs))))
    });
}

/// One field of 2,001 terms, each met under every number of binders up to its depth: two million looks.
#[test]
fn a_records_open_field_is_shared_under_many_binders() {
    antt_terms::with_large_stack(|_| {
        the_record_door_answers(little_room(100_000), |g| {
            let ts = g.terms();
            let leaf = ts.add(Tm::Var(Ix(2_000)));
            let t = (0..2_000).fold(leaf, |t, _| ts.add(Tm::Pi(ts.name("_"), t, t)));
            record_over(ts, 2_001, 1, t)
        })
    });
}

/// A projection's type, with the list of the fields that it names and with none (prepared under a limit of no step).
#[test]
fn a_projection_has_one_type_with_the_list_and_by_the_walk() {
    for prepared_under in [0, 100_000] {
        let limits = little_room(100_000);
        let mut g = judged(Globals::with_limits(limits));
        let ts = g.terms();
        let var = |i| ts.add(Tm::Var(Ix(i)));
        let arrows = |ts: &Terms, parts: &[TmId]| {
            let (last, before) = parts.split_last().expect("a codomain");
            (before.iter().rev()).fold(*last, |b, a| ts.add(Tm::Pi(ts.name("_"), *a, b)))
        };
        let universe = |ts: &Terms, l| ts.add(Tm::Type(ts.level(l)));
        // record R {l} (P Q : Type 0) where V W A U B : Type 0; f : A → Q → B → P → A → B → Type l
        // (the first `A` and the first `B` are one node)
        let (two, own) = (var(2), universe(ts, Level::param(LevelParam(0), 0)));
        let f = arrows(ts, &[two, var(6), two, var(9), var(6), var(5), own]);
        let of_type0 = |x: &str| (x.to_string(), type0(ts));
        let sig = antt_terms::record::RecordSig {
            name: "R".into(),
            level_names: vec!["l".into()],
            level: Level::param(LevelParam(0), 1),
            params: vec![of_type0("P"), of_type0("Q")],
            fields: (["V", "W", "A", "U", "B"].map(of_type0).into_iter())
                .chain([("f".into(), f)])
                .collect(),
        };
        g.set_limits(limits.with_max_steps(prepared_under));
        let prepared = g.prepare_record(&sig);
        let r = prepared.id();
        g.set_limits(limits);
        loaded(&mut g, [PreparedItem::Record(prepared)]).expect("admitted");
        for (last, admitted) in [("B", true), ("A", false), ("U", false)] {
            let ts = g.terms();
            let var = |i| ts.add(Tm::Var(Ix(i)));
            let lam = |b| ts.add(Tm::Lam(ts.name("_"), b));
            let proj = |i, f| ts.add(Tm::Proj(var(i), ts.name(f)));
            let former = ts.add(Tm::RecordTy(
                r,
                ts.level_args(&[ts.level(Level::constant(3))]),
            ));
            let at = ts.add(Tm::App(ts.add(Tm::App(former, var(1))), var(0)));
            // {l} (P Q : Type 0) (r : R {3} P Q) → r.A → Q → r.B → P → r.A → r.last → Type 3
            let (three, t) = (universe(ts, Level::constant(3)), type0(ts));
            let its = [
                proj(0, "A"),
                var(2),
                proj(2, "B"),
                var(5),
                proj(4, "A"),
                proj(5, last),
                three,
            ];
            let ty = arrows(ts, &[t, t, at, arrows(ts, &its)]);
            let body = lam(lam(lam(proj(0, "f"))));
            assert_eq!(g.add_definition(last, &["l"], ty, body).is_ok(), admitted);
        }
        // a name that is no field's, first met between two that are, and one met after them all
        for missing in ["P", "_", "g"] {
            let ts = g.terms();
            let former = ts.add(Tm::RecordTy(
                r,
                ts.level_args(&[ts.level(Level::constant(0))]),
            ));
            let var = |i| ts.add(Tm::Var(Ix(i)));
            let at = ts.add(Tm::App(ts.add(Tm::App(former, var(1))), var(0)));
            let t = type0(ts);
            let ty = arrows(ts, &[t, t, at, t]);
            let body = (0..3).fold(ts.add(Tm::Proj(var(0), ts.name(missing))), |b, _| {
                ts.add(Tm::Lam(ts.name("_"), b))
            });
            let refused = g
                .add_definition("t", &[], ty, body)
                .expect_err("no such field");
            assert_eq!(refused.kind, ErrorKind::UnknownField);
        }
    }
}

/// No type is copied, so records that share one leave the arena its room.
#[test]
fn records_that_share_a_closed_type_leave_room() {
    let mut g = judged(Globals::with_limits(little_room(100_000)));
    let t = bushy(g.terms(), 9);
    for k in 0..200 {
        let name = format!("R{k}");
        let sig = antt_terms::record::RecordSig {
            name,
            ..record_sharing(10, t)
        };
        g.add_record(&sig).expect("admitted");
    }
}
