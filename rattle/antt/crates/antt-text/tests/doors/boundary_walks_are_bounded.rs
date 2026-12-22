// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A path constructor's boundary terms are read by recursion when the declaration is prepared,
//! before any task has counted or probed them: by the boundary grammar's check, then by the
//! derivation of the eliminator. A Rust caller, like the reader of a cache artifact, builds terms
//! with no parser in front, so a face can share subterms and be far larger as a tree than its
//! nodes are many, or be nested deeper than the stack. Either is refused as a resource limit by
//! the door the declaration is submitted to, and the session goes on.

use crate::common;
use crate::judged::judged;
use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::globals::PreparedItem;
use antt_terms::level::Level;
use antt_terms::store::Limits;
use antt_terms::syntax::{ConRef, DataId, Ix, SortRef, Terms, Tm, TmId};
use antt_terms::trust::TrustedAdmission;
use antt_terms::{Error, ErrorKind, Globals, StackBudget};
use common::{Words, loaded};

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

fn recursive(name: &str) -> FieldSig {
    FieldSig::Rec {
        name: name.into(),
        doms: vec![],
        sort: 0,
        indices: vec![],
    }
}

const LEAF: u32 = 0;
const NODE: u32 = 1;
const TAG: u32 = 2;
const SEG: u32 = 3;

fn apply(ts: &Terms, data: DataId, con: u32, args: &[TmId]) -> TmId {
    ts.add(Tm::Con(ConRef { data, con }, ts.args(args)))
}

/// `data X (P₀ … : Type 0) : Type 1 where leaf : X; node : X → X → X; tag : Type 0 → X → X;
/// seg : (i : 𝕀) → X; p : (i : 𝕀) → X [i = 0 ↦ face]` with `params` parameters, as the next
/// declaration of `g`.
fn with_face(g: &Globals, params: usize, face: impl FnOnce(&Terms, DataId) -> TmId) -> DataSig {
    let (ts, own) = (g.terms(), g.next_data_id());
    let type0 = ts.add(Tm::Type(ts.level(Level::constant(0))));
    let tagged = FieldSig::Ext {
        name: "a".into(),
        ty: type0,
    };
    let mut seg = constructor("seg", vec![]);
    seg.dims = vec!["i".into()];
    let mut p = constructor("p", vec![]);
    p.dims = vec!["i".into()];
    let at_zero = ts.add(Tm::CofEq(ts.add(Tm::Var(Ix(0))), ts.add(Tm::I0)));
    p.boundary = vec![(at_zero, face(ts, own))];
    DataSig {
        level_names: vec![],
        level: Level::constant(1),
        params: (0..params).map(|k| (format!("P{k}"), type0)).collect(),
        sorts: vec![SortSig {
            name: "X".into(),
            indices: vec![],
        }],
        cons: vec![
            constructor("leaf", vec![]),
            constructor("node", vec![recursive("l"), recursive("r")]),
            constructor("tag", vec![tagged, recursive("x")]),
            seg,
            p,
        ],
    }
}

/// Builds a face in the arena of the session that will declare it, whose id it is given.
type Face = dyn Fn(&Terms, DataId) -> TmId;

/// What each way of submitting the declaration with `params` parameters and `face` answers, in a
/// session of its own under `limits`: the one-shot door, then preparation and submission apart.
/// After each answer the same session must still admit the declaration whose face is `leaf`.
fn refusals(limits: Limits, params: usize, face: &Face) -> [Error; 2] {
    let goes_on = |g: &mut Globals| {
        let honest = with_face(g, 0, |ts, own| apply(ts, own, LEAF, &[]));
        g.add_data(&honest).expect("the session goes on");
    };
    let mut g = judged(Globals::with_limits(limits));
    let sig = with_face(&g, params, face);
    let one_shot = g.add_data(&sig).expect_err("refused by the one-shot door");
    goes_on(&mut g);

    let mut g = judged(Globals::with_limits(limits));
    let prepared = g.prepare_data(with_face(&g, params, face));
    assert!(!prepared.derived());
    let split = loaded(&mut g, [PreparedItem::Data(prepared)]).expect_err("refused when submitted");
    g.discard_open_terms();
    goes_on(&mut g);
    [one_shot, split]
}

/// `levels` applications of `step` to `leaf`; a `step` that uses its argument twice shares it.
fn tower(ts: &Terms, own: DataId, levels: usize, step: impl Fn(TmId) -> TmId) -> TmId {
    (0..levels).fold(apply(ts, own, LEAF, &[]), |m, _| step(m))
}

#[test]
fn a_face_larger_as_a_tree_than_the_step_limit_is_refused() {
    let limits = Limits::on(antt_terms::StackBudget::UNLIMITED).with_max_steps(100_000);
    // node m m
    let doubling = |levels| {
        move |ts: &Terms, own: DataId| tower(ts, own, levels, |m| apply(ts, own, NODE, &[m, m]))
    };
    // hcom 0 1 X [φ ↦ j. m] m: the shared term stands under different numbers of binders
    let cap_and_tube = |ts: &Terms, own: DataId| {
        let x = ts.add(Tm::DataTy(
            SortRef { data: own, sort: 0 },
            ts.level_args(&[]),
        ));
        let (zero, one) = (ts.add(Tm::I0), ts.add(Tm::I1));
        let phi = ts.add(Tm::CofEq(ts.add(Tm::Var(Ix(0))), zero));
        tower(ts, own, 70, |m| {
            let tube = ts.add(Tm::Bind(ts.name("j"), m));
            ts.add(Tm::HCom(ts.args(&[zero, one, x, m, phi, tube])))
        })
    };
    // tag e (tag e (… leaf)): a thousand boundary terms share one external term of a thousand nodes
    let shared_external = |ts: &Terms, own: DataId| {
        let type0 = ts.add(Tm::Type(ts.level(Level::constant(0))));
        let e = (0..1_000).fold(type0, |b, _| ts.add(Tm::Pi(ts.name("_"), type0, b)));
        tower(ts, own, 1_000, |m| apply(ts, own, TAG, &[e, m]))
    };
    // node m m, twelve levels over `seg P₀ … P₉₉₉ i`: few boundary terms, each a long application
    let shared_spine = |ts: &Terms, own: DataId| {
        let seg = ts.add(Tm::PathCon(
            ConRef {
                data: own,
                con: SEG,
            },
            ts.level_args(&[]),
        ));
        let spine = (0..=1_000)
            .rev()
            .fold(seg, |f, ix| ts.add(Tm::App(f, ts.add(Tm::Var(Ix(ix))))));
        (0..12).fold(spine, |m, _| apply(ts, own, NODE, &[m, m]))
    };
    // node h h with h = hcom 0 1 (X P₀ … P₉₉₉) [] m, twelve levels: the type is the long application
    let shared_type = |ts: &Terms, own: DataId| {
        let x = ts.add(Tm::DataTy(
            SortRef { data: own, sort: 0 },
            ts.level_args(&[]),
        ));
        let at_params = (1..=1_000)
            .rev()
            .fold(x, |f, ix| ts.add(Tm::App(f, ts.add(Tm::Var(Ix(ix))))));
        let (zero, one) = (ts.add(Tm::I0), ts.add(Tm::I1));
        tower(ts, own, 12, |m| {
            let h = ts.add(Tm::HCom(ts.args(&[zero, one, at_params, m])));
            apply(ts, own, NODE, &[h, h])
        })
    };
    // hcom 0 1 X [ψ ↦ j. leaf] leaf with ψ = ψ' ∧ ψ', 24 levels
    let shared_face = |ts: &Terms, own: DataId| {
        let x = ts.add(Tm::DataTy(
            SortRef { data: own, sort: 0 },
            ts.level_args(&[]),
        ));
        let (zero, one) = (ts.add(Tm::I0), ts.add(Tm::I1));
        let atom = ts.add(Tm::CofEq(ts.add(Tm::Var(Ix(0))), zero));
        let psi = (0..24).fold(atom, |f, _| ts.add(Tm::CofAnd(f, f)));
        tower(ts, own, 1, |m| {
            let tube = ts.add(Tm::Bind(ts.name("j"), m));
            ts.add(Tm::HCom(ts.args(&[zero, one, x, m, psi, tube])))
        })
    };
    // 26 levels before 70: an uncounted walk would still come back from 26, and fail here
    let faces: [(&str, usize, &Face); 7] = [
        ("a tube's face", 0, &shared_face),
        ("node m m, 26 levels", 0, &doubling(26)),
        ("node m m, 70 levels", 0, &doubling(70)),
        ("a composition's cap and tube", 0, &cap_and_tube),
        ("an external term", 0, &shared_external),
        ("an application spine", 1_000, &shared_spine),
        ("a composition's type", 1_000, &shared_type),
    ];
    for (shares, params, face) in faces {
        for refused in refusals(limits, params, face) {
            assert_eq!(
                refused.kind,
                ErrorKind::ResourceLimit,
                "{shares}: {}",
                refused.words()
            );
            assert!(
                refused.words().contains("takes more than the step limit"),
                "{shares}: {}",
                refused.words()
            );
            let steps = antt_terms::store::Resource::Steps;
            assert_eq!(refused.limit, Some(steps), "{shares}");
        }
    }
}

/// A front end acts on some kinds of error (the elaborator prunes dead positions and submits
/// again), so a face too large to read must not hide what else is wrong with the signature.
#[test]
fn an_error_elsewhere_in_the_signature_is_reported_before_the_limit() {
    let answer = |levels| {
        let mut g = judged(Globals::with_limits(
            Limits::on(antt_terms::StackBudget::UNLIMITED).with_max_steps(100_000),
        ));
        let mut sig = with_face(&g, 0, |ts, own| {
            tower(ts, own, levels, |m| apply(ts, own, NODE, &[m, m]))
        });
        // the constructor with the face also has a field whose type is no type
        let p = sig.cons.last_mut().expect("p");
        p.fields = vec![FieldSig::Ext {
            name: "b".into(),
            ty: g.terms().add(Tm::I0),
        }];
        let refused = g.add_data(&sig).expect_err("refused");
        (refused.kind, common::said(&refused, g.showing()))
    };
    assert_ne!(answer(0).0, ErrorKind::ResourceLimit);
    assert_eq!(answer(70), answer(0));
}

#[test]
fn a_face_nested_deeper_than_the_stack_is_refused() {
    const STACK: usize = 8 << 20;
    const LEVELS: usize = 300_000;
    type Nest = fn(&Terms, DataId) -> TmId;
    let faces: [(&str, Nest); 2] = [
        ("constructors", |ts, own| {
            let leaf = apply(ts, own, LEAF, &[]);
            tower(ts, own, LEVELS, |m| apply(ts, own, NODE, &[leaf, m]))
        }),
        // (a tube's binder: a λ stands only at a recursive field that has a domain for it)
        ("binders", |ts, own| {
            let x = ts.add(Tm::DataTy(
                SortRef { data: own, sort: 0 },
                ts.level_args(&[]),
            ));
            let (zero, one, top) = (ts.add(Tm::I0), ts.add(Tm::I1), ts.add(Tm::CofTop));
            let leaf = apply(ts, own, LEAF, &[]);
            tower(ts, own, LEVELS, |m| {
                let tube = ts.add(Tm::Bind(ts.name("j"), m));
                ts.add(Tm::HCom(ts.args(&[zero, one, x, leaf, top, tube])))
            })
        }),
    ];
    for (nests, face) in faces {
        let refused = std::thread::Builder::new()
            .stack_size(STACK)
            .spawn(move || {
                let stack = StackBudget::at_thread_entry(STACK);
                refusals(Limits::on(stack), 0, &face)
            })
            .expect("a thread")
            .join()
            .expect("refused, not a panic");
        for refused in refused {
            assert_eq!(
                refused.kind,
                ErrorKind::ResourceLimit,
                "{nests}: {}",
                refused.words()
            );
            assert!(
                refused
                    .words()
                    .contains("nested deeper than the checker can follow"),
                "{nests}: {}",
                refused.words()
            );
            let stack = antt_terms::store::Resource::Stack;
            assert_eq!(refused.limit, Some(stack), "{nests}");
        }
    }
}

/// `node m m`, `levels` deep: 2^(levels + 1) - 1 nodes as a tree.
fn doubled(levels: usize) -> impl Fn(&Terms, DataId) -> TmId {
    move |ts, own| tower(ts, own, levels, |m| apply(ts, own, NODE, &[m, m]))
}

fn admits_an_honest_declaration(g: &mut Globals) {
    let honest = with_face(g, 0, |ts, own| apply(ts, own, LEAF, &[]));
    g.add_data(&honest).expect("the session goes on");
}

#[test]
fn admission_on_trust_refuses_a_face_that_was_not_read_to_its_end() {
    let mut g = judged(Globals::with_limits(
        Limits::on(antt_terms::StackBudget::UNLIMITED).with_max_steps(100_000),
    ));
    let item = PreparedItem::Data(g.prepare_data(with_face(&g, 0, doubled(70))));
    let checking = g.begin_checking(&[&item]);
    let refusal = checking
        .worker(StackBudget::UNLIMITED)
        .admit_trusted(TrustedAdmission::granted_by_the_user(), item)
        .expect_err("refused on trust too");
    assert_eq!(
        refusal.kind,
        ErrorKind::ResourceLimit,
        "{}",
        refusal.words()
    );
    assert_eq!(g.finish_checking(checking), 0, "nothing is installed");
    assert_eq!(g.admitted_on_trust(), 0);
    admits_an_honest_declaration(&mut g);
}

#[test]
fn a_load_of_several_items_installs_nothing_from_the_refused_one_on() {
    let mut g = judged(Globals::with_limits(
        Limits::on(antt_terms::StackBudget::UNLIMITED).with_max_steps(100_000),
    ));
    let refused = PreparedItem::Data(g.prepare_data(with_face(&g, 0, doubled(70))));
    let (ty, body) = {
        let ts = g.terms();
        (
            ts.add(Tm::Type(ts.level(Level::constant(1)))),
            ts.add(Tm::Type(ts.level(Level::constant(0)))),
        )
    };
    let later = PreparedItem::Def(g.prepare_definition("later", &[], ty, body));
    let checking = g.begin_checking(&[&refused, &later]);
    let fresh = || checking.worker(StackBudget::UNLIMITED);
    let refusal = fresh().check(refused).verdict.expect_err("refused");
    assert_eq!(
        refusal.kind,
        ErrorKind::ResourceLimit,
        "{}",
        refusal.words()
    );
    fresh().check(later).verdict.expect("well typed by itself");
    assert_eq!(g.finish_checking(checking), 0, "nothing is installed");
    admits_an_honest_declaration(&mut g);
}

/// Preparation goes by the session's limits at that moment. If they are too small for the face, the
/// declaration is refused under any later limit.
#[test]
fn what_was_prepared_under_too_small_a_limit_is_never_admitted() {
    // the face is 2,047 nodes as a tree
    let (small, large) = (
        Limits::on(antt_terms::StackBudget::UNLIMITED).with_max_steps(1_000),
        Limits::on(antt_terms::StackBudget::UNLIMITED),
    );
    let mut g = judged(Globals::with_limits(large));
    let sig = with_face(&g, 0, doubled(10));
    g.add_data(&sig).expect("admitted under the larger limit");

    let mut g = judged(Globals::with_limits(small));
    let prepared = g.prepare_data(with_face(&g, 0, doubled(10)));
    g.set_limits(large);
    let refusal = loaded(&mut g, [PreparedItem::Data(prepared)]).expect_err("refused");
    assert_eq!(
        refusal.kind,
        ErrorKind::ResourceLimit,
        "{}",
        refusal.words()
    );
    g.discard_open_terms();
    admits_an_honest_declaration(&mut g);
}
