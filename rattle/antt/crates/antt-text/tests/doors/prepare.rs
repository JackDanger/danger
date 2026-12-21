// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loads (`docs/parallelism.md`, stage two, Phase A / Phase B): a whole file's
//! items PREPARED — terms frozen, ids fixed, data declarations derived — before any is checked,
//! then checked and published in order; and the invariants that hold the two halves together.

use crate::build::*;
use crate::common::loaded;
use crate::data::{bin_sig, kind, nat, nat_sig, self_applied_face_tower};
use PreparedItem::{Data, Def};
use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::error::ErrorKind;
use antt_terms::globals::{ItemRef, PreparedItem};
use antt_terms::record::RecordSig;
use antt_terms::syntax::{ArenaCapacity, ConRef, MetaId, SortRef, Tm};
use antt_text::digest::Hashed as _;

/// Three definitions prepared up front, each built against the ids the earlier ones WILL have,
/// then admitted in order: the same table as admitting them one by one, ids as announced,
/// mentions as written. The id of the one that is rejected is spent.
#[test]
fn prepared_definitions_are_admitted_in_order_with_their_announced_ids() {
    let mut b = B::new();
    let ty1 = b.ty(1);
    // A : Type 1 = Type 0
    let p_a = b.g.prepare_definition("A", &[], ty1, b.ty(0));
    // B : Type 1 = A        (mentions A by the id prepare announced, before A is checked)
    let p_b =
        b.g.prepare_definition("B", &[], b.ty(1), b.def(p_a.id(), &[]));
    // C : B = A   — ill-typed (A : Type 1, B's value is Type 0… A : Type 1 ≠ Type 0 = B) to be
    // rejected AFTER A and B are in
    let p_c =
        b.g.prepare_definition("C", &[], b.def(p_b.id(), &[]), b.def(p_a.id(), &[]));
    assert_eq!(p_b.id().0, p_a.id().0 + 1);
    assert_eq!(p_c.id().0, p_a.id().0 + 2);
    assert_eq!(p_a.mentions(), &[] as &[ItemRef]);
    assert_eq!(p_b.mentions(), &[ItemRef::Def(p_a.id())]);
    assert_eq!(
        p_c.mentions(),
        &[ItemRef::Def(p_a.id()), ItemRef::Def(p_b.id())]
    );
    // blocks are disjoint and in order
    assert!(p_a.block().end <= p_b.block().start && p_b.block().end <= p_c.block().start);
    let (a, bb, c) = (p_a.id(), p_b.id(), p_c.id());
    assert_eq!(
        kind(loaded(&mut b.g, [p_a, p_b, p_c].map(Def))),
        ErrorKind::TypeMismatch
    );
    assert_eq!(b.g.lookup("A"), Some(a));
    assert_eq!(b.g.lookup("B"), Some(bb));
    assert_eq!(b.g.def(bb).unwrap().mentions, vec![ItemRef::Def(a)]);
    assert_eq!(b.g.lookup("C"), None);
    // the rejected item's id is spent: what is prepared next gets the one after it, and a term
    // that names it is refused
    let p_d = b.g.prepare_definition("D", &[], ty1, b.ty(0));
    assert_eq!(p_d.id().0, c.0 + 1);
    loaded(&mut b.g, [Def(p_d)]).unwrap();
    assert!(b.g.def(c).is_none());
    assert_eq!(
        kind(b.g.add_definition("E", &[], b.ty(1), b.def(c, &[]))),
        ErrorKind::UnknownDefinition
    );
}

/// After a call has panicked and kept its id: a one-shot door is refused in words, [`Globals::abandon_prepared`] spends the id, and
/// the session goes on.
fn the_id_is_outstanding_until_it_is_abandoned(g: &mut Globals) {
    // (the door refuses before it reads a term)
    let any = g.def(DefId(0)).expect("of the prelude").ty;
    let refused = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        g.add_definition("after-the-panic", &[], any, any)
    }));
    let said = refused.expect_err("an id is outstanding");
    let said = said.downcast_ref::<String>().expect("words");
    assert!(
        said.contains("called while a prepared item is outstanding"),
        "{said}"
    );
    g.abandon_prepared();
}

/// A handle that `b`'s arena has not issued, nor is about to.
fn not_issued(b: &B) -> TmId {
    let other = Terms::new();
    let far = (0..b.t().len() + 8).map(|_| other.add(Tm::I0)).last();
    far.expect("some")
}

/// A `prepare_…` takes its id before it reads or writes a term, so one that panics while it prepares an item keeps the id, and the id
/// is nobody's.
/// Here the body is a handle that was not issued. A term written on the foretold id names nothing afterward.
#[test]
fn a_preparation_that_panics_keeps_its_id() {
    let mut b = B::new();
    let (dropped, ty1) = (not_issued(&b), b.ty(1));
    let foretold = DefId(b.g.defs().len() as u32);
    let refused = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        b.g.prepare_definition("A", &[], ty1, dropped)
    }));
    assert!(
        refused.is_err(),
        "a handle the arena has not issued was taken"
    );
    the_id_is_outstanding_until_it_is_abandoned(&mut b.g);
    let a = b.g.add_definition("A", &[], b.ty(1), b.ty(0)).unwrap();
    // (the one-shot door that was refused at its entry kept an id too)
    assert_eq!(a.0, foretold.0 + 2);
    for spent in [foretold, DefId(foretold.0 + 1)] {
        assert_eq!(
            kind(b.g.add_definition("B", &[], b.ty(1), b.def(spent, &[]))),
            ErrorKind::UnknownDefinition
        );
    }
}

/// The same for the record door, whose field type is such a handle.
#[test]
fn a_preparation_of_a_record_that_panics_keeps_its_id() {
    let mut b = B::new();
    let dropped = not_issued(&b);
    let sig = |field| RecordSig {
        name: "R".into(),
        level_names: vec![],
        level: Level::constant(1),
        params: vec![],
        fields: vec![("f".into(), field)],
    };
    let foretold = b.g.records().len();
    let refused = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        b.g.prepare_record(&sig(dropped))
    }));
    assert!(
        refused.is_err(),
        "a handle the arena has not issued was taken"
    );
    the_id_is_outstanding_until_it_is_abandoned(&mut b.g);
    let r = b.g.add_record(&sig(b.ty(0))).unwrap();
    assert_eq!(r.0 as usize, foretold + 1);
}

/// The same for the data door, where the preparation unwinds late: the derivation fills the smallest arena there is. (Eight
/// thousand levels: the signature takes a quarter of the nodes, and the derivation wants more than twice what there is.)
#[test]
fn a_preparation_of_a_data_declaration_that_unwinds_keeps_its_id() {
    antt_terms::with_large_stack(|stack| {
        let limits = LIMITS
            .with_stack(stack)
            .with_arena(ArenaCapacity::with_nodes(1 << 16))
            .with_max_steps(u64::MAX);
        let mut b = B {
            g: judged(Globals::with_limits(limits)),
        };
        let foretold = b.g.next_data_id();
        let sig = self_applied_face_tower(&b, 8_000);
        let unwound =
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| b.g.prepare_data(sig)));
        assert!(
            unwound.is_err(),
            "the derivation outgrows an arena of 65,536 nodes"
        );
        the_id_is_outstanding_until_it_is_abandoned(&mut b.g);
        assert_eq!(b.g.next_data_id().0, foretold.0 + 1);
    });
}

/// A symbol's sort `𝔽` is a node that the kernel writes itself. It writes it after the id is taken, so a full arena leaves the id
/// to nobody too, at `prepare_symbol` and at the one-shot door.
#[test]
fn a_symbol_that_meets_a_full_arena_keeps_its_id() {
    for one_shot in [false, true] {
        let limits = LIMITS.with_arena(ArenaCapacity::with_nodes(1 << 16));
        let mut b = B {
            g: judged(Globals::with_limits(limits)),
        };
        let top = b.t().add(Tm::CofTop);
        let foretold = DefId(b.g.defs().len() as u32);
        let (on_it, ty1, ty0) = (b.def(foretold, &[]), b.ty(1), b.ty(0));
        let full = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut last = top;
            loop {
                last = b.t().add(Tm::App(last, last));
            }
        }));
        assert!(full.is_err(), "the arena has an end");
        let call = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| match one_shot {
            true => drop(b.g.add_symbol(&mut Default::default(), "s", top)),
            false => drop(b.g.prepare_symbol("s", top)),
        }));
        assert!(
            call.is_err(),
            "one_shot = {one_shot}: there was room for a node"
        );
        b.g.abandon_prepared();
        let next = b.g.add_definition("next", &[], ty1, ty0).unwrap();
        assert_eq!(next.0, foretold.0 + 1, "one_shot = {one_shot}");
        assert_eq!(
            kind(b.g.add_definition("on-it", &[], ty1, on_it)),
            ErrorKind::UnknownDefinition
        );
    }
}

#[test]
#[should_panic(expected = "begin_checking: the definition `B` is LISTED OUT OF ITS PLACE")]
fn a_prepared_definition_out_of_order_is_a_driver_bug() {
    let mut b = B::new();
    let ty1 = b.ty(1);
    let _first = b.g.prepare_definition("A", &[], ty1, b.ty(0));
    let second = b.g.prepare_definition("B", &[], ty1, b.ty(0));
    let _ = loaded(&mut b.g, [Def(second)]);
}

/// A duplicate name is refused when the prepared item is submitted, in the kernel's usual
/// words — the driver's earlier refusal is a courtesy, not the authority.
#[test]
fn a_prepared_duplicate_is_refused_at_submission() {
    let mut b = B::new();
    let ty1 = b.ty(1);
    let p1 = b.g.prepare_definition("A", &[], ty1, b.ty(0));
    let p2 = b.g.prepare_definition("A", &[], ty1, b.ty(0));
    assert_eq!(
        kind(loaded(&mut b.g, [Def(p1), Def(p2)])),
        ErrorKind::DuplicateDefinition
    );
    assert!(b.g.lookup("A").is_some());
}

fn list_sig(b: &B, elem: TmId) -> DataSig {
    // data List (A : Type 0) : Type 0 where nil | cons (x : A) (xs : List A)
    DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![("A".into(), elem)],
        sorts: vec![SortSig {
            name: "List".into(),
            indices: vec![],
        }],
        cons: vec![
            ConSig {
                name: "nil".into(),
                fields: vec![],
                sort: 0,
                target_indices: vec![],
                dims: vec![],
                boundary: vec![],
            },
            ConSig {
                name: "cons".into(),
                fields: vec![
                    FieldSig::Ext {
                        name: "x".into(),
                        ty: b.v(0),
                    },
                    FieldSig::Rec {
                        name: "xs".into(),
                        doms: vec![],
                        sort: 0,
                        indices: vec![],
                    },
                ],
                sort: 0,
                target_indices: vec![],
                dims: vec![],
                boundary: vec![],
            },
        ],
    }
}

/// A data declaration is derived when PREPARED — before its parameter types are even checked —
/// and a definition using its constructors can be prepared against the announced id; both
/// then check in order.
#[test]
fn a_data_declaration_is_derived_at_preparation_and_usable_by_the_next_item() {
    let mut b = B::new();
    let (n, _zero, _suc) = nat(&mut b);
    let id = b.g.next_data_id();
    assert_eq!(id.0, n.data.0 + 1);
    let sig = list_sig(&b, b.ty(0));
    let p = b.g.prepare_data(sig);
    assert_eq!(p.id(), id);
    assert!(
        p.derived(),
        "a well-shaped signature derives at preparation"
    );
    assert!(b.g.data(id).is_none(), "nothing is installed by preparing");
    // empty : List ℕ = nil — prepared now, against the announced id
    let list_ty0 = {
        let ls = b.t().level_args(&[]);
        let head = b.t().add(Tm::DataTy(SortRef { data: id, sort: 0 }, ls));
        b.app(head, b.data_ty_(n))
    };
    let nil = {
        let a = b.t().args(&[]);
        b.t().add(Tm::Con(ConRef { data: id, con: 0 }, a))
    };
    let p_def = b.g.prepare_definition("empty", &[], list_ty0, nil);
    assert_eq!(
        p_def.mentions(),
        &[ItemRef::Data(n.data), ItemRef::Data(id)]
    );
    if let Err(e) = loaded(&mut b.g, [Data(p), Def(p_def)]) {
        panic!("{:?}: {}", e.kind, e.words());
    }
    assert_eq!(b.g.data(id).unwrap().cons.len(), 2);
    assert!(b.g.data(id).unwrap().mentions.is_empty());
    assert!(b.g.lookup("empty").is_some());
}

/// A signature whose SHAPE does not allow deriving (a recursive field targeting a sort the
/// declaration does not have) is prepared without deriving and rejected by the signature check
/// with its usual verdict — the shape check never speaks to the user.
#[test]
fn a_shapeless_signature_derives_nothing_and_is_rejected_as_usual() {
    let mut b = B::new();
    let mut sig = list_sig(&b, b.ty(0));
    if let FieldSig::Rec { sort, .. } = &mut sig.cons[1].fields[1] {
        *sort = 7;
    }
    // one-shot door: today's verdict and text
    let one_shot = b.g.add_data(&sig.clone()).unwrap_err();
    assert_eq!(one_shot.kind, ErrorKind::InvalidSignature);
    assert!(
        one_shot.words().contains("targets sort #7"),
        "{}",
        one_shot.words()
    );
    // a load: same verdict, nothing derived in between
    let p = b.g.prepare_data(sig);
    assert!(!p.derived());
    // (the one-shot door has spent its candidate's id; the other is spent when the load ends)
    assert_eq!((b.held()[1], b.spent()[1]), (0, 1));
    let split = loaded(&mut b.g, [Data(p)]).unwrap_err();
    assert_eq!(
        (split.kind, &split.words()),
        (one_shot.kind, &one_shot.words())
    );
    assert_eq!((b.held()[1], b.spent()[1]), (0, 2));
}

/// An out-of-scope index in a field type is a shape failure too (derivation re-scopes field
/// types and must not meet one): prepared without deriving, rejected by the scope check exactly
/// as the one-shot door rejects it.
#[test]
fn an_ill_scoped_field_type_is_a_shape_failure_and_an_ordinary_rejection() {
    let mut b = B::new();
    // cons (x : #3) … — index 3 under one parameter
    let sig = list_sig(&b, b.v(3));
    let one_shot = b.g.add_data(&sig.clone()).unwrap_err();
    assert_eq!(one_shot.kind, ErrorKind::UnboundVariable);
    let p = b.g.prepare_data(sig);
    assert!(!p.derived());
    // (the one-shot door has spent its candidate's id; the other is spent when the load ends)
    assert_eq!((b.held()[1], b.spent()[1]), (0, 1));
    let split = loaded(&mut b.g, [Data(p)]).unwrap_err();
    assert_eq!(
        (split.kind, &split.words()),
        (one_shot.kind, &one_shot.words())
    );
    assert_eq!((b.held()[1], b.spent()[1]), (0, 2));
}

/// `data K (A : Type 0) : Type 0 where pt : A → K A | ln : (a : A) (i : 𝕀) → K A [i = 0 ↦ f0 | i = 1 ↦ f1]`
/// with the two face terms supplied (scoped under A, a, i: `A` is index 2, `a` index 1, `i`
/// index 0), built against the id the declaration will get.
fn k_sig(b: &B, faces: impl FnOnce(&B, ConRef) -> (TmId, TmId)) -> DataSig {
    let id = b.g.next_data_id();
    let pt = ConRef { data: id, con: 0 };
    let (f0, f1) = faces(b, pt);
    let i = b.v(0);
    let eq0 = b.t().add(Tm::CofEq(i, b.t().add(Tm::I0)));
    let eq1 = b.t().add(Tm::CofEq(i, b.t().add(Tm::I1)));
    DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![("A".into(), b.ty(0))],
        sorts: vec![SortSig {
            name: "K".into(),
            indices: vec![],
        }],
        cons: vec![
            ConSig {
                name: "pt".into(),
                fields: vec![FieldSig::Ext {
                    name: "x".into(),
                    ty: b.v(0),
                }],
                sort: 0,
                target_indices: vec![],
                dims: vec![],
                boundary: vec![],
            },
            ConSig {
                name: "ln".into(),
                fields: vec![FieldSig::Ext {
                    name: "a".into(),
                    ty: b.v(0),
                }],
                sort: 0,
                target_indices: vec![],
                dims: vec!["i".into()],
                boundary: vec![(eq0, f0), (eq1, f1)],
            },
        ],
    }
}

fn con_tm(b: &B, c: ConRef, args: &[TmId]) -> TmId {
    let a = b.t().args(args);
    b.t().add(Tm::Con(c, a))
}

/// The one-shot door and a load agree on [`k_sig`] with `faces` — same verdict, same words —
/// and neither panics; returns whether preparation derived. The signature is built afresh for each
/// door, on the id that its declaration will get: the first door's refusal spends the first id.
fn doors_agree(b: &mut B, faces: impl Fn(&B, ConRef) -> (TmId, TmId)) -> (antt_terms::Error, bool) {
    let spent = b.spent()[1];
    let one_shot = b.g.add_data(&k_sig(b, &faces)).unwrap_err();
    let one_shot_said = common::said(&one_shot, b.g.showing());
    let p = b.g.prepare_data(k_sig(b, &faces));
    let derived = p.derived();
    let item = Data(p);
    let load = b.g.begin_checking(&[&item]);
    let mut worker = load.worker(antt_terms::StackBudget::UNLIMITED);
    let split = worker.check(item).verdict.unwrap_err();
    let split_said = common::said(&split, worker.last_check().expect("checked"));
    assert_eq!((split.kind, split_said), (one_shot.kind, one_shot_said));
    drop(worker);
    b.g.finish_checking(load);
    assert_eq!((b.held()[1], b.spent()[1]), (0, spent + 2));
    (one_shot, derived)
}

/// A hole in a face is a leaf to the shape check and to derivation (refusing it
/// there would make the kernel's "shape ⊆ signature check" invariant fire on user input): the
/// declaration derives at preparation and is rejected where a hole always is — when the face
/// is typed.
#[test]
fn a_hole_in_a_face_derives_and_is_rejected_when_the_face_is_typed() {
    let mut b = B::new();
    // [i = 0 ↦ pt ?0 | i = 1 ↦ pt ?0] — the hole in an external position
    let (e, derived) = doors_agree(&mut b, |b, pt| {
        let hole = b.t().add(Tm::Meta(MetaId(0)));
        (con_tm(b, pt, &[hole]), con_tm(b, pt, &[hole]))
    });
    assert!(derived, "a hole is a leaf to the shape check");
    assert_eq!(e.kind, ErrorKind::MetaInKernel);
    // and in a tube's cofibration of a face composition: hcom 0 1 (K A) [? ↦ j. pt a] (pt a)
    let (e, derived) = doors_agree(&mut b, |b, pt| {
        let pt_a = con_tm(b, pt, &[b.v(1)]);
        let hole = b.t().add(Tm::Meta(MetaId(1)));
        let k_a = {
            let ls = b.t().level_args(&[]);
            let head = b.t().add(Tm::DataTy(
                SortRef {
                    data: b.g.next_data_id(),
                    sort: 0,
                },
                ls,
            ));
            b.app(head, b.v(2))
        };
        let tube = b.t().add(Tm::Bind(b.name("j"), con_tm(b, pt, &[b.v(2)])));
        let i0 = b.t().add(Tm::I0);
        let i1 = b.t().add(Tm::I1);
        let run = b.t().args(&[i0, i1, k_a, pt_a, hole, tube]);
        (pt_a, b.t().add(Tm::HCom(run)))
    });
    assert!(derived);
    assert_eq!(e.kind, ErrorKind::MetaInKernel);
}

/// An out-of-scope variable inside a face's external subterm is refused by the boundary
/// grammar (so by the shape check and by the signature check alike): prepared without deriving,
/// rejected in the signature check's words, no panic.
#[test]
fn an_ill_scoped_face_external_is_refused_by_grammar_on_both_doors() {
    let mut b = B::new();
    let (e, derived) = doors_agree(&mut b, |b, pt| {
        (con_tm(b, pt, &[b.v(7)]), con_tm(b, pt, &[b.v(1)]))
    });
    assert!(!derived);
    assert_eq!(e.kind, ErrorKind::InvalidSignature);
    assert!(e.words().contains("ill-scoped"), "{}", e.words());
}

/// References to other items are leaves to the shape check too (derivation copies them);
/// what they denote is the boundary check's to judge, as before.
#[test]
fn an_item_reference_in_a_face_derives_and_is_judged_by_typing() {
    let mut b = B::new();
    let fiber = b.g.prelude().fiber;
    let (e, derived) = doors_agree(&mut b, |b, pt| {
        // pt Fiber — a definition where an element of A is wanted
        (
            con_tm(b, pt, &[b.def(fiber, &[Level::constant(0)])]),
            con_tm(b, pt, &[b.v(1)]),
        )
    });
    assert!(derived);
    assert_eq!(e.kind, ErrorKind::TypeMismatch);
}

/// An API-built face mentioning a definition that does not exist is an ordinary rejection:
/// nothing looks the name up before the boundary check has refused the reference.
#[test]
fn a_nonexistent_definition_in_a_face_is_refused_not_a_panic() {
    let mut b = B::new();
    let (e, derived) = doors_agree(&mut b, |b, pt| {
        let bogus = b.def(antt_terms::syntax::DefId(9_999), &[]);
        (con_tm(b, pt, &[bogus]), con_tm(b, pt, &[b.v(1)]))
    });
    assert!(derived, "an item reference is a leaf to the shape check");
    assert_eq!(e.kind, ErrorKind::UnknownDefinition);
}

/// The parallel checker's path under a stack budget (what a pool thread runs: `Checking::worker`
/// with the thread's own budget, then `check`): an item whose check recurses deeper than the
/// thread's stack — a numeral written out as two hundred thousand nested applications, which
/// the checker's own recursion on the term cannot fit in 4 MiB (conversion would not do: its
/// depth is heap) — is that item's `ResourceLimit` verdict,
/// and the same worker admits the next.
#[test]
fn a_worker_under_a_stack_budget_refuses_the_deep_item_and_admits_the_next() {
    const STACK: usize = 4 << 20;
    let (deep, small) = std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let stack = antt_terms::StackBudget::at_thread_entry(STACK);
            let mut b = B::new();
            // Nat through the one-shot door; then the deep numeral and a small one, prepared
            let nat_body = b.pi(
                "N",
                b.ty(0),
                b.pi("s", b.pi("_", b.v(0), b.v(1)), b.pi("z", b.v(1), b.v(2))),
            );
            let nat = b.g.add_definition("Nat", &[], b.ty(1), nat_body).unwrap();
            let natt = |b: &B| b.def(nat, &[]);
            let num = |b: &mut B, k: usize| {
                let mut body = b.v(0);
                for _ in 0..k {
                    body = b.app(b.v(1), body);
                }
                b.lams(&["N", "s", "z"], body)
            };
            let five = num(&mut b, 5);
            let five = b.g.add_definition("five", &[], natt(&b), five).unwrap();
            let huge = num(&mut b, 200_000);
            let p_deep = b.g.prepare_definition("deep", &[], natt(&b), huge);
            let p_small =
                b.g.prepare_definition("small", &[], natt(&b), b.def(five, &[]));
            let items = vec![PreparedItem::Def(p_deep), PreparedItem::Def(p_small)];
            let refs: Vec<&PreparedItem> = items.iter().collect();
            let checking = b.g.begin_checking(&refs);
            let mut ck = checking.worker(stack);
            let mut it = items.into_iter();
            let deep = ck.check(it.next().unwrap()).verdict;
            let small = ck.check(it.next().unwrap()).verdict;
            (deep, small)
        })
        .unwrap()
        .join()
        .expect("no stack overflow, no stray panic");
    assert_eq!(kind(deep.map(|()| 0)), ErrorKind::ResourceLimit);
    assert!(small.is_ok(), "{small:?}");
}

/// An item reaching one it mentions before that one is published is the scheduler's bug, and
/// the kernel says so rather than wait.
#[test]
#[should_panic(expected = "read before it is published")]
fn an_item_checked_before_its_mentions_are_published_panics() {
    let mut b = B::new();
    let ty1 = b.ty(1);
    let p_a = b.g.prepare_definition("A", &[], ty1, b.ty(0));
    let p_b =
        b.g.prepare_definition("B", &[], b.ty(1), b.def(p_a.id(), &[]));
    let items = vec![PreparedItem::Def(p_a), PreparedItem::Def(p_b)];
    let refs: Vec<&PreparedItem> = items.iter().collect();
    let checking = b.g.begin_checking(&refs);
    let mut ck = checking.worker(antt_terms::StackBudget::UNLIMITED);
    let mut it = items.into_iter();
    let (_ia, ib) = (it.next().unwrap(), it.next().unwrap());
    let _ = ck.check(ib); // B before A
}

/// The hashes of what was taken on trust are
/// those that a session which checked the items gives. (The kernel makes no hash at either admission.)
#[test]
fn what_is_taken_on_trust_hashes_as_what_is_checked() {
    use antt_terms::trust::TrustedAdmission;
    // `A : Type 1 = Type 0` and `B : Type 1 = A`, checked; or those two, `data List (P : A)` and `record R` with a
    // field `f : A`, taken on trust
    let session = |on_trust: bool| {
        let mut b = B::new();
        let ty1 = b.ty(1);
        let p_a = b.g.prepare_definition("A", &[], ty1, b.ty(0));
        let a = p_a.id();
        let p_b = b.g.prepare_definition("B", &[], ty1, b.def(a, &[]));
        let second = p_b.id();
        let mut items = vec![PreparedItem::Def(p_a), PreparedItem::Def(p_b)];
        if on_trust {
            let list = list_sig(&b, b.def(a, &[]));
            items.push(PreparedItem::Data(b.g.prepare_data(list)));
            let record = RecordSig {
                name: "R".into(),
                level_names: vec![],
                level: Level::constant(1),
                params: vec![],
                fields: vec![("f".into(), b.def(a, &[]))],
            };
            items.push(PreparedItem::Record(b.g.prepare_record(&record)));
        }
        let (refs, many): (Vec<&PreparedItem>, _) = (items.iter().collect(), items.len());
        let checking = b.g.begin_checking(&refs);
        {
            let mut ck = checking.worker(antt_terms::StackBudget::UNLIMITED);
            for p in items {
                match on_trust {
                    true => ck.admit_trusted(TrustedAdmission::granted_by_the_user(), p),
                    false => ck.check(p).verdict,
                }
                .expect("admitted");
            }
        }
        assert_eq!(b.g.finish_checking(checking), many);
        (b, a, second)
    };
    let (checked, a, second) = session(false);
    let (trusted, ..) = session(true);
    for d in [a, second] {
        assert_eq!(
            trusted.g.iface_hash(d).unwrap(),
            checked.g.iface_hash(d).unwrap()
        );
        assert_eq!(
            trusted.g.body_hash(d).unwrap(),
            checked.g.body_hash(d).unwrap()
        );
    }
}

/// That no read is recorded is said of a task, not of the worker that runs it: an item that is checked on a worker which
/// has just taken another on trust keeps its trace.
#[test]
fn an_item_checked_after_one_taken_on_trust_on_the_same_worker_keeps_its_trace() {
    use antt_terms::trace::ReadKind;
    use antt_terms::trust::TrustedAdmission;
    let mut b = B::new();
    // `A : Type 2 = Type 1` on trust, then `C : A = Type 0` checked: the check reads `A`'s interface and unfolds it
    let p_a = b.g.prepare_definition("A", &[], b.ty(2), b.ty(1));
    let a = p_a.id();
    let p_c = b.g.prepare_definition("C", &[], b.def(a, &[]), b.ty(0));
    let c = p_c.id();
    let items = [PreparedItem::Def(p_a), PreparedItem::Def(p_c)];
    let refs: Vec<&PreparedItem> = items.iter().collect();
    let checking = b.g.begin_checking(&refs);
    {
        let mut w = checking.worker(antt_terms::StackBudget::UNLIMITED);
        let [p_a, p_c] = items;
        w.admit_trusted(TrustedAdmission::granted_by_the_user(), p_a)
            .expect("A");
        w.check(p_c).verdict.expect("C");
    }
    assert_eq!(b.g.finish_checking(checking), 2);
    let trace = &b.g.def(c).unwrap().trace;
    assert!(trace.contains(ItemRef::Def(a), ReadKind::Interface));
    assert!(trace.contains(ItemRef::Def(a), ReadKind::Body));
}

/// A session with the axiom `X : Type 1`, and `A : Type 2` with its body withheld, said to rest on `X`.
fn with_a_body_withheld() -> (B, DefId, DefId) {
    let mut b = B::new();
    let x = (b.g.add_assumed_definition("X", &[], b.ty(1))).expect("X");
    let p = (b.g).prepare_withheld_definition("A", &[], b.ty(2), &[x]);
    let (a, p) = (p.id(), PreparedItem::Def(p));
    let checking = b.g.begin_checking(&[&p]);
    (checking.worker(antt_terms::StackBudget::UNLIMITED))
        .admit_trusted(
            antt_terms::trust::TrustedAdmission::granted_by_the_user(),
            p,
        )
        .expect("A");
    assert_eq!(b.g.finish_checking(checking), 1);
    (b, a, x)
}

/// A definition has the level names that it was given, whatever the one before had.
#[test]
fn a_definition_has_its_own_level_names() {
    let mut b = B::new();
    let lists: [&[&str]; 7] = [
        &["a", "b"],
        &["a", "c"],
        &["a"],
        &[],
        &["a", "b"],
        &["a", "b"],
        &["a", "b", "c"],
    ];
    for (k, given) in lists.into_iter().enumerate() {
        let (ty, body) = (b.ty(1), b.ty(0));
        let d =
            b.g.add_definition(&format!("d{k}"), given, ty, body)
                .unwrap();
        let has = &b.g.def(d).unwrap().level_names;
        assert!(has.iter().map(|it| &**it).eq(given.iter().copied()));
    }
}

/// Of several names that another hand has taken, the least is named.
#[test]
fn of_several_taken_names_the_least_is_named() {
    let mut one = B::new();
    let mut other = B { g: one.g.hand() };
    other.g.begin_group();
    for b in [&mut other, &mut one] {
        for x in ["m", "z", "a", "q"] {
            let (ty, body) = (b.ty(1), b.ty(0));
            b.g.add_definition(x, &[], ty, body).unwrap();
        }
    }
    let refused = format!("{:?}", other.g.promise().unwrap_err());
    assert!(refused.contains("`a`"), "{refused}");
}

/// A check that needs a withheld body says neither yes nor no. One that needs the type alone goes through, and so does the first once the body has come.
#[test]
fn a_withheld_body_stops_the_check_that_wants_it_until_it_is_given() {
    let (mut b, a, x) = with_a_body_withheld();
    let report = b.g.trust_report();
    let names = |list: &[std::sync::Arc<str>]| list.join(" ");
    assert_eq!(
        [&report.withheld, &report.on_trust, &report.assumed].map(|list| names(list)),
        ["A", "A", "X"]
    );
    assert_eq!(b.g.mentions_of(ItemRef::Def(a)), [ItemRef::Def(x)]);
    (b.g.add_definition("named", &[], b.ty(2), b.def(a, &[]))).expect("its type alone");
    let stopped = (b.g.add_definition("C", &[], b.def(a, &[]), b.ty(0))).expect_err("it unfolds A");
    assert_eq!(stopped.limit, Some(antt_terms::store::Resource::Body));
    let leave = antt_terms::trust::TrustedAdmission::granted_by_the_user();
    b.g.give_body(leave, a, b.ty(1)).expect("a body");
    (b.g.add_definition("C", &[], b.def(a, &[]), b.ty(0))).expect("now it unfolds");
    assert!(b.g.trust_report().withheld.is_empty() && b.g.mentions_of(ItemRef::Def(a)).is_empty());
}

/// A worker goes by the arena as it stood when the worker was made. A body that another hand writes later has not come for it.
#[test]
fn a_body_given_while_a_load_is_checked_has_not_come_for_its_worker() {
    let (mut b, a, _) = with_a_body_withheld();
    let mut other = B { g: b.g.hand() };
    let p = PreparedItem::Def(b.g.prepare_definition("C", &[], b.def(a, &[]), b.ty(0)));
    let checking = b.g.begin_checking(&[&p]);
    let mut worker = checking.worker(antt_terms::StackBudget::UNLIMITED);
    let leave = antt_terms::trust::TrustedAdmission::granted_by_the_user();
    let body = other.t().add(Tm::The(other.ty(2), other.ty(1)));
    other.g.give_body(leave, a, body).expect("a body");
    let stopped = worker.check(p).verdict.expect_err("it unfolds A");
    assert_eq!(stopped.limit, Some(antt_terms::store::Resource::Body));
}

/// A body is refused that leads back to its definition, also through a later one, or that is out of scope. The definition stays withheld.
#[test]
fn a_body_that_leads_back_to_its_definition_is_refused() {
    let (mut b, a, _) = with_a_body_withheld();
    let later = (b.g.add_definition("later", &[], b.ty(2), b.def(a, &[]))).expect("later");
    let leave = antt_terms::trust::TrustedAdmission::granted_by_the_user();
    let unbound = b.g.terms().add(Tm::Var(antt_terms::syntax::Ix(0)));
    for body in [b.def(a, &[]), b.def(later, &[]), unbound] {
        b.g.give_body(leave, a, body).expect_err("refused");
        assert_eq!(b.g.trust_report().withheld.len(), 1);
    }
}

/// What an earlier gift has walked hides no circle from a later one.
#[test]
fn a_circle_through_two_gifts_is_refused() {
    let (mut b, a, x) = with_a_body_withheld();
    let leave = antt_terms::trust::TrustedAdmission::granted_by_the_user();
    let p = (b.g).prepare_withheld_definition("B", &[], b.ty(2), &[x]);
    let (other, p) = (p.id(), PreparedItem::Def(p));
    let checking = b.g.begin_checking(&[&p]);
    let mut worker = checking.worker(antt_terms::StackBudget::UNLIMITED);
    worker.admit_trusted(leave, p).expect("B");
    drop(worker);
    assert_eq!(b.g.finish_checking(checking), 1);
    let above = |b: &mut B, x, d| b.g.add_definition(x, &[], b.ty(2), b.def(d, &[])).expect(x);
    let record = RecordSig {
        level: antt_terms::level::Level::constant(2),
        fields: vec![("f".into(), b.def(other, &[]))],
        ..crate::common::empty_record("R")
    };
    let record = b.g.add_record(&record).expect("R");
    let record = b.t().add(Tm::RecordTy(record, b.t().level_args(&[])));
    let middle = (b.g.add_definition("middle", &[], b.ty(2), record)).expect("middle");
    let (upper, over_a) = (above(&mut b, "upper", middle), above(&mut b, "over", a));
    let twin = above(&mut b, "twin", middle);
    let both = b.pi("x", b.def(upper, &[]), b.def(twin, &[]));
    b.g.give_body(leave, a, both).expect("a body");
    for to in [a, upper, twin, middle, over_a] {
        (b.g.give_body(leave, other, b.def(to, &[]))).expect_err("it leads back");
    }
    b.g.give_body(leave, other, b.ty(1)).expect("a body");
}

#[test]
#[should_panic(expected = "is not withheld")]
fn a_body_is_given_once() {
    let (mut b, a, _) = with_a_body_withheld();
    let leave = antt_terms::trust::TrustedAdmission::granted_by_the_user();
    b.g.give_body(leave, a, b.ty(1)).expect("a body");
    let _ = b.g.give_body(leave, a, b.ty(0));
}

#[test]
#[should_panic(expected = "is not withheld")]
fn an_axiom_is_given_no_body() {
    let (mut b, _, x) = with_a_body_withheld();
    let leave = antt_terms::trust::TrustedAdmission::granted_by_the_user();
    let _ = b.g.give_body(leave, x, b.ty(0));
}

/// (What the body names could be withdrawn with the group.)
#[test]
#[should_panic(expected = "a group is open")]
fn no_body_is_given_inside_a_group() {
    let (mut b, a, _) = with_a_body_withheld();
    let leave = antt_terms::trust::TrustedAdmission::granted_by_the_user();
    b.g.begin_group();
    let _ = b.g.give_body(leave, a, b.ty(1));
}

#[test]
#[should_panic(expected = "is said to rest on what is not there")]
fn a_withheld_definition_rests_on_earlier_ones_alone() {
    let mut b = B::new();
    let _ = (b.g).prepare_withheld_definition("A", &[], b.ty(2), &[DefId(1 << 20)]);
}

#[test]
#[should_panic(expected = "comes in on trust alone")]
fn a_definition_with_its_body_withheld_is_not_checked() {
    let mut b = B::new();
    let p = b.g.prepare_withheld_definition("A", &[], b.ty(2), &[]);
    let _ = loaded(&mut b.g, [Def(p)]);
}

/// Admission ON TRUST (`antt_terms::trust`): `Worker::admit_trusted` publishes a prepared item
/// untyped — an ILL-TYPED definition (`Type 0 : Type 0`) among them, which is the point —,
/// computes the hashes `check` computes, marks each item `Trusted` where the checked twin is
/// `Checked`, refuses a taken name in `check`'s own words (two globals must never share a name,
/// however the second arrives), and runs the scope pass: a metavariable in a body is refused as
/// a check refuses it. The session counts what it installed on trust.
#[test]
fn admission_on_trust_publishes_unchecked_with_a_checks_hashes_and_refuses_taken_names() {
    use antt_terms::trust::{Admission, TrustedAdmission};
    let leave = TrustedAdmission::granted_by_the_user();
    // the checked twin, for the hashes
    let (iface_a, body_a, hash_nat) = {
        let mut b = B::new();
        let ty1 = b.ty(1);
        let a = b.g.add_definition("A", &[], ty1, b.ty(0)).unwrap();
        let n = b.g.add_data(&nat_sig()).unwrap();
        let d = b.g.def(a).unwrap();
        assert_eq!(d.admission, Admission::Checked);
        (
            b.g.iface_hash(a).unwrap(),
            b.g.body_hash(a).unwrap(),
            b.g.data_hash(n).unwrap(),
        )
    };
    let mut b = B::new();
    let ty1 = b.ty(1);
    let p_a = b.g.prepare_definition("A", &[], ty1, b.ty(0));
    let p_bad = b.g.prepare_definition("Bad", &[], b.ty(0), b.ty(0)); // Type 0 : Type 0
    let p_n = b.g.prepare_data(nat_sig());
    let p_dup = b.g.prepare_definition("A", &[], ty1, b.ty(0));
    let meta = b.t().add(Tm::Meta(MetaId(0)));
    let p_meta = b.g.prepare_definition("M", &[], ty1, meta);
    let (a, bad, n) = (p_a.id(), p_bad.id(), p_n.id());
    let items = vec![
        PreparedItem::Def(p_a),
        PreparedItem::Def(p_bad),
        PreparedItem::Data(p_n),
        PreparedItem::Def(p_dup),
        PreparedItem::Def(p_meta),
    ];
    let refs: Vec<&PreparedItem> = items.iter().collect();
    let before = b.g.admitted_on_trust();
    let checking = b.g.begin_checking(&refs);
    let verdicts: Vec<_> = {
        let mut ck = checking.worker(antt_terms::StackBudget::UNLIMITED);
        items
            .into_iter()
            .map(|p| ck.admit_trusted(leave, p))
            .collect()
    };
    assert!(verdicts[0].is_ok() && verdicts[1].is_ok() && verdicts[2].is_ok());
    assert_eq!(
        kind(verdicts[3].clone().map(|()| 0)),
        ErrorKind::DuplicateDefinition
    );
    let twin = {
        let mut c = B::new();
        let t1 = c.ty(1);
        c.g.add_definition("A", &[], t1, c.ty(0)).unwrap();
        (c.g.add_definition("A", &[], t1, c.ty(0)).unwrap_err()).words()
    };
    assert_eq!(verdicts[3].as_ref().unwrap_err().words(), twin);
    assert_eq!(
        kind(verdicts[4].clone().map(|()| 0)),
        ErrorKind::MetaInKernel,
        "the scope pass runs on a trusted item"
    );
    assert_eq!(b.g.finish_checking(checking), 3);
    assert_eq!(b.g.admitted_on_trust(), before + 3);
    let d = b.g.def(a).unwrap();
    assert_eq!(
        (b.g.iface_hash(a).unwrap(), b.g.body_hash(a).unwrap()),
        (iface_a, body_a)
    );
    assert_eq!(d.admission, Admission::Trusted);
    assert!(d.trace.reads.is_empty());
    assert_eq!(b.g.def(bad).unwrap().admission, Admission::Trusted);
    assert_eq!(b.g.data_hash(n).unwrap(), hash_nat);
    assert_eq!(b.g.data(n).unwrap().admission, Admission::Trusted);
    // a signature whose SHAPE allows no derivation is refused on trust too — nothing could stand
    // in for the declaration — with a message naming that (the check's own refusal of it is
    // whatever the signature check says first)
    let mut shapeless = list_sig(&b, b.ty(0));
    if let FieldSig::Rec { sort, .. } = &mut shapeless.cons[1].fields[1] {
        *sort = 7;
    }
    let p_bad_data = b.g.prepare_data(shapeless);
    assert!(!p_bad_data.derived());
    let items = vec![PreparedItem::Data(p_bad_data)];
    let refs: Vec<&PreparedItem> = items.iter().collect();
    let checking = b.g.begin_checking(&refs);
    let refusal = {
        let mut ck = checking.worker(antt_terms::StackBudget::UNLIMITED);
        items
            .into_iter()
            .map(|p| ck.admit_trusted(leave, p))
            .next()
            .unwrap()
            .unwrap_err()
    };
    assert_eq!(refusal.kind, ErrorKind::InvalidSignature);
    assert!(
        refusal.words().contains("cannot be admitted on trust"),
        "{}",
        refusal.words()
    );
    assert_eq!(b.g.finish_checking(checking), 0);
    // what was admitted on trust is then READ by a checked item like anything else: a later,
    // checked definition of type A (= Type 0) unfolds A and records its body hash
    let a_ty = b.def(a, &[]);
    let nat_ty = b.data_ty_(SortRef { data: n, sort: 0 });
    let u = b.g.add_definition("U", &[], a_ty, nat_ty).unwrap();
    let du = b.g.def(u).unwrap();
    assert_eq!(du.admission, Admission::Checked);
    let unfolded = (du.trace).contains(ItemRef::Def(a), antt_terms::trace::ReadKind::Body);
    assert!(unfolded, "{:?}", du.trace);
}

/// What the session builds in its own arena WHILE a load is being checked survives the load:
/// the driver keeps its writers (checking tasks only read, through snapshots of what was
/// published when the load began), so a term built between `begin_checking` and
/// `finish_checking` keeps its handle and its meaning, unseen by the tasks, and a definition over
/// it — begun during the load, closed after it — is admitted as if it had been built afterward
/// (the surface driver elaborating declaration i+1 while i is checked).
#[test]
fn terms_built_in_the_window_during_a_load_survive_it() {
    let mut b = B::new();
    let ty1 = b.ty(1);
    let p_a = b.g.prepare_definition("A", &[], ty1, b.ty(0));
    let a = p_a.id();
    let items = vec![PreparedItem::Def(p_a)];
    let refs: Vec<&PreparedItem> = items.iter().collect();
    let frozen_len = b.g.terms().len();
    let checking = b.g.begin_checking(&refs);
    // built in the window while A is in flight: the next candidate's type and body
    let ty_next = b.ty(1);
    let body_next = b.ty(0);
    assert!(
        ty_next.index() as usize >= frozen_len && body_next.index() as usize >= frozen_len,
        "the driver numbers on past what it published for the load"
    );
    let before = (b.g.terms().get(ty_next), b.g.terms().get(body_next));
    {
        let mut ck = checking.worker(antt_terms::StackBudget::UNLIMITED);
        for it in items {
            assert!(ck.check(it).verdict.is_ok());
        }
    }
    assert_eq!(b.g.finish_checking(checking), 1);
    assert_eq!(b.g.lookup("A"), Some(a));
    // same handles, same terms
    assert_eq!(
        (b.g.terms().get(ty_next), b.g.terms().get(body_next)),
        before
    );
    assert_eq!(b.g.terms().len(), frozen_len + 2);
    // and the candidate they belong to closes and is admitted like any other
    let n = b.g.add_definition("Next", &[], ty_next, body_next).unwrap();
    assert_eq!(n.0, a.0 + 1);
    // a body mentioning A, built in a second load's window, likewise
    let p_c = b.g.prepare_definition("C", &[], ty1, b.ty(0));
    let items = vec![PreparedItem::Def(p_c)];
    let refs: Vec<&PreparedItem> = items.iter().collect();
    let checking = b.g.begin_checking(&refs);
    let use_a = b.def(a, &[]);
    {
        let mut ck = checking.worker(antt_terms::StackBudget::UNLIMITED);
        for it in items {
            assert!(ck.check(it).verdict.is_ok());
        }
    }
    assert_eq!(b.g.finish_checking(checking), 1);
    let d = b.g.add_definition("D", &[], ty1, use_a).unwrap();
    assert_eq!(b.g.lookup("D"), Some(d));
}

/// A two-phase load decides shared constructor names as the one-shot doors do
/// (`docs/kernel/signatures.md`, "Names"), by FILE order whatever order items are checked in: two
/// declarations sharing `zero` are both admitted and a definition `zero` after them is the
/// duplicate; a definition `zero` BEFORE a declaration with a constructor `zero` is admitted
/// and the declaration refused — the board tells definition, sort and record names (which
/// exclude everything) from constructor names (which exclude only those and their own
/// declaration's).
#[test]
fn a_load_decides_shared_constructor_names_by_file_order() {
    let check_reversed = |b: &mut B, items: Vec<PreparedItem>| {
        let refs: Vec<&PreparedItem> = items.iter().collect();
        let checking = b.g.begin_checking(&refs);
        let verdicts: Vec<ErrorKind> = {
            let mut ck = checking.worker(antt_terms::StackBudget::UNLIMITED);
            let mut v: Vec<_> = items
                .into_iter()
                .rev()
                .map(|p| match ck.check(p).verdict {
                    Ok(()) => ErrorKind::Internal, // stands for "admitted" below
                    Err(e) => e.kind,
                })
                .collect();
            v.reverse();
            v
        };
        let installed = b.g.finish_checking(checking);
        (verdicts, installed)
    };
    const OK: ErrorKind = ErrorKind::Internal;
    // ℕ, Bin (both with `zero`), then a definition `zero`
    let mut b = B::new();
    let p_nat = b.g.prepare_data(nat_sig());
    let p_bin = b.g.prepare_data(bin_sig());
    let p_def = b.g.prepare_definition("zero", &[], b.ty(1), b.ty(0));
    let (verdicts, installed) = check_reversed(
        &mut b,
        vec![
            PreparedItem::Data(p_nat),
            PreparedItem::Data(p_bin),
            PreparedItem::Def(p_def),
        ],
    );
    assert_eq!(verdicts, vec![OK, OK, ErrorKind::DuplicateDefinition]);
    assert_eq!(installed, 2);
    assert_eq!(b.g.cons_named("zero").len(), 2);
    assert!(b.g.lookup("zero").is_none());
    // once installed, the second `zero` prints by its sort (the in-flight case — the board's
    // declared names — is exercised through a load's error text in antt-text's tests and by
    // `an_error_printed_during_a_declarations_own_check_sees_its_constructors` in tests/data.rs)
    let bzero = ConRef {
        data: b.g.cons_named("zero")[1].data,
        con: 0,
    };
    assert_eq!(
        antt_text::print::Printer::of(&b.g, antt_terms::StackBudget::UNLIMITED)
            .term(&[], b.con(bzero, &[])),
        "Bin.zero"
    );
    // a definition `zero` FIRST, then ℕ: the declaration is the duplicate, although checked first
    let mut b = B::new();
    let p_def = b.g.prepare_definition("zero", &[], b.ty(1), b.ty(0));
    let p_nat = b.g.prepare_data(nat_sig());
    let (verdicts, installed) = check_reversed(
        &mut b,
        vec![PreparedItem::Def(p_def), PreparedItem::Data(p_nat)],
    );
    assert_eq!(verdicts, vec![OK, ErrorKind::DuplicateDefinition]);
    assert_eq!(installed, 1);
    assert!(b.g.lookup("zero").is_some() && b.g.cons_named("zero").is_empty());
    // and the one-shot doors agree on both files
    let mut b = B::new();
    b.g.add_data(&nat_sig()).unwrap();
    b.g.add_data(&bin_sig()).unwrap();
    assert_eq!(
        kind(b.g.add_definition("zero", &[], b.ty(1), b.ty(0))),
        ErrorKind::DuplicateDefinition
    );
    let mut b = B::new();
    b.g.add_definition("zero", &[], b.ty(1), b.ty(0)).unwrap();
    assert_eq!(
        kind(b.g.add_data(&nat_sig())),
        ErrorKind::DuplicateDefinition
    );
}

/// Phase B through the board: items checked — in any order their mentions allow — by a
/// worker, published into the board as they pass, and installed into the session
/// in file order afterward; the session's arena appendable throughout.
#[test]
fn the_board_admits_in_any_admissible_order_and_installs_in_file_order() {
    let mut b = B::new();
    let ty1 = b.ty(1);
    let p_a = b.g.prepare_definition("A", &[], ty1, b.ty(0));
    let p_b =
        b.g.prepare_definition("B", &[], b.ty(1), b.def(p_a.id(), &[]));
    let p_c = b.g.prepare_definition("C", &[], ty1, b.ty(0)); // independent of A and B
    let (a, bb, c) = (p_a.id(), p_b.id(), p_c.id());
    let items = vec![
        PreparedItem::Def(p_a),
        PreparedItem::Def(p_b),
        PreparedItem::Def(p_c),
    ];
    let refs: Vec<&PreparedItem> = items.iter().collect();
    let checking = b.g.begin_checking(&refs);
    {
        let mut ck = checking.worker(antt_terms::StackBudget::UNLIMITED);
        let mut it = items.into_iter();
        let (ia, ib, ic) = (it.next().unwrap(), it.next().unwrap(), it.next().unwrap());
        // C first (it mentions nothing), then A, then B (which mentions A)
        assert!(ck.check(ic).verdict.is_ok());
        assert!(ck.check(ia).verdict.is_ok());
        assert!(ck.check(ib).verdict.is_ok());
    }
    assert!(
        b.g.lookup("A").is_none(),
        "nothing is installed before finish"
    );
    assert_eq!(b.g.finish_checking(checking), 3);
    assert_eq!(b.g.lookup("A"), Some(a));
    assert_eq!(b.g.lookup("B"), Some(bb));
    assert_eq!(b.g.lookup("C"), Some(c));
    // the arena is the session's again: a one-shot admission closes its block as before
    let d = b.g.add_definition("D", &[], ty1, b.def(a, &[])).unwrap();
    assert_eq!(d.0, c.0 + 1);
}

/// Installation stops at the first item not admitted; the rest of the board's ids are spent;
/// a duplicate among the load's items is the LATER one's error whatever order they are checked.
#[test]
fn installation_stops_at_the_first_failure_and_duplicates_are_decided_by_file_order() {
    let mut b = B::new();
    let ty1 = b.ty(1);
    let p_a = b.g.prepare_definition("A", &[], ty1, b.ty(0));
    let p_bad = b.g.prepare_definition("Bad", &[], b.ty(0), b.ty(0)); // Type 0 : Type 0 — no
    let p_c = b.g.prepare_definition("C", &[], ty1, b.ty(0));
    let p_dup = b.g.prepare_definition("A", &[], ty1, b.ty(0)); // A again
    let (c, dup) = (p_c.id(), p_dup.id());
    let items = vec![
        PreparedItem::Def(p_a),
        PreparedItem::Def(p_bad),
        PreparedItem::Def(p_c),
        PreparedItem::Def(p_dup),
    ];
    let refs: Vec<&PreparedItem> = items.iter().collect();
    let checking = b.g.begin_checking(&refs);
    let verdicts: Vec<_> = {
        let mut ck = checking.worker(antt_terms::StackBudget::UNLIMITED);
        // last to first
        let mut v: Vec<_> = items
            .into_iter()
            .rev()
            .map(|p| ck.check(p).verdict)
            .collect();
        v.reverse();
        v
    };
    assert!(verdicts[0].is_ok());
    assert_eq!(
        kind(verdicts[1].clone().map(|()| 0)),
        ErrorKind::TypeMismatch
    );
    assert!(verdicts[2].is_ok(), "C is admitted on its own merits");
    assert_eq!(
        kind(verdicts[3].clone().map(|()| 0)),
        ErrorKind::DuplicateDefinition,
        "the second A, although it was checked first"
    );
    // only A is installed: Bad failed, and nothing after it counts
    assert_eq!(b.g.finish_checking(checking), 1);
    assert!(b.g.lookup("A").is_some());
    assert!(b.g.lookup("C").is_none());
    // the load's ids past A are spent, that of C, which was admitted, among them: the next item
    // gets the id after the load's last, and a term that names C's is refused
    let p_next = b.g.prepare_definition("Next", &[], ty1, b.ty(0));
    assert_eq!(p_next.id().0, dup.0 + 1);
    loaded(&mut b.g, [Def(p_next)]).unwrap();
    assert!(b.g.def(c).is_none());
    assert_eq!(
        kind(b.g.add_definition("E", &[], b.ty(1), b.def(c, &[]))),
        ErrorKind::UnknownDefinition
    );
}
