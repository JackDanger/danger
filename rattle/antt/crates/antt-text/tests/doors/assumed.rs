// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A definition admitted WITHOUT a body (`Globals::add_assumed_definition`, the door by which an axiom, or a
//! declaration with holes under `antt check --allow-holes`, is checked and goes in; docs/kernel/interface.md): it is typed by
//! its declared type, unfolds to nothing, and is convertible with itself at the same level
//! arguments and with nothing else — the variable rule. Nothing admitted AGAINST it can depend
//! on a body it does not have, which is what makes such an admission survive any later body.

use crate::build::*;
use crate::data::nat;
use antt_terms::error::ErrorKind;
use antt_terms::globals::DefBody;
use antt_terms::syntax::ConRef;

/// `k : ℕ` assumed, and ℕ's constructors.
struct Setup {
    b: B,
    nat: TmId,
    zero: ConRef,
    suc: ConRef,
    k: DefId,
}

fn setup() -> Setup {
    let mut b = B::new();
    let (sort, zero, suc) = nat(&mut b);
    let nat = b.t().add(Tm::DataTy(sort, b.t().level_args(&[])));
    let k =
        b.g.add_assumed_definition("k", &[], nat)
            .expect("ℕ is a type");
    Setup {
        b,
        nat,
        zero,
        suc,
        k,
    }
}

#[test]
fn an_assumed_definition_is_published_without_a_body_and_typed_by_its_type() {
    let mut s = setup();
    let def = s.b.g.def(s.k).expect("published");
    assert_eq!(def.body, DefBody::Assumed);
    assert!(
        def.mentions.is_empty()
            || def
                .mentions
                .iter()
                .all(|m| !matches!(m, antt_terms::globals::ItemRef::Def(d) if *d == s.k))
    );
    // a reference to it infers the declared type: `suc k : ℕ` is admitted
    let suc_k = s.b.con(s.suc, &[s.b.def(s.k, &[])]);
    s.b.g
        .add_definition("sucK", &[], s.nat, suc_k)
        .expect("suc k : ℕ");
}

#[test]
fn the_type_of_an_assumed_definition_is_checked() {
    let mut b = B::new();
    let (_, zero, _) = nat(&mut b);
    // `zero` is not a type
    let not_a_type = b.con(zero, &[]);
    assert_eq!(
        b.g.add_assumed_definition("bad", &[], not_a_type)
            .map_err(|e| e.kind),
        Err(ErrorKind::CannotInfer)
    );
    // nothing was published under the name
    assert!(b.g.lookup("bad").is_none());
    // and a duplicate name is refused like any definition's
    let ty0 = b.ty(0);
    b.g.add_assumed_definition("A", &[], ty0)
        .expect("Type 0 is a type");
    assert_eq!(
        b.g.add_assumed_definition("A", &[], ty0)
            .map_err(|e| e.kind),
        Err(ErrorKind::DuplicateDefinition)
    );
}

#[test]
fn an_assumed_type_former_is_a_type() {
    // A : Type 0 assumed; idA : (x : A) → A := λ x. x checks; two variables of type A compare
    // by the variable rule under it
    let mut b = B::new();
    let a = b.g.add_assumed_definition("A", &[], b.ty(0)).unwrap();
    let a_ty = b.def(a, &[]);
    let id_ty = b.pi("x", a_ty, a_ty);
    let id_body = b.lam("x", b.v(0));
    b.g.add_definition("idA", &[], id_ty, id_body)
        .expect("λ x. x : A → A");
    // but A is not, say, a function type: applying an x : A is rejected
    let bad_ty = b.pi("x", a_ty, a_ty);
    let bad = b.lam("x", b.app(b.v(0), b.v(0)));
    assert_eq!(
        b.g.add_definition("bad", &[], bad_ty, bad)
            .map_err(|e| e.kind),
        Err(ErrorKind::ExpectedFunction)
    );
}

/// `Globals::prepare_assumed_definition` is the first half of the same door. Through each door that
/// takes a prepared definition (a load's check, a load's admission on trust)
/// what is installed has no body, a later item of the same load is checked against its type, and
/// the session's trust report lists it under `assumed` exactly as it lists
/// `add_assumed_definition`'s; the one admitted on trust is under `on_trust` too.
#[test]
fn a_prepared_assumed_definition_is_an_assumption_at_every_door() {
    use antt_terms::globals::PreparedItem;
    use antt_terms::trust::{Admission, TrustedAdmission};
    let mut s = setup();
    let g = &mut s.b.g;
    // a load: `two : ℕ` assumed, and `sucTwo : ℕ = suc two` checked against it
    let two = g.prepare_assumed_definition("two", &[], s.nat);
    let two_id = two.id();
    let suc_two = {
        let t = g.terms();
        let two_tm = t.add(Tm::Def(two_id, t.level_args(&[])));
        t.add(Tm::Con(s.suc, t.args(&[two_tm])))
    };
    let user = g.prepare_definition("sucTwo", &[], s.nat, suc_two);
    let items = [PreparedItem::Def(two), PreparedItem::Def(user)];
    let checking = g.begin_checking(&items.iter().collect::<Vec<_>>());
    for item in items {
        let out = checking
            .worker(antt_terms::StackBudget::UNLIMITED)
            .check(item);
        out.verdict.expect("both check");
    }
    assert_eq!(g.finish_checking(checking), 2);
    // a load on trust
    let three = PreparedItem::Def(g.prepare_assumed_definition("three", &[], s.nat));
    let three_id = match three.item() {
        antt_terms::globals::ItemRef::Def(d) => d,
        _ => unreachable!(),
    };
    let checking = g.begin_checking(&[&three]);
    checking
        .worker(antt_terms::StackBudget::UNLIMITED)
        .admit_trusted(TrustedAdmission::granted_by_the_user(), three)
        .expect("admitted on trust");
    assert_eq!(g.finish_checking(checking), 1);
    for (id, admission) in [(two_id, Admission::Assumed), (three_id, Admission::Trusted)] {
        let def = g.def(id).expect("installed");
        assert_eq!((def.body, def.admission), (DefBody::Assumed, admission));
    }
    let report = g.trust_report();
    let names = |l: &[std::sync::Arc<str>]| l.iter().map(|n| n.to_string()).collect::<Vec<_>>();
    // (`k` and `n` are `setup`'s, through `add_assumed_definition`)
    assert_eq!(names(&report.assumed), ["k", "two", "three"]);
    assert_eq!(names(&report.on_trust), ["three"]);
}

/// Its type is checked as that door's is: what is not a type is refused, and nothing is installed.
#[test]
fn the_type_of_a_prepared_assumed_definition_is_checked() {
    let mut s = setup();
    let not_a_type = s.b.con(s.zero, &[]);
    let p = s.b.g.prepare_assumed_definition("bad", &[], not_a_type);
    assert_eq!(
        common::loaded(&mut s.b.g, [antt_terms::globals::PreparedItem::Def(p)]).map_err(|e| e.kind),
        Err(ErrorKind::CannotInfer)
    );
    assert!(s.b.g.lookup("bad").is_none());
}
