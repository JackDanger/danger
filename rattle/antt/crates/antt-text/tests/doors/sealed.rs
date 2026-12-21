// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sealed constants and proposition symbols at the kernel's doors (`docs/kernel/sealed.md`). What the
//! rules accept and refuse of a text is held by `fixtures/{accept,reject}/sealed`; here stands what
//! only a Rust caller can try.

use crate::build::*;
use crate::data::nat;
use antt_terms::error::ErrorKind;
use antt_terms::globals::{DefBody, ItemRef, PreparedItem, TaskCost};
use antt_terms::interval::{Clause, CofVar};
use antt_terms::syntax::ConRef;
use antt_terms::trust::{Admission, TrustedAdmission};

/// `symbol υf`, `δf : ℕ → ℕ = λ n. suc n` and `sealed f : Sub (ℕ → ℕ) [Υ υf ↦ δf]`.
struct Setup {
    b: B,
    nat: TmId,
    zero: ConRef,
    suc: ConRef,
    sym: DefId,
    body: DefId,
    f: DefId,
}

impl Setup {
    fn symbol(&self) -> TmId {
        self.b.t().add(Tm::CofSym(self.sym))
    }
    /// `Sub a [phi ↦ u]`
    fn sub(&self, a: TmId, phi: TmId, u: TmId) -> TmId {
        self.b.t().add(Tm::SubTy(a, phi, u))
    }
    /// A reference to `f`: it is read as `out_s` of the constant, and has the type `ℕ → ℕ`.
    fn mention(&self) -> TmId {
        self.b.def(self.f, &[])
    }
    fn seal(&mut self, name: &str, ty: TmId) -> Result<DefId, ErrorKind> {
        let sealed = (self.b.g).add_sealed_definition(&mut TaskCost::default(), name, &[], ty);
        sealed.map_err(|e| e.kind)
    }
}

fn setup() -> Setup {
    let mut b = B::new();
    let (sort, zero, suc) = nat(&mut b);
    let nat = b.t().add(Tm::DataTy(sort, b.t().level_args(&[])));
    let arrow = b.pi("_", nat, nat);
    let suc_n = b.con(suc, &[b.v(0)]);
    let top = b.t().add(Tm::CofTop);
    let sym = (b.g.add_symbol(&mut TaskCost::default(), "υf", top)).expect("υf");
    let body = (b.g.add_definition("δf", &[], arrow, b.lam("n", suc_n))).expect("δf");
    let mut s = Setup {
        b,
        nat,
        zero,
        suc,
        sym,
        body,
        f: DefId(u32::MAX),
    };
    let ty = s.sub(arrow, s.symbol(), s.b.def(body, &[]));
    s.f = s.seal("f", ty).expect("f");
    s
}

fn names(l: &[std::sync::Arc<str>]) -> Vec<String> {
    l.iter().map(|n| n.to_string()).collect()
}

#[test]
fn a_sealed_constant_has_no_body_and_the_trust_report_does_not_name_it() {
    let mut s = setup();
    let def = s.b.g.def(s.f).expect("published");
    assert_eq!(
        (def.body, def.admission),
        (DefBody::Sealed, Admission::Checked)
    );
    // (a symbol in a face is a mention of its declaration)
    let by_its_symbol = s.sub(s.nat, s.symbol(), s.b.con(s.zero, &[]));
    let c = s.seal("c", by_its_symbol).expect("c");
    assert!(
        s.b.g
            .def(c)
            .expect("c")
            .mentions
            .contains(&ItemRef::Def(s.sym))
    );
    let report = s.b.g.trust_report();
    assert!(report.is_clean_under::<Decides>(), "{report:?}");
}

/// An item that looks through `f` by way of another definition's body depends on `f`'s face and term, which only
/// `f`'s INTERFACE holds: its body's hash is a fixed marker, and `g`'s body names `f` alone. So the look records an
/// interface read of `f`, though `via` does not name it.
#[test]
fn a_look_through_a_reference_reads_the_constants_interface() {
    let mut s = setup();
    let arrow = s.b.pi("_", s.nat, s.nat);
    let call_f = s.b.app(s.mention(), s.b.v(0));
    let g = (s.b.g.add_definition("g", &[], arrow, s.b.lam("n", call_f))).expect("g");
    // `via : [Υ υf] → Path ℕ (g zero) (suc zero)`, by reflexivity
    let t = s.b.app(s.b.def(g, &[]), s.b.con(s.zero, &[]));
    let one = s.b.con(s.suc, &[s.b.con(s.zero, &[])]);
    let ts = s.b.t();
    let path = ts.pathp(ts.name("_"), s.nat, t, one);
    let ty = s.b.pi("_", ts.add(Tm::PrfType(s.symbol())), path);
    let refl = ts.add(Tm::ExtLam(ts.name("_"), one));
    let via = (s.b.g).add_definition("via", &[], ty, ts.add(Tm::LamP(s.symbol(), refl)));
    let trace = &s.b.g.def(via.expect("via")).expect("admitted").trace;
    assert!(trace.reads.iter().any(|r| {
        r.kind == antt_terms::trace::ReadKind::Interface
            && s.b.g.items().name_of(r.item()).is_some_and(|n| &**n == "f")
    }));
}

/// The shape rule at every door, on trust too, where nothing is typed.
#[test]
fn every_door_holds_a_sealed_constant_to_the_shape_rule() {
    let mut s = setup();
    let zero = s.b.con(s.zero, &[]);
    let ts = s.b.t();
    let (top, bot, sym) = (ts.add(Tm::CofTop), ts.add(Tm::CofBot), s.symbol());
    let (i0, empty) = (ts.add(Tm::I0), ts.add(Tm::Sys(ts.args(&[]))));
    let or = ts.add(Tm::CofOr(sym, top));
    let bad = [
        ("no subtype", s.nat),
        ("⊥", s.sub(s.nat, bot, empty)),
        ("an equation", s.sub(s.nat, ts.add(Tm::CofEq(i0, i0)), zero)),
        ("∨", s.sub(s.nat, or, zero)),
        ("∨ under ∧", s.sub(s.nat, ts.add(Tm::CofAnd(or, sym)), zero)),
        (
            "∨ under ∧, on the right",
            s.sub(s.nat, ts.add(Tm::CofAnd(sym, or)), zero),
        ),
    ];
    for (what, ty) in bad {
        assert_eq!(s.seal("bad", ty), Err(ErrorKind::InvalidSeal), "{what}");
        let p = s.b.g.prepare_sealed_definition("bad", &[], ty);
        let checked = common::loaded(&mut s.b.g, [PreparedItem::Def(p)]).map_err(|e| e.kind);
        assert_eq!(checked, Err(ErrorKind::InvalidSeal), "{what}");
        let p = PreparedItem::Def(s.b.g.prepare_sealed_definition("bad", &[], ty));
        let checking = s.b.g.begin_checking(&[&p]);
        let on_trust = (checking.worker(antt_terms::StackBudget::UNLIMITED))
            .admit_trusted(TrustedAdmission::granted_by_the_user(), p);
        assert_eq!(
            on_trust.map_err(|e| e.kind),
            Err(ErrorKind::InvalidSeal),
            "{what}"
        );
        assert_eq!(s.b.g.finish_checking(checking), 0);
        assert!(s.b.g.lookup("bad").is_none());
    }
    let both =
        s.b.t()
            .add(Tm::CofAnd(s.b.t().add(Tm::CofAnd(sym, top)), sym));
    let good = s.sub(s.nat, both, zero);
    s.seal("good", good).expect("symbols, ⊤ and ∧");
}

/// One installed on trust is listed as on trust, and the report is not clean.
#[test]
fn a_sealed_constant_on_trust_counts_against_a_clean_report() {
    let mut s = setup();
    let ty = s.b.g.def(s.f).expect("f").ty;
    let p = PreparedItem::Def(s.b.g.prepare_sealed_definition("f2", &[], ty));
    let checking = s.b.g.begin_checking(&[&p]);
    (checking.worker(antt_terms::StackBudget::UNLIMITED))
        .admit_trusted(TrustedAdmission::granted_by_the_user(), p)
        .expect("well scoped, and of the shape");
    assert_eq!(s.b.g.finish_checking(checking), 1);
    let report = s.b.g.trust_report();
    assert!(!report.is_clean_under::<Decides>());
    assert_eq!(names(&report.on_trust), ["f2"]);
}

/// The scope pass: after `Υ` stands a symbol that is declared. Tried with the first id that names
/// nothing and with a far one, at each door, on trust too, and in a dead position.
#[test]
fn the_scope_pass_refuses_a_symbol_that_is_not_declared() {
    let mut s = setup();
    let zero = s.b.con(s.zero, &[]);
    let unknown = Some(ErrorKind::UnknownDefinition);
    for of in [DefId(s.b.g.defs().len() as u32), DefId(9999)] {
        let ts = s.b.t();
        let sym = ts.add(Tm::CofSym(of));
        let ty = s.b.pi("_", ts.add(Tm::PrfType(sym)), s.nat);
        let body = ts.add(Tm::LamP(sym, zero));
        let door = s.b.g.add_definition("bad", &[], ty, body);
        assert_eq!(door.err().map(|e| e.kind), unknown);
        let sealed = s.sub(s.nat, sym, zero);
        assert_eq!(s.seal("bad", sealed).err(), unknown);
        let p = PreparedItem::Def(s.b.g.prepare_definition("bad", &[], ty, body));
        let checking = s.b.g.begin_checking(&[&p]);
        let on_trust = (checking.worker(antt_terms::StackBudget::UNLIMITED))
            .admit_trusted(TrustedAdmission::granted_by_the_user(), p);
        assert_eq!(on_trust.err().map(|e| e.kind), unknown);
        assert_eq!(s.b.g.finish_checking(checking), 0);
        // `hcom 0 1 ℕ [0 = 1 ↦ z. λ[Υ #of]. zero] zero`: the tube is dead, and is walked all the same
        let ts = s.b.t();
        let (i0, i1) = (ts.add(Tm::I0), ts.add(Tm::I1));
        let tube = ts.add(Tm::Bind(ts.name("z"), body));
        let never = ts.add(Tm::CofEq(i0, i1));
        let dead = ts.add(Tm::HCom(ts.args(&[i0, i1, s.nat, zero, never, tube])));
        let door = s.b.g.add_definition("bad", &[], s.nat, dead);
        assert_eq!(door.err().map(|e| e.kind), unknown);
    }
    // (`Υ` stands before a declared symbol's name alone: a definition has none, nor has a sealed constant)
    for of in [s.body, s.f] {
        let under_it = s.sub(s.nat, s.b.t().add(Tm::CofSym(of)), zero);
        let refused = Some(ErrorKind::ExpectedCofibration);
        assert_eq!(s.seal("bad", under_it).err(), refused);
    }
    // (and a symbol's name is no term)
    let as_a_term = s.b.g.add_definition("bad", &[], s.nat, s.b.def(s.sym, &[]));
    assert_eq!(
        as_a_term.err().map(|e| e.kind),
        Some(ErrorKind::ExpectedCofibration)
    );
}

/// The check of an item that mentions `f` with nothing assumed reads nothing of `δf`; one that assumes
/// the symbol and computes reads its body. Its interface it does not read: its text does not name `δf`, the type
/// that it computes at is `f`'s, whose interface it has read, and evaluation goes by the body alone.
#[test]
fn no_body_is_read_across_a_seal() {
    let mut s = setup();
    let read = |s: &Setup, d: DefId| {
        let trace = &s.b.g.def(d).expect("admitted").trace;
        let of = |kind| {
            (trace.reads.iter()).any(|r| {
                r.kind == kind
                    && s.b
                        .g
                        .items()
                        .name_of(r.item())
                        .is_some_and(|n| &**n == "δf")
            })
        };
        (
            of(antt_terms::trace::ReadKind::Interface),
            of(antt_terms::trace::ReadKind::Body),
        )
    };
    let t = s.b.app(s.mention(), s.b.con(s.zero, &[]));
    let shut = s.b.g.add_definition("shut", &[], s.nat, t).expect("shut");
    // (the reference carries nothing, so nothing of `δf` is read, not even its interface)
    assert_eq!(read(&s, shut), (false, false));
    let one = s.b.con(s.suc, &[s.b.con(s.zero, &[])]);
    let ts = s.b.t();
    let path = ts.pathp(ts.name("_"), s.nat, t, one);
    let ty = s.b.pi("_", ts.add(Tm::PrfType(s.symbol())), path);
    let refl = ts.add(Tm::ExtLam(ts.name("_"), one));
    let open = (s.b.g).add_definition("open", &[], ty, ts.add(Tm::LamP(s.symbol(), refl)));
    assert_eq!(read(&s, open.expect("open")), (false, true));
}

/// `symbol υk ≤ Υ υf` and `symbol υm ≤ Υ υk` (`docs/kernel/sealed.md`, "The symbol").
fn chain(s: &mut Setup) -> (DefId, DefId) {
    let under = |s: &mut Setup, name: &str, bound: DefId| {
        let bound = s.b.t().add(Tm::CofSym(bound));
        let declared = s.b.g.add_symbol(&mut TaskCost::default(), name, bound);
        declared.expect("declared")
    };
    let k = under(s, "υk", s.sym);
    (k, under(s, "υm", k))
}

/// The solver by itself knows no order: a branch that was not closed holds less, never more.
#[test]
fn a_branch_that_was_not_closed_holds_the_symbol_alone() {
    let mut s = setup();
    let (k, _) = chain(&mut s);
    let clause = Clause::default().with_var(CofVar::Symbol(k));
    let antt_terms::interval::Holds::Under(open) =
        antt_terms::interval::Cof::top(antt_terms::interval::ILvl(0)).clause(&clause)
    else {
        unreachable!("a symbol is neither true nor false at the top")
    };
    assert!(open.var_holds(CofVar::Symbol(k)));
    assert!(!open.var_holds(CofVar::Symbol(s.sym)));
}

/// Each door holds a symbol's bound to the scope pass and to the shape rule's grammar, on trust too: a symbol that is
/// not declared yet (its own id is the first such), a definition's id after `Υ`, and `⊥`.
#[test]
fn every_door_holds_a_symbols_bound_to_the_scope_pass_and_the_shape_rule() {
    let mut s = setup();
    let own = DefId(s.b.g.defs().len() as u32);
    let bad = [
        (Tm::CofSym(own), ErrorKind::UnknownDefinition),
        (Tm::CofSym(s.body), ErrorKind::ExpectedCofibration),
        (Tm::CofBot, ErrorKind::InvalidSeal),
    ];
    for (bound, kind) in bad {
        let bound = s.b.t().add(bound);
        let door = s.b.g.add_symbol(&mut TaskCost::default(), "bad", bound);
        assert_eq!(door.err().map(|e| e.kind), Some(kind));
        let p = s.b.g.prepare_symbol("bad", bound);
        let checked = common::loaded(&mut s.b.g, [PreparedItem::Def(p)]);
        assert_eq!(checked.err().map(|e| e.kind), Some(kind));
        let p = PreparedItem::Def(s.b.g.prepare_symbol("bad", bound));
        let checking = s.b.g.begin_checking(&[&p]);
        let on_trust = (checking.worker(antt_terms::StackBudget::UNLIMITED))
            .admit_trusted(TrustedAdmission::granted_by_the_user(), p);
        assert_eq!(on_trust.err().map(|e| e.kind), Some(kind));
        assert_eq!(s.b.g.finish_checking(checking), 0);
    }
}
