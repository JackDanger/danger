// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a check is recorded to have read, the blocks of terms that items own, and the content hashes.

use crate::build::*;
use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::globals::ItemRef;
use antt_terms::level::Level;
use antt_terms::syntax::{ConRef, DefId, SortRef, Tm, TmId};
use antt_terms::trace::ReadKind;

struct N {
    b: B,
    nat: SortRef,
    zero: ConRef,
    suc: ConRef,
    add: DefId,
}

fn nat_session() -> N {
    let mut b = B::new();
    let sig = DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        sorts: vec![SortSig {
            name: "ℕ".into(),
            indices: vec![],
        }],
        cons: vec![
            ConSig {
                name: "zero".into(),
                fields: vec![],
                sort: 0,
                target_indices: vec![],
                dims: vec![],
                boundary: vec![],
            },
            ConSig {
                name: "suc".into(),
                fields: vec![FieldSig::Rec {
                    name: "n".into(),
                    doms: vec![],
                    sort: 0,
                    indices: vec![],
                }],
                sort: 0,
                target_indices: vec![],
                dims: vec![],
                boundary: vec![],
            },
        ],
    };
    let d = b.g.add_data(&sig).unwrap();
    let (nat, zero, suc) = (
        SortRef { data: d, sort: 0 },
        ConRef { data: d, con: 0 },
        ConRef { data: d, con: 1 },
    );
    let nat_ty = {
        let ls = b.t().level_args(&[]);
        b.t().add(Tm::DataTy(nat, ls))
    };
    let elim = {
        let ls = b.t().level_args(&[b.t().level(Level::constant(0))]);
        b.t().add(Tm::Elim(nat, ls))
    };
    let motive = b.lam("_", nat_ty);
    let suc_ih = {
        let a = b.t().args(&[b.v(0)]);
        b.t().add(Tm::Con(suc, a))
    };
    let step = b.lams(&["k", "ih"], suc_ih);
    let add_body = b.lams(&["m", "n"], b.apps(elim, &[motive, b.v(0), step, b.v(1)]));
    let add =
        b.g.add_definition(
            "add",
            &[],
            b.pi("_", nat_ty, b.pi("_", nat_ty, nat_ty)),
            add_body,
        )
        .unwrap();
    N {
        b,
        nat,
        zero,
        suc,
        add,
    }
}

impl N {
    fn ty(&self) -> TmId {
        let ls = self.b.t().level_args(&[]);
        self.b.t().add(Tm::DataTy(self.nat, ls))
    }
    fn num(&self, n: u32) -> TmId {
        let mut t = {
            let a = self.b.t().args(&[]);
            self.b.t().add(Tm::Con(self.zero, a))
        };
        for _ in 0..n {
            let a = self.b.t().args(&[t]);
            t = self.b.t().add(Tm::Con(self.suc, a));
        }
        t
    }
    /// EqN a b = (P : ℕ → Type 0) → P a → P b, and its proof λ P p. p (checks iff a ≡ b)
    fn eqn(&self, a: TmId, c: TmId) -> TmId {
        let b = &self.b;
        b.pi(
            "P",
            b.pi("_", self.ty(), b.ty(0)),
            b.pi("_", b.app(b.v(0), a), b.app(b.v(1), c)),
        )
    }
    fn refl(&self) -> TmId {
        self.b.lams(&["P", "p"], self.b.v(0))
    }
}

/// A refusal says what its check read, and one that no check gave says nothing.
#[test]
fn a_refusal_says_what_its_check_read() {
    let mut s = nat_session();
    let two = s.b.g.add_definition("two", &[], s.ty(), s.num(2)).unwrap();
    let sum =
        s.b.apps(s.b.def(s.add, &[]), &[s.b.def(two, &[]), s.b.def(two, &[])]);
    let stmt = s.eqn(sum, s.num(5));
    let no = s.b.g.add_definition("pf", &[], stmt, s.refl()).unwrap_err();
    for unfolded in [two, s.add] {
        assert!(no.reads().contains(ItemRef::Def(unfolded), ReadKind::Body));
    }
    let usual = s.b.g.limits();
    let read_under = |steps: u64| {
        s.b.g.set_limits(usual.with_max_steps(steps));
        let stopped = s.b.g.add_definition("pf", &[], stmt, s.refl()).unwrap_err();
        stopped.limit.is_some() && (stopped.reads()).contains(ItemRef::Def(s.add), ReadKind::Body)
    };
    assert!((1..1000).any(read_under), "so does a stop at a limit");
    s.b.g.set_limits(usual);
    let taken = s.b.g.add_definition("two", &[], s.ty(), s.num(2));
    assert!(taken.unwrap_err().reads().reads.is_empty());
}

/// Sharper precision: a definition mentioned under a binder that checking never
/// enters is an interface read, not a look-through; a data type mentioned only in a type is an
/// interface read.
#[test]
fn mentions_are_not_look_throughs() {
    let mut s = nat_session();
    let nat_ty = s.ty();
    let two = s.b.g.add_definition("two", &[], nat_ty, s.num(2)).unwrap();
    // k = λ x. two : ℕ → ℕ — two is mentioned, its type read, its body never needed
    let k =
        s.b.g
            .add_definition(
                "k",
                &[],
                s.b.pi("_", nat_ty, nat_ty),
                s.b.lam("x", s.b.def(two, &[])),
            )
            .unwrap();
    let t = &s.b.g.def(k).unwrap().trace;
    assert!(t.contains(ItemRef::Def(two), ReadKind::Interface));
    assert!(!t.contains(ItemRef::Def(two), ReadKind::Body));
    assert!(t.contains(ItemRef::Data(s.nat.data), ReadKind::Interface));
}

/// Per-definition term blocks (parallelism.md): the admitted items' blocks are disjoint ranges of
/// the arena, in the order of admission. What an item reaches lies below its block's end: a subterm
/// shared across definitions by handle stays where it was first written.
#[test]
fn admitted_items_own_disjoint_term_blocks() {
    let mut s = nat_session();
    let nat_ty = s.ty(); // ONE handle, reused below by several definitions
    let two = s.b.g.add_definition("two", &[], nat_ty, s.num(2)).unwrap();
    let four_tm =
        s.b.apps(s.b.def(s.add, &[]), &[s.b.def(two, &[]), s.b.def(two, &[])]);
    let four = s.b.g.add_definition("four", &[], nat_ty, four_tm).unwrap();
    let pf =
        s.b.g
            .add_definition("pf", &[], s.eqn(s.b.def(four, &[]), s.num(4)), s.refl())
            .unwrap();
    let mut prev_end = 0;
    // the data declaration's block comes first
    let db = s.b.g.data(s.nat.data).unwrap().block;
    let decl = s.b.g.data(s.nat.data).unwrap();
    assert!(!db.is_empty());
    assert!(db.contains(decl.sorts[0].formation_ty) && db.contains(decl.sorts[0].elim_ty));
    assert!(decl.cons.iter().all(|c| db.contains(c.ctor_ty)
        && db.contains(c.ctor_tm)
        && db.contains(c.iota.lhs)
        && db.contains(c.iota.rhs)));
    assert!(db.start >= prev_end);
    prev_end = db.end;
    for d in [s.add, two, four, pf] {
        let def = s.b.g.def(d).unwrap();
        let b = def.block;
        assert!(
            b.start >= prev_end,
            "blocks are disjoint and in admission order"
        );
        assert!(
            def.ty.index() < b.end && def.body.term().is_none_or(|t| t.index() < b.end),
            "{}: roots below the block's end",
            def.name
        );
        prev_end = b.end;
    }
    // the shared handle is both users'
    let (t2, t4) = (s.b.g.def(two).unwrap().ty, s.b.g.def(four).unwrap().ty);
    assert_eq!((t2, t4), (nat_ty, nat_ty));
    // a definition whose terms were all written earlier has an empty block, which begins where the
    // next one does: (start, end) still gives the order of admission
    let two_tm = s.b.g.def(two).unwrap().body.term().unwrap();
    let again = s.b.g.add_definition("again", &[], nat_ty, two_tm).unwrap();
    let five = s.b.g.add_definition("five", &[], nat_ty, s.num(5)).unwrap();
    let (ba, bf) = (
        s.b.g.def(again).unwrap().block,
        s.b.g.def(five).unwrap().block,
    );
    assert!(ba.is_empty() && ba.start == bf.start && (ba.start, ba.end) < (bf.start, bf.end));
    // and what is admitted after rejected candidates — a definition, or a data declaration rejected
    // for a taken name or after derivation — has its block above theirs
    let bad_ty = s.b.ty(0);
    assert!(s.b.g.add_definition("bad", &[], nat_ty, bad_ty).is_err());
    let clash = DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        sorts: vec![SortSig {
            name: "Other".into(),
            indices: vec![],
        }],
        cons: vec![ConSig {
            name: "two".into(),
            fields: vec![],
            sort: 0,
            target_indices: vec![],
            dims: vec![],
            boundary: vec![],
        }], // `two` is taken
    };
    assert!(s.b.g.add_data(&clash).is_err());
    let too_big = DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        sorts: vec![SortSig {
            name: "Big".into(),
            indices: vec![],
        }],
        cons: vec![ConSig {
            name: "mk".into(),
            fields: vec![FieldSig::Ext {
                name: "T".into(),
                ty: bad_ty,
            }],
            sort: 0,
            target_indices: vec![],
            dims: vec![],
            boundary: vec![],
        }],
    };
    assert!(s.b.g.add_data(&too_big).is_err());
    let six = s.b.g.add_definition("six", &[], nat_ty, s.num(6)).unwrap();
    assert!(s.b.g.def(six).unwrap().block.start > bad_ty.index());
}

/// A term as deep as a flat program can make it — a binder group `(y0 … yN : A)` is N nested Π —
/// goes through the walk of all that it reaches (`for_each_reachable`) and through the content hash
/// on a 4 MiB thread without overflowing it:
/// both are explicit-stack walks, there being no stack probe in reach where they run. Two
/// million levels is orders past what recursion on 4 MiB could follow.
#[test]
fn a_term_two_million_deep_is_walked_and_hashed_on_a_small_stack() {
    const STACK: usize = 4 << 20;
    const DEPTH: u32 = 2_000_000;
    struct NoNames;
    impl antt_text::digest::RefNames for NoNames {
        fn ext_name(&self, _: antt_terms::native::ExtIx) -> &'static str {
            "x"
        }
        fn def_name(&self, _: antt_terms::syntax::DefId) -> std::sync::Arc<str> {
            "d".into()
        }
        fn sort_name(&self, _: SortRef) -> std::sync::Arc<str> {
            "s".into()
        }
        fn con_key(&self, _: ConRef) -> (std::sync::Arc<str>, std::sync::Arc<str>) {
            ("s".into(), "c".into())
        }
        fn record_name(&self, _: antt_terms::syntax::RecordId) -> std::sync::Arc<str> {
            "r".into()
        }
    }
    let (depth_walked, digest_len) = std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let b = B::new();
            let ts = b.t();
            let shared = b.ty(0);
            let mut t = shared;
            for _ in 0..DEPTH {
                t = b.pi("y", shared, t);
            }
            let mut n = 0u32;
            ts.for_each_reachable(&[t], |_, node| {
                n += u32::from(matches!(node, antt_terms::syntax::Tm::Pi(..)));
            });
            let d = antt_text::digest::hash_term(ts, &NoNames, t).to_hex();
            (n, d.len())
        })
        .unwrap()
        .join()
        .expect("the thread ended normally: no stack overflow");
    assert_eq!((depth_walked, digest_len), (DEPTH, 64));
}

/// The encoding behind the content hashes is part of the cache's contract (a cached verdict
/// from one build must mean the same term to the next): pin three small digests so that a change
/// to the encoding — a renumbered tag, a different integer width — is a visible, deliberate act.
#[test]
fn term_hash_encoding_is_pinned() {
    struct NoNames;
    impl antt_text::digest::RefNames for NoNames {
        fn ext_name(&self, _: antt_terms::native::ExtIx) -> &'static str {
            "x"
        }
        fn def_name(&self, _: antt_terms::syntax::DefId) -> std::sync::Arc<str> {
            "d".into()
        }
        fn sort_name(&self, _: SortRef) -> std::sync::Arc<str> {
            "s".into()
        }
        fn con_key(&self, _: ConRef) -> (std::sync::Arc<str>, std::sync::Arc<str>) {
            ("s".into(), "c".into())
        }
        fn record_name(&self, _: antt_terms::syntax::RecordId) -> std::sync::Arc<str> {
            "r".into()
        }
    }
    let b = B::new();
    let ty0 = b.ty(0);
    let id = b.lam("x", b.v(0));
    let h0 = antt_text::digest::hash_term(b.t(), &NoNames, ty0).to_hex();
    let h1 = antt_text::digest::hash_term(b.t(), &NoNames, id).to_hex();
    eprintln!("Type 0 ↦ {h0}\nλx.x ↦ {h1}");
    assert_eq!(h0, PINNED_TYPE0);
    assert_eq!(h1, PINNED_ID);
    // and building the same terms again (fresh handles) gives the same digests
    let b2 = B::new();
    let _pad = b2.ty(3);
    assert_eq!(
        antt_text::digest::hash_term(b2.t(), &NoNames, b2.ty(0)).to_hex(),
        h0
    );
    assert_eq!(
        antt_text::digest::hash_term(b2.t(), &NoNames, b2.lam("x", b2.v(0))).to_hex(),
        h1
    );
    // α-equivalent terms hash equally; field names, which conversion does compare, still count
    assert_eq!(
        antt_text::digest::hash_term(b2.t(), &NoNames, b2.lam("y", b2.v(0))).to_hex(),
        h1
    );
    let r1 = b2.rec_ty(&[("a", b2.ty(0))]);
    let r2 = b2.rec_ty(&[("b", b2.ty(0))]);
    assert_ne!(
        antt_text::digest::hash_term(b2.t(), &NoNames, r1),
        antt_text::digest::hash_term(b2.t(), &NoNames, r2)
    );
    // a tree that was written before is back-referenced, so `x x` over ONE `x` node and over two
    // are one stream
    let x = b2.v(0);
    let shared = b2.app(x, x);
    let unshared = b2.app(b2.v(0), b2.v(0));
    assert_eq!(
        antt_text::digest::hash_term(b2.t(), &NoNames, shared).to_hex(),
        PINNED_SHARED
    );
    assert_eq!(
        antt_text::digest::hash_term(b2.t(), &NoNames, unshared).to_hex(),
        PINNED_SHARED
    );
    // nor does a binder that is renamed in one of two equal parts move a content hash
    let id = b2.lam("x", b2.v(0));
    assert_eq!(
        antt_text::digest::hash_term(b2.t(), &NoNames, b2.app(id, id)),
        antt_text::digest::hash_term(b2.t(), &NoNames, b2.app(id, b2.lam("y", b2.v(0))))
    );
}
// Independently reproduced (outside Rust: hashlib) as SHA-256 of the documented byte streams:
//   Type 0 = 05 | u64le 0 | u32le 0 | FF                  (tag, level constant, no params, end)
//   λx. x  = 07 | 01 | u32le 0 | FF                       (tag, then Var 0 inline — binder names
//                                                         are not hashed: λy. y is the same — end)
const PINNED_TYPE0: &str = "17e94415c1d30f04872b86c46d6017696364e8a43dc4c9162215e70ef8d6190b";
const PINNED_ID: &str = "2dd2af33974cb77512885ea68c3c47fd0322483acb4aa75612a8de29604b6f14";
//   x x    = 08 | 01 | u32le 0 | 00 | u32le 1 | FF         (App, Var 0 as node #1, then a
//                                                         back-reference to node #1, end)
const PINNED_SHARED: &str = "417c4125ed96c0ca9d777f34107782bd3b6ea94509200800e50a6ed3e32ce616";
