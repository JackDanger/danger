// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is derived from a signature is made within the limits, and in linear space.

use super::*;
use crate::data::{ConSig, DataSig, FieldSig, SortSig};
use crate::error::ErrorKind;
use crate::syntax::SortRef;

/// ℕ's signature: `ℕ : Type 0, zero : ℕ, suc : (n : ℕ) → ℕ`.
pub(super) fn nat_sig() -> DataSig {
    DataSig {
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
    }
}

/// `data ℕ : Type 0 = zero | suc (n : ℕ)`, on trust.
fn nat(b: &mut B) -> (SortRef, ConRef, ConRef) {
    let data = b.g.next_data_id();
    let item = PreparedItem::Data(b.g.prepare_data(nat_sig()));
    b.on_trust(item);
    let con = |con| ConRef { data, con };
    (SortRef { data, sort: 0 }, con(0), con(1))
}

impl B {
    fn data_ty(&self, s: SortRef, _: &[Level]) -> TmId {
        self.t().add(Tm::DataTy(s, self.t().level_args(&[])))
    }
}

/// The declaration `R n` with a path constructor `lp` and a second one, `tw`, whose face applies
/// `lp` inside itself `n` deep (`lp (lp (… (nd x) k …) k) k`). The signature is 2 n + 14 terms. Its derived
/// terms are 18 n + 221, and are built when the declaration is PREPARED, outside any
/// task. A caller with a large `n` runs on the large stack: the reading, the
/// derivation and the checks are each as deep as the nest.
pub(super) fn self_applied_face_tower(b: &B, n: usize) -> DataSig {
    use crate::syntax::Ix;
    let ts = b.t();
    let id = b.g.next_data_id();
    let cref = |con| ConRef { data: id, con };
    let (i0, i1) = (ts.add(Tm::I0), ts.add(Tm::I1));
    let la = ts.level_args(&[]);
    // lp : (x : R) (k : 𝕀) → R [k = 0 ↦ nd x | k = 1 ↦ nd x] — scoped x, k
    let lp_face = b.con(cref(1), &[ts.add(Tm::Var(Ix(1)))]);
    let k = ts.add(Tm::Var(Ix(0)));
    // tw : (x : R) (k l : 𝕀) → R [l = 0 ↦ lp (… (nd x) k …) k | l = 1 ↦ same] — scoped x, k, l
    let (x2, k2, l2) = (
        ts.add(Tm::Var(Ix(2))),
        ts.add(Tm::Var(Ix(1))),
        ts.add(Tm::Var(Ix(0))),
    );
    let lp_head = ts.add(Tm::PathCon(cref(2), la));
    let nest = (0..n).fold(b.con(cref(1), &[x2]), |t, _| {
        let app = ts.add(Tm::App(lp_head, t));
        ts.add(Tm::App(app, k2))
    });
    let rec = |name: &str| FieldSig::Rec {
        name: name.into(),
        doms: vec![],
        sort: 0,
        indices: vec![],
    };
    let plain = |name: &str, fields: Vec<FieldSig>| ConSig {
        name: name.into(),
        fields,
        sort: 0,
        target_indices: vec![],
        dims: vec![],
        boundary: vec![],
    };
    DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        sorts: vec![SortSig {
            name: format!("R{n}"),
            indices: vec![],
        }],
        cons: vec![
            plain(&format!("b{n}"), vec![]),
            plain(&format!("nd{n}"), vec![rec("x")]),
            ConSig {
                name: format!("lp{n}"),
                fields: vec![rec("x")],
                sort: 0,
                target_indices: vec![],
                dims: vec!["k".into()],
                boundary: vec![
                    (ts.add(Tm::CofEq(k, i0)), lp_face),
                    (ts.add(Tm::CofEq(k, i1)), lp_face),
                ],
            },
            ConSig {
                name: format!("tw{n}"),
                fields: vec![rec("x")],
                sort: 0,
                target_indices: vec![],
                dims: vec!["k".into(), "l".into()],
                boundary: vec![
                    (ts.add(Tm::CofEq(l2, i0)), nest),
                    (ts.add(Tm::CofEq(l2, i1)), nest),
                ],
            },
        ],
    }
}

/// An application spine a million arguments long is re-scoped on a 4 MiB thread.
#[test]
fn a_million_argument_spine_is_rescoped_on_a_small_stack() {
    use crate::syntax::Ix;
    const STACK: usize = 4 << 20;
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let b = B::new();
            let ts = b.t();
            let mut t = ts.add(Tm::Var(Ix(1)));
            let z = ts.add(Tm::Var(Ix(0)));
            for _ in 0..1_000_000 {
                t = ts.add(Tm::App(t, z));
            }
            let r = crate::data::rescope(ts, t, 2, &[1, 2], 3);
            // the head, source level 0 → target level 1 of 3 → index 1; the argument, level 1 → 2 → 0
            let mut n = 0;
            let mut cur = r;
            while let Tm::App(f, u) = ts.get(cur) {
                assert!(matches!(ts.get(u), Tm::Var(Ix(0))));
                cur = f;
                n += 1;
            }
            assert_eq!(n, 1_000_000);
            assert!(matches!(ts.get(cur), Tm::Var(Ix(1))));
        })
        .unwrap()
        .join()
        .expect("no stack overflow");
}

/// Deriving a declaration whose path-constructor face nests deep — an earlier recursive
/// constructor applied n times (`w (w (… b))`), or one λ with n binders around a boundary term —
/// costs terms and time linear in n: the dependent reading assembles each nested boundary
/// term's substitution from its subterms' instead of re-substituting it per enclosing
/// constructor, enters a binder by counting instead of re-weakening every replacement, and the
/// grammar check keeps one stack of binders; before that the first was quadratic in terms
/// (20,000 nested constructors exhausted 20 GiB) and the second quadratic in terms and cubic in
/// time (10,000 binders: 142 s) — prepare-time work outside every task's budget. Four times n
/// may add at most 5× the terms (it measures 4.0×; the counts are deterministic, so no timing is
/// asserted). Two other nesting shapes stay super-linear as TREES under the present spelling of
/// the dependent reading and are not tested here: compositions nested in a face's cap (each
/// level's plain reading is weakened under the filler's binder: n²) and an earlier path
/// constructor applied inside itself (each level holds the plain reading of those inside it:
/// n²; a tower of constructors, each twice in the next one's faces, is exponential in its
/// height).
#[test]
fn deep_boundary_faces_are_derived_in_linear_space() {
    // the number of terms the derivation adds to the arena
    fn derive_w(b: &B, nat_ty: TmId, shape: &str, n: usize) -> usize {
        let ts = b.t();
        let (id, sig) = deep_face(b, nat_ty, shape, n);
        let limits =
            crate::store::Limits::on(crate::StackBudget::UNLIMITED).with_max_steps(u64::MAX);
        crate::data::check_shape(ts, id, &sig, &limits).expect("the shape derivation needs");
        let before = ts.len();
        let _ = crate::data::derive(ts, id, &sig, &limits);
        ts.len() - before
    }
    // the readers recurse once per nesting level (the front ends' parsers bound that depth at a
    // parenthesis or binder per level); here, as in the checker, they get a large stack
    std::thread::Builder::new()
        .stack_size(crate::STACK_BYTES)
        .spawn(|| {
            let mut b = B::new();
            let (n, _, _) = nat(&mut b);
            let nat_ty = b.data_ty(n, &[]);
            for shape in ["nest", "lams"] {
                let (small, large) = (5_000, 20_000);
                let terms_small = derive_w(&b, nat_ty, shape, small);
                let terms_large = derive_w(&b, nat_ty, shape, large);
                assert!(
                    terms_small > small,
                    "{shape}: the derivation visits the face ({terms_small} terms for {small} levels)"
                );
                assert!(
                    terms_large < 5 * terms_small,
                    "{shape}: {small} deep built {terms_small} terms but {large} deep built {terms_large} — more than 5×, so not linear"
                );
            }
        })
        .expect("a thread")
        .join()
        .expect("derived without overflowing");
}

/// The next declaration of `b`'s session, with a face `n` levels deep (`shape`: constructors, "nest",
/// or binders, "lams"):
/// `data W : Type 0 where b : W; w : W → W; f : (ℕ → … → W) → W;
/// p : (i : 𝕀) → W [ i = 0 ↦ FACE | i = 1 ↦ b ]`.
fn deep_face(b: &B, nat_ty: TmId, shape: &str, n: usize) -> (crate::syntax::DataId, DataSig) {
    use crate::syntax::Ix;
    let ts = b.t();
    let id = b.g.next_data_id();
    let cref = |con| ConRef { data: id, con };
    let leaf = b.con(cref(0), &[]);
    let face = match shape {
        "nest" => (0..n).fold(leaf, |t, _| b.con(cref(1), &[t])),
        "lams" => {
            let y = ts.name("y");
            let body = (0..n).fold(leaf, |t, _| ts.add(Tm::Lam(y, t)));
            b.con(cref(2), &[body])
        }
        _ => unreachable!(),
    };
    // scoped Γ_P (none) ++ fields (none) ++ [i]
    let (i0, i1) = (ts.add(Tm::I0), ts.add(Tm::I1));
    let i = ts.add(Tm::Var(Ix(0)));
    let rec = |name: &str, doms: Vec<(String, TmId)>| FieldSig::Rec {
        name: name.into(),
        doms,
        sort: 0,
        indices: vec![],
    };
    let sig = DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        sorts: vec![SortSig {
            name: format!("W{shape}{n}"),
            indices: vec![],
        }],
        cons: vec![
            ConSig {
                name: format!("b{shape}{n}"),
                fields: vec![],
                sort: 0,
                target_indices: vec![],
                dims: vec![],
                boundary: vec![],
            },
            ConSig {
                name: format!("w{shape}{n}"),
                fields: vec![rec("x", vec![])],
                sort: 0,
                target_indices: vec![],
                dims: vec![],
                boundary: vec![],
            },
            ConSig {
                name: format!("f{shape}{n}"),
                // (as many domains as the face has λs: the grammar of faces counts them)
                fields: vec![rec(
                    "g",
                    vec![("y".into(), nat_ty); if shape == "lams" { n } else { 1 }],
                )],
                sort: 0,
                target_indices: vec![],
                dims: vec![],
                boundary: vec![],
            },
            ConSig {
                name: format!("p{shape}{n}"),
                fields: vec![],
                sort: 0,
                target_indices: vec![],
                dims: vec!["i".into()],
                boundary: vec![
                    (ts.add(Tm::CofEq(i, i0)), face),
                    (ts.add(Tm::CofEq(i, i1)), leaf),
                ],
            },
        ],
    };
    (id, sig)
}

/// Each of the two readers that recurse once per level of a face stops at the end of its thread's
/// stack by itself: through the front doors the grammar check always meets a deep face first.
#[test]
fn each_reader_of_a_deep_face_stops_at_the_end_of_the_stack() {
    const STACK: usize = 8 << 20;
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let stack = crate::StackBudget::at_thread_entry(STACK);
            let limits = crate::store::Limits::on(stack);
            let mut b = B::new();
            let (n, _, _) = nat(&mut b);
            let nat_ty = b.data_ty(n, &[]);
            for shape in ["nest", "lams"] {
                let (id, sig) = deep_face(&b, nat_ty, shape, 300_000);
                let read = match crate::data::check_shape(b.t(), id, &sig, &limits) {
                    Err(crate::data::NotDerived::Limit(refusal)) => refusal,
                    other => panic!("{shape}: the grammar check answered {other:?}"),
                };
                let derived = crate::data::derive(b.t(), id, &sig, &limits).map(|_| ());
                for refusal in [read, derived.expect_err("not derived")] {
                    assert_eq!(refusal.kind, ErrorKind::ResourceLimit, "{shape}");
                    assert!(
                        refusal
                            .to_string()
                            .contains("nested deeper than the checker can follow"),
                        "{shape}: {refusal}"
                    );
                }
            }
        })
        .expect("a thread")
        .join()
        .expect("refused without overflowing");
}

/// A Rust caller or a cache artifact can give many fields or indices ONE type. The
/// derivation copies it for each, so what it builds is their number times the type's size, though
/// the signature is only their sum. It tests its counts before every node a copy adds, so it stops
/// within what one node adds, plus what it makes one term at a time for one field.
#[test]
fn the_derivation_stops_at_the_limit_whatever_the_signature_shares() {
    const MAX: u64 = 50_000;
    const MANY: usize = 2_000;
    const WIDE: usize = 10_000;
    let limits = crate::store::Limits::on(crate::StackBudget::UNLIMITED).with_max_steps(MAX);
    let sort = |indices| SortSig {
        name: "X".into(),
        indices,
    };
    let con = |fields| ConSig {
        name: "c".into(),
        fields,
        sort: 0,
        target_indices: vec![],
        dims: vec![],
        boundary: vec![],
    };
    let named = |t: TmId| (0..MANY).map(|k| (format!("x{k}"), t)).collect::<Vec<_>>();
    let fields = |t: TmId| {
        (named(t).into_iter())
            .map(|(name, ty)| FieldSig::Ext { name, ty })
            .collect::<Vec<_>>()
    };
    let sig = |indices, cons| DataSig {
        level_names: vec![],
        level: Level::constant(1),
        params: vec![],
        sorts: vec![sort(indices)],
        cons,
    };
    // Type 0 → (… → Type 0): closed, so no variable is ever replaced in it
    let long = |ts: &Terms| {
        let type0 = ts.add(Tm::Type(ts.level(Level::constant(0))));
        (0..1_000).fold(type0, |c, _| ts.add(Tm::Pi(ts.name("_"), type0, c)))
    };
    // one node over WIDE entries of a run table (the derivation types nothing)
    let wide_record = |ts: &Terms| {
        let type0 = ts.add(Tm::Type(ts.level(Level::constant(0))));
        let fs: Vec<_> = (0..WIDE)
            .map(|k| (ts.name(&format!("f{k}")), type0))
            .collect();
        ts.add(Tm::RecTy(ts.fields(&fs)))
    };
    let wide_system = |ts: &Terms| {
        let type0 = ts.add(Tm::Type(ts.level(Level::constant(0))));
        ts.add(Tm::Sys(ts.args(&vec![type0; WIDE])))
    };
    type Shared<'a> = &'a dyn Fn(&Terms) -> TmId;
    let cases: [(&str, Shared<'_>, &str); 4] = [
        ("fields", &long, "built more than"),
        ("indices", &long, "built more than"),
        ("fields", &wide_record, "wrote more than"),
        ("fields", &wide_system, "wrote more than"),
    ];
    for (who, shared, says) in cases {
        let b = B::new();
        let ts = b.t();
        let t = shared(ts);
        let sig = match who {
            "fields" => sig(vec![], vec![con(fields(t))]),
            // (no constructor: one would have to give all the indices)
            _ => sig(named(t), vec![]),
        };
        let (terms, entries) = (ts.len(), ts.run_entries());
        let refusal = crate::data::derive(ts, b.g.next_data_id(), &sig, &limits)
            .map(|_| ())
            .expect_err("more than the limit allows");
        assert_eq!(refusal.kind, ErrorKind::ResourceLimit, "{who}");
        assert!(refusal.to_string().contains(says), "{who}: {refusal}");
        let (terms, entries) = (ts.len() - terms, ts.run_entries() - entries);
        let slack = 10 * MANY;
        assert!(terms <= MAX as usize + slack, "{who}: {terms} terms");
        assert!(
            entries <= MAX as usize + WIDE + slack,
            "{who}: {entries} entries"
        );
    }
}

/// Each sort's eliminator type spells out a motive for every sort, so S sorts make S × S terms, one
/// at a time and with nothing copied. The count is tested at each sort.
#[test]
fn the_derivation_stops_at_the_limit_among_many_sorts() {
    const MAX: u64 = 50_000;
    const SORTS: usize = 1_000;
    let limits = crate::store::Limits::on(crate::StackBudget::UNLIMITED).with_max_steps(MAX);
    let b = B::new();
    let ts = b.t();
    let sig = DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        sorts: (0..SORTS)
            .map(|k| SortSig {
                name: format!("X{k}"),
                indices: vec![],
            })
            .collect(),
        cons: vec![],
    };
    let terms = ts.len();
    let refusal = crate::data::derive(ts, b.g.next_data_id(), &sig, &limits)
        .map(|_| ())
        .expect_err("more than the limit allows");
    assert_eq!(refusal.kind, ErrorKind::ResourceLimit);
    assert!(refusal.to_string().contains("built more than"), "{refusal}");
    let terms = ts.len() - terms;
    assert!(terms <= MAX as usize + 10 * SORTS, "{terms} terms");
}

/// A constructor's type spells its sort out at all the parameters. Under enough of them the first
/// constructor's alone passes the limit, and having no field it is noticed only when the derivation
/// turns to the second. The refusal names the one that built the terms.
#[test]
fn an_overrun_noticed_at_the_next_constructor_is_reported_against_the_one_before() {
    let limits = crate::store::Limits::on(crate::StackBudget::UNLIMITED).with_max_steps(10_000);
    let b = B::new();
    let ts = b.t();
    let type0 = ts.add(Tm::Type(ts.level(Level::constant(0))));
    let nullary = |name: &str| ConSig {
        name: name.into(),
        fields: vec![],
        sort: 0,
        target_indices: vec![],
        dims: vec![],
        boundary: vec![],
    };
    let sig = DataSig {
        level_names: vec![],
        level: Level::constant(1),
        params: (0..6_000).map(|k| (format!("P{k}"), type0)).collect(),
        sorts: vec![SortSig {
            name: "X".into(),
            indices: vec![],
        }],
        cons: vec![nullary("first"), nullary("second")],
    };
    let refusal = crate::data::derive(ts, b.g.next_data_id(), &sig, &limits)
        .map(|_| ())
        .expect_err("more than the limit allows");
    assert!(
        refusal.to_string().contains("at constructor `first`"),
        "{refusal}"
    );
}

/// `w2 : (u v : R) (k : 𝕀) → R [k = 0 ↦ v | k = 1 ↦ v]`, nested `n` deep through `u`, the field its faces do not
/// mention, beside `nd t` for `v`, the field that they do. Each level's two readings are made once, and the
/// level around it holds them as they are, copying nothing: the terms grow with n, forty a level (40 n + 226).
/// Twice n may add at most 2.5× the terms (it measures 1.88×; the counts are
/// deterministic).
#[test]
fn a_nest_beside_a_mentioned_field_is_derived_in_linear_space() {
    use crate::syntax::Ix;
    fn terms(b: &B, n: usize) -> usize {
        let ts = b.t();
        let mut sig = self_applied_face_tower(b, 0);
        let id = b.g.next_data_id();
        let cref = |con| ConRef { data: id, con };
        let var = |i: u32| ts.add(Tm::Var(Ix(i)));
        let (i0, i1) = (ts.add(Tm::I0), ts.add(Tm::I1));
        let rec = |name: &str| FieldSig::Rec {
            name: name.into(),
            doms: vec![],
            sort: 0,
            indices: vec![],
        };
        // w2, in `lp`'s place: scoped u, v, k
        sig.cons[2].fields = vec![rec("u"), rec("v")];
        let ends = [i0, i1].map(|e| (ts.add(Tm::CofEq(var(0), e)), var(1)));
        sig.cons[2].boundary = ends.to_vec();
        // the later constructor's faces: scoped t, k, l
        let head = ts.add(Tm::PathCon(cref(2), ts.level_args(&[])));
        let nest = (0..n).fold(var(2), |inner, _| {
            let beside = b.con(cref(1), &[var(2)]);
            [inner, beside, var(1)]
                .into_iter()
                .fold(head, |f, a| ts.add(Tm::App(f, a)))
        });
        let ends = [i0, i1].map(|e| (ts.add(Tm::CofEq(var(0), e)), nest));
        sig.cons[3].boundary = ends.to_vec();
        let limits =
            crate::store::Limits::on(crate::StackBudget::UNLIMITED).with_max_steps(u64::MAX);
        crate::data::check_shape(ts, id, &sig, &limits).expect("the shape derivation needs");
        let before = ts.len();
        crate::data::derive(ts, id, &sig, &limits).expect("derived");
        ts.len() - before
    }
    std::thread::Builder::new()
        .stack_size(crate::STACK_BYTES)
        .spawn(|| {
            let b = B::new();
            let (small, large) = (terms(&b, 40), terms(&b, 80));
            assert!(
                small > 20 * 40,
                "the derivation visits the nest: {small} terms"
            );
            assert!(
                2 * large < 5 * small,
                "40 deep built {small} terms but 80 deep built {large}: more than 2.5×"
            );
        })
        .expect("a thread")
        .join()
        .expect("derived without overflowing");
}
