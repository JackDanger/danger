// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Data declarations through `Globals::add_data`.

use crate::build::*;
use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::error::ErrorKind;
use antt_terms::level::{Level, LevelParam};
use antt_terms::syntax::{ConRef, SortRef, Tm, TmId};

pub fn kind<T>(r: Result<T, antt_terms::Error>) -> ErrorKind {
    match r {
        Ok(_) => panic!("accepted, but a rejection was expected"),
        Err(e) => e.kind,
    }
}

impl B {
    fn data_ty(&self, s: SortRef, levels: &[Level]) -> TmId {
        let ls: Vec<_> = levels.iter().map(|l| self.t().level(l.clone())).collect();
        let ls = self.t().level_args(&ls);
        self.t().add(Tm::DataTy(s, ls))
    }
    pub fn data_ty_(&self, s: SortRef) -> TmId {
        self.data_ty(s, &[])
    }
    pub fn elim(&self, s: SortRef, levels: &[Level]) -> TmId {
        let ls: Vec<_> = levels.iter().map(|l| self.t().level(l.clone())).collect();
        let ls = self.t().level_args(&ls);
        self.t().add(Tm::Elim(s, ls))
    }
    pub fn con(&self, c: ConRef, args: &[TmId]) -> TmId {
        let a = self.t().args(args);
        self.t().add(Tm::Con(c, a))
    }
}

/// ℕ's signature: `ℕ : Type 0, zero : ℕ, suc : (n : ℕ) → ℕ`.
pub fn nat_sig() -> DataSig {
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

/// ℕ : N : Type 0, zero : N, suc : (n : N) → N
pub fn nat(b: &mut B) -> (SortRef, ConRef, ConRef) {
    let d = b.g.add_data(&nat_sig()).unwrap();
    (
        SortRef { data: d, sort: 0 },
        ConRef { data: d, con: 0 },
        ConRef { data: d, con: 1 },
    )
}

#[test]
fn constructors_are_checked_against_their_sort() {
    let mut b = B::new();
    let (n, zero, suc) = nat(&mut b);
    let nat_ty = b.data_ty(n, &[]);
    // suc applied to a type, wrong arity, a constructor at the wrong type, a bare constructor
    assert_eq!(
        kind(b.g.add_definition("e1", &[], nat_ty, b.con(suc, &[b.ty(0)]))),
        ErrorKind::TypeMismatch
    );
    assert_eq!(
        kind(b.g.add_definition("e2", &[], nat_ty, b.con(suc, &[]))),
        ErrorKind::ConstructorArity
    );
    assert_eq!(
        kind(b.g.add_definition("e3", &[], b.ty(0), b.con(zero, &[]))),
        ErrorKind::ExpectedDataType
    );
    assert_eq!(
        kind(b.g.add_definition("e4", &[], b.ty(1), b.app(b.con(zero, &[]), b.ty(0)))),
        ErrorKind::CannotInfer
    );
    // ℕ : Type 0, not Type 1 (non-cumulative), and elim takes exactly one level argument
    assert_eq!(
        kind(b.g.add_definition("e5", &[], b.ty(1), nat_ty)),
        ErrorKind::TypeMismatch
    );
    b.g.add_definition("N", &[], b.ty(0), nat_ty).unwrap();
    assert_eq!(
        kind(b.g.add_definition("e6", &[], b.ty(0), b.elim(n, &[]))),
        ErrorKind::LevelArity
    );
    // names are taken
    assert_eq!(
        kind(b.g.add_definition("suc", &[], b.ty(0), nat_ty)),
        ErrorKind::DuplicateDefinition
    );
}

/// S, P ⊢ W : sup : (s : S) →Ext (f : (p : P s) →ext W) → W — an infinitary field, whose
/// hypothesis is a function.
#[test]
fn w_types_and_infinitary_hypotheses() {
    let mut b = B::new();
    let sig = DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![
            ("S".into(), b.ty(0)),
            ("P".into(), b.pi("_", b.v(0), b.ty(0))),
        ],
        sorts: vec![SortSig {
            name: "W".into(),
            indices: vec![],
        }],
        cons: vec![ConSig {
            name: "sup".into(),
            fields: vec![
                FieldSig::Ext {
                    name: "s".into(),
                    ty: b.v(1),
                }, // s : S   (ctx S P)
                FieldSig::Rec {
                    name: "f".into(),
                    doms: vec![("p".into(), b.app(b.v(1), b.v(0)))],
                    sort: 0,
                    indices: vec![],
                }, // p : P s (ctx S P s)
            ],
            sort: 0,
            target_indices: vec![],
            dims: vec![],
            boundary: vec![],
        }],
    };
    let d = b.g.add_data(&sig).unwrap();
    let w = SortRef { data: d, sort: 0 };
    // the derived eliminator type mentions the hypothesis as a function: print it
    let decl = b.g.data(d).unwrap();
    let p = antt_text::print::Printer::of(&b.g, antt_terms::StackBudget::UNLIMITED)
        .with_level_names(vec!["κ".into()]);
    let ety = p.term(&[], decl.sorts[0].elim_ty);
    assert_eq!(
        ety,
        "(S : Type 0) → (P : S → Type 0) → (P' : W S P → Type κ) → \
         ((s : S) → (f : P s → W S P) → ((p : P s) → P' (f p)) → P' (sup s f)) → \
         (x : W S P) → P' x"
    );
    let _ = w;
}

/// A constructor with a dimension and an EMPTY boundary is a point constructor taking a
/// dimension (Cavallo–Harper Def. 3.1 allows x̄ non-empty with no faces): admitted.
#[test]
fn a_dimension_with_an_empty_boundary_is_admitted() {
    let mut b = B::new();
    let circle = DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        sorts: vec![SortSig {
            name: "S¹".into(),
            indices: vec![],
        }],
        cons: vec![
            ConSig {
                name: "base".into(),
                fields: vec![],
                sort: 0,
                target_indices: vec![],
                dims: vec![],
                boundary: vec![],
            },
            ConSig {
                name: "loop".into(),
                fields: vec![],
                sort: 0,
                target_indices: vec![],
                dims: vec!["i".into()],
                boundary: vec![],
            },
        ],
    };
    b.g.add_data(&circle).expect("admitted");
    assert_eq!(b.g.cons_named("base").len(), 1);
}

/// Soundness: all sorts of a signature live in one universe (R6 — the signature
/// has ONE level), so SET split over two sorts cannot be declared with the second sort larger;
/// at the shared universe its large external field does not fit (the paradox of trees).
#[test]
fn sorts_of_one_signature_share_a_universe() {
    let mut b = B::new();
    let sig = DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        sorts: vec![
            SortSig {
                name: "S".into(),
                indices: vec![],
            },
            SortSig {
                name: "Big".into(),
                indices: vec![],
            },
        ],
        cons: vec![
            // mkBig : (X : Type 0) →Ext (f : X →ext S) → Big ;  mkS : (b : Big) → S
            ConSig {
                name: "mkBig".into(),
                fields: vec![
                    FieldSig::Ext {
                        name: "X".into(),
                        ty: b.ty(0),
                    },
                    FieldSig::Rec {
                        name: "f".into(),
                        doms: vec![("x".into(), b.v(0))],
                        sort: 0,
                        indices: vec![],
                    },
                ],
                sort: 1,
                target_indices: vec![],
                dims: vec![],
                boundary: vec![],
            },
            ConSig {
                name: "mkS".into(),
                fields: vec![FieldSig::Rec {
                    name: "b".into(),
                    doms: vec![],
                    sort: 1,
                    indices: vec![],
                }],
                sort: 0,
                target_indices: vec![],
                dims: vec![],
                boundary: vec![],
            },
        ],
    };
    assert_eq!(kind(b.g.add_data(&sig)), ErrorKind::InvalidSignature);
    assert_eq!((b.held()[1], b.spent()[1]), (0, 1));
}

/// The empty type: no constructors, an eliminator with no methods (ex falso).
#[test]
fn the_empty_type() {
    let mut b = B::new();
    let sig = DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        sorts: vec![SortSig {
            name: "⊥".into(),
            indices: vec![],
        }],
        cons: vec![],
    };
    let d = b.g.add_data(&sig).unwrap();
    let bot = SortRef { data: d, sort: 0 };
    // exfalso {ℓ} : (A : Type ℓ) → ⊥ → A  =  λ A x. elim ⊥ {ℓ} (λ _. A) x
    let a = Level::param(LevelParam(0), 0);
    let ty = b.pi(
        "A",
        b.ty_l(a.clone()),
        b.pi("_", b.data_ty(bot, &[]), b.v(1)),
    );
    let body = b.lams(
        &["A", "x"],
        b.apps(b.elim(bot, &[a]), &[b.lam("_", b.v(2)), b.v(0)]),
    );
    b.g.add_definition("exfalso", &["ℓ"], ty, body)
        .unwrap_or_else(|e| panic!("{}", e.words()));
}

/// A data or record reference with an out-of-range index under an absurd hypothesis
/// is rejected by admission's scope check, not admitted and then met by the dependency hash
/// (which indexes the declaration's sorts and constructors by these numbers).
#[test]
fn out_of_range_data_references_under_an_absurd_hypothesis() {
    let mut b = B::new();
    let (nat, _zero, _suc) = nat(&mut b);
    let (ty, dead_con, dead_sort, dead_arity, dead_record) = {
        let ts = b.g.terms();
        let (i0, i1) = (ts.add(Tm::I0), ts.add(Tm::I1));
        let absurd = ts.add(Tm::CofEq(i0, i1));
        let prf = ts.add(Tm::PrfType(absurd));
        let u = b.ty(0);
        let ty = ts.add(Tm::Pi(ts.name("_"), prf, u));
        let under = |t| ts.add(Tm::LamP(absurd, t));
        let no_args = ts.args(&[]);
        let bad_con = ts.add(Tm::Con(
            ConRef {
                data: nat.data,
                con: 99,
            },
            no_args,
        ));
        let no_levels = ts.level_args(&[]);
        let bad_sort = ts.add(Tm::DataTy(
            SortRef {
                data: nat.data,
                sort: 7,
            },
            no_levels,
        ));
        let one_level = ts.level_args(&[ts.level(Level::constant(0))]);
        let bad_arity = ts.add(Tm::DataTy(nat, one_level));
        let bad_record = ts.add(Tm::RecordTy(antt_terms::syntax::RecordId(99), no_levels));
        (
            ty,
            under(bad_con),
            under(bad_sort),
            under(bad_arity),
            under(bad_record),
        )
    };
    assert_eq!(
        kind(b.g.add_definition("deadCon", &[], ty, dead_con)),
        ErrorKind::UnknownData
    );
    assert_eq!(
        kind(b.g.add_definition("deadSort", &[], ty, dead_sort)),
        ErrorKind::UnknownData
    );
    assert_eq!(
        kind(b.g.add_definition("deadArity", &[], ty, dead_arity)),
        ErrorKind::LevelArity
    );
    assert_eq!(
        kind(b.g.add_definition("deadRecord", &[], ty, dead_record)),
        ErrorKind::UnknownData
    );
}

/// The same scope check guards the other front doors: a signature's parameter or field type with
/// an out-of-range reference in a dead branch is refused, not installed and then met by the
/// declaration hash or the re-scoping of field types.
#[test]
fn dead_branches_in_a_signature_are_scope_checked() {
    let mut b = B::new();
    let (nat, _zero, _suc) = nat(&mut b);
    let bad_field_ty = {
        let ts = b.g.terms();
        // the U [⊤ ↦ ℕ | 0=1 ↦ Con#99]  — the second component is dead and ill-scoped
        let (i0, i1) = (ts.add(Tm::I0), ts.add(Tm::I1));
        let absurd = ts.add(Tm::CofEq(i0, i1));
        let top = ts.add(Tm::CofTop);
        let nat_ty = ts.add(Tm::DataTy(nat, ts.level_args(&[])));
        let bad = ts.add(Tm::Con(
            ConRef {
                data: nat.data,
                con: 99,
            },
            ts.args(&[]),
        ));
        let sys = ts.add(Tm::Sys(ts.args(&[top, nat_ty, absurd, bad])));
        let u = ts.add(Tm::Type(ts.level(Level::constant(0))));
        ts.add(Tm::The(u, sys))
    };
    let sig = DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        sorts: vec![SortSig {
            name: "Box".into(),
            indices: vec![],
        }],
        cons: vec![ConSig {
            name: "box".into(),
            fields: vec![FieldSig::Ext {
                name: "x".into(),
                ty: bad_field_ty,
            }],
            sort: 0,
            target_indices: vec![],
            dims: vec![],
            boundary: vec![],
        }],
    };
    assert_eq!(kind(b.g.add_data(&sig)), ErrorKind::UnknownData);
}

// ------------------------------------------------------------------------------------------
// Constructor names shared between sorts (`docs/kernel/signatures.md`, "Names")
// ------------------------------------------------------------------------------------------

/// `Bin` with constructors `zero`, `twice`: its `zero` shares ℕ's constructor's name.
pub fn bin_sig() -> DataSig {
    DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        sorts: vec![SortSig {
            name: "Bin".into(),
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
                name: "twice".into(),
                fields: vec![FieldSig::Rec {
                    name: "b".into(),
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

/// Two sorts may each have a constructor `zero`; the kernel addresses each by (declaration,
/// index), checks it against ITS sort whatever it is called, prints it by its sort exactly when
/// the other is in view, and hashes it by (sort name, constructor name). Definition, sort and
/// record names stay unique among all names, constructors' included; one declaration's constructors
/// have distinct names.
#[test]
fn constructor_names_are_shared_between_sorts_only() {
    let mut b = B::new();
    let (n, zero, suc) = nat(&mut b);
    let nat_ty = b.data_ty(n, &[]);
    // with ℕ alone in view, `zero` prints bare
    let one = b.con(suc, &[b.con(zero, &[])]);
    assert_eq!(
        antt_text::print::Printer::of(&b.g, antt_terms::StackBudget::UNLIMITED).term(&[], one),
        "suc zero"
    );
    let h_nat_zero_before = antt_text::digest::hash_term(b.t(), &b.g, b.con(zero, &[]));
    // Bin's `zero` is admitted beside ℕ's
    let bin =
        b.g.add_data(&bin_sig())
            .expect("Bin admitted: its zero is another sort's");
    let (bin_s, bzero, twice) = (
        SortRef { data: bin, sort: 0 },
        ConRef { data: bin, con: 0 },
        ConRef { data: bin, con: 1 },
    );
    assert_eq!(b.g.cons_named("zero"), &[zero, bzero]);
    assert_eq!(b.g.con_of_sort(n, "zero"), Some(zero));
    assert_eq!(b.g.con_of_sort(bin_s, "zero"), Some(bzero));
    assert_eq!(b.g.con_of_sort(bin_s, "suc"), None);
    assert!(b.g.name_taken("zero") && !b.g.name_taken_for_con("zero"));
    assert!(b.g.name_taken_for_con("ℕ") && b.g.name_taken_for_con("Prim.Fiber"));
    // the display's question: a module's name as its items carry it (`Prim` of `Prim.Fiber`) — not
    // a name merely sharing a prefix, not a full dotted name
    assert!(b.g.name_heads_an_item("Prim"));
    assert!(!b.g.name_heads_an_item("Pri") && !b.g.name_heads_an_item("Prim.Fiber"));
    assert!(!b.g.name_heads_an_item("zero") && !b.g.name_taken("Prim"));
    // each is checked against its own sort: the name buys nothing
    let bin_ty = b.data_ty(bin_s, &[]);
    b.g.add_definition("b1", &[], bin_ty, b.con(twice, &[b.con(bzero, &[])]))
        .expect("twice Bin.zero : Bin");
    assert_eq!(
        kind(b.g.add_definition("e1", &[], bin_ty, b.con(twice, &[b.con(zero, &[])]))),
        ErrorKind::ExpectedDataType,
        "ℕ's zero under Bin's twice"
    );
    assert_eq!(
        kind(b.g.add_definition("e2", &[], nat_ty, b.con(bzero, &[]))),
        ErrorKind::ExpectedDataType,
        "Bin's zero at ℕ"
    );
    // printing: by its sort now that both are in view; `suc`, `twice` stay bare
    let print = |b: &B, t| {
        antt_text::print::Printer::of(&b.g, antt_terms::StackBudget::UNLIMITED).term(&[], t)
    };
    assert_eq!(print(&b, one), "suc ℕ.zero");
    assert_eq!(
        print(&b, b.con(twice, &[b.con(bzero, &[])])),
        "twice Bin.zero"
    );
    // a binder named like the qualifying sort is renamed apart, so `ℕ.zero` keeps its reading
    let shadow = b.lam("ℕ", b.con(zero, &[]));
    assert_eq!(print(&b, shadow), "λ ℕ'. ℕ.zero");
    // hashing: the two constructors' references differ, and ℕ.zero's did not move when Bin came
    let h_nat_zero = antt_text::digest::hash_term(b.t(), &b.g, b.con(zero, &[]));
    let h_bin_zero = antt_text::digest::hash_term(b.t(), &b.g, b.con(bzero, &[]));
    assert_ne!(h_nat_zero, h_bin_zero);
    assert_eq!(h_nat_zero, h_nat_zero_before);
    // a definition or a record named like a constructor: refused; a sort named like one: refused
    assert_eq!(
        kind(b.g.add_definition("zero", &[], b.ty(1), b.ty(0))),
        ErrorKind::DuplicateDefinition
    );
    assert_eq!(
        kind(b.g.add_record(&antt_terms::record::RecordSig {
            name: "twice".into(),
            level_names: vec![],
            level: Level::constant(1),
            params: vec![],
            fields: vec![("T".into(), b.ty(0))],
        })),
        ErrorKind::DuplicateDefinition
    );
    let mut sort_named_zero = bin_sig();
    sort_named_zero.sorts[0].name = "zero".into();
    sort_named_zero.cons[0].name = "z".into();
    assert_eq!(
        kind(b.g.add_data(&sort_named_zero)),
        ErrorKind::DuplicateDefinition
    );
    // a constructor named like a definition (`b1`) or a sort (`ℕ`): refused
    let mut con_named_b1 = bin_sig();
    con_named_b1.sorts[0].name = "Bin2".into();
    con_named_b1.cons[1].name = "b1".into();
    assert_eq!(
        kind(b.g.add_data(&con_named_b1)),
        ErrorKind::DuplicateDefinition
    );
    con_named_b1.cons[1].name = "ℕ".into();
    assert_eq!(
        kind(b.g.add_data(&con_named_b1)),
        ErrorKind::DuplicateDefinition
    );
    // … but named like another sort's constructor (`suc`), admitted
    con_named_b1.cons[1].name = "suc".into();
    b.g.add_data(&con_named_b1)
        .expect("Bin2 with constructors zero, suc");
    assert_eq!(b.g.cons_named("suc").len(), 2);
    assert_eq!(print(&b, one), "ℕ.suc ℕ.zero");
    // one declaration's constructors have distinct names; a constructor may not bear a sort's name
    let mut twice_twice = bin_sig();
    twice_twice.sorts[0].name = "Bin3".into();
    twice_twice.cons[0].name = "twice".into();
    let e =
        b.g.add_data(&twice_twice)
            .expect_err("two `twice` of one declaration");
    assert_eq!(e.kind, ErrorKind::DuplicateDefinition);
    assert!(
        e.words().contains("gives the name `twice` twice"),
        "{}",
        e.words()
    );
    twice_twice.cons[0].name = "Bin3".into();
    assert_eq!(
        kind(b.g.add_data(&twice_twice)),
        ErrorKind::DuplicateDefinition
    );
    // nothing refused above was installed, and each of the five data declarations spent its id
    assert_eq!((b.held()[1] as u32, b.spent()[1]), (bin.0 + 2, 5));
}

/// Within ONE signature constructor names are distinct even across its sorts (`Even` and `Odd`
/// may not each have a `step`): the unit of sharing is the declaration — the surface language's
/// rule for a `mutual` block, `docs/elaborator/s3` (4) — so `X.c` and the hash's (sort, name)
/// key stay unique with sort names unique.
#[test]
fn one_signatures_constructors_have_distinct_names_across_its_sorts() {
    let mut b = B::new();
    let rec = |name: &str, sort: u32| FieldSig::Rec {
        name: name.into(),
        doms: vec![],
        sort,
        indices: vec![],
    };
    let con = |name: &str, fields: Vec<FieldSig>, sort: u32| ConSig {
        name: name.into(),
        fields,
        sort,
        target_indices: vec![],
        dims: vec![],
        boundary: vec![],
    };
    let mut sig = DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        sorts: vec![
            SortSig {
                name: "Even".into(),
                indices: vec![],
            },
            SortSig {
                name: "Odd".into(),
                indices: vec![],
            },
        ],
        cons: vec![
            con("zero", vec![], 0),
            con("step", vec![rec("o", 1)], 0),
            con("step", vec![rec("e", 0)], 1),
        ],
    };
    let e =
        b.g.add_data(&sig)
            .expect_err("two `step`s in one signature");
    assert_eq!(e.kind, ErrorKind::DuplicateDefinition);
    assert!(
        e.words().contains("gives the name `step` twice"),
        "{}",
        e.words()
    );
    sig.cons[2].name = "ostep".into();
    b.g.add_data(&sig).expect("distinct names admitted");
}

/// A signature whose terms SHARE subterms — the elaborator's zonked types do: a β-reduct puts one
/// argument at every occurrence of the bound variable, so `let w = K arg in T` with K's body
/// nesting its argument n deep is a graph of n nodes whose tree has 2ⁿ — is prepared in work
/// linear in the graph: the scope check (`vars_below`) visits each node once and the derivation's
/// re-scoping (`Terms::rebuild_free_vars`) rebuilds each once and keeps the sharing. Both walked
/// the tree before: n = 26 took 29 s and 11.8 GB, n = 40 never came back,
/// at prepare time, outside every budget. Here n = 40 in a constructor's field type, a parameter
/// type and an index type at once, and then inside a path constructor's face (whose external
/// subterms the boundary grammar scans, `mentions`, once per node likewise): each prepared at
/// once, adding a number of terms linear in n.
#[test]
fn a_signature_sharing_subterms_is_prepared_in_the_size_of_its_graph() {
    let mut b = B::new();
    let (t_sort, leaf, node2) = {
        // data T : Type 0 where leaf : T; node : T → T → T
        let sig = DataSig {
            level_names: vec![],
            level: Level::constant(0),
            params: vec![],
            sorts: vec![SortSig {
                name: "T".into(),
                indices: vec![],
            }],
            cons: vec![
                ConSig {
                    name: "leaf".into(),
                    fields: vec![],
                    sort: 0,
                    target_indices: vec![],
                    dims: vec![],
                    boundary: vec![],
                },
                ConSig {
                    name: "node".into(),
                    fields: vec![
                        FieldSig::Rec {
                            name: "l".into(),
                            doms: vec![],
                            sort: 0,
                            indices: vec![],
                        },
                        FieldSig::Rec {
                            name: "r".into(),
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
        };
        let d = b.g.add_data(&sig).expect("T admitted");
        (
            SortRef { data: d, sort: 0 },
            ConRef { data: d, con: 0 },
            ConRef { data: d, con: 1 },
        )
    };
    let n = 40;
    let ts = b.t();
    let t_ty = b.data_ty(t_sort, &[]);
    // node (node (… leaf …) (…)) sharing each level: n + 1 nodes, 2ⁿ⁺¹ − 1 as a tree
    let big = (0..n).fold(b.con(leaf, &[]), |v, _| b.con(node2, &[v, v]));
    // `let w : T = big in T` — a type, with the shared term inside
    let shared_ty = |ts: &Terms| ts.add(Tm::Let(ts.name("w"), t_ty, big, t_ty));
    let sig = DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![("p".into(), shared_ty(ts))],
        sorts: vec![SortSig {
            name: "D".into(),
            // an index type over the parameter: `big` is closed, so it fits at any depth
            indices: vec![("i".into(), shared_ty(ts))],
        }],
        cons: vec![ConSig {
            name: "c".into(),
            fields: vec![FieldSig::Ext {
                name: "f".into(),
                ty: shared_ty(ts),
            }],
            sort: 0,
            // the index of `c`'s target: leaf
            target_indices: vec![b.con(leaf, &[])],
            dims: vec![],
            boundary: vec![],
        }],
    };
    let before = ts.len();
    let started = std::time::Instant::now();
    let prepared = b.g.prepare_data(sig);
    let added = b.t().len() - before;
    assert!(
        added < 200 * n,
        "preparing a signature over a {n}-node shared term added {added} terms"
    );
    assert!(
        started.elapsed() < std::time::Duration::from_secs(5),
        "[needs a calm machine] preparing it took {:?}",
        started.elapsed()
    );
    drop(prepared);
    // and in a path constructor's FACE, as the external argument of an earlier constructor —
    // the boundary grammar's scan of external subterms (`mentions`) walks it too:
    // data S : Type 0 where pt : S; inT : T → S; seg : (i : 𝕀) → S [i=0 ↦ inT (let w = big in leaf) | i=1 ↦ pt]
    let ts = b.t();
    let id = b.g.next_data_id();
    let s_con = |con| ConRef { data: id, con };
    let (i0, i1) = (ts.add(Tm::I0), ts.add(Tm::I1));
    let i = ts.add(Tm::Var(antt_terms::syntax::Ix(0)));
    let leaf_tm = b.con(leaf, &[]);
    let held = ts.add(Tm::Let(ts.name("w"), t_ty, big, leaf_tm));
    let sig = DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        sorts: vec![SortSig {
            name: "S".into(),
            indices: vec![],
        }],
        cons: vec![
            ConSig {
                name: "pt".into(),
                fields: vec![],
                sort: 0,
                target_indices: vec![],
                dims: vec![],
                boundary: vec![],
            },
            ConSig {
                name: "inT".into(),
                fields: vec![FieldSig::Ext {
                    name: "t".into(),
                    ty: t_ty,
                }],
                sort: 0,
                target_indices: vec![],
                dims: vec![],
                boundary: vec![],
            },
            ConSig {
                name: "seg".into(),
                fields: vec![],
                sort: 0,
                target_indices: vec![],
                dims: vec!["i".into()],
                boundary: vec![
                    (ts.add(Tm::CofEq(i, i0)), b.con(s_con(1), &[held])),
                    (ts.add(Tm::CofEq(i, i1)), b.con(s_con(0), &[])),
                ],
            },
        ],
    };
    let before = ts.len();
    let started = std::time::Instant::now();
    let prepared = b.g.prepare_data(sig);
    let added = b.t().len() - before;
    assert!(
        added < 200 * n,
        "preparing a path constructor whose face holds a {n}-node shared term added {added} terms"
    );
    assert!(
        started.elapsed() < std::time::Duration::from_secs(5),
        "[needs a calm machine] preparing it took {:?}",
        started.elapsed()
    );
    drop(prepared);
}

/// The declaration `R n` with a path constructor `lp` and a second one, `tw`, whose face applies
/// `lp` inside itself `n` deep (`lp (lp (… (nd x) k …) k) k`). The signature is 2 n + 14 terms. Its derived
/// terms are 18 n + 221, and are built when the declaration is PREPARED, outside any
/// task. A caller with a large `n` runs on the large stack: the reading, the
/// derivation and the checks are each as deep as the nest.
pub fn self_applied_face_tower(b: &B, n: usize) -> DataSig {
    use antt_terms::syntax::Ix;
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

/// An earlier path constructor applied inside itself in a later face — `tw`'s face
/// `lp (lp (… (nd x) k …) k) k`, n deep — has eighteen derived terms a level
/// ([`self_applied_face_tower`]), built when the declaration is PREPARED, outside any task. The terms
/// the derivation adds are counted against the session's step limit, so a tower that is tall for the
/// limit is refused as a resource limit, promptly, and the session is intact afterward; a few levels
/// are admitted.
///
/// The limit is one that the DERIVATION meets, and neither what comes before it nor what comes after. At a
/// thousand levels: under 6,008 steps the reading of the faces stops first, in other
/// words; from 18,221 the derivation gets through, and the checks' task stops.
#[test]
fn a_face_whose_derived_terms_outgrow_the_step_limit_is_refused_not_fatal() {
    antt_terms::with_large_stack(|stack| {
        let tower = self_applied_face_tower;
        let limits = LIMITS.with_stack(stack);
        let mut b = B::new();
        b.g.set_limits(limits);
        // three levels: admitted (and checked: the derived terms are re-checked by the kernel)
        let sig = tower(&b, 3);
        b.g.add_data(&sig).expect("a three-level tower is admitted");
        // a thousand levels at a 10,000-step limit: refused as a resource limit, promptly, naming the
        // constructor — the message says the derivation built about the limit, not all the tower
        // would take — and what it had built, about the limit's worth, stays in the arena as dead nodes
        b.g.set_limits(limits.with_max_steps(10_000));
        let sig = tower(&b, 1_000);
        let before = b.t().len();
        let started = std::time::Instant::now();
        let e = b.g.add_data(&sig).expect_err("refused");
        assert_eq!(e.kind, ErrorKind::ResourceLimit, "{}", e.words());
        assert!(e.words().contains("`tw1000`"), "{}", e.words());
        assert!(
            e.words().contains("by the time it stopped"),
            "{}",
            e.words()
        );
        assert!(
            started.elapsed() < std::time::Duration::from_secs(5),
            "[needs a calm machine] it took {:?} to be refused",
            started.elapsed()
        );
        let added = b.t().len() - before;
        assert!(
            added < 11_000,
            "the stopped derivation built more than its limit: {added} nodes past the signature"
        );
        // and the session took nothing from it: the next declaration is admitted as usual
        b.g.set_limits(limits);
        assert!(b.g.lookup_data("tw1000").is_none());
        let _ = nat(&mut b);
    });
}

#[test]
fn a_declarations_first_name_clash_is_reported_a_repeat_before_a_taken_name() {
    use antt_terms::data::{DataSig, NameClash};
    let none = |_: &str| false;
    // a repeat is reported where it is met the second time, whichever list that is in
    assert_eq!(
        DataSig::first_unavailable_of(&["A", "B", "A"], &[], none, none),
        Some(NameClash::Twice("A"))
    );
    assert_eq!(
        DataSig::first_unavailable_of(&["A"], &["c", "A"], none, none),
        Some(NameClash::Twice("A"))
    );
    assert_eq!(
        DataSig::first_unavailable_of(&["A"], &["c", "d", "c"], none, none),
        Some(NameClash::Twice("c"))
    );
    // names are visited in order, and at each one the repeat test comes first
    let b_taken = |n: &str| n == "B";
    assert_eq!(
        DataSig::first_unavailable_of(&["B", "B"], &[], b_taken, none),
        Some(NameClash::Taken("B"))
    );
    assert_eq!(
        DataSig::first_unavailable_of(&["A", "A", "B"], &[], b_taken, none),
        Some(NameClash::Twice("A"))
    );
    // a constructor is tested against the constructors' predicate only
    let c_taken = |n: &str| n == "c";
    assert_eq!(
        DataSig::first_unavailable_of(&["A"], &["c"], none, c_taken),
        Some(NameClash::Taken("c"))
    );
    assert_eq!(
        DataSig::first_unavailable_of(&["A"], &["c"], c_taken, none),
        None
    );
    // at one name that is both a repeat and taken, the repeat is what is reported
    assert_eq!(
        DataSig::first_unavailable_of(&["c"], &["c"], none, c_taken),
        Some(NameClash::Twice("c"))
    );
    assert_eq!(DataSig::first_unavailable_of(&[], &[], none, none), None);
}
