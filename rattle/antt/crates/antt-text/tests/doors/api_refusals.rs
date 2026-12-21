// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The kernel's public Rust API is a trust boundary: there is to be "no way to misuse the kernel
//! API". This file stands outside
//! the crate, so the compiler holds it to public items. Each test hands the API something wrong and
//! is named for it. A "twin" is the same input with the fault mended, to show what is refused.

use crate::common;
use crate::judged::judged;
use common::Words;

use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::globals::{ItemRef, PreparedItem};
use antt_terms::level::{Level, LevelParam};
use antt_terms::native::{
    ExtensionRef, Field, NativeExtension, NativeRegistry, Peeled, ScalarLiterals,
};
use antt_terms::record::RecordSig;
use antt_terms::store::Limits;
use antt_terms::syntax::{
    Args, ConRef, DataId, DefId, Ix, Lit, MetaId, RecordId, SortRef, Terms, Tm, TmId,
};
use antt_terms::trust::TrustedAdmission;
use antt_terms::{Error, ErrorKind, Globals, StackBudget};
use common::*;
use std::panic::{AssertUnwindSafe, catch_unwind};

fn kind<T>(r: Result<T, Error>) -> ErrorKind {
    match r {
        Ok(_) => panic!("accepted, but a refusal was expected"),
        Err(e) => e.kind,
    }
}

/// `c {ls} xs`: the form of a constructor that takes dimensions.
fn path(ts: &Terms, data: DataId, con: u32, ls: &[Level], xs: &[TmId]) -> TmId {
    let c = ts.add(Tm::PathCon(ConRef { data, con }, levels(ts, ls)));
    apps(ts, c, xs)
}

/// `hcom 0 1 ty [] cap`.
fn hcom(ts: &Terms, ty: TmId, cap: TmId) -> TmId {
    let run = [ts.add(Tm::I0), ts.add(Tm::I1), ty, cap];
    ts.add(Tm::HCom(ts.args(&run)))
}

/// One more than the largest level that a term may hold (`interface.md`: `LevelTooLarge`).
fn too_large() -> Level {
    Level::constant(u32::try_from(Level::INPUT_MAX).expect("it fits") + 1)
}

/// `T {v u}`, a definition; `S {v u} = pt | ln [i]`; `R {v u}`, a record with no field.
struct OverTwoLevels {
    t: DefId,
    data: DataId,
    r: RecordId,
}

fn over_two_levels(g: &mut Globals) -> OverTwoLevels {
    declared_over(g, &["v", "u"])
}

/// The same three declarations over the level parameters `names`.
fn declared_over(g: &mut Globals, names: &[&str]) -> OverTwoLevels {
    let over = || names.iter().map(|n| (*n).into()).collect();
    let (ty, body) = (
        universe(g.terms(), Level::constant(1)),
        universe(g.terms(), zero()),
    );
    let t = g.add_definition("T", names, ty, body).expect("T");
    let ln = ConSig {
        dims: vec!["i".into()],
        ..constant("ln")
    };
    let s = DataSig {
        level_names: over(),
        ..plain("S", vec![constant("pt"), ln])
    };
    let r = RecordSig {
        level_names: over(),
        ..empty_record("R")
    };
    let data = g.add_data(&s).expect("S");
    let r = g.add_record(&r).expect("R");
    OverTwoLevels { t, data, r }
}

/// Each kind of constant that takes level arguments, with how many: an eliminator takes the
/// declaration's, then the motives' universe.
const CONSTANTS: [(&str, usize); 5] = [("T", 2), ("S", 2), ("elim S", 3), ("R", 2), ("ln", 2)];

impl OverTwoLevels {
    /// The constant of that name at those levels; `Type` is the universe at the first of them.
    fn at(&self, ts: &Terms, constant: &str, ls: &[Level]) -> TmId {
        let (sort, args) = (
            SortRef {
                data: self.data,
                sort: 0,
            },
            levels(ts, ls),
        );
        ts.add(match constant {
            "T" => Tm::Def(self.t, args),
            "S" => Tm::DataTy(sort, args),
            "elim S" => Tm::Elim(sort, args),
            "R" => Tm::RecordTy(self.r, args),
            "ln" => Tm::PathCon(
                ConRef {
                    data: self.data,
                    con: 1,
                },
                args,
            ),
            "Type" => Tm::Type(ts.level_arg_id(args, 0)),
            other => unreachable!("{other}"),
        })
    }
}

/// A level that is out of bounds, with what is said of it: one that is too large to write, and a
/// parameter where there is none.
fn out_of_bounds() -> [(Level, ErrorKind); 2] {
    [
        (too_large(), ErrorKind::LevelTooLarge),
        (alpha(), ErrorKind::LevelScope),
    ]
}

// ---- a term at the door for definitions ----

/// `bad : S¹ = loop`, with `loop` written as a point constructor applied to no field. A constructor
/// that takes dimensions is written `Tm::PathCon` (`syntax::Tm::Con`). No document names the kind.
#[test]
fn a_path_constructor_in_the_form_of_a_point_constructor() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let s1 = circle(&mut g);
    let ts = g.terms();
    let (ty, lp) = (sort(ts, s1, &[], &[]), point(ts, s1, 1, &[]));
    assert!(g.add_definition("bad", &[], ty, lp).is_err());
}

/// `bad : Two = in_s a`. "`in_s a : A [φ ↦ u]`" (`docs/kernel/cubical.md`): it introduces an element
/// of a cubical subtype, and `Two` is none. No document names the kind. The twin:
/// `ok : (i : 𝕀) → Two [i = 0 ↦ a] = λ i. in_s a`.
#[test]
fn an_element_of_a_subtype_at_a_type_that_is_none() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let two = two(&mut g);
    // (`Two`, `in_s a`), built anew for each definition
    let parts = |ts: &Terms| {
        let ins = ts.add(Tm::InS(point(ts, two, 0, &[])));
        (sort(ts, two, &[], &[]), ins)
    };
    let ts = g.terms();
    let ((ty, ins), i) = (parts(ts), ts.name("i"));
    let subtype = ts.add(Tm::SubTy(ty, at_end(ts, 0, Tm::I0), point(ts, two, 0, &[])));
    let line = ts.add(Tm::Pi(i, ts.add(Tm::IType), subtype));
    let at_each = ts.add(Tm::ILam(i, ins));
    g.add_definition("ok", &[], line, at_each).expect("ok");
    let (ty, ins) = parts(g.terms());
    assert!(g.add_definition("bad", &[], ty, ins).is_err());
}

// ---- data signatures ----

/// A declaration with no sort. "at least one sort" is the first condition on a signature's shape
/// (`data.rs`, `check_shape`).
#[test]
fn a_data_declaration_with_no_sort() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let verdict = g.add_data(&data(vec![], vec![]));
    assert_eq!(kind(verdict), ErrorKind::InvalidSignature);
}

/// A constructor of sort #1, in a declaration whose one sort is #0. "every constructor's target
/// sort and every recursive field's sort in range" (`data.rs`, `check_shape`).
#[test]
fn a_constructor_of_a_sort_the_declaration_does_not_have() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let c = ConSig {
        sort: 1,
        ..constant("c")
    };
    let verdict = g.add_data(&plain("X", vec![c]));
    assert_eq!(kind(verdict), ErrorKind::InvalidSignature);
}

/// On trust a signature of a wrong shape is refused in words that name what is wrong with it.
#[test]
fn on_trust_a_signature_of_a_wrong_shape_is_told_which() {
    let words = |sig: fn(&Terms) -> DataSig| {
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let sig = sig(g.terms());
        let item = PreparedItem::Data(g.prepare_data(sig));
        let checking = g.begin_checking(&[&item]);
        let refused = (checking.worker(StackBudget::UNLIMITED))
            .admit_trusted(TrustedAdmission::granted_by_the_user(), item)
            .expect_err("refused");
        assert_eq!(refused.kind, ErrorKind::InvalidSignature);
        refused.words()
    };
    let no_sort = words(|_| data(vec![], vec![]));
    assert!(no_sort.contains("declares no sort"), "{no_sort}");
    let an_index_too_many = words(|ts| {
        let c = ConSig {
            target_indices: vec![universe(ts, zero())],
            ..constant("c")
        };
        plain("X", vec![c])
    });
    assert!(
        an_index_too_many.contains("wrong number of indices"),
        "{an_index_too_many}"
    );
}

/// A face on two ends is refused, and the words say whether it always holds or never does (`docs/kernel/hits.md`, "Constructors").
#[test]
fn a_face_on_two_ends_is_told_whether_it_always_or_never_holds() {
    for (end, said, why) in [
        (Tm::I0, "always holds", "its face everywhere"),
        (Tm::I1, "never holds", "never be reached"),
    ] {
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let (ts, own) = (g.terms(), g.next_data_id());
        let face = ts.add(Tm::CofEq(ts.add(Tm::I0), ts.add(end)));
        let line = ConSig {
            dims: vec!["i".into()],
            boundary: vec![(face, point(ts, own, 0, &[]))],
            ..constant("line")
        };
        let refused = (g.add_data(&plain("X", vec![constant("pt"), line]))).expect_err(said);
        assert_eq!(refused.kind, ErrorKind::InvalidSignature);
        let words = refused.words();
        assert!(words.contains(said) && words.contains(why), "{words}");
    }
}

// A face is a term of `ConSig::boundary`, in a closed grammar (`docs/kernel/signatures.md`, BdryTm;
// its rules, and the words quoted below, are `bdry_term_ok`'s in `data.rs`). Each test breaks one
// rule and asks both doors: on trust nothing is typed, so there the grammar alone refuses the face.

/// What a checked door (`Globals::add_data` and its like) and the door on trust
/// (`Worker::admit_trusted`) say of one item.
#[derive(Debug, PartialEq)]
struct Doors {
    checked: Result<(), ErrorKind>,
    on_trust: Result<(), ErrorKind>,
}

const ADMITTED: Doors = Doors {
    checked: Ok(()),
    on_trust: Ok(()),
};

/// The checked door refuses with the kind `said`, the door on trust with `InvalidSignature`.
fn refused(said: ErrorKind) -> Doors {
    Doors {
        checked: Err(said),
        on_trust: Err(ErrorKind::InvalidSignature),
    }
}

/// What is handed to a door.
enum Candidate {
    /// `bad : ty = body`
    Definition {
        ty: TmId,
        body: TmId,
    },
    Data(DataSig),
    Record(RecordSig),
}

/// What the doors say of what `make` builds, each in a session of its own, which `new` opens.
fn at_both_doors_of(new: impl Fn() -> Globals, make: impl Fn(&mut Globals) -> Candidate) -> Doors {
    let mut g = new();
    let checked = match make(&mut g) {
        Candidate::Definition { ty, body } => g.add_definition("bad", &[], ty, body).map(|_| ()),
        Candidate::Data(sig) => g.add_data(&sig).map(|_| ()),
        Candidate::Record(sig) => g.add_record(&sig).map(|_| ()),
    };
    Doors {
        checked: checked.map_err(|e| e.kind),
        on_trust: on_trust_of(new, make),
    }
}

/// What the door on trust says of what `make` builds, in a session that `new` opens.
fn on_trust_of(
    new: impl Fn() -> Globals,
    make: impl Fn(&mut Globals) -> Candidate,
) -> Result<(), ErrorKind> {
    let mut g = new();
    let item = match make(&mut g) {
        Candidate::Definition { ty, body } => {
            PreparedItem::Def(g.prepare_definition("bad", &[], ty, body))
        }
        Candidate::Data(sig) => PreparedItem::Data(g.prepare_data(sig)),
        Candidate::Record(sig) => PreparedItem::Record(g.prepare_record(&sig)),
    };
    let checking = g.begin_checking(&[&item]);
    let on_trust = checking
        .worker(StackBudget::UNLIMITED)
        .admit_trusted(TrustedAdmission::granted_by_the_user(), item);
    let installed = g.finish_checking(checking);
    assert_eq!(installed, usize::from(on_trust.is_ok()));
    on_trust.map_err(|e| e.kind)
}

fn at_both_doors(make: impl Fn(&mut Globals) -> Candidate) -> Doors {
    at_both_doors_of(
        || judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
        make,
    )
}

/// `bad : c {ℓ̄}`, for each kind of constant `c` and for `Type`, with each level in turn out of bounds.
/// The door on trust types nothing, so there the scope pass alone refuses (`interface.md`, "The
/// walk"), and an eliminator can stand as the "type". The twin, on trust: every level 0.
#[test]
fn a_level_argument_out_of_bounds_in_a_declared_type() {
    for (constant, arity) in CONSTANTS.into_iter().chain([("Type", 1)]) {
        let doors = |ls: &[Level]| {
            at_both_doors(|g| {
                let ty = over_two_levels(g).at(g.terms(), constant, ls);
                let body = universe(g.terms(), zero());
                Candidate::Definition { ty, body }
            })
        };
        let in_bounds = vec![zero(); arity];
        assert_eq!(doors(&in_bounds).on_trust, Ok(()), "{constant}");
        for (bad, said) in out_of_bounds() {
            for k in 0..arity {
                let mut ls = in_bounds.clone();
                ls[k] = bad.clone();
                assert_eq!(doors(&ls), refused_alike(said), "{constant}, argument {k}");
            }
        }
    }
}

/// The universe that a data type or a record declares for itself, out of bounds. It is a level, not
/// one of the signature's terms, and on trust the scope pass is the only thing that can refuse it
/// before it is installed: what later asks for the declaration's universe evaluates `Type ℓ` with
/// the level arguments it was given. The twin: `{u} … : Type u`.
#[test]
fn a_declared_universe_out_of_bounds() {
    let over_u = |mut data: DataSig, mut record: RecordSig| {
        (data.level_names, data.level) = (vec!["u".into()], alpha());
        (record.level_names, record.level) = (vec!["u".into()], alpha());
        (data, record)
    };
    let (data, record) = over_u(plain("D", vec![constant("c")]), empty_record("R"));
    assert_eq!(at_both_doors(|_| Candidate::Data(data.clone())), ADMITTED);
    assert_eq!(
        at_both_doors(|_| Candidate::Record(record.clone())),
        ADMITTED
    );
    for (bad, said) in out_of_bounds() {
        let data = at_both_doors(|_| {
            let mut sig = plain("D", vec![constant("c")]);
            sig.level = bad.clone();
            Candidate::Data(sig)
        });
        assert_eq!(data, refused_alike(said), "data D : Type {bad:?}");
        let record = at_both_doors(|_| {
            let mut sig = empty_record("R");
            sig.level = bad.clone();
            Candidate::Record(sig)
        });
        assert_eq!(record, refused_alike(said), "record R : Type {bad:?}");
    }
}

/// A refusal on trust leaves the name free and the session fit for use: `bad : T {ℓ, 0}` with `ℓ` too
/// large, and then its twin under the same name, in one session.
#[test]
fn a_name_that_was_refused_on_trust_is_free() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let declared = over_two_levels(&mut g);
    for (first, installs) in [(too_large(), 0), (zero(), 1)] {
        let ty = declared.at(g.terms(), "T", &[first, zero()]);
        let body = universe(g.terms(), zero());
        let item = PreparedItem::Def(g.prepare_definition("bad", &[], ty, body));
        let checking = g.begin_checking(&[&item]);
        let verdict = checking
            .worker(StackBudget::UNLIMITED)
            .admit_trusted(TrustedAdmission::granted_by_the_user(), item);
        assert_eq!(verdict.is_ok(), installs == 1);
        assert_eq!(g.finish_checking(checking), installs);
    }
}

/// The pieces a test writes the face `m` of [`with_face`] from.
struct Scope<'a> {
    ts: &'a Terms,
    /// `T`, the declaration being written.
    own: DataId,
    /// `O`, an earlier one over the same `{α} (A : Type α)`.
    other: DataId,
    /// The parameter `A`.
    a: TmId,
    /// The dimension `i`.
    i: TmId,
    /// The constructor `pt`.
    pt: TmId,
}

/// What the doors say, after `data O {α} (A : Type α) : Type α = o`, of `data T {α} (A : Type α) :
/// Type α = pt | seg [i] [i = 0 ↦ pt | i = 1 ↦ pt] | last [i] [i = 0 ↦ m]`, for the face `m` given.
fn with_face(m: impl Fn(&Scope<'_>) -> TmId) -> Doors {
    at_both_doors(|g| {
        let over_a = |g: &Globals, name: &str, cons| DataSig {
            level_names: vec!["α".into()],
            level: alpha(),
            params: vec![("A".into(), universe(g.terms(), alpha()))],
            ..plain(name, cons)
        };
        let o = over_a(g, "O", vec![constant("o")]);
        let other = g.add_data(&o).expect("O");
        let (ts, own) = (g.terms(), g.next_data_id());
        let pt = point(ts, own, 0, &[]);
        let (a, i) = (var(ts, 1), var(ts, 0));
        let seg = ConSig {
            dims: vec!["i".into()],
            boundary: vec![(at_end(ts, 0, Tm::I0), pt), (at_end(ts, 0, Tm::I1), pt)],
            ..constant("seg")
        };
        let scope = Scope {
            ts,
            own,
            other,
            a,
            i,
            pt,
        };
        let last = ConSig {
            dims: vec!["i".into()],
            boundary: vec![(at_end(ts, 0, Tm::I0), m(&scope))],
            ..constant("last")
        };
        Candidate::Data(over_a(g, "T", vec![constant("pt"), seg, last]))
    })
}

/// What the doors say, after `Two`, of `data Ix : (x : Two) → Type 0 = mk : Ix a | last (x : Two)
/// [i] : Ix a [i = 0 ↦ m]`, for the face `m`, written in context `x, i` from `Ix`, `a` and `mk`.
fn with_indexed_face(m: impl Fn(&Terms, [TmId; 3]) -> TmId) -> Doors {
    at_both_doors(|g| {
        let two = two(g);
        let (ts, own) = (g.terms(), g.next_data_id());
        let (a, two_ty) = (point(ts, two, 0, &[]), sort(ts, two, &[], &[]));
        let mk = ConSig {
            target_indices: vec![a],
            ..constant("mk")
        };
        let face = m(ts, [sort(ts, own, &[], &[]), a, point(ts, own, 0, &[])]);
        let last = ConSig {
            fields: vec![FieldSig::Ext {
                name: "x".into(),
                ty: two_ty,
            }],
            target_indices: vec![a],
            dims: vec!["i".into()],
            boundary: vec![(at_end(ts, 0, Tm::I0), face)],
            ..constant("last")
        };
        let ix = SortSig {
            name: "Ix".into(),
            indices: vec![("x".into(), two_ty)],
        };
        Candidate::Data(data(vec![ix], vec![mk, last]))
    })
}

/// [`with_indexed_face`] of `fcoe r 1 line mk`, for the end `r` and for `line` made of `Ix a`.
fn with_coercion(r: impl Fn(&Terms) -> TmId, line: impl Fn(&Terms, TmId) -> TmId) -> Doors {
    with_indexed_face(|ts, [ix, a, mk]| {
        let line = line(ts, ts.add(Tm::App(ix, a)));
        ts.add(Tm::FCoe(r(ts), ts.add(Tm::I1), line, mk))
    })
}

/// [`with_coercion`] along the line `z. Ix a`.
fn with_coercion_from(r: impl Fn(&Terms) -> TmId) -> Doors {
    with_coercion(r, |ts, ix_a| ts.add(Tm::Bind(ts.name("z"), ix_a)))
}

/// `hcom 0 1 (T {α} A) [i = 0 ↦ tube] pt`, in the scope of [`with_face`].
fn hcom_with_tube(s: &Scope<'_>, tube: TmId) -> TmId {
    let ts = s.ts;
    let ty = sort(ts, s.own, &[alpha()], &[s.a]);
    let on = at_end(ts, 0, Tm::I0);
    let run = [ts.add(Tm::I0), ts.add(Tm::I1), ty, s.pt, on, tube];
    ts.add(Tm::HCom(ts.args(&run)))
}

/// The twins of the faces below, each with its fault mended: `pt`, `seg {α} A i`,
/// `hcom 0 1 (T {α} A) [] pt`, the same with the tube `i = 0 ↦ z. pt`, and `fcoe 0 1 (z. Ix a) mk`.
#[test]
fn the_faces_below_are_admitted_when_well_formed() {
    assert_eq!(with_face(|s| s.pt), ADMITTED);
    let seg = with_face(|s| path(s.ts, s.own, 1, &[alpha()], &[s.a, s.i]));
    assert_eq!(seg, ADMITTED);
    let composed = with_face(|s| hcom(s.ts, sort(s.ts, s.own, &[alpha()], &[s.a]), s.pt));
    assert_eq!(composed, ADMITTED);
    let tubed = with_face(|s| hcom_with_tube(s, s.ts.add(Tm::Bind(s.ts.name("z"), s.pt))));
    assert_eq!(tubed, ADMITTED);
    assert_eq!(with_coercion_from(|ts| ts.add(Tm::I0)), ADMITTED);
}

/// `hcom 0 1 ty [] pt` for `ty` one of `O {α} A`, `T {α}` and `A`. A face is composed at "this
/// declaration's sort at its own level parameters and exactly its parameter variables"
/// (`data.rs`, `bdry_sort_instance_ok`).
#[test]
fn a_face_composed_at_a_type_that_is_not_the_sort_at_its_parameters() {
    let elsewhere = with_face(|s| hcom(s.ts, sort(s.ts, s.other, &[alpha()], &[s.a]), s.pt));
    assert_eq!(elsewhere, refused(ErrorKind::InvalidSignature));
    let short = with_face(|s| hcom(s.ts, sort(s.ts, s.own, &[alpha()], &[]), s.pt));
    assert_eq!(short, refused(ErrorKind::InvalidSignature));
    let no_sort = with_face(|s| hcom(s.ts, s.a, s.pt));
    assert_eq!(no_sort, refused(ErrorKind::InvalidSignature));
}

/// `hcom 0 1 (T {α} A) [i = 0 ↦ pt] pt`: the tube is `pt` and not `z. pt`, "a malformed tube".
#[test]
fn a_face_composed_with_a_tube_that_is_no_binder() {
    let said = with_face(|s| hcom_with_tube(s, s.pt));
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
}

/// `coe 0 1 (z. T {α} A) pt`. The grammar has no `coe`: "the parameters never vary in a boundary".
#[test]
fn a_face_coerced_with_coe() {
    let said = with_face(|s| {
        let ts = s.ts;
        let line = ts.add(Tm::Bind(
            ts.name("z"),
            sort(ts, s.own, &[alpha()], &[var(ts, 2)]),
        ));
        ts.add(Tm::Coe(ts.add(Tm::I0), ts.add(Tm::I1), line, s.pt))
    });
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
}

/// `hcom 0 1 (T {0} A) [] pt`: the sort at a level that is not the declaration's own `α`.
#[test]
fn a_face_composed_at_the_sort_at_other_levels() {
    let said = with_face(|s| hcom(s.ts, sort(s.ts, s.own, &[zero()], &[s.a]), s.pt));
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
}

/// `hcom 0 1 (T A) [] pt`: the sort without the declaration's level. (The text front end refuses this itself.)
#[test]
fn a_face_composed_at_the_sort_without_its_level() {
    let said = with_face(|s| hcom(s.ts, sort(s.ts, s.own, &[], &[s.a]), s.pt));
    assert_eq!(said, refused(ErrorKind::LevelArity));
}

/// `seg {0} A i`: an earlier constructor at a level that is not the declaration's own `α`.
#[test]
fn a_face_with_an_earlier_path_constructor_at_other_levels() {
    let said = with_face(|s| path(s.ts, s.own, 1, &[zero()], &[s.a, s.i]));
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
}

/// `seg {α} A #2`: the dimension argument is the first index past the face's context `A, i`.
#[test]
fn a_face_with_an_earlier_path_constructor_at_the_first_index_that_is_not_bound() {
    let said = with_face(|s| path(s.ts, s.own, 1, &[alpha()], &[s.a, var(s.ts, 2)]));
    assert!(said.checked.is_err());
    assert_eq!(said.on_trust, Err(ErrorKind::InvalidSignature));
}

/// `last {α} A i`: the constructor in its own face. A face applies "an earlier constructor WITH
/// dimensions" (`hits.md`, "This stage").
#[test]
fn a_face_with_the_constructor_itself() {
    let said = with_face(|s| path(s.ts, s.own, 2, &[alpha()], &[s.a, s.i]));
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
}

/// `seg` in the form of a point constructor. In a face, "as elsewhere", a constructor that takes
/// dimensions is the constant applied to the parameters, its fields and its dimensions.
#[test]
fn a_face_with_an_earlier_path_constructor_in_the_form_of_a_point_constructor() {
    let said = with_face(|s| point(s.ts, s.own, 1, &[]));
    assert_eq!(said, refused(ErrorKind::ConstructorArity));
}

/// Its mirror: `pt {α} A`, a point constructor in the form of one that takes dimensions. It has the
/// number of arguments that the form wants, the parameter alone. No text can write it: a term built
/// directly can.
#[test]
fn a_face_with_an_earlier_point_constructor_in_the_form_of_a_path_constructor() {
    let said = with_face(|s| path(s.ts, s.own, 0, &[alpha()], &[s.a]));
    assert_eq!(said, refused(ErrorKind::ConstructorArity));
}

/// `pt A`: a point constructor is applied to exactly its fields, and `pt` has none.
#[test]
fn a_face_with_an_earlier_constructor_given_a_field_too_many() {
    let said = with_face(|s| point(s.ts, s.own, 0, &[s.a]));
    assert_eq!(said, refused(ErrorKind::ConstructorArity));
}

/// `fcoe x 1 (z. Ix a) mk`, where `x` is a field of type `Two`. The ends of a coercion in a face
/// are "dimensions in scope or `0`/`1`".
#[test]
fn a_face_coerced_from_an_end_that_is_no_dimension() {
    let said = with_coercion_from(|ts| var(ts, 1));
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
}

/// `fcoe 0 1 (Ix a) mk`: the line is `Ix a` and not `z. Ix a`, "a malformed line".
#[test]
fn a_face_coerced_along_a_line_that_is_no_binder() {
    let said = with_coercion(|ts| ts.add(Tm::I0), |_, ix_a| ix_a);
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
}

// The grammar of faces counts arguments and index terms (`docs/kernel/theory-data.md`, 17.3, whose words
// are quoted below). On trust, and in a tube that cannot hold, nothing is typed, so nothing else does.

/// The pieces a test writes the face `m` of [`with_branching_face`] from.
struct Branching<'a> {
    ts: &'a Terms,
    /// `W`, the declaration being written.
    own: DataId,
    /// The field `f`.
    f: TmId,
    /// The dimension `i`.
    i: TmId,
    /// `a : Two`.
    a: TmId,
}

impl Branching<'_> {
    fn leaf(&self) -> TmId {
        point(self.ts, self.own, 0, &[])
    }

    fn node(&self, g: TmId) -> TmId {
        point(self.ts, self.own, 1, &[g])
    }

    /// `λ x. m`
    fn lam(&self, m: TmId) -> TmId {
        self.ts.add(Tm::Lam(self.ts.name("x"), m))
    }
}

/// What the doors say, after `Two`, of `data W : Type 0 = leaf | node (g : Two → W) | last (f : Two → W)
/// [i] [i = 0 ↦ m]`, for the face `m` given.
fn with_branching_face(m: impl Fn(&Branching<'_>) -> TmId) -> Doors {
    at_both_doors(|g| {
        let two = two(g);
        let (ts, own) = (g.terms(), g.next_data_id());
        let branches = |name: &str| FieldSig::Rec {
            name: name.into(),
            doms: vec![("x".into(), sort(ts, two, &[], &[]))],
            sort: 0,
            indices: vec![],
        };
        let node = ConSig {
            fields: vec![branches("g")],
            ..constant("node")
        };
        let pieces = Branching {
            ts,
            own,
            f: var(ts, 1),
            i: var(ts, 0),
            a: point(ts, two, 0, &[]),
        };
        let last = ConSig {
            fields: vec![branches("f")],
            dims: vec!["i".into()],
            boundary: vec![(at_end(ts, 0, Tm::I0), m(&pieces))],
            ..constant("last")
        };
        Candidate::Data(plain("W", vec![constant("leaf"), node, last]))
    })
}

/// The twins of the faces below: `f a`, `node f`, `node (λ x. f x)`, `node (λ x. leaf)` and
/// `hcom 0 1 (Ix a) [] mk`. (`fcoe 0 1 (z. Ix a) mk` is among the twins above.)
#[test]
fn the_faces_below_are_admitted_when_they_count() {
    assert_eq!(with_branching_face(|s| apps(s.ts, s.f, &[s.a])), ADMITTED);
    assert_eq!(with_branching_face(|s| s.node(s.f)), ADMITTED);
    let expanded = with_branching_face(|s| {
        let (f, x) = (var(s.ts, 2), var(s.ts, 0));
        s.node(s.lam(apps(s.ts, f, &[x])))
    });
    assert_eq!(expanded, ADMITTED);
    assert_eq!(with_branching_face(|s| s.node(s.lam(s.leaf()))), ADMITTED);
    let composed = with_indexed_face(|ts, [ix, a, mk]| hcom(ts, apps(ts, ix, &[a]), mk));
    assert_eq!(composed, ADMITTED);
}

/// `f` and `f a a` as the face, and `node (f a)`. "B1 at n is a field with `n + |ā|` infinitary domains",
/// and `f` has one.
#[test]
fn a_face_with_a_field_at_another_number_of_arguments_than_are_wanted() {
    let faces: [fn(&Branching<'_>) -> TmId; 3] = [
        |s| s.f,
        |s| apps(s.ts, s.f, &[s.a, s.a]),
        |s| s.node(apps(s.ts, s.f, &[s.a])),
    ];
    for (k, face) in faces.into_iter().enumerate() {
        let said = with_branching_face(face);
        assert_eq!(said, refused(ErrorKind::InvalidSignature), "face {k}");
    }
}

/// `λ x. leaf` as the face, and `node (λ x. λ x. leaf)`. "At 0 there is no B4."
#[test]
fn a_face_with_a_binder_where_no_argument_is_wanted() {
    let bare = with_branching_face(|s| s.lam(s.leaf()));
    assert_eq!(bare, refused(ErrorKind::InvalidSignature));
    let twice = with_branching_face(|s| s.node(s.lam(s.lam(s.leaf()))));
    assert_eq!(twice, refused(ErrorKind::InvalidSignature));
}

/// `node leaf`. "B2, B3, B5 and B6 stand at 0 only", and `node`'s field takes an argument.
#[test]
fn a_face_with_a_constructor_where_an_argument_is_wanted() {
    let said = with_branching_face(|s| s.node(s.leaf()));
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
}

/// `f i`, `f 0`, `f ⊤` and `f *`. An external term "is a TERM", though the walk takes all four as
/// arguments.
#[test]
fn a_face_with_a_field_given_an_argument_that_is_no_term() {
    let arguments: [fn(&Branching<'_>) -> TmId; 4] = [
        |s| s.i,
        |s| s.ts.add(Tm::I0),
        |s| s.ts.add(Tm::CofTop),
        |s| s.ts.add(Tm::Prf),
    ];
    for (k, argument) in arguments.into_iter().enumerate() {
        let said = with_branching_face(|s| apps(s.ts, s.f, &[argument(s)]));
        assert_eq!(said, refused(ErrorKind::InvalidSignature), "argument {k}");
    }
}

/// `hcom 0 1 ty [] mk` and `fcoe 0 1 (z. ty) mk`, for `ty` one of `Ix` and `Ix a a`. The index terms are
/// "as many as `Δ_τ` is long".
#[test]
fn a_face_at_the_sort_at_another_number_of_index_terms() {
    for indices in [0, 2] {
        let composed =
            with_indexed_face(|ts, [ix, a, mk]| hcom(ts, apps(ts, ix, &vec![a; indices]), mk));
        assert_eq!(composed, refused(ErrorKind::InvalidSignature), "{indices}");
        let coerced = with_indexed_face(|ts, [ix, a, mk]| {
            let line = ts.add(Tm::Bind(ts.name("z"), apps(ts, ix, &vec![a; indices])));
            ts.add(Tm::FCoe(ts.add(Tm::I0), ts.add(Tm::I1), line, mk))
        });
        assert_eq!(coerced, refused(ErrorKind::InvalidSignature), "{indices}");
    }
}

/// `fcoe 0 1 (z. T {α} A) pt`. A formal coercion stands "at a sort with `Δ_τ` not empty".
#[test]
fn a_face_coerced_at_a_sort_that_has_no_index() {
    let said = with_face(|s| {
        let ts = s.ts;
        let line = ts.add(Tm::Bind(
            ts.name("z"),
            sort(ts, s.own, &[alpha()], &[var(ts, 2)]),
        ));
        ts.add(Tm::FCoe(ts.add(Tm::I0), ts.add(Tm::I1), line, s.pt))
    });
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
}

// ---- the scope pass, where nothing is typed after it ----
// A door walks an item's terms before it types them, and on trust it types nothing: "known items at
// their level arity" (`docs/soundness-ledger.md` I13), "refused otherwise, as a check refuses them"
// (`trust::Admission::Trusted`). So both doors give the kind that `ErrorKind` has for the fault.

/// Both doors refuse with the kind `said`.
fn refused_alike(said: ErrorKind) -> Doors {
    Doors {
        checked: Err(said),
        on_trust: Err(said),
    }
}

/// What the doors say of the type that `ty` builds, as `bad : Type 0 = ty`, as the field of a
/// constructor and as the field of a record.
fn as_a_type(ty: impl Fn(&mut Globals) -> TmId) -> [Doors; 3] {
    let definition = at_both_doors(|g| {
        let body = ty(g);
        let ty = universe(g.terms(), zero());
        Candidate::Definition { ty, body }
    });
    let constructor = at_both_doors(|g| {
        let (name, ty) = ("x".into(), ty(g));
        let c = ConSig {
            fields: vec![FieldSig::Ext { name, ty }],
            ..constant("c")
        };
        Candidate::Data(plain("D", vec![c]))
    });
    let record = at_both_doors(|g| {
        let fields = vec![("f".into(), ty(g))];
        Candidate::Record(RecordSig {
            fields,
            ..empty_record("S")
        })
    });
    [definition, constructor, record]
}

/// Definition #99, in a session with fewer. The twin: a definition of the session.
#[test]
fn on_trust_a_definition_that_does_not_exist() {
    let at = |d: fn(DefId) -> DefId| {
        as_a_type(move |g| {
            let two = two(g);
            let (type0, two) = (universe(g.terms(), zero()), sort(g.terms(), two, &[], &[]));
            let a = g.add_definition("A", &[], type0, two).expect("A");
            g.terms().add(Tm::Def(d(a), levels(g.terms(), &[])))
        })
    };
    assert_eq!(at(|a| a), [ADMITTED; 3]);
    let said = ErrorKind::UnknownDefinition;
    assert_eq!(at(|_| DefId(99)), [said; 3].map(refused_alike));
}

/// The sort of data declaration #99, in a session with one. The twin: that one's.
#[test]
fn on_trust_a_sort_of_a_declaration_that_does_not_exist() {
    let at = |d: fn(DataId) -> DataId| {
        as_a_type(move |g| {
            let two = two(g);
            sort(g.terms(), d(two), &[], &[])
        })
    };
    assert_eq!(at(|two| two), [ADMITTED; 3]);
    let said = ErrorKind::UnknownData;
    assert_eq!(at(|_| DataId(99)), [said; 3].map(refused_alike));
}

/// `R {0}`, where the record `R` was declared with no level parameter. The twin: `R {}`.
#[test]
fn on_trust_a_record_former_at_the_wrong_number_of_levels() {
    let at = |ls: &'static [u32]| {
        as_a_type(move |g| {
            let r = g.add_record(&empty_record("R")).expect("R");
            let ls: Vec<Level> = ls.iter().map(|l| Level::constant(*l)).collect();
            g.terms().add(Tm::RecordTy(r, levels(g.terms(), &ls)))
        })
    };
    assert_eq!(at(&[]), [ADMITTED; 3]);
    let said = ErrorKind::LevelArity;
    assert_eq!(at(&[0]), [said; 3].map(refused_alike));
}

/// What the doors say of `bad : (i : 𝕀) → S¹ = c`, for the constant `c` made of the circle.
fn as_a_loop(c: impl Fn(&Terms, DataId) -> TmId) -> Doors {
    at_both_doors(|g| {
        let s1 = circle(g);
        let ts = g.terms();
        let ty = ts.add(Tm::Pi(
            ts.name("i"),
            ts.add(Tm::IType),
            sort(ts, s1, &[], &[]),
        ));
        let body = c(ts, s1);
        Candidate::Definition { ty, body }
    })
}

/// `bad : S¹ = base`, with `base` in the form of a constructor that takes dimensions. The twin: in its own form.
#[test]
fn on_trust_a_point_constructor_in_the_form_of_a_path_constructor() {
    let written = |base: fn(&Terms, DataId) -> TmId| {
        at_both_doors(move |g| {
            let s1 = circle(g);
            let (ty, body) = (sort(g.terms(), s1, &[], &[]), base(g.terms(), s1));
            Candidate::Definition { ty, body }
        })
    };
    assert_eq!(written(|ts, s1| point(ts, s1, 0, &[])), ADMITTED);
    let said = written(|ts, s1| path(ts, s1, 0, &[], &[]));
    assert_eq!(said, refused_alike(ErrorKind::ConstructorArity));
}

/// `loop {0}`, where the circle was declared with no level parameter. The twin: `loop {}`.
#[test]
fn on_trust_a_path_constructor_at_the_wrong_number_of_levels() {
    assert_eq!(as_a_loop(|ts, s1| path(ts, s1, 1, &[], &[])), ADMITTED);
    let said = as_a_loop(|ts, s1| path(ts, s1, 1, &[zero()], &[]));
    assert_eq!(said, refused_alike(ErrorKind::LevelArity));
}

/// Constructor #9 of the circle, which has two, and constructor #1 of data declaration #99, each in
/// the form of a constructor that takes dimensions.
#[test]
fn on_trust_a_path_constructor_that_does_not_exist() {
    let ninth = as_a_loop(|ts, s1| path(ts, s1, 9, &[], &[]));
    assert_eq!(ninth, refused_alike(ErrorKind::UnknownData));
    let nowhere = as_a_loop(|ts, _| path(ts, DataId(99), 1, &[], &[]));
    assert_eq!(nowhere, refused_alike(ErrorKind::UnknownData));
}

/// The first constructor the circle does not have, #2, and the first data declaration that does not
/// exist, in the form of a constructor that takes dimensions; each also with a level too many.
#[test]
fn on_trust_the_first_path_constructor_that_does_not_exist() {
    let second = as_a_loop(|ts, s1| path(ts, s1, 2, &[], &[]));
    assert_eq!(second, refused_alike(ErrorKind::UnknownData));
    let twice_wrong = as_a_loop(|ts, s1| path(ts, s1, 2, &[zero()], &[]));
    assert!(twice_wrong.checked.is_err() && twice_wrong.on_trust.is_err());
    for ls in [&[][..], &[zero()][..]] {
        let next = as_a_loop(|ts, s1| path(ts, DataId(s1.0 + 1), 1, ls, &[]));
        assert_eq!(next, refused_alike(ErrorKind::UnknownData));
    }
}

/// The first sort that `Two` does not have, #1, with no level and with one too many.
#[test]
fn on_trust_the_first_sort_that_does_not_exist() {
    let at = |ls: &'static [u32]| {
        as_a_type(move |g| {
            let data = two(g);
            let ts = g.terms();
            let ls: Vec<Level> = ls.iter().map(|l| Level::constant(*l)).collect();
            ts.add(Tm::DataTy(SortRef { data, sort: 1 }, levels(ts, &ls)))
        })
    };
    assert_eq!(at(&[]), [ErrorKind::UnknownData; 3].map(refused_alike));
    for said in at(&[0]) {
        assert!(said.checked.is_err() && said.on_trust.is_err());
    }
}

/// What the doors say of `bad : Two = body`.
fn as_a_two(body: impl Fn(&Terms, DataId) -> TmId) -> Doors {
    at_both_doors(|g| {
        let two = two(g);
        let ts = g.terms();
        let (ty, body) = (sort(ts, two, &[], &[]), body(ts, two));
        Candidate::Definition { ty, body }
    })
}

/// The first constructor that `Two` does not have, #2. The twin: #1.
#[test]
fn on_trust_the_first_point_constructor_that_does_not_exist() {
    assert_eq!(as_a_two(|ts, two| point(ts, two, 1, &[])), ADMITTED);
    let second = as_a_two(|ts, two| point(ts, two, 2, &[]));
    assert_eq!(second, refused_alike(ErrorKind::UnknownData));
}

/// The first index that is not bound: 0 in the empty context, and 1 under one binder.
#[test]
fn on_trust_the_first_index_that_is_not_bound() {
    let said = refused_alike(ErrorKind::UnboundVariable);
    assert_eq!(as_a_two(|ts, _| var(ts, 0)), said);
    let under = |i| {
        at_both_doors(move |g| {
            let two = two(g);
            let ts = g.terms();
            let two = sort(ts, two, &[], &[]);
            let ty = ts.add(Tm::Pi(ts.name("_"), two, two));
            let body = ts.add(Tm::Lam(ts.name("x"), var(ts, i)));
            Candidate::Definition { ty, body }
        })
    };
    assert_eq!(under(0), ADMITTED);
    assert_eq!(under(1), said);
}

/// Definition #99 in 13 places of the forms that are not cubical. On trust nothing else reads the
/// term (`docs/soundness-ledger.md` I13). The twin, on trust alone, for the forms are not well
/// typed: `Type 0` in that place.
#[test]
fn on_trust_a_definition_that_does_not_exist_beneath_each_form() {
    type Form = fn(&Terms, TmId, TmId) -> Tm;
    let forms: [(&str, Form); 13] = [
        ("a let's type", |ts, x, o| Tm::Let(ts.name("x"), x, o, o)),
        ("a let's definiens", |ts, x, o| {
            Tm::Let(ts.name("x"), o, x, o)
        }),
        ("a let's body", |ts, x, o| Tm::Let(ts.name("x"), o, o, x)),
        ("an ascription's type", |_, x, o| Tm::The(x, o)),
        ("an ascription's term", |_, x, o| Tm::The(o, x)),
        ("a function applied", |_, x, o| Tm::App(x, o)),
        ("an argument", |_, x, o| Tm::App(o, x)),
        ("a domain", |ts, x, o| Tm::Pi(ts.name("x"), x, o)),
        ("a codomain", |ts, x, o| Tm::Pi(ts.name("x"), o, x)),
        ("a λ's body", |ts, x, _| Tm::Lam(ts.name("x"), x)),
        ("a record type's later field", |ts, x, o| {
            Tm::RecTy(ts.fields(&[(ts.name("f"), o), (ts.name("g"), x)]))
        }),
        ("a record's later field", |ts, x, o| {
            Tm::Rec(ts.fields(&[(ts.name("f"), o), (ts.name("g"), x)]))
        }),
        ("what is projected from", |ts, x, _| {
            Tm::Proj(x, ts.name("f"))
        }),
    ];
    for (place, form) in forms {
        let with = |fault: bool| {
            at_both_doors(move |g| {
                let ts = g.terms();
                let type0 = universe(ts, zero());
                let nowhere = ts.add(Tm::Def(DefId(99), levels(ts, &[])));
                let body = ts.add(form(ts, if fault { nowhere } else { type0 }, type0));
                Candidate::Definition { ty: type0, body }
            })
        };
        assert_eq!(with(false).on_trust, Ok(()), "{place}");
        let said = refused_alike(ErrorKind::UnknownDefinition);
        assert_eq!(with(true), said, "{place}");
    }
}

/// Definition #99 in three more places of a data signature:
/// `data D : (k : Two) → Type 0 = c : ((y : Two) → D a) → D a`, with the fault for the index's
/// type, for the infinitary domain and for the recursive field's index.
#[test]
fn on_trust_a_definition_that_does_not_exist_in_three_places_of_a_signature() {
    let with = |fault: Option<usize>| {
        at_both_doors(move |g| {
            let two = two(g);
            let ts = g.terms();
            let nowhere = ts.add(Tm::Def(DefId(99), levels(ts, &[])));
            let (two, a) = (sort(ts, two, &[], &[]), point(ts, two, 0, &[]));
            let place = |k: usize, good: TmId| if fault == Some(k) { nowhere } else { good };
            let d = SortSig {
                name: "D".into(),
                indices: vec![("k".into(), place(0, two))],
            };
            let r = FieldSig::Rec {
                name: "r".into(),
                doms: vec![("y".into(), place(1, two))],
                sort: 0,
                indices: vec![place(2, a)],
            };
            let c = ConSig {
                fields: vec![r],
                target_indices: vec![a],
                ..constant("c")
            };
            Candidate::Data(data(vec![d], vec![c]))
        })
    };
    assert_eq!(with(None), ADMITTED);
    for place in 0..3 {
        let said = refused_alike(ErrorKind::UnknownDefinition);
        assert_eq!(with(Some(place)), said, "place {place}");
    }
}

/// What is planted in a place of a declaration: built from the number of variables bound there.
type InAPlace = fn(&Terms, u32) -> Tm;

/// Asserts that `declare`'s declaration is admitted at both doors, what they say of three faults in each place
/// in turn, and that the twins are admitted on trust. `declare` makes it, over one level parameter `α`, from
/// what stands at its places (`Type 0` wherever no fault is). `places` names each and says how many variables
/// are bound there. `of_an_unbound_index` is what is due for the first fault.
fn at_each_place(
    what: &str,
    places: &[(&str, u32)],
    of_an_unbound_index: Doors,
    declare: fn(&Terms, &[TmId]) -> Candidate,
) {
    let with = |place: usize, planted: InAPlace| {
        let bound = places[place].1;
        let n = places.len();
        move |g: &mut Globals| {
            let ts = g.terms();
            let mut filled = vec![universe(ts, zero()); n];
            filled[place] = ts.add(planted(ts, bound));
            declare(ts, &filled)
        }
    };
    let no_fault = at_both_doors(with(0, |ts, _| Tm::Type(ts.level(zero()))));
    assert_eq!(no_fault, ADMITTED, "{what}: with no fault");
    let faults: [(&str, InAPlace, Doors); 3] = [
        (
            "the first index that is not bound",
            |_, bound| Tm::Var(Ix(bound)),
            of_an_unbound_index,
        ),
        (
            "the first level that is not bound",
            |ts, _| Tm::Type(ts.level(Level::param(LevelParam(1), 0))),
            refused_alike(ErrorKind::LevelScope),
        ),
        (
            "definition #99",
            |ts, _| Tm::Def(DefId(99), levels(ts, &[])),
            refused_alike(ErrorKind::UnknownDefinition),
        ),
    ];
    for (place, &(name, bound)) in places.iter().enumerate() {
        for (fault, planted, said) in &faults {
            let doors = at_both_doors(with(place, *planted));
            assert_eq!(doors, *said, "{what}, {name}: {fault}");
        }
        // the twins: the last level and the last index that are bound. On trust alone: some are ill typed.
        let twin = on_trust_of(
            || judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
            with(place, |ts, _| Tm::Type(ts.level(alpha()))),
        );
        assert_eq!(twin, Ok(()), "{what}, {name}: the twin with Type α");
        if bound > 0 {
            let twin = on_trust_of(
                || judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
                with(place, |_, bound| Tm::Var(Ix(bound - 1))),
            );
            assert_eq!(
                twin,
                Ok(()),
                "{what}, {name}: the twin with the last bound index"
            );
        }
    }
}

/// A universe that holds `Type 0` and `Type α`, whichever stands at a place.
fn alpha_plus_two() -> Level {
    Level::param(LevelParam(0), 2)
}

/// Each type of a declaration has its own context: a parameter sees the parameters before it; a record's
/// field, those and the fields before it; a constructor's field, the parameters and the EXTERNAL fields
/// before it. In each place in turn: the first index that is not bound there, the first level, and
/// definition #99. On trust nothing is typed, and they are refused all the same.
#[test]
fn on_trust_the_first_index_and_level_that_are_not_bound_in_each_place_of_a_declaration() {
    let places = [
        ("the parameter p", 0),
        ("the parameter q", 1),
        ("the field f", 2),
        ("the field g", 3),
    ];
    let said = refused_alike(ErrorKind::UnboundVariable);
    at_each_place("a record", &places, said, |_, at| {
        Candidate::Record(RecordSig {
            level_names: vec!["α".into()],
            level: alpha_plus_two(),
            params: vec![("p".into(), at[0]), ("q".into(), at[1])],
            fields: vec![("f".into(), at[2]), ("g".into(), at[3])],
            ..empty_record("R")
        })
    });
    // `c : (x : _) (r : (y : _) → D p) (z : _) → D p`. The recursive field `r` is not bound in the type of `z`.
    // The two index terms `p` are not among the places. (Scope is a condition of the shape from which a
    // declaration's eliminator is derived, and on trust what has no such shape is an invalid signature.)
    let places = [
        ("the parameter p", 0),
        ("the parameter q", 1),
        ("the index k", 2),
        ("the external field x", 2),
        ("the domain y of the recursive field r", 3),
        ("the external field z", 3),
    ];
    let said = refused(ErrorKind::UnboundVariable);
    at_each_place("a data type", &places, said, |ts, at| {
        let d = SortSig {
            name: "D".into(),
            indices: vec![("k".into(), at[2])],
        };
        let external = |name: &str, ty| FieldSig::Ext {
            name: name.into(),
            ty,
        };
        // (under p q x y, and under p q x z, `p` is 3)
        let r = FieldSig::Rec {
            name: "r".into(),
            doms: vec![("y".into(), at[4])],
            sort: 0,
            indices: vec![var(ts, 3)],
        };
        let c = ConSig {
            fields: vec![external("x", at[3]), r, external("z", at[5])],
            target_indices: vec![var(ts, 3)],
            ..constant("c")
        };
        Candidate::Data(DataSig {
            level_names: vec!["α".into()],
            level: alpha_plus_two(),
            params: vec![("p".into(), at[0]), ("q".into(), at[1])],
            ..data(vec![d], vec![c])
        })
    });
}

/// `bad = bad`, by the id that `bad` would get. To its own terms that id does not exist, so "recursion is
/// impossible to express" (`Globals::add_definition`).
#[test]
fn a_definition_that_names_itself() {
    let doors = at_both_doors(|g| {
        let (ts, own) = (g.terms(), DefId(g.defs().len() as u32));
        let ty = universe(ts, Level::constant(1));
        let body = ts.add(Tm::Def(own, levels(ts, &[])));
        Candidate::Definition { ty, body }
    });
    assert_eq!(doors, refused_alike(ErrorKind::UnknownDefinition));
}

/// "A verdict never depends on what else has been checked by then" (`published.rs`): an item of a load
/// sees the items before it and no later one, though the later one has been admitted and published.
/// `early = late` is prepared before `late`, naming the id that `late` will get, and is shown to
/// each door after `late` was admitted. The twin: the two prepared in the other order.
#[test]
fn an_item_that_names_a_later_item_of_its_load() {
    /// The id that the item will get if one definition is prepared before it; how to prepare it; what
    /// is said of its id where it does not exist.
    type Late = (
        fn(&Globals) -> ItemRef,
        fn(&mut Globals) -> PreparedItem,
        ErrorKind,
    );
    let kinds: [Late; 3] = [
        (
            |g| ItemRef::Def(DefId(g.defs().len() as u32 + 1)),
            |g| {
                let ts = g.terms();
                let (ty, body) = (universe(ts, Level::constant(1)), universe(ts, zero()));
                PreparedItem::Def(g.prepare_definition("late", &[], ty, body))
            },
            ErrorKind::UnknownDefinition,
        ),
        (
            |g| ItemRef::Data(g.next_data_id()),
            |g| PreparedItem::Data(g.prepare_data(plain("late", vec![constant("c")]))),
            ErrorKind::UnknownData,
        ),
        (
            |g| ItemRef::Record(RecordId(g.records().len() as u32)),
            |g| PreparedItem::Record(g.prepare_record(&empty_record("late"))),
            ErrorKind::UnknownData,
        ),
    ];
    for (will_be, prepare_late, said) in kinds {
        for (on_trust, late_first) in [(false, false), (false, true), (true, false), (true, true)] {
            let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
            let before = late_first.then(|| prepare_late(&mut g));
            let late_is = before
                .as_ref()
                .map_or_else(|| will_be(&g), PreparedItem::item);
            let ts = g.terms();
            let none = levels(ts, &[]);
            let body = ts.add(match late_is {
                ItemRef::Def(d) => Tm::Def(d, none),
                ItemRef::Data(data) => Tm::DataTy(SortRef { data, sort: 0 }, none),
                ItemRef::Record(r) => Tm::RecordTy(r, none),
            });
            // (a definition `late` is `Type 0`, which is in `Type 1`; a sort or a record is in `Type 0`)
            let level = if matches!(late_is, ItemRef::Def(_)) {
                1
            } else {
                0
            };
            let ty = universe(ts, Level::constant(level));
            let early = PreparedItem::Def(g.prepare_definition("early", &[], ty, body));
            let late = before.unwrap_or_else(|| prepare_late(&mut g));
            let case = format!("{late_is:?}, on trust: {on_trust}, late first: {late_first}");
            assert_eq!(
                late.item(),
                late_is,
                "{case}: late got another id than early names"
            );
            let order = if late_first {
                [&late, &early]
            } else {
                [&early, &late]
            };
            let checking = g.begin_checking(&order);
            let fresh = || checking.worker(StackBudget::UNLIMITED);
            let door = |item| match on_trust {
                true => fresh().admit_trusted(TrustedAdmission::granted_by_the_user(), item),
                false => fresh().check(item).verdict,
            };
            door(late).unwrap_or_else(|e| panic!("{case}: late is refused: {e:?}"));
            let due = if late_first { Ok(()) } else { Err(said) };
            let verdict = door(early).map_err(|e| e.kind);
            assert_eq!(verdict, due, "{case}: what the door says of early");
            // (`late`, admitted and published, is not installed where `early` before it was refused)
            let installed = g.finish_checking(checking);
            assert_eq!(
                installed,
                if late_first { 2 } else { 0 },
                "{case}: installed"
            );
        }
    }
}

/// `bad : 𝕀`, `bad : 𝔽` and `bad : [0 = 0]` with no body, at every door. These sorts stand as a Π's
/// domain alone (`docs/kernel/raw-terms.md`, section 2): `bad : 𝕀` would be a closed dimension that is
/// neither 0 nor 1. The walk refuses them, so the door on trust does too. The twin: `bad : Type 0`.
#[test]
fn an_assumption_at_the_interval_the_cofibrations_or_a_proof() {
    /// A type's name, the type, and what is due for an assumption at it.
    type At = (&'static str, fn(&Terms) -> TmId, Result<(), ErrorKind>);
    let at: [At; 4] = [
        ("𝕀", |ts| ts.add(Tm::IType), Err(ErrorKind::IllSorted)),
        ("𝔽", |ts| ts.add(Tm::CofType), Err(ErrorKind::IllSorted)),
        (
            "[0 = 0]",
            |ts| {
                ts.add(Tm::PrfType(
                    ts.add(Tm::CofEq(ts.add(Tm::I0), ts.add(Tm::I0))),
                ))
            },
            Err(ErrorKind::IllSorted),
        ),
        ("Type 0", |ts| universe(ts, zero()), Ok(())),
    ];
    for (name, ty, due) in at {
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let t = ty(g.terms());
        let one_shot = g.add_assumed_definition("bad", &[], t).map(|_| ());
        assert_eq!(
            one_shot.map_err(|e| e.kind),
            due,
            "bad : {name}, the one-shot door"
        );
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let t = ty(g.terms());
        let item = PreparedItem::Def(g.prepare_assumed_definition("bad", &[], t));
        let checking = g.begin_checking(&[&item]);
        let verdict = checking.worker(StackBudget::UNLIMITED).check(item).verdict;
        assert_eq!(verdict.map_err(|e| e.kind), due, "bad : {name}, in a load");
        assert_eq!(
            g.finish_checking(checking),
            usize::from(due.is_ok()),
            "bad : {name}: installed"
        );
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let t = ty(g.terms());
        let item = PreparedItem::Def(g.prepare_assumed_definition("bad", &[], t));
        let checking = g.begin_checking(&[&item]);
        let on_trust = checking
            .worker(StackBudget::UNLIMITED)
            .admit_trusted(TrustedAdmission::granted_by_the_user(), item);
        assert_eq!(on_trust.map_err(|e| e.kind), due, "bad : {name}, on trust");
        g.finish_checking(checking);
    }
}

// ---- native extensions ----

/// Naturals below 256 as literals of the sort `ℕ`: no byte for 0, else the number. The kernel knows it under the name `nat`.
#[derive(Debug)]
struct Bytes(&'static str);

impl NativeExtension for Bytes {
    fn name(&self) -> &'static str {
        self.0
    }
    fn summary(&self) -> &'static str {
        "small naturals"
    }
    fn scalar(&self) -> Option<&dyn ScalarLiterals> {
        Some(self)
    }
}

fn payload(n: u8) -> Vec<u8> {
    if n == 0 { vec![] } else { vec![n] }
}

/// `zero` of no byte, `suc` of the number before of any other payload.
fn peeled(bytes: &[u8]) -> Peeled {
    let (con, fields) = match bytes {
        [] => (0, vec![]),
        [n, ..] => (1, vec![payload(n - 1)]),
    };
    Peeled { con, fields }
}

impl ScalarLiterals for Bytes {
    fn sort(&self) -> &'static str {
        "ℕ"
    }
    fn shape(&self) -> &'static [&'static [Field]] {
        &[&[], &[Field::Own]]
    }
    fn witness(&self) -> Vec<u8> {
        vec![]
    }
    fn peel(&self, bytes: &[u8]) -> Peeled {
        peeled(bytes)
    }
    fn construct(&self, con: u32, fields: &[&[u8]]) -> Vec<u8> {
        match (con, fields) {
            (0, []) => vec![],
            (_, [n]) => payload(
                n.first()
                    .map_or(1, |n| n.checked_add(1).expect("below 256")),
            ),
            _ => panic!("constructor #{con} with {} fields", fields.len()),
        }
    }
    fn is_canonical(&self, bytes: &[u8]) -> bool {
        matches!(bytes, [] | [1..=255])
    }
    fn print(&self, bytes: &[u8]) -> String {
        bytes.first().copied().unwrap_or(0).to_string()
    }
    fn parse(&self, text: &str) -> Option<Vec<u8>> {
        text.parse().ok().map(payload)
    }
    // (to have an operation to bind; no test applies it to a literal, so there is no `reduce`)
    fn ops(&self) -> &'static [&'static str] {
        &["op"; COMPARE + 1]
    }
}

/// The number of `nat`'s comparison, which answers in an enumeration.
const COMPARE: usize = 5;

static EXTENSIONS: [ExtensionRef; 2] = [&Bytes("nat"), &Bytes("other")];

/// A session with both extensions enabled.
fn with_extensions() -> Globals {
    let both = NativeRegistry::new(&EXTENSIONS).select("nat,other");
    judged(
        Globals::on(antt_terms::StackBudget::UNLIMITED)
            .with_natives(both.expect("both are in the registry")),
    )
}

/// `data ℕ : Type 0 = zero | suc (n : ℕ)`.
fn naturals(g: &mut Globals) -> SortRef {
    let n = FieldSig::Rec {
        name: "n".into(),
        doms: vec![],
        sort: 0,
        indices: vec![],
    };
    let suc = ConSig {
        fields: vec![n],
        ..constant("suc")
    };
    let data = g.add_data(&plain("ℕ", vec![constant("zero"), suc]));
    SortRef {
        data: data.expect("ℕ"),
        sort: 0,
    }
}

/// `bad : ℕ = 2`, the literal of an extension that the session has enabled and not bound to `ℕ`.
/// Such a literal "exists in a session only if" the extension is both (`soundness-ledger.md` I12).
/// The twin: the extension bound.
#[test]
fn on_trust_a_literal_of_an_extension_with_no_sort() {
    let (one, _) = NativeRegistry::new(&EXTENSIONS).get("nat").expect("nat");
    let literal_when = |bound: bool| {
        at_both_doors_of(with_extensions, |g| {
            let nat = naturals(g);
            if bound {
                g.bind_native_literals(one, nat).expect("nat binds to ℕ");
            }
            let ts = g.terms();
            let (lit, _) = ts.lit(Lit {
                ext: one,
                bytes: payload(2).into(),
            });
            let (ty, body) = (sort(ts, nat.data, &[], &[]), ts.add(Tm::Lit(lit)));
            Candidate::Definition { ty, body }
        })
    };
    assert_eq!(literal_when(true), ADMITTED);
    assert_eq!(
        literal_when(false),
        refused_alike(ErrorKind::InvalidLiteral)
    );
}

/// A second extension bound to the sort that the first is bound to.
/// `Globals::bind_native_literals`, "Errors": "the sort bound to another extension".
#[test]
fn a_sort_bound_to_two_extensions() {
    let registry = NativeRegistry::new(&EXTENSIONS);
    let (one, _) = registry.get("nat").expect("nat");
    let (other, _) = registry.get("other").expect("other");
    let mut g = with_extensions();
    let nat = naturals(&mut g);
    g.bind_native_literals(one, nat).expect("nat binds to ℕ");
    assert_eq!(
        kind(g.bind_native_literals(other, nat)),
        ErrorKind::Internal
    );
}

/// What the doors say, after `data At : (n : ℕ) → Type 0` with no constructor, of
/// `bad : (x : At n) → At n = λ x. x`, for `n` the literal of the payload `bytes`.
fn with_a_literal_in_the_type(bytes: &[u8]) -> Doors {
    let (one, _) = NativeRegistry::new(&EXTENSIONS).get("nat").expect("nat");
    at_both_doors_of(with_extensions, |g| {
        let nat = naturals(g);
        g.bind_native_literals(one, nat).expect("nat binds to ℕ");
        let at = SortSig {
            name: "At".into(),
            indices: vec![("n".into(), sort(g.terms(), nat.data, &[], &[]))],
        };
        let at = g.add_data(&data(vec![at], vec![])).expect("At");
        let ts = g.terms();
        let (n, _) = ts.lit(Lit {
            ext: one,
            bytes: bytes.into(),
        });
        let (at_n, x) = (sort(ts, at, &[], &[ts.add(Tm::Lit(n))]), ts.name("x"));
        Candidate::Definition {
            ty: ts.add(Tm::Pi(x, at_n, at_n)),
            body: ts.add(Tm::Lam(x, var(ts, 0))),
        }
    })
}

/// The payload `5, 0`, which the extension does not call canonical, in the TYPE of a definition and
/// nowhere in its body. "`scope_check` refuses any other literal, and a non-canonical payload,
/// before typing" (`soundness-ledger.md` I12). The twin: the payload `5`.
#[test]
fn a_literal_that_is_not_canonical_in_the_type_of_a_definition() {
    assert_eq!(with_a_literal_in_the_type(&[5]), ADMITTED);
    assert_eq!(
        with_a_literal_in_the_type(&[5, 0]),
        refused_alike(ErrorKind::InvalidLiteral)
    );
}

// A data signature has more places for a literal. Admission "refuses a literal whose extension is
// not enabled and bound in the session or whose payload the extension's `is_canonical` rejects
// (`ErrorKind::InvalidLiteral`)".

/// What a test writes its declaration from.
struct Written {
    /// `ℕ`, which the extension is bound to.
    nat: TmId,
    zero: TmId,
    /// The literal under test.
    lit: TmId,
    /// `F lit`, for `data F : (n : ℕ) → Type 0`.
    f_lit: TmId,
}

/// `data name : indices → Type 0` with the constructors `cons`.
fn family(name: &str, indices: Vec<(String, TmId)>, cons: Vec<ConSig>) -> DataSig {
    let name = name.into();
    data(vec![SortSig { name, indices }], cons)
}

/// What `Globals::add_data` says of `sig`, written around the literal with the payload `bytes`.
fn declared(bytes: &[u8], sig: impl Fn(&Written) -> DataSig) -> Result<(), ErrorKind> {
    let (ext, _) = NativeRegistry::new(&EXTENSIONS).get("nat").expect("nat");
    let mut g = with_extensions();
    let nat = naturals(&mut g);
    g.bind_native_literals(ext, nat).expect("nat binds to ℕ");
    let over_nat = vec![("n".into(), sort(g.terms(), nat.data, &[], &[]))];
    let f = g.add_data(&family("F", over_nat, vec![])).expect("F");
    let ts = g.terms();
    let (lit, _) = ts.lit(Lit {
        ext,
        bytes: bytes.into(),
    });
    let lit = ts.add(Tm::Lit(lit));
    let sig = sig(&Written {
        nat: sort(ts, nat.data, &[], &[]),
        zero: point(ts, nat.data, 0, &[]),
        lit,
        f_lit: sort(ts, f, &[], &[lit]),
    });
    g.add_data(&sig).map(|_| ()).map_err(|e| e.kind)
}

/// The twin, then the fault: 2 as the extension writes it, and 2 with a zero byte after it.
fn with_two_and_with_two_padded(
    sig: impl Fn(&Written) -> DataSig,
) -> (Result<(), ErrorKind>, Result<(), ErrorKind>) {
    (declared(&[2], &sig), declared(&[2, 0], &sig))
}

const ONLY_THE_PADDED_IS_REFUSED: (Result<(), ErrorKind>, Result<(), ErrorKind>) =
    (Ok(()), Err(ErrorKind::InvalidLiteral));

/// `data X : (k : F lit) → Type 0`.
#[test]
fn a_literal_that_is_not_canonical_in_the_type_of_an_index() {
    let verdicts =
        with_two_and_with_two_padded(|w| family("X", vec![("k".into(), w.f_lit)], vec![]));
    assert_eq!(verdicts, ONLY_THE_PADDED_IS_REFUSED);
}

/// `data X : (n : ℕ) → Type 0` with `c : X lit`, and with `c : (x : X lit) → X zero`.
#[test]
fn a_literal_that_is_not_canonical_as_an_index() {
    let over_nat = |w: &Written| vec![("n".into(), w.nat)];
    let of_the_target = with_two_and_with_two_padded(|w| {
        let c = ConSig {
            target_indices: vec![w.lit],
            ..constant("c")
        };
        family("X", over_nat(w), vec![c])
    });
    assert_eq!(of_the_target, ONLY_THE_PADDED_IS_REFUSED);
    let of_a_recursive_field = with_two_and_with_two_padded(|w| {
        let x = FieldSig::Rec {
            name: "x".into(),
            doms: vec![],
            sort: 0,
            indices: vec![w.lit],
        };
        let c = ConSig {
            fields: vec![x],
            target_indices: vec![w.zero],
            ..constant("c")
        };
        family("X", over_nat(w), vec![c])
    });
    assert_eq!(of_a_recursive_field, ONLY_THE_PADDED_IS_REFUSED);
}

/// `data X : Type 0` with `c : (f : (y : F lit) → X) → X`.
#[test]
fn a_literal_that_is_not_canonical_in_the_domain_of_an_infinitary_field() {
    let verdicts = with_two_and_with_two_padded(|w| {
        let f = FieldSig::Rec {
            name: "f".into(),
            doms: vec![("y".into(), w.f_lit)],
            sort: 0,
            indices: vec![],
        };
        let c = ConSig {
            fields: vec![f],
            ..constant("c")
        };
        family("X", vec![], vec![c])
    });
    assert_eq!(verdicts, ONLY_THE_PADDED_IS_REFUSED);
}

/// Declares a type and gives it with an element of it.
type Declares = fn(&mut Globals) -> (TmId, TmId);

/// What `Globals::bind_native_op` says of `op : ℕ → ℕ → R = λ m n. r` as `nat`'s comparison, for the type `R` and its element `r`
/// that `result` declares.
fn binding_an_operation_into(result: Declares) -> Result<(), Error> {
    let (one, _) = NativeRegistry::new(&EXTENSIONS).get("nat").expect("nat");
    let mut g = with_extensions();
    let nat = naturals(&mut g);
    g.bind_native_literals(one, nat).expect("nat binds to ℕ");
    let (r_ty, r) = result(&mut g);
    let ts = g.terms();
    let from_nat = |ty| ts.add(Tm::Pi(ts.name("n"), sort(ts, nat.data, &[], &[]), ty));
    let lam = |t| ts.add(Tm::Lam(ts.name("n"), t));
    let (ty, body) = (from_nat(from_nat(r_ty)), lam(lam(r)));
    let op = g.add_definition("op", &[], ty, body);
    g.bind_native_op(one, COMPARE, op.expect("op"))
}

/// The first sort of `data` and its first constructor.
fn first_of(data: DataId, g: &Globals) -> (TmId, TmId) {
    let ts = g.terms();
    (sort(ts, data, &[], &[]), point(ts, data, 0, &[]))
}

/// An operation's result type is the extension's sort or "an enumeration (one plain sort without parameters or
/// level parameters whose constructors have no fields)" (`Globals::bind_native_op`). One of two sorts
/// declared together is none, nor is the circle. The twin has three constructors.
#[test]
fn a_native_operation_into_a_type_that_is_no_enumeration() {
    let an_operation_into = |it: Declares| binding_an_operation_into(it).map_err(|e| e.kind);
    let three: Declares = |g| {
        let cons = ["lt", "eq", "gt"].map(constant).into();
        first_of(g.add_data(&plain("Three", cons)).expect("Three"), g)
    };
    assert_eq!(an_operation_into(three), Ok(()));
    let none: [Declares; 2] = [
        |g| {
            let sorts = ["A", "B"].map(|name| SortSig {
                name: name.into(),
                indices: vec![],
            });
            let b = ConSig {
                sort: 1,
                ..constant("b")
            };
            let both = data(sorts.into(), vec![constant("a"), b]);
            first_of(g.add_data(&both).expect("A and B"), g)
        },
        |g| first_of(circle(g), g),
    ];
    for result in none {
        assert_eq!(an_operation_into(result), Err(ErrorKind::InvalidSignature));
    }
}

/// An extension with the caller's `peel` and `construct`, for a pair that do not undo each other.
#[derive(Debug)]
struct Faulty {
    name: &'static str,
    sort: &'static str,
    shape: &'static [&'static [Field]],
    witness: &'static [u8],
    peel: fn(&[u8]) -> Peeled,
    construct: fn(u32, &[&[u8]]) -> Vec<u8>,
}

impl NativeExtension for Faulty {
    fn name(&self) -> &'static str {
        self.name
    }
    fn summary(&self) -> &'static str {
        "a faulty pair"
    }
    fn scalar(&self) -> Option<&dyn ScalarLiterals> {
        Some(self)
    }
}

impl ScalarLiterals for Faulty {
    fn sort(&self) -> &'static str {
        self.sort
    }
    fn shape(&self) -> &'static [&'static [Field]] {
        self.shape
    }
    fn witness(&self) -> Vec<u8> {
        self.witness.to_vec()
    }
    fn peel(&self, bytes: &[u8]) -> Peeled {
        (self.peel)(bytes)
    }
    fn construct(&self, con: u32, fields: &[&[u8]]) -> Vec<u8> {
        (self.construct)(con, fields)
    }
    fn is_canonical(&self, _: &[u8]) -> bool {
        true
    }
    fn print(&self, bytes: &[u8]) -> String {
        format!("{bytes:?}")
    }
    fn parse(&self, _: &str) -> Option<Vec<u8>> {
        None
    }
}

/// A `Faulty` with one literal, the first constructor, which must have no fields: binding opens it.
const fn of_shape(
    name: &'static str,
    sort: &'static str,
    shape: &'static [&'static [Field]],
) -> Faulty {
    Faulty {
        name,
        sort,
        shape,
        witness: &[],
        peel: |_| Peeled {
            con: 0,
            fields: vec![],
        },
        construct: |_, _| vec![],
    }
}

/// Asserts that `verdict` is a refusal of the kind `said` whose message has `words` in it.
fn refused_in_the_words(verdict: Result<(), Error>, said: ErrorKind, words: &str) {
    let Err(e) = verdict else {
        panic!("admitted, where a refusal in the words {words:?} is due")
    };
    assert_eq!(
        e.kind,
        said,
        "the kind of a refusal due in the words {words:?}; it says: {}",
        e.words()
    );
    assert!(
        e.words().contains(words),
        "refused, but not in the words {words:?}: {}",
        e.words()
    );
}

/// What `Globals::bind_native_literals` says of the one extension of `extensions` at the sort `X`, declared
/// with the constructors that `cons` makes.
fn bound_to_x(
    extensions: &'static [ExtensionRef; 1],
    cons: impl Fn(&mut Globals) -> Vec<ConSig>,
) -> Result<(), Error> {
    let (registry, name) = (NativeRegistry::new(extensions), extensions[0].name());
    let (ext, _) = registry.get(name).expect("in the registry");
    let mut g = judged(
        Globals::on(antt_terms::StackBudget::UNLIMITED)
            .with_natives(registry.select(name).expect("in the registry")),
    );
    let cons = cons(&mut g);
    let data = g.add_data(&plain("X", cons)).expect("X");
    g.bind_native_literals(ext, SortRef { data, sort: 0 })
}

/// A field `r : (ȳ : doms) → X`.
fn recursive(doms: Vec<(String, TmId)>) -> FieldSig {
    FieldSig::Rec {
        name: "r".into(),
        doms,
        sort: 0,
        indices: vec![],
    }
}

/// `z : X ∣ s : (Two → X) → X` has the arities that the extension peels into. But a literal would peel to
/// `s` of a literal, where a function is due.
#[test]
fn literals_for_a_sort_with_an_infinitary_field() {
    static BASED: Faulty = of_shape("based", "X", &[&[], &[Field::Own]]);
    static BASED_ALONE: [ExtensionRef; 1] = [&BASED];
    let verdict = bound_to_x(&BASED_ALONE, |g| {
        let two = two(g);
        let from_two = recursive(vec![("y".into(), sort(g.terms(), two, &[], &[]))]);
        let s = ConSig {
            fields: vec![from_two],
            ..constant("s")
        };
        vec![constant("z"), s]
    });
    refused_in_the_words(
        verdict,
        ErrorKind::InvalidSignature,
        "field 1 of constructor `s` is not what the extension peels into",
    );
}

/// An extension that has no scalar literals, bound to a sort.
#[test]
fn literals_of_an_extension_that_has_none() {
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
    static IDLE_ALONE: [ExtensionRef; 1] = [&Idle];
    refused_in_the_words(
        bound_to_x(&IDLE_ALONE, |_| vec![constant("z")]),
        ErrorKind::Internal,
        "has no scalar literals",
    );
}

/// `op : ℕ → ℕ → Two {0}`, for `data Two {ℓ} : Type ℓ = a ∣ b`: an enumeration has no level parameter.
#[test]
fn a_native_operation_into_an_enumeration_over_a_level() {
    let verdict = binding_an_operation_into(|g| {
        let over_a_level = DataSig {
            level_names: vec!["ℓ".into()],
            level: alpha(),
            ..plain("Two", vec![constant("a"), constant("b")])
        };
        let two = g.add_data(&over_a_level).expect("Two {ℓ}");
        let ts = g.terms();
        (sort(ts, two, &[zero()], &[]), point(ts, two, 0, &[]))
    });
    refused_in_the_words(
        verdict,
        ErrorKind::InvalidSignature,
        "must carry literals or be an enumeration",
    );
}

/// `Type 1` and its element `Type 0`: the type and the body of a definition of no interest.
fn type0_in_type1(g: &Globals) -> (TmId, TmId) {
    let ts = g.terms();
    (universe(ts, Level::constant(1)), universe(ts, zero()))
}

/// "the enabled native extensions are fixed before any item is admitted" (`Globals::with_natives`,
/// which panics "If a client's item has already been admitted (or prepared)"): each kind of item,
/// prepared and admitted. The twin is [`with_extensions`].
#[test]
fn extensions_enabled_after_an_item_was_prepared_or_admitted() {
    type Touch = fn(&mut Globals) -> Option<PreparedItem>;
    let touches: [Touch; 6] = [
        |g| {
            let (ty, body) = type0_in_type1(g);
            Some(PreparedItem::Def(g.prepare_definition("A", &[], ty, body)))
        },
        |g| {
            Some(PreparedItem::Data(
                g.prepare_data(plain("D", vec![constant("c")])),
            ))
        },
        |g| Some(PreparedItem::Record(g.prepare_record(&empty_record("R")))),
        |g| {
            let (ty, body) = type0_in_type1(g);
            g.add_definition("A", &[], ty, body).expect("A");
            None
        },
        |g| {
            two(g);
            None
        },
        |g| {
            g.add_record(&empty_record("R")).expect("R");
            None
        },
    ];
    for touch in touches {
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        assert!(g.holds_only_prelude());
        let _held = touch(&mut g);
        assert!(!g.holds_only_prelude());
        let both = NativeRegistry::new(&EXTENSIONS).select("nat,other");
        let both = both.expect("both are in the registry");
        assert!(catch_unwind(AssertUnwindSafe(|| g.with_natives(both))).is_err());
    }
}

// ---- two questions with a yes or a no ----

/// `Type 0 = 0`, as a face of an extension type over one dimension. `Terms::ext_cof_closed` asks
/// whether a face "is built from those binders and `0`, `1` alone". The twin: `i = 0`.
#[test]
fn a_face_of_an_extension_type_that_equates_something_that_is_no_dimension() {
    let g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let ts = g.terms();
    assert!(ts.ext_cof_closed(at_end(ts, 0, Tm::I0), 1));
    let no_dimension = ts.add(Tm::CofEq(universe(ts, zero()), ts.add(Tm::I0)));
    assert!(!ts.ext_cof_closed(no_dimension, 1));
}

// ---- a door in two halves: prepare, then submit ----

/// A record prepared under the name of an installed definition, then submitted. "The front doors
/// refuse a declaration for the first of its names that breaks the rule" (`signatures.md`,
/// "Names"), and preparing looks at no name.
#[test]
fn a_prepared_record_whose_name_is_taken() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let ts = g.terms();
    let (type1, type0) = (universe(ts, Level::constant(1)), universe(ts, zero()));
    g.add_definition("R", &[], type1, type0).expect("R");
    let prepared = g.prepare_record(&empty_record("R"));
    let verdict = loaded(&mut g, [PreparedItem::Record(prepared)]);
    assert_eq!(kind(verdict), ErrorKind::DuplicateDefinition);
}

/// The same of a data declaration, for its sort's name.
#[test]
fn a_prepared_data_declaration_whose_name_is_taken() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let ts = g.terms();
    let (type1, type0) = (universe(ts, Level::constant(1)), universe(ts, zero()));
    g.add_definition("D", &[], type1, type0).expect("D");
    let prepared = g.prepare_data(plain("D", vec![constant("c")]));
    let verdict = loaded(&mut g, [PreparedItem::Data(prepared)]);
    assert_eq!(kind(verdict), ErrorKind::DuplicateDefinition);
}

// ---- a load ----
// `Globals::begin_checking` opens a load, `Worker::check` and `Worker::admit_trusted` are its
// doors and `Globals::finish_checking` installs what they admitted.

/// What the load's doors say of the item that `prepare` makes, alone in its load, in a session
/// where `install` has run.
fn in_a_load(install: fn(&mut Globals), prepare: fn(&mut Globals) -> PreparedItem) -> Doors {
    let at = |on_trust: bool| {
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        install(&mut g);
        let item = prepare(&mut g);
        let checking = g.begin_checking(&[&item]);
        let fresh = || checking.worker(StackBudget::UNLIMITED);
        let verdict = if on_trust {
            fresh().admit_trusted(TrustedAdmission::granted_by_the_user(), item)
        } else {
            fresh().check(item).verdict
        };
        assert_eq!(g.finish_checking(checking), usize::from(verdict.is_ok()));
        verdict.map_err(|e| e.kind)
    };
    Doors {
        checked: at(false),
        on_trust: at(true),
    }
}

/// A definition, a sort, a record and a constructor named `N`, each in a load, after each of the
/// four was installed. A name is tested "against the session's tables" (`signatures.md`, "Names").
/// The twins: nothing installed, and "constructors of different declarations may share a name".
#[test]
fn an_item_of_a_load_named_like_an_installed_one() {
    let installs: [fn(&mut Globals); 5] = [
        |g| {
            let (ty, body) = type0_in_type1(g);
            g.add_definition("N", &[], ty, body)
                .expect("the definition N");
        },
        |g| {
            let n = plain("N", vec![constant("c")]);
            g.add_data(&n).expect("the sort N");
        },
        |g| {
            g.add_record(&empty_record("N")).expect("the record N");
        },
        |g| {
            let d = plain("D", vec![constant("N")]);
            g.add_data(&d).expect("the constructor N");
        },
        |_| {},
    ];
    let loads: [fn(&mut Globals) -> PreparedItem; 4] = [
        |g| {
            let (ty, body) = type0_in_type1(g);
            PreparedItem::Def(g.prepare_definition("N", &[], ty, body))
        },
        |g| PreparedItem::Data(g.prepare_data(plain("N", vec![constant("d")]))),
        |g| PreparedItem::Record(g.prepare_record(&empty_record("N"))),
        |g| PreparedItem::Data(g.prepare_data(plain("E", vec![constant("N")]))),
    ];
    for (i, install) in installs.into_iter().enumerate() {
        for (j, load) in loads.into_iter().enumerate() {
            let (two_constructors, nothing_installed) = ((i, j) == (3, 3), i == 4);
            let expected = if two_constructors || nothing_installed {
                ADMITTED
            } else {
                refused_alike(ErrorKind::DuplicateDefinition)
            };
            assert_eq!(
                in_a_load(install, load),
                expected,
                "installed #{i}, loaded #{j}"
            );
        }
    }
}

/// An item that bears `name`: as a definition, a sort, a record, the second constructor and the
/// second sort of a declaration. Its other names are made of `tag`.
const BEARERS: [fn(&mut Globals, &str, &str) -> PreparedItem; 5] = [
    |g, name, _| {
        let (ty, body) = type0_in_type1(g);
        PreparedItem::Def(g.prepare_definition(name, &[], ty, body))
    },
    |g, name, tag| {
        PreparedItem::Data(g.prepare_data(plain(name, vec![constant(&format!("c{tag}"))])))
    },
    |g, name, _| PreparedItem::Record(g.prepare_record(&empty_record(name))),
    |g, name, tag| {
        let cons = vec![constant(&format!("c{tag}")), constant(name)];
        PreparedItem::Data(g.prepare_data(plain(&format!("D{tag}"), cons)))
    },
    |g, name, tag| {
        let sort = |called: &str| SortSig {
            name: called.into(),
            indices: vec![],
        };
        let sorts = vec![sort(&format!("S{tag}")), sort(name)];
        PreparedItem::Data(g.prepare_data(data(sorts, vec![constant(&format!("c{tag}"))])))
    },
];

/// Two items named `N` in ONE load, each of the five kinds after each, at each of the load's four
/// doors: side by side, and with another item of the holder's kind between them. A name is tested
/// "against what the load's *earlier* items in file order declare, whatever order they are checked
/// in" (`signatures.md`, "Duplicates"): so they are judged last to first. The later one is refused,
/// unless both are constructors: "constructors of different declarations may share a name"
/// ("Names"). (A data declaration and a record are installed first, so that no kind's ids count
/// from 0 in the load.)
#[test]
fn an_item_of_a_load_named_like_an_earlier_one_of_the_load() {
    let doors = [
        "check",
        "on trust",
        "a worker's check",
        "a worker, on trust",
    ];
    for (i, holder) in BEARERS.into_iter().enumerate() {
        for (j, taker) in BEARERS.into_iter().enumerate() {
            for (between, door) in doors.iter().flat_map(|d| [(false, *d), (true, *d)]) {
                let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
                g.add_data(&plain("D0", vec![constant("c0")])).expect("D0");
                g.add_record(&empty_record("R0")).expect("R0");
                let mut items = vec![holder(&mut g, "N", "1")];
                if between {
                    items.push(holder(&mut g, "M", "2"));
                }
                items.push(taker(&mut g, "N", "3"));
                let two_constructors = (i, j) == (3, 3);
                let mut expected = vec![Ok(()); items.len()];
                if !two_constructors {
                    expected[items.len() - 1] = Err(ErrorKind::DuplicateDefinition);
                }
                let checking = g.begin_checking(&items.iter().collect::<Vec<_>>());
                let fresh = || checking.worker(StackBudget::UNLIMITED);
                let mut worker = checking.worker(StackBudget::UNLIMITED);
                let grant = TrustedAdmission::granted_by_the_user;
                let mut judge = |item| match door {
                    "check" => fresh().check(item).verdict,
                    "on trust" => fresh().admit_trusted(grant(), item),
                    "a worker's check" => worker.check(item).verdict,
                    _ => worker.admit_trusted(grant(), item),
                };
                let mut said: Vec<_> = (items.into_iter().rev())
                    .map(|item| judge(item).map_err(|e| e.kind))
                    .collect();
                said.reverse();
                let which = format!("#{i}, then #{j}; between: {between}; {door}");
                assert_eq!(said, expected, "{which}");
                let admitted = expected.iter().filter(|v| v.is_ok()).count();
                assert_eq!(g.finish_checking(checking), admitted, "{which}");
                let held = usize::from(g.lookup("N").is_some())
                    + usize::from(g.lookup_data("N").is_some());
                let bearers = held + g.cons_named("N").len();
                assert_eq!(bearers, 1 + usize::from(two_constructors), "{which}");
            }
        }
    }
}

/// A load begun on one session and finished by another. `Globals::finish_checking` panics "If
/// `checking` was begun on another session".
#[test]
#[should_panic(expected = "begun on another session")]
fn a_load_finished_by_another_session() {
    let (mut a, mut b) = (
        judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
        judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
    );
    let item = PreparedItem::Data(a.prepare_data(plain("D", vec![constant("c")])));
    let checking = a.begin_checking(&[&item]);
    let outcome = checking.worker(StackBudget::UNLIMITED).check(item);
    outcome.verdict.expect("D");
    b.finish_checking(checking);
}

/// `λ A f x. f x .g` at `(A : Type 0) → (A → A) → A → A`, and `A` has no field. The twin has no projection.
#[test]
fn a_projection_that_the_type_does_not_have_is_not_admitted() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let (ty, twin, body) = {
        let ts = g.terms();
        let [a, f, x] = ["A", "f", "x"].map(|name| ts.name(name));
        let arrow = ts.add(Tm::Pi(x, var(ts, 0), var(ts, 1)));
        let result = ts.add(Tm::Pi(x, var(ts, 1), var(ts, 2)));
        let ty = ts.add(Tm::Pi(
            a,
            universe(ts, zero()),
            ts.add(Tm::Pi(f, arrow, result)),
        ));
        let under = |t| ts.add(Tm::Lam(a, ts.add(Tm::Lam(f, ts.add(Tm::Lam(x, t))))));
        let call = ts.add(Tm::App(var(ts, 1), var(ts, 0)));
        (ty, under(call), under(ts.add(Tm::Proj(call, ts.name("g")))))
    };
    assert!(g.add_definition("twin", &[], ty, twin).is_ok());
    assert!(g.add_definition("t", &[], ty, body).is_err());
}

// ---- a level by its summands ----

/// `α + (LIMIT + 1)`. `Level::from_summands`: "`None` past [`Level::LIMIT`]". The twin:
/// `α + LIMIT`.
#[test]
fn a_level_that_adds_more_than_the_limit_to_a_parameter() {
    let alpha_plus = |k| Level::from_summands(0, &[(LevelParam(0), k)]);
    assert!(alpha_plus(Level::LIMIT).is_some());
    assert!(alpha_plus(Level::LIMIT + 1).is_none());
}

/// `bad = λ A x i. λ [i = 0]. [i = 0 ↦ x | … | r = 0 ↦ t]`: a system of 2¹⁵ + 1 clauses, a run of 2¹⁶ + 2
/// parts, whose last clause alone has `r` and `t` (as indices) in place of `i` and `x`.
fn a_long_system(g: &mut Globals, r: u32, t: u32) -> Candidate {
    let ts = g.terms();
    // (A : Type 0) (x : A) (i : 𝕀) → [i = 0] → A
    let proofs = ts.add(Tm::PrfType(at_end(ts, 0, Tm::I0)));
    let ty = ts.add(Tm::Pi(ts.name("_"), proofs, var(ts, 3)));
    let ty = ts.add(Tm::Pi(ts.name("i"), ts.add(Tm::IType), ty));
    let ty = ts.add(Tm::Pi(ts.name("x"), var(ts, 0), ty));
    let ty = ts.add(Tm::Pi(ts.name("A"), universe(ts, zero()), ty));
    let clauses = (1 << 15) + 1;
    let mut parts = Vec::with_capacity(2 * clauses);
    for k in 1..=clauses {
        let (r, t) = if k == clauses { (r, t) } else { (I, X) };
        parts.push(at_end(ts, r, Tm::I0));
        parts.push(var(ts, t));
    }
    let system = ts.add(Tm::Sys(ts.args(&parts)));
    let body = ts.add(Tm::LamP(at_end(ts, 0, Tm::I0), system));
    let body = ts.add(Tm::ILam(ts.name("i"), body));
    let body = ts.add(Tm::Lam(ts.name("x"), body));
    let body = ts.add(Tm::Lam(ts.name("A"), body));
    Candidate::Definition { ty, body }
}

// Indices in a clause of `a_long_system`, under the proof: `x`, `i`, and the first that is not bound.
const X: u32 = 2;
const I: u32 = 1;
const UNBOUND: u32 = 4;

/// The scope pass reads a long run to its end. A pass that took the run's length in sixteen bits
/// would see the first clause only, and the door on trust would admit an open term. The twin is
/// asked on trust alone: at this size the checked door stops it at a limit.
#[test]
fn an_unbound_index_in_the_last_of_32_769_clauses() {
    let doors = at_both_doors(|g| a_long_system(g, I, UNBOUND));
    assert_eq!(doors, refused_alike(ErrorKind::UnboundVariable));
    let twin = on_trust_of(
        || judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
        |g| a_long_system(g, I, X),
    );
    assert_eq!(twin, Ok(()), "the twin");
}

/// It holds the last clause to its classes too. The last face is `x = 0`: `x` is bound, but it is a
/// term and no dimension. (An ill-typed TERM in the last clause cannot be told from an honest one at
/// this size: each clause is compared with all before it, and the step limit comes first.)
#[test]
fn a_face_that_is_no_cofibration_in_the_last_of_32_769_clauses() {
    let doors = at_both_doors(|g| a_long_system(g, X, X));
    assert_eq!(doors, refused_alike(ErrorKind::IllSorted));
}

/// A class of raw text (`docs/kernel/raw-terms.md`, section 2). The first four are the classes of
/// variables too.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Class {
    Dim,
    Cof,
    Proof,
    Term,
    /// A pretype by its shape. A part that asks for one takes a term too: it is the grammar's K.
    Pretype,
    /// `𝕀`, `𝔽` or `[φ]`, which stand as a Π's domain alone.
    Sort,
}

const CLASSES: [Class; 6] = [
    Class::Dim,
    Class::Cof,
    Class::Proof,
    Class::Term,
    Class::Pretype,
    Class::Sort,
];

/// The plainest text of a class: `0`, `⊤`, `*`, `Type 0`, `𝕀 → Type 0`, `𝕀`.
fn plain_text(ts: &Terms, class: Class) -> TmId {
    match class {
        Class::Dim => ts.add(Tm::I0),
        Class::Cof => ts.add(Tm::CofTop),
        Class::Proof => ts.add(Tm::Prf),
        Class::Term => universe(ts, zero()),
        Class::Pretype => {
            let (interval, type0) = (ts.add(Tm::IType), universe(ts, zero()));
            ts.add(Tm::Pi(ts.name("_"), interval, type0))
        }
        Class::Sort => ts.add(Tm::IType),
    }
}

/// Text of the class `asked` that holds `x`, a variable of the class `of`, at a place for no other class
/// of variable: `x` itself, `x = x`, `λ [x = x]. Type 0` or `λ [x]. Type 0`. For a proof it is
/// `(Type 0) x`: an argument is the one place where `*` may stand.
fn mentioning(ts: &Terms, x: TmId, of: Class, asked: Class) -> TmId {
    let type0 = plain_text(ts, Class::Term);
    match (of, asked) {
        _ if of == asked => x,
        (Class::Dim, Class::Cof) => ts.add(Tm::CofEq(x, x)),
        (Class::Dim, Class::Term) => ts.add(Tm::LamP(ts.add(Tm::CofEq(x, x)), type0)),
        (Class::Cof, Class::Term) => ts.add(Tm::LamP(x, type0)),
        (Class::Proof, Class::Term) => ts.add(Tm::App(type0, x)),
        _ => panic!("no text of the class {asked:?} mentions a variable of the class {of:?}"),
    }
}

/// Where a form stands.
#[derive(Clone, Copy)]
enum Stands {
    /// A term: `bad : Type 0 = form`.
    Body,
    /// A cofibration: `bad : Type 0 = λ [form]. Type 0`.
    Face,
    /// What is no term: `bad : form → Type 0 = Type 0`.
    Domain,
}

/// A part of a form: the class of text that it asks for, and the classes of the variables that the
/// form binds over it, the outermost first.
type Part = (Class, &'static [Class]);

/// A cubical form, for [`on_trust_beneath_each_cubical_form`], written out by hand from
/// `docs/kernel/raw-terms.md`, section 3, and the documentation of `enum Tm`, and from no walk of the
/// kernel's.
struct Cubical {
    name: &'static str,
    stands: Stands,
    /// The form over these parts. It writes the binders over them.
    build: fn(&Terms, &[TmId]) -> Tm,
    parts: &'static [Part],
}

/// Whether [`CUBICAL`] owes the form an entry. There is an arm for each form and no catch-all, so a
/// form added to `Tm` stops this file from compiling until it has an arm here. Whoever puts it in the
/// last arm owes `CUBICAL` its entries, and raises the 23 in the test.
fn is_cubical_with_parts(t: Tm) -> bool {
    match t {
        Tm::Var(_)
        | Tm::Def(..)
        | Tm::Let(..)
        | Tm::The(..)
        | Tm::Type(_)
        | Tm::Pi(..)
        | Tm::Lam(..)
        | Tm::App(..)
        | Tm::RecTy(_)
        | Tm::Rec(_)
        | Tm::Proj(..)
        | Tm::Meta(_)
        | Tm::DataTy(..)
        | Tm::Con(..)
        | Tm::Lit(_)
        | Tm::Elim(..)
        | Tm::PathCon(..)
        | Tm::RecordTy(..) => false,
        Tm::IType | Tm::I0 | Tm::I1 | Tm::CofType | Tm::CofTop | Tm::CofBot | Tm::Prf => false,
        Tm::CofSym(_) => false,
        // (these stand only inside another form, and are written in its entry)
        Tm::Bind(..) | Tm::ExtBody(..) | Tm::Spec(_) => false,
        Tm::CofEq(..)
        | Tm::CofAnd(..)
        | Tm::CofOr(..)
        | Tm::PrfType(_)
        | Tm::ILam(..)
        | Tm::CLam(..)
        | Tm::LamP(..)
        | Tm::Ext(..)
        | Tm::ExtLam(..)
        | Tm::ExtApp(_)
        | Tm::SubTy(..)
        | Tm::InS(_)
        | Tm::OutS(..)
        | Tm::Sys(_)
        | Tm::Coe(..)
        | Tm::FCoe(..)
        | Tm::TCoe(_)
        | Tm::HCom(_)
        | Tm::V(..)
        | Tm::VIn(_)
        | Tm::VProj(_)
        | Tm::Box(_)
        | Tm::Cap(_) => true,
    }
}

/// `z. t`
fn line(ts: &Terms, t: TmId) -> TmId {
    ts.add(Tm::Bind(ts.name("z"), t))
}

/// `Ext (ī). A [φ₁ ↦ u₁ | …]` with `dims` binders, from `A, φ₁, u₁, …`.
fn ext(ts: &Terms, dims: u32, p: &[TmId]) -> Tm {
    let body = Tm::ExtBody(p[0], ts.add(Tm::Sys(ts.args(&p[1..]))));
    (0..dims).fold(body, |t, _| Tm::Ext(ts.name("i"), ts.add(t)))
}

/// The run `p` with `z.` written round each of `lines`.
fn with_lines(ts: &Terms, p: &[TmId], lines: impl Fn(usize) -> bool) -> Args {
    let part = |(k, &t)| if lines(k) { line(ts, t) } else { t };
    ts.args(&p.iter().enumerate().map(part).collect::<Vec<_>>())
}

/// `r, s, A, a`, then groups of `group` parts, of which the second is a tube.
fn with_tubes(ts: &Terms, p: &[TmId], group: usize) -> Args {
    with_lines(ts, p, |k| k >= 4 && (k - 4) % group == 1)
}

/// A form whose run has no fixed length stands at several sizes, so that a pass that read only its
/// first clause, dimension, index, tube or side would be seen.
const CUBICAL: [Cubical; 41] = {
    use Class::{Cof, Dim, Pretype, Proof, Term};
    use Stands::{Body, Domain, Face};
    const fn form(
        name: &'static str,
        stands: Stands,
        build: fn(&Terms, &[TmId]) -> Tm,
        parts: &'static [Part],
    ) -> Cubical {
        Cubical {
            name,
            stands,
            build,
            parts,
        }
    }
    const R: Part = (Dim, &[]);
    const F: Part = (Cof, &[]);
    const T: Part = (Term, &[]);
    const K: Part = (Pretype, &[]);
    // under one, two and three dimensions
    const F1: Part = (Cof, &[Dim]);
    const T1: Part = (Term, &[Dim]);
    const F2: Part = (Cof, &[Dim; 2]);
    const T2: Part = (Term, &[Dim; 2]);
    const F3: Part = (Cof, &[Dim; 3]);
    const T3: Part = (Term, &[Dim; 3]);
    // under a cofibration variable, and under a proof variable
    const TA: Part = (Term, &[Cof]);
    const TP: Part = (Term, &[Proof]);
    // (its third part is the parameter of the session's first sort)
    let tcoe: fn(&Terms, &[TmId]) -> Tm = |ts, p| {
        let mut p = p.to_vec();
        let x = sort(ts, DataId(0), &[], &[]);
        p[2] = ts.add(Tm::Spec(ts.args(&[x, p[2]])));
        Tm::TCoe(with_lines(ts, &p, |k| k == 2))
    };
    let hcom: fn(&Terms, &[TmId]) -> Tm = |ts, p| Tm::HCom(with_tubes(ts, p, 2));
    let a_box: fn(&Terms, &[TmId]) -> Tm = |ts, p| Tm::Box(with_tubes(ts, p, 3));
    let cap: fn(&Terms, &[TmId]) -> Tm = |ts, p| Tm::Cap(with_tubes(ts, p, 2));
    [
        form("r = s", Face, |_, p| Tm::CofEq(p[0], p[1]), &[R, R]),
        form("φ ∧ ψ", Face, |_, p| Tm::CofAnd(p[0], p[1]), &[F, F]),
        form("φ ∨ ψ", Face, |_, p| Tm::CofOr(p[0], p[1]), &[F, F]),
        form("[φ]", Domain, |_, p| Tm::PrfType(p[0]), &[F]),
        form(
            "λ i over 𝕀",
            Body,
            |ts, p| Tm::ILam(ts.name("i"), p[0]),
            &[T1],
        ),
        form(
            "λ α over 𝔽",
            Body,
            |ts, p| Tm::CLam(ts.name("α"), p[0]),
            &[TA],
        ),
        form("λ [φ]", Body, |_, p| Tm::LamP(p[0], p[1]), &[F, TP]),
        form("Ext (i), no face", Body, |ts, p| ext(ts, 1, p), &[T1]),
        form(
            "Ext (i), one face",
            Body,
            |ts, p| ext(ts, 1, p),
            &[T1, F1, T1],
        ),
        form(
            "Ext (i j), two faces",
            Body,
            |ts, p| ext(ts, 2, p),
            &[T2, F2, T2, F2, T2],
        ),
        form(
            "Ext (i j k), three faces",
            Body,
            |ts, p| ext(ts, 3, p),
            &[T3, F3, T3, F3, T3, F3, T3],
        ),
        form("⟨i⟩ t", Body, |ts, p| Tm::ExtLam(ts.name("i"), p[0]), &[T1]),
        form("e @ r", Body, |ts, p| Tm::ExtApp(ts.args(p)), &[T, R]),
        form("e @ r s", Body, |ts, p| Tm::ExtApp(ts.args(p)), &[T, R, R]),
        form(
            "e @ r s t",
            Body,
            |ts, p| Tm::ExtApp(ts.args(p)),
            &[T, R, R, R],
        ),
        form(
            "Sub",
            Domain,
            |_, p| Tm::SubTy(p[0], p[1], p[2]),
            &[K, F, T],
        ),
        form("in_s", Body, |_, p| Tm::InS(p[0]), &[T]),
        form("out_s", Body, |_, p| Tm::OutS(p[0]), &[T]),
        form(
            "a system of one",
            Body,
            |ts, p| Tm::Sys(ts.args(p)),
            &[F, T],
        ),
        form(
            "a system of three",
            Body,
            |ts, p| Tm::Sys(ts.args(p)),
            &[F, T, F, T, F, T],
        ),
        form(
            "a system where a pretype may stand",
            Domain,
            |ts, p| Tm::Sys(ts.args(p)),
            &[F, K],
        ),
        form(
            "coe",
            Body,
            |ts, p| Tm::Coe(p[0], p[1], line(ts, p[2]), p[3]),
            &[R, R, T1, T],
        ),
        form(
            "fcoe",
            Body,
            |ts, p| Tm::FCoe(p[0], p[1], line(ts, p[2]), p[3]),
            &[R, R, T1, T],
        ),
        form("tcoe, no index", Body, tcoe, &[R, R, T1, T]),
        form("tcoe, one index", Body, tcoe, &[R, R, T1, T, T]),
        form("tcoe, three indices", Body, tcoe, &[R, R, T1, T, T, T, T]),
        form("hcom, no tube", Body, hcom, &[R, R, T, T]),
        form("hcom, one tube", Body, hcom, &[R, R, T, T, F, T1]),
        form("hcom, two tubes", Body, hcom, &[R, R, T, T, F, T1, F, T1]),
        form(
            "hcom, three tubes",
            Body,
            hcom,
            &[R, R, T, T, F, T1, F, T1, F, T1],
        ),
        form(
            "V",
            Body,
            |_, p| Tm::V(p[0], p[1], p[2], p[3]),
            &[R, T, T, T],
        ),
        form(
            "vin",
            Body,
            |ts, p| Tm::VIn(ts.args(p)),
            &[R, T, T, T, T, T],
        ),
        form(
            "vproj",
            Body,
            |ts, p| Tm::VProj(ts.args(p)),
            &[R, T, T, T, T],
        ),
        form("box, no side", Body, a_box, &[R, R, T, T]),
        form("box, one side", Body, a_box, &[R, R, T, T, F, T1, T]),
        form(
            "box, two sides",
            Body,
            a_box,
            &[R, R, T, T, F, T1, T, F, T1, T],
        ),
        form(
            "box, three sides",
            Body,
            a_box,
            &[R, R, T, T, F, T1, T, F, T1, T, F, T1, T],
        ),
        form("cap, no tube", Body, cap, &[R, R, T, T]),
        form("cap, one tube", Body, cap, &[R, R, T, T, F, T1]),
        form("cap, two tubes", Body, cap, &[R, R, T, T, F, T1, F, T1]),
        form(
            "cap, three tubes",
            Body,
            cap,
            &[R, R, T, T, F, T1, F, T1, F, T1],
        ),
    ]
};

impl Cubical {
    /// Plain text of its class for each part.
    fn plain_parts(&self, ts: &Terms) -> Vec<TmId> {
        (self.parts.iter())
            .map(|&(class, _)| plain_text(ts, class))
            .collect()
    }

    /// The form with `x` as its part `part` and plain text in the others, at a place where it may stand.
    fn with(&self, g: &mut Globals, part: usize, x: &dyn Fn(&Terms) -> TmId) -> Candidate {
        g.add_data(&plain("X", vec![])).expect("X");
        let (ts, x) = (g.terms(), x(g.terms()));
        let mut parts = self.plain_parts(ts);
        parts[part] = x;
        let form = (self.build)(ts, &parts);
        assert!(
            is_cubical_with_parts(form),
            "{}: CUBICAL has an entry that is no cubical form with parts",
            self.name
        );
        let (form, type0) = (ts.add(form), universe(ts, zero()));
        let (ty, body) = match self.stands {
            Stands::Body => (type0, form),
            Stands::Face => (type0, ts.add(Tm::LamP(form, type0))),
            Stands::Domain => (ts.add(Tm::Pi(ts.name("_"), form, type0)), type0),
        };
        Candidate::Definition { ty, body }
    }
}

/// What stands in the part under test: its name, and the text.
type Planted = (String, Box<dyn Fn(&Terms) -> TmId>);

fn planted(name: impl Into<String>, text: impl Fn(&Terms) -> TmId + 'static) -> Planted {
    (name.into(), Box::new(text))
}

/// On trust only the walk judges a term (`docs/soundness-ledger.md` I13). A part that it left out, or
/// read under a binder too many, would let an open term in. A part that it read at another class, or
/// a binder whose variable it gave another class, would let in what is no raw term.
///
/// So each part of the 23 cubical forms that have parts holds in turn, under the binders over it:
/// definition #99, a hole, the first index that is not bound, plain text of each class that the part
/// does not take, each bound variable of another class than the part's, and a proof variable as an
/// argument. The other parts hold plain text of their classes. The twins have in the part under test
/// plain text of each class that it takes, or a bound variable (but a proof's) at a place for its
/// class alone. None is well typed, so they are asked on trust alone.
#[test]
fn on_trust_beneath_each_cubical_form() {
    let mut wrong = Vec::new();
    let mut places = 0;
    let mut forms = std::collections::HashSet::new();
    for form in &CUBICAL {
        for (part, &(asked, binders)) in form.parts.iter().enumerate() {
            places += 1;
            let place = format!("{}, part {part}", form.name);
            let unbound = Ix(binders.len() as u32);
            let mut faults = vec![
                (
                    planted("definition #99", |ts| {
                        ts.add(Tm::Def(DefId(99), levels(ts, &[])))
                    }),
                    ErrorKind::UnknownDefinition,
                ),
                (
                    planted("a hole", |ts| ts.add(Tm::Meta(MetaId(0)))),
                    ErrorKind::MetaInKernel,
                ),
                (
                    planted("the first index that is not bound", move |ts| {
                        ts.add(Tm::Var(unbound))
                    }),
                    ErrorKind::UnboundVariable,
                ),
            ];
            let mut twins = Vec::new();
            for class in CLASSES {
                let name = format!("plain text of the class {class:?}");
                let text = planted(name, move |ts| plain_text(ts, class));
                if class == asked || (class, asked) == (Class::Term, Class::Pretype) {
                    twins.push(text);
                } else {
                    faults.push((text, ErrorKind::IllSorted));
                }
            }
            for (x, &class) in binders.iter().rev().enumerate() {
                let x = Ix(x as u32);
                if class != asked {
                    let name = format!("index {}, of the class {class:?}", x.0);
                    let bare = planted(name, move |ts| ts.add(Tm::Var(x)));
                    faults.push((bare, ErrorKind::IllSorted));
                }
                let name = format!("index {} at a place for the class {class:?}", x.0);
                let placed = planted(name, move |ts| {
                    mentioning(ts, ts.add(Tm::Var(x)), class, asked)
                });
                match class {
                    Class::Proof => faults.push((placed, ErrorKind::IllSorted)),
                    _ => twins.push(placed),
                }
            }
            // (a panic is one more wrong answer, and the places after it are still asked)
            for ((what, fault), said) in &faults {
                let doors = || at_both_doors(|g| form.with(g, part, fault));
                match catch_unwind(AssertUnwindSafe(doors)) {
                    Ok(doors) if doors == refused_alike(*said) => {}
                    Ok(doors) => wrong.push(format!(
                        "{place}, {what}: both doors should refuse with {said:?}, but {doors:?}"
                    )),
                    Err(_) => wrong.push(format!(
                        "{place}, {what}: a door panicked where both should refuse with {said:?} (its words are above)"
                    )),
                }
            }
            for (what, twin) in &twins {
                let new = || judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
                let door = || on_trust_of(new, |g| form.with(g, part, twin));
                match catch_unwind(AssertUnwindSafe(door)) {
                    Ok(Ok(())) => {}
                    Ok(Err(e)) => wrong.push(format!(
                        "{place}: the twin with {what} is refused on trust: {e:?}"
                    )),
                    Err(_) => wrong.push(format!(
                        "{place}: the door on trust panicked at the twin with {what} (its words are above)"
                    )),
                }
            }
        }
        let ts = Terms::new();
        let built = (form.build)(&ts, &form.plain_parts(&ts));
        forms.insert(std::mem::discriminant(&built));
    }
    assert_eq!(
        forms.len(),
        23,
        "the cubical forms that have parts, as CUBICAL has them"
    );
    assert_eq!(places, 181, "the parts of CUBICAL");
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The line of a `tcoe` holds the name of a data sort, and then terms. Nothing else stands for the name, whatever its value, and no term stands for the line.
#[test]
fn on_trust_the_line_of_a_tcoe_names_its_sort() {
    type Line = fn(&Terms, TmId, TmId) -> Tm;
    let others: [(&str, Line); 8] = [
        ("a variable", |_, _, _| Tm::Var(Ix(1))),
        ("a definition", |ts, _, _| {
            Tm::Def(DefId(0), levels(ts, &[zero()]))
        }),
        ("a λ", |ts, x, _| Tm::Lam(ts.name("n"), x)),
        ("a let", |ts, x, t| Tm::Let(ts.name("y"), t, t, x)),
        ("an ascription", |_, x, t| Tm::The(t, x)),
        ("a split", |ts, x, _| {
            Tm::Sys(ts.args(&[ts.add(Tm::CofTop), x]))
        }),
        ("a path's end", |ts, x, _| {
            Tm::ExtApp(ts.args(&[x, ts.add(Tm::I0)]))
        }),
        ("an eliminator", |ts, _, _| {
            let sort = SortRef {
                data: DataId(0),
                sort: 0,
            };
            Tm::Elim(sort, levels(ts, &[zero()]))
        }),
    ];
    // `λ y. tcoe 0 0 (z. head t … t) ⟨⟩ t`
    let along = |g: &mut Globals, head: Option<Line>, given: usize, spec: bool| {
        let x = g.add_data(&plain("X", vec![])).expect("X");
        let [t, above] = [0, 1].map(|l| universe(g.terms(), Level::constant(l)));
        g.add_definition("d", &[], above, t).expect("d");
        let ts = g.terms();
        let x = sort(ts, x, &[], &[]);
        let head = head.map_or(x, |head| ts.add(head(ts, x, t)));
        let parts = [vec![head], vec![t; given]].concat();
        let body = match spec {
            true => ts.add(Tm::Spec(ts.args(&parts))),
            false => apps(ts, head, &parts[1..]),
        };
        let (i0, line) = (ts.add(Tm::I0), line(ts, body));
        let tcoe = ts.add(Tm::TCoe(ts.args(&[i0, i0, line, t])));
        let body = ts.add(Tm::Lam(ts.name("y"), tcoe));
        Candidate::Definition { ty: t, body }
    };
    for given in [0, 1, 2] {
        for (what, head) in others {
            let doors = at_both_doors(|g| along(g, Some(head), given, true));
            assert_eq!(doors, refused_alike(ErrorKind::IllSorted), "{what}");
        }
        let [spec, term] = [true, false].map(|spec| at_both_doors(|g| along(g, None, given, spec)));
        assert_eq!(spec.on_trust, Ok(()));
        assert_eq!(term, refused_alike(ErrorKind::IllSorted));
    }
}

/// A bare binder `z. t` and the body of an extension type are text of no class. Each stands only where
/// a form writes it, and there nothing else may stand (`docs/kernel/raw-terms.md`, sections 3 and 6).
/// The twins are [`CUBICAL`]'s. Below, `r` is `0` and `t` is `Type 0`. (`Terms::add` takes no `@` without a
/// dimension.)
#[test]
fn a_binder_too_few_or_too_many() {
    fn none(ts: &Terms) -> TmId {
        ts.add(Tm::Sys(ts.args(&[])))
    }
    fn top(ts: &Terms) -> TmId {
        ts.add(Tm::CofTop)
    }
    type Written = fn(&Terms, TmId, TmId) -> Tm;
    let shapes: [(&str, Written); 14] = [
        ("z. t", |ts, _, t| Tm::Bind(ts.name("z"), t)),
        ("t (z. t)", |ts, _, t| Tm::App(t, line(ts, t))),
        ("t [], the body of an extension type", |ts, _, t| {
            Tm::ExtBody(t, none(ts))
        }),
        ("coe r r t t", |_, r, t| Tm::Coe(r, r, t, t)),
        ("coe r r (z. z. t) t", |ts, r, t| {
            Tm::Coe(r, r, line(ts, line(ts, t)), t)
        }),
        ("fcoe r r t t", |_, r, t| Tm::FCoe(r, r, t, t)),
        ("tcoe r r t t", |ts, r, t| Tm::TCoe(ts.args(&[r, r, t, t]))),
        ("the line of a tcoe as a term", |ts, _, t| {
            Tm::Spec(ts.args(&[t]))
        }),
        ("hcom r r t [⊤ ↦ t] t", |ts, r, t| {
            Tm::HCom(ts.args(&[r, r, t, t, top(ts), t]))
        }),
        ("box r r t [⊤ ↦ t t] t", |ts, r, t| {
            Tm::Box(ts.args(&[r, r, t, t, top(ts), t, t]))
        }),
        ("cap r r t [⊤ ↦ t] t", |ts, r, t| {
            Tm::Cap(ts.args(&[r, r, t, t, top(ts), t]))
        }),
        ("Ext (i). t", |ts, _, t| Tm::Ext(ts.name("i"), t)),
        ("Ext (i). t t, whose boundary is no system", |ts, _, t| {
            Tm::Ext(ts.name("i"), ts.add(Tm::ExtBody(t, t)))
        }),
        ("t @ (z. r)", |ts, r, t| {
            Tm::ExtApp(ts.args(&[t, line(ts, r)]))
        }),
    ];
    for (name, written) in shapes {
        let doors = at_both_doors(|g| {
            let ts = g.terms();
            let (r, t) = (plain_text(ts, Class::Dim), plain_text(ts, Class::Term));
            let body = ts.add(written(ts, r, t));
            Candidate::Definition { ty: t, body }
        });
        assert_eq!(doors, refused_alike(ErrorKind::IllSorted), "{name}");
    }
}

/// A session's arena can be sized by hand (`ArenaCapacity`'s fields are public). One with no room for the
/// kernel's own names, or for its built-in definitions, is an `Err` of `Globals::try_with_limits`. Each
/// table is tried at every size from nothing up to the least at which the session opens, the other two at
/// the least size that `ArenaCapacity::with_nodes` gives. So the arena fills at every place where it can:
/// as it is made, as the prelude's text is read, and inside the check of a built-in definition.
#[test]
fn an_arena_too_small_for_the_prelude() {
    use antt_terms::ReserveError;
    use antt_terms::syntax::ArenaCapacity;
    let least = ArenaCapacity::with_nodes(0);
    let opened = |arena| {
        Globals::try_with_limits(Limits::on(antt_terms::StackBudget::UNLIMITED).with_arena(arena))
            .map(|_| ())
    };
    opened(least).expect("the least size that a flag can ask for");
    type Sized = fn(usize) -> ArenaCapacity;
    let tables: [(Sized, usize); 3] = [
        (
            |nodes| ArenaCapacity {
                nodes,
                ..ArenaCapacity::with_nodes(0)
            },
            least.nodes,
        ),
        (
            |runs| ArenaCapacity {
                runs,
                ..ArenaCapacity::with_nodes(0)
            },
            least.runs,
        ),
        (
            |interned| ArenaCapacity {
                interned,
                ..ArenaCapacity::with_nodes(0)
            },
            least.interned,
        ),
    ];
    for (sized, ample) in tables {
        let enough = (0..=ample)
            .find(|&size| match opened(sized(size)) {
                Ok(()) => true,
                Err(why) => {
                    assert_eq!(why, ReserveError::NoRoom, "{:?}", sized(size));
                    false
                }
            })
            .expect("the least size that a flag can ask for opens");
        // (the sweep met refusals: no table can be next to nothing)
        assert!(enough > 8, "{:?}", sized(enough));
        for more in enough..enough + 16 {
            opened(sized(more)).unwrap_or_else(|why| panic!("{:?}: {why}", sized(more)));
        }
    }
}

/// `record R : Type 1 = { f : Type 0 → Type 0 }` at both of its checked doors, with no step to
/// take: each refuses it for the limit and leaves its name free. The twins have the usual limit.
#[test]
fn a_record_whose_check_runs_past_a_limit() {
    let usual = Limits::on(StackBudget::UNLIMITED);
    for (limits, expected) in [
        (usual, Ok(())),
        (usual.with_max_steps(0), Err(ErrorKind::ResourceLimit)),
    ] {
        let session = || {
            let mut g = judged(Globals::with_limits(usual));
            g.set_limits(limits);
            let ts = g.terms();
            let type0 = universe(ts, zero());
            let arrow = ts.add(Tm::Pi(ts.name("_"), type0, type0));
            let r = RecordSig {
                level: Level::constant(1),
                fields: vec![("f".into(), arrow)],
                ..empty_record("R")
            };
            (g, r)
        };
        let (mut g, r) = session();
        let at_once = g.add_record(&r).map(drop).map_err(|e| e.kind);
        assert_eq!((at_once, g.name_taken("R")), (expected, expected.is_ok()));

        let (mut g, r) = session();
        let item = PreparedItem::Record(g.prepare_record(&r));
        let checking = g.begin_checking(&[&item]);
        let in_a_load = checking.worker(StackBudget::UNLIMITED).check(item).verdict;
        g.finish_checking(checking);
        let in_a_load = in_a_load.map_err(|e| e.kind);
        assert_eq!((in_a_load, g.name_taken("R")), (expected, expected.is_ok()));
    }
}
