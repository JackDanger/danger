// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An eliminator that no call stands for is printed as one writes it, `elim e as P [ … ]`, and such an `elim` states its type.
//! Each text here is read, printed, and the print is the text.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{CheckOptions, Checked, MemoryModules, check_with};

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev plus : ℕ → ℕ → ℕ
plus zero k = k
plus (suc j) k = suc (plus j k)

data Box (A : Type 0) : A → Type 0 where
  box : (a : A) → Box A a

data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)

abbrev len : (A : Type 0) (n : ℕ) → Vec A n → ℕ
len A n nil = zero
len A n (cons k a v) = suc (len A k v)

data IVec (A : Type 0) : ℕ → Type 0 where
  inil : IVec A zero
  icons : {n : ℕ} → A → IVec A n → IVec A (suc n)

data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]

data Tree : Type 0 where
  leaf : Tree
  node : Tree → Tree → Tree
  sup : (ℕ → Tree) → Tree

data Empty : Type 0 where

data Sus (A : Type 0) : Type 0 where
  no : Sus A
  so : Sus A
  mer : (a : A) (i : 𝕀) → Sus A [ i = 0 ↦ no | i = 1 ↦ so ]

data Sq (A : Type 0) : Type 0 where
  pt : Sq A
  sq : (a : A) (i j : 𝕀) → Sq A [ i = 0 ↦ pt | i = 1 ↦ pt | j = 0 ↦ pt | j = 1 ↦ pt ]

data Tr (A : Type 0) : Type 0 where
  inc : A → Tr A
  squash : (x y : Tr A) (i : 𝕀) → Tr A [ i = 0 ↦ x | i = 1 ↦ y ]

";

fn check(text: &str) -> Checked {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        let modules = &mut MemoryModules(Default::default());
        check_with(&src, "lib.App", modules, options)
    })
}

/// `p : binders → goal`, `p = ?` under its binders' names: the one goal as antt prints it. Nothing is refused.
fn printed(binders: &str, names: &str, goal: &str) -> String {
    let c = check(&format!("p : {binders} → {goal}\np {names} = ?\n"));
    let d = c.decls.iter().find(|d| d.name == "p").expect("p");
    assert!(d.errors.is_empty(), "{:?}", d.errors[0].message.to_string());
    d.goals[0].goal.as_ref().expect("a type").glued.clone()
}

/// What is written comes back as it was written.
#[track_caller]
fn comes_back(binders: &str, names: &str, goal: &str) {
    assert_eq!(printed(binders, names, goal), goal);
}

#[test]
fn a_written_elim_is_printed_as_it_was_written() {
    comes_back(
        "(A : Type 0) (n : ℕ) (v : Vec A n)",
        "A n v",
        "Box ℕ (elim v as (λ k w. ℕ) [ nil ↦ 0 | cons k a (w → h) ↦ suc h ])",
    );
}

/// A hypothesis that the body does not mention is not named. An infinitary field has one too.
#[test]
fn a_hypothesis_is_named_where_it_is_used() {
    comes_back(
        "(s : Tree)",
        "s",
        "Box ℕ (elim s as (λ y. ℕ) [ leaf ↦ 0 | node (l → hl) r ↦ hl | sup (f → hf) ↦ hf 0 ])",
    );
}

#[test]
fn an_implicit_field_is_given_by_its_name() {
    comes_back(
        "(A : Type 0) (n : ℕ) (v : IVec A n)",
        "A n v",
        "Box ℕ (elim v as (λ k w. ℕ) [ inil ↦ 0 | icons {n = k} a (w → h) ↦ plus k h ])",
    );
}

#[test]
fn a_path_constructors_dimensions_follow_its_fields() {
    comes_back(
        "(x : S¹)",
        "x",
        "Box S¹ (elim x as (λ y. S¹) [ base ↦ base | loop i ↦ loop i ])",
    );
    comes_back(
        "(A : Type 0) (s : Tr A)",
        "A s",
        "Box (Tr A) (elim s as (λ y. Tr A) [ inc a ↦ inc a | squash (x → hx) (y → hy) i ↦ squash hx hy i ])",
    );
}

/// At a path type, applied to a dimension: the motive is written, so the text fixes the type, and the boundary is left out.
#[test]
fn applied_to_a_dimension_it_carries_no_boundary() {
    // (antt prints a type of paths as `Path A a b`)
    assert_eq!(
        printed(
            "(n : ℕ) (j : 𝕀)",
            "n j",
            "Box S¹ ((elim n as (λ x. (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]) [ zero ↦ λ i. base | suc m ↦ λ i. loop i ]) j)",
        ),
        "Box S¹ ((elim n as (λ x. Path S¹ base base) [ zero ↦ λ i. base | suc m ↦ λ i. loop i ]) j)"
    );
}

/// A path constructor's case whose body is itself a path: the method is one run of abstractions over dimensions, of which the pattern names the
/// first. The rest is the body's, and is written `λ k.` as any other is.
#[test]
fn a_path_cases_body_that_is_a_path_is_written_with_a_lambda() {
    comes_back(
        "(x : S¹)",
        "x",
        "Box (Path S¹ base base) (elim x as (λ y. Path S¹ base base) [ base ↦ λ k. base | loop i ↦ λ k. base ])",
    );
}

/// A path constructor's case at a field of an empty type, whose body is a path that the field's `elim` with no case gives, applied to the case's dimension: it is
/// printed as it was written.
#[test]
fn a_path_case_whose_body_is_a_path_from_an_empty_field_is_applied_to_its_dimension() {
    comes_back(
        "(x : Sus Empty)",
        "x",
        "Box ℕ (elim x as (λ x'. ℕ) [ no ↦ 0 | so ↦ 1 | mer a i ↦ (elim a as (λ a'. Path ℕ 0 1) [ ]) i ])",
    );
    // (beside a variable in view that has the dimension's name)
    comes_back(
        "(i : ℕ) (x : Sus Empty)",
        "i x",
        "Box ℕ (elim x as (λ x'. ℕ) [ no ↦ i | so ↦ i | mer a i' ↦ (elim a as (λ a'. Path ℕ i i) [ ]) i' ])",
    );
}

/// So with two dimensions.
#[test]
fn a_path_case_whose_body_is_a_square_from_an_empty_field_is_applied_to_both_dimensions() {
    comes_back(
        "(x : Sq Empty)",
        "x",
        "Box ℕ (elim x as (λ x'. ℕ) [ pt ↦ 0 | sq a i i' ↦ (elim a as (λ a'. (i'' j : 𝕀) → ℕ [ i'' = 0 ↦ 0 | i'' = 1 ↦ 0 | j = 0 ↦ 0 | j = 1 ↦ 0 ]) [ ]) i i' ])",
    );
}

#[test]
fn a_data_type_with_no_constructor_has_no_case() {
    comes_back("(e : Empty)", "e", "Box ℕ (elim e as (λ y. ℕ) [ ])");
}

/// In parentheses where it is applied, and bare as a case's or a λ's body.
#[test]
fn it_stands_in_parentheses_where_it_is_applied() {
    comes_back(
        "(n m : ℕ)",
        "n m",
        "Box ℕ ((elim n as (λ x. ℕ → ℕ) [ zero ↦ λ k. k | suc (j → h) ↦ λ k. suc (h k) ]) m)",
    );
    comes_back(
        "(s : Tree)",
        "s",
        "Box (ℕ → ℕ) (λ n. elim n as (λ y. ℕ) [ zero ↦ elim s as (λ y. ℕ) [ leaf ↦ n | node l r ↦ 0 | sup f ↦ 0 ] | suc (m → h) ↦ suc h ])",
    );
}

/// With its motive written an `elim` states its type, so it may be applied. What is read is the eliminator: in `a` it converts with the function by clauses that
/// was compiled to the same one. Also at a scrutinee that is no variable, whose type's index is none either: in `b` it converts with a function whose body is that
/// `elim`. A function by clauses at an indexed family takes the index's equation, so its stuck call is another term: `b'` is refused.
#[test]
fn an_elim_with_its_motive_states_its_type() {
    let c = check(
        "a : (n m : ℕ) → Box ℕ ((elim n as (λ x. ℕ → ℕ) [ zero ↦ λ k. k | suc (j → h) ↦ λ k. suc (h k) ]) m) → Box ℕ (plus n m)
a n m x = x

abbrev len' : (A : Type 0) (n : ℕ) → Vec A n → ℕ
len' A n v = elim v as (λ k w. ℕ) [ nil ↦ zero | cons k a (w → h) ↦ suc h ]

b : (A : Type 0) (n m : ℕ) (f : ℕ → Vec A (plus n m))
  → Box ℕ (plus (elim (f zero) as (λ k w. ℕ) [ nil ↦ zero | cons k a (w → h) ↦ suc h ]) zero)
  → Box ℕ (plus (len' A (plus n m) (f zero)) zero)
b A n m f x = x

b' : (A : Type 0) (n m : ℕ) (f : ℕ → Vec A (plus n m))
  → Box ℕ (plus (elim (f zero) as (λ k w. ℕ) [ nil ↦ zero | cons k a (w → h) ↦ suc h ]) zero)
  → Box ℕ (plus (len A (plus n m) (f zero)) zero)
b' A n m f x = x

c : (n : ℕ) → ℕ
c n = let r = elim n as (λ x. ℕ) [ zero ↦ zero | suc j ↦ j ] in r
",
    );
    for name in ["a", "b", "c"] {
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        assert!(d.errors.is_empty(), "{name}: {}", d.errors[0].message);
    }
    let refused = c.decls.iter().find(|d| d.name == "b'").expect("b'");
    assert_eq!(refused.errors[0].kind.name(), "TypeMismatch");
}

/// Where the type that is expected of an `elim` with its motive written lacks a level, the type that the `elim` states gives it: in `a` the level of
/// `Prim.Path`, in `b` the universe of an outer `elim`'s motive. antt prints terms of both kinds. The other three were
/// admitted before, and their inner `elim`, which has no motive of its own, needs the universe from outside. In `c` a metavariable stands in the
/// expected type, and the `elim` waits until the second argument tells `A`. In `d` and `e` the level is open when the `elim` is reached, and is to
/// be solved before the motive is read: `d` by reading the scrutinee; `e` has an implicit argument of the unit type beside it.
#[test]
fn an_elim_with_its_motive_determines_the_type_that_is_expected_of_it() {
    let c = check(
        "a : (m : ℕ) (x : elim m as (λ k. Type 0) [ zero ↦ ℕ | suc n ↦ ℕ → ℕ ])
  → Prim.Path (elim m as (λ k. Type 0) [ zero ↦ ℕ | suc n ↦ ℕ → ℕ ]) x x
a m x = λ i. x

b : (A : Type 0) (n : ℕ) (v : Vec A n) → ℕ
b A n v =
  let r = elim v as (λ k. elim k as (λ j. Vec A j → Type 0) [ zero ↦ λ w. ℕ | suc j ↦ λ w. ℕ ]) [ nil ↦ zero | cons k a w ↦ zero ]
  in zero

pick : {A : Type 0} → A → A → ℕ
pick x y = zero

c : ℕ → ℕ
c y = pick (elim zero as (λ k. elim k [ zero ↦ ℕ | suc n ↦ ℕ ]) [ zero ↦ zero | suc n ↦ zero ]) y

toZ : ℕ → ℕ
toZ n = zero

over {ℓ} : {A : Type ℓ} → (A → Type ℓ) → ℕ
over f = zero

d : ℕ
d = over (λ x. elim (toZ x) as (λ k. elim zero [ zero ↦ Type 0 | suc n ↦ Type 0 ]) [ zero ↦ ℕ | suc n ↦ ℕ ])

data At (u : Prim.Unit {0}) : Type 0 where
  mk : At u

here : {u : Prim.Unit {0}} → At u
here = mk

beside {ℓ} : {A : Type ℓ} → A → Type ℓ → ℕ
beside x y = zero

e : ℕ
e = beside here (elim zero as (λ k. elim k [ zero ↦ Type 0 | suc n ↦ Type 0 ]) [ zero ↦ ℕ | suc n ↦ ℕ ])
",
    );
    for name in ["a", "b", "c", "d", "e"] {
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        assert!(d.errors.is_empty(), "{name}: {}", d.errors[0].message);
        assert_eq!(d.status, crate::session::Status::Admitted, "{name}");
    }
}

/// In a pattern a name that means an item is read as a constructor. So a case's binder is not spelled like one: `k` is taken by the context, and `k'` is
/// a constructor of the field's own type, with which `w k' ↦ eat k'` would be a nested match.
#[test]
fn a_cases_binder_is_not_spelled_like_an_item() {
    let c = check(
        "data U : Type 0 where
  k' : U

data W : Type 0 where
  w : U → W

eat : U → ℕ
eat u = zero

p : (k : ℕ) (v : W) → Box ℕ (elim v as (λ m. ℕ) [ w k ↦ eat k ])
p k v = ?
",
    );
    let d = c.decls.iter().find(|d| d.name == "p").expect("p");
    assert_eq!(
        d.goals[0].goal.as_ref().expect("a type").glued,
        "Box ℕ (elim v as (λ m. ℕ) [ w k'' ↦ eat k'' ])"
    );
}

/// The prelude's names are open everywhere: `tt` is `Unit`'s constructor.
#[test]
fn a_cases_binder_is_not_spelled_like_an_item_of_the_prelude() {
    let c = check(
        "data W : Type 0 where
  w : (tt : Unit {0}) → W

p : (v : W) → Box ℕ (elim v as (λ m. ℕ) [ w _ ↦ zero ])
p v = ?
",
    );
    let d = c.decls.iter().find(|d| d.name == "p").expect("p");
    assert_eq!(
        d.goals[0].goal.as_ref().expect("a type").glued,
        "Box ℕ (elim v as (λ m. ℕ) [ w tt' ↦ 0 ])"
    );
}

/// antt writes neither an `out_s` nor a face's proof, so what it prints can have a scrutinee of a cubical subtype, or one that is a partial element. It is
/// read: they are put in.
#[test]
fn a_scrutinee_of_a_subtype_leaves_it() {
    let c = check(
        "a : (i : 𝕀) (s : ℕ [ i = 0 ↦ zero ]) → Box ℕ (let y : ℕ = s in elim y as (λ m. ℕ) [ zero ↦ zero | suc k ↦ k ])
  → Box ℕ (elim s as (λ m. ℕ) [ zero ↦ zero | suc k ↦ k ])
a i s x = x

b : (i : 𝕀) (s : ℕ [ i = 0 ↦ zero ]) → ℕ
b i s = elim s [ zero ↦ zero | suc k ↦ k ]

c : (i : 𝕀) (p : [ i = 0 ] → ℕ) → [ i = 0 ] → ℕ
c i p = elim p as (λ m. ℕ) [ zero ↦ zero | suc k ↦ k ]
",
    );
    for name in ["a", "b", "c"] {
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        assert!(d.errors.is_empty(), "{name}: {}", d.errors[0].message);
    }
}

/// Neither the scrutinee nor the motive is read twice: a hole in either is one goal.
#[test]
fn a_hole_in_the_scrutinee_or_the_motive_is_one_goal() {
    let c = check(
        "g : (f : ℕ → ℕ) (m : ℕ) → ℕ
g f m = (elim (f ?) as (λ x. ℕ → ℕ) [ zero ↦ λ k. k | suc j ↦ λ k. j ]) m

h : (n m : ℕ) → ℕ
h n m = (elim n as (λ x. ℕ → ?) [ zero ↦ λ k. k | suc j ↦ λ k. j ]) m
",
    );
    for name in ["g", "h"] {
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        assert_eq!(
            d.goals.len(),
            1,
            "{name}: {:?}",
            d.errors.first().map(|e| e.message.to_string())
        );
    }
}

/// Over a signature of several sorts the display writes `as P Q`, a motive for each sort, and the cases of every sort (it is read as the display writes
/// it). A plain `elim` on one sort gives the others the motive `Unit` and the cases `record {}`: the print leaves those out again.
#[test]
fn a_mutual_family_is_written_with_a_motive_for_each_sort() {
    let c = check(
        "mutual
  data Ev : Type 0 where
    ez : Ev
    es : Od → Ev
  data Od : Type 0 where
    os : Ev → Od

m : (e : Ev) → Box ℕ (elim e [ ez ↦ zero | es o ↦ zero ])
m e = ?

both : (e : Ev) → Box ℕ (elim e as (λ _. ℕ) (λ _. ℕ) [ ez ↦ zero | es (o → h) ↦ h | os (e' → h) ↦ suc h ])
both e = ?
",
    );
    let shown = |name: &str| {
        let d = c.decls.iter().find(|d| d.name == name).expect("declared");
        assert!(d.errors.is_empty(), "{}", d.errors[0].message);
        d.goals[0].goal.as_ref().expect("a type").glued.clone()
    };
    assert_eq!(
        shown("m"),
        "Box ℕ (elim e as (λ x. ℕ) [ ez ↦ 0 | es o ↦ 0 ])"
    );
    assert_eq!(
        shown("both"),
        "Box ℕ (elim e as (λ x. ℕ) (λ x. ℕ) [ ez ↦ 0 | es (o → h) ↦ h | os (e' → h) ↦ suc h ])"
    );
}

/// Without its motive, or without its scrutinee, it is still only checked.
#[test]
fn an_elim_without_its_motive_is_still_only_checked() {
    let c = check(
        "d : (n : ℕ) → ℕ
d n = let r = elim n [ zero ↦ zero | suc j ↦ j ] in r
",
    );
    let d = c.decls.iter().find(|d| d.name == "d").expect("d");
    assert_eq!(d.errors[0].kind, EK::CannotInfer);
    let said = d.errors[0].message.to_string();
    assert!(
        said.contains("inferred only if its scrutinee and its motive are written"),
        "{said}"
    );
}

/// The call that an eliminator was compiled from comes first.
#[test]
fn a_call_is_still_shown_as_the_call() {
    assert_eq!(
        printed("(n m : ℕ)", "n m", "Box ℕ (plus (suc n) m)"),
        "Box ℕ (plus (suc n) m)"
    );
    let c = check("q : (n m : ℕ) → Box ℕ (plus (suc n) m)\nq n m = ?\n");
    let d = c.decls.iter().find(|d| d.name == "q").expect("q");
    let normal = d.goals[0].goal.as_ref().expect("a type").normal.clone();
    assert_eq!(normal.as_deref(), Some("Box ℕ (suc (plus n m))"));
}

/// An `elim` with no motive written makes its motive from the goal. A goal whose parts are shared in memory is written into the motive with its sharing kept, by
/// `let`s, once it is too large to write as a tree. As a tree, thirty doublings would not fit in a task's steps, and at sixteen the elaborator and the
/// kernel took six million steps each.
#[test]
fn an_elim_at_a_goal_whose_parts_are_shared_writes_no_tree() {
    let lets: String = (1..=30)
        .map(|i| {
            let half = match i {
                1 => "a".to_string(),
                _ => format!("z{}", i - 1),
            };
            format!("let z{i} : Pr = sep {half} {half} in ")
        })
        .collect();
    let goal = format!("{lets}sep z30 z30");
    let c = check(&format!(
        "mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0) (sep : Pr → Pr → Pr) (a c : Pr) (kk : (P : Pr) → ent P c) where

  on-a-constructor : ent ({goal}) c
  on-a-constructor = elim zero [ zero ↦ kk _ | suc m ↦ kk _ ]

  on-a-variable : (n : ℕ) → ent ({goal}) c
  on-a-variable n = elim n [ zero ↦ kk _ | suc m ↦ kk _ ]

  in-a-let : ent a c
  in-a-let = let g : Pr = {goal} in let h : ent g c = elim zero [ zero ↦ kk _ | suc m ↦ kk _ ] in kk a

  -- the goal names the scrutinee, beside what is shared
  over-the-scrutinee : (f : ℕ → Pr) (n : ℕ) → ent (sep (f n) ({goal})) c
  over-the-scrutinee f n = elim n [ zero ↦ kk _ | suc m ↦ kk _ ]

  -- a pretype, which no motive lands in: the body is the function's own split, which takes `i` in first
  a-line : (n : ℕ) → (i : 𝕀) → ent ({goal}) c
  a-line n = elim n [ zero ↦ λ i. kk _ | suc m ↦ λ i. kk _ ]
"
    ));
    for n in [
        "on-a-constructor",
        "on-a-variable",
        "in-a-let",
        "over-the-scrutinee",
    ] {
        let d = (c.decls.iter().find(|d| d.name == n)).expect("a report");
        assert_eq!(
            d.status,
            crate::session::Status::Admitted,
            "{n}: {:?}",
            d.errors
        );
        // (at most 44,339 of elaboration, the same at 30 `let`s and at more: some nine readings are tried as a tree and cut at 4,096 steps each)
        let (e, k) = (d.steps.elaboration, d.steps.kernel);
        assert!(e < 60_000 && k < 20_000, "{n}: {e} and {k} steps");
    }
    // (the function's own split, which takes `i` in first. Measured: 62,343 and 6,549)
    let d = (c.decls.iter().find(|d| d.name == "a-line")).expect("a report");
    assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
    let (e, k) = (d.steps.elaboration, d.steps.kernel);
    assert!(e < 90_000 && k < 20_000, "a-line: {e} and {k} steps");
}

/// The type that antt works out for a `let` with no type, a name of its pattern, an updated record and an argument of a printed blank keeps its sharing too.
/// As trees, thirty doublings would not fit in a task's steps.
#[test]
fn a_let_with_no_type_writes_no_tree() {
    let lets: String = (1..=30)
        .map(|i| format!("let z{i} : Pr = sep z{0} z{0} in ", i - 1))
        .collect();
    let c = check(&format!(
        "record R (Pr : Type 0) (x : Pr) : Type 0 where
  it : Pr

mod _ (Pr : Type 0) (ent : Pr → Type 0) (sep : Pr → Pr → Pr) (kk : (P : Pr) → ent P) (rr : (P : Pr) → R Pr P) where

  a-name : Pr → Pr
  a-name z0 = {lets}let h = kk z30 in z0

  a-pattern : ((P : Pr) → ent P × ent P) → Pr → Pr
  a-pattern two z0 = {lets}let (h , g) = two z30 in z0

  an-update : Pr → Pr
  an-update z0 = {lets}(record (rr z30) {{ it = z0 }}).it

  a-blank : ((P : Pr) → ent P → Pr) → Pr → Pr
  a-blank ut z0 = {lets}ut (?0 (kk z30)) (kk z0)
"
    ));
    for n in ["a-name", "a-pattern", "an-update", "a-blank"] {
        let d = (c.decls.iter().find(|d| d.name == n)).expect("a report");
        assert_eq!(
            d.status,
            crate::session::Status::Admitted,
            "{n}: {:?}",
            d.errors
        );
        let (e, k) = (d.steps.elaboration, d.steps.kernel);
        assert!(e < 40_000 && k < 20_000, "{n}: {e} and {k} steps");
    }
}

/// Each `let` decides on the one before it, so the type of what it matches on names that `let`, whose value is a stuck eliminator. The compiler of matches names
/// the `let`s where it looks at such a type.
#[test]
fn a_chain_of_lets_that_each_match_on_a_decision_writes_no_tree() {
    let rows = [
        (
            "flat",
            "elim (le @ x) [ yes _ ↦ x | Dec.no _ ↦ @ ]",
            200_000,
        ),
        (
            "path",
            "elim (eq @ x) [ yes _ ↦ x | Dec.no _ ↦ suc @ ]",
            200_000,
        ),
        (
            "goal",
            "un @ (elim (le @ x) [ yes _ ↦ box @ | Dec.no _ ↦ box @ ])",
            600_000,
        ),
        (
            "sketch",
            "elim (le @ x) [ yes _ ↦ ? | Dec.no _ ↦ @ ]",
            400_000,
        ),
    ];
    let mut text = String::from(
        "mod _ (Le : ℕ → ℕ → Type 0) (le : (a b : ℕ) → Dec (Le a b)) (eq : (a b : ℕ) → Dec ((i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]))
  (un : (a : ℕ) → Box ℕ a → ℕ) (x : ℕ) where
",
    );
    for (name, value, _) in rows {
        let each = |i: u32| value.replace('@', &format!("a{}", i - 1));
        let lets: String = ((1..=24).map(|i| format!("let a{i} : ℕ = {} in ", each(i)))).collect();
        text += &format!("\n  {name} : ℕ → ℕ\n  {name} a0 = {lets}a24\n");
    }
    let c = check(&text);
    for (name, _, most) in rows {
        let d = (c.decls.iter().find(|d| d.name == name)).expect("a report");
        assert!(d.errors.is_empty(), "{name}: {:?}", d.errors);
        let steps = d.steps.elaboration + d.steps.kernel;
        assert!(steps < most, "{name}: {steps} steps");
    }
}

/// A recursive call under such `let`s. Their values name the clause's variables, for which the compiler substitutes, so it must not hide them behind names.
#[test]
fn a_call_under_a_chain_of_lets_is_served_at_their_values() {
    let lets: String = (1..=12)
        .map(|i| {
            format!(
                "let a{i} : ℕ = elim (le a{0} k) [ yes _ ↦ k | Dec.no _ ↦ a{0} ] in ",
                i - 1
            )
        })
        .collect();
    let c = check(&format!(
        "mod _ (Le : ℕ → ℕ → Type 0) (le : (a b : ℕ) → Dec (Le a b)) where

  f : (n m : ℕ) → Box ℕ m → Vec ℕ n → ℕ
  f zero m b v = m
  f (suc k) a0 b (cons j h t) = {lets}f k a12 (box a12) t
"
    ));
    let d = (c.decls.iter().find(|d| d.name == "f")).expect("a report");
    assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
}

/// The nodes of the body of `name`, each once.
fn nodes_of(c: &Checked, name: &str) -> usize {
    let d = c.lookup_written(name).expect("declared");
    let body = (c.globals.def(d).and_then(|d| d.body.term())).expect("a body");
    let (mut todo, mut met) = (vec![body], crate::hash::Set::<_>::default());
    while let Some(t) = todo.pop() {
        if met.insert(t) {
            c.globals
                .terms()
                .each_child(t, &mut |child| todo.push(child));
        }
    }
    met.len()
}

/// The motive of an `elim` at a large goal is no larger than the goal as it is written, whether it shares much or little.
/// `much`: 64 unlike leaves, doubled twelve times by `let`s. `little`: 1,280 unlike leaves, four of which stand at two places as one part.
#[test]
fn the_motive_at_a_large_goal_keeps_its_sharing() {
    fn tree(leaves: std::ops::Range<usize>) -> String {
        match leaves.len() {
            1 => {
                let k = leaves.start;
                format!(
                    "(lf p{} p{} p{} p{})",
                    k / 512,
                    k / 64 % 8,
                    k / 8 % 8,
                    k % 8
                )
            }
            n => {
                let middle = leaves.start + n / 2;
                let (left, right) = (tree(leaves.start..middle), tree(middle..leaves.end));
                format!("(sep {left} {right})")
            }
        }
    }
    let doubled: String = (1..=12)
        .map(|i| format!("let z{i} : Pr = sep z{} z{} in ", i - 1, i - 1))
        .collect();
    let much = format!("let z0 : Pr = {} in {doubled}z12", tree(0..64));
    let little = format!(
        "let z0 : Pr = {} in sep (sep z0 z0) {}",
        tree(0..4),
        tree(4..1280)
    );
    let c = check(&format!(
        "mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0) (sep : Pr → Pr → Pr) (lf : Pr → Pr → Pr → Pr → Pr) (p0 p1 p2 p3 p4 p5 p6 p7 c : Pr) where

  abbrev much : (n : ℕ) → ent ({much}) c → ent ({much}) c
  much n h = elim n [ zero ↦ h | suc m ↦ h ]

  abbrev little : (n : ℕ) → ent ({little}) c → ent ({little}) c
  little n h = elim n [ zero ↦ h | suc m ↦ h ]
"
    ));
    for n in ["much", "little"] {
        let d = (c.decls.iter().find(|d| d.name == n)).expect("a report");
        assert_eq!(
            d.status,
            crate::session::Status::Admitted,
            "{n}: {:?}",
            d.errors
        );
    }
    let (much, little) = (nodes_of(&c, "much"), nodes_of(&c, "little"));
    assert!(much < 2_000 && little < 20_000, "{much} and {little} nodes");
}

/// So too a function by clauses. The clause compiler reads a goal, and each hypothesis's type, back at some twenty places, to evaluate it again in
/// another context or to close something over the context; a large type keeps its sharing at each. At sixteen doublings the first of these took 44 million
/// elaboration and 18 million kernel steps, and at twenty all of them met the limit.
#[test]
fn clauses_at_types_whose_parts_are_shared_write_no_tree() {
    let lets: String = (1..=30)
        .map(|i| {
            let half = match i {
                1 => "a".to_string(),
                _ => format!("z{}", i - 1),
            };
            format!("let z{i} : Pr = sep {half} {half} in ")
        })
        .collect();
    let goal = format!("{lets}sep z30 z30");
    let over_v = goal.replacen("sep a a", "sep (fv n v) (fv n v)", 1);
    let twelve = format!(
        "{}sep z12 z12",
        &over_v[..over_v.find("let z13 ").expect("thirty")]
    );
    let c = check(&format!(
        "mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0) (sep : Pr → Pr → Pr) (a c : Pr) (kk : (P : Pr) → ent P c) where

  -- the goal, and a blank that is solved to the shared part
  two-clauses : (n : ℕ) → ent ({goal}) c
  two-clauses zero = kk _
  two-clauses (suc m) = kk _

  nested : (n : ℕ) → ent ({goal}) c
  nested zero = kk _
  nested (suc zero) = kk _
  nested (suc (suc m)) = kk _

  recursive : (n : ℕ) → ent ({goal}) c
  recursive zero = kk _
  recursive (suc m) = recursive m

  -- a hypothesis's type, after the matched argument and before it
  a-later-hypothesis : (n : ℕ) → ent ({goal}) c → ent a c
  a-later-hypothesis zero h = kk a
  a-later-hypothesis (suc m) h = kk a

  an-earlier-hypothesis : ent ({goal}) c → (n : ℕ) → ent a c
  an-earlier-hypothesis h zero = kk a
  an-earlier-hypothesis h (suc m) = kk a

  -- no blank: the shared part is written out again
  written-out : (n : ℕ) → ent ({goal}) c
  written-out zero = kk ({goal})
  written-out (suc m) = kk ({goal})

  -- a pattern solves a variable that the shared part names, so the solution is put into the type
  a-solved-variable : (fv : (n : ℕ) → Vec ℕ n → Pr) (n : ℕ) (v : Vec ℕ n) → ent ({over_v}) c → ent a c
  a-solved-variable fv n nil h = kk a
  a-solved-variable fv n (cons m x w) h = kk a

  -- the same at twelve doublings, past the bound too, where the audit of the read-back can still write the tree
  a-solved-variable-audited : (fv : (n : ℕ) → Vec ℕ n → Pr) (n : ℕ) (v : Vec ℕ n) → ent ({twelve}) c → ent a c
  a-solved-variable-audited fv n nil h = kk a
  a-solved-variable-audited fv n (cons m x w) h = kk a

  -- a tuple pattern: the goal is restated over the components
  a-tuple : (p : ℕ × ℕ) → ent ({goal}) c
  a-tuple (x , y) = kk _

  -- a component's own type
  a-large-component : (p : ent ({goal}) c × ℕ) → ent a c
  a-large-component (e , zero) = kk a
  a-large-component (e , suc k) = kk a

  -- a `where` function is closed over its support and made a definition
  a-where-function : (n : ℕ) → ent ({goal}) c
  a-where-function zero = h
    where
      h : ent ({goal}) c
      h = kk _
  a-where-function (suc m) = kk _
"
    ));
    for n in [
        "two-clauses",
        "nested",
        "recursive",
        "a-later-hypothesis",
        "an-earlier-hypothesis",
        "written-out",
        "a-solved-variable",
        "a-solved-variable-audited",
        "a-tuple",
        "a-large-component",
        "a-where-function",
    ] {
        let d = (c.decls.iter().find(|d| d.name == n)).expect("a report");
        assert_eq!(
            d.status,
            crate::session::Status::Admitted,
            "{n}: {:?}",
            d.errors
        );
        let (e, k) = (d.steps.elaboration, d.steps.kernel);
        assert!(e < 600_000 && k < 60_000, "{n}: {e} and {k} steps");
    }
}

/// The reader that keeps what is shared types each `let` by the context's binders. Where the patterns are read, a binder's type dates from before a later pattern
/// solved a variable: `hh : Foo m → …`, and `nil` solves `m`. A clause's plan may name no solved variable, so such a type is written out, as it always was. (With the
/// `let`s kept, clause 1 could "not be stated as an equation over its pattern variables".)
#[test]
fn a_shared_part_whose_type_names_a_solved_variable_is_written_out() {
    let lets: String = (1..=12)
        .map(|i| {
            let half = match i {
                1 => "x".to_string(),
                _ => format!("z{}", i - 1),
            };
            format!("let z{i} : Foo m = hh {half} {half} in ")
        })
        .collect();
    let c = check(&format!(
        "mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0) (a c : Pr) (kk : (P : Pr) → ent P c)
    (Foo : ℕ → Type 0) (toPr : (m : ℕ) → Foo m → Pr) where

  t : (m : ℕ) (hh : Foo m → Foo m → Foo m) (x : Foo m) (v : Vec ℕ m) (w : ent (toPr m ({lets}hh z12 z12)) c) → ent a c
  t m hh x nil w = kk a
  t m hh x (cons k y u) w = kk a
"
    ));
    let d = (c.decls.iter().find(|d| d.name == "t")).expect("a report");
    assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
}

/// The body of `t : ty`, `t = body`, read from core text after the natural numbers, as the surface syntax writes it. The print is then checked as the body of a surface
/// definition of the type `ty`, and nothing is refused. (A written `elim` elaborates to an eliminator at all its arguments whose every case binds all that its pattern names.)
fn from_core_text(ty: &str, body: &str) -> String {
    from_core_text_after("", "", ty, body)
}

/// [`from_core_text`], where `core` is read before `t` and `surface` before the print. If they declare a `g`, the copier is told that its first position is implicit, `{l}`,
/// which core text cannot say.
fn from_core_text_after(core: &str, surface: &str, ty: &str, body: &str) -> String {
    use antt_text::copy::{Position, Referent};
    let core = format!("{core}t : {ty}\nt = {body}\n");
    let shown = antt_terms::with_large_stack(move |stack| {
        let mut s = crate::session::kernel::core_session(stack);
        s.load("data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n")
            .expect("the numbers");
        s.load(&core).expect("t");
        let Some(antt_text::Item::Def(t)) = s.items().last().copied() else {
            panic!("t is a definition")
        };
        let globals = s.globals();
        let antt_terms::globals::DefBody::Checked(body) = globals.def(t).expect("t").body else {
            panic!("t has a body")
        };
        let term = antt_text::copy::Copier::of(globals, stack)
            .at_home(Default::default())
            .knowing_implicits(Box::new(|item| match item {
                Referent::Def(d) if globals.def(d).is_some_and(|def| &*def.name == "g") => {
                    let l = Position::Implicit {
                        name: "l".into(),
                        told_by: Default::default(),
                    };
                    Some([l, Position::Explicit].into())
                }
                _ => None,
            }))
            .knowing_what_a_pattern_reads_as_an_item(Box::new(|w| {
                matches!(w, "ℕ" | "zero" | "suc" | "At" | "at" | "D" | "c" | "g")
            }))
            .term(&[], body);
        crate::message::antt_syntax::term(&term)
    });
    let c = check(&format!("{surface}again : {ty}\nagain = {shown}\n"));
    let again = c.decls.iter().find(|d| d.name == "again").expect("again");
    assert!(
        again.errors.is_empty(),
        "{shown}: {}",
        again.errors[0].message
    );
    shown
}

/// A case that is no λ at all, here a variable: the pattern names the field and its hypothesis, and the variable is applied to both.
#[test]
fn a_case_that_is_a_variable_is_applied_to_all_that_its_pattern_names() {
    assert_eq!(
        from_core_text(
            "(f : ℕ → ℕ → ℕ) (x : ℕ) → ℕ",
            "λ f x. elim ℕ {0} (λ _. ℕ) zero f x"
        ),
        "λ f x. elim x as (λ x'. ℕ) [ zero ↦ 0 | suc (x' → h) ↦ f x' h ]"
    );
}

/// What the case is applied to is written as the case's own positions ask: `g` takes its first argument implicitly, so a plain `g l x` would be read as `g {l = _} l x`.
#[test]
fn a_case_is_applied_as_its_implicit_positions_ask() {
    const D: &str = "data At : ℕ → Type 0 where\n  at : (n : ℕ) → At n\n\n\
                     data D : Type 0 where\n  c : (l : ℕ) → At l → D\n\n";
    assert_eq!(
        from_core_text_after(
            &format!("{D}g : (l : ℕ) (b : At l) → ℕ\ng = λ l b. l\n"),
            &format!("{D}g : {{l : ℕ}} → At l → ℕ\ng {{l = l}} b = l\n\n"),
            "(x : D) → ℕ",
            "λ x. elim D {0} (λ _. ℕ) g x"
        ),
        "λ x. elim x as (λ x'. ℕ) [ c l x' ↦ g {l = l} x' ]"
    );
}

/// An eliminator that is not applied as far as what it eliminates is written as the function of all that it lacks: first its last case, then, with no argument at all, its
/// motive and both cases too.
#[test]
fn an_eliminator_that_lacks_a_case_or_its_motive_is_written_under_binders_for_them() {
    assert_eq!(
        from_core_text("(ℕ → ℕ → ℕ) → ℕ → ℕ", "elim ℕ {0} (λ _. ℕ) zero"),
        "λ x x'. elim x' as (λ x''. ℕ) [ zero ↦ 0 | suc (x'' → h) ↦ x x'' h ]"
    );
    let whole = "(P : ℕ → Type 0) → P zero → ((n : ℕ) → P n → P (suc n)) → (n : ℕ) → P n";
    assert_eq!(
        from_core_text(whole, "elim ℕ {0}"),
        "λ x x' x'' x3. elim x3 as x [ zero ↦ x' | suc (x4 → h) ↦ x'' x4 h ]"
    );
    // (as an argument, where it is no application)
    assert_eq!(
        from_core_text(&format!("(k : ({whole}) → ℕ) → ℕ"), "λ k. k (elim ℕ {0})"),
        "λ k. k (λ x x' x'' x3. elim x3 as x [ zero ↦ x' | suc (x4 → h) ↦ x'' x4 h ])"
    );
}

/// A private function that another module's goal comes to is shown unfolded, if antt reads the text. So too where it matches at an index that is a
/// constructor, so that its eliminator takes the index's equation. The print is read again where the goal's own type is expected, so the two convert.
#[test]
fn a_private_function_that_matches_at_a_constructor_index_is_shown_unfolded() {
    const M: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
        pub data T : ℕ → Type 0 where\n  tt : (n : ℕ) → ℕ → T n\n\n\
        pub data Box (A : Type 0) : A → Type 0 where\n  box : (a : A) → Box A a\n\n\
        abbrev usez : T zero → ℕ\nusez (tt _ v) = v\n\nabbrev pub pubz : T zero → ℕ\npubz t = usez t\n";
    let app = |rest: &str| {
        let text = format!(
            "from scratch.M use ℕ, zero, suc, T, tt, Box, box, pubz\n\np : (t : T zero) → Box ℕ (pubz t)\np t = ?\n{rest}"
        );
        antt_terms::with_large_stack(move |stack| {
            let options = CheckOptions {
                allow_holes: true,
                ..CheckOptions::on(stack)
            };
            let files = [("scratch.M".to_string(), M.to_string())];
            let modules = &mut MemoryModules(files.into_iter().collect());
            check_with(&text, "scratch.App", modules, options)
        })
    };
    let c = app("");
    let p = c.decls.iter().find(|d| d.name == "p").expect("p");
    let goal = p.goals[0].goal.as_ref().expect("a type");
    let unfolded = goal.normal.clone().expect("it unfolds");
    assert!(
        unfolded.starts_with("Box ℕ ((elim t as (λ y x. Id ℕ y 0 → ℕ) [ tt n v ↦ λ q. ")
            && unfolded.ends_with(" ]) refl)"),
        "{unfolded}"
    );
    let c = app(&format!("\nq : (t : T zero) → {unfolded}\nq t = p t\n"));
    let q = c.decls.iter().find(|d| d.name == "q").expect("q");
    assert!(q.errors.is_empty(), "{unfolded}: {}", q.errors[0].message);
}
