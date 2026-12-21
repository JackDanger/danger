// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Determinedness of implicit arguments at the declaration (spec §4.11; `elab::determined`): a
//! signature may have an implicit binder that no later explicit argument's type nor the result type
//! determines; what is determined is
//! classified (by arguments / by the result only) and the classification reaches the report of
//! an application left unsolved in synthesized position (§5.4). Each test argues its verdict from
//! what the unifier (s5 §5.3, §5.9) can do at a use.

use crate::elab::determined::{How, Told};
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, DeclReport, Status, check_file};

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = src.to_string();
    super::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
}

fn decl(c: &Checked, n: &str) -> DeclReport {
    c.decls
        .iter()
        .find(|d| d.name == n)
        .unwrap_or_else(|| panic!("no declaration {n}: {:?}", c.decls))
        .clone()
}

/// determined by arguments, whatever position tells it ([`hows`] drops that, [`told_by`] gives it)
const BY_ARGUMENTS: How = How::ByArguments(Told::BY_NONE);

/// how each telescope position of the admitted global `n` was classified
fn hows(c: &Checked, n: &str) -> Vec<Option<How>> {
    let row = c
        .table
        .rows()
        .map(|(_, g)| g)
        .find(|g| g.name == n)
        .unwrap_or_else(|| panic!("no global {n}"));
    // (whatever position is recorded is a later, explicit position of this telescope)
    for (k, told) in told_by(c, n).iter().enumerate() {
        let explicit = |j: &usize| row.telescope.get(*j).is_some_and(Option::is_none);
        assert!(
            told.iter().all(explicit),
            "{n}: position {k} told by {told:?}"
        );
    }
    let class = |how: How| match how {
        How::ByArguments(_) => BY_ARGUMENTS,
        How::ByResult => how,
    };
    Vec::from_iter(row.determined.iter().map(|how| how.map(class)))
}

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc n + m = suc (n + m)

abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
";

/// the implicit binders of the admitted `n` that its signature does not determine, with a space between them
fn left_open(c: &Checked, n: &str) -> String {
    let d = decl(c, n);
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    let row = (c
        .table
        .rows()
        .map(|(_, g)| g)
        .filter(|g| g.name == n)
        .last())
    .expect("a global");
    let open = (row.telescope.iter().zip(&row.determined))
        .filter_map(|(x, how)| x.as_ref().filter(|x| !x.instance && how.is_none()));
    Vec::from_iter(open.map(|x| x.shown().to_string())).join(" ")
}

#[track_caller]
fn undetermined(src: &str, name: &'static str, told: &str) {
    assert_eq!(with(src, move |c| left_open(c, name)), told);
}

#[test]
fn implicits_in_pattern_position_of_later_arguments_are_determined_by_arguments() {
    let src = format!(
        "{PRE}
abbrev id {{ℓ}} : {{A : Type ℓ}} → A → A
id x = x

abbrev hd : {{A : Type 0}} {{n : ℕ}} → Vec A (suc n) → A
hd (cons x r) = x

abbrev compose : {{A B C : Type 0}} → (B → C) → (A → B) → A → C
compose g f x = g (f x)
"
    );
    let (id, hd, compose, hs) = with(&src, |c| {
        (
            decl(c, "id"),
            decl(c, "hd"),
            decl(c, "compose"),
            (hows(c, "id"), hows(c, "hd"), hows(c, "compose")),
        )
    });
    for d in [&id, &hd, &compose] {
        assert_eq!(d.status, Status::Admitted, "{d:?}");
    }
    let a = Some(BY_ARGUMENTS);
    assert_eq!(hs.0, vec![a, None]);
    assert_eq!(hs.1, vec![a, a, None]);
    assert_eq!(hs.2, vec![a, a, a, None, None, None]);
}

/// An implicit occurring nowhere later is rejected AT THE DECLARATION (principle 2), not left to
/// fail at each use.
#[test]
fn an_implicit_occurring_nowhere_is_rejected_at_the_declaration() {
    undetermined(
        &format!("{PRE}\nabbrev phantom : {{A : Type 0}} → ℕ → ℕ\nphantom n = n\n"),
        "phantom",
        "{A}",
    );
}

/// Definitions are unfolded: `Path A a b` is the extension type whose boundary names `a` and
/// `b`, so `{a b}` in `sym` are determined by the path argument (the boundary's faces
/// are about the type's own dimension, which never blocks a solution); in `rfl` they occur
/// in the result type only.
#[test]
fn aliases_count_through_their_bodies_and_result_only_implicits_are_classified() {
    let src = format!(
        "pub {PRE}
abbrev pub rfl : {{A : Type 0}} {{a : A}} → Path A a a
rfl = λ {{a}} i. a

abbrev pub sym : {{A : Type 0}} {{a b : A}} → Path A a b → Path A b a
sym {{a}} p = λ i. hcom 0 1 a [ i = 0 ↦ j. p j | i = 1 ↦ j. a ]

abbrev pub «use» : Path ℕ zero zero
«use» = sym rfl
"
    );
    let (rfl, sym, use_, hs) = with(&src, |c| {
        (
            decl(c, "rfl"),
            decl(c, "sym"),
            decl(c, "use"),
            (hows(c, "rfl"), hows(c, "sym")),
        )
    });
    assert_eq!(rfl.status, Status::Admitted, "{rfl:?}");
    assert_eq!(sym.status, Status::Admitted, "{sym:?}");
    assert_eq!(hs.0, vec![Some(How::ByResult), Some(How::ByResult)]);
    assert_eq!(
        hs.1,
        vec![
            Some(BY_ARGUMENTS),
            Some(BY_ARGUMENTS),
            Some(BY_ARGUMENTS),
            None
        ]
    );
    // `rfl` stands where `sym`'s argument is CHECKED against `Path ?A ?a ?b` once those are
    // known from the expected type: everything is solved
    assert_eq!(use_.status, Status::Admitted, "{use_:?}");
}

/// §5.4: a result-determined implicit of an application whose type is only synthesized (here:
/// the argument of `const` at a position whose type is itself a metavariable) ends unsolved, and
/// the report says why and what edit decides it.
#[test]
fn a_result_determined_implicit_in_synthesized_position_is_reported_as_such() {
    let src = format!(
        "{PRE}
abbrev rfl : {{A : Type 0}} {{a : A}} → Path A a a
rfl = λ {{a}} i. a

abbrev const : {{A B : Type 0}} → A → B → A
const a b = a

abbrev l : ℕ
l = const zero rfl
"
    );
    let l = with(&src, |c| decl(c, "l"));
    assert_eq!(l.status, Status::Unsolved, "{l:?}");
    let a = l
        .obligations
        .iter()
        .find(|u| u.origin.describe.contains("{a} of `rfl`"))
        .unwrap_or_else(|| panic!("{l:?}"));
    assert!(
        a.note
            .as_deref()
            .is_some_and(|h| h.contains("determined only by the result type of `rfl`")),
        "{a:?}"
    );
}

/// `n + zero` does not reduce: `n` is the scrutinee of the stuck eliminator, and at a use the
/// elimination waits for `?n` instead of determining it (spec §4.11's own example) — rejected.
/// `zero + n` reduces to `n`: determined.
#[test]
fn the_scrutinee_of_a_stuck_eliminator_is_not_a_pattern() {
    undetermined(
        &format!("{PRE}\nabbrev f : {{n : ℕ}} → Vec ℕ (n + zero) → ℕ\nf xs = zero\n"),
        "f",
        "{n}",
    );
    let g = with(
        &format!("{PRE}\nabbrev g : {{n : ℕ}} → Vec ℕ (zero + n) → ℕ\ng xs = zero\n"),
        |c| decl(c, "g"),
    );
    assert_eq!(g.status, Status::Admitted, "{g:?}");
}

/// In `n + n` the second `n` stands under the eliminator stuck on the first.
#[test]
fn an_implicit_under_an_eliminator_that_is_stuck_on_an_implicit_is_not_determined() {
    let src = format!("{PRE}\nabbrev d : {{n : ℕ}} → Vec ℕ (n + n) → ℕ\nd xs = zero\n");
    undetermined(&src, "d", "{n}");
    // (two implicits of one name: only the result type determines the block's, so it is not known where the argument's type is read)
    undetermined(
        &format!(
            "{PRE}
record Tag (n : ℕ) : Type 0 where
  tag : ℕ
abbrev idx : {{k : ℕ}} → Tag k → ℕ
idx {{k = k}} t = k
mod _ {{n : ℕ}} where
  abbrev alias : Tag n
  alias = record {{ tag = zero }}
  abbrev t1 : {{n : ℕ}} → Vec ℕ (idx alias + n) → Tag (idx alias)
  t1 xs = record {{ tag = zero }}
"
        ),
        "t1",
        "{n}",
    );
    undetermined(
        &format!(
            "{PRE}
abbrev e : {{n m : ℕ}} → Vec ℕ (n + m) → ℕ
e xs = zero
"
        ),
        "e",
        "{n} {m}",
    );
}

/// An implicit applied to other implicits (`f x`, `f y` in cong's type) is a metavariable
/// applied to metavariables at a use, or, where earlier arguments have determined those,
/// to whatever terms the use has there — not a pattern: Agda's `cong` takes `f` explicitly for this
/// reason. Applied to a variable the type itself binds (`(x : A) → Path B (f x) (g x)` in
/// funext) it IS a pattern; and bare in the result's boundary it is result-determined — funext's
/// `{f g}` are both, hence by arguments.
#[test]
fn an_implicit_head_is_a_pattern_only_over_variables_the_type_binds() {
    undetermined(
        &format!(
            "{PRE}
abbrev cong : {{A B : Type 0}} {{f : A → B}} {{x y : A}} → Path A x y → Path B (f x) (f y)
cong {{f}} p = λ i. f (p i)
"
        ),
        "cong",
        // (`x` is known where the result type is read: the path before it determines it. A use may have any
        // term there, so `f x` is still no pattern)
        "{f}",
    );
    undetermined(
        &format!(
            "{PRE}
abbrev uncong : {{A B : Type 0}} {{f : A → B}} {{x y : A}} → Path B (f x) (f y) → Path A x y → ℕ
uncong p q = zero
"
        ),
        "uncong",
        "{f}",
    );
    let (d, h) = with(
        &format!(
            "{PRE}
abbrev funext : {{A B : Type 0}} {{f g : A → B}} → ((x : A) → Path B (f x) (g x)) → Path (A → B) f g
funext h = λ i x. h x i
"
        ),
        |c| (decl(c, "funext"), hows(c, "funext")),
    );
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    assert_eq!(h[2], Some(BY_ARGUMENTS));
    assert_eq!(h[3], Some(BY_ARGUMENTS));
}

/// Per §4.11's list a BOUND VARIABLE is a rigid head, an explicit binder of the signature included
/// while it is only applied: `(P : A → Type 0) {a : A} → P a → …` determines `a` — as in Agda, and
/// as higher-order signatures need; a use whose `P` drops its argument leaves `a` to that use's
/// report (the one stated way an accepted implicit can fail, s4 §4.11).
#[test]
fn an_explicit_binder_applied_to_the_implicit_is_rigid() {
    let (ph, subst, join) = with(
        &format!(
            "{PRE}\nabbrev ph : (P : ℕ → Type 0) {{a : ℕ}} → P a → ℕ\nph P x = zero\n\nabbrev subst : {{A : Type 0}} (P : A → Type 0) {{a b : A}} → Path A a b → P a → P b\nsubst P p x = coe 0 1 (i. P (p i)) x\n\nabbrev join : (M : Type 0 → Type 0) {{A : Type 0}} → M (M A) → ((X : Type 0) → M (M X) → M X) → M A\njoin M {{A}} m j = j A m\n\nabbrev u : Vec (Vec ℕ zero) zero → Vec ℕ zero\nu v = join (λ X. Vec X zero) v (λ X w. nil)\n"
        ),
        |c| (decl(c, "ph"), decl(c, "subst"), decl(c, "u")),
    );
    assert_eq!(ph.status, Status::Admitted, "{ph:?}");
    assert_eq!(subst.status, Status::Admitted, "{subst:?}");
    assert_eq!(join.status, Status::Admitted, "{join:?}");
}

/// An implicit of record type met only through projections: the unifier splits such a
/// metavariable into one per field when a projection meets it (spec §5.2), recursively, so it is
/// determined iff every LEAF occurs projected in pattern position — `p.0` with `p.1` does, `p.0`
/// alone does not (the message names `p.1`), `p.0.0`, `p.0.1` and `p.1` do for a nested
/// pair — and at a use every field is inferred.
#[test]
fn a_record_typed_implicit_through_projections() {
    let pre = format!(
        "{PRE}
data IsZero : ℕ → Type 0 where
  isZero : IsZero zero
"
    );
    undetermined(
        &format!("{pre}\nabbrev half : {{p : ℕ × ℕ}} → IsZero p.0 → ℕ\nhalf z = zero\n"),
        "half",
        "{p}",
    );
    let (both, use_) = with(
        &format!(
            "{pre}\nabbrev both : {{p : ℕ × ℕ}} → IsZero p.0 → IsZero p.1 → ℕ\nboth z w = zero\n\nabbrev «use» : ℕ\n«use» = both isZero isZero\n"
        ),
        |c| (decl(c, "both"), decl(c, "use")),
    );
    assert_eq!(both.status, Status::Admitted, "{both:?}");
    assert_eq!(use_.status, Status::Admitted, "{use_:?}");
    // a field met under a FURTHER projection: the field's metavariable is split in turn, so every
    // leaf reached is enough — and one leaf short is named
    let (nest, usen) = with(
        &format!(
            "{pre}\nabbrev nest : {{p : (ℕ × ℕ) × ℕ}} → IsZero p.0.0 → IsZero p.0.1 → IsZero p.1 → ℕ\nnest a b c = zero\n\nabbrev usen : ℕ\nusen = nest isZero isZero isZero\n"
        ),
        |c| (decl(c, "nest"), decl(c, "usen")),
    );
    assert_eq!(nest.status, Status::Admitted, "{nest:?}");
    assert_eq!(usen.status, Status::Admitted, "{usen:?}");
    undetermined(
        &format!(
            "{pre}\nabbrev nest2 : {{p : (ℕ × ℕ) × ℕ}} → IsZero p.0.0 → IsZero p.1 → ℕ\nnest2 a c = zero\n"
        ),
        "nest2",
        "{p}",
    );
    undetermined(
        &format!(
            "{pre}\nabbrev two : {{A : Type 0}} {{p q : ℕ × ℕ}} → IsZero p.0 → IsZero q.0 → ℕ\ntwo a b = zero\n"
        ),
        "two",
        "{A} {p} {q}",
    );
    undetermined(
        &format!(
            "{pre}\nabbrev twins : {{p q : ℕ × ℕ}} → IsZero p.0 → IsZero q.0 → ℕ\ntwins a b = zero\n"
        ),
        "twins",
        "{p} {q}",
    );
    undetermined(
        &format!(
            "{pre}\nG : ℕ → Type 0\nG n = ℕ\n\nabbrev known : {{f : ℕ → ℕ}} {{c : ℕ}} → G c → IsZero (f c) → ℕ\nknown a b = zero\n"
        ),
        "known",
        "{f} {c}",
    );
    // a nominal record's fields count the same way
    let (nom, usenom) = with(
        &format!(
            "{pre}\nrecord R : Type 0 where\n  fst : ℕ\n  snd : ℕ\n\nabbrev nom : {{r : R}} → IsZero r.fst → IsZero r.snd → ℕ\nnom a b = zero\n\nabbrev usenom : ℕ\nusenom = nom isZero isZero\n"
        ),
        |c| (decl(c, "nom"), decl(c, "usenom")),
    );
    assert_eq!(nom.status, Status::Admitted, "{nom:?}");
    assert_eq!(usenom.status, Status::Admitted, "{usenom:?}");
    // the fields are looked into only once a projection is met, and only where one leads: a
    // record type that is a large SHARED value (2^22 leaves as a tree) costs nothing when the
    // implicit occurs whole
    let started = super::OnCpu::start();
    let big = with(
        &format!(
            "{pre}\nabbrev Big : ℕ → Type 0\nBig zero = ℕ\nBig (suc n) = Big n × Big n\n\nabbrev twenty2 : ℕ\ntwenty2 = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))))))))\n\nabbrev bigWhole : {{p : Big twenty2}} → Path (Big twenty2) p p → ℕ\nbigWhole q = zero\n\nabbrev bigLeft : {{p : Big twenty2}} → IsZero p.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0 → ℕ\nbigLeft z = zero\n"
        ),
        |c| (decl(c, "bigWhole"), decl(c, "bigLeft")),
    );
    assert_eq!(big.0.status, Status::Admitted, "{:?}", big.0);
    // machine-independent: walking the 2²² leaves would cost steps in the millions; as built
    // the two declarations take about two hundred each (183 and 201)
    assert!(
        big.0.steps.elaboration < 2_000 && big.1.steps.elaboration < 2_000,
        "bigWhole {} / bigLeft {} elaboration steps: the field tree was walked",
        big.0.steps.elaboration,
        big.1.steps.elaboration
    );
    // one leaf of 2^22 reached: read in no time
    assert_eq!(big.1.status, Status::Admitted, "{:?}", big.1);
    assert!(
        // (a backstop only — the step bound above is the machine-independent guard; a bound of
        // seconds flaked under load)
        started.elapsed() < std::time::Duration::from_secs(60),
        "[needs a calm machine] took {:?}",
        started.elapsed()
    );
    // whole, it is a pattern like any other
    let d = with(
        &format!("{pre}\nabbrev whole : {{p : ℕ × ℕ}} → Path (ℕ × ℕ) p p → ℕ\nwhole q = zero\n"),
        |c| decl(c, "whole"),
    );
    assert_eq!(d.status, Status::Admitted, "{d:?}");
}

/// A record type with NO field — `Prim.Unit`, hereditarily a record of such, or a function into
/// one — has exactly one element up to η, so an implicit of that type is determined with no
/// occurrence at all (the unifier solves it outright); a unit FIELD of a
/// record-typed implicit no projection reaches is covered the same way, and a non-unit field
/// beside it is still named as missing.
#[test]
fn an_implicit_of_a_type_with_one_element_is_determined_vacuously() {
    let pre = format!(
        "{PRE}
data IsZero : ℕ → Type 0 where
  isZero : IsZero zero

record Two : Type 0 where
  l : Unit {{0}}
  r : Unit {{0}}

record Wrap : Type 0 where
  h : ℕ → Unit {{0}}
"
    );
    let names = [
        "unit",
        "two",
        "fun",
        "wrap",
        "useUnit",
        "useTwo",
        "useFun",
        "useWrap",
        "beside",
        "useBeside",
    ];
    let ds = with(
        &format!(
            "{pre}
abbrev unit : {{u : Unit {{0}}}} → ℕ → ℕ
unit n = n

abbrev two : {{t : Two}} → ℕ
two = zero

abbrev fun : {{g : ℕ → Unit {{0}}}} → ℕ
fun = zero

abbrev wrap : {{w : Wrap × ℕ}} → IsZero w.1 → ℕ
wrap z = zero

abbrev useUnit : ℕ
useUnit = unit zero

abbrev useTwo : ℕ
useTwo = two

abbrev useFun : ℕ
useFun = fun

abbrev useWrap : ℕ
useWrap = wrap isZero

-- a unit field beside a field a projection determines
abbrev beside : {{p : ℕ × Unit {{0}}}} → IsZero p.0 → ℕ
beside z = zero

abbrev useBeside : ℕ
useBeside = beside isZero
"
        ),
        move |c| names.map(|n| decl(c, n)),
    );
    for d in &ds {
        assert_eq!(d.status, Status::Admitted, "{d:?}");
        assert!(d.obligations.is_empty() && d.errors.is_empty(), "{d:?}");
    }
    // the non-unit component is still required: mentioned nowhere, the implicit is refused as
    // before; projected at its unit component only, the missing one is named
    undetermined(
        &format!(
            "{pre}
abbrev half : {{p : ℕ × Unit {{0}}}} → ℕ
half = zero
"
        ),
        "half",
        "{p}",
    );
    undetermined(
        &format!(
            "{pre}
data AtUnit : Unit {{0}} → Type 0 where
  at : (u : Unit {{0}}) → AtUnit u

abbrev half2 : {{p : ℕ × Unit {{0}}}} → AtUnit p.1 → ℕ
half2 a = zero
"
        ),
        "half2",
        "{p}",
    );
}

/// An implicit FUNCTION into a record type, met only projected after being applied to variables
/// the type binds (`(p y).0`, `(p y).1`): the unifier splits `?p` under its binder when the
/// projection meets it (`?p := λ y. (?p₀ y , ?p₁ y)`), so every leaf projected after pattern
/// arguments determines it — one leaf short does not, and an application to a non-variable is
/// still no pattern.
#[test]
fn a_function_into_a_record_projected_after_pattern_arguments() {
    let pre = format!(
        "{PRE}
data IsZero : ℕ → Type 0 where
  isZero : IsZero zero
"
    );
    let (fr, use_) = with(
        &format!(
            "{pre}\nabbrev fr : {{p : ℕ → ℕ × ℕ}} → ((y : ℕ) → IsZero (p y).0) → ((y : ℕ) → IsZero (p y).1) → ℕ\nfr a b = zero\n\nabbrev «use» : ℕ\n«use» = fr (λ y. isZero) (λ y. isZero)\n"
        ),
        |c| (decl(c, "fr"), decl(c, "use")),
    );
    assert_eq!(fr.status, Status::Admitted, "{fr:?}");
    assert_eq!(use_.status, Status::Admitted, "{use_:?}");
    undetermined(
        &format!(
            "{pre}\nabbrev fr1 : {{p : ℕ → ℕ × ℕ}} → ((y : ℕ) → IsZero (p y).0) → ℕ\nfr1 a = zero\n"
        ),
        "fr1",
        "{p}",
    );
    undetermined(
        &format!(
            "{pre}\nabbrev fr2 : {{p : ℕ → ℕ × ℕ}} → IsZero (p zero).0 → IsZero (p zero).1 → ℕ\nfr2 a b = zero\n"
        ),
        "fr2",
        "{p}",
    );
}

/// Principle 5 at the declaration: an occurrence only under a face about a dimension THE
/// SIGNATURE binds (`A [ i = 0 ↦ a ]` after `(i : 𝕀)`) never solves at a use, so it does not
/// determine; under the extension type's OWN dimension (`(i : 𝕀) → A [ i = 0 ↦ a ]` as one
/// argument) it does.
#[test]
fn a_face_about_the_signatures_own_dimension_does_not_determine() {
    undetermined(
        &format!("{PRE}\nabbrev cap : {{a : ℕ}} (i : 𝕀) → ℕ [ i = 0 ↦ a ] → ℕ\ncap i x = x\n"),
        "cap",
        "{a}",
    );
    let d = with(
        &format!(
            "{PRE}\nabbrev line : {{a : ℕ}} → ((i : 𝕀) → ℕ [ i = 0 ↦ a ]) → ℕ\nline l = l 1\n"
        ),
        |c| decl(c, "line"),
    );
    assert_eq!(d.status, Status::Admitted, "{d:?}");
}

/// The declaration check promises what a use delivers: an implicit field determined by the
/// constructor's TARGET indices (`{n}` of `cons` through `Vec A (suc n)`, and through it the
/// inner `nil`'s `zero`) is solved at a use, because the elaborator compares the target's indices
/// with the expected type's itself (s4 §4.5 as built; the kernel repeats the comparison) — also
/// under the η-expansion of an under-applied constructor; and a constructor landing at the wrong
/// index is a mismatch located at the application, in the elaborator's words.
#[test]
fn an_implicit_field_determined_by_the_target_is_inferred_at_a_use() {
    let src = format!(
        "{PRE}
abbrev v1 : Vec ℕ (suc zero)
v1 = cons zero nil

abbrev mk : ℕ → Vec ℕ (suc zero)
mk = λ x. cons x nil

abbrev eta : Vec ℕ zero → Vec ℕ (suc zero)
eta = cons zero

abbrev bad : Vec ℕ zero
bad = cons zero nil
"
    );
    let (v1, mk, eta, bad) = with(&src, |c| {
        (decl(c, "v1"), decl(c, "mk"), decl(c, "eta"), decl(c, "bad"))
    });
    assert_eq!(v1.status, Status::Admitted, "{v1:?}");
    assert_eq!(mk.status, Status::Admitted, "{mk:?}");
    assert_eq!(eta.status, Status::Admitted, "{eta:?}");
    assert_eq!(bad.status, Status::Rejected, "{bad:?}");
    assert_eq!(bad.errors[0].kind, EK::TypeMismatch, "{bad:?}");
    assert!(
        bad.errors[0]
            .message
            .finding()
            .contains("lands at index `1`"),
        "{bad:?}"
    );
    // (the type the message calls expected is given as data too, alone: the report's `expected`)
    assert_eq!(
        (
            bad.errors[0].expected().as_deref(),
            bad.errors[0].actual().as_deref(),
        ),
        (Some("Vec ℕ 0"), None)
    );
}

/// An implicit under a function defined by cases on an EXPLICIT argument of the signature does not
/// count (the conservative rule, chosen over an every-case refinement that proved to
/// need several side conditions to be sound): Agda-stdlib's
/// `take : {A} (m : ℕ) {n} → Vec A (m + n) → …` must take `n` explicitly, and the message says why;
/// likewise a type computed by cases on a flag, and an explicit binder whose application to the
/// implicit is then taken apart by cases (`dbl (P a)`: `P := suc` gives `suc (suc (dbl ?a))`).
#[test]
fn a_function_by_cases_on_an_explicit_argument_hides_the_implicit() {
    let pre = format!(
        "{PRE}
data Bool : Type 0 where
  true false : Bool

abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev T : Bool → ℕ → Type 0
T true n = Vec ℕ n
T false n = Vec Bool n
"
    );
    undetermined(
        &format!(
            "{pre}\nabbrev take : {{A : Type 0}} (m : ℕ) {{n : ℕ}} → Vec A (m + n) → ℕ\ntake m xs = m\n"
        ),
        "take",
        "{n}",
    );
    undetermined(
        &format!("{pre}\nabbrev both : {{n : ℕ}} (b : Bool) → T b n → ℕ\nboth b t = zero\n"),
        "both",
        "{n}",
    );
    undetermined(
        &format!("{pre}\nabbrev g : (P : ℕ → ℕ) {{a : ℕ}} → Vec ℕ (dbl (P a)) → ℕ\ng P v = zero\n"),
        "g",
        "{a}",
    );
    // the explicit spelling is the way out, and its uses solve nothing they should not
    let d = with(
        &format!(
            "{pre}\nabbrev takeE : {{A : Type 0}} (m n : ℕ) → Vec A (m + n) → ℕ\ntakeE m n xs = m\n\nabbrev u : Vec ℕ (suc (suc zero)) → ℕ\nu v = takeE (suc zero) (suc zero) v\n"
        ),
        |c| decl(c, "u"),
    );
    assert_eq!(d.status, Status::Admitted, "{d:?}");
}

/// An eliminator stuck on an eliminator stuck on a variable the TYPE binds is as rigid as the
/// inner one (nothing a use does makes `k + j` compute when `k` is Π-bound inside the argument).
#[test]
fn a_nested_stuck_eliminator_on_inner_variables_is_rigid() {
    let d = with(
        &format!(
            "{PRE}
abbrev f : {{n : ℕ}} → ((k j : ℕ) → Vec ℕ ((k + j) + n)) → ℕ
f g = zero
"
        ),
        |c| decl(c, "f"),
    );
    assert_eq!(d.status, Status::Admitted, "{d:?}");
}

/// A hypothesis in the telescope that can never hold does not excuse the implicits BEFORE it: they
/// are decided on what determines them up to there (nothing later exists for any use).
#[test]
fn an_implicit_before_a_dead_hypothesis_is_still_checked() {
    undetermined(
        &format!(
            "{PRE}
abbrev never : {{A : Type 0}} (i : 𝕀) → [ i = 0 ] → [ i = 1 ] → [ ]
never i = [ i = 0 ↦ [ ] ]
"
        ),
        "never",
        "{A}",
    );
}

/// The promise holds for a path given as a λ: the elaborator compares the λ's faces with the
/// path type's boundary itself (the kernel's premise, done first), so `{a b} → Path ℕ a b → …`
/// applied to `λ i. zero` solves `a` and `b`; likewise a term checked into a cubical subtype
/// against its faces. A λ with a wrong endpoint is `BoundaryMismatch` at the λ's body.
#[test]
fn a_lambda_into_a_path_type_determines_the_endpoints() {
    let src = format!(
        "{PRE}
abbrev ends : {{a b : ℕ}} → Path ℕ a b → ℕ
ends {{a}} p = a

abbrev u : ℕ
u = ends (λ i. zero)

abbrev line : {{a : ℕ}} → ((i : 𝕀) → ℕ [ i = 0 ↦ a ]) → ℕ
line l = l 1

abbrev v : ℕ
v = line (λ i. suc zero)

abbrev wrong : Path ℕ zero (suc zero)
wrong = λ i. zero
"
    );
    let (u, v, wrong) = with(&src, |c| (decl(c, "u"), decl(c, "v"), decl(c, "wrong")));
    assert_eq!(u.status, Status::Admitted, "{u:?}");
    assert_eq!(v.status, Status::Admitted, "{v:?}");
    assert_eq!(wrong.status, Status::Rejected, "{wrong:?}");
    assert_eq!(wrong.errors[0].kind, EK::BoundaryMismatch, "{wrong:?}");
}

/// A definition applied to arguments that mention no implicit is never unfolded by the check (it
/// is closed: nothing inside can mention one): a `2^16`-sized index costs nothing at the
/// declaration, with or without implicits around it, for definitions and constructors alike.
#[test]
fn closed_subterms_are_not_unfolded() {
    let src = format!(
        "{PRE}
abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev exp2 : ℕ → ℕ
exp2 zero = suc zero
exp2 (suc n) = dbl (exp2 n)

abbrev sixteen : ℕ
sixteen = dbl (dbl (dbl (dbl (suc zero))))

data Big : Type 1 where
  mkBig : {{A : Type 0}} → A → Vec ℕ (exp2 sixteen) → Big

abbrev big : {{A : Type 0}} → Vec ℕ (exp2 sixteen) → A → A
big v a = a
"
    );
    let started = super::OnCpu::start();
    let (d, b) = with(&src, |c| (decl(c, "Big"), decl(c, "big")));
    // machine-independent: unfolding `exp2 sixteen` would cost tens of thousands of steps (a
    // numeral of 65,536); as built the two take a few dozen (22 and 35)
    assert!(
        d.steps.elaboration < 5_000 && b.steps.elaboration < 5_000,
        "Big {} / big {} elaboration steps: the closed application was unfolded",
        d.steps.elaboration,
        b.steps.elaboration
    );
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    assert_eq!(b.status, Status::Admitted, "{b:?}");
    assert!(
        // (a backstop only — the step bound above is the machine-independent guard; a bound of
        // seconds flaked under load)
        started.elapsed() < std::time::Duration::from_secs(60),
        "[needs a calm machine] took {:?}",
        started.elapsed()
    );
}

/// A definition whose arguments mention an implicit is unfolded only as deep as
/// some pass needs — the telescope is examined with at most 1, 2, 4, 8 unfoldings along any
/// path, then unbounded, and the first pass whose answer more unfolding cannot change decides
/// (every pass over the same telescope values; in a bounded pass each scan stops after 25 k steps of
/// its own). So an EXPENSIVE
/// unfolding standing before the argument that determines the implicit cheaply is never made
/// (the seplogic port's `{A B} (h : X ⟶ A ×ᵒ B) (f : X ⟶ A) (g : X ⟶ B)`: 8 GiB of
/// instance proofs would be unfolded before `f` is reached), and binder order does not decide the
/// cost: `wide` (`D11 A.car` first — eleven nested definitions, 2¹¹ leaves once unfolded, no two
/// alike, each holding `A` only under a projection, so no leaf settles the record-typed `A` and the
/// unbounded walk opens them all: 30.7 k steps against `narrow`'s 37) costs a few dozen, like
/// `narrow` (`Boxed A` first, which settles `A` whole at once).
/// `deeper` needs two unfoldings (`Wrap (Wrap A)`), so the first pass cuts and the second
/// classifies it; `lost`'s implicit vanishes five definitions deep (`K A = ℕ`): the
/// passes cut until one opens `K`, finds nothing, and rejects it.
#[test]
fn definitions_are_unfolded_only_as_deep_as_determinedness_needs() {
    let src = format!(
        "{PRE}
abbrev D0 : Type 0 → Type 0
D0 X = X
abbrev D1 : Type 0 → Type 0
D1 X = (x : D0 X) × D0 (X × ℕ)
abbrev D2 : Type 0 → Type 0
D2 X = (x : D1 X) × D1 (X × ℕ)
abbrev D3 : Type 0 → Type 0
D3 X = (x : D2 X) × D2 (X × ℕ)
abbrev D4 : Type 0 → Type 0
D4 X = (x : D3 X) × D3 (X × ℕ)
abbrev D5 : Type 0 → Type 0
D5 X = (x : D4 X) × D4 (X × ℕ)
abbrev D6 : Type 0 → Type 0
D6 X = (x : D5 X) × D5 (X × ℕ)
abbrev D7 : Type 0 → Type 0
D7 X = (x : D6 X) × D6 (X × ℕ)
abbrev D8 : Type 0 → Type 0
D8 X = (x : D7 X) × D7 (X × ℕ)
abbrev D9 : Type 0 → Type 0
D9 X = (x : D8 X) × D8 (X × ℕ)
abbrev D10 : Type 0 → Type 0
D10 X = (x : D9 X) × D9 (X × ℕ)
abbrev D11 : Type 0 → Type 0
D11 X = (x : D10 X) × D10 (X × ℕ)

record Bund : Type 1 where
  car : Type 0
  pt : car

record Boxed (A : Bund) : Type 0 where
  unbox : A.car

abbrev wide : {{A : Bund}} → D11 A.car → Boxed A → ℕ
wide r b = zero

abbrev narrow : {{A : Bund}} → Boxed A → D11 A.car → ℕ
narrow b r = zero

abbrev Wrap : Type 0 → Type 0
Wrap X = (x : X) × ℕ

abbrev deeper : {{A : Type 0}} → Wrap (Wrap A) → A
deeper w = w.0.0

abbrev K : Type 0 → Type 0
K X = ℕ

abbrev lost : {{A : Type 0}} → Wrap (Wrap (Wrap (Wrap (K A)))) → ℕ
lost w = zero

abbrev Ent : Type 0 → Type 0 → Type 0
Ent P Q = P → Q

abbrev byResult : {{A : Bund}} → Ent (D11 A.car) (Boxed A)
byResult {{A}} d = record {{ unbox = A.pt }}

record RelW (A : Bund) (r : A.car → A.car → Type 0) : Type 0 where
  rel : r A.pt A.pt

abbrev mixed : {{A : Bund}} {{r : A.car → A.car → Type 0}} → Boxed A → D11 A.car → r A.pt A.pt → RelW A r
mixed {{A}} {{r}} b d p = record {{ rel = p }}
"
    );
    let (wide, narrow, deeper, by_result, mixed, hs) = with(&src, |c| {
        (
            decl(c, "wide"),
            decl(c, "narrow"),
            decl(c, "deeper"),
            decl(c, "byResult"),
            decl(c, "mixed"),
            (
                hows(c, "wide"),
                hows(c, "narrow"),
                hows(c, "deeper"),
                hows(c, "byResult"),
                hows(c, "mixed"),
            ),
        )
    });
    for d in [&wide, &narrow, &deeper] {
        assert_eq!(d.status, Status::Admitted, "{d:?}");
    }
    let a = Some(BY_ARGUMENTS);
    assert_eq!(hs.0, vec![a, None, None]);
    assert_eq!(hs.1, vec![a, None, None]);
    // `deeper`: pass 1 opens the outer `Wrap`, keeps `Wrap A` and finds `A` by the result (the type
    // `A`); the kept application, read back, mentions `A`, so pass 1 may not decide and pass 2 finds
    // `A` by ARGUMENTS — the guard that the read-back and its index do find a mention
    assert_eq!(hs.2, vec![a, None]);
    // binder order no longer decides the cost: both a few dozen steps (the unbounded walk alone
    // spends 30.7 k on `wide`'s `D11 A.car`)
    let (w, n) = (wide.steps.elaboration, narrow.steps.elaboration);
    assert!(w < 2_000 && n < 2_000, "wide {w}, narrow {n}");
    assert!(w.abs_diff(n) < 200, "wide {w}, narrow {n}");
    // determined by the RESULT alone: `Ent` unfolds to a Π whose domain `D11 A.car` is walked
    // as a result position, so no argument scan exists to upgrade `A` — pass 1 opens `D11` one
    // deep, leaves the rest folded (a cut, not in an argument), finds `A` under `Boxed`, decides
    assert_eq!(by_result.status, Status::Admitted, "{by_result:?}");
    assert_eq!(hs.3, vec![Some(How::ByResult)]);
    let b = by_result.steps.elaboration;
    assert!(b < 3_000, "byResult {b}");
    // `A` by arguments (`Boxed A`), `r` by the result only (`r A.pt A.pt` in an argument is
    // no pattern — `A.pt` is not a variable the type binds); the dear argument `D11 A.car`
    // mentions `A` alone, so what pass 1 leaves folded of it cannot hold `r`, and pass 1
    // decides — before the declined application was read for WHICH implicits it mentions, the
    // passes ran on to the unbounded one for it (a math library's `{r}` sections over
    // multiset membership: 13.7 M steps a signature)
    assert_eq!(mixed.status, Status::Admitted, "{mixed:?}");
    assert_eq!(
        hs.4,
        vec![Some(BY_ARGUMENTS), Some(How::ByResult), None, None, None]
    );
    let m = mixed.steps.elaboration;
    assert!(m < 4_000, "mixed {m}");
    undetermined(&src, "lost", "{A}");
}

/// The allowance, per scan: a binder that is dear to walk and cannot be cut (a
/// function by clauses computing a 2¹⁴-leaf type over the record-typed implicit's projection, so
/// no leaf settles it) written BEFORE the binder that settles the implicit one alias deep. The old
/// walk examined the dear binder whole first (115 k steps); a bounded pass whose allowance were
/// charged per PASS would die in it and never reach the cheap binder, every pass (215 k); charged
/// per scan, pass 1 stops the dear scan at 25 k, walks on, settles at `Wrap (Boxed A)` and
/// decides. With the cheap binder two aliases deep it is pass 2
/// that settles, after one more stopped scan.
#[test]
fn a_dear_scan_is_stopped_at_its_allowance_and_the_pass_walks_on() {
    let src = format!(
        "{PRE}
record Bund : Type 1 where
  car : Type 0
  pt : car

record Boxed (A : Bund) : Type 0 where
  unbox : A.car

abbrev Wrap : Type 0 → Type 0
Wrap X = (x : X) × ℕ

abbrev fourteen : ℕ
fourteen = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))

abbrev T : ℕ → Type 0 → Type 0
T zero X = X
T (suc n) X = (x : T n X) × T n (X × ℕ)

abbrev dearThenCheap : {{A : Bund}} → T fourteen A.car → Wrap (Boxed A) → ℕ
dearThenCheap t w = zero

abbrev dearThenCheap2 : {{A : Bund}} → T fourteen A.car → Wrap (Wrap (Boxed A)) → ℕ
dearThenCheap2 t w = zero
"
    );
    let (a, b, hs) = with(&src, |c| {
        (
            decl(c, "dearThenCheap"),
            decl(c, "dearThenCheap2"),
            (hows(c, "dearThenCheap"), hows(c, "dearThenCheap2")),
        )
    });
    assert_eq!(a.status, Status::Admitted, "{a:?}");
    assert_eq!(b.status, Status::Admitted, "{b:?}");
    let by_args = vec![Some(BY_ARGUMENTS), None, None];
    assert_eq!(hs.0, by_args);
    assert_eq!(hs.1, by_args);
    // one stopped scan (≈25 k) and a settlement; two for the second — against 115 k for the old
    // walk and 215 k were the allowance the pass's rather than the scan's
    assert!(
        a.steps.elaboration < 40_000,
        "dearThenCheap {}",
        a.steps.elaboration
    );
    assert!(
        b.steps.elaboration < 70_000,
        "dearThenCheap2 {}",
        b.steps.elaboration
    );
}

/// An implicit family applied to a LATER EXPLICIT argument of the signature (`{{P : Bool → Type}}
/// … (b : Bool) → P b`, an induction principle's motive) is not a pattern a use can count on — `b`
/// may be `true` there.
#[test]
fn an_implicit_applied_to_an_explicit_argument_is_not_determined() {
    undetermined(
        &format!(
            "{PRE}
data Bool : Type 0 where
  true false : Bool

abbrev Bool-ind : {{P : Bool → Type 0}} → P true → P false → (b : Bool) → P b
Bool-ind t f true = t
Bool-ind t f false = f
"
        ),
        "Bool-ind",
        "{P}",
    );
}

/// A result type that unfolds to further Πs (`fr : {{n}} → F n` with `F n = (b : Bool) → D b n`): a
/// use may apply `fr` past its declared arguments, so those binders are arguments a use
/// instantiates, not variables the type binds — a function by cases on `b` hides `n` exactly as it
/// would on a declared `(b : Bool)`.
#[test]
fn binders_of_an_unfolded_result_type_are_use_instantiated() {
    undetermined(
        &format!(
            "{PRE}
data Bool : Type 0 where
  true false : Bool

abbrev D : Bool → ℕ → Type 0
D true n = Vec ℕ n → ℕ
D false n = ℕ

abbrev F : ℕ → Type 0
F n = (b : Bool) → D b n

abbrev fr : {{n : ℕ}} → F n
fr = elim [ true ↦ λ v. zero | false ↦ zero ]
"
        ),
        "fr",
        "{n}",
    );
    // a plain Π in the unfolded result still determines through its domain (result-class)
    let (d, h) = with(
        &format!(
            "{PRE}
abbrev G : ℕ → Type 0
G n = Vec ℕ n → ℕ

abbrev g : {{n : ℕ}} → G n
g = λ v. zero

abbrev u : ℕ
u = g (cons zero nil)
"
        ),
        |c| (decl(c, "g"), hows(c, "g")),
    );
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    assert_eq!(h, vec![Some(How::ByResult)]);
}

/// An explicit binder APPLIED is an opaque constant to the check, so a λ inside its argument binds
/// a variable the type binds and `(P : (ℕ → ℕ) → Type 0) {n} → P (λ y. h y n zero) → ℕ` passes (the
/// eliminator is stuck on `y`) — the stated price being that a use whose `P` applies the λ
/// (`λ f. Vec ℕ (f 1)`) can leave `n` to its report, like `P := λ _. ℕ` does for `P a`.
#[test]
fn a_lambda_under_an_explicit_head_binds_a_variable_the_type_binds() {
    let (g, u) = with(
        &format!(
            "{PRE}
abbrev h : ℕ → ℕ → ℕ → ℕ
h zero a b = a
h (suc k) a b = h k b a

abbrev g : (P : (ℕ → ℕ) → Type 0) {{n : ℕ}} → P (λ y. h y n zero) → ℕ
g P x = zero

abbrev useG : Vec ℕ zero → ℕ
useG v = g (λ f. Vec ℕ (f (suc zero))) v
"
        ),
        |c| (decl(c, "g"), decl(c, "useG")),
    );
    assert_eq!(g.status, Status::Admitted, "{g:?}");
    assert_eq!(u.status, Status::Unsolved, "{u:?}");
}

/// A variable applied AS A PATH is, wherever a face of its type holds, what that face states — `(L : Path (ℕ → Type 0) K VN) (i : 𝕀) {n} →
/// L i n → ℕ` at `i := 0` asks `K n ≡ ℕ` and loses `n` — so its arguments do not count. Nor do they with the dimension bound inside the
/// argument (`(i : 𝕀) → L i n`): the check does not know the faces of the type of `L`.
#[test]
fn a_variable_applied_as_a_path_hides_its_arguments() {
    let pre = format!(
        "{PRE}
abbrev Path1 : (A : Type 1) → A → A → Type 1
Path1 A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev K : ℕ → Type 0
K m = ℕ

abbrev VN : ℕ → Type 0
VN n = Vec ℕ n
"
    );
    undetermined(
        &format!(
            "{pre}\nabbrev g : (L : Path1 (ℕ → Type 0) K VN) (i : 𝕀) {{n : ℕ}} → L i n → ℕ\ng L i x = zero\n"
        ),
        "g",
        "{n}",
    );
    undetermined(
        &format!(
            "{pre}\nabbrev f : (L : Path1 (ℕ → Type 0) K VN) {{n : ℕ}} → ((i : 𝕀) → L i n) → ℕ\nf L x = zero\n"
        ),
        "f",
        "{n}",
    );
}

/// A path type's FAMILY is searched before its BOUNDARY, and the search stops once every implicit is
/// found: `same-tree : {A} {a} → Path (TreeOver A) (fullOver a n20) (fullOver a n20)` finds `A` in
/// the family (under Π formers once `TreeOver` unfolds) and then `a` at the first leaf of the first
/// endpoint — a definition applied to the implicits, so unfolded (§4.11: "checked with definitions
/// unfolded"), to a full binary tree of Church depth 20 whose leaves are `l a` under λs and
/// variables the type binds: rigid, so `a`, which occurs ONLY in the boundary, is still reached and
/// is result-determined like `A`: under 10,000 elaboration steps (the passes re-walk the type, and
/// the check reads the arguments of each `both {A} t u` once more, syntactically, before opening
/// it, `A` being settled by then). Searched boundary-first the
/// two endpoints are 2²¹ leaves walked whole before `A` is looked for, at over 10⁷ steps: §4.11's
/// verdict is the same either way, the figure pinned here is the search's cost. Likewise a cubical
/// SUBTYPE's type before its partial element: `capped : {A} (i : 𝕀) (u : Nat) → TreeOver A [ i = 0 ↦
/// grow A n20 ]` (a mixed telescope, so `A [ … ]` is the subtype, not the extension type's sugar)
/// finds `A` in `TreeOver A` and never walks the partial element — a tree of 2²⁰ nodes under a face
/// about the SIGNATURE's dimension, where nothing would count anyway: 133 steps (5.3·10⁶ if it is walked).
#[test]
fn a_path_type_s_family_is_searched_before_its_boundary() {
    let pre = "\
abbrev Nat : Type 3
Nat = (N : Type 2) → (N → N) → N → N

abbrev n2 : Nat
n2 = λ N s z. s (s z)

abbrev n5 : Nat
n5 = λ N s z. s (s (s (s (s z))))

abbrev mul : Nat → Nat → Nat
mul a b = λ N s z. a N (b N s) z

abbrev n10 : Nat
n10 = mul n2 n5

abbrev n20 : Nat
n20 = mul n2 n10

abbrev TreeOver : Type 1 → Type 2
TreeOver A = (T : Type 1) → (T → T → T) → (A → T) → T

abbrev leafAt : {A : Type 1} → A → TreeOver A
leafAt a = λ T n l. l a

abbrev both : {A : Type 1} → TreeOver A → TreeOver A → TreeOver A
both t u = λ T n l. n (t T n l) (u T n l)

abbrev fullOver : {A : Type 1} → A → Nat → TreeOver A
fullOver {A} a k = k (TreeOver A) (λ t. both t t) (leafAt a)

abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → Path {ℓ} A a a
refl {a = a} = λ i. a

abbrev TreeOver' : Type 1 → Type 2
TreeOver' A = (T : Type 1) → (T → T → T) → (A → T) → T → T

abbrev tip : {A : Type 1} → TreeOver' A
tip = λ T n l e. e

abbrev both' : {A : Type 1} → TreeOver' A → TreeOver' A → TreeOver' A
both' t u = λ T n l e. n (t T n l e) (u T n l e)

abbrev grow : (A : Type 1) → Nat → TreeOver' A
grow A k = k (TreeOver' A) (λ t. both' t t) tip
";
    let (tree, tree_h, capped, capped_h) = with(
        &format!(
            "{pre}
abbrev same-tree : {{A : Type 1}} {{a : A}} → Path {{2}} (TreeOver A) (fullOver a n20) (fullOver a n20)
same-tree = refl

abbrev capped : {{A : Type 1}} (i : 𝕀) (u : Nat) → TreeOver' A [ i = 0 ↦ grow A n20 ]
capped {{A}} i u = grow A n20
"
        ),
        |c| {
            (
                decl(c, "same-tree"),
                hows(c, "same-tree"),
                decl(c, "capped"),
                hows(c, "capped"),
            )
        },
    );
    assert_eq!(tree.status, Status::Admitted, "{tree:?}");
    assert_eq!(tree_h, vec![Some(How::ByResult), Some(How::ByResult)]);
    assert!(
        tree.steps.elaboration < 10_000,
        "stating `same-tree` took {} elaboration steps: was an endpoint's tree walked before the family?",
        tree.steps.elaboration
    );
    assert_eq!(capped.status, Status::Admitted, "{capped:?}");
    assert_eq!(capped_h, vec![Some(How::ByResult), None, None]);
    assert!(
        capped.steps.elaboration < 5_000,
        "stating `capped` took {} elaboration steps: was the partial element walked before the type?",
        capped.steps.elaboration
    );
}

/// The walk opens each value NODE once per mode under one theory, so its cost follows the value graph,
/// not the unfolded tree (here at Church depth 30 — 2³⁰ leaves read as a tree). `BigDom k X = k
/// (Type 0) (λ T. T × T) X` (and `G`, a universe up) is thirty Σ nodes, each shared by both fields
/// of the one above; `BigI` shares its `T` below two DISTINCT dimension binders, which add no
/// equation, so the set is kept across them. `slow`'s path family is a Π whose domain is the graph
/// over `X` (unfolded: its argument names an implicit) and whose codomain names `X`; `shared`'s is a
/// Σ whose last field mentions the graph over `A`, found at its first leaf while `a` is still
/// open; `dagwalk` meets the graph in an ARGUMENT with `Y` only in the far endpoint, so no early
/// exit can help in any visiting order; `twice`'s graph carries `y` softly (under `◌+◌` by cases
/// on the explicit `m`) so nothing is ever determined early and every level unfolds; and `nested`'s
/// argument type is a thousand applications of an alias `F T = T × T` one inside the other, each
/// of which is PROBED for an implicit before it is unfolded — with the probe's answers memoized per
/// node, a thousand probes of one node each instead of the i-th probing all i below it (5·10⁵
/// arrivals). All five are admitted, the first four in 437–672 steps, `nested` in 9,010; with every arrival opened
/// `slow`, `shared` and `dagwalk` each abort at 4.8 GB after ≈11 s under a 10 GB address-space
/// cap with a few hundred steps COUNTED — the walk charged nothing of its own; uncapped, `slow`
/// was measured reaching the task's 8 GiB store limit after 18 s — and `twice`, whose tree IS
/// charged through the instantiations it forces, stops at the 10⁷-step limit.
#[test]
fn a_shared_value_is_opened_once() {
    let pre = "\
abbrev Nat : Type 2
Nat = (N : Type 1) → (N → N) → N → N

abbrev n2 : Nat
n2 = λ N s z. s (s z)

abbrev n3 : Nat
n3 = λ N s z. s (s (s z))

abbrev n5 : Nat
n5 = λ N s z. s (s (s (s (s z))))

abbrev mul : Nat → Nat → Nat
mul a b = λ N s z. a N (b N s) z

abbrev n10 : Nat
n10 = mul n2 n5

abbrev n30 : Nat
n30 = mul n3 n10

abbrev BigDom : Nat → Type 0 → Type 0
BigDom k X = k (Type 0) (λ T. T × T) X

abbrev BigTy : Nat → Type 0 → Type 0
BigTy k X = BigDom k X → X

abbrev cst : {X : Type 0} → X → BigTy n30 X
cst x = λ _. x

abbrev BigI : Nat → Type 0 → Type 0
BigI k E = k (Type 0) (λ T. ((i : 𝕀) → T [ ]) × ((j : 𝕀) → T [ ])) E

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → Path {ℓ} A a a
refl {a = a} = λ i. a

abbrev Nat' : Type 3
Nat' = (N : Type 2) → (N → N) → N → N

abbrev m2 : Nat'
m2 = λ N s z. s (s z)

abbrev m5 : Nat'
m5 = λ N s z. s (s (s (s (s z))))

abbrev mul' : Nat' → Nat' → Nat'
mul' a b = λ N s z. a N (b N s) z

abbrev m30 : Nat'
m30 = mul' (λ N s z. s (s (s z))) (mul' m2 m5)

abbrev G : Type 1 → Nat' → Type 1
G A k = k (Type 1) (λ t. t × t) A
";
    // a thousand nested applications of the alias `F`, for `nested`
    let nest = format!("{}X{}", "F (".repeat(1000), ")".repeat(1000));
    let out = with(
        &format!(
            "{PRE}{pre}
abbrev slow : {{X : Type 0}} {{x : X}} → Path {{0}} (BigTy n30 X) (cst x) (cst x)
slow = refl

abbrev shared : {{A : Type 1}} {{a : A}} → Path {{2}} ((T : Type 1) × T × (G A m30 → G A m30)) (A , a , λ g. g) (A , a , λ g. g) → A
shared p = (p 0).1

abbrev dagwalk : {{X Y : Type 0}} → Path {{1}} (Type 0) (BigDom n30 X) Y → BigDom n30 X → Y
dagwalk p v = coe 0 1 (i. p i) v

abbrev twice : {{X : Type 0}} (m : ℕ) {{y : ℕ}} → Path {{1}} (Type 0) (BigI n30 (Vec X (m + y))) (Vec X y) → ℕ
twice m p = m

abbrev F : Type 0 → Type 0
F T = T × T

abbrev nested : {{X : Type 0}} → {nest} → X → X
nested p x = x
"
        ),
        |c| ["slow", "shared", "dagwalk", "twice", "nested"].map(|n| (n, decl(c, n), hows(c, n))),
    );
    let r = Some(How::ByResult);
    let a = Some(BY_ARGUMENTS);
    // (measured: 636, 672, 437, 498 — and 9,010 for `nested`, three arrivals a level plus
    // the argument type's own elaboration; quadratic probing made that 5·10⁵)
    let expected: [(&str, Vec<Option<How>>, u64); 5] = [
        ("slow", vec![r, r], 2_000),
        ("shared", vec![a, a, None], 2_000),
        ("dagwalk", vec![a, a, None, None], 2_000),
        ("twice", vec![a, None, a, None], 2_000),
        ("nested", vec![a, None, None], 12_000),
    ];
    for ((name, d, h), (_, want, bound)) in out.iter().zip(expected) {
        assert_eq!(d.status, Status::Admitted, "{name}: {d:?}");
        assert_eq!(*h, want, "{name}");
        assert!(
            d.steps.elaboration < bound,
            "`{name}` took {} elaboration steps: was a shared node opened per arrival?",
            d.steps.elaboration
        );
    }
}

/// No end is released (the module comment of `determined.rs`). `{h : Path T a a}` is determined by `e1`'s type (`h i`, a pattern). `e2`'s
/// `D T (λ i. h i)` mentions only `h`; unfolded, `D` applies the line at `0`, which by the TYPE of `h` is `a`. The check does not take that
/// step: the variables that it examines a type on have no type, so `h @ 0` stays stuck, and `deep` has `a` by its result alone. Where `a` stands
/// nowhere else (`ends`, `ends3`), the declared type of `h` determines it, and a use infers it.
#[test]
fn an_end_that_only_a_paths_type_states_is_not_released() {
    let src = format!(
        "pub {PRE}
abbrev pub D : (T : Type 0) → ((i : 𝕀) → T) → T
D T q = q 0

abbrev pub ends : (T : Type 0) (R : ((i : 𝕀) → T) → Type 0) (Q : T → Type 0) {{a : T}} {{h : Path {{0}} T a a}} (e1 : R (λ i. h i)) (e2 : Q (D T (λ i. h i))) → T
ends T R Q {{a = a}} {{h = h}} e1 e2 = a

abbrev pub ends3 : (T : Type 0) (R : ((i : 𝕀) → T) → Type 0) (Q : T → Type 0) {{a : T}} {{h : Path {{0}} T a a}} (e : R (λ i. h i) × Q (D T (λ i. h i))) → T
ends3 T R Q {{a = a}} {{h = h}} e = a

abbrev pub told : (T : Type 0) (R : ((i : 𝕀) → T) → Type 0) (Q : T → Type 0) (a : T) {{h : Path {{0}} T a a}} (e1 : R (λ i. h i)) (e2 : Q (D T (λ i. h i))) → T
told T R Q a {{h = h}} e1 e2 = a

abbrev pub «use» : (T : Type 0) (R : ((i : 𝕀) → T) → Type 0) (Q : T → Type 0) (t : T) (q : Path {{0}} T t t) (r : R (λ i. q i)) (e : Q (D T (λ i. q i))) → T
«use» T R Q t q r e = told T R Q (ends T R Q r e) r e

abbrev pub Wr : Type 0 → Type 0
Wr X = (x : X) × ℕ

abbrev pub deep : (T : Type 0) (R : ((i : 𝕀) → T) → Type 0) (Q : T → Type 0) {{a : T}} {{h : Path {{0}} T a a}} (e1 : R (λ i. h i)) (e2 : Wr (Q (D T (λ i. h i)))) → Q a
deep T R Q {{a = a}} {{h = h}} e1 e2 = e2.0

pub record TagAt (T : Type 0) (a : T) : Type 0 where
  pub tagAt : ℕ
abbrev pub shallow : {{T : Type 0}} (Q : T → Type 0) (t : T) (q : Path {{0}} T t t) {{a : T}} (e : Wr (Q (D T (λ i. q i)))) → TagAt T a
shallow {{T}} Q t q {{a = a}} e = record {{ tagAt = zero }}

abbrev pub Id : (A : Type 0) → 𝕀 → Type 0
Id A i = A
abbrev pub Sq : (A : Type 0) → A → A → Type 0
Sq A a b = (i : 𝕀) → Id A i [ i = 0 ↦ a | i = 1 ↦ b ]
pub record Tag (n : ℕ) : Type 0 where
  pub tag : ℕ
abbrev pub sq : {{A : Type 0}} {{n : ℕ}} (a : A) → Sq A a a → Tag n
sq {{A}} {{n}} a s = record {{ tag = zero }}

abbrev pub W : Type 0 → Type 0
W X = X × X
abbrev pub G : Type 0 → Type 0
G X = X
abbrev pub late : {{A : Type 0}} (w : W (G A)) {{n : ℕ}} (x : A) → Tag n
late {{A}} w {{n}} x = record {{ tag = zero }}
"
    );
    let (ends, ends3, told, use_, deep, shallow, sq, late, hd, hsh, hsq, hl) = with(&src, |c| {
        (
            (hows(c, "ends"), told_by(c, "ends")),
            hows(c, "ends3"),
            decl(c, "told"),
            decl(c, "use"),
            decl(c, "deep"),
            decl(c, "shallow"),
            decl(c, "sq"),
            decl(c, "late"),
            hows(c, "deep"),
            hows(c, "shallow"),
            hows(c, "sq"),
            hows(c, "late"),
        )
    });
    let a = Some(BY_ARGUMENTS);
    assert_eq!(ends.0, [None, None, None, a, a, None, None]);
    assert!(ends.1.iter().all(Vec::is_empty));
    assert_eq!(ends3, [None, None, None, a, a, None]);
    assert_eq!(told.status, Status::Admitted, "{told:?}");
    assert_eq!(use_.status, Status::Admitted, "{use_:?}");
    // with `a` ALSO in the result (`Q a`) it is determined, by the result
    assert_eq!(deep.status, Status::Admitted, "{deep:?}");
    let by_the_result = Some(How::ByResult);
    assert_eq!(hd, vec![None, None, None, by_the_result, a, None, None]);
    // `T` implicit (by arguments, from `Q`'s type) so that `Wr (…)` is
    // opened for it and `D T (λ i. q i)` beneath is KEPT; the path is an explicit binder `q` over
    // `t`, so that application reaches `T`, `t`, `q` and not `a` — pass 1 decides
    // `a` by the result
    assert_eq!(shallow.status, Status::Admitted, "{shallow:?}");
    assert_eq!(hsh, vec![a, None, None, None, Some(How::ByResult), None]);
    // the read-back crossing an extension type's dimension binder: `Sq A a a` takes pass 1's one
    // unfolding, to `(i : 𝕀) → Id A i [..]`, and `Id A i` is kept under `i` — read back where it
    // stands it mentions `A` and `i`, not `n`, so pass 1 decides
    // (without the dimension in the read-back context this panicked)
    assert_eq!(sq.status, Status::Admitted, "{sq:?}");
    assert_eq!(hsq, vec![a, Some(How::ByResult), None, None]);
    // a result-determined implicit bound AFTER the binder whose folded application (`G A`, under
    // `W`) was kept — `A` itself by arguments from `x`, so pass 1 settles with `n` by the result
    // and the kept application is read: `n` is not in its scope, so not tested against it
    // (guards against an underflow of the level arithmetic)
    assert_eq!(late.status, Status::Admitted, "{late:?}");
    assert_eq!(hl, vec![a, None, Some(How::ByResult), None]);
}

/// What else follows from "No end is released".
///
/// Nothing counts in the arguments of a variable that is applied as a path, at whatever dimensions: its type's faces cannot be told, and one
/// may hold at the type's own dimensions, as `i = j` does in `x a i i`. No use could infer `a` there. The same at a constant end, for a head
/// that the signature binds, that an earlier argument makes known, or that the type itself binds, and in a constructor's fields.
///
/// An end that would only unblock what an implicit stands under (`h 0 + a`), or tell that its type is a record (`{x : L 0}`), is not read either.
///
/// Where the type is told otherwise, a path application computes: at a definition's head, whose declared type is closed (`lemma T a 0` is
/// `a`); at a variable of the context around the declaration, here a data type's parameter; past an eliminator, whose motive tells it.
#[test]
fn nothing_counts_in_the_arguments_of_a_variable_that_is_applied_as_a_path() {
    let pre = format!(
        "{PRE}
abbrev Path1 : (A : Type 1) → A → A → Type 1
Path1 A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
abbrev VN : ℕ → Type 0
VN n = Vec ℕ n
abbrev D : (T : Type 0) → ((i : 𝕀) → T) → T
D T q = q 0
data Q : ℕ → Type 0 where
  q : (n : ℕ) → Q n
lemma : (T : Type 0) (a : T) → Path {{0}} T a a
lemma T a = λ i. a
abbrev by_cases : (n : ℕ) → (m : ℕ) → Path {{0}} ℕ m m
by_cases zero m = λ i. m
by_cases (suc n) m = λ i. m
"
    );
    for (name, text) in [
        (
            "on the diagonal",
            "abbrev f : (x : (n : ℕ) → (i j : 𝕀) → ℕ [ i = j ↦ zero ]) {a : ℕ} (e : (i : 𝕀) → Q (x a i i)) → ℕ\nf x e = zero\n",
        ),
        (
            "under a hypothesis",
            "abbrev f : (x : (n : ℕ) → (i j : 𝕀) → ℕ [ i = j ↦ zero ]) {a : ℕ} (e : (i j : 𝕀) → [ i = j ] → Q (x a i j)) → ℕ\nf x e = zero\n",
        ),
        (
            "a face that always holds",
            "abbrev f : (x : (n : ℕ) → (i : 𝕀) → ℕ [ i = i ↦ zero ]) {a : ℕ} (e : (i : 𝕀) → Q (x a i)) → ℕ\nf x e = zero\n",
        ),
        (
            "a head that the type binds",
            "abbrev f : {a : ℕ} (e : (k : (n : ℕ) → (i j : 𝕀) → ℕ [ i = j ↦ zero ]) (i : 𝕀) → Q (k a i i)) → ℕ\nf e = zero\n",
        ),
        (
            "at an end",
            "abbrev f : (L : Path1 (ℕ → Type 0) VN VN) {a : ℕ} → L 0 a → ℕ\nf L x = zero\n",
        ),
        (
            "a known head",
            "abbrev f : (R : ((i : 𝕀) → ℕ → Type 0) → Type 0) {L : Path1 (ℕ → Type 0) VN VN} (e : R (λ i. L i)) {a : ℕ} (x : L 0 a) → ℕ\nf R e x = zero\n",
        ),
        (
            "an end that would unblock",
            "abbrev f : (h : Path {0} ℕ zero zero) {a : ℕ} (e : Q (h 0 + a)) → ℕ\nf h e = zero\n",
        ),
        (
            "an end that is a record type",
            "abbrev f : {X Y : Type 0} (L : Path1 (Type 0) (X × Y) Y) {a : L 0} (R : X → Type 0) (S : Y → Type 0) (e : R a.0) (g : S a.1) → ℕ\nf L R S e g = zero\n",
        ),
    ] {
        let open = with(&format!("{pre}{text}"), |c| left_open(c, "f"));
        assert!(open.contains("{a}"), "{name}: {open}");
    }
    // (a constructor's fields are examined in an environment of their own)
    for (name, text) in [
        (
            "a field on the diagonal",
            "data C : Type 0 where\n  c : (x : (n : ℕ) → (i j : 𝕀) → ℕ [ i = j ↦ zero ]) {a : ℕ} (e : (i j : 𝕀) → Q (x a i i) [ ]) → C\n",
        ),
        (
            "a recursive field's index",
            "data C : ℕ → Type 0 where\n  c0 : (n : ℕ) → C n\n  c : (h : (n : ℕ) → Path {0} ℕ n n) {a : ℕ} (k : (u : ℕ) → C (D ℕ (λ i. h a i))) → C zero\n",
        ),
        (
            "a recursive field's argument type",
            "data C : ℕ → Type 0 where\n  c0 : (n : ℕ) → C n\n  c : (h : (n : ℕ) → Path {0} ℕ n n) {a : ℕ} (k : (u : Q (D ℕ (λ i. h a i))) → C zero) → C zero\n",
        ),
        (
            "the target's index",
            "data C : ℕ → Type 0 where\n  c : (h : (n : ℕ) → Path {0} ℕ n n) {a : ℕ} → C (D ℕ (λ i. h a i))\n",
        ),
    ] {
        let d = with(&format!("{pre}{text}"), |c| decl(c, "C"));
        assert_eq!(d.status, Status::Admitted, "{name}: {d:?}");
    }
    for (name, text, of) in [
        (
            "a definition at the head",
            "abbrev f : (T : Type 0) (P : T → Type 0) {a : T} (e : P (lemma T a 0)) → ℕ\nf T P e = zero\n",
            "f",
        ),
        (
            "past an eliminator, at an end",
            "abbrev f : {a : ℕ} (e : (z : ℕ) → Q (by_cases z a 0)) → ℕ\nf e = zero\n",
            "f",
        ),
        (
            "past an eliminator, at a dimension of the type's",
            "abbrev f : {a : ℕ} (e : (z : ℕ) (i : 𝕀) → Q (by_cases z a i)) → ℕ\nf e = zero\n",
            "f",
        ),
        (
            "a field's end, by the type of a field that is determined",
            "data C (T : Type 0) : Type 1 where\n  c : (R : ((i : 𝕀) → T [ ]) → Type 0) (P : T → Type 0) {a : T} {h : Path {0} T a a} (e1 : R (λ i. h i)) (e2 : P (D T (λ i. h i))) → C T\n",
            "C",
        ),
        (
            "a data type's parameter at the head",
            "data C (h : (n : ℕ) → Path {0} ℕ n n) : Type 0 where\n  c : {a : ℕ} (e : Q (D ℕ (λ i. h a i))) → C h\n",
            "C",
        ),
    ] {
        let d = with(&format!("{pre}{text}"), move |c| decl(c, of));
        assert_eq!(d.status, Status::Admitted, "{name}: {d:?}");
    }
}

/// An implicit whose class the scan can no longer change is no reason to open a definition:
/// `{A}` is settled by `(a : A)` in the first scan, `{k}` stands
/// only as the scrutinee of a stuck `+` and is refused — and the tower `L12 A a` in the result
/// type, which mentions `A` alone, stays folded: beneath a closed head only its arguments'
/// variables occur, so opening it could add occurrences of `A` and nothing else. Before, the
/// unbounded pass opened all 2¹³ applications of the tower looking for `k` (73,910 elaboration
/// steps for this signature; a math library's `{β} {s} (f : α → Multiset β) → bind s f ≡ …` ran to
/// the task's 10 M limit the same way, chasing a `β` its `f` had settled); the verdict and
/// its reason are the unbounded walk's either way.
#[test]
fn a_settled_implicit_is_no_reason_to_open_a_definition() {
    let tower: String = (0..13)
        .map(|i| {
            if i == 0 {
                "abbrev L0 : (A : Type 0) → A → A\nL0 A a = a\n".to_string()
            } else {
                format!(
                    "abbrev L{i} : (A : Type 0) → A → A\nL{i} A a = L{p} A (L{p} A a)\n",
                    p = i - 1
                )
            }
        })
        .collect();
    let src = format!(
        "{PRE}{tower}abbrev sig : {{A : Type 0}} {{k : ℕ}} (a : A) → Vec A (k + zero) → Path A (L12 A a) (L12 A a)\nsig a v = λ i. L12 _ a\n"
    );
    let (d, open) = with(&src, |c| (decl(c, "sig"), left_open(c, "sig")));
    assert_eq!(open, "{k}");
    assert!(
        d.steps.elaboration < 2_000,
        "the tower over the settled `A` was opened: {} elaboration steps",
        d.steps.elaboration
    );
}

/// Texts written against four rules by which the check read the types of variables, after a change had moved a
/// path's ends there. It reads none now (the module comment of `determined.rs`, "No end is released"), and these hold it to that.
///
/// A definition stays folded: though a form that the capped search does not read (a path constructor applied) stands among its arguments
/// (`L`) or in the type of a variable among them (`R`); though the type of a variable among them names an implicit: a type that computes to
/// `ℕ` (`G`, and `G'` for an implicit), a function into one, a pair, a declared record, a path. Opened, each text doubled its steps with each
/// of the tower's 34 levels, and met the step limit.
///
/// Nothing is forced: the type of `y` in `T1` to `T4` is stuck on a dimension of the telescope, and forcing it by an evaluator that does not have
/// that dimension in scope was a panic; `C`'s takes 2²⁶ steps to force.
///
/// An implicit that only a release would determine is refused, promptly: it stands in the type of `x` under a head that is not yet known when that
/// type is scanned (`Z3`), or under a face about a dimension of the signature (`Z9`), and a closure applies `x` as a path,
/// or takes it out of a subtype, further on.
#[test]
fn a_definition_is_not_opened_for_what_a_variables_type_names() {
    let pre = format!(
        "{PRE}data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
data P : ℕ → Type 0 where
  p : (n : ℕ) → P n
data Q : ℕ → Type 0 where
  q : (n : ℕ) → Q n
data Wn : ℕ → Type 0 where
  wn : (n : ℕ) → Wn n
data W : (ℕ → ℕ) → Type 0 where
  w : (m : ℕ → ℕ) → W m
data R : S¹ → Type 0 where
  r : (s : S¹) → R s
record Rc (n : ℕ) : Type 0 where
  rr : ℕ
abbrev G : ℕ → Type 0
G n = ℕ
abbrev K : ℕ → ℕ
K n = zero
abbrev D : {{X : Type 0}} → X → ℕ → Type 0
D x a = ℕ
"
    );
    // `D1 : ty → ℕ → Type 0`, 34 definitions deep, each twice the next
    let tower = |ty: &str| {
        let depth = 34;
        let mut tower = format!("abbrev D{depth} : {ty} → ℕ → Type 0\nD{depth} x a = ℕ\n");
        for k in (1..depth).rev() {
            let next = k + 1;
            tower.push_str(&format!(
                "abbrev D{k} : {ty} → ℕ → Type 0\nD{k} x a = D{next} x a × D{next} x (suc a)\n"
            ));
        }
        tower
    };
    let over = |ty: &str, binder: &str| {
        format!(
            "{}abbrev f : {{a b : ℕ}} → {binder} → P a → D1 x a → Q b\nf {{a}} {{b}} x y t = q b\n",
            tower(ty)
        )
    };
    let numeral = |n: usize| format!("{}zero{}", "suc (".repeat(n), ")".repeat(n));
    let folded: Vec<(&str, String)> = vec![
        ("L", format!("{}abbrev f : {{a b : ℕ}} → (i : 𝕀) → P a → D1 (loop i) a → Q b\nf {{a}} {{b}} i x t = q b\n", tower("S¹"))),
        ("R", format!("abbrev Tree : ℕ → (i : 𝕀) → R (loop i) → ℕ → Type 0
Tree zero i y a = ℕ
Tree (suc n) i y a = Tree n i y a × Tree n i y (suc a)
abbrev f : {{a b : ℕ}} → (i : 𝕀) → (y : R (loop i)) → P a → Tree ({}) i y a → Q b
f {{a}} {{b}} i y x t = q b
", numeral(40))),
        ("G", over("ℕ", "(x : G b)")),
        ("G'", format!("{}abbrev f : {{a b : ℕ}} {{x : G b}} (v : Wn x) → P a → D1 x a → Q b\nf {{a}} {{b}} {{x}} v y t = q b\n", tower("ℕ"))),
        ("a function", over("(ℕ → ℕ)", "(x : ℕ → G b)")),
        ("a pair", over("(ℕ × ℕ)", "(x : ℕ × G b)")),
        ("a record", over("Rc zero", "(x : Rc (K b))")),
        ("a path", over("Path {0} ℕ zero zero", "(x : Path {0} ℕ (K b) (K b))")),
        ("T1", "abbrev f : {a b : ℕ} → (A : Path {1} (Type 0) ℕ ℕ) → (i : 𝕀) → (y : A i) → P a → D y a → Q b\nf {a} {b} A i y t u = q b\n".into()),
        ("T2", "abbrev T : ℕ → Type 0
T zero = ℕ
T (suc n) = ℕ
abbrev D2 : (n : ℕ) → T n → ℕ → Type 0
D2 n x a = ℕ
abbrev f : {a b : ℕ} → (h : Path {0} ℕ zero zero) → (i : 𝕀) → (y : T (h i)) → P a → D2 (h i) y a → Q b
f {a} {b} h i y t u = q b
".into()),
        ("T4", "abbrev f : {a b : ℕ} → P a → ((A : Path {1} (Type 0) ℕ ℕ) (i : 𝕀) (y : A i) → D y a) → Q b\nf {a} {b} t u = q b\n".into()),
        ("C", format!("abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))
abbrev pw : ℕ → ℕ
pw zero = suc zero
pw (suc n) = dbl (pw n)
abbrev H : ℕ → Type 0
H zero = ℕ
H (suc n) = H n
abbrev f : {{a b : ℕ}} → P a → ((x : H (pw ({}))) → D x a) → Q b
f {{a}} {{b}} t u = q b
", numeral(26))),
    ];
    for (name, text) in folded {
        let f = with(&format!("{pre}{text}"), |c| decl(c, "f"));
        assert_eq!(f.status, Status::Admitted, "{name}: {f:?}");
        let steps = f.steps.elaboration;
        assert!(steps < 10_000, "{name}: {steps} elaboration steps");
    }
    let refused = [
        ("Z3", "abbrev D3 : ℕ → (T : Type 0) → ((i : 𝕀) → T) → T
D3 c T l = l 0
abbrev f : {c : ℕ} {m : ℕ → ℕ} {a : ℕ} (x : Path {0} ℕ (m a) (m a)) (u : W m) (v : P c) (R' : ℕ → Type 0) (e : R' (D3 c ℕ (λ i. x i))) → ℕ
f x u v R' e = zero
"),
        ("Z9", "abbrev D4 : ℕ → (T : Type 0) → (i : 𝕀) → ((k : 𝕀) → T) → T
D4 c T i l = l i
abbrev f : {c a : ℕ} (i : 𝕀) (x : (j : 𝕀) → (ℕ [ j = i ↦ a ])) (v : P c) (R' : ℕ → Type 0) (e : R' (D4 c ℕ i (λ k. x k))) → ℕ
f i x v R' e = zero
"),
    ];
    for (name, text) in refused {
        let (open, steps) = with(&format!("{pre}{text}"), |c| {
            (left_open(c, "f"), decl(c, "f").steps.elaboration)
        });
        assert!(open.contains("{a}"), "{name}: {open}");
        assert!(steps < 5_000, "{name}: {steps} elaboration steps");
    }
}

/// (1) `Reach` meets one term at one depth under
/// environments of different lengths — a λ's body as the closure, and as the `Ext` node its
/// instance became — and must read the instance's extra entry: `sigA` admitted with `{m}` by arguments as the unbounded walk has
/// it, in either order of meeting (`sigC`). (2) Nothing counts under a hypothesis that can never hold: beneath a face (`sigA2`),
/// where it stands (`q4`), or in one branch only (`q5`).
#[test]
fn what_can_add_nothing_is_judged_by_reach() {
    let src = format!(
        "{PRE}
abbrev G1 : (ℕ → Type 0) → ℕ → Type 0
G1 P y = ℕ
abbrev G2 : Type 0 → ℕ → Type 0
G2 T y = ℕ
abbrev G3 : Type 0 → ℕ → Type 0
G3 T y = T
abbrev G4 : (ℕ → Type 0) → Type 0 → ℕ → Type 0
G4 P T y = ℕ
abbrev sigA : {{k m : ℕ}} (v : Vec ℕ k) (t : let P : ℕ → Type 0 = λ x. (i : 𝕀) → ℕ [ i = 0 ↦ x | i = 1 ↦ x ] in let E : Type 0 = P m in G1 P k × G2 E k × G3 E k) → ℕ
sigA v t = zero
abbrev sigC : {{k m : ℕ}} (v : Vec ℕ k) (t : let P : ℕ → Type 0 = λ x. (i : 𝕀) → ℕ [ i = 0 ↦ x | i = 1 ↦ x ] in let E : Type 0 = P k in G2 E k × G4 P E k × Vec ℕ m) → ℕ
sigC v t = zero
abbrev G : ((i : 𝕀) → ℕ) → ℕ
G q = q 0
abbrev D2 : Type 0 → (((i : 𝕀) → ℕ) → Type 0) → Type 0
D2 X F = X
abbrev D3 : (((i : 𝕀) → ℕ) → Type 0) → Type 0 → Type 0
D3 F X = X
abbrev bug : (R : ((i : 𝕀) → ℕ) → Type 0) (Q : Type 0 → Type 0) {{a : ℕ}} {{h : Path {{0}} ℕ a a}} (e1 : R (λ i. h i)) (e2 : let F : ((i : 𝕀) → ℕ) → Type 0 = λ p. (j : 𝕀) → ℕ [ j = 0 ↦ G p | j = 1 ↦ zero ] in Q (D2 (F (λ i. h i)) F)) → ℕ
bug R Q e1 e2 = zero
abbrev bug2 : (R : ((i : 𝕀) → ℕ) → Type 0) (Q : Type 0 → Type 0) {{a : ℕ}} {{h : Path {{0}} ℕ a a}} (e1 : R (λ i. h i)) (e2 : let F : ((i : 𝕀) → ℕ) → Type 0 = λ p. (j : 𝕀) → ℕ [ j = 0 ↦ G p | j = 1 ↦ zero ] in Q (D3 F (F (λ i. h i)))) → ℕ
bug2 R Q e1 e2 = zero
abbrev DQ : (i : 𝕀) (Q : ([ i = 1 ] → ℕ) → Type 0) (n : ℕ) → Type 0
DQ i Q n = Q n
abbrev sigA2 : {{k m : ℕ}} (i : 𝕀) (Q : ([ i = 1 ] → ℕ) → Type 0) (P : ℕ → Type 0) (x : [ i = 0 ] → DQ i Q k → P k) (y : Vec ℕ m) → ℕ
sigA2 i Q P x y = zero
abbrev q4 : {{n : ℕ}} (i : 𝕀) → ((p : [ i = 0 ∧ i = 1 ] → Vec ℕ n) → ℕ) → ℕ
q4 i g = zero
abbrev q5 : {{n : ℕ}} (i : 𝕀) → [ (i = 0) ∨ (i = 1) ] → ([ i = 1 ] → Vec ℕ n) → ℕ
q5 i u = zero
"
    );
    let (sig_a, sig_c, bug, bug2, sig_a2, q4, q5, ha) = with(&src, |c| {
        (
            decl(c, "sigA"),
            decl(c, "sigC"),
            decl(c, "bug"),
            decl(c, "bug2"),
            decl(c, "sigA2"),
            decl(c, "q4"),
            decl(c, "q5"),
            hows(c, "sigA"),
        )
    });
    let a = Some(BY_ARGUMENTS);
    assert_eq!(sig_a.status, Status::Admitted, "{sig_a:?}");
    assert_eq!(ha, vec![a, a, None, None]);
    assert_eq!(sig_c.status, Status::Admitted, "{sig_c:?}");
    // (no end is released, and the declared type of `h` determines `a`)
    for d in [&bug, &bug2] {
        assert_eq!(d.status, Status::Admitted, "{d:?}");
    }
    assert_eq!(sig_a2.status, Status::Admitted, "{sig_a2:?}");
    // text under a hypothesis dead where it stands is not elaborated, so an implicit that is named
    // there alone occurs nowhere; the note on the text says why
    assert_eq!(q4.status, Status::Admitted, "{q4:?}");
    assert!(
        matches!(&q4.notes[..], [(_, n)] if n.contains("can never hold here (it reads `i = 0 ∧ i = 1`), so it is not checked or used")),
        "{:?}",
        q4.notes
    );
    // a hypothesis dead in one branch of an enclosing one
    assert_eq!(q5.status, Status::Admitted, "{q5:?}");
}

/// Beneath a hypothesis that can never hold where it stands, nothing is evaluated:
/// the elaborator checked that text under the hypothesis, so it may hold a split only the
/// hypothesis makes exhaustive — `c4`'s `[ ]`, at `[0 = 1] → [ ]` a λ* over the EMPTY
/// system — and instantiating it under a theory refuting the hypothesis broke the kernel's
/// invariant for splits (the walk panicked on this four-line file). `c5`'s dead text is not
/// elaborated, so its `n` occurs nowhere; `c4`'s `F` is refused for standing applied to that λ*, not
/// to a variable; `d4`, with an explicit head there, is admitted (`n` by arguments) — the panic hid an
/// admission.
#[test]
fn nothing_beneath_a_dead_hypothesis_is_evaluated() {
    let src = format!(
        "{PRE}
abbrev c4 : {{F : ([ 0 = 1 ] → [ ]) → Type 0}} → ((u : [ 0 = 1 ] → [ ]) → F ([ ])) → ℕ
c4 g = zero
abbrev c5 : {{n : ℕ}} → ((u : [ 0 = 1 ] → Vec ℕ n) → ℕ) → ℕ
c5 g = zero
abbrev d4 : {{n : ℕ}} (F : ([ 0 = 1 ] → [ ]) → ℕ → Type 0) → ((u : [ 0 = 1 ] → [ ]) → F ([ ]) n) → ℕ
d4 F g = zero
"
    );
    let (c4, c5, d4, hd4) = with(&src, |c| {
        (decl(c, "c4"), decl(c, "c5"), decl(c, "d4"), hows(c, "d4"))
    });
    assert_eq!(c4.status, Status::Admitted, "{c4:?}");
    assert_eq!(c5.status, Status::Admitted, "{c5:?}");
    // the one shape where the panic hid an ADMISSION: an explicit head applied past the dead λ*
    assert_eq!(d4.status, Status::Admitted, "{d4:?}");
    assert_eq!(hd4, vec![Some(BY_ARGUMENTS), None, None]);
}

/// A probe does not count the motive of an empty type's eliminator beneath a function by cases: `Bg`, which takes 8⁸ steps, stays folded.
#[test]
fn a_probe_passes_over_an_empty_eliminator_beneath_a_function_by_cases() {
    let src = format!(
        "{PRE}
data Empty : Type 0 where

data Wr (A : Type 0) : Type 0 where
  wr : Wr A

abbrev KT : Type 0 → ℕ → Type 0
KT A n = A

abbrev mul : ℕ → ℕ → ℕ
mul zero m = zero
mul (suc n) m = m + mul n m

abbrev n8 : ℕ
n8 = suc (suc (suc (suc (suc (suc (suc (suc zero)))))))

abbrev Loop : ℕ → Type 0
Loop zero = ℕ
Loop (suc n) = Loop n

abbrev Bg : ℕ → Type 0
Bg a = Loop (mul (mul (mul n8 n8) (mul n8 n8)) (mul (mul n8 n8) (mul n8 n8)))

axiom f : {{x : ℕ}} (e : Empty) → Wr (Bg (elim (let w : KT ℕ x = elim e [ ] in w) [ zero ↦ zero | suc _ ↦ zero ])) → Vec ℕ x → ℕ
"
    );
    let f = with(&src, |c| decl(c, "f"));
    assert_eq!(f.status, Status::Axiom, "{f:?}");
    assert!(f.steps.elaboration < 5_000, "{f:?}");
}

/// The step limit stops the examination of a signature: `G A` unfolds `pick` 2³⁰ times before `A` shows. The refusal says so, and its advice serves.
#[test]
fn a_step_limit_stops_the_examination_of_a_signature() {
    let src = format!(
        "{PRE}
abbrev pow : ℕ → ℕ
pow zero = suc zero
pow (suc n) = pow n + pow n

abbrev pick : ℕ → Type 0 → Type 0
pick zero A = A
pick (suc n) A = pick n A

abbrev G : Type 0 → Type 0
G A = pick (pow 30) A

abbrev one : {{A : Type 0}} (g : G A) → ℕ
one g = zero

abbrev two : {{A B : Type 0}} (g : G A) → B → ℕ
two g b = zero

abbrev advised : (A : Type 0) (g : G A) → ℕ
advised A g = zero

abbrev later : {{A : Type 0}} → A → Id ℕ (pow 30) zero
later a = refl
"
    );
    antt_terms::with_large_stack(move |stack| {
        let limits = antt_terms::store::Limits::on(stack).with_max_steps(100_000);
        let c = crate::session::check_file_with(&src, crate::session::CheckOptions::under(limits));
        let said = decl(&c, "one").errors[0].message.finding();
        assert!(
            said.starts_with("in its elaboration") && said.contains("stopped at the step limit"),
            "{said}"
        );
        for it in [
            "while deciding whether the implicit argument `{A}` of `one` is determined by its signature",
            "Make it explicit, `(A : …)`, and write it at each use",
        ] {
            assert!(said.contains(it), "{said}");
        }
        let said = decl(&c, "two").errors[0].message.finding();
        assert!(
            said.contains("arguments `{A}` and `{B}` of `two` are determined"),
            "{said}"
        );
        assert_eq!(decl(&c, "advised").status, Status::Admitted);
        let said = decl(&c, "later").errors[0].message.finding();
        assert!(!said.contains("determined by its signature"), "{said}");
    });
}

/// Past the last implicit binder no type is forced once every implicit is determined by arguments.
/// `Runs A` is two Πs and then a type that takes thousands of steps to reach
/// its head, like a statement that a program runs.
#[test]
fn a_type_that_can_decide_nothing_is_not_forced() {
    let src = format!(
        "{PRE}
abbrev times : ℕ → ℕ → ℕ
times zero n = zero
times (suc m) n = n + times m n

abbrev pick : ℕ → Type 0 → Type 0
pick zero A = A
pick (suc n) A = pick n A

abbrev six : ℕ
six = suc (suc (suc (suc (suc (suc zero)))))

abbrev Runs : Type 0 → Type 0
Runs A = (g : ℕ) → (fit : ℕ) → pick (times six (times six six)) A

abbrev top : {{M : Type 0}} (x : M) → Runs M → Runs M
top x r = r

mod _ {{M : Type 0}} (x : M) where
  abbrev inside : Runs M → Runs M
  inside r = r

mod _ (M : Type 0) (x : M) where
  abbrev written : Runs M → Runs M
  written r = r

abbrev Back : Type 0 → Type 0
Back A = pick (times six (times six six)) (A → A)

abbrev paid : {{M : Type 0}} → Back M
paid = λ m. m
"
    );
    let signature = |d: &DeclReport| d.steps.phases.0[0];
    let (cheap, paid, hs) = with(&src, |c| {
        (
            [decl(c, "top"), decl(c, "inside"), decl(c, "written")],
            decl(c, "paid"),
            (hows(c, "top"), hows(c, "inside"), hows(c, "written")),
        )
    });
    let a = Some(BY_ARGUMENTS);
    assert_eq!(hs.0, vec![a, None, None]);
    assert_eq!(hs.1, vec![a, None, None]);
    assert!(hs.2.iter().all(Option::is_none), "{:?}", hs.2);
    // (the control: `M` stands only under `pick`, so this signature pays for the head)
    for d in &cheap {
        assert_eq!(d.status, Status::Admitted, "{d:?}");
        assert!(
            3 * signature(d) < signature(&paid),
            "{}: {:?}, {:?}",
            d.name,
            d.steps,
            paid.steps
        );
    }
}

/// Two passes can end a path at different binders. The first does not find `A` two definitions
/// deep and walks both branches of the hypothesis to the end; the second finds it in `x`'s type,
/// stops at `y` in the first branch, and must still meet the second branch's own binders.
#[test]
fn passes_that_end_a_branch_at_different_binders_replay_the_same_telescope() {
    let (d, h) = with(
        &format!(
            "{PRE}
abbrev Wrap : Type 0 → Type 0
Wrap X = (x : X) × ℕ

abbrev split : {{A : Type 0}} (i : 𝕀) → [ (i = 0) ∨ (i = 1) ] → (x : Wrap (Wrap A)) → (y : ℕ) → (z : Vec ℕ y) → ℕ
split i = [ i = 0 ↦ λ x y z. y | i = 1 ↦ λ x y z. y ]
"
        ),
        |c| (decl(c, "split"), hows(c, "split")),
    );
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    assert_eq!(h[0], Some(BY_ARGUMENTS));
}

/// by which explicit positions each telescope position of the admitted global `n` is told exactly
fn told_by(c: &Checked, n: &str) -> Vec<Vec<usize>> {
    let mut rows = c.table.rows().map(|(_, g)| g);
    let row = (rows.find(|g| g.name == n)).unwrap_or_else(|| panic!("no global {n}"));
    let of = |(k, how): (usize, &Option<How>)| {
        let told = crate::elab::determined::told_by(*how);
        Vec::from_iter((1..=64).filter(|it| told.is_by(*it)).map(|it| k + it))
    };
    row.determined.iter().enumerate().map(of).collect()
}

/// A part whose type depends on an earlier part is compared only once those types are equal, so it tells nothing that the earlier part mentions.
#[test]
fn what_stands_behind_a_part_that_mentions_it_is_not_recorded() {
    let src = format!(
        "{PRE}
data Tg (n : ℕ) : Type 0 where

data Sig (A : Type 0) (B : A → Type 0) : Type 0 where

data Both (A B : Type 0) : Type 0 where

record Cl (A : Type 0) : Type 0 where
  size : ℕ

abbrev El : ℕ → Type 0
El zero = ℕ
El (suc n) = ℕ × ℕ

data On {{A : Type 0}} (a : A) : Type 0 where

abbrev behind : {{n : ℕ}} → Sig (El n) (λ _. Tg n) → ℕ
behind x = zero

abbrev beside : {{n : ℕ}} → Both (El n) (Tg n) → ℕ
beside x = zero

abbrev again : {{n : ℕ}} → Both (Sig (El n) (λ _. Tg n)) (Tg n) → ℕ
again x = zero

abbrev function : {{n : ℕ}} → ((x : El n) → On x × Tg n) → ℕ
function x = zero

abbrev ends : {{n : ℕ}} → Path (El n → ℕ) (λ _. n) (λ _. n) → ℕ
ends x = zero

abbrev looked-up : {{A : Type 0}} ⦃o : Cl A⦄ → Sig (El o.size) (λ _. Both A A) → ℕ
looked-up x = zero
"
    );
    let names = ["behind", "beside", "again", "function", "ends", "looked-up"];
    let told = with(&src, move |c| names.map(|n| told_by(c, n).swap_remove(0)));
    assert_eq!(told, [vec![], vec![1], vec![1], vec![], vec![], vec![]]);
}

/// What the check records beside its verdict: the explicit positions whose types determine an implicit
/// EXACTLY. Each signature below is admitted, each of its implicits determined by arguments; what differs is whether two uses
/// with one argument at the determining position can differ in the implicit.
#[test]
fn the_positions_that_determine_an_implicit_exactly_are_recorded() {
    let src = format!(
        "{PRE}
data List (A : Type 0) : Type 0 where
  [] : List A

data Tg (n : ℕ) : Type 0 where
  tg : Tg n

record ⊤ : Type 0 where

data Q : ⊤ → Type 0 where
  q : (u : ⊤) → Q u

record Pt : Type 1 where
  car : Type 0
  pnt : car

data TR (R : Pt) : Type 0 where
  tr : TR R

abbrev K : Type 0 → Type 0
K A = ℕ

Sealed : Type 0 → Type 0
Sealed A = ℕ

abbrev half : ℕ → ℕ
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)

abbrev bare : {{A : Type 0}} → A → A → A
bare x y = x

abbrev under-formers : {{A : Type 0}} {{n : ℕ}} → ℕ → Vec A (suc n) → ℕ
under-formers k v = k

abbrev through-an-alias : {{A : Type 0}} {{a b : A}} → Path A a b → ℕ
through-an-alias p = zero

abbrev a-pattern : {{F : ℕ → Type 0}} → ((n : ℕ) → F n) → ℕ
a-pattern f = zero

abbrev supplied-head : (P : ℕ → Type 0) {{a : ℕ}} (x : P a) → ℕ
supplied-head P x = zero

abbrev supplied-then-exact : (P : ℕ → Type 0) {{a : ℕ}} (x : P a) (y : Tg a) → ℕ
supplied-then-exact P x y = zero

abbrev inner-head : {{a : ℕ}} (x : (P : ℕ → ⊤) → Q (P a)) → ℕ
inner-head x = zero

abbrev collapsing-alias : {{A : Type 0}} (x : K A) (y : List A) → ℕ
collapsing-alias x y = zero

abbrev sealed-head : {{A : Type 0}} (x : Sealed A) (y : List A) → ℕ
sealed-head x y = zero

abbrev by_cases : {{n : ℕ}} (x : Vec ℕ (half n)) (y : Tg n) → ℕ
by_cases x y = zero

abbrev projected : {{R : Pt}} (x : R.car) (y : TR R) → ℕ
projected x y = zero

abbrev by-its-fields : {{p : ℕ × ℕ}} (x : Tg p.0) (y : Tg p.1) → ℕ
by-its-fields x y = zero

abbrev by-the-result : {{A : Type 0}} → ℕ → List A
by-the-result n = []

mod _ {{n : ℕ}} (x : Tg n) where
  abbrev in-a-block : {{m : ℕ}} → Tg m → ℕ
  in-a-block y = zero

abbrev KN : ℕ → Type 0
KN n = ℕ

mod _ {{n : ℕ}} (x : KN n) where
  abbrev in-a-collapsing-block : Tg n → ℕ
  in-a-collapsing-block y = zero

abbrev an-end : {{a : ℕ}} (p : (i : 𝕀) → ℕ [ i = 0 ↦ half a ]) (y : Tg a) → ℕ
an-end p y = zero

abbrev Ap : (ℕ → Type 0) → ℕ → Type 0
Ap F n = F n

abbrev under-a-constant-λ : {{a : ℕ}} (x : Ap (λ _. ℕ) a) (y : Tg a) → ℕ
under-a-constant-λ x y = zero

abbrev two-implicits : {{a b : ℕ}} (x : Ap (λ _. ℕ) b) (y : Tg a) (z : Tg b) → ℕ
two-implicits x y z = zero

abbrev split-alike : {{a : ℕ}} (i : 𝕀) → [ (i = 0) ∨ (i = 1) ] → (y : Tg a) → ℕ
split-alike i = [ i = 0 ↦ λ y. zero | i = 1 ↦ λ y. zero ]

abbrev split-apart : {{a : ℕ}} (i : 𝕀) → [ (i = 0) ∨ (i = 1) ] → (x : [ i = 0 ] → Tg a) → (y : Tg a) → ℕ
split-apart i = [ i = 0 ↦ λ x y. zero | i = 1 ↦ λ x y. zero ]

mutual
  data EvenT : Type 0 where
    ez : EvenT
    es : OddT → EvenT
  data OddT : Type 0 where
    os : EvenT → OddT

abbrev mutual
  on-even : {{A : Type 0}} → EvenT → List A → ℕ
  on-even ez l = zero
  on-even (es o) l = on-odd l o
  on-odd : {{A : Type 0}} → List A → OddT → ℕ
  on-odd l (os e) = on-even e l

record Holds : Type 1 where
  field-with-an-implicit : {{A : Type 0}} → A → A

data Boxed {{A : Type 0}} (x : A) : Type 0 where
  boxed : Boxed x

data Fam (A : Type 0) (B : A → Type 0) : Type 0 where
  at : {{a : A}} → B a → Boxed a → Fam A B
  again : A → Fam A B → Fam A B
"
    );
    with(&src, |c| {
        assert!(c.decls.iter().all(|d| d.status == Status::Admitted));
        let rows: [(&str, &[&[usize]]); 24] = [
            // the implicit itself is the type: told by each argument that has it
            ("bare", &[&[1, 2], &[], &[]]),
            // under a data type and a constructor
            ("under-formers", &[&[3], &[3], &[], &[]]),
            // an alias counts through its body: a path type's family and its two ends
            ("through-an-alias", &[&[3], &[3], &[3], &[]]),
            // applied to a variable that the type binds: a Miller pattern, whole
            ("a-pattern", &[&[1], &[]]),
            // `P := λ _. ℕ` forgets `a`
            ("supplied-head", &[&[], &[], &[]]),
            ("supplied-then-exact", &[&[], &[3], &[], &[]]),
            // `P a : ⊤`: conversion at a type with one element reads neither side
            ("inner-head", &[&[], &[]]),
            // `K A` is `ℕ`: no occurrence there; `List A` tells
            ("collapsing-alias", &[&[2], &[], &[]]),
            // a definition that does not unfold here may drop its argument where it does
            ("sealed-head", &[&[2], &[], &[]]),
            ("by_cases", &[&[2], &[], &[]]),
            ("projected", &[&[2], &[], &[]]),
            // determined, but by two positions together
            ("by-its-fields", &[&[], &[], &[]]),
            ("by-the-result", &[&[], &[]]),
            // positions count the block's parameters first, as the row's telescope does
            ("in-a-block", &[&[1], &[], &[3], &[]]),
            // the block's `x : KN n` is `ℕ`: the member's own argument tells the block's parameter
            ("in-a-collapsing-block", &[&[2], &[], &[]]),
            // a path's end under a function by cases
            ("an-end", &[&[2], &[], &[]]),
            // `Ap (λ _. ℕ) a` computes to `ℕ`
            ("under-a-constant-λ", &[&[2], &[], &[]]),
            ("two-implicits", &[&[3], &[4], &[], &[], &[]]),
            // a `[φ]` splits the rest of the telescope into two paths, which agree
            ("split-alike", &[&[3], &[], &[], &[]]),
            // on the path `i = 0` the hypothesis of `x` holds and `x` tells; on the path `i = 1` it never does; `y` tells on both
            ("split-apart", &[&[4], &[], &[], &[], &[]]),
            // the members of a `mutual` block
            ("on-even", &[&[2], &[], &[]]),
            ("on-odd", &[&[1], &[], &[]]),
            // a type former's parameter, and a field's own implicit argument behind the record
            ("Boxed", &[&[1], &[]]),
            ("Holds.field-with-an-implicit", &[&[], &[2], &[]]),
        ];
        for (name, told) in rows {
            let got = told_by(c, name);
            assert_eq!(got, told, "{name}");
            // (said only of what is determined by arguments)
            for (how, told) in hows(c, name).iter().zip(&got) {
                assert!(told.is_empty() || *how == Some(BY_ARGUMENTS), "{name}");
            }
        }
        // A constructor's row has its fields and then its type's parameters, which stand before the fields.
        let bits = |name: &str| {
            let mut rows = c.table.rows().map(|(_, g)| g);
            let how = &rows.find(|g| g.name == name).expect("a row").determined;
            Vec::from_iter((how.iter()).map(|it| crate::elab::determined::told_by(*it).bits()))
        };
        assert_eq!(bits("cons"), [0b10, 0, 0, 0b110]);
        assert_eq!(bits("at"), [0b10, 0, 0, 0b1000]);
        assert_eq!(bits("again"), [0, 0, 0b110, 0b10]);
        assert!(bits("boxed").is_empty());
    });
}

/// Two records for the tests that follow.
const CATS: &str = "\
record Cat : Type 1 where
  Ob : Type 0
  Hom : Ob → Ob → Type 0
  id : {X : Ob} → Hom X X

record Fun (C D : Cat) : Type 0 where
  obj : C.Ob → D.Ob
  map : {X Y : C.Ob} → C.Hom X Y → D.Hom (obj X) (obj Y)
";

/// A use reads its arguments from left to right, so an implicit that an EARLIER explicit argument's type determines
/// is solved before a later argument's type is met. As a head it then counts as an explicit binder does: in `map'`, `F` gives
/// `C`, and `X` and `Y` are read off `C.Hom X Y`. Each use below is at variables and leaves nothing unsolved.
#[test]
fn an_implicit_that_an_earlier_argument_determines_is_a_known_head() {
    let src = format!(
        "{PRE}{CATS}
abbrev map' : {{C D : Cat}} (F : Fun C D) {{X Y : C.Ob}} → C.Hom X Y → D.Hom (F.obj X) (F.obj Y)
map' F h = F.map h

abbrev use-map' : {{C : Cat}} (F : Fun C C) (x y : C.Ob) → C.Hom x y → C.Hom (F.obj (F.obj x)) (F.obj (F.obj y))
use-map' F x y h = map' F (map' F h)

mod _ {{C D : Cat}} (F : Fun C D) where
  abbrev in-a-block : {{X Y : C.Ob}} → C.Hom X Y → D.Hom (F.obj X) (F.obj Y)
  in-a-block h = F.map h

abbrev use-in-a-block : {{C : Cat}} (F : Fun C C) (x y : C.Ob) → C.Hom x y → C.Hom (F.obj x) (F.obj y)
use-in-a-block F x y h = in-a-block F h

abbrev in-the-result : {{C : Cat}} (F : Fun C C) {{X : C.Ob}} → C.Hom X X
in-the-result {{C = C}} F = C.id

abbrev use-in-the-result : {{C : Cat}} (F : Fun C C) (x : C.Ob) → C.Hom x x
use-in-the-result F x = in-the-result F

abbrev a-family : {{A : Type 0}} {{B : A → Type 0}} (s : (a : A) → B a) {{a : A}} → B a → B a
a-family s x = x

abbrev use-a-family : {{A : Type 0}} (B : A → Type 0) (s : (a : A) → B a) (a : A) → B a → B a
use-a-family B s a x = a-family s x

data Arrow : Type 1 where
  arrow : {{C D : Cat}} (F : Fun C D) {{X Y : C.Ob}} → C.Hom X Y → Arrow

abbrev use-arrow : {{C : Cat}} (F : Fun C C) (x : C.Ob) → C.Hom x x → Arrow
use-arrow F x h = arrow F h

data Tr : Cat → Type 1 where
  leaf : (C : Cat) → Tr C
  node : {{C : Cat}} (t : Tr C) {{X : C.Ob}} → C.Hom X X → Tr C

abbrev use-node : {{C : Cat}} (t : Tr C) (x : C.Ob) → C.Hom x x → Tr C
use-node t x h = node t h

record Acts : Type 1 where
  act : {{C : Cat}} (F : Fun C C) {{X : C.Ob}} → C.Hom X X → ℕ

abbrev use-act : (r : Acts) {{C : Cat}} (F : Fun C C) (x : C.Ob) → C.Hom x x → ℕ
use-act r F x h = r.act F h

data Loop {{C : Cat}} (F : Fun C C) {{X : C.Ob}} (h : C.Hom X X) : Type 0 where
  loop : Loop F h

abbrev use-Loop : {{C : Cat}} (F : Fun C C) (x : C.Ob) (h : C.Hom x x) → Loop F h
use-Loop F x h = loop
"
    );
    with(&src, |c| {
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{d:?}");
        }
        let a = Some(BY_ARGUMENTS);
        assert_eq!(hows(c, "map'"), [a, a, None, a, a, None]);
        assert_eq!(hows(c, "in-a-block"), [a, a, None, a, a, None]);
        assert_eq!(hows(c, "in-the-result"), [a, None, Some(How::ByResult)]);
        assert_eq!(hows(c, "a-family"), [a, a, None, a, None]);
        assert_eq!(hows(c, "Loop"), [a, None, a, None]);
        // (what stands in a known head's spine is not told EXACTLY, as in an explicit binder's: a use's `C` can
        // forget it)
        let told: [&[usize]; 6] = [&[2], &[2], &[], &[], &[], &[]];
        assert_eq!(told_by(c, "map'"), told);
    });
}

/// What the left-to-right clause leaves refused. The other implicit is determined only by a LATER argument, or by the SAME one (the grain is
/// the binder, not the order in which the unifier visits a type's parts; a constructor's target indices are one such place),
/// or by the result type.
#[test]
fn an_implicit_that_no_earlier_argument_determines_still_hides_what_stands_under_it() {
    for (name, told, text) in [
        (
            "later",
            "{X} {Y}",
            "abbrev later : {C D : Cat} {X Y : C.Ob} → C.Hom X Y → Fun C D → ℕ\nlater h F = zero\n",
        ),
        (
            "same",
            "{X} {Y}",
            "abbrev same : {C D : Cat} {X Y : C.Ob} → Fun C D × C.Hom X Y → ℕ\nsame p = zero\n",
        ),
        (
            "result",
            "{X}",
            "abbrev result : {C : Cat} {X : C.Ob} → C.Hom X X → Fun C C\nresult {C = C} h = record { obj = λ x. x ; map = λ f. f }\n",
        ),
    ] {
        undetermined(&format!("{PRE}{CATS}\n{text}"), name, told);
    }
    // (as built: one of record type that earlier arguments determine only field by field is not known; it is itself accepted)
    undetermined(
        &format!(
            "{PRE}
record Fam : Type 1 where
  Ix : Type 0
  El : Ix → Type 0

abbrev by-fields : {{F : Fam}} (i : F.Ix) (g : (j : F.Ix) → F.El j) {{k : F.Ix}} (x : F.El k) → ℕ
by-fields i g x = zero
"
        ),
        "by-fields",
        "{k}",
    );
    // (what one branch of a `[φ]` determines is not known in the next. On the path `i = here` the hypothesis of `h` never holds, `F`
    // gives `C`, and `h2` is read after it. On the path `i = there` `h` is read first, before `F`, and `h2` never holds. Both ways
    // round, since the branch that is walked first is the one whose finds could be left behind)
    for (here, there) in [(0, 1), (1, 0)] {
        let split = format!(
            "{PRE}{CATS}
abbrev split : {{C : Cat}} {{X : C.Ob}} (i : 𝕀) → [ (i = 0) ∨ (i = 1) ] → (h : [ i = {there} ] → C.Hom X X) → (F : Fun C C) → (h2 : [ i = {here} ] → C.Hom X X) → ℕ
split i = [ i = 0 ↦ λ h F h2. zero | i = 1 ↦ λ h F h2. zero ]
"
        );
        undetermined(&split, "split", "{X}");
    }
}

/// A known head is held to what an explicit binder is held to (`Walk::supplied`): nothing counts once a function by cases takes
/// it apart, nor in its arguments where it is applied as a path at a dimension that the signature binds; and another implicit
/// applied to it is no pattern, since a use may have any term there.
#[test]
fn a_known_head_keeps_the_side_conditions_of_an_explicit_binder() {
    undetermined(
        &format!(
            "{PRE}\nabbrev f : {{n : ℕ}} (v : Vec ℕ n) {{m : ℕ}} → Vec ℕ (n + m) → ℕ\nf v w = zero\n"
        ),
        "f",
        "{m}",
    );
    undetermined(
        &format!(
            "{PRE}
abbrev Path1 : (A : Type 1) → A → A → Type 1
Path1 A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev K : ℕ → Type 0
K m = ℕ

abbrev VN : ℕ → Type 0
VN n = Vec ℕ n

data Keep : Path1 (ℕ → Type 0) K VN → Type 1 where
  keep : (L : Path1 (ℕ → Type 0) K VN) → Keep L

abbrev g : {{L : Path1 (ℕ → Type 0) K VN}} (w : Keep L) (i : 𝕀) {{n : ℕ}} → L i n → ℕ
g w i x = zero
"
        ),
        "g",
        "{n}",
    );
    undetermined(
        &format!(
            "{PRE}\nabbrev h : {{n : ℕ}} (v : Vec ℕ n) {{F : ℕ → Type 0}} → F n → ℕ\nh v x = zero\n"
        ),
        "h",
        "{F}",
    );
}

/// The price of the left-to-right clause, stated in §4.11's guarantee: the known head is whatever term the earlier argument's TYPE holds at
/// that place, which the use need not have written. Where that term forgets its argument, the implicit is left to the use's report,
/// and writing it by name decides it.
#[test]
fn what_a_known_head_forgets_is_left_to_the_uses_report() {
    let src = format!(
        "{PRE}{CATS}
abbrev a-family : {{A : Type 0}} {{B : A → Type 0}} (s : (a : A) → B a) {{a : A}} → B a → B a
a-family s x = x

abbrev idn : ℕ → ℕ
idn n = n

abbrev forgets : ℕ → ℕ
forgets z = a-family idn z

abbrev named : ℕ → ℕ
named z = a-family idn {{a = zero}} z

abbrev map' : {{C D : Cat}} (F : Fun C D) {{X Y : C.Ob}} → C.Hom X Y → D.Hom (F.obj X) (F.obj Y)
map' F h = F.map h

abbrev ℕCat : Cat
ℕCat = record {{ Ob = ℕ ; Hom = λ _ _. ℕ ; id = zero }}

abbrev Idℕ : Fun ℕCat ℕCat
Idℕ = record {{ obj = λ X. X ; map = λ f. f }}

abbrev concrete : ℕ → ℕ
concrete z = map' Idℕ z

data Arr : ℕ → ℕ → Type 0 where
  arr : (m n : ℕ) → Arr m n

abbrev Arrs : Cat
Arrs = record {{ Ob = ℕ ; Hom = Arr ; id = λ {{X}}. arr X X }}

abbrev synthesized : (G : Fun Arrs Arrs) → Arr zero zero → Arr (G.obj zero) (G.obj zero)
synthesized G h = map' G h

abbrev checked : Arr zero zero → Arr zero zero
checked h = map' (record {{ obj = λ x. x ; map = λ f. f }}) h
"
    );
    with(&src, |c| {
        for name in ["a-family", "named", "map'", "synthesized"] {
            assert_eq!(decl(c, name).status, Status::Admitted, "{name}");
        }
        for (name, left) in [
            ("forgets", "{a} of `a-family`"),
            ("concrete", "{X} of `map'`"),
            // (the argument that determines the head can only be checked: head and implicit are both left)
            ("checked", "{C} of `map'`"),
            ("checked", "{X} of `map'`"),
            ("checked", "{Y} of `map'`"),
        ] {
            let d = decl(c, name);
            assert_eq!(d.status, Status::Unsolved, "{d:?}");
            let told = |u: &crate::report::Obligation| u.origin.describe.contains(left);
            assert!(d.obligations.iter().any(told), "{d:?}");
        }
    });
}

/// In the reading with the clause, the passes still give the unbounded walk's classes. In `deep`, `w`'s type holds
/// `C` four definitions down, so the first passes leave it folded and have `C` from `F` only, which comes after `h`: to them `X`
/// stands under a head not yet known in `h`'s type, and only the result type determines it. They must not decide: the folded
/// application mentions `C`, for which a later argument's type waited.
#[test]
fn a_bounded_pass_does_not_class_by_the_result_what_a_deeper_pass_finds_under_a_known_head() {
    let src = format!(
        "{PRE}{CATS}
abbrev W1 : Cat → Type 0
W1 C = Fun C C
abbrev W2 : Cat → Type 0
W2 C = W1 C × W1 C
abbrev W3 : Cat → Type 0
W3 C = W2 C × W2 C
abbrev W4 : Cat → Type 0
W4 C = W3 C × W3 C

abbrev deep : {{C : Cat}} (w : W4 C) {{X : C.Ob}} (h : C.Hom X X) (F : Fun C C) → C.Hom X X
deep w h F = h

abbrev waits-twice : {{C : Cat}} {{X : C.Ob}} (h1 : C.Hom X X) (w : W4 C) {{Y : C.Ob}} (h2 : C.Hom Y Y) (F : Fun C C) → C.Hom X X × C.Hom Y Y
waits-twice h1 w h2 F = (h1 , h2)
"
    );
    with(&src, |c| {
        assert_eq!(decl(c, "deep").status, Status::Admitted);
        let a = Some(BY_ARGUMENTS);
        assert_eq!(hows(c, "deep"), [a, None, a, None, None]);
        // (`C` waits before the folded application and after it: the later wait is the one that counts)
        assert_eq!(decl(c, "waits-twice").status, Status::Admitted);
        let r = Some(How::ByResult);
        assert_eq!(hows(c, "waits-twice"), [a, r, None, None, a, None, None]);
    });
}

/// The left-to-right clause is asked only for an implicit that the rule without it leaves undetermined. One that the older rule
/// determines keeps that rule's class and record, whatever else stands in the signature, and a signature that the older rule accepts
/// whole is read once, at the older cost.
#[test]
fn what_the_older_rule_determines_keeps_its_class_its_record_and_its_cost() {
    // (an argument's type that unfolds to 2¹² different leaves, with `Fun C C` in the last)
    let mut tower = String::from("abbrev U0 : Tr → Cat → Type 0\nU0 t C = Fun C C\n");
    for k in 1..=12 {
        let j = k - 1;
        tower.push_str(&format!(
            "abbrev U{k} : Tr → Cat → Type 0\nU{k} t C = U{j} (nd t (lf zero)) (Op t C) × U{j} (nd (lf zero) t) C\n"
        ));
    }
    let src = format!(
        "{PRE}{CATS}
data List (A : Type 0) : Type 0 where
  [] : List A

record Keep (P : Type 0 → Type 0) : Type 1 where
  out : {{X : Type 0}} → P X → X

abbrev by-the-result : {{P : Type 0 → Type 0}} (w : Keep P) {{X : Type 0}} (h : P X) → X
by-the-result w h = w.out h

abbrev beside-a-new-one : {{P : Type 0 → Type 0}} (w : Keep P) {{X : Type 0}} (h : P X) {{Y : Type 0}} (k : P Y) → X
beside-a-new-one w h k = w.out h

abbrev exactly : {{P : Type 0 → Type 0}} (w : Keep P) {{X : Type 0}} (h : P X) (x : X) → ℕ
exactly w h x = zero

abbrev none : {{A : Type 0}} → List A
none = []

abbrev first : {{A : Type 0}} → A → A → A
first a b = a

abbrev same : {{B : Type 0}} → B → B
same b = b

abbrev looks-ahead : (w : Keep List) → ℕ → ℕ
looks-ahead w = same (first (by-the-result w none) (λ n. n))

data Tr : Type 0 where
  lf : ℕ → Tr
  nd : Tr → Tr → Tr

record Tag (C : Cat) (X : C.Ob) : Type 0 where
  tag : ℕ

abbrev Op : Tr → Cat → Cat
Op t C = record {{ Ob = C.Ob ; Hom = λ x y. ℕ ; id = zero }}

{tower}
abbrev cheap : {{C : Cat}} (w : U12 (lf zero) C) {{X : C.Ob}} (h : C.Hom X X) (F : Fun C C) → Tag C X
cheap w h F = record {{ tag = zero }}
"
    );
    with(&src, |c| {
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{d:?}");
        }
        let (a, r) = (Some(BY_ARGUMENTS), Some(How::ByResult));
        // `X` stands under `P`, which `w` makes known, and bare in the result type: by the result, as before the decision
        assert_eq!(hows(c, "by-the-result"), [a, None, r, None]);
        // (the elaborator's look-ahead reads that class: with `X` by arguments the λ would meet an undetermined type)
        assert_eq!(decl(c, "looks-ahead").status, Status::Admitted);
        // and so it stays where another implicit of the signature needs the clause
        assert_eq!(hows(c, "beside-a-new-one"), [a, None, r, None, a, None]);
        // `x` determines `X` exactly: the find under `P` does not end the search before it
        let told: [&[usize]; 5] = [&[1], &[], &[4], &[], &[]];
        assert_eq!(told_by(c, "exactly"), told);
        // the older rule's first pass decides (`X` by the result), and the tower is never opened
        assert_eq!(hows(c, "cheap"), [a, None, r, None, None]);
        let steps = decl(c, "cheap").steps.elaboration;
        assert!(steps < 2_000, "{steps}");
    });
}

/// The check reads a field's type, and a data type's telescope, with the solutions shared as in what is admitted.
#[test]
fn a_long_type_is_not_written_out_to_be_judged() {
    let lets: String = (0..24)
        .map(|i| format!("let p{} = pr p{i} p{i} in ", i + 1))
        .collect();
    let long = format!("Vec ℕ (let p0 : ℕ = zero in {lets}size p24)");
    let src = format!(
        "{PRE}\nabbrev pr : {{A B : Type 0}} → A → B → A × B\npr x y = (x, y)\n
size : {{A : Type 0}} → A → ℕ\nsize x = zero\n
record R : Type 0 where\n  f : {{n : ℕ}} → Vec ℕ n → {long}\n
data D {{n : ℕ}} (v : Vec ℕ n) : {long} → Type 0 where\n"
    );
    with(&src, |c| {
        for name in ["R", "D"] {
            let d = decl(c, name);
            assert_eq!(d.status, Status::Admitted, "{d:?}");
            assert!(d.steps.elaboration < 100_000, "{name}: {:?}", d.steps);
        }
    });
}
