// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is in no universe, written where something else is wanted: a pretype (one of each former, and a function
//! from, into and over one) and the sorts `𝕀`, `𝔽`, `[φ]`, each in every position of `POSITIONS`. None is a term, so
//! each must be refused in the user's terms (as a probe's contents: recorded as not fitting), never by an internal
//! error. The whole product is run because the road a refusal takes depends on the position and on the former.

use antt_elab::elab::error::ElabErrorKind as EK;
use antt_elab::session::{Status, check_file};

const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Box {ℓ} (T : Type ℓ) : Type ℓ where
  mkb : T → Box T
record Wrap {ℓ} (T : Type ℓ) : Type ℓ where
  get : T
abbrev idf {ℓ} : {X : Type ℓ} → X → X
idf x = x
abbrev tyOf {ℓ} : {X : Type ℓ} → X → Type ℓ
tyOf {X = X} x = X
abbrev fst {ℓ} : {X Y : Type ℓ} → X × Y → X
fst p = p.0
abbrev app {ℓ} : {X Y : Type ℓ} → (X → Y) → X → Y
app f x = f x
infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a
abbrev pair : ℕ × ℕ
pair = (zero , zero)
abbrev wrapped : Wrap ℕ
wrapped = record { get = zero }
";

const NO_UNIVERSE: &[&str] = &[
    "(j : 𝕀) → ℕ",
    "[ 0 = 0 ] → ℕ",
    "ℕ [ 0 = 0 ↦ zero ]",
    "(φ : 𝔽) → ℕ",
    "ℕ → (j : 𝕀) → ℕ",
    "((j : 𝕀) → ℕ) → ℕ",
    "(j : 𝕀) → (ℕ [ j = 0 ↦ zero ])",
    "𝕀",
    "𝔽",
    "[ 0 = 0 ]",
];

/// A declaration of `t` with `•` for what is put in, what fits there, and `t`'s status with that.
const POSITIONS: &[(&str, &str, Status)] = &[
    // an argument whose type is an implicit argument still to be found
    (
        "abbrev t : ℕ\nt = let x = idf • in zero",
        "ℕ",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = let x = tyOf • in zero",
        "ℕ",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = let x = mkb • in zero",
        "ℕ",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = let x = • ≡ • in zero",
        "ℕ",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = let x = (• ≡◌) in zero",
        "ℕ",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = let x = refl {a = •} in zero",
        "ℕ",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = let x : Box _ = mkb • in zero",
        "ℕ",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = let x = fst (• , •) in zero",
        "ℕ",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = let x = app (λ y. •) ℕ in zero",
        "ℕ",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = let x = Wrap.get (record { get = • }) in zero",
        "ℕ",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = let x = idf (let y = zero in •) in zero",
        "ℕ",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = let x = idf {! • !} in zero",
        "ℕ",
        Status::HasHoles,
    ),
    // where the type wanted is known
    ("abbrev t : ℕ\nt = idf {X = •} zero", "ℕ", Status::Admitted),
    (
        "abbrev t : ℕ\nt = let x = Wrap.get {T = •} (record { get = zero }) in zero",
        "ℕ",
        Status::Admitted,
    ),
    ("abbrev t : ℕ\nt = suc •", "zero", Status::Admitted),
    ("abbrev t : Type 0\nt = •", "ℕ", Status::Admitted),
    (
        "abbrev t : ℕ\nt = zero\n  where\n  h : Type 0\n  h = •",
        "ℕ",
        Status::Admitted,
    ),
    // where nothing is expected
    ("abbrev t : ℕ\nt = let x = • in zero", "ℕ", Status::Admitted),
    (
        "abbrev t : ℕ\nt = let x = {! • !} in zero",
        "ℕ",
        Status::HasHoles,
    ),
    ("abbrev t : ℕ\nt = (•) zero", "suc", Status::Admitted),
    ("abbrev t : ℕ\nt = (•).0", "pair", Status::Admitted),
    ("abbrev t : ℕ\nt = (•).get", "wrapped", Status::Admitted),
    (
        "abbrev t : ℕ\nt = let (x , y) = • in zero",
        "pair",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = let x = (let y = zero in •) in zero",
        "ℕ",
        Status::Admitted,
    ),
    ("abbrev t : ℕ\nt = {! • !} zero", "suc", Status::HasHoles),
    // inside `elim`, `coe`, `hcom`, a system, a path's application and `rw`
    (
        "abbrev t : ℕ\nt = elim • [ zero ↦ zero | suc m ↦ zero ]",
        "zero",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = elim {! • !} [ zero ↦ zero | suc m ↦ zero ]",
        "zero",
        Status::HasHoles,
    ),
    (
        "abbrev t : ℕ\nt = elim zero as • [ zero ↦ zero | suc m ↦ zero ]",
        "λ _. ℕ",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = elim zero [ zero ↦ • | suc m ↦ zero ]",
        "zero",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = coe 0 1 (j. ℕ) •",
        "zero",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = coe 0 1 (j. •) zero",
        "ℕ",
        Status::Admitted,
    ),
    ("abbrev t : ℕ\nt = hcom 0 1 • [ ]", "zero", Status::Admitted),
    (
        "abbrev t : (i : 𝕀) → ℕ\nt i = hcom 0 1 zero [ i = 0 ↦ j. • ]",
        "zero",
        Status::Admitted,
    ),
    (
        "abbrev t : (i : 𝕀) → [ i = 0 ] → ℕ\nt i = [ i = 0 ↦ • ]",
        "zero",
        Status::Admitted,
    ),
    (
        "abbrev t : (i : 𝕀) → ℕ\nt i = refl {a = zero} •",
        "i",
        Status::Admitted,
    ),
    (
        "abbrev t : (F : ℕ → Type 0) (n m : ℕ) → n ≡ m → F m → F n\nt F n m e x = rw • x",
        "e",
        Status::Admitted,
    ),
    // inside a type
    ("abbrev t : tyOf •\nt = ℕ", "ℕ", Status::Admitted),
    ("abbrev t : idf •\nt = zero", "ℕ", Status::Admitted),
    ("abbrev t : Box •\nt = mkb zero", "ℕ", Status::Admitted),
    ("abbrev t : • ≡ •\nt = refl", "ℕ", Status::Admitted),
    (
        "abbrev t : ℕ\nt = let x : idf • = zero in x",
        "ℕ",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = app (λ (y : •). y) zero",
        "ℕ",
        Status::Admitted,
    ),
    ("abbrev t : • × ℕ\nt = (zero , zero)", "ℕ", Status::Admitted),
    (
        "abbrev t : (let A : Type 0 = ℕ in •) × ℕ\nt = (zero , zero)",
        "A",
        Status::Admitted,
    ),
    (
        "abbrev t : ℕ\nt = zero\n  where\n  h : idf •\n  h = zero",
        "ℕ",
        Status::Admitted,
    ),
    (
        "mod _ (x : idf •) where\n  abbrev t : ℕ\n  t = zero",
        "ℕ",
        Status::Admitted,
    ),
    // inside a declaration
    ("data t : • → Type 0 where", "ℕ", Status::Admitted),
    (
        "data t : Type 1 where\n  c : idf • → t",
        "ℕ",
        Status::Admitted,
    ),
    (
        "record t : Type 1 where\n  f : idf •",
        "ℕ",
        Status::Admitted,
    ),
    (
        "data t : Type 1 where\n  c : Type 0 → t\n  l : (i : 𝕀) → t [ i = 0 ↦ c • | i = 1 ↦ c • ]",
        "ℕ",
        Status::Admitted,
    ),
    // in a boundary beside a recursive field
    (
        "data t : Type 1 where\n  c : Type 0 → t → t\n  l : (r : t) (i : 𝕀) → t [ i = 0 ↦ c • r | i = 1 ↦ c • r ]",
        "ℕ",
        Status::Admitted,
    ),
    (
        "data t : Type 1 where\n  c : t\n  l : (f : Type 0 → t) (i : 𝕀) → t [ i = 0 ↦ f • | i = 1 ↦ c ]",
        "ℕ",
        Status::Admitted,
    ),
];

/// `t`'s status, whether a probe in it fits, and all the file's errors, with `•` in `position` replaced
/// by `(filler)`.
fn checked(position: &str, filler: &str) -> (Status, bool, Vec<(EK, String)>) {
    let decl = position.replace('•', &format!("({filler})"));
    let c = check_file(
        &format!("{PRELUDE}{decl}\n"),
        antt_terms::StackBudget::UNLIMITED,
    );
    assert!(c.stopped.is_none(), "{decl:?} stopped: {:?}", c.stopped);
    let t = c.decls.iter().find(|d| d.name == "t").expect("declared");
    let fits = t
        .goals
        .iter()
        .any(|g| g.probe.as_ref().is_some_and(|p| p.fits));
    let errors = c.decls.iter().flat_map(|d| &d.errors);
    let errors = errors.map(|e| (e.kind.clone(), e.message.finding()));
    (t.status, fits, errors.collect())
}

#[test]
fn every_position_takes_something() {
    let mut wrong = Vec::new();
    for (position, fits, status) in POSITIONS {
        let (got, probe_fits, errors) = checked(position, fits);
        if got != *status || probe_fits != (got == Status::HasHoles) {
            wrong.push(format!("{fits} in {position:?} is {got:?}: {errors:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn what_is_in_no_universe_is_refused_in_the_users_terms() {
    let mut wrong = Vec::new();
    for (position, ..) in POSITIONS {
        for filler in NO_UNIVERSE {
            let (status, probe_fits, errors) = checked(position, filler);
            let antts_fault = errors.iter().any(|(kind, _)| {
                use antt_terms::ErrorKind::Internal;
                let kernels = EK::KernelRejected(Internal);
                [EK::Internal, EK::ClauseNotConfirmed, kernels].contains(kind)
            });
            let refused = status == Status::Rejected || (status == Status::HasHoles && !probe_fits);
            if !refused || antts_fault {
                wrong.push(format!(
                    "{filler} in {position:?} is {status:?}: {errors:?}"
                ));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The refusal names the type of lines where writing it mends the text, and what it says to write is then admitted.
#[test]
fn the_type_of_lines_is_named_only_where_it_is_the_remedy() {
    let position = "abbrev t : ℕ\nt = let x = idf • in zero";
    let message = |filler: &str| {
        let (_, _, errors) = checked(position, filler);
        let [(EK::TypeMismatch, message)] = &errors[..] else {
            panic!("{filler}: {errors:?}")
        };
        message.clone()
    };
    const REMEDY: &str = "the type of lines is the extension type with no faces, `(i : 𝕀) → A [ ]`";
    const BINDER: &str = "name the binder";
    // functions from `𝕀` are all that makes these pretypes
    for (line, mended) in [
        ("(j : 𝕀) → ℕ", "(j : 𝕀) → ℕ [ ]"),
        ("ℕ → (j : 𝕀) → ℕ", "ℕ → (j : 𝕀) → ℕ [ ]"),
        ("((j : 𝕀) → ℕ) → ℕ", "((j : 𝕀) → ℕ [ ]) → ℕ"),
        ("(j : 𝕀) → ℕ × ℕ", "(j : 𝕀) → (ℕ × ℕ) [ ]"),
    ] {
        let said = message(line);
        assert!(
            said.contains(REMEDY) && !said.contains(BINDER),
            "{line}: {said}"
        );
        assert_eq!(checked(position, mended).0, Status::Admitted, "{mended}");
    }
    // a `[ ]` that the binder's name, or a pair of parentheses, would have made the type of lines
    for (faceless, mended) in [
        ("𝕀 → ℕ [ ]", "(j : 𝕀) → ℕ [ ]"),
        ("(j : 𝕀) → ℕ → ℕ [ ]", "(j : 𝕀) → (ℕ → ℕ) [ ]"),
        ("(𝕀 → ℕ [ ]) → ℕ", "((j : 𝕀) → ℕ [ ]) → ℕ"),
    ] {
        let said = message(faceless);
        assert!(
            said.contains(REMEDY) && said.contains(BINDER),
            "{faceless}: {said}"
        );
        assert_eq!(checked(position, mended).0, Status::Admitted, "{mended}");
    }
    // something else makes these pretypes too
    for other in [
        "(j : 𝕀) → (ℕ [ j = 0 ↦ zero ])",
        "(j : 𝕀) → [ j = 0 ] → ℕ",
        "(j : 𝕀) → (φ : 𝔽) → ℕ",
        "(j : 𝕀) → (ℕ [ ]) → ℕ",
        "(ℕ [ ]) → (j : 𝕀) → ℕ",
        "((j : 𝕀) → ℕ) → ℕ [ ]",
        "ℕ → ℕ [ ]",
        "(𝕀 → ℕ [ ]) → (φ : 𝔽) → ℕ",
    ] {
        assert!(!message(other).contains(REMEDY), "{other}");
    }
    // (a `[ ]` after the first three leaves them refused)
    for still in [
        "(j : 𝕀) → (ℕ [ j = 0 ↦ zero ]) [ ]",
        "(j : 𝕀) → ([ j = 0 ] → ℕ) [ ]",
        "(j : 𝕀) → ((φ : 𝔽) → ℕ) [ ]",
    ] {
        assert_eq!(checked(position, still).0, Status::Rejected, "{still}");
    }
}
