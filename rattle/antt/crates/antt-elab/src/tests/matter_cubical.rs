// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The cubical findings, each on a real text, as `tests/matter_decl.rs` holds those of declarations: the error's place, and every field of the report's `matter`.

use super::matter_decl::{NAT, admitted, bare, first_error, hold};
use serde_json::{Value, json};

/// `ℕ`, `Bool`, two functions with implicit arguments that a λ's binder leaves open, equivalences, and two indexed families.
fn with(text: &str) -> String {
    format!(
        "{NAT}data Bool : Type 0 where\n  true false : Bool\n\n\
         abbrev app : {{A B : Type 0}} → (A → B) → A → B\napp f a = f a\n\n\
         abbrev app1 : {{A : Type 0}} {{B : Type 1}} → (A → B) → A → B\napp1 f a = f a\n\n\
         abbrev Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
         abbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0\nFib A B f b = (a : A) × Path B (f a) b\n\n\
         abbrev Contr : (C : Type 0) → Type 0\nContr C = (c : C) × ((x : C) → Path C x c)\n\n\
         abbrev Eqv : (A B : Type 0) → Type 0\nEqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))\n\n\
         data Fam : ℕ → Type 0 where\n  v0 : Fam zero\n\n\
         data Bx (A : Type 0) : ℕ → Type 0 where\n  bx : Bx A zero\n\n{text}\n"
    )
}

/// The metavariable `?0` that stands for the implicit `{A}` of `head`, as `clauses::Open` is written.
fn the_implicit_a_of(head: &str) -> Value {
    json!({
        "shown_as": "?0",
        "stands_for": { "a_part": false, "of": { "form": "implicit", "binder": bare("A"), "head": bare(head) } },
        "introduced_at": format!("{head} (λ…"),
    })
}

/// The metavariable `?0` that stands for a blank.
fn the_blank() -> Value {
    json!({ "shown_as": "?0", "stands_for": { "a_part": false, "of": { "form": "blank" } }, "introduced_at": "_" })
}

/// `clauses::Undetermined` of a metavariable that waits for no other.
fn undetermined(which: Value) -> Value {
    json!({ "which": which, "waits_for": null, "decided_by": { "not_yet_data": "what-decides-a-metavariable" } })
}

/// `clauses::Undetermined` of `?2`, the term `y` that waits for its type, which waits for the blank `?0`.
fn waits_for_the_blank() -> Value {
    json!({
        "which": { "shown_as": "?2", "stands_for": { "a_part": false, "of": { "form": "term-that-waits", "written": "y" } }, "introduced_at": "y" },
        "waits_for": the_blank(),
        "decided_by": { "not_yet_data": "what-decides-a-metavariable" },
    })
}

/// What alone makes the type a pretype is that it is a type of lines (`clauses::OnlyLines`).
fn lines() -> Value {
    json!({ "form": "lines" })
}

/// A variable where a dimension or a cofibration is read.
#[test]
fn a_variable_that_is_no_dimension_and_no_cofibration() {
    hold(&[
        (
            &with("t : ℕ → ℕ\nt n = hcom 0 1 zero [ n = 0 ↦ _. zero ]"),
            "n = 0",
            json!({ "code": "interval-variable-expected", "actual": "ℕ", "reason": [] }),
        ),
        (
            &with("t : ℕ → ℕ\nt n = hcom 0 1 zero [ n ↦ _. zero ]"),
            "n",
            json!({ "code": "cofibration-variable-expected", "actual": "ℕ", "reason": [] }),
        ),
        (
            &with("t : ℕ\nt = app (λ i. hcom 0 1 zero [ i = 0 ↦ _. zero ]) zero"),
            "i = 0",
            json!({ "code": "interval-variable-of-an-open-type", "waits_on": the_implicit_a_of("app") }),
        ),
        (
            &with("t : Type 0\nt = app1 (λ φ. [ φ ] → ℕ) zero"),
            "[ φ ]",
            json!({ "code": "cofibration-variable-of-an-open-type", "waits_on": the_implicit_a_of("app1") }),
        ),
        // (while a later field's type is read, a recursive field is no variable of the kernel's context)
        (
            &format!(
                "{NAT}data S : Type 0 where\n  base : S\n  c : (x : S) → ((i : 𝕀) → ℕ [ x = 0 ↦ zero ]) → S\n"
            ),
            "x = 0",
            json!({ "code": "not-an-interval-variable" }),
        ),
        (
            &format!(
                "{NAT}data S : Type 0 where\n  base : S\n  c : (x : S) → ((i : 𝕀) → ℕ [ x ↦ zero ]) → S\n"
            ),
            "x",
            json!({ "code": "not-a-cofibration-variable" }),
        ),
    ]);
}

/// An extension type's family and faces.
#[test]
fn an_extension_types_family_and_faces() {
    let written = |face: &str| json!({ "face": face, "dimensions": [bare("i")], "family": { "form": "as-written", "text": "ℕ → ℕ" }, "body": "λ n. n" });
    hold(&[
        (
            &with("T : Type 0\nT = (i : 𝕀) → 𝕀 [ ]"),
            "𝕀",
            json!({ "code": "family-of-an-extension-type-in-no-universe", "family_is": { "form": "interval" }, "only_lines": null }),
        ),
        (
            &with("T : Type 0\nT = (i : 𝕀) → ((j : 𝕀) → ℕ) [ ]"),
            "(j : 𝕀) → ℕ",
            json!({ "code": "family-of-an-extension-type-in-no-universe", "family_is": { "form": "pretype" }, "only_lines": lines() }),
        ),
        (
            &with("T : Type 0\nT = (i : 𝕀) → ℕ [ i = 0 ∧ i = 1 ↦ zero ]"),
            "i = 0 ∧ i = 1",
            json!({ "code": "dead-face-of-an-extension-type", "face": "i = 0 ∧ i = 1" }),
        ),
        (
            &with("T : (φ : 𝔽) → Type 0\nT φ = (i : 𝕀) → (ℕ → ℕ) [ φ ↦ λ n. n ]"),
            "φ",
            json!({ "code": "face-mentions-a-cofibration-variable", "written": written("φ") }),
        ),
        (
            &with("T : (k : 𝕀) → Type 0\nT k = (i : 𝕀) → (ℕ → ℕ) [ k = 0 ↦ λ n. n ]"),
            "k = 0",
            json!({ "code": "face-mentions-an-outer-dimension", "outer": bare("k"), "after_a_forall": false, "written": written("k = 0") }),
        ),
        (
            &with(
                "T : (k : 𝕀) → Type 0\nT k = (i : 𝕀) → (ℕ → ℕ) [ ∀ j. (j = 0 ∨ k = 0) ↦ λ n. n ]",
            ),
            "∀ j. (j = 0 ∨ k = 0)",
            json!({ "code": "face-mentions-an-outer-dimension", "outer": bare("k"), "after_a_forall": true, "written": written("k = 0") }),
        ),
    ]);
}

/// A system that does not cover what it must.
#[test]
fn a_system_that_does_not_cover() {
    hold(&[
        (
            &with("t : (i : 𝕀) → ℕ\nt i = [ i = 0 ↦ zero ]"),
            "[ i = 0 ↦ zero ]",
            json!({ "code": "faces-do-not-cover-the-context", "together": "i = 0" }),
        ),
        (
            &with("t : (i : 𝕀) → [ i = 0 ] → ℕ\nt i = [ ]"),
            "[ ]",
            json!({ "code": "empty-system-at-a-partial-type", "needed": "i = 0" }),
        ),
        (
            &with("t : (i j : 𝕀) → [ j = 0 ] → ℕ\nt i j = [ i = 0 ↦ zero ]"),
            "[ i = 0 ↦ zero ]",
            json!({ "code": "faces-do-not-cover-a-partial-type", "needed": "j = 0" }),
        ),
        (
            &with("t : (i j k : 𝕀) → [ i = 0 ∨ j = 0 ∨ k = 0 ] → ℕ\nt i j k = [ i = 0 ↦ zero ]"),
            "[ i = 0 ↦ zero ]",
            json!({ "code": "faces-do-not-cover-branches-of-a-partial-type", "needed": "i = 0 ∨ (j = 0 ∨ k = 0)", "bare": ["j = 0", "k = 0"] }),
        ),
        (
            &with("t : (i : 𝕀) → [ 0 = 0 ] → ℕ\nt i = [ i = 0 ↦ zero ]"),
            "[ i = 0 ↦ zero ]",
            json!({ "code": "faces-do-not-cover-where-one-must-be-defined", "needed": null }),
        ),
        (
            &with("t : (i : 𝕀) → [ 0 = 0 ] → ℕ\nt i = [ ]"),
            "[ ]",
            json!({ "code": "empty-system-where-one-must-be-defined", "needed": null }),
        ),
    ]);
}

/// V types, `vin` and `vproj`.
#[test]
fn v_types_and_their_elements() {
    hold(&[
        (
            &with("T : (e : ℕ) (j : 𝕀) → Type 0\nT e j = V j ℕ ((i : 𝕀) → ℕ) e"),
            "(i : 𝕀) → ℕ",
            json!({ "code": "b-of-a-v-type-in-no-universe", "b_is": { "form": "pretype" }, "only_lines": lines() }),
        ),
        (
            &with("t : (e : Eqv ℕ ℕ) (j k : 𝕀) → V j ℕ ℕ e\nt e j k = vin k zero (e.0 zero)"),
            "k",
            json!({ "code": "vin-at-another-dimension", "written": "k", "of_the_type": "j" }),
        ),
        (
            &with("t : (e : Eqv ℕ ℕ) (j k : 𝕀) → V j ℕ ℕ e → ℕ\nt e j k y = vproj k y e"),
            "k",
            json!({ "code": "vproj-at-another-dimension", "written": "k", "of_the_type": "j" }),
        ),
        (
            &with("t : ℕ\nt = vin 0 zero zero"),
            "vin 0 zero zero",
            json!({ "code": "vin-at-no-v-type", "expected": "ℕ", "reason": [] }),
        ),
        (
            &with("t : ℕ\nt = app (λ x. zero) (vin 0 zero zero)"),
            "vin 0 zero zero",
            json!({ "code": "vin-at-an-open-type", "undetermined": undetermined(the_implicit_a_of("app")) }),
        ),
        (
            &with("t : (e : Eqv ℕ ℕ) → ℕ\nt e = vproj 0 zero e"),
            "zero",
            json!({ "code": "vproj-of-no-v-type", "actual": "ℕ", "reason": [] }),
        ),
        (
            &with("t : ℕ\nt = app (λ v. vproj 0 v zero) _"),
            "v",
            json!({ "code": "vproj-of-an-open-type", "undetermined": undetermined(the_implicit_a_of("app")) }),
        ),
        (
            &with("t : (e : Eqv ℕ ℕ) (j : 𝕀) → V j ℕ ℕ e\nt e j = vin j zero zero"),
            "zero",
            json!({ "code": "second-component-of-a-vin", "face": "j = 0", "want": "e.0 0", "got": "0", "reason": [] }),
        ),
        (
            &with("t : (e f : Eqv ℕ ℕ) (j : 𝕀) → V j ℕ ℕ e → ℕ\nt e f j y = vproj j y f"),
            "vproj j y f",
            json!({ "code": "equivalence-of-a-vproj-is-another", "given": "f", "of_the_type": "e", "reason": [] }),
        ),
    ]);
}

/// Compositions and coercions: their lines, where they land, their tubes.
#[test]
fn compositions_and_coercions() {
    hold(&[
        (
            &with("t : ((j : 𝕀) → ℕ) → (j : 𝕀) → ℕ\nt l = coe 0 1 (i. (j : 𝕀) → ℕ) l"),
            "(j : 𝕀) → ℕ",
            json!({ "code": "line-of-a-coe-in-no-universe", "line_is": { "form": "pretype" }, "only_lines": lines() }),
        ),
        (
            &with("t : ((j : 𝕀) → ℕ) → (j : 𝕀) → ℕ\nt l = com 0 1 (i. (j : 𝕀) → ℕ) l [ ]"),
            "(j : 𝕀) → ℕ",
            json!({ "code": "line-of-a-com-in-no-universe", "line_is": { "form": "pretype" }, "only_lines": lines() }),
        ),
        (
            &with("t : Bool\nt = com 0 1 (i. ℕ) zero [ ]"),
            "com 0 1 (i. ℕ) zero [ ]",
            json!({ "code": "com-lands-elsewhere", "actual": "ℕ", "expected": "Bool", "reason": [] }),
        ),
        (
            &with("t : (i : 𝕀) → ℕ\nt = hcom 0 1 (λ i. zero) [ ]"),
            "hcom 0 1 (λ i. zero) [ ]",
            json!({ "code": "hcom-in-a-pretype", "expected": "𝕀 → ℕ", "only_lines": lines() }),
        ),
        (
            &with("t : (i : 𝕀) → ℕ\nt i = hcom 0 1 zero [ i = 0 ↦ k. suc zero ]"),
            "suc zero",
            json!({ "code": "tube-does-not-start-at-the-cap", "waited": null, "former": { "form": "hcom" }, "face": "i = 0", "got": "1", "start": "k = 0", "want": "0", "unnamed": [], "reason": [] }),
        ),
        (
            &with("t : (i : 𝕀) → ℕ\nt i = com 0 1 (_. ℕ) zero [ i = 0 ↦ _. suc zero ]"),
            "suc zero",
            json!({ "code": "tube-does-not-start-at-the-cap", "waited": null, "former": { "form": "com" }, "face": "i = 0", "got": "1", "start": "0", "want": "0", "unnamed": [], "reason": [] }),
        ),
        (
            &with(
                "t : (i j : 𝕀) → [ i = 0 ∨ j = 0 ] → ℕ\nt i j = [ i = 0 ↦ zero | j = 0 ↦ suc zero ]",
            ),
            "suc zero",
            json!({ "code": "parts-disagree", "waited": null, "former": { "form": "system" }, "face": "j = 0 ∧ i = 0", "earlier": "i = 0", "got": "1", "want": "0", "unnamed": [], "reason": [] }),
        ),
        (
            &with("T : Type 0\nT = (i j : 𝕀) → ℕ [ i = 0 ↦ zero | j = 0 ↦ suc zero ]"),
            "suc zero",
            json!({ "code": "parts-disagree", "waited": null, "former": { "form": "extension-type" }, "face": "j = 0 ∧ i = 0", "earlier": "i = 0", "got": "1", "want": "0", "unnamed": [], "reason": [] }),
        ),
    ]);
}

/// A pair at a composite type.
#[test]
fn a_pair_at_a_composite_type() {
    let t1 = "abbrev T1 : 𝕀 → Type 0\nT1 i = hcom 0 1 ℕ [ i = 0 ↦ _. ℕ ]\n\n";
    hold(&[
        (
            &with(&format!(
                "{t1}t : (i : 𝕀) → T1 i\nt i = (zero , zero , zero)"
            )),
            "(zero , zero , zero)",
            json!({ "code": "tuple-at-a-composite-type", "components": 3 }),
        ),
        (
            &with(&format!(
                "{t1}t : (i : 𝕀) → T1 i\nt i = ([ i = 0 ↦ suc zero ] , zero)"
            )),
            "([ i = 0 ↦ suc zero ] , zero)",
            json!({ "code": "cap-of-a-pair-at-a-composite-type", "face": "i = 0", "want": "1", "got": "0", "reason": [] }),
        ),
        // (the cap is stuck on a blank, so that whether it is each side coerced back waits, and the two sides are compared)
        (
            &with(
                "abbrev pick3 : ℕ → ℕ → ℕ\npick3 zero m = m\npick3 (suc k) m = zero\n\n\
                 abbrev T2 : 𝕀 → 𝕀 → Type 0\nT2 i j = hcom 0 1 ℕ [ i = 0 ↦ _. ℕ | j = 0 ↦ _. ℕ ]\n\n\
                 abbrev kT : (i j : 𝕀) → T2 i j → (c : ℕ) → Path ℕ c zero → ℕ\nkT i j x c e = zero\n\n\
                 t : (m : ℕ) → 𝕀 → 𝕀 → ℕ\nt m = λ i j. let c : ℕ = _ in kT i j ([ i = 0 ↦ suc m | j = 0 ↦ m ], pick3 c m) c (λ _. zero)",
            ),
            "([ i = 0 ↦ suc m | j = 0 ↦ m ], pick3 c m)",
            json!({ "code": "sides-of-a-pair-at-a-composite-type-disagree", "face": "j = 0", "earlier": "i = 0", "got": "m", "want": "suc m", "reason": [] }),
        ),
    ]);
}

/// `fcoe` and `tcoe`.
#[test]
fn the_two_coercions_of_a_data_type() {
    hold(&[
        (
            &with("t : (ℕ → ℕ) → ℕ → ℕ\nt f = fcoe 0 1 (z. ℕ → ℕ) f"),
            "ℕ → ℕ",
            json!({ "code": "line-of-an-fcoe-is-no-data-type", "line": "ℕ → ℕ", "reason": [] }),
        ),
        (
            &with("t : ℕ\nt = fcoe 0 1 (z. ℕ) zero"),
            "ℕ",
            json!({ "code": "fcoe-at-a-data-type-without-indices", "data_type": admitted("ℕ") }),
        ),
        (
            &with("t : ℕ\nt = fcoe 0 1 (z. _) zero"),
            "_",
            json!({ "code": "line-of-an-fcoe-is-open", "undetermined": undetermined(the_blank()) }),
        ),
        (
            &with(
                "t : (P : 𝕀 → Type 0) → Bx (P 0) zero → Bx (P 1) zero\nt P b = fcoe 0 1 (z. Bx (P z) zero) b",
            ),
            "Bx (P z) zero",
            json!({ "code": "fcoe-varies-the-parameters", "data_type": admitted("Bx"), "actual": "Bx (P z) 0", "dimension": bare("z"), "expected": "Bx (P 0) 0", "reason": [] }),
        ),
        (
            &with("t : (ℕ → ℕ) → ℕ → ℕ\nt f = tcoe 0 1 (z. ℕ) f"),
            "f",
            json!({ "code": "tcoe-of-no-data-type", "actual": "ℕ → ℕ", "reason": [] }),
        ),
        (
            &with("t : ℕ\nt = tcoe 0 1 (z. ℕ) zero"),
            "zero",
            json!({ "code": "tcoe-at-a-data-type-without-indices", "data_type": admitted("ℕ") }),
        ),
        (
            &with("t : ℕ\nt = app (λ x. tcoe 0 1 (z. Fam) x) _"),
            "x",
            json!({ "code": "tcoe-of-an-open-type", "undetermined": undetermined(the_implicit_a_of("app")) }),
        ),
        (
            &with("t : Fam zero → Fam zero\nt v = tcoe 0 1 (z. ℕ) v"),
            "ℕ",
            json!({ "code": "line-of-a-tcoe-is-another", "data_type": admitted("Fam"), "line": "ℕ", "reason": [] }),
        ),
        (
            &with(
                "abbrev pick : {T : Type 1} → T → T\npick x = x\n\nt : Fam zero → Fam zero\nt v = tcoe 0 1 (z. pick _) v",
            ),
            "pick _",
            json!({ "code": "line-of-a-tcoe-is-open", "data_type": admitted("Fam"), "undetermined": undetermined(json!({ "shown_as": "?1", "stands_for": { "a_part": false, "of": { "form": "blank" } }, "introduced_at": "_" })) }),
        ),
        (
            &with(
                "data Box (A : Type 0) : A → Type 0 where\n  box : (a : A) → Box A a\n\nt : (A : Type 0) (a : A) → Box A a → Box A a\nt A a x = tcoe 0 1 (i. Box _) x",
            ),
            "x",
            json!({ "code": "tcoe-may-begin-elsewhere", "actual": "Box A a", "expected": "Box (?0 A a x 0) a", "reason": [{ "form": "what-is-shown", "shown": [{ "form": "blank", "shown_as": "?0", "at": "_" }], "decided": [] }] }),
        ),
        (
            &with("t : (A B : Type 0) → Bx A zero → Bx B zero\nt A B b = tcoe 0 1 (z. Bx B) b"),
            "b",
            json!({ "code": "tcoe-begins-elsewhere", "actual": "Bx A 0", "expected": "Bx B 0", "reason": [] }),
        ),
    ]);
}

/// A type whose faces' agreement waits; and an `unfolding` line that names what was not admitted.
#[test]
fn what_waits_and_what_was_not_admitted() {
    hold(&[
        (
            &with(
                "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\nt : (F : ℕ → Type 0) (i j : 𝕀) → [ i = 0 ∨ j = 0 ] → [ i = 0 ↦ 𝕀 → F zero | j = 0 ↦ 𝕀 → F (dbl _) ]\nt F i j = t F i j",
            ),
            "𝕀 → F (dbl _)",
            json!({ "code": "agreement-of-faces-waits", "waits_for": undetermined(the_blank()) }),
        ),
        (
            &with("bad : ℕ\nbad = true\n\nt : ℕ\nunfolding bad\nt = zero"),
            "bad",
            json!({ "code": "unfolding-of-what-was-not-admitted", "item": bare("bad") }),
        ),
    ]);
}

/// What the elaborator refuses ahead of the kernel has the kernel's own kind, the one that its variant names: in the error, and in the matter.
#[test]
fn the_kernels_very_kind_comes_back() {
    use crate::elab::error::ElabErrorKind as EK;
    use antt_terms::ErrorKind as K;
    let rows = [
        (
            "T : Type 0\nT = (i : 𝕀) → ℕ [ i = 0 ∧ i = 1 ↦ zero ]",
            K::ExtBoundaryScope,
        ),
        (
            "T : (k : 𝕀) → Type 0\nT k = (i : 𝕀) → ℕ [ k = 0 ↦ zero ]",
            K::ExtBoundaryScope,
        ),
        (
            "T : (φ : 𝔽) → Type 0\nT φ = (i : 𝕀) → ℕ [ φ ↦ zero ]",
            K::ExtBoundaryScope,
        ),
        (
            "t : (i : 𝕀) → ℕ\nt i = [ i = 0 ↦ zero ]",
            K::CofibrationNotEntailed,
        ),
        (
            "t : (i : 𝕀) → [ i = 0 ] → ℕ\nt i = [ ]",
            K::CofibrationNotEntailed,
        ),
        (
            "t : (i j : 𝕀) → [ j = 0 ] → ℕ\nt i j = [ i = 0 ↦ zero ]",
            K::CofibrationNotEntailed,
        ),
        (
            "t : (i j : 𝕀) → [ i = 0 ∨ j = 0 ] → ℕ\nt i j = [ i = 0 ↦ zero ]",
            K::CofibrationNotEntailed,
        ),
        (
            "t : (i : 𝕀) → [ 0 = 0 ] → ℕ\nt i = [ i = 0 ↦ zero ]",
            K::CofibrationNotEntailed,
        ),
        (
            "t : (i : 𝕀) → [ 0 = 0 ] → ℕ\nt i = [ ]",
            K::CofibrationNotEntailed,
        ),
        (
            "t : (e : Eqv ℕ ℕ) (j k : 𝕀) → V j ℕ ℕ e\nt e j k = vin k zero (e.0 zero)",
            K::ExpectedVType,
        ),
        (
            "t : (e : Eqv ℕ ℕ) (j k : 𝕀) → V j ℕ ℕ e → ℕ\nt e j k y = vproj k y e",
            K::TypeMismatch,
        ),
        ("t : (i : 𝕀) → ℕ\nt = hcom 0 1 (λ i. zero) [ ]", K::NotKan),
        // (the session's, of a definition that is derived for a `data` declaration)
        (
            "data E : Type 16777216 where\n  ez : E\n  es : E → E",
            K::LevelTooLarge,
        ),
        // (the kernel's own refusal)
        (
            "data T : Type 0 where\n  c : Type 0 → T",
            K::InvalidSignature,
        ),
    ];
    // (Four more are found at a limit, which no text here meets at the default limits: `tests/matter_session.rs` holds their kind.)
    let at_a_limit = 4;
    let variants = crate::matter::kernel_rejected::Finding::VARIANTS.len() - at_a_limit;
    assert_eq!(rows.len(), variants);
    let mut codes = std::collections::BTreeSet::new();
    for (text, kind) in rows {
        let e = first_error(&with(text)).unwrap_or_else(|why| panic!("{why}: {text}"));
        let matter = e
            .message
            .matter()
            .unwrap_or_else(|| panic!("no matter: {text}"));
        let kind = EK::KernelRejected(kind);
        assert_eq!((&e.kind, &matter.kind()), (&kind, &kind), "{text}");
        codes.insert(matter.code());
    }
    // (each variant of the home once)
    assert_eq!(codes.len(), variants, "{codes:?}");
}

/// The kernel's own refusal, under whichever kind it has.
#[test]
fn the_kernels_own_refusal_is_data() {
    use crate::elab::error::ElabError;
    let refused = |kind: &str| {
        json!({ "code": "refused-by-the-kernel", "whose": [],
            "refused": { "kind": kind, "sentence": { "not_yet_data": "sentence-of-the-kernel" }, "shows": [], "limit": null } })
    };
    hold(&[
        (
            &with("data T : Type 0 where\n  c : Type 0 → T"),
            "T",
            refused("InvalidSignature"),
        ),
        (
            &with(
                "data T : Type 0 where\n  a : T\n  b : T\n  p : (i j : 𝕀) → T [ i = 0 ↦ a | j = 0 ↦ b ]",
            ),
            "a",
            refused("BoundaryMismatch"),
        ),
    ]);
    // (at a limit that whoever runs antt may raise, the message says so of itself, and is whole)
    let mut stopped = antt_text::refusal::Refusal::new(antt_terms::ErrorKind::ResourceLimit, "NO");
    stopped.limit = Some(antt_terms::store::Resource::Steps);
    let e = ElabError::of_kernel(&stopped, crate::span::Span::default());
    assert!(e.message.raising().eq([crate::message::RunLimit::Steps]));
    assert_eq!(e.message.since(), crate::message::Since::Whole);
}

/// Two parts of one former that differ where both hold: each former; a face that the context gives already is left out; a text at `[φ ∨ ψ] → A`.
#[test]
fn parts_that_disagree() {
    let p = "(p : Path ℕ zero (suc zero))";
    hold(&[
        (
            &with(&format!(
                "t : {p} (i j : 𝕀) → ℕ\nt p i j = hcom 0 1 zero [ i = 0 ↦ k. zero | j = 0 ↦ k. p k ]"
            )),
            "p k",
            json!({ "code": "parts-disagree", "waited": null, "former": { "form": "hcom" }, "face": "j = 0 ∧ i = 0", "earlier": "i = 0", "got": "p k", "want": "0", "unnamed": [], "reason": [] }),
        ),
        (
            &with(&format!(
                "t : {p} (i j : 𝕀) → ℕ\nt p i j = com 0 1 (_. ℕ) zero [ i = 0 ↦ k. zero | j = 0 ↦ k. p k ]"
            )),
            "p k",
            json!({ "code": "parts-disagree", "waited": null, "former": { "form": "com" }, "face": "j = 0 ∧ i = 0", "earlier": "i = 0", "got": "p k", "want": "0", "unnamed": [], "reason": [] }),
        ),
        (
            &with("T : (i j : 𝕀) → Type 0\nT i j = ℕ [ i = 0 ↦ zero | j = 0 ↦ suc zero ]"),
            "suc zero",
            json!({ "code": "parts-disagree", "waited": null, "former": { "form": "subtype" }, "face": "j = 0 ∧ i = 0", "earlier": "i = 0", "got": "1", "want": "0", "unnamed": [], "reason": [] }),
        ),
        (
            &with("t : (i : 𝕀) → ℕ\nt i = [ 0 = 0 ↦ zero | 0 = 0 ↦ suc zero ]"),
            "suc zero",
            json!({ "code": "parts-disagree", "waited": null, "former": { "form": "system" }, "face": null, "earlier": null, "got": "1", "want": "0", "unnamed": [], "reason": [] }),
        ),
        (
            &with(&format!(
                "t : {p} (i : 𝕀) → [ i = 0 ] → ℕ\nt p i = [ i = 0 ↦ hcom 0 1 zero [ 0 = 0 ↦ k. zero | i = 0 ↦ k. p k ] ]"
            )),
            "p k",
            json!({ "code": "parts-disagree", "waited": null, "former": { "form": "hcom" }, "face": null, "earlier": null, "got": "p k", "want": "0", "unnamed": [], "reason": [] }),
        ),
        (
            &with(
                "t : (G : 𝕀 → 𝕀 → Type 0) (l1 : ℕ → (j : 𝕀) → G 0 j) (l2 : (i : 𝕀) → G i 0) (i j : 𝕀) → ℕ → ℕ\nt G l1 l2 i j x = let r : [ 0 = i ∨ 0 = j ] → G i j = search (l1 x j, l2 i) in zero",
            ),
            "search (l1 x j, l2 i)",
            json!({ "code": "text-differs-between-alternatives", "waited": null, "face": "j = 0 ∧ i = 0", "earlier": "i = 0", "got": "l2 0", "want": "l1 x 0", "unnamed": [], "reason": [] }),
        ),
        (
            &with(
                "t : (G : 𝕀 → 𝕀 → Type 0) (l1 : (j : 𝕀) → G 0 j) (l2 : (i : 𝕀) → G i 0) (i j : 𝕀) (F : G i j → Type 0) → [ 0 = i ∨ 0 = j ] → F (search (l1 j, l2 i))\nt G l1 l2 i j F = ?",
            ),
            "[ 0 = i ∨ 0 = j ] → F (search (l1 j, l2 i))",
            json!({ "code": "type-differs-under-the-faces", "one": "F (l1 j)", "other": "F (l2 i)" }),
        ),
        (
            &with(
                "t : (G : 𝕀 → 𝕀 → Type 0) (l1 : (j : 𝕀) → G 0 j) (l2 : (i : 𝕀) → G i 0) (i j : 𝕀) (F : G i j → Type 0) → [ 0 = i ∨ 0 = j ] → 𝕀 → F (search (l1 j, l2 i))\nt G l1 l2 i j F = ?",
            ),
            "[ 0 = i ∨ 0 = j ] → 𝕀 → F (search (l1 j, l2 i))",
            json!({ "code": "type-differs-under-the-faces", "one": "𝕀 → F (l1 j)", "other": "𝕀 → F (l2 i)" }),
        ),
    ]);
}

/// The hypotheses that no pattern names, each shown as its call, and a metavariable that waits for another.
#[test]
fn hypotheses_without_a_name_and_what_waits_for_another() {
    let waits = "abbrev G : ℕ → Type 1\nG zero = Type 0 → Type 0\nG (suc n) = Type 0\n\n";
    hold(&[
        (
            &with(
                "abbrev h3 : ℕ → ℕ → (i : 𝕀) → ℕ [ ]\nh3 zero m = λ i. zero\nh3 (suc n) m = λ i. let p : (ℕ → ℕ) → ℕ = λ k. h3 n (k m) i in let x : ℕ = p (λ z. z) in hcom 0 1 zero [ i = 0 ↦ _. x | i = 1 ↦ _. zero ]",
            ),
            "x",
            json!({ "code": "tube-does-not-start-at-the-cap", "waited": null, "former": { "form": "hcom" }, "face": "i = 0", "got": "h3 n m 0", "start": "0", "want": "0", "unnamed": [], "reason": [] }),
        ),
        // (under a nearer binder of the function's spelling the call is shown by another name, and the refusal says which function that is)
        (
            &with(
                "abbrev h3 : ℕ → (i : 𝕀) → ℕ [ ]\nh3 zero = λ i. zero\nh3 (suc n) = λ i. let x : ℕ = h3 n i in let h3 : ℕ = zero in hcom 0 1 zero [ i = 0 ↦ _. x | i = 1 ↦ _. zero ]",
            ),
            "x",
            json!({
                "code": "tube-does-not-start-at-the-cap", "waited": null, "former": { "form": "hcom" }, "face": "i = 0", "got": "h3' n 0", "start": "0", "want": "0", "unnamed": [],
                "reason": [{ "form": "not-in-scope", "variables": [{ "form": "hidden-function", "function": bare("h3"), "shown_as": bare("h3'") }] }],
            }),
        ),
        // (a plain call is shown as the call, and no hypothesis is listed)
        (
            &with(
                "abbrev h3 : ℕ → (i : 𝕀) → ℕ [ ]\nh3 zero = λ i. zero\nh3 (suc n) = λ i. hcom 0 1 zero [ i = 0 ↦ _. h3 n i | i = 1 ↦ _. zero ]",
            ),
            "h3 n i",
            json!({ "code": "tube-does-not-start-at-the-cap", "waited": null, "former": { "form": "hcom" }, "face": "i = 0", "got": "h3 n 0", "start": "0", "want": "0", "unnamed": [], "reason": [] }),
        ),
        (
            &with(&format!(
                "{waits}t : ℕ\nt = let m : ℕ = _ in let A : Type 0 = (let y : G m = ℕ in y) in let v : A = _ in vproj 0 v zero"
            )),
            "v",
            json!({ "code": "vproj-of-an-open-type", "undetermined": waits_for_the_blank() }),
        ),
        (
            &with(&format!(
                "{waits}t : ℕ\nt = let m : ℕ = _ in let A : Type 0 = (let y : G m = ℕ in y) in let v : A = vin 0 zero zero in zero"
            )),
            "vin 0 zero zero",
            json!({ "code": "vin-at-an-open-type", "undetermined": waits_for_the_blank() }),
        ),
    ]);
    // (two hypotheses; later code adds to this message what the two sides compute to, and that is data: so it says no more than its matter and what is listed as added)
    let text = with(
        "data Tr : Type 0 where\n  lf : Tr\n  nd : Tr → Tr → Tr\n\nabbrev pl : ℕ → ℕ → ℕ\npl zero m = m\npl (suc n) m = suc (pl n m)\n\nabbrev h4 : Tr → ℕ → (i : 𝕀) → ℕ [ ]\nh4 lf m = λ i. zero\nh4 (nd a b) m = λ i. let p : (ℕ → ℕ) → ℕ = λ k. h4 a (k m) i in let q : (ℕ → ℕ) → ℕ = λ k. h4 b (k m) i in let x : ℕ = p (λ z. z) in let y : ℕ = q (λ z. z) in hcom 0 1 zero [ i = 0 ↦ _. pl x y | i = 1 ↦ _. zero ]",
    );
    hold(&[(
        &text,
        "pl x y",
        json!({
            "code": "tube-does-not-start-at-the-cap", "waited": null, "former": { "form": "hcom" }, "face": "i = 0", "got": "pl (h4 a m 0) (h4 b m 0)", "start": "0", "want": "0",
            "unnamed": [], "reason": [],
            "added": [{
                "form": "what-they-compute", "compared": { "form": "values" }, "told": { "form": "whole" },
                "one": { "is": { "form": "this-part-of", "former": { "form": "hcom" } }, "term": "pl (h4 a m 0) (h4 b m 0)", "computed": true },
                "other": { "is": { "form": "the-cap" }, "term": "0", "computed": true },
            }],
        }),
    )]);
}

/// What two parts that disagree compute to, told after the task: which side is which is data too (`matter::SideIs`). Each side is quoted as a call of an `abbrev`, so that it computes to
/// something other than it is quoted as.
#[test]
fn which_part_each_computed_side_is() {
    let ab = |text: &str| with(&format!("abbrev ab : ℕ → ℕ\nab n = suc n\n\n{text}"));
    let computed = |is: Value, term: &str| json!({ "is": is, "term": term, "computed": true });
    let added = |one: Value, other: Value| json!([{ "form": "what-they-compute", "compared": { "form": "values" }, "one": computed(one, "2"), "other": computed(other, "1"), "told": { "form": "whole" } }]);
    hold(&[
        (
            &ab("t : (i : 𝕀) → ℕ\nt i = hcom 0 1 (ab zero) [ i = 0 ↦ j. ab (suc zero) ]"),
            "ab (suc…",
            json!({
                "code": "tube-does-not-start-at-the-cap", "waited": null, "former": { "form": "hcom" }, "face": "i = 0", "got": "ab 1", "start": "j = 0", "want": "ab 0", "unnamed": [], "reason": [],
                "added": added(json!({ "form": "this-part-of", "former": { "form": "hcom" } }), json!({ "form": "the-cap" })),
            }),
        ),
        (
            &ab("T : (i k : 𝕀) → Type 0\nT i k = ℕ [ i = 0 ↦ ab zero | k = 0 ↦ ab (suc zero) ]"),
            "ab (suc…",
            json!({
                "code": "parts-disagree", "waited": null, "former": { "form": "subtype" }, "face": "k = 0 ∧ i = 0", "earlier": "i = 0", "got": "ab 1", "want": "ab 0", "unnamed": [], "reason": [],
                "added": added(
                    json!({ "form": "this-part-of", "former": { "form": "subtype" } }),
                    json!({ "form": "earlier-part-of", "former": { "form": "subtype" } }),
                ),
            }),
        ),
    ]);
}
