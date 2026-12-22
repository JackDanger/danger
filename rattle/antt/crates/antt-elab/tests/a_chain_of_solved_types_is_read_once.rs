// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `let x₁ = dup x₀ in let x₂ = dup x₁ in …` leaves a chain of solved metavariables for the types, `?Aₖ := ?Aₖ₋₁ × ?Aₖ₋₁`. A hole beneath
//! them, with a hypothesis whose type names `xₙ`, has that type read back for its placeholder. Each link is read once at a depth, so
//! the hole costs the square of the chain's length at most, and not 2ⁿ. So too under a dimension and in a face.

use antt_elab::session::{CheckOptions, Status, check_file_with};

/// The elaboration steps and microseconds of `f`, whose hole stands under `lets` doublings. `head`: `f`'s signature and the left side of its clause. `last`: what stands
/// under the `let`s, with `X` for the last of them.
fn steps_of(head: &str, lets: usize, last: &str) -> (u64, u64) {
    let doublings: Vec<String> = (1..=lets)
        .map(|k| format!("  let x{k} = dup x{} in\n", k - 1))
        .collect();
    let text = format!(
        "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev dup : {{A : Type 0}} → A → A × A
dup x = (x , x)

data Tk {{Y : Type 0}} (y : Y) : Type 0 where
  tk : Tk y

abbrev k5 : {{Y : Type 0}} (y : Y) → (Tk y → ℕ) → ℕ
k5 y g = zero

abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev k4 : {{Y : Type 0}} (y : Y) → Path Y y y → ℕ
k4 y p = zero

{head}
  let x0 = a in
{}  {}
",
        doublings.concat(),
        last.replace('X', &format!("x{lets}"))
    );
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        let checked = check_file_with(&text, options);
        let f = (checked.decls.iter())
            .find(|d| d.name == "f")
            .expect("the text declares it");
        assert_eq!(f.status, Status::HasHoles);
        (f.steps.elaboration, f.counters.elab_micros)
    })
}

/// Four more doublings cost the hole next to nothing, in steps and in the time that it takes to show the goal.
fn four_more_cost_next_to_nothing(head: &str, last: &str) {
    let (at_16, at_20) = (steps_of(head, 16, last), steps_of(head, 20, last));
    assert!(
        // (the time is the clock's, in microseconds, so it has room for a busy machine: read as a tree it is sixteen times)
        at_20.0 < at_16.0 + at_16.0 / 2 && at_20.1 < 6 * at_16.1 + 1_000_000,
        "[needs a calm machine] {at_16:?} at 16, {at_20:?} at 20"
    );
}

#[test]
fn four_more_doublings_cost_a_hole_next_to_nothing() {
    four_more_cost_next_to_nothing("f : ℕ → ℕ\nf a =", "k5 X (λ q. ?)");
}

/// The hole carries a boundary: `xₙ` stands in the faces of its type, and another evaluator reads a face.
#[test]
fn nor_where_the_hole_carries_a_boundary() {
    four_more_cost_next_to_nothing("f : ℕ → ℕ\nf a =", "k4 X (λ i. ?)");
}

/// A dimension is in the context, so each `?Aₖ` is applied to it too.
#[test]
fn nor_under_a_dimension() {
    four_more_cost_next_to_nothing("f : ℕ → (i : 𝕀) → ℕ\nf a i =", "k5 X (λ q. ?)");
}

/// What the two texts below share. `h p = p 0` and `hT p = E (p 0)` are `where` functions, so a call of one is a solved metavariable's
/// call, and it computes by the boundary that `p`'s type states. The chain of `s0` makes metavariables of type `T` that end as auxiliary definitions at that type.
const TWO_PLACES: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data B : Type 0 where
  tt : B

abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev g : ℕ → ℕ
g n = zero

data E (b : ℕ) : Type 0 where
  e : E b

data Pr (A C : Type 0) : Type 0 where
  pr : A → C → Pr A C

abbrev usei : {A : Type 0} → A → ℕ
usei x = zero

data W {A : Type 0} (w : A → A) : A → Type 0 where
  v0 : (t : A) → W w t
  vs : {t : A} → W w t → W w (w t)

abbrev z0 : {A : Type 0} (w : A → A) (t : A) → W w t
z0 w t = v0 t

abbrev s0 : {A : Type 0} (w : A → A) {t : A} → W w t → W w (w t)
s0 w u = vs u

";

/// Whether every declaration is admitted of the text that has `f`, with `T` and `t0` as given, and `more` declared before it.
fn is_admitted(more: &str, ty: &str, t0: &str) -> bool {
    let text = format!(
        "{TWO_PLACES}{more}f : ℕ → ℕ
f a =
  usei {{A = (T → T) → ℕ}} (λ w.
    let y = s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (z0 w t0)))))))))))))))))) in
    zero)
  where
    h : Path ℕ zero zero → ℕ
    h p = p 0
    hT : Path ℕ zero zero → Type 0
    hT p = E (p 0)
    T : Type 0
    T = {ty}
    t0 : T
    t0 = {t0}
"
    );
    antt_terms::with_large_stack(move |stack| {
        let checked = check_file_with(&text, CheckOptions::on(stack));
        (checked.decls.iter()).all(|d| d.status == Status::Admitted)
    })
}

/// The type `hT p` stands at two places, at one depth, on two variables `p` of one level. At the first it computes to `E (g z)`, by
/// `p`'s type there, which names that place's `z`. Taken for the second, it would name the other `z`, of another type.
#[test]
fn a_call_on_another_variable_of_the_same_level_is_another_call() {
    assert!(is_admitted(
        "",
        "Pr ((z : ℕ) (p : Path ℕ (g z) zero) → hT p) ((z : B) (p : Path ℕ zero zero) → hT p)",
        "pr (λ z p. e) (λ z p. e)"
    ));
}

/// `h` stands at two places as a function, and reads back to a λ whose variable has the type that the place gives it.
#[test]
fn a_call_that_is_a_function_is_read_at_each_place() {
    assert!(is_admitted(
        "data D (b : ℕ) (k : Path ℕ b zero → ℕ) : Type 0 where\n  d : D b k\n\n",
        "Pr ((z : ℕ) → D (g z) h) ((z : B) → D zero h)",
        "pr (λ z. d) (λ z. d)"
    ));
}

/// Whether every declaration is admitted of a text like [`is_admitted`]'s, with `links` links in the chain, each at `{A = T}`, and `local` for `f`'s `where` functions.
fn is_admitted_with(more: &str, links: usize, local: &str) -> bool {
    let chain = format!(
        "{}z0 {{A = T}} w t0{}",
        "s0 {A = T} w (".repeat(links),
        ")".repeat(links)
    );
    let text = format!(
        "{TWO_PLACES}{more}f : ℕ → ℕ
f a =
  usei {{A = (T → T) → ℕ}} (λ w.
    let y = {chain} in
    zero)
  where
{local}"
    );
    antt_terms::with_large_stack(move |stack| {
        let checked = check_file_with(&text, CheckOptions::on(stack));
        (checked.decls.iter()).all(|d| d.status == Status::Admitted)
    })
}

const D: &str = "data D (b : ℕ) (k : Path ℕ b zero → ℕ) : Type 0 where\n  d : D b k\n\n";

const R: &str = "data R : Type 0 where\n  r : (b : ℕ) → (Path ℕ b zero → ℕ) → R\n\n";

/// `Two k` holds `k` at two places, at one depth, under two variables `z` of one level. At the first, `k`'s variable `p` has a type that
/// names that place's `z`.
const TWO_TYPES: &str = "    Two : (Path ℕ zero zero → ℕ) → Type 0
    Two k = Pr ((z : ℕ) → D (g z) k) ((z : B) → D zero k)
";

/// The same in a value.
const TWO_VALUES: &str = "    Two : (Path ℕ zero zero → ℕ) → Pr (ℕ → R) (B → R)
    Two k = pr (λ z. r (g z) k) (λ z. r zero k)
    c : Pr (ℕ → R) (B → R)
    c = Two (λ p. p 0)
";

/// One λ of the value, `λ p. p 0`, stands at two places. By the type that the first place gives `p` it would be written `λ p. g z`, which is
/// right at that place alone: at the second, `z` is another variable, of another type. So that writing is not kept. Where the λ is met
/// again, `p` gets no type, and `λ p. p 0` is written, which is right at every place. (Once, with read-back going by the type, these
/// three were refused.)
#[test]
fn a_function_at_two_places_is_not_written_by_the_type_of_the_first() {
    let types =
        |rest: &str| format!("{TWO_TYPES}{rest}    t0 : T\n    t0 = pr (λ z. d) (λ z. d)\n");
    assert!(is_admitted_with(
        D,
        18,
        &types("    T : Type 0\n    T = Two (λ p. p 0)\n")
    ));
    let h = "    h : Path ℕ zero zero → ℕ\n    h p = p 0\n    T : Type 0\n    T = Two h\n";
    assert!(is_admitted_with(D, 18, &types(h)));
    // inside a constructor's application, which is then written for its place too
    let d2 = format!("{R}data D2 (x : Pr (ℕ → R) (B → R)) : Type 0 where\n  d2 : D2 x\n\n");
    let local = format!("{TWO_VALUES}    T : Type 0\n    T = D2 c\n    t0 : T\n    t0 = d2\n");
    assert!(is_admitted_with(&d2, 60, &local));
}

/// The same under a dimension binder and in a face, which have tables of their own.
#[test]
fn nor_under_a_dimension_binder_or_in_a_face() {
    let under = format!(
        "{TWO_TYPES}    c : Two (λ p. p 0)
    c = pr (λ z. d) (λ z. d)
    T : Type 0
    T = (i : 𝕀) → (Two (λ p. p 0)) [ i = 0 ↦ c | i = 1 ↦ c ]
    t0 : T
    t0 = λ i. c
"
    );
    assert!(is_admitted_with(D, 60, &under));
    let in_a_face = format!(
        "{TWO_VALUES}    T : Type 0
    T = (i : 𝕀) → (Pr (ℕ → R) (B → R)) [ i = 0 ↦ c | i = 1 ↦ c ]
    t0 : T
    t0 = λ i. c
"
    );
    assert!(is_admitted_with(R, 60, &in_a_face));
}

/// A λ, and what is built over it, is written twice at most. `x₀` is a λ, and each `xₖ₊₁ = nd xₖ xₖ` holds the one before twice. Were nothing kept
/// that a place's type had a hand in writing, this would take 2ⁿ steps.
#[test]
fn a_chain_of_constructors_over_a_function_is_written_twice_at_most() {
    let steps = |lets: usize| {
        let links: Vec<String> = (1..=lets)
            .map(|k| format!("  let x{k} = nd x{} x{} in\n", k - 1, k - 1))
            .collect();
        let text = format!(
            "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Tk {{Y : Type 0}} (y : Y) : Type 0 where
  tk : Tk y

data Nd (A : Type 0) : Type 0 where
  nd : A → A → Nd A

abbrev k5 : {{Y : Type 0}} (y : Y) → (Tk y → ℕ) → ℕ
k5 y g = zero

abbrev idf : {{A : Type 0}} → A → A
idf x = x

f : ℕ → ℕ
f a =
  let x0 : ℕ → ℕ = λ u. u in
{}  k5 x{lets} (λ q. idf zero)
",
            links.concat()
        );
        antt_terms::with_large_stack(move |stack| {
            let checked = check_file_with(&text, CheckOptions::on(stack));
            let f = (checked.decls.iter())
                .find(|d| d.name == "f")
                .expect("the text declares it");
            assert_eq!(f.status, Status::Admitted);
            f.steps.elaboration
        })
    };
    let (at_12, at_24) = (steps(12), steps(24));
    assert!(at_24 < 4 * at_12, "{at_12} steps at 12, {at_24} at 24");
}

/// A λ that stands at one place is written by the type of that place, as ever. Here `p 0` fires to `zero`, and `eₙ zero` computes. Left
/// stuck, `eₙ (p 0)` would have its cases read, each of which mentions `eₙ₋₁` twice: 2ⁿ steps. (Where such a λ stands at two places it does
/// take them: `elaborator/s5-metavariables.md`, "With that change".)
#[test]
fn a_function_at_one_place_is_written_by_its_type() {
    let steps = |n: usize| {
        let links: Vec<String> = (1..=n)
            .map(|k| {
                let e = format!("e{}", k - 1);
                format!("  let e{k} : ℕ → ℕ = λ x. elim x [ zero ↦ zero | suc m ↦ add ({e} m) ({e} m) ] in\n")
            })
            .collect();
        let chain = format!(
            "{}z0 {{A = T}} w t0{}",
            "s0 {A = T} w (".repeat(60),
            ")".repeat(60)
        );
        let text = format!(
            "{TWO_PLACES}abbrev add : ℕ → ℕ → ℕ
add x y = x

data DK (b : ℕ) (k : Path ℕ b zero → ℕ) : Type 0 where
  dk : DK b k

f : ℕ → ℕ
f a =
  let e0 : ℕ → ℕ = λ x. x in
{}  let T : Type 0 = DK zero (λ p. e{n} (p 0)) in
  let t0 : T = dk in
  usei {{A = (T → T) → ℕ}} (λ w.
    let y = {chain} in
    zero)
",
            links.concat()
        );
        antt_terms::with_large_stack(move |stack| {
            let checked = check_file_with(&text, CheckOptions::on(stack));
            let f = (checked.decls.iter())
                .find(|d| d.name == "f")
                .expect("the text declares it");
            assert_eq!(f.status, Status::Admitted);
            f.steps.elaboration
        })
    };
    let (at_6, at_14) = (steps(6), steps(14));
    assert!(at_14 < 2 * at_6, "{at_6} steps at 6, {at_14} at 14");
}
