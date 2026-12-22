// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Conversion does not apply the waiting eliminators anew at each layer: past its last attempt, and where they wait on one of two definitions' calls.

/// The kernel's steps on `f n a ≡ f n b`, where each `f` takes apart what the one before gives, and the first drops its argument.
fn steps(n: usize) -> u64 {
    let links: String = (0..n)
        .map(|k| format!("abbrev f{0} : ℕ → ℕ\nf{0} x = same (f{k} x)\n\n", k + 1))
        .collect();
    let text = format!(
        "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev same : ℕ → ℕ
same zero = zero
same (suc n) = suc n

abbrev f0 : ℕ → ℕ
f0 x = zero

{links}axiom P : ℕ → Type 0

t : (a b : ℕ) → P (f{n} a) → P (f{n} b)
t a b p = p
"
    );
    antt_terms::with_large_stack(move |stack| {
        let checked = antt_elab::session::check_file(&text, stack);
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(t.status, antt_elab::session::Status::Admitted, "{t:?}");
        t.steps.kernel
    })
}

#[test]
fn twice_the_layers_cost_twice_the_steps() {
    let (short, long) = (steps(400), steps(800));
    assert!(
        2 * long < 5 * short,
        "kernel steps: {short} at 400, {long} at 800"
    );
}

/// Eliminators pile up on one side alone, once 70 wrappers have spent the attempts: the cost is linear, whichever side that is.
#[test]
fn eliminators_on_one_side_alone_cost_alike_both_ways() {
    let wrappers: String = (1..=70)
        .map(|k| format!("abbrev e{k} : Bool → ℕ → ℕ\ne{k} x y = e{} x y\n\n", k - 1))
        .collect();
    let layers: String = (1..=400)
        .map(|k| {
            let before = k - 1;
            format!(
                "abbrev t{k} : Bool → ℕ → ℕ\nt{k} b x = elim b [ tt ↦ elim (t{before} tt x) [ zero ↦ zero | suc n ↦ suc n ] | ff ↦ t{before} ff x ]\n\n"
            )
        })
        .collect();
    let steps = |left: &str, right: &str| {
        let text = format!(
            "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  tt : Bool
  ff : Bool

abbrev e0 : Bool → ℕ → ℕ
e0 x y = y

abbrev t0 : Bool → ℕ → ℕ
t0 b x = zero

{wrappers}{layers}t : (P : ℕ → Type 0) → (a : ℕ) → P ({left}) → P ({right})
t P a p = p
"
        );
        antt_terms::with_large_stack(move |stack| {
            let checked = antt_elab::session::check_file(&text, stack);
            let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
            assert_eq!(t.status, antt_elab::session::Status::Admitted, "{t:?}");
            t.steps.kernel
        })
    };
    let (piled, bare) = ("e70 tt (t400 tt a)", "e70 ff (t400 ff a)");
    let (left, right) = (steps(piled, bare), steps(bare, piled));
    assert!(
        left.max(right) < 20_000,
        "kernel steps: {left} with the eliminators on the left, {right} on the right"
    );
}

/// `even n` against `older (even n)`: the newer call unfolds first, and an eliminator more waits on it at each layer.
#[test]
fn eliminators_that_pile_up_against_another_definition_cost_in_proportion() {
    let steps = |n: usize| {
        let numeral = "(suc ".repeat(n) + "zero" + &")".repeat(n);
        let text = format!(
            "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev older : ℕ → ℕ
older x = x

abbrev flip : ℕ → ℕ
flip zero = suc zero
flip (suc n) = zero

abbrev even : ℕ → ℕ
even zero = suc zero
even (suc n) = flip (even n)

t : (P : ℕ → Type 0) → P (even {numeral}) → P (older (even {numeral}))
t P p = p
"
        );
        antt_terms::with_large_stack(move |stack| {
            let checked = antt_elab::session::check_file(&text, stack);
            let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
            assert_eq!(t.status, antt_elab::session::Status::Admitted, "{t:?}");
            t.steps.kernel
        })
    };
    let (short, long) = (steps(400), steps(800));
    assert!(
        2 * long < 5 * short,
        "kernel steps: {short} at 400, {long} at 800"
    );
}

/// Two eliminators wait on `newer a`, none on `older a`. Both come to `dear a` under those two, and meet there by name: its head form is not computed.
#[test]
fn two_calls_still_meet_by_name_under_the_eliminators() {
    let doubled = "(dbl ".repeat(16) + "(suc zero)" + &")".repeat(16);
    let cases = "as (λ y. ℕ) [ zero ↦ zero | suc n ↦ n ]";
    let text = format!(
        "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev count : ℕ → ℕ → ℕ
count zero x = x
count (suc n) x = count n x

abbrev dear : ℕ → ℕ
dear x = count {doubled} x

abbrev older : ℕ → ℕ
older x = elim (elim (dear x) {cases}) {cases}

abbrev newer : ℕ → ℕ
newer x = dear x

t : (P : ℕ → Type 0) → (a : ℕ) → P (older a) → P (elim (elim (newer a) {cases}) {cases})
t P a p = p
"
    );
    let steps = antt_terms::with_large_stack(move |stack| {
        let checked = antt_elab::session::check_file(&text, stack);
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(t.status, antt_elab::session::Status::Admitted, "{t:?}");
        t.steps.kernel
    });
    assert!(steps < 2_000, "kernel steps: {steps}");
}
