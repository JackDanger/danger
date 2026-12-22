// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: a comparison that unfolded two calls for want of a solution begins again once one is found.
//! `g`'s first field decides the blank, and its second is as long as the test makes it.

/// The elaborator's steps on `t`. `LONG` in `text` stands for a function of `depth` nested calls of `f`.
fn steps(text: &str, depth: usize) -> u64 {
    let long = "λ x. f (".repeat(depth) + "λ x. x" + &")".repeat(depth);
    let text = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nrecord Two : Type 0 where\n  first : ℕ\n  rest : ℕ → ℕ\n\n{}",
        text.replace("LONG", &long)
    );
    antt_terms::with_large_stack(move |stack| {
        let checked = antt_elab::session::check_file(&text, stack);
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(t.status, antt_elab::session::Status::Admitted, "{t:?}");
        t.steps.elaboration
    })
}

/// `r` stays open meanwhile, so the rest is not left to the kernel.
#[test]
fn two_blanks_cost_alike_however_long_the_bodies() {
    let text = "\
abbrev g : ((ℕ → ℕ) → ℕ) → ℕ → Two
g f p = record { first = p; rest = LONG }

k : (P : Two → Two → Type 0) → (f : (ℕ → ℕ) → ℕ) → {p q r : ℕ} → P (g f p) (g f q) → Id ℕ r r → ℕ
k P f x y = zero

t : (P : Two → Two → Type 0) → (f : (ℕ → ℕ) → ℕ) → (u v : ℕ) → P (g f u) (g f v) → Id ℕ u u → ℕ
t P f u v x y = k P f x y
";
    assert_eq!(steps(text, 100), steps(text, 1000));
}

#[test]
fn a_level_in_an_argument_costs_alike_however_long_the_body() {
    let text = "\
h {ℓ} : ℕ
h = zero

abbrev g : ((ℕ → ℕ) → ℕ) → ℕ → Two
g f p = record { first = p; rest = LONG }

k {ℓ} : (P : Two → Type 0) → (f : (ℕ → ℕ) → ℕ) → {r : ℕ} → P (g f (h {ℓ})) → Id ℕ r r → ℕ
k P f x y = zero

t : (P : Two → Type 0) → (f : (ℕ → ℕ) → ℕ) → (u : ℕ) → P (g f (h {0})) → Id ℕ u u → ℕ
t P f u x y = k P f x y
";
    assert_eq!(steps(text, 100), steps(text, 1000));
}

/// `r`, which `g` does not use, stays open in each call, so a new run gains nothing. One for each call would cost the square of their number.
#[test]
fn many_calls_that_a_new_run_does_not_help_cost_in_proportion() {
    let at = |calls: usize| {
        let each = |f: &dyn Fn(usize) -> String| (0..calls).map(f).collect::<String>();
        let p = format!("(P : {}Type 0)", each(&|_| "Two → ".into()));
        let text = format!(
            "abbrev g : ((ℕ → ℕ) → ℕ) → ℕ → ℕ → Two\ng f p r = record {{ first = p; rest = LONG }}\n\n\
             k : {p} → (f : (ℕ → ℕ) → ℕ) → {{{}r : ℕ}} → P {}→ Id ℕ r r → ℕ\nk P f x y = zero\n\n\
             t : {p} → (f : (ℕ → ℕ) → ℕ) → (u : ℕ) → P {}→ Id ℕ u u → ℕ\nt P f u x y = k P f x y\n",
            each(&|k| format!("p{k} ")),
            each(&|k| format!("(g f p{k} r) ")),
            each(&|_| "(g f u u) ".into()),
        );
        steps(&text, 100)
    };
    let (few, many) = (at(128), at(1024));
    assert!(many < 12 * few, "{few} steps at 128 calls, {many} at 1,024");
}
