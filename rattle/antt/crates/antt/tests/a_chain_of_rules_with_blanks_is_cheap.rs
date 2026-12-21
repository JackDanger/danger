// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A chain of `then`, each with a blank for the rest of the program. The blank is split by fields, and six fields name
//! the next blank. That blank is compared with the written program once, if the record of judgments finds the pair again.

use antt_elab::session::{Status, check_file};

const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

record S : Type 0 where
  f0 : ℕ
  f1 : ℕ
  f2 : ℕ
  f3 : ℕ
  f4 : ℕ
  f5 : ℕ
  unread : ℕ

data Res (A : Type 0) : Type 0 where
  ok : A → Res A
  bad : Res A

data Small : ℕ → Type 0 where
  small : Small zero

abbrev M : Type 0 → Type 0
M A = S → Res A × S

abbrev ret : {A : Type 0} → A → M A
ret a s = (ok a, s)

abbrev bind_res : {A B : Type 0} → Res A → (A → M B) → M B
bind_res (ok a) g t = g a t
bind_res bad g t = (bad, t)

abbrev bind : {A B : Type 0} → M A → (A → M B) → M B
bind r g s = bind_res (r s).0 g (r s).1

abbrev Fits : S → Type 0
Fits s = Small s.f0 × Small s.f1 × Small s.f2 × Small s.f3 × Small s.f4 × Small s.f5

abbrev Good : {A : Type 0} → M A → Type 0
Good r = (s : S) → Fits s → Fits (r s).1

then : {A B : Type 0} (r : S → Res A × S) (g : A → S → Res B × S) → Good r → ((a : A) → Good (g a)) → Good (bind r g)
then {A} {B} r g x y s h = by (r s).0 (r s).1 (x s h)
  where
    by : (o : Res A) (t : S) → Fits t → Fits (bind_res o g t).1
    by (ok a) t k = y a t k
    by bad t k = k

";

/// The steps of elaboration and of the kernel for `links` rules over a step whose result has type `result`.
fn steps(result: &str, links: usize) -> [u64; 2] {
    let close = ")".repeat(links);
    let program = format!("{}ret zero{close}", "bind step (λ _. ".repeat(links));
    let proof = format!(
        "{}ret_good ℕ zero{close}",
        "then step _ step_good (λ _. ".repeat(links)
    );
    let text = format!(
        "{PRELUDE}t : (step : M {result}) (step_good : Good step) (ret_good : (A : Type 0) (a : A) → Good (ret a)) → Good {{A = ℕ}} ({program})
t step step_good ret_good = {proof}
"
    );
    steps_of(text)
}

/// The text where each rule gives its rest a hypothesis, which the blank around it may not use, and the step is a sealed definition.
fn under_hypotheses(links: usize) -> String {
    let close = ")".repeat(links);
    let program = format!("{}ret zero{close}", "bind step (λ _. ".repeat(links));
    let proof = format!(
        "{}λ s k. k{close}",
        "knowing step _ step_good (λ a h. ".repeat(links)
    );
    format!(
        "{PRELUDE}step : M ℕ
step s = (ok zero, s)

t : (knowing : (r : M ℕ) (g : ℕ → M ℕ) → Good r → ((a : ℕ) → Small a → Good (g a)) → Good (bind r g)) (step_good : Good step) → Good {{A = ℕ}} ({program})
t knowing step_good = {proof}
"
    )
}

fn steps_of(text: String) -> [u64; 2] {
    antt_terms::with_large_stack(move |stack| {
        let checked = check_file(&text, stack);
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(t.status, Status::Admitted, "{t:?}");
        [t.steps.elaboration, t.steps.kernel]
    })
}

/// Twice the links may cost eight times the steps. Compared at each field instead, a link costs six times the one below.
#[test]
fn twice_the_links() {
    for result in ["ℕ", "S"] {
        let (short, long) = (steps(result, 4), steps(result, 8));
        assert!(
            (0..2).all(|k| long[k] < 8 * short[k]),
            "{short:?} at 4, {long:?} at 8, over {result}"
        );
    }
}

/// The fields wait for their scope until the outermost rule ends. Run one by one, a link costs four times the one below.
#[test]
fn twice_the_links_under_hypotheses() {
    let [short, long] = [4, 8].map(|links| steps_of(under_hypotheses(links)));
    assert!(
        (0..2).all(|k| long[k] < 8 * short[k]),
        "{short:?} at 4, {long:?} at 8"
    );
}

/// Each blank's fields are read from one term, and none of those terms is made a definition.
#[test]
fn what_fields_share_is_written_out() {
    let text = under_hypotheses(24);
    let definitions = antt_terms::with_large_stack(move |stack| {
        let checked = check_file(&text, stack);
        checked.decls.last().expect("t").auxiliary.len()
    });
    assert!(definitions <= 1, "{definitions} definitions");
}
