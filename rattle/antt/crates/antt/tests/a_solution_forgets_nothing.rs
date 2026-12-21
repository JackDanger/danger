// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What was computed before a blank was solved is kept, and what waited for the blank is computed once.

const NUMBERS: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

axiom P : ℕ → Type 0

";

/// The steps of elaborating `t`, which is admitted.
fn steps(text: String) -> u64 {
    antt_terms::with_large_stack(move |stack| {
        let checked = antt_elab::session::check_file(&format!("{NUMBERS}{text}"), stack);
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(t.status, antt_elab::session::Status::Admitted, "{t:?}");
        t.steps.elaboration
    })
}

/// One hypothesis is used at a type that is spelled another way, with a blank solved before each use.
#[test]
fn a_further_use_costs_little() {
    let at = |uses: usize| {
        let one = "and (id zero) p (q (again big) p) (";
        steps(format!(
            "\
abbrev add : ℕ → ℕ → ℕ
add zero m = m
add (suc n) m = suc (add n m)

abbrev twice : ℕ → ℕ
twice n = add n n

abbrev again : ℕ → ℕ
again zero = zero
again (suc n) = suc (suc (again n))

abbrev big : ℕ
big = twice (twice (twice (twice (twice (twice (twice (twice (suc zero))))))))

axiom Q : (n : ℕ) → P n → Type 0
axiom q : (n : ℕ) (p : P n) → Q n p
axiom id : {{A : Type 0}} → A → A
axiom and : ℕ → (p : P (again big)) → Q (again big) p → ℕ → ℕ

t : P (twice big) → ℕ
t p = {}zero{}
",
            one.repeat(uses),
            ")".repeat(uses)
        ))
    };
    let (one, twenty) = (at(1), at(20));
    assert!(twenty < 3 * one, "{one} at one use, {twenty} at twenty");
}

/// A chain of `let`s, each of which looks twice at the one before, is computed as far as a blank allows; then the blank is solved.
#[test]
fn what_waited_for_a_blank_is_computed_once() {
    for first in ["x", "(hcom 0 1 x [ ])"] {
        let at = |lets: usize| {
            let link = |k| {
                let x = format!("a{k}");
                format!(
                    "  let a{} = both {} {x} in\n",
                    k + 1,
                    first.replace('x', &x)
                )
            };
            steps(format!(
                "\
abbrev both : ℕ → ℕ → ℕ
both zero m = m
both (suc n) zero = zero
both (suc n) (suc m) = suc m

abbrev f : ℕ → ℕ
f a0 =
{}  a{lets}

data V (n : ℕ) : Type 0 where
  v : V n

axiom g : {{n : ℕ}} → P (f n) → V n → ℕ

t : P (suc zero) → V (suc zero) → ℕ
t p w = g p w
",
                (0..lets).map(link).collect::<String>()
            ))
        };
        let (short, long) = (at(8), at(16));
        assert!(long < 5 * short, "{first}: {short} at 8 lets, {long} at 16");
    }
}
