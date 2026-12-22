// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two fields of calls that differ in an argument which the field does not read do not sink every attempt around them.

/// The steps of elaborating `t`. Its hypothesis is compared with a type in which `{d}` is open, behind `before` other arguments.
fn steps(before: usize) -> u64 {
    let (types, a) = ("ℕ → ".repeat(before), "a ".repeat(before));
    let xs: String = (0..before).map(|k| format!("x{k} ")).collect();
    let dear = |f: &str, y: &str| {
        format!(
            "abbrev {f}₀ : {types}ℕ → ℕ\n{f}₀ {xs}y = add big {y}\n\nabbrev {f} : {types}ℕ → ℕ\n{f} {xs}y = {f}₀ {xs}y\n\n"
        )
    };
    let of = |x: &str| {
        let first = format!("(pair a a a a a a a a {x}).0");
        format!("P (f {a}{first}) (g {a}{first})")
    };
    let text = format!(
        "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev add : ℕ → ℕ → ℕ
add zero m = m
add (suc n) m = suc (add n m)

abbrev twice : ℕ → ℕ
twice n = add n n

abbrev big : ℕ
big = twice (twice (twice (twice (twice (twice (twice (twice (twice (suc zero)))))))))

abbrev pair : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
pair a _ _ _ _ _ _ _ b = (a, b)

{}{}data V (n : ℕ) : Type 0 where
  v : V n

axiom P : ℕ → ℕ → Type 0
axiom id : {{A : Type 0}} → A → A
axiom take : {{d : ℕ}} (a : ℕ) → ℕ → {} → V d → ℕ

t : (a c d : ℕ) → {} → V d → ℕ
t a c d p w = take a (id a) p w
",
        dear("f", "y"),
        dear("g", "(suc y)"),
        of("d"),
        of("c")
    );
    antt_terms::with_large_stack(move |stack| {
        let checked = antt_elab::session::check_file(&text, stack);
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(t.status, antt_elab::session::Status::Admitted, "{t:?}");
        t.steps.elaboration
    })
}

/// From 54 arguments on, the allowance of decisions in place runs out inside the walk of `pair`'s.
#[test]
fn the_cost_does_not_jump_where_the_allowance_runs_out() {
    let all: Vec<u64> = (40..70).map(steps).collect();
    assert!(all.iter().all(|&n| n < 3 * all[0]), "{all:?}");
}
