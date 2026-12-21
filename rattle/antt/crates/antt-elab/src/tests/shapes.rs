// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Texts that are long in one way alone: four times the length takes less than six times the steps and bytes, and less than twelve times the time.

use super::growth::grows_less_than;
use crate::session::Status::{self, *};

const N: &str = "data N : Type 0 where\n  zero : N\n  suc : N → N\n\n";
const PATH: &str = "infix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
    abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a\nrefl {a = a} = λ i. a\n\n";

/// `text` for each number below `n`, which it names as `#`; `@` is the next number.
fn each(n: usize, text: &str) -> String {
    let one = |k: usize| (text.replace('#', &k.to_string())).replace('@', &(k + 1).to_string());
    (0..n).map(one).collect()
}

fn binders(n: usize, body: &str) -> String {
    format!(
        "{N}f : {}N\nf {}= {body}\n",
        "N → ".repeat(n),
        each(n, "x# ")
    )
}

fn dimensions(n: usize, body: &str) -> String {
    let all = each(n, "i# ");
    format!("{N}f : ({all}: 𝕀) → N [ ]\nf = λ {all}. {body}\n")
}

fn lets(n: usize, body: &str) -> String {
    let all = each(n, "  let x@ : N = suc x# in\n");
    format!("{N}f : N → N\nf x0 =\n{all}  {body}\n")
}

fn spine(n: usize, last: &str) -> String {
    let (arrows, args) = ("N → ".repeat(n + 1), "zero ".repeat(n));
    format!("{N}f : ({arrows}N) → N\nf g = g {args}{last}\n")
}

fn tuple(n: usize, part: &str, last: &str) -> String {
    format!(
        "{N}t : {}N\nt = ({}{last})\n",
        "N × ".repeat(n),
        part.repeat(n)
    )
}

fn record(n: usize, last: &str) -> String {
    let (fields, given) = (each(n, "  f# : N\n"), each(n, "f# = zero; "));
    format!(
        "{N}record R : Type 0 where\n{fields}  last : N\n\nr : R\nr = record {{ {given}last = {last} }}\n"
    )
}

fn helpers(n: usize, last: &str) -> String {
    let all = each(n, "    g# : N\n    g# = x\n");
    format!("{N}t : N → N\nt x = g0\n  where\n{all}    h : N\n    h = {last}\n")
}

fn blanks(n: usize, told: &str) -> String {
    let all = each(n, &format!("  let x# : N = _ in{told}\n"));
    format!("{N}{PATH}t : N\nt =\n{all}  zero\n")
}

fn successors(n: usize) -> String {
    format!("{}zero{}", "suc (".repeat(n), ")".repeat(n))
}

macro_rules! in_line {
    ($($name:ident: $small:literal, $want:ident, $text:expr;)*) => {
        $(#[test]
        fn $name() {
            let text: fn(usize) -> String = $text;
            grows_less_than(6, [$small, 4 * $small], $want as Status, text);
        })*
    };
}

in_line! {
    clause_binders: 5_000, Admitted, |n| binders(n, "x0");
    lambdas: 5_000, Admitted, |n| format!("{N}f : {}N\nf = λ {}. x0\n", "N → ".repeat(n), each(n, "x# "));
    dimension_binders: 5_000, Admitted, |n| dimensions(n, "zero");
    a_hole_under_dimension_binders: 2_000, HasHoles, |n| dimensions(n, "?");
    dimension_arguments: 5_000, Admitted, |n| format!("{N}f : (({}: 𝕀) → N [ ]) → N\nf g = g {}\n", each(n, "i# "), "0 ".repeat(n));
    arguments: 5_000, Admitted, |n| spine(n, "zero");
    arguments_and_a_wrong_one: 5_000, Rejected, |n| spine(n, "g");
    named_implicit_arguments: 2_000, Admitted, |n| format!("{N}f : {}N\nf = zero\n\ng : N\ng = f {}\n", each(n, "{a# : N} → "), each(n, "{a# = zero} "));
    a_chain_of_lets: 5_000, Admitted, |n| lets(n, &format!("x{n}"));
    a_blank_under_lets: 5_000, Unsolved, |n| lets(n, "_");
    components: 5_000, Admitted, |n| tuple(n, "zero, ", "zero");
    components_and_a_wrong_one: 5_000, Rejected, |n| tuple(n, "zero, ", "Type 0");
    fields: 2_000, Admitted, |n| record(n, "zero");
    fields_and_a_wrong_one: 2_000, Rejected, |n| record(n, "Type 0");
    where_functions: 1_000, Admitted, |n| helpers(n, "x");
    solved_blanks: 3_000, Admitted, |n| blanks(n, " let e# : x# ≡ zero = refl in");
    open_blanks: 500, Unsolved, |n| blanks(n, "");
    constructor_calls: 5_000, Admitted, |n| format!("{N}t : N\nt = {}\n", successors(n));
    two_numbers_that_differ: 5_000, Rejected, |n| format!("{N}{PATH}t : {} ≡ {}\nt = refl\n", successors(n), successors(n + 1));
    parameters_of_a_block: 2_000, Admitted, |n| format!("{N}mod _ {}where\n  g : N\n  g = a0\n", each(n, "(a# : N) "));
    parameters_of_a_data_type: 1_000, Admitted, |n| format!("{N}data D {}: Type 0 where\n  d : D {}\n", each(n, "(a# : N) "), each(n, "a# "));
    level_parameters: 1_000, Admitted, |n| format!("abbrev f {{{}}} : Type ({1}0) → Type ({1}0)\nf A = A\n", each(n, "l# "), each(n, "l# ⊔ "));
    disjuncts: 5_000, Admitted, |n| format!("{N}f : (i : 𝕀) → N [ ]\nf = λ i. hcom 0 1 zero [ {}i = 0 ↦ j. zero ]\n", "i = 0 ∨ ".repeat(n));
    declarations: 1_000, Admitted, |n| format!("{N}f0 : N\nf0 = zero\n{}", each(n, "f@ : N\nf@ = suc f#\n"));
    abbreviations_that_unfold_in_turn: 1_000, Admitted, |n| format!("{N}{PATH}abbrev f0 : N\nf0 = zero\n{}t : f{n} ≡ zero\nt = refl\n", each(n, "abbrev f@ : N\nf@ = f#\n"));
    refused_declarations: 250, Rejected, |n| format!("{N}{}", each(n, "f# : N\nf# = Type 0\n"));
}
