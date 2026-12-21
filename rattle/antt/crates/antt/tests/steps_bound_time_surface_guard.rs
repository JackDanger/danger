// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The limits bound a task's TIME, for SURFACE texts. Each text here stays inside its step limit and
//! invites a checker to go over something long, again and again, for no step. Elaboration and the kernel admit each, and soon.
//!
//! The texts under `steps_bound_time/` are made by a generator for a step limit of
//! 1,000,000. Which loop each is for is said at its name below. p5, p13 and p15 were changed by hand so that
//! their loops still run: a last argument wants the types, and `K` names every earlier field.
//! p5's large text is one level deeper since no spine is copied.

use antt_elab::session::{CheckOptions, Status, check_file_with};
use antt_terms::store::Limits;

fn numeral(k: usize) -> String {
    format!("({}zero{})", "suc (".repeat(k), ")".repeat(k))
}

/// Under a limit of 1,000,000 steps elaboration and the kernel admit `test`, and soon.
fn admitted_soon(what: &'static str, src: String) {
    antt_terms::with_large_stack(move |stack| {
        let limits = Limits::on(stack).with_max_steps(1_000_000);
        let began = std::time::Instant::now();
        let checked = check_file_with(&src, CheckOptions::under(limits));
        let took = began.elapsed();
        assert!(
            took.as_secs() < 30,
            "[needs a calm machine] {what}: {took:?}"
        );
        let d = (checked.decls.iter().find(|d| d.name == "test"))
            .unwrap_or_else(|| panic!("`test` is not in the report: {:?}", checked.stopped));
        assert_eq!(d.status, Status::Admitted, "{what}: {:?}", d.errors);
    })
}

/// A chain of 2^d projections on a call of a variable (on the variable itself it is one node), made by three copies of one recursion, and compared at
/// the 2^k leaves of a tree whose leaves each carry their own path, so that no two are one judgment.
fn projections(d: usize, k: usize) -> String {
    let go = |n: &str| {
        format!(
            "abbrev {n} : (n : ℕ) (A : Type 0) → T n A → A\n{n} zero A x = x.f\n{n} (suc n) A x = {n} n A ({n} n (T n A) x)\n\n"
        )
    };
    let tree = |n: &str| {
        format!(
            "abbrev {n} : ℕ → Bits → ℕ → Tree\n{n} zero w v = leaf w v\n{n} (suc n) w v = node ({n} n (o w) v) ({n} n (i w) v)\n\n"
        )
    };
    let (d, k) = (numeral(d), numeral(k));
    [
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nrecord Box (A : Type 0) : Type 0 where\n  f : A\n\n",
        "abbrev T : ℕ → Type 0 → Type 0\nT zero A = Box A\nT (suc n) A = T n (T n A)\n\n",
        "data Bits : Type 0 where\n  e : Bits\n  o : Bits → Bits\n  i : Bits → Bits\n\n",
        "data Tree : Type 0 where\n  leaf : Bits → ℕ → Tree\n  node : Tree → Tree → Tree\n\n",
        &go("go"), &go("go'"), &go("go''"), &tree("tree"), &tree("tree'"),
        "abbrev Goal : ℕ → ℕ → ℕ → Type 0\n",
        &format!("Goal a b c = Id ℕ a b × Id ℕ c b × Id Tree (tree {k} e a) (tree' {k} e c)\n\n"),
        &format!("abbrev test : (x : ℕ → T {d} ℕ) → Goal (go {d} ℕ (x zero)) (go' {d} ℕ (x zero)) (go'' {d} ℕ (x zero))\n"),
        "test x = (refl, refl, refl)\n",
    ]
    .concat()
}

#[test]
fn a_long_chain_of_projections_compared_again_and_again_is_admitted_soon() {
    admitted_soon("projections", projections(8, 8));
    admitted_soon("projections", projections(13, 13));
}

macro_rules! pair {
    ($family:literal, $what:literal) => {
        (
            concat!($family, ": ", $what),
            include_str!(concat!("steps_bound_time/", $family, "-small.antt")),
            include_str!(concat!("steps_bound_time/", $family, "-large.antt")),
        )
    };
}

#[test]
fn the_red_teams_texts_are_admitted_soon() {
    for (what, small, large) in [
        pair!(
            "p5",
            "a chain of projections, a path applied and an argument, which wants the types: the prefix is read again at every frame"
        ),
        pair!("p7", "a chain of path applications"),
        pair!(
            "p13",
            "six projections, each of the last of 63 fields: two short loops, one inside the other"
        ),
        pair!("p15", "projections out of a record of 500 parameters"),
        pair!("p18", "applications of extension types of 63 dimensions"),
        pair!("l1", "a reference at 400 levels"),
        pair!("l3", "24 levels, each the maximum of 24"),
        pair!("l4", "one level, the maximum of 300"),
        pair!("l6", "a universe at the maximum of 100 levels"),
    ] {
        admitted_soon(what, small.into());
        admitted_soon(what, large.into());
    }
}
