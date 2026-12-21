// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: a function by clauses does not pay for the SIZE, unfolded, of the types that stand in its context.
//!
//! With `a1 = U` and `a(k+1) = a(k) → a(k)` the type `aN` is N definitions long as written and 2ᴺ nodes wide unfolded. At each
//! split the clause compiler asks of every other variable of the context whether its type is a pretype
//! (matches §15). If that question unfolds the type, it walks it as a tree: 65,886 elaboration steps at
//! N = 16 and 1,048,934 at N = 20 for a function of two clauses with one such variable beside the argument that it splits. Steps are antt's
//! deterministic count.

use antt_elab::session::{CheckOptions, Checked, Status, check_file_with};

/// `a1` to `aN`, then `rest`.
fn over_the_chain(n: usize, rest: &str) -> String {
    let mut src = "record U : Type 0 where\n\nabbrev a1 : Type 0\na1 = U\n\n".to_string();
    for k in 1..n {
        src += &format!("abbrev a{} : Type 0\na{} = a{k} → a{k}\n\n", k + 1, k + 1);
    }
    src + &rest.replace("aN", &format!("a{n}"))
}

fn checked(src: &str, stack: antt_terms::StackBudget) -> Checked {
    let checked = check_file_with(src, CheckOptions::on(stack));
    assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
    let amiss = (checked.decls.iter()).find(|d| d.status != Status::Admitted);
    assert!(amiss.is_none(), "{amiss:?}");
    checked
}

/// All the steps of the declaration `name`: the elaborator's, the kernel's, and those of what was generated for it.
fn steps_of(checked: &Checked, name: &str) -> u64 {
    let found = checked.decls.iter().find(|d| d.name == name);
    let d = found.unwrap_or_else(|| panic!("no declaration {name}"));
    d.steps.elaboration + d.steps.kernel + d.steps.generated
}

const NAT: &str = "data N : Type 0 where\n  z : N\n  s : N → N\n\n";

#[test]
fn a_split_beside_a_variable_of_a_long_chains_type_does_not_walk_the_type() {
    antt_terms::with_large_stack(|stack| {
        let g = format!("{NAT}g : (f : aN) → N → N\ng f z = z\ng f (s n) = n\n");
        let at = |n: usize| steps_of(&checked(&over_the_chain(n, &g), stack), "g");
        let (short, long) = (at(8), at(24));
        assert!(
            long < 2 * short,
            "{long} steps at a chain of 24 links, {short} at 8: the type is walked unfolded again"
        );
    });
}

/// What that rests on: a definition's body is a term, and no pretype is one. Each of these is
/// refused, and for that reason.
#[test]
fn no_definition_denotes_a_pretype() {
    antt_terms::with_large_stack(|stack| {
        for (sort, body) in [
            ("Type 0", "(i : 𝕀) → N"),
            ("Type 0", "(φ : 𝔽) → N"),
            ("Type 0", "(φ : 𝔽) → [ φ ] → N"),
            ("Type 0", "𝕀"),
            ("Type 0", "𝔽"),
            ("Type 1", "(i : 𝕀) → Type 0"),
            ("Type 0", "((i : 𝕀) → N) → N"),
            ("Type 0", "(i : 𝕀) → (N [ i = 0 ↦ z ])"),
            ("Type 0 → Type 0", "λ A. (i : 𝕀) → A"),
            // (a definition's own TYPE may be a pretype; what it returns is a term all the same)
            ("(i : 𝕀) → Type 0", "λ i. N [ i = 0 ↦ z ]"),
            ("(i : 𝕀) → Type 0", "λ i. (j : 𝕀) → N"),
        ] {
            let src = format!("{NAT}abbrev p : {sort}\np = {body}\n");
            let checked = check_file_with(&src, CheckOptions::on(stack));
            let found = checked.decls.iter().find(|d| d.name == "p");
            let p = found.unwrap_or_else(|| panic!("no report of p = {body}"));
            assert_ne!(p.status, Status::Admitted, "p : {sort} = {body}");
            let said = p.errors.first().map(|e| e.message.finding());
            let said = said.unwrap_or_default();
            assert!(
                said.starts_with("this is a pretype, not a term")
                    || said.starts_with("`𝕀`, `𝔽` and `[φ]` are not types"),
                "p : {sort} = {body} is refused for another reason: {said}"
            );
        }
    });
}
