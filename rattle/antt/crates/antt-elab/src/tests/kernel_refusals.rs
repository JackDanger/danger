// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The words and the place of what the kernel refuses in a core text, which the rules give on values (`values/denied.rs`).

const PRE: &str =
    "data N : Type 0 where\n  z : N\n  s : N → N\n\ndata B : Type 0 where\n  t : B\n\n";

/// The text at which `text` is refused, to the end of its line, and the words.
fn refused(text: &str) -> (String, String) {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        let mut session = crate::session::kernel::core_session(stack);
        let e = session.load(&src).expect_err("it is refused");
        let rest = &src[e.span.expect("a place").0..];
        (rest.lines().next().expect("a line").into(), e.message)
    })
}

/// Of equal texts the one is blamed that is refused.
#[test]
fn the_place_goes_by_position() {
    for (text, at) in [
        (
            "axiom g : (N → N) → (B → N) → N\n\nbad : N\nbad = g (λ x. x) (λ x. x) -- 1\n",
            "x) -- 1",
        ),
        (
            "bad : (N → B → N) → (N → N) → N → N\nbad = λ f g a. f (g a) a -- 2\n",
            "a -- 2",
        ),
        (
            "bad : Type 1\nbad = let x : Type 0 = Type 0 in N\n",
            "Type 0 in N",
        ),
        ("axiom bad : Path N z N -- 4\n", "N -- 4"),
        (
            "axiom bad : (P : N → N → Type 0) → P z (P z) -- 5\n",
            "P z) -- 5",
        ),
        ("axiom bad : (i : 𝕀) → Sub N [i = 0 ↦ N] → N\n", "N] → N"),
        (
            "bad : (n : N) → ((i : 𝕀) → N) → (x : n) → N\nbad = λ n f x. n\n",
            "n) → N",
        ),
    ] {
        let (found, said) = refused(text);
        assert_eq!(found, at, "{said}");
    }
}

/// A dimension has the name that its line or tube gives it, and an equivalence its level.
#[test]
fn what_is_shown_is_named_as_in_the_text() {
    for (text, shown) in [
        (
            "bad : (A : Type 0) → ((i : 𝕀) → A) → A → A\nbad = λ A p a. coe 0 1 (k. p k) a\n",
            "`p k` has type `A`",
        ),
        (
            "bad : (a : N) (p q : Path N a a) (i j : 𝕀) → N\n\
             bad = λ a p q (i j : 𝕀). hcom 0 1 N [i = 1 ∧ j = 1 ↦ x. a | i = 0 ↦ k. p @ k | j = 0 ↦ k. q @ k] a\n",
            "`q @ k` versus `p @ k`",
        ),
        (
            "bad : (A : Type 1) → A → 𝕀 → Type 1\nbad = λ A a (i : 𝕀). V i A A a\n",
            "expected to have type `Prim.Equiv {1} A A`",
        ),
        (
            "bad : (φ : 𝔽) (A : Type 0) → ([φ] → A) → [φ] → A\nbad = λ (φ : 𝔽) A u. λ [φ]. u * φ\n",
            "`u *` is applied to an argument",
        ),
    ] {
        let said = refused(text).1;
        assert!(said.contains(shown), "{said}");
    }
}

/// A place that lies very deep is found in one walk.
#[test]
fn a_deep_fault_is_walked_to_once() {
    let (open, close) = ("s (".repeat(100_000), ")".repeat(100_000));
    let (at, said) = refused(&format!("bad : N\nbad = {open}t\n  {close}\n"));
    assert_eq!(at, "t", "{said}");
}

/// So is one in a record type of very many fields.
#[test]
fn a_wide_record_type_is_walked_once() {
    let fields = String::from_iter((0..30_000).map(|k| format!("f{k} : N; ")));
    let (at, said) = refused(&format!("bad : Type 0\nbad = {{{fields}last : z}}\n"));
    assert_eq!(at, "z}", "{said}");
}

/// A no of what the rules take is a bug in antt; of a kind that is not theirs nothing is said.
#[test]
fn a_no_of_what_the_rules_take_is_a_bug() {
    use antt_terms::ErrorKind::{IllSorted, Internal, InvalidSignature, TypeMismatch};
    for (text, kind, told) in [
        ("good : N\ngood = s z\n", TypeMismatch, Some(Internal)),
        ("good : N\ngood = s z\n", IllSorted, None),
        ("bad : N\nbad = N\n", TypeMismatch, Some(TypeMismatch)),
        ("bad : N\nbad = t\n", TypeMismatch, None),
        (
            "data D : Type 0 where\n  d : N → D\n",
            InvalidSignature,
            Some(Internal),
        ),
        (
            "record R : Type 0 where\n  f : N\n",
            TypeMismatch,
            Some(Internal),
        ),
        ("record R : Type 0 where\n  f : N\n", IllSorted, None),
    ] {
        let found = antt_terms::with_large_stack(move |stack| {
            let mut session = crate::session::kernel::core_session(stack);
            session.load(PRE).expect("the two types");
            session.scoped(text, |g, all, _| {
                crate::session::kernel::words(g, &all[0], kind).map(|it| it.kind)
            })
        });
        assert_eq!(found, told, "{text} {kind:?}");
    }
}
