// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `elim` expression takes the variables of its context as they stand: nothing that is in scope where it stands is solved or taken apart.
//! So a case's pattern cannot match a field that the scrutinee's indices tie to such a variable, and an index equation that only such a
//! variable could solve refuses the expression. Each is refused at its own place and for what it is, and only a case that the text could write
//! is called missing. By clauses, with the variable an argument of the function, the same matches are admitted.
//!
//! (Until the compiler of matches was rebuilt, these texts met a known limit of the old one: it could not always
//! tell a missing case from an impossible one, and said so. The file keeps its name, which those pages cite.)

use antt_elab::session::check_file;

const VEC: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\
     data Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n";

/// The first error of `name` in `src`: its kind, and its finding and advice together.
fn said(src: &str, name: &str, stack: antt_terms::StackBudget) -> (String, String) {
    let c = check_file(src, stack);
    let d = c.decls.iter().find(|d| d.name == name).expect("declared");
    let e = d.errors.first().expect("refused");
    let words = format!("{} {}", e.message.finding(), e.advice().unwrap_or_default());
    (format!("{:?}", e.kind), words)
}

/// Every declaration of `src` is admitted.
fn admitted(src: &str, stack: antt_terms::StackBudget) {
    let c = check_file(src, stack);
    assert!(c.stopped.is_none(), "{src}: {:?}", c.stopped);
    for d in &c.decls {
        assert!(d.errors.is_empty(), "{src}: {}: {:?}", d.name, d.errors);
    }
}

/// The index `suc m` ties the field `n` of `cons` to the context's `m`. A constructor's pattern on that field is refused at the pattern, whatever the other
/// cases are, with a written motive too, and nothing is said of a missing case. The last text ties a component of a field to the context's `a`.
#[test]
fn a_constructor_pattern_on_a_field_that_the_context_decides_is_refused_there() {
    antt_terms::with_large_stack(|stack| {
        const AT_VEC: &str = "abbrev f : (m : ℕ) → Vec ℕ (suc m) → ℕ\nf m v";
        const AT_TWO: &str = "abbrev f : (m : ℕ) → Vec ℕ (suc (suc m)) → ℕ\nf m v";
        const BESIDE_LIST: &str = "data List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\
             abbrev f : (m : ℕ) → Vec ℕ (suc m) → ℕ\nf m v";
        const AT_B: &str = "data B (k : ℕ) : Type 0 where\n  b : Vec ℕ (suc k) → B k\nabbrev f : (m : ℕ) → B m → ℕ\nf m v";
        const AT_T: &str = "data Pr : Type 0 where\n  pr : ℕ → ℕ → Pr\ndata T : Pr → Type 0 where\n  t : (q : Pr) → ℕ → T q\n\
             abbrev f : (a x : ℕ) → T (pr a x) → ℕ\nf a x v";
        for (head, elim, decided) in [
            (
                AT_VEC,
                "elim v [ cons {n = zero} x nil ↦ x | cons {n = suc k} x (cons y ys) ↦ y ]",
                "m",
            ),
            // (the field is the inner `cons`'s)
            (
                AT_TWO,
                "elim v [ cons x (cons {n = zero} y nil) ↦ y | cons x (cons {n = suc k} y (cons z zs)) ↦ z ]",
                "m",
            ),
            (AT_VEC, "elim v [ cons {n = zero} x xs ↦ x ]", "m"),
            (
                AT_VEC,
                "elim v [ cons {n = suc k} x nil ↦ x | cons {n = suc k} x (cons y ys) ↦ y ]",
                "m",
            ),
            (BESIDE_LIST, "elim v [ cons {n = zero} x nil ↦ x ]", "m"),
            (AT_B, "elim v [ b (cons {n = zero} x nil) ↦ x ]", "m"),
            (
                AT_B,
                "elim v as (λ w. ℕ) [ b (cons {n = zero} x xs) ↦ x ]",
                "m",
            ),
            (AT_T, "elim v [ t (pr zero y) x ↦ y ]", "a"),
        ] {
            let (kind, words) = said(&format!("{VEC}{head} = {elim}\n"), "f", stack);
            assert_eq!(kind, "TypeMismatch", "{elim}: {words}");
            assert!(
                words.starts_with(&format!(
                    "a constructor pattern stands where the indices have already decided the value `{decided}`"
                )) && words.contains("match on the argument that the value came from"),
                "{elim}: {words}"
            );
            assert!(
                !words.contains("missing") && !words.contains("no case"),
                "{elim}: {words}"
            );
        }
        // by clauses `m` is an argument, and is matched with the vector
        admitted(
            &format!(
                "{VEC}abbrev g : (m : ℕ) → Vec ℕ (suc m) → ℕ\ng zero (cons x nil) = x\ng (suc k) (cons x (cons y ys)) = y\n"
            ),
            stack,
        );
    })
}

/// A pattern that only an equation at the context's variable would allow or rule out: `nil` at `Vec ℕ m`, `zero = m`. The expression is refused for the
/// equation, in the first case that has one, written or left out. The refusal says what to write.
#[test]
fn an_index_equation_at_a_variable_of_the_context_refuses_the_expression() {
    antt_terms::with_large_stack(|stack| {
        for (signature, elim, equation) in [
            (
                "(m : ℕ) → Vec ℕ (suc m) → ℕ",
                "elim v [ cons x nil ↦ x | cons x (cons y ys) ↦ y ]",
                "`0` = `m`",
            ),
            (
                "(m : ℕ) → Vec ℕ (suc (suc m)) → ℕ",
                "elim v [ cons x (cons y nil) ↦ y | cons x (cons y (cons z zs)) ↦ z ]",
                "`0` = `m`",
            ),
            // (the case of `nil` is left out)
            (
                "(m : ℕ) → Vec ℕ m → ℕ",
                "elim v [ cons {n = zero} x xs ↦ x ]",
                "`0` = `m`",
            ),
        ] {
            let src = format!("{VEC}abbrev f : {signature}\nf m v = {elim}\n");
            let (kind, words) = said(&src, "f", stack);
            assert_eq!(kind, "IndexEquationNotSolved", "{elim}: {words}");
            assert!(
                words.starts_with(&format!("cannot solve the index equation {equation}"))
                    && words.contains(
                        "all that is in scope at an `elim` expression is bound outside the match"
                    )
                    && words.contains(
                        "write a function by clauses, with the index's variable as an argument"
                    ),
                "{elim}: {words}"
            );
        }
        admitted(
            &format!(
                "{VEC}abbrev h : (m : ℕ) → Vec ℕ (suc m) → ℕ\nh zero (cons x nil) = x\nh (suc k) (cons x (cons y ys)) = y\n"
            ),
            stack,
        );
    })
}

/// Where the field is tied to nothing of the context, a case that is left out is missing, and the refusal shows it. In the first text the field is tied to
/// another field. In the second a name is a constructor of two types: `Vec`'s `cons` names `n` in an index, and `L`'s, which is the one matched, does not.
#[test]
fn a_case_that_is_left_out_is_missing() {
    antt_terms::with_large_stack(|stack| {
        for (rest, case) in [
            (
                "data P : Type 0 where\n  p : {n : ℕ} → Vec ℕ n → P\nabbrev f : P → ℕ\nf v = elim v [ p (cons {n = zero} x xs) ↦ x ]\n",
                "p nil ↦ …",
            ),
            (
                "data L : ℕ → Type 0 where\n  cons : {n : ℕ} → Vec ℕ n → L (suc zero)\nabbrev f : L (suc zero) → ℕ\n\
                 f v = elim v [ cons {n = zero} xs ↦ zero ]\n",
                "cons {n = suc ",
            ),
        ] {
            let (kind, words) = said(&format!("{VEC}{rest}"), "f", stack);
            assert_eq!(kind, "MissingCases", "{words}");
            assert!(
                words.starts_with("no case of the `elim` covers ") && words.contains(case),
                "{words}"
            );
        }
    })
}

/// With a written motive no case is ruled out by an index, so every constructor has a case. The one that is left out is told before the patterns are read.
#[test]
fn with_a_written_motive_every_constructor_has_a_case() {
    antt_terms::with_large_stack(|stack| {
        let src = format!(
            "{VEC}data B (k : ℕ) : Type 0 where\n  b : Vec ℕ (suc k) → B k\n  e : B k\nabbrev f : (m : ℕ) → B m → ℕ\n\
             f m v = elim v as (λ w. ℕ) [ b (cons {{n = zero}} x xs) ↦ x ]\n"
        );
        let (kind, words) = said(&src, "f", stack);
        assert_eq!(kind, "MissingCases", "{words}");
        assert!(
            words.starts_with(
                "an `elim … as` has a case for every constructor of `B`, and none is written for `e`"
            ),
            "{words}"
        );
    })
}

/// `t3` is impossible at `T (a + b) zero`, behind an equation that is stuck. No case is refuted past a stuck equation, so the expression is refused for that
/// equation. By clauses, at a variable in the sum's place, the match is admitted.
#[test]
fn a_case_hidden_behind_a_stuck_equation_is_told_so() {
    antt_terms::with_large_stack(|stack| {
        let src = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\
             infixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\
             data T : ℕ → ℕ → Type 0 where\n  t3 : {m n : ℕ} → T (suc m) (suc n)\n  t3z : {m n : ℕ} → T m n\n\
             abbrev f : (a b : ℕ) → T (a + b) zero → ℕ\nf a b v = elim v [ t3z ↦ zero ]\n\
             abbrev c : (a : ℕ) → T a zero → ℕ\nc a t3z = zero\n";
        let (kind, words) = said(src, "f", stack);
        assert_eq!(kind, "IndexEquationNotSolved", "{words}");
        assert!(
            words.starts_with("cannot solve the index equation `suc m` = `a + b`")
                && words.contains("in the case `t3 {m = m} {n = n}`"),
            "{words}"
        );
        let c = check_file(src, stack);
        let by_clauses = c.decls.iter().find(|d| d.name == "c").expect("declared");
        assert!(by_clauses.errors.is_empty(), "{:?}", by_clauses.errors);
    })
}
