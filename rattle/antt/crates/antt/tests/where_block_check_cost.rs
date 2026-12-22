// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: a clause's `where` block is elaborated, compiled and lifted once, and the check that every written clause holds
//! (docs/elaborator/s6-what-the-kernel-is-asked.md, "`where`-bound functions") checks each of its functions
//! once and names that same function on both sides of the clause's equation. Were a block compiled again for every statement, the
//! price would double with each function of a chain and be multiplied by the number of cases and one for each level of a
//! nest of bare `elim [ … ]`s with blocks. Each test doubles a family's size and asks that the steps no more than treble; one, of a
//! long chain, holds them closer.

const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data C : Type 0 where
  c0 c1 c2 c3 : C
abbrev plus : ℕ → ℕ → ℕ
plus zero m = m
plus (suc n) m = suc (plus n m)
";

/// The elaboration steps of `f`, admitted, in `PRELUDE` followed by `text`.
fn steps_of_f(text: String) -> u64 {
    antt_terms::with_large_stack(move |stack| {
        let src = format!("{PRELUDE}{text}");
        let opts = antt_elab::session::CheckOptions::on(stack);
        let checked = antt_elab::session::check_file_with(&src, opts);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let f = (checked.decls.iter())
            .find(|d| d.name == "f")
            .unwrap_or_else(|| panic!("no declaration f: {:?}", checked.decls));
        assert_eq!(
            f.status,
            antt_elab::session::Status::Admitted,
            "{f:?}\n{src}"
        );
        f.steps.elaboration
    })
}

/// `family` at `n` and at `2 n`.
fn doubles(what: &str, n: usize, family: impl Fn(usize) -> String) {
    let (small, large) = (steps_of_f(family(n)), steps_of_f(family(2 * n)));
    assert!(
        large <= 3 * small,
        "{what}: {small} elaboration steps at {n}, {large} at {}: more than three times as many. Is a `where` block compiled again by the check of a clause, do the two sides of an equation name two copies of a function, or is the kernel asked about a function's body with the earlier ones substituted? See `hand_over` and `kernel_question_term` in the elaborator",
        2 * n
    );
}

#[test]
fn a_chain_of_abbreviations_each_used_twice() {
    doubles("a chain of abbreviations", 12, |m| {
        let mut s = String::from(
            "abbrev f : ℕ → ℕ → ℕ\nf zero y = y\nf (suc n) y = hLAST y\n  where\n  h0 : ℕ → ℕ\n  h0 k = plus n k\n",
        )
        .replace("LAST", &m.to_string());
        for i in 1..=m {
            let p = i - 1;
            s += &format!("  h{i} : ℕ → ℕ\n  h{i} k = plus (h{p} k) (h{p} (suc k))\n");
        }
        s
    });
}

/// Each function's body leaves to inference an implicit argument whose type is another implicit argument (`{A} {x y z : A}`).
/// A kernel question about such a body is asked of its zonk. That zonk once substituted
/// the block's earlier functions too, so each was checked again inside every later one: 43,598 steps at 12 and 178,874 at 24,
/// where it is 17,882 and 34,706 now.
#[test]
fn a_chain_of_proofs_with_an_implicit_typed_by_an_implicit() {
    doubles("a chain of proofs by a polymorphic trans", 12, |m| {
        let mut s = String::from(
            "abbrev trans : {A : Type 0} {x y z : A} → Id A x y → Id A y z → Id A x z\ntrans refl q = q\n\
             abbrev f : (a b : ℕ) → Id ℕ a b → Id ℕ a b\nf a b p = hLAST\n  where\n  h0 : Id ℕ a b\n  h0 = trans p (trans refl refl)\n",
        )
        .replace("LAST", &m.to_string());
        for i in 1..=m {
            let p = i - 1;
            s +=
                &format!("  h{i} : Id ℕ a b\n  h{i} = trans h{p} (trans refl (trans refl refl))\n");
        }
        s
    });
}

/// `m` functions of two clauses each, every one calling the one before.
fn chain_by_clauses(m: usize) -> String {
    let mut s = String::from(
        "abbrev f : ℕ → ℕ → ℕ\nf zero y = y\nf (suc n) y = hLAST y\n  where\n  h0 : ℕ → ℕ\n  h0 zero = n\n  h0 (suc k) = k\n",
    )
    .replace("LAST", &m.to_string());
    for i in 1..=m {
        let p = i - 1;
        s += &format!("  h{i} : ℕ → ℕ\n  h{i} zero = h{p} n\n  h{i} (suc k) = h{p} k\n");
    }
    s
}

#[test]
fn a_chain_of_functions_by_clauses() {
    doubles("a chain of functions by clauses", 12, chain_by_clauses);
}

/// Each function by clauses is spelled by the rule of the declaration's own zonk. That once also zonked,
/// and threw away, the type and body of every function and case lifted so far, so the steps grew with the square of the block's length:
/// 256,670 at 128 and 889,438 at 256, where it is 61,368 and 122,040 now.
#[test]
fn a_long_chain_of_functions_by_clauses() {
    let (small, large) = (
        steps_of_f(chain_by_clauses(128)),
        steps_of_f(chain_by_clauses(256)),
    );
    assert!(
        10 * large <= 23 * small,
        "a chain of functions by clauses: {small} elaboration steps at 128, {large} at 256: more than 2.3 times as many. Is something zonked again for each function lifted before it? See `MetaCxt::zonk_spelled_as_with_aux` in elab/meta.rs"
    );
}

#[test]
fn a_chain_of_functions_that_hand_a_recursive_call_on() {
    doubles(
        "a chain of functions that hand a recursive call on",
        12,
        |m| {
            let mut s = String::from(
            "abbrev f : ℕ → ℕ → ℕ\nf zero y = y\nf (suc n) y = hLAST (λ j. f n j) y\n  where\n  h0 : (ℕ → ℕ) → ℕ → ℕ\n  h0 r zero = r zero\n  h0 r (suc k) = r k\n",
        )
        .replace("LAST", &m.to_string());
            for i in 1..=m {
                let p = i - 1;
                s += &format!(
                    "  h{i} : (ℕ → ℕ) → ℕ → ℕ\n  h{i} r zero = plus (h{p} r n) (h{p} r zero)\n  h{i} r (suc k) = plus (h{p} r k) (h{p} r (suc k))\n"
                );
            }
            s
        },
    );
}

/// `g0 x = elim [ c0 ↦ g1 x c0 | … ] where g1 x = elim [ … ] where …`, `depth` deep, four cases a level.
fn nest(depth: usize) -> String {
    let mut s = String::new();
    for d in 0..=depth {
        let pad = "  ".repeat(d);
        let name = if d == 0 {
            "f".to_string()
        } else {
            format!("g{d}")
        };
        let mark = if d == 0 { "abbrev " } else { "" };
        s += &format!("{pad}{mark}{name} : ℕ → C → ℕ\n");
        if d == depth {
            s += &format!("{pad}{name} x = elim [ c0 ↦ x | c1 ↦ suc x | c2 ↦ zero | c3 ↦ x ]\n");
        } else {
            let next = format!("g{}", d + 1);
            s += &format!(
                "{pad}{name} x = elim [ c0 ↦ {next} x c0 | c1 ↦ {next} (suc x) c1 | c2 ↦ {next} x c3 | c3 ↦ x ]\n{pad}  where\n"
            );
        }
    }
    s
}

#[test]
fn a_nest_of_bare_elims_with_blocks() {
    // (the text itself grows with the square of the depth, by its indentation; the steps do not read that)
    doubles("a nest of bare elims with where blocks", 5, nest);
}

#[test]
fn a_bare_elim_over_a_block() {
    doubles(
        "the functions of a block beneath a bare elim of four cases",
        8,
        |w| {
            let mut s = String::from(
            "abbrev f : ℕ → C → ℕ\nf x = elim [ c0 ↦ hLAST x | c1 ↦ hLAST (suc x) | c2 ↦ h0 x | c3 ↦ x ]\n  where\n  h0 : ℕ → ℕ\n  h0 zero = x\n  h0 (suc k) = k\n",
        )
        .replace("LAST", &w.to_string());
            for i in 1..=w {
                let p = i - 1;
                s += &format!("  h{i} : ℕ → ℕ\n  h{i} zero = h{p} x\n  h{i} (suc k) = h{p} k\n");
            }
            s
        },
    );
}
