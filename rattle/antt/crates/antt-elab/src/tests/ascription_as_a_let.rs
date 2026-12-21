// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The kernel's ascription is printed as the typed `let` that one writes for it.

use crate::session::{CheckOptions, Checked, MemoryModules, check_with};

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Q (A : Type 0) : Type 0 where
  inc : A → Q A
  glue : (x y : Q A) (i : 𝕀) → Q A [ i = 0 ↦ x | i = 1 ↦ y ]

data Pair : Type 0 where
  mk : ℕ → ℕ → Pair

data Box (A : Type 0) : A → Type 0 where
  box : (a : A) → Box A a

";

fn check(text: &str) -> Checked {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        let modules = &mut MemoryModules(Default::default());
        check_with(&src, "lib.App", modules, options)
    })
}

/// The value that the one goal of `name` shows for the `let`-bound `entry`.
fn value(c: &Checked, name: &str, entry: &str) -> String {
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    let e = (d.goals[0].context.iter()).find(|e| e.name == entry);
    e.expect(entry)
        .value
        .as_ref()
        .expect("a value")
        .glued
        .clone()
}

/// antt ascribes a constructor that is short of its arguments. In parentheses where it is applied.
#[test]
fn an_ascription_is_printed_as_a_typed_let() {
    let c = check(
        "t1 : (a b : Q ℕ) → ℕ
t1 a b = let p = glue a b in ?

t2 : ℕ → ℕ
t2 n = let f = mk n in ?
",
    );
    assert_eq!(
        value(&c, "t1", "p"),
        "(let x : (x : Q ℕ) → (y : Q ℕ) → Path (Q ℕ) x y = λ x y. λ i. glue x y i in x) a b"
    );
    assert_eq!(
        value(&c, "t2", "f"),
        "(let x : ℕ → ℕ → Pair = λ x x'. mk x x' in x) n"
    );
}

/// The `let`'s name steps around a variable in view and a level parameter: a binder cannot be spelled like a level parameter.
#[test]
fn the_lets_name_is_free() {
    let c = check(
        "t3 {x} : (A : Type x) (x' : ℕ) → ℕ
t3 A x' = let f = mk x' in ?

t4 {x} : (A : Type x) (n : ℕ) → ℕ
t4 A n = let f = mk n in ?
",
    );
    assert_eq!(
        value(&c, "t3", "f"),
        "(let x'' : ℕ → ℕ → Pair = λ x'' x3. mk x'' x3 in x'') x'"
    );
    assert_eq!(
        value(&c, "t4", "f"),
        "(let x' : ℕ → ℕ → Pair = λ x' x''. mk x' x'' in x') n"
    );
}

/// The prints are read, and each converts with what it stood for.
#[test]
fn the_print_is_read_back() {
    let c = check(
        "q1 : (a b : Q ℕ) → Box (Path (Q ℕ) a b) (glue a b)
  → Box (Path (Q ℕ) a b) ((let x : (x : Q ℕ) → (y : Q ℕ) → Path (Q ℕ) x y = λ x y. λ i. glue x y i in x) a b)
q1 a b v = v

q2 : (n : ℕ) → Box (ℕ → Pair) (mk n) → Box (ℕ → Pair) ((let x : ℕ → ℕ → Pair = λ x x'. mk x x' in x) n)
q2 n v = v
",
    );
    for name in ["q1", "q2"] {
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        assert!(d.errors.is_empty(), "{name}: {}", d.errors[0].message);
    }
}
