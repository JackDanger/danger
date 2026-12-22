// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A recursion whose two calls differ in an argument that is built from a variable. A constructor over the same parts is one value, so each call
//! is made once.

use antt_elab::session::{Status, check_file};

const NATURALS: &str = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data L {ℓ} (A : Type ℓ) : Type ℓ where
  nil : L A
  cons : A → L A → L A

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc n + m = suc (n + m)

";

fn numeral(n: usize) -> String {
    (0..n).fold("zero".to_string(), |k, _| format!("(suc {k})"))
}

/// The steps of `t` in `text`, in its elaboration and in the kernel's check together.
fn steps(text: String) -> u64 {
    antt_terms::with_large_stack(move |stack| {
        let c = check_file(&format!("{NATURALS}{text}"), stack);
        let t = c.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
        t.steps.elaboration + t.steps.kernel
    })
}

/// Twice the number: four times the calls, and not a doubling at each unit.
#[track_caller]
fn grows_with_the_square(text: impl Fn(&str, &str) -> String) {
    let at = |n| steps(text(&numeral(n), &numeral(n + 1)));
    let (small, large) = (at(20), at(40));
    assert!(small < 10_000 && large < 5 * small, "{small} {large}");
}

#[test]
fn a_successor_of_a_variable_is_one_value() {
    grows_with_the_square(|n, next| {
        format!(
            "abbrev cnt : ℕ → ℕ → ℕ
cnt zero x = x
cnt (suc n) x = cnt n x + cnt n (suc x)

t : (P : ℕ → Type 0) → ((k : ℕ) → P (cnt {next} k)) → (k : ℕ) → P (cnt {n} k + cnt {n} (suc k))
t P h k = h k
"
        )
    });
}

/// The variable tells the parameter of the first cell's type, and each cell that of the next.
#[test]
fn a_cell_over_a_variable_and_a_list_is_one_value() {
    grows_with_the_square(|n, next| {
        format!(
            "abbrev cnt : ℕ → L ℕ → ℕ → ℕ
cnt zero l x = x
cnt (suc n) l x = cnt n l x + cnt n (cons x l) x

t : (P : ℕ → Type 0) → ((k : ℕ) → P (cnt {next} nil k)) → (k : ℕ) → P (cnt {n} nil k + cnt {n} (cons k nil) k)
t P h k = h k
"
        )
    });
}

/// A long list of a variable on both sides is one value now. It spends the allowance of decisions in place as the walk along two lists did, so the attempt on
/// `wrap` fails late, `ignores` is unfolded, and the two trees of 2¹⁶ calls are never compared.
#[test]
fn a_long_value_that_is_equal_at_sight_spends_what_its_walk_spent() {
    let list = (0..70).fold("nil".to_string(), |l, _| format!("(cons n {l})"));
    let depth = numeral(16);
    let cost = steps(format!(
        "data T : Type 0 where
  leaf : T
  node : T → T → T

abbrev tree : ℕ → ℕ → T
tree x zero = leaf
tree x (suc d) = node (tree (x + x) d) (tree (suc (x + x)) d)

abbrev wrap : L ℕ → ℕ → ℕ → T
wrap xs b d = tree b d

abbrev ignores : T → ℕ
ignores t = zero

t : (P : ℕ → Type 0) (n : ℕ) → P (ignores (wrap {list} zero {depth})) → P (ignores (wrap {list} (suc zero) {depth}))
t P n h = h
"
    ));
    assert!(cost < 10_000, "{cost}");
}
