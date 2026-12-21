// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A tuple whose type is not yet determined is put off until the rest of the call is read, and tried again. The refusal
//! of such a try shows no type, so none is read in order to be shown.

use antt_elab::session::{CheckOptions, Status, check_file_with};

/// The elaboration steps of `f`, which is admitted. Under twelve doublings it calls `memd x₁₂ ARGUMENT (λ z (p : ℕ × ℕ). zero)`. The argument is checked
/// against `?A x₁₂`, which only the last argument determines, and `x₁₂`, written out, is a tree of 2¹² leaves.
fn steps_with(before: &str, argument: &str) -> u64 {
    let doublings: Vec<String> = (1..=12)
        .map(|k| format!("  let x{k} = dup x{} in\n", k - 1))
        .collect();
    let text = format!(
        "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev dup : {{A : Type 0}} → A → A × A
dup x = (x , x)

abbrev memd : {{Y : Type 0}} {{A : Y → Type 0}} (y : Y) → A y → ((z : Y) → A z → ℕ) → ℕ
memd y x s = zero

f : ℕ → ℕ
f a =
{before}  let x0 = a in
{}  memd x12 {argument} (λ z (p : ℕ × ℕ). zero)
",
        doublings.concat()
    );
    antt_terms::with_large_stack(move |stack| {
        let checked = check_file_with(&text, CheckOptions::on(stack));
        let f = (checked.decls.iter())
            .find(|d| d.name == "f")
            .expect("the text declares it");
        assert_eq!(f.status, Status::Admitted, "{:?}", f.errors);
        f.steps.elaboration
    })
}

/// The tuple costs little more than a variable of its type in its place. A variable's check is not put off, so no try of it is refused. To read
/// `?A x₁₂` in order to show it is to walk `x₁₂` written out, a tree of 2¹³ − 1 nodes, at each try. So what the tuple costs more than the variable
/// is held under that number. Measured when set: 5,298 steps with the tuple and 2,200 with a variable; with the reading put back, 46,259.
#[test]
fn a_tuple_that_waits_for_its_type_has_no_type_read_to_be_shown() {
    let a_variable = steps_with("  let pair : ℕ × ℕ = (a , a) in\n", "pair");
    let a_tuple = steps_with("", "(a , a)");
    assert!(
        a_tuple < a_variable + (1 << 13),
        "{a_tuple} steps with the tuple, {a_variable} with a variable"
    );
}
