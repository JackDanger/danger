// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An error's words show a closed number in digits (docs/elaborator/s4-bidirectional-rules.md, "A number is
//! shown as it is read"). These texts go the whole way: source in, the refusal's words out.

use antt_elab::session::{CheckOptions, Status, check_file_with};

const NUMBERS: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";

/// What the one refusal of `text`, checked after [`NUMBERS`], says.
fn refusal(text: &str) -> String {
    let src = format!("{NUMBERS}{text}");
    antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions::on(stack);
        let checked = check_file_with(&src, opts);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let refused: Vec<_> = (checked.decls.iter())
            .filter(|d| d.status != Status::Admitted)
            .collect();
        let [one] = refused[..] else {
            panic!("{} declarations are refused", refused.len())
        };
        one.errors.first().expect("an error").words().into_owned()
    })
}

/// Written out, the two numbers are alike for their first 2,730 constructors, and every display cuts them
/// long before that.
#[test]
fn two_numbers_that_differ_by_one_are_told_apart() {
    let said = refusal("abbrev wrong : Id ℕ 2731 2730\nwrong = refl\n");
    assert!(said.contains("2731") && said.contains("2730"), "{said}");
    assert!(!said.contains("suc"), "{said}");
    assert!(said.len() < 1_000, "{} bytes", said.len());
}

#[test]
fn the_zero_is_shown_as_0_and_an_open_term_by_its_constructors() {
    let said = refusal("abbrev wrong : (n : ℕ) → Id ℕ (suc (suc n)) zero\nwrong n = refl\n");
    assert!(said.contains("suc (suc n)"), "{said}");
    assert!(said.contains("(suc (suc n)) 0"), "{said}");
    assert!(!said.contains("zero"), "{said}");
}

/// One message does not show a number in two ways: what its two sides compute to is shown as the sides are.
#[test]
fn what_the_two_sides_compute_to_is_shown_in_digits_too() {
    let said = refusal(
        "data Eq (A : Type 0) (x : A) : A → Type 0 where\n  refl : Eq A x x\n\n\
         abbrev plus : ℕ → ℕ → ℕ\nplus zero m = m\nplus (suc n) m = suc (plus n m)\n\n\
         abbrev wrong : Eq ℕ (plus 2 2) 5\nwrong = refl\n",
    );
    assert!(
        said.starts_with(
            "computed as far as they go, the two indices are `4` (the constructor's) and `5` (the expected type's): this `refl` lands at index `plus 2 2` (position 1) but the expected type `Eq ℕ (plus 2 2) 5` has `5` there"
        ),
        "{said}"
    );
}

/// A known fault: a goal showed `131072`, and antt read no numeral past 65,536.
#[test]
fn a_large_number_that_a_goal_shows_is_read() {
    let src = format!(
        "{NUMBERS}abbrev plus : ℕ → ℕ → ℕ\nplus zero m = m\nplus (suc n) m = suc (plus n m)\n\n\
         abbrev big : ℕ → ℕ\nbig zero = 1\nbig (suc n) = plus (big n) (big n)\n\n\
         abbrev most : ℕ\nmost = 40000\n\nshown : Id ℕ (plus most 30000) 0\nshown = ?\n\nread : Id ℕ (big 17) 131072\nread = refl\n"
    );
    antt_terms::with_large_stack(move |stack| {
        let checked = check_file_with(&src, CheckOptions::on(stack));
        let of = |name: &str| checked.decls.iter().find(|d| d.name == name).expect(name);
        assert_eq!(
            of("shown").goals[0].computed.as_deref(),
            Some("Id ℕ 70000 0")
        );
        assert_eq!(of("read").status, Status::Admitted);
    });
}
