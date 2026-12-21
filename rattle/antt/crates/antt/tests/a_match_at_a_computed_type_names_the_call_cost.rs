// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: two functions that match at a type which a recursion over a list computes are compared in steps that grow in a line with the list.

use antt_elab::session::{Status, check_file};

fn kernel_steps(mark: &str, line: &str, n: usize) -> u64 {
    let tag = |name: &str| {
        format!(
            "{mark}{name} : (xs : List) → Choice xs → ℕ\n{line}{name} nil c = zero\n{name} (cons x xs) (inl a) = zero\n{name} (cons x xs) (inr c) = suc ({name} xs c)\n\n"
        )
    };
    let all = line.replace('\n', " one other\n");
    let src = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata List : Type 0 where\n  nil : List\n  cons : ℕ → List → List\n\n\
         data Or (A B : Type 0) : Type 0 where\n  inl : A → Or A B\n  inr : B → Or A B\n\n\
         {mark}Choice : List → Type 0\nChoice nil = ℕ\nChoice (cons x xs) = Or ℕ (Choice xs)\n\n{}{}\
         abbrev long : ℕ → List\nlong x = {}nil{}\n\n\
         t : (P : ℕ → Type 0) (x : ℕ) (c : Choice (long x)) → P (one (long x) c) → P (other (long x) c)\n{all}t P x c p = p\n",
        tag("one"),
        tag("other"),
        "cons (suc x) (".repeat(n),
        ")".repeat(n),
    );
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = c.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
        d.steps.kernel
    })
}

#[test]
fn two_matches_at_a_computed_type_are_compared_in_a_line_with_the_list() {
    for (mark, line) in [("abbrev ", ""), ("", "unfolding Choice\n")] {
        let (short, long) = (kernel_steps(mark, line, 100), kernel_steps(mark, line, 400));
        assert!(
            long < 5 * short,
            "kernel steps with `{mark}Choice`: {short} at 100 elements, {long} at 400; they should grow in a line"
        );
    }
}
