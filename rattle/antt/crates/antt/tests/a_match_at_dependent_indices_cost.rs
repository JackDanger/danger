// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: a match at a family with many indices whose types name one earlier index. Each is carried along that index's equation alone (matches §9.2).
//! Carried along all the earlier equations, the cost triples with each index.

use antt_elab::session::{Status, check_file};

fn steps(indices: usize, stack: antt_terms::StackBudget) -> u64 {
    let each = |one: &dyn Fn(usize) -> String| (0..indices).map(one).collect::<String>();
    let (types, binders) = (
        each(&|_| " Fin n →".into()),
        each(&|k| format!(" (i{k} : Fin n)")),
    );
    let (names, next) = (
        each(&|k| format!(" i{k}")),
        each(&|k| format!(" (fs i{k})")),
    );
    let (firsts, blanks) = (each(&|_| " fz".into()), each(&|_| " _".into()));
    let text = format!(
        "data N : Type 0 where\n  z : N\n  s : N → N\n\
         data Fin : N → Type 0 where\n  fz : {{n : N}} → Fin (s n)\n  fs : {{n : N}} → Fin n → Fin (s n)\n\
         data D : (n : N) →{types} Type 0 where\n  mz : (n : N) → D (s n){firsts}\n  mk : (n : N){binders} → D n{names} → D (s n){next}\n\
         f : (n : N){binders} → D n{names} → N\nf _{blanks} (mz m) = z\nf _{blanks} (mk m{blanks} d) = s (f _{blanks} d)\n"
    );
    let checked = check_file(&text, stack);
    let f = checked.decls.last().expect("f");
    assert_eq!(f.status, Status::Admitted, "{f:?}");
    f.steps.elaboration + f.steps.kernel
}

#[test]
fn twice_the_indices_cost_under_five_times_the_steps() {
    antt_terms::with_large_stack(|stack| {
        let (small, large) = (steps(4, stack), steps(8, stack));
        assert!(
            large < 5 * small,
            "{large} steps at 8 indices, {small} at 4"
        );
    });
}
