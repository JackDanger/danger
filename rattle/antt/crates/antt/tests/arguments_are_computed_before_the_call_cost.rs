// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guards for the evaluator's policy on arguments: a call's arguments are computed before the call.
//!
//! The evaluator's shortcuts go by the identity of values, and an argument that waited would hide its value's identity. The first six tests hold
//! texts that are a line in their size because arguments are computed, and that go to 2ⁿ or out of stack under rules that let some arguments
//! wait: the first three where the arguments of a call of a definition wait, the next three where a recursive call handed on as an argument
//! waits. The last test holds that a call which nothing reads is not made.
//!
//! The texts are built here and are no fixtures: other tests normalize every definition of a fixture.

use antt_elab::session::{CheckOptions, Status, check_file_with};

/// The elaboration and kernel steps of `t` in `PRELUDE` and then `src`; `t` must be admitted.
fn steps_of_t(src: &str) -> (u64, u64) {
    let src = format!("{PRELUDE}\n{src}");
    antt_terms::with_large_stack(move |stack| {
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
            .select("nat")
            .expect("nat is offered");
        let checked = check_file_with(
            &src,
            CheckOptions {
                natives,
                ..CheckOptions::on(stack)
            },
        );
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let d = (checked.decls.iter()).find(|d| d.name == "t").expect("t");
        assert_eq!(
            d.status,
            Status::Admitted,
            "{src}: {:?}",
            d.errors.first().map(|e| e.message.finding())
        );
        (d.steps.elaboration, d.steps.kernel)
    })
}

/// `pick` is an if-then-else that is a function.
const PRELUDE: &str = "from Prim.Native.Nat use ℕ, zero, suc, ◌+◌, ◌/◌

data Bool : Type 0 where
  true false : Bool

abbrev pick : Bool → ℕ → ℕ → ℕ
pick true x y = x
pick false x y = y

abbrev same : ℕ → ℕ
same x = x
";

/// The kernel's steps for `text` with `N` replaced by 20 and by 40 are a line in `N`.
fn is_a_line(text: &str) {
    let at = |n: u64| steps_of_t(&text.replace('N', &n.to_string())).1;
    let (small, large) = (at(20), at(40));
    assert!(large < 3 * small && large < 5_000, "{small} {large}");
}

/// Each level calls the level beneath twice, at one argument. The argument is computed, equal closed data is one value, and the
/// second call is found among those remembered.
#[test]
fn two_calls_at_one_computed_argument_are_one_call() {
    is_a_line(
        "abbrev wrap : (ℕ → ℕ) → ℕ → ℕ
wrap k s = k s

abbrev later : ℕ → ℕ → ℕ
later zero b = b
later (suc a) b = b

abbrev f : ℕ → ℕ → ℕ
f zero a = a
f (suc n) a = later (wrap (f n) (elim a [ zero ↦ 1 | suc m ↦ m ])) (wrap (f n) (elim a [ zero ↦ 1 | suc m ↦ m ]))

t : Id ℕ (f N 5) 1
t = refl
",
    );
}

/// A native operation on what a projection computes to a literal is computed at once, so the `elim` on it takes one case.
#[test]
fn a_native_operation_on_a_computed_projection_is_computed() {
    is_a_line(
        "abbrev f : ℕ → ℕ × ℕ → ℕ
f zero p = p.0
f (suc n) p = elim (p.0 / 2) [ zero ↦ f n (3, 1) | suc a ↦ f n (suc a, 1) ]

t : Id ℕ (same (f N (3, 0))) (f N (3, 0))
t = refl
",
    );
}

/// `step` hands the new state to a recursive result that is itself a call of `step`. The state is a value at each turn, and no chain of thunks
/// as long as the recursion, which the last reader would have to force by recursion as deep.
#[test]
fn a_state_handed_on_through_a_definition_is_computed_at_each_turn() {
    let (_, kernel) = steps_of_t(
        "abbrev step : (Bool → Bool) → Bool → Bool
step k a = k (elim a [ true ↦ false | false ↦ true ])

abbrev acc : ℕ → Bool → Bool
acc zero = λ a. a
acc (suc n) = step (acc n)

t : Id Bool (acc 1000000 true) true
t = refl
",
    );
    assert!(kernel < 15_000_000, "{kernel}");
}

/// The inner call is computed, so the outer call's argument is one of two values, and each level is called twice at most.
#[test]
fn a_recursive_call_at_a_recursive_result_is_remembered() {
    is_a_line(
        "abbrev f : ℕ → Bool → Bool
f zero a = elim a [ true ↦ false | false ↦ true ]
f (suc n) a = f n (f n a)

t : Id Bool (f N true) true
t = refl
",
    );
}

/// As above for a native operation, on a recursive result.
#[test]
fn a_native_operation_on_a_recursive_result_is_computed() {
    is_a_line(
        "abbrev f : ℕ → ℕ → ℕ
f zero a = a
f (suc n) a = elim (f n a / 2) [ zero ↦ f n 3 | suc m ↦ f n (suc (suc (suc m))) ]

t : Id ℕ (same (f N 3)) (f N 3)
t = refl
",
    );
}

/// An accumulator that a recursive function's own hypothesis computes, `k a` with `k` bound to `pw m`, is a value at each turn.
#[test]
fn an_accumulator_that_a_hypothesis_computes_is_computed_at_each_turn() {
    let (_, kernel) = steps_of_t(
        "abbrev iter : (Bool → Bool) → ℕ → Bool → Bool
iter k zero a = a
iter k (suc n) a = iter k n (k a)

abbrev pw : ℕ → Bool → Bool
pw zero a = elim a [ true ↦ false | false ↦ true ]
pw (suc m) a = iter (pw m) 1000000 a

t : Id Bool (pw 1 true) true
t = refl
",
    );
    assert!(kernel < 6_000_000, "{kernel}");
}

/// A recursive call that is handed to `pick`, bound by a `let` or a case of an `elim` is not made if nothing reads it, so a search that should stop at once does not run through its fuel: neither
/// where the kernel computes it nor where elaboration must, to find a blank.
#[test]
fn a_recursive_call_that_nothing_reads_is_not_made() {
    for body in [
        "let r = g d (suc j) in pick true 7 r",
        "let r = suc (g d j) in pick true 7 r",
        "let r : ℕ = elim (g d j) [ zero ↦ 1 | suc m ↦ m ] in pick true 7 r",
        "elim true [ true ↦ 7 | false ↦ g d (suc j) ]",
        "pick true 7 (g d (suc j))",
    ] {
        for (ty, proof) in [
            ("Id ℕ (g FUEL 3) 7", "refl"),
            ("(n : ℕ) × Id ℕ (g FUEL 3) (suc n)", "(_, refl)"),
        ] {
            let [small, large] = ["1000", "100000"].map(|fuel| {
                let ty = ty.replace("FUEL", fuel);
                steps_of_t(&format!(
                    "unfoldable g : ℕ → ℕ → ℕ\ng zero j = 0\ng (suc d) j = {body}\n\nt : {ty}\nunfolding g\nt = {proof}\n"
                ))
            });
            assert_eq!(small, large, "{body}");
            assert!(large.0 + large.1 < 1_000, "{body}: {large:?}");
        }
    }
}
