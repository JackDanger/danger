// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: a case split does not wait on a native operation's call on literals.
//! `f` recurses on a count, which is a literal, and stops as soon as its number, halved at each turn, has run
//! out: after as many turns as the number has binary digits. `id1` is the older definition, so conversion unfolds `f 16384 3` on the
//! right first, and the two sides meet as two copies of one half-finished computation. The inner split once waited
//! on the folded call `3 / 2`, and two such splits were compared by their cases, under fresh variables. There the number is unknown
//! and the early stop cannot fire, while the count still does: 54 kernel steps for each unit of the count's VALUE, 884,903 in all. In
//! `both`, where both cases recurse, the walk doubled with each unit, and a true statement met the step limit at a count of 22.

use antt_elab::session::{CheckOptions, Status, check_file_with};

const TEXT: &str = "from Prim.Native.Nat use ℕ, zero, suc, ◌/◌

abbrev id1 : ℕ → ℕ
id1 x = x

abbrev f : ℕ → ℕ → ℕ
f zero a = a
f (suc n) zero = 0
f (suc n) (suc a) = f n (suc a / 2)

by-the-digits : Id ℕ (id1 (f 16384 3)) (f 16384 3)
by-the-digits = refl

abbrev g : ℕ → ℕ → ℕ
g zero a = a
g (suc n) zero = g n (1 / 1)
g (suc n) (suc a) = g n (suc a / 2)

both : Id ℕ (id1 (g 22 3)) (g 22 3)
both = refl
";

#[test]
fn two_copies_of_a_recursion_on_a_count_cost_by_the_turns_that_it_takes() {
    antt_terms::with_large_stack(|stack| {
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
            .select("nat")
            .expect("nat is offered");
        let checked = check_file_with(
            TEXT,
            CheckOptions {
                natives,
                ..CheckOptions::on(stack)
            },
        );
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        // (kernel steps when set; the bound is twice each figure)
        for (name, when_set) in [("by-the-digits", WHEN_SET.0), ("both", WHEN_SET.1)] {
            let d = (checked.decls.iter())
                .find(|d| d.name == name)
                .unwrap_or_else(|| panic!("no declaration {name}"));
            assert_eq!(d.status, Status::Admitted, "{d:?}");
            assert!(
                d.steps.kernel <= 2 * when_set,
                "`{name}` took {} kernel steps, over twice the {when_set} measured when this bound was set: a case split probably waits again on a native operation's \
                 call on literals, and conversion compares two such splits by their cases",
                d.steps.kernel
            );
        }
    });
}

/// Kernel steps of `by-the-digits` and of `both` when set.
const WHEN_SET: (u64, u64) = (251, 740);

/// The steps of the check of `t`, which must be admitted (the more of elaboration's and the kernel's).
fn cost_of_t(text: String) -> u64 {
    antt_terms::with_large_stack(move |stack| {
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
            .select("nat")
            .expect("nat is offered");
        let options = CheckOptions {
            natives,
            ..CheckOptions::on(stack)
        };
        let checked = check_file_with(&text, options);
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(t.status, Status::Admitted, "{t:?}");
        t.steps.kernel.max(t.steps.elaboration)
    })
}

/// One function under the names `f` and `g`, with `ONE` written in two ways, and then `t`.
fn twins(clauses: &str, t: &str) -> String {
    let twin = |f: &str, one: &str| {
        let clauses = clauses.replace('F', f).replace("ONE", one);
        format!("abbrev {f} : ℕ → ℕ → ℕ\n{clauses}\n\n")
    };
    format!(
        "from Prim.Native.Nat use ℕ, zero, suc, ◌+◌, ◌/◌, ◌^◌, min, compare\nfrom Prim.Native.Nat.Ordering use lt, eq, gt\n\n{}{}{t}\n",
        twin("f", "1"),
        twin("g", "0 + 1")
    )
}

/// A call's argument may itself be a call on literals: 3,539,144 steps before, in elaboration and kernel together.
#[test]
fn a_split_does_not_wait_on_a_call_under_a_call() {
    let halving = "F zero a = a\nF (suc n) zero = 0\nF (suc n) (suc a) = F n ((suc a + 0) / 2)";
    let t = "t : Id ℕ (f 65536 3) (g 65536 3)\nt = refl";
    let steps = cost_of_t(twins(halving, t));
    assert!(steps < 500, "{steps} kernel steps");
}

/// A nest of calls over a variable is gone over once, and not from each level at which a split meets it.
#[test]
fn a_nest_of_calls_over_a_variable_is_gone_over_once() {
    let counting = "F zero a = a\nF (suc n) a = elim (compare a 5) as (λ _. ℕ) [ lt ↦ F n (a + 1) | eq ↦ 0 | gt ↦ ONE ]";
    let steps = |n: u32| {
        let t = format!("t : (x : ℕ) → Id ℕ (f {n} x) (g {n} x)\nt x = refl");
        cost_of_t(twins(counting, &t))
    };
    let (short, long) = (steps(1000), steps(2000));
    assert!(
        long < 3 * short,
        "steps: {short} at 1,000 levels, {long} at 2,000"
    );
}

/// A call that stands twice under the next is made once.
#[test]
fn a_shared_call_is_made_once() {
    let doubling =
        "F zero a = elim a as (λ _. ℕ) [ zero ↦ 0 | suc m ↦ 1 ]\nF (suc n) a = F n (min a a)";
    let steps = cost_of_t(twins(doubling, "t : Id ℕ (f 200 7) 1\nt = refl"));
    assert!(steps < 5000, "{steps} steps");
}

/// No call is made under a call that stays stuck, on whichever side the variable stands.
#[test]
fn nothing_is_computed_under_a_call_that_stays_stuck() {
    for call in [
        "compare (3 ^ 1000000) (a + 1)",
        "compare (a + 1) (3 ^ 1000000)",
    ] {
        let split = format!("F n a = elim ({call}) as (λ _. ℕ) [ lt ↦ n | eq ↦ 0 | gt ↦ ONE ]");
        let t = "t : (x : ℕ) → Id ℕ (f 0 x) (g 0 x)\nt x = refl";
        let steps = cost_of_t(twins(&split, t));
        assert!(steps < 500, "{steps} kernel steps");
    }
}

/// A split on a native call behind three wrappers fires once.
#[test]
fn a_split_on_a_call_behind_wrappers_fires_once() {
    let copy = |k: u32| {
        format!(
            "abbrev up{k} : ℕ → ℕ\nup{k} zero = 1\nup{k} (suc n) = suc (suc n)\n
abbrev a{k} : ℕ → ℕ\na{k} n = up{k} n - 0\n\nabbrev b{k} : ℕ → ℕ\nb{k} n = a{k} n\n\nabbrev c{k} : ℕ → ℕ\nc{k} n = b{k} n\n
abbrev f{k} : ℕ → ℕ → ℕ\nf{k} zero x = x
f{k} (suc n) x = elim (c{k} n) as (λ _. ℕ) [ zero ↦ zero | suc m ↦ let y : ℕ = up{k} x in let r : ℕ = f{k} n y in elim (up{k} r) as (λ _. ℕ) [ zero ↦ r | suc _ ↦ up{k} r ] ]\n\n"
        )
    };
    let (first, second) = (copy(1), copy(2));
    let steps = cost_of_t(format!(
        "from Prim.Native.Nat use ℕ, zero, suc, ◌-◌\n\n{first}{second}t : Id ℕ (f1 96 3) (f2 96 3)\nt = refl\n"
    ));
    assert!(steps < 700_000, "{steps} kernel steps");
}

/// A look-up's premise holds a numeral of eight million bits, and is sought among 2,000 successors (s4 §4.11a, K5). To peel the numeral at each meets the step limit.
#[test]
fn a_wide_numeral_is_sought_among_successors_at_no_price() {
    for field in ["m", "18446744073709551616"] {
        let steps = cost_of_t(format!(
            "from Prim.Native.Nat use ℕ, zero, suc, ◌+◌, ◌^◌

abbrev want : (X : Type 0) ⦃c : X⦄ → X
want X ⦃c⦄ = c

data L : Type 0 where
  nil : L
  cons : ℕ → L → L

record W (l : L) : Type 0 where
  c : ℕ

instance one : {{n : ℕ}} → W (cons n nil)
one = record {{ c = zero }}

instance more : {{a b : ℕ}} {{l : L}} ⦃q : W (cons (2 ^ 8000000) nil)⦄ → W (cons a (cons b l))
more = record {{ c = zero }}

abbrev successors : ℕ → ℕ → L → L
successors zero x l = l
successors (suc n) x l = cons (suc (x + n)) (successors n x l)

t : (m : ℕ) → W (successors 2000 {field} (cons (2 ^ (7999999 + 1)) nil))
t m = want _
"
        ));
        assert!(steps < 1_000_000, "{field}: {steps} steps");
    }
}

/// What stands under `suc` in a look-up's premise is not run when it is held against a numeral of the goal (s4 §4.11a, K5).
#[test]
fn a_field_that_meets_a_numeral_is_not_run() {
    let steps = cost_of_t(
        "from Prim.Native.Nat use ℕ, zero, suc

abbrev want : (X : Type 0) ⦃c : X⦄ → X
want X ⦃c⦄ = c

abbrev last : ℕ → ℕ
last zero = zero
last (suc n) = last n

data S : Type 0 where
  z : S
  s : S → S

record C (n : ℕ) (m : S) : Type 0 where
  c : ℕ

instance base : {n : ℕ} → C n z
base = record { c = zero }

instance step : {n : ℕ} {m : S} ⦃p : C (suc (last n)) m⦄ → C n (s m)
step = record { c = zero }

t : C 100000000 (s z)
t = want _
"
        .into(),
    );
    assert!(steps < 10_000, "{steps} steps");
}
