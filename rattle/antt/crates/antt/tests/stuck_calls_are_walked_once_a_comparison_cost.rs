// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Guards for the answers that the unifier keeps about stuck calls of native operations. Outside an optimistic attempt conversion consults the unifier at each level of a
//! nest of such calls, and at each the unifier asks what the two calls wait for, which takes a walk over all that is beneath. The first
//! test holds the cost of those walks to a line in the nest's depth. The others hold each kept answer to what a fresh walk would say.
//! The last two are of the kernel's yes to a long comparison, which is kept as well.
//!
//! The texts are built here and are no fixtures: other tests normalize every definition of a fixture.

use antt_elab::elab::error::ElabErrorKind;
use antt_elab::session::{CheckOptions, DeclReport, Status, check_file_with};

/// What the check of `src` says of its declaration `t`.
fn t_of<R: Send + 'static>(src: String, read: fn(&DeclReport) -> R) -> R {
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
        read((checked.decls.iter()).find(|d| d.name == "t").expect("t"))
    })
}

/// The steps and the microseconds of elaborating a wrong `refl`. Each side computes to `levels` stuck calls, one inside the other, and the two differ at the
/// innermost argument alone: `m` against `m + 0`.
fn cost_of_a_wrong_refl(levels: u64) -> (u64, u64) {
    let src = format!(
        "from Prim.Native.Nat use ℕ, zero, suc, ◌+◌, ◌*◌, ◌/◌, ◌%◌, max

abbrev digits : ℕ → ℕ → ℕ → ℕ
digits zero a b = b
digits (suc n) a b = digits n (a / 2) (b / 2) * 2 + max (a % 2) (b % 2)

t : (m : ℕ) → Id ℕ (digits {levels} {levels} m) (digits {levels} {levels} (m + 0))
t m = refl
"
    );
    t_of(src, |t| {
        assert_eq!(t.status, Status::Rejected);
        assert_eq!(t.errors[0].kind, ElabErrorKind::TypeMismatch);
        (t.steps.elaboration, t.counters.elab_micros)
    })
}

/// A walk anew at each consultation costs something for each PAIR of levels.
#[test]
fn a_comparison_that_fails_over_a_nest_of_stuck_calls_meters_each_level_once() {
    let (small, large) = (cost_of_a_wrong_refl(256), cost_of_a_wrong_refl(1_024));
    assert!(large.0 < 5 * small.0, "{small:?} {large:?}");
    assert!(large.1 < 10 * small.1 + 200_000, "{small:?} {large:?}");
}

/// `(k + n) + p ≡ 7` waits for `k`, `n` and `p` in turn, and ONE comparison, of `Tags` at three numerals with `Tags` at the three in
/// `order`, solves all three. After each solution the equation is run again by the same unifier, which has answers from before that
/// solution. One of those names the metavariable that was just solved.
fn three_solved_by_one_comparison(order: [&str; 3], given: [u64; 3]) -> Status {
    let [a, b, c] = order;
    let [x, y, z] = given;
    let src = format!(
        "from Prim.Native.Nat use ℕ, ◌+◌

data Tags : ℕ → ℕ → ℕ → Type 0 where
  tags : (a b c : ℕ) → Tags a b c

abbrev same! : {{k n p : ℕ}} → Id ℕ ((k + n) + p) 7 → Tags {a} {b} {c} → Unit {{0}}
same! e s = tt

t : Unit {{0}}
t = same! refl (tags {x} {y} {z})
"
    );
    t_of(src, |t| t.status)
}

#[test]
fn no_answer_names_a_metavariable_that_is_solved() {
    for order in [
        ["k", "n", "p"],
        ["k", "p", "n"],
        ["n", "k", "p"],
        ["n", "p", "k"],
        ["p", "k", "n"],
        ["p", "n", "k"],
    ] {
        assert_eq!(
            three_solved_by_one_comparison(order, [1, 2, 4]),
            Status::Admitted,
            "{order:?}"
        );
        assert_eq!(
            three_solved_by_one_comparison(order, [1, 2, 5]),
            Status::Rejected,
            "{order:?}"
        );
    }
}

/// `k + n` waits for `k`. The comparison of the two `Tags` solves `d`, then `n` by the variable `x`, and only then `k`. Once `n` is
/// `x` the call waits for nothing, and `k + x ≡ 3 + x` is compared argument by argument. With the old answer, "it waits for `k`", the
/// text is refused.
#[test]
fn an_answer_that_names_a_metavariable_is_dropped_when_another_is_solved() {
    let src = "from Prim.Native.Nat use ℕ, ◌+◌

data Tags : ℕ → ℕ → ℕ → Type 0 where
  tags : (a b c : ℕ) → Tags a b c

abbrev same! : (x : ℕ) {d k n : ℕ} → Id ℕ (d + (k + n)) (d + (3 + n)) → Tags d n k → Unit {0}
same! x e s = tt

t : (x : ℕ) → Unit {0}
t x = same! x refl (tags 0 x 3)
";
    assert_eq!(t_of(src.to_string(), |t| t.status), Status::Admitted);
}

/// One comparison asks what `_ + q j` waits for off the face `j = 0`, where `q j` is no numeral under any solution, and on it, where
/// `q j` is 1 and the call waits for the blank. With the answer from off the face the text is refused.
#[test]
fn an_answer_given_under_one_theory_is_not_used_under_another() {
    let src = "from Prim.Native.Nat use ℕ, ◌+◌

data Tag : ℕ → Type 0 where
  tag : (n : ℕ) → Tag n

abbrev Pt : Type 0
Pt = (l : 𝕀) → ℕ [ l = 0 ↦ 1 ]

abbrev same! : (q : Pt) (j : 𝕀) (m v : ℕ) → (Tag v → ℕ [ j = 0 ↦ v ] → Tag m → ℕ) → Tag m → Unit {0}
same! q j m v h s = tt

t : (q : Pt) (j : 𝕀) (h : (p : ℕ) → Tag (p + q j) → ℕ [ j = 0 ↦ 3 ] → Tag p → ℕ) → Unit {0}
t q j h = same! q j _ (_ + q j) (h _) (tag 2)
";
    assert_eq!(t_of(src.to_string(), |t| t.status), Status::Admitted);
}

const LISTS: &str = "from Prim.Native.Nat use ℕ, zero, suc

data L : Type 0 where
  nil : L
  cons : ℕ → L → L

abbrev rep : ℕ → ℕ → L
rep zero x = nil
rep (suc n) x = cons x (rep n x)

abbrev map : L → L
map nil = nil
map (cons a l) = cons a (map l)
";

/// The type of a `let` is compared at once. That of two long lists is put to the kernel, and its yes holds for the lists under any head.
#[test]
fn a_long_comparison_is_made_once() {
    let lets: String = (0..200)
        .map(|k| format!("  let p{k} : P {k} (map (rep 60000 x)) = h {k} in\n"))
        .collect();
    let src = format!(
        "{LISTS}
t : (P : ℕ → L → Type 0) (x : ℕ) → ((k : ℕ) → P k (rep 60000 x)) → ℕ
t P x h =
{lets}  0
"
    );
    let (status, steps) = t_of(src, |t| (t.status, t.steps.elaboration));
    assert_eq!(status, Status::Admitted);
    assert!(steps < 2_000_000, "{steps}");
}

/// The first yes rests on the second arguments alone, so it shows nothing of the first, which differ.
#[test]
fn a_long_yes_shows_nothing_of_an_argument_that_is_dropped() {
    let src = format!(
        "{LISTS}
abbrev second : L → L → L
second a b = elim b [ nil ↦ nil | cons c (_ → r) ↦ cons c r ]

t : (P : L → Type 0) (x : ℕ) → P (second (rep 60000 x) (rep 60000 x)) → P (rep 60000 x) → ℕ
t P x q h =
  let a : P (second (map (rep 60001 x)) (map (rep 60000 x))) = q in
  let b : P (map (rep 60001 x)) = h in 0
"
    );
    let said = t_of(src, |t| (t.status, t.errors[0].kind.clone()));
    assert_eq!(said, (Status::Rejected, ElabErrorKind::TypeMismatch));
}
