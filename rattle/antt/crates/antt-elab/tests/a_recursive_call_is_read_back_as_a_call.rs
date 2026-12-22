// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is left of a clause that has been taken is read back as the function's call.

use antt_elab::session::{Status, check_file};

const HEAD: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data ⊥ : Type 0 where

abbrev absurd : {A : Type 0} → ⊥ → A
absurd z = elim z [ ]

data Act : Type 0 where
  goto : ℕ → Act
  fork : Act → Act → Act
  imp : Act → Act → Act

abbrev Ok : (ℕ → Act) → ℕ → Act → Type 0
Ok f zero x = ⊥
Ok f (suc k) (goto n) = Ok f k (f n)
Ok f (suc k) (fork x y) = Ok f k x × Ok f k y
Ok f (suc k) (imp x y) = Ok f k x → Ok f k y

";

/// The verdict on `w`, its steps, and its goals' types as they are shown.
fn checked(text: String) -> (Status, u64, Vec<String>) {
    antt_terms::with_large_stack(move |stack| {
        let checked = check_file(&format!("{HEAD}{text}"), stack);
        let w = checked.decls.iter().find(|d| d.name == "w").expect("w");
        let goals = (w.goals.iter().flat_map(|g| &g.goal))
            .map(|shown| shown.glued.clone())
            .collect();
        (w.status, w.steps.elaboration + w.steps.kernel, goals)
    })
}

/// Written out, the type of each component triples with each unit of the number. It is wanted as a blank's solution, as a motive, in a refusal, and as the
/// type of a blank or a hole. The first component's type is one call, and the second's a product of two.
#[test]
fn a_type_that_recurses_on_a_number_costs_the_number() {
    for (body, status) in [
        ("(absurd z, absurd z)", Status::Admitted),
        ("(elim z [ ], elim z [ ])", Status::Admitted),
        ("(_, _)", Status::Unsolved),
        ("(zero, absurd z)", Status::Rejected),
        ("(?, ?)", Status::HasHoles),
    ] {
        let (got, steps, goals) = checked(format!(
            "w : (f : ℕ → Act) → ⊥ → Ok f 60 (fork (goto 0) (fork (goto 1) (goto 2)))\nw f z = {body}\n"
        ));
        assert!(got == status && steps < 10_000, "{got:?}, {steps}: {body}");
        if status == Status::HasHoles {
            assert_eq!(
                goals,
                ["Ok f 58 (f 0)", "Ok f 58 (goto 1) × Ok f 58 (goto 2)"]
            );
        }
    }
}

/// The same as the type of a hypothesis, beneath which a blank, a hole, a `let` or a tactic stands.
#[test]
fn a_hypothesis_of_such_a_type_costs_the_number() {
    for body in ["absurd z", "?", "let u = h in u", "assumption", "search"] {
        let (status, steps, _) = checked(format!(
            "w : (f : ℕ → Act) → ⊥ → Ok f 60 (imp (goto 0) (goto 0))\nw f z = λ h. {body}\n"
        ));
        let passes = matches!(status, Status::Admitted | Status::HasHoles);
        assert!(passes && steps < 20_000, "{status:?}, {steps}: {body}");
    }
}

/// The clause names its call twice, once short of an argument. That function is the hypothesis, alone or applied to earlier arguments, and written out it doubled with each entry.
#[test]
fn a_hypothesis_that_is_a_function_is_its_call() {
    for (ty, bound, given, start) in [
        ("", "", "", ""),
        ("B → ", "m", "m", "no"),
        ("B → ", "m", "d", "no"),
        ("T → ", "m", "(over m)", "leaf"),
    ] {
        one_short(ty, bound, given, start);
    }
}

fn one_short(ty: &str, bound: &str, given: &str, start: &str) {
    let list = (0..20).fold("nil".to_string(), |rest, _| format!("(cons yes {rest})"));
    let (status, steps, _) = checked(format!(
        "\
data B : Type 0 where
  yes no : B

data T : Type 0 where
  leaf : T
  over : T → T

data L : Type 0 where
  nil : L
  cons : B → L → L

abbrev pick : B → T → T → T
pick yes a b = a
pick no a b = b

abbrev later : (B → T) → T
later f = f no

abbrev entry : L → {ty}B → T
entry nil {bound} v = leaf
entry (cons d r) {bound} v = pick v (over (later (entry r {given}))) (entry r {given} v)

step : (s : T) {{t : T}} → Id T s (over t) → B
step s e = yes

w : B
w = step (entry {list} {start} yes) refl
"
    ));
    assert!(
        status == Status::Admitted && steps < 10_000,
        "{steps}: {given}"
    );
}

/// The call names `z`, or a field of it, which its eliminator does not, and which `K` may not. So the eliminator is written out, and `K` is solved.
#[test]
fn a_call_that_names_more_than_its_eliminator_gives_way() {
    let (status, _, _) = checked(
        "\
abbrev Ok2 : ℕ → (ℕ → Act) → ℕ → Act → Type 0
Ok2 u f zero x = ⊥
Ok2 u f (suc k) (goto n) = Ok2 u f k (f n)
Ok2 u f (suc k) (fork x y) = Ok2 u f k x × Ok2 u f k y
Ok2 u f (suc k) (imp x y) = ⊥

w : (f : ℕ → Act) (p : (z : ℕ) → Ok2 z f 3 (fork (goto 0) (goto 0))) → ℕ
w f p = let K : Type 0 = _ in let q : ℕ → K = λ z. (p z).0 in zero
"
        .into(),
    );
    assert_eq!(status, Status::Admitted);
    let (status, _, _) = checked(
        "\
abbrev d : ℕ → ℕ → ℕ
d u zero = suc zero
d u (suc n) = suc (d u n)

w : ℕ → ℕ
w n = let K : ℕ → ℕ = _ in let q : (z : ℕ × ℕ) → Id ℕ (suc (K z.1)) (d z.0 (suc n)) = λ z. refl in zero
"
        .into(),
    );
    assert_eq!(status, Status::Admitted);
}

/// The text of `h` names `u`, and computing drops it. As an argument of the call it would be a tree of 2⁴⁰ leaves, so the eliminator is written out.
#[test]
fn a_call_that_is_larger_than_its_eliminator_gives_way() {
    let lets: String = (1..=40)
        .map(|i| format!("let t{i} : T = node t{0} t{0} in ", i - 1))
        .collect();
    let (status, steps, _) = checked(format!(
        "\
data T : Type 0 where
  leaf : T
  node : T → T → T

abbrev h : T → ℕ → ℕ
h u zero = let v : T = u in suc zero
h u (suc n) = suc (h u n)

abbrev wide : T → ℕ → ℕ
wide t0 n = {lets}h t40 (suc n)

pred-of : {{k : ℕ}} (m : ℕ) → Id ℕ m (suc k) → ℕ
pred-of {{k = k}} m e = k

w : T → ℕ → ℕ
w t n = pred-of (wide t n) refl
"
    ));
    assert!(status == Status::Admitted && steps < 10_000, "{steps}");
    // (`simp` asks how a place is written by a reading that writes constructors as a tree, and takes no turns)
    let (status, steps, _) = checked(format!(
        "\
data T : Type 0 where
  leaf : T
  node : T → T → T

abbrev g : T → ℕ → ℕ → ℕ
g u zero x = let v : T = u in x
g u (suc n) zero = let v : T = u in zero
g u (suc n) (suc x) = suc (g u n x)

abbrev wide : T → ℕ → ℕ → ℕ
wide t0 n x = {lets}g t40 n x

w : (t : T) (x y : ℕ) → Path ℕ (wide t 2 x) y → Path ℕ (wide t 3 (suc x)) (suc y)
w t x y e = simp e
"
    ));
    assert!(status == Status::Admitted && steps < 10_000, "{steps}");
}

/// The second eliminator lacks its last argument, so it is written out. Under its case's binders `hm` is a variable, and the third eliminator, which names it, is no call of `R`.
#[test]
fn under_a_cases_own_binders_an_eliminator_is_no_call() {
    let (status, _, _) = checked(
        "\
abbrev same : {A : Type 0} → A → A
same u = u

abbrev R : ((ℕ → Type 0) → Type 0) → ℕ → ℕ → ℕ → Type 0
R g n y z = (elim n as (λ x. ℕ → ℕ → Type 0)
  [ zero ↦ λ y z. ℕ
  | suc (k → hk) ↦ λ y. elim y as (λ x. ℕ → Type 0)
    [ zero ↦ λ z. ℕ
    | suc (m → hm) ↦ λ z. elim z as (λ x. Type 0) [ zero ↦ g (hk m) × ℕ | suc (c → hc) ↦ (g (hk m) × hm c) × ℕ ] ] ]) y z

w : (g : (ℕ → Type 0) → Type 0) (y : ℕ) → R g 3 (suc y) zero → g (R g 2 y)
w g y p = same p.0
"
        .into(),
    );
    assert_eq!(status, Status::Admitted);
    // (by clauses: the number is computed only while the second eliminator's cases are read)
    let (status, _, _) = checked(
        "\
abbrev R3 : (ℕ → Type 0) → ℕ → ℕ → ℕ → Type 0
R3 g zero y z = ℕ
R3 g (suc k) zero z = g k
R3 g (suc k) (suc m) zero = (g m × R3 g k m zero) × ℕ
R3 g (suc k) (suc m) (suc c) = ((g m × R3 g k m c) × R3 g (suc k) m c) × ℕ

w : (g : ℕ → Type 0) (y : ℕ) → ℕ
w g y = let x : ℕ = suc zero in let q : R3 g (suc (suc x)) (suc y) zero → ℕ = λ p. let a = p.0 in let b = a.1 in zero in zero
"
        .into(),
    );
    assert_eq!(status, Status::Admitted);
}

/// A number whose normal form no tactic reads to its end.
const BIG: &str = "\
abbrev twice : ℕ → ℕ
twice zero = zero
twice (suc n) = suc (suc (twice n))

abbrev times : ℕ → ℕ
times zero = suc zero
times (suc n) = twice (times n)

abbrev big : ℕ
big = times 24

";

/// `cc` opens the call to see its eliminator, of which `h` speaks. Written as the call again, it would show nothing. So too where the call lacks its last argument, or leaves the eliminator under a constructor.
#[test]
fn what_cc_has_opened_stays_open() {
    // (each takes three arguments, so that one clause serves)
    let cases = "elim a as (λ _. ℕ) [ zero ↦ big | suc s ↦ suc zero ]";
    for stated in [
        format!("(a m : ℕ) → Path ℕ ({cases}) m → Path ℕ (nth big 1 a) m"),
        format!("(b : ℕ) (m : ℕ → ℕ) → Path (ℕ → ℕ) (λ a. {cases}) m → Path (ℕ → ℕ) (nth big 1) m"),
        format!("(a m : ℕ) → Path ℕ ({cases}) m → Path ℕ (nth big 2 (suc a)) (suc m)"),
    ] {
        let (status, _, _) = checked(format!(
            "{BIG}\
abbrev nth : ℕ → ℕ → ℕ → ℕ
nth t zero s = zero
nth t (suc k) zero = t
nth t (suc k) (suc s) = suc (nth t k s)

w : {stated}
w a m h = cc
"
        ));
        assert_eq!(status, Status::Admitted, "{stated}");
    }
}

/// `hlevel` looks for a premise's type among the parts of the goal's head form, and finds it in the eliminator's cases, with no normal form.
#[test]
fn hlevel_finds_the_parts_of_a_head_form() {
    let (status, steps, _) = checked(format!(
        "{BIG}\
axiom P : ℕ → ℕ → Type 0
axiom P_prop : (m n : ℕ) → IsProp (P m n)

abbrev All : (ℕ → Type 0) → ℕ → Act → Type 0
All F zero x = F zero
All F (suc k) (goto n) = F k
All F (suc k) (fork x y) = All F k x × All F k y
All F (suc k) (imp x y) = All F k y

axiom all_prop : (F : ℕ → Type 0) (k : ℕ) (x : Act) → IsProp (F k) → ((y : Act) → IsProp (All F k y)) → IsProp (All F (suc k) x)

w : (x : Act) → IsProp (All (P big) 6 x)
w x = hlevel (all_prop, P_prop)
"
    ));
    assert!(status == Status::Admitted && steps < 100_000, "{steps}");
}

/// The side that `rw` looks for is stuck on an abstract function's call, which is not the last argument of `f`. So the call's arguments do not line up with the value's frames.
#[test]
fn rw_at_a_call_that_is_stuck_on_an_abstract_one() {
    let (status, _, _) = checked(
        "\
g : ℕ → ℕ
g n = zero

abbrev f : ℕ → ℕ → ℕ
f x zero = zero
f zero (suc k) = k
f (suc s) (suc k) = f s k

w : (P : ℕ → Type 0) (a m : ℕ) → Path ℕ (f (g a) 2) m → P m → P (f (g a) 2)
w P a m e h = rw e h
"
        .into(),
    );
    assert_eq!(status, Status::Admitted);
}

/// `y` is solved by a term that may not name `k`. The call names it and computing drops it, so the match goes down through the call, a layer at a time.
#[test]
fn a_match_goes_down_through_a_call_to_lose_a_name() {
    let (status, _, _) = checked(
        "\
data Eq (x : ℕ) : ℕ → Type 0 where
  rf : Eq x x

abbrev second : ℕ → ℕ → ℕ
second a b = b

abbrev h : ℕ → ℕ → ℕ → ℕ
h u zero x = second u zero
h u (suc n) zero = second u zero
h u (suc n) (suc x) = h u n x

w : (x y : ℕ) (k : ℕ → ℕ) → Eq y (h (k zero) 3 x) → ℕ
w x _ k rf = zero
"
        .into(),
    );
    assert_eq!(status, Status::Admitted);
}
