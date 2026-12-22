// Modified by Anthropic, 2026-12-13

//! What a chain of solutions that are functions costs.
//!
//! The text is Kovács's `vecTest` (smalltt's `bench/asymptotics`) with the lengths written as raw Church numerals. The length of the k-th
//! `cons` is a blank, solved by `λ N s z. s (?next N s z)`: a function, which names the next blank. Written out, each holds all that follow
//! it, so n of them take n² nodes.

use antt_elab::session::{Status, check_file};

const HEAD: &str = "\
abbrev CNat : Type 1
CNat = (N : Type 0) → (N → N) → N → N

abbrev Vec : Type 0 → CNat → Type 1
Vec A n = (W : CNat → Type 0) → ((m : CNat) → A → W m → W (λ N s z. s (m N s z))) → W (λ N s z. z) → W n

abbrev nil : {A : Type 0} → Vec A (λ N s z. z)
nil = λ W c z. z

abbrev cons : {A : Type 0} {n : CNat} → A → Vec A n → Vec A (λ N s z. s (n N s z))
cons x xs = λ W c z. c _ x (xs W c z)

data Unit : Type 0 where
  tt : Unit

";

/// The elaboration steps and the kernel's of a vector of `n` elements, which is admitted.
fn vector(n: usize) -> (u64, u64) {
    let src = format!(
        "{HEAD}goal : Unit\ngoal =\n  let v = {}nil{} in\n  tt\n",
        "(cons tt ".repeat(n),
        ")".repeat(n)
    );
    antt_terms::with_large_stack(move |stack| {
        let checked = check_file(&src, stack);
        let goal = (checked.decls.iter())
            .find(|d| d.name == "goal")
            .expect("the text declares it");
        assert_eq!(goal.status, Status::Admitted, "{:?}", goal.errors);
        (goal.steps.elaboration, goal.steps.kernel)
    })
}

/// A known cost: the lengths are written out, so the steps go by the square (13,875, 46,605 and 166,065), and no faster.
#[test]
fn a_chain_of_functions_grows_with_the_square_of_its_length_at_most() {
    let [(e60, k60), (e120, k120), (e240, k240)] = [60, 120, 240].map(vector);
    assert!(e120 < 4 * e60 && e240 < 4 * e120, "{e60}, {e120}, {e240}");
    assert!(k120 < 4 * k60 && k240 < 4 * k120, "{k60}, {k120}, {k240}");
}

/// A rule carries a predicate transformer that mentions the state three times, with a rigid former
/// over what comes next. `seq` composes them, and the transformer of the rest is a blank at each step, solved by
/// `λ Ψ u. ℕ → ?next Ψ (add u (add u u))`: a function, applied beyond its telescope to an argument that is no variable.
fn derivation(rules: usize) -> (u64, u64) {
    let src = format!(
        "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Unit : Type 0 where
  tt : Unit

abbrev add : ℕ → ℕ → ℕ
add zero y = y
add (suc x) y = suc (add x y)

abbrev Tf : Type 1
Tf = (ℕ → Type 0) → ℕ → Type 0

data Stmt : Tf → Type 1 where
  mkS : (φ : Tf) → Stmt φ

data Typed : Tf → Type 1 where
  mkT : (Φ : Tf) → Typed Φ

seq : {{φ Φ : Tf}} → Stmt φ → Typed Φ → Typed (λ Ψ. φ (Φ Ψ))
seq {{φ}} {{Φ}} s t = mkT (λ Ψ. φ (Φ Ψ))

rule : Stmt (λ Ψ u. ℕ → Ψ (add u (add u u)))
rule = mkS (λ Ψ u. ℕ → Ψ (add u (add u u)))

done : Typed (λ Ψ. Ψ)
done = mkT (λ Ψ. Ψ)

goal : (p q : ℕ) → Unit
goal p q =
  let d = {}done{} in
  tt
",
        "seq rule (".repeat(rules),
        ")".repeat(rules)
    );
    antt_terms::with_large_stack(move |stack| {
        let checked = check_file(&src, stack);
        let goal = (checked.decls.iter())
            .find(|d| d.name == "goal")
            .expect("the text declares it");
        assert_eq!(goal.status, Status::Admitted, "{:?}", goal.errors);
        (goal.steps.elaboration, goal.steps.kernel)
    })
}

/// Written out, each β copied `add u (add u u)` three times: 7,353,782 + 16,211,288 steps at twelve rules.
/// As graphs they go by the square, a known cost: 3,230 + 237 at twelve rules, 586,880 + 45,762 at 192.
#[test]
fn a_chain_of_transformers_grows_by_no_factor_a_rule() {
    let [(e12, k12), (e24, k24)] = [12, 24].map(derivation);
    assert!(e12 < 20_000 && k12 < 30_000, "{e12}, {k12}");
    assert!(e24 < 4 * e12 && k24 < 4 * k12, "{e12}, {e24}; {k12}, {k24}");
}
