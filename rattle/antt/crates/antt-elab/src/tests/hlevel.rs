// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `hlevel L` proves `IsProp T` and `IsSet T` by the structure of `T` (spec §4.13), end to end.

use super::supposed_lines::{glued_with_lines, lines_and_text, normal_with_lines};
use crate::session::{Status, check_file};

const PRE: &str = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data List (A : Type 0) : Type 0 where
  nil : List A
  cons : A → List A → List A

axiom ℕ_set : IsSet ℕ
axiom List_set : {A : Type 0} → IsSet A → IsSet (List A)
axiom P : ℕ → Type 0
axiom P_prop : (n : ℕ) → IsProp (P n)
axiom Q : (n : ℕ) → P n → Type 0
axiom Q_prop : (n : ℕ) (p : P n) → IsProp (Q n p)
axiom pair_prop : {A B : Type 0} → IsProp A → IsProp B → IsProp (A × B)
record Coded (A : Type 0) : Type 0 where
  code : A → ℕ

axiom coded_set : {A : Type 0} → Coded A → IsSet A
axiom coded_list : {A : Type 0} → Coded A → Coded (List A)
axiom coded_pair : {A : Type 0} {B : A → Type 0} → Coded A → ((a : A) → Coded (B a)) → Coded ((a : A) × B a)
axiom prop_coded : {A : Type 0} → IsProp A → Coded A
axiom set_coded : {A : Type 0} → IsSet A → Coded A
axiom again : {A : Type 0} → (A → IsProp A) → IsProp A
axiom coded_nat : Coded ℕ
axiom twice : {A B C : Type 0} → (A → B → IsProp C) → IsProp (A → B → C)
axiom S : ℕ → Type 0
axiom S_prop : (n : ℕ) → IsProp (P n × P zero) → IsProp (S n)
axiom S_up : (n : ℕ) → IsProp (S (suc n)) → IsProp (S n)
axiom S_two : IsProp (S (suc (suc zero)))
axiom coded_by : {A : Type 0} (B : Type 0) → Coded B → (to : A → B) (from : B → A) → ((x : A) → Path A (from (to x)) x) → Coded A
axiom G : (ℕ → Type 0) → ℕ → Type 0
axiom there : (F : ℕ → Type 0) (n : ℕ) → IsProp (F (suc (suc n))) → IsProp (G F n)
axiom back : (n : ℕ) → IsProp (G S n) → IsProp (S (suc (suc n)))
axiom brings : (n : ℕ) → ((IsProp (S (suc (suc n))) → IsProp (P n)) → IsProp (P n)) → IsProp (S (suc n))
record At (n : ℕ) : Type 0 where
  at : P n

axiom by_a_path : (n : ℕ) → IsProp (Path ℕ (suc (suc n)) n) → At (suc n)
axiom to_a_path : (a b : ℕ) → At a → IsProp (Path ℕ a b)
record Far (n : ℕ) : Type 0 where
  far : S (suc (suc n))

axiom by_a_record : (n : ℕ) → IsProp (Far (suc n)) → IsProp (S (suc (suc n)))
axiom Lm : (ℕ → Type 0) → ℕ
axiom Ap : ℕ → ℕ → Type 0
axiom beta : (F : ℕ → Type 0) (n : ℕ) → IsProp (F n) → IsProp (Ap (Lm F) n)
axiom lends : (A : Type 0) → ((IsSet (List (List A)) → IsSet A) → IsSet A) → IsSet (List A)
axiom At2 : Type 0 → ℕ → Type 0

abbrev Lent : ℕ → Type 0 → Type 0
Lent zero A = IsProp (G S zero) → IsProp A
Lent (suc n) A = IsProp (At2 (List A) (suc n)) → IsProp A

axiom lends_by_cases : (n : ℕ) (A : Type 0) → (Lent n A → IsProp A) → IsProp (At2 A n)
axiom coded_again : (A B : Type 0) → Coded A → Coded B → (to : A → B) (from : B → A) → ((x : A) → Path A (from (to x)) x) → Coded A
record Law (A B : Type 0) (to : A → B) (from : B → A) (back : (x : A) → Path A (from (to x)) x) : Type 0 where
  law : ℕ

axiom by_a_law : (A B : Type 0) (to : A → B) (from : B → A) (back : (x : A) → Path A (from (to x)) x) → Law A B to from back → Coded A
record Coded₂ (A B : Type 0) : Type 0 where
  both : A → B → ℕ

axiom by_both : (A B : Type 0) → Coded₂ B A → (to : A → B) (from : B → A) → ((x : A) → Path A (from (to x)) x) → Coded A
axiom both_by : (A : Type 0) → Coded A → Coded₂ (ℕ × (ℕ × ℕ)) A
abbrev Next : ℕ → Type 0
Next zero = S (suc zero)
Next (suc n) = S (suc (suc n))

axiom by_the_next : (n : ℕ) → IsProp (Next n) → IsProp (S n)
abbrev Big : Type 0 → Type 0
Big A = Coded (List (List A))

axiom by_a_name : (A : Type 0) → Big A → Coded A
record Mark (A : Type 0) : Type 0 where
  mark : ℕ

axiom by_a_mark : (B : Type 0) → Mark B → (A : Type 0) → Coded B → Coded (List A)
axiom Mk : Type 0 → Type 0
axiom mk_nat : Mk ℕ
axiom mk_pair : (A B : Type 0) → Mk A → Mk B → Mk (A × B)
axiom step : (n : ℕ) → ((k : ℕ) → IsProp (S k)) → IsProp (S n)
axiom Both : (ℕ → ℕ) → (ℕ → ℕ) → Type 0
axiom both_alike : (b : ℕ → ℕ) → Both (λ x. b x) (λ y. b y)
axiom Up : Type 1 → Type 0
axiom Fr : Type 0 → Type 0
axiom mints : (B : Type 1) → (B → IsProp (Up B)) → IsProp (Fr (Up B))
axiom St {ℓ} : Type 0 → Type 0
axiom climbs {ℓ} : (A : Type 0) → St {ℓ + 1} A → St {ℓ} A

abbrev Keep : ℕ → ℕ → ℕ
Keep a b = a

axiom keeps : (n : ℕ) → At (Keep n (suc n)) → At n
axiom W : (A : Type 0) → (A → Type 0) → Type 0
axiom W_set : (A : Type 0) (B : A → Type 0) → IsSet A → ((a : A) → IsSet (B a)) → IsSet (W A B)
axiom Two : Type 0 → Type 0 → Type 0
axiom two : Two ℕ ℕ
axiom two_l : (A B : Type 0) → Two A B → Two (List A) B
axiom two_r : (A B : Type 0) → Two A B → Two A (List B)
axiom renews : (A : Type 0) (n : ℕ) → ((k : ℕ) → At2 A k) → At2 A n
axiom twin : (A B : Type 0) → Coded₂ A A → Two A B
axiom halves : (A : Type 0) → Two (List A) A → Coded₂ (List A) (List A)
axiom grows : {A : Type 0} → IsSet (List A) → IsSet A
axiom stays : {A : Type 0} → IsSet A → IsSet A

record R (n : ℕ) : Type 0 where
  p : P n
  q : Q n p
  all : (k : ℕ) → P k → P n × P k × Q n p

-- a proposition, though its first part is none
abbrev One : Type 0
One = (n : ℕ) × Path ℕ n zero
axiom One_prop : IsProp One
"#;

/// The status of `it : goal`, proved by `proof`; its first error's message and its notes; and the steps of its elaboration.
fn told(goal: &str, proof: &str) -> (Status, String, u64) {
    told_after("", goal, proof)
}

fn told_after(before: &str, goal: &str, proof: &str) -> (Status, String, u64) {
    told_under("", before, goal, proof)
}

fn told_under(header: &str, before: &str, goal: &str, proof: &str) -> (Status, String, u64) {
    let src = format!("{header}{PRE}\n{before}\nit : {goal}\nit {proof}\n");
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        let said = d.errors.first().map(|e| e.message.to_string());
        let notes: String = d.notes.iter().map(|it| format!(" {}", it.1)).collect();
        let said = said.unwrap_or_default() + &notes;
        (d.status, said, d.steps.elaboration)
    })
}

#[test]
fn no_width_and_no_depth_is_too_much() {
    let wide = vec!["P n"; 40].join(" × ");
    let deep = (0..30).fold("P n".to_string(), |t, _| format!("(P n × {t})"));
    let row = "(k : ℕ) → ".repeat(30) + "P n";
    for ty in [&wide, &deep, &row] {
        for (says, list) in [
            ("IsProp", "P_prop"),
            ("IsProp", "(pair_prop, P_prop)"),
            ("IsSet", "P_prop"),
        ] {
            let goal = format!("(n : ℕ) → {says} ({ty})");
            let (status, said, _) = told(&goal, &format!("n = hlevel {list}"));
            assert_eq!(status, Status::Admitted, "{goal}: {said}");
        }
    }
}

#[test]
fn the_fragment() {
    for (goal, proof) in [
        ("(n : ℕ) → IsProp (R n)", "n = hlevel (P_prop, Q_prop)"),
        ("(n : ℕ) → IsProp (R n)", "n x y = hlevel (P_prop, Q_prop)"),
        ("(n : ℕ) → IsSet (R n)", "= hlevel (Q_prop, P_prop)"),
        (
            "IsSet ((n : ℕ) × (p : P n) × Q n p × (ℕ → List ℕ))",
            "= hlevel (List_set, ℕ_set, P_prop, Q_prop)",
        ),
        (
            "(n : ℕ) → IsProp (P n × One × P n)",
            "n = hlevel (P_prop, One_prop)",
        ),
        ("IsProp (¬ ℕ × ∥ ℕ ∥₁ × ⊥ × Unit {0})", "= hlevel"),
        (
            "(a b : ℕ × List ℕ × ℕ) → IsProp (Path (ℕ × List ℕ × ℕ) a b)",
            "a b = hlevel (ℕ_set, List_set)",
        ),
        (
            "(A : Type 0) → IsProp A → (a b : A) → IsSet (Path A a b)",
            "A h a b = hlevel",
        ),
        (
            "(A : Type 0) → Coded A → (a b : List A) → IsProp (Path (List A) a b)",
            "A c a b = hlevel (coded_set, List_set)",
        ),
        (
            "(A : Type 1) (B : A → Type 0) → IsProp A → ((a : A) → IsProp (B a)) → IsProp ((a : A) × B a × A)",
            "A B h k = hlevel",
        ),
        // (a premise on other terms that is at hand; a part that is evidence for a later one)
        (
            "IsProp (P zero × P zero) → IsProp (S zero)",
            "h = hlevel S_prop",
        ),
        ("IsProp (S (suc zero))", "= hlevel (S_up, S_two)"),
        ("(p : P zero) → P zero", "p = hlevel p"),
        ("Both (λ _. zero) (λ _. zero)", "= hlevel both_alike"),
        // (the statement written out, at a constructor)
        ("(x y : P zero) → Path (P zero) x y", "= hlevel P_prop"),
        (
            "(n : ℕ) → (x y : P (suc n)) → Path (P (suc n)) x y",
            "n = hlevel P_prop",
        ),
        ("(A : Type 0) → IsProp (IsProp A → A × A)", "A = hlevel"),
        ("ℕ → (ℕ → IsProp One) → IsProp One", "= hlevel"),
        ("(One → IsProp One) → IsProp One", "h = hlevel again"),
        // (a statement of a library's own, by its lemmas)
        (
            "(a b : List (ℕ × List ℕ)) → IsProp (Path (List (ℕ × List ℕ)) a b)",
            "a b = hlevel (coded_set, coded_list, coded_pair, coded_nat)",
        ),
        (
            "Coded (List ((n : ℕ) × (P n × P n × P n)))",
            "= hlevel (prop_coded, coded_list, coded_pair, coded_nat, P_prop)",
        ),
        (
            "(A : Type 0) → Coded A → IsSet (List A × List ℕ)",
            "A c = hlevel (coded_set, coded_list, coded_nat, c)",
        ),
        ("Mk (((ℕ × ℕ) × ℕ) × ℕ)", "= hlevel (mk_pair, mk_nat)"),
        (
            "(B : ℕ → Type 0) → ((n : ℕ) → IsSet (B n)) → IsSet (W ℕ (λ a. W ℕ (λ b. W ℕ (λ c. List (W ℕ B)))))",
            "B h = hlevel (W_set, List_set, ℕ_set)",
        ),
        (
            "Two (List (List (List ℕ))) (List (List (List (List ℕ))))",
            "= hlevel (two_r, two_l, two)",
        ),
        // (written out; and waiting for the goal)
        (
            "(n : ℕ) (x y : P n × P n × P n) → Path (P n × P n × P n) x y",
            "= hlevel P_prop",
        ),
        (
            "(n : ℕ) → ∥ ℕ ∥₁ → P n → P n × P n × P n",
            "n h p = ∥∥₁_rec (hlevel P_prop) (λ _. (p, p, p)) h",
        ),
    ] {
        let (status, said, _) = told(goal, proof);
        assert_eq!(status, Status::Admitted, "{goal}: {said}");
    }
}

/// A listed lemma that carries a statement along a retract takes a record to its fields as nested pairs.
#[test]
fn a_statement_of_a_librarys_own_at_any_width() {
    let list = "(coded_by, coded_pair, coded_list, coded_nat, prop_coded, P_prop, Q_prop)";
    let wide = ["ℕ"; 12].join(" × ");
    for ty in [&wide, "(n : ℕ) × List ℕ × P n × (ℕ × ℕ × ℕ)", "R zero"] {
        let (status, said, _) = told(&format!("Coded ({ty})"), &format!("= hlevel {list}"));
        assert_eq!(status, Status::Admitted, "{ty}: {said}");
    }
    let proof = "c = hlevel (coded_by, coded_pair, c)";
    let (status, said, _) = told("Coded ℕ → Coded (ℕ × ℕ × ℕ)", proof);
    assert_eq!(status, Status::Admitted, "{said}");
    let goal = "(h : (x : R zero) → Path (R zero) x x) → Law (R zero) (R zero) (λ x. x) (λ x. x) h → Coded (R zero)";
    let (status, said, _) = told(goal, "h l = hlevel (by_a_law, l)");
    assert_eq!(status, Status::Admitted, "{said}");
    let (_, said, _) = told("Coded (ℕ × S zero × ℕ)", &format!("= hlevel {list}"));
    assert!(said.contains("nothing proves `Coded (S 0)`"), "{said}");
}

const DATA: &str = r#"infixr 5 ◌⊎◌
data ◌⊎◌ {ℓ ℓ'} (A : Type ℓ) (B : Type ℓ') : Type (ℓ ⊔ ℓ') where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

data Result (T E : Type 0) : Type 0 where
  err : E → Result T E
  ok : T → Result T E

axiom coded_unit : Coded (Unit {0})
axiom coded_sum : {A B : Type 0} → Coded A → Coded B → Coded (A ⊎ B)
axiom coded_result : {A B : Type 0} → Coded A → Coded B → Coded (Result A B)
axiom facts_coded : {A B : Type 0} → IsProp A → IsProp B → Coded (A × B)
axiom result_set : {A B : Type 0} → IsSet A → IsSet B → IsSet (Result A B)
axiom sum_set {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} → IsSet A → IsSet B → IsSet (A ⊎ B)
ruleset codes = (coded_unit, coded_nat, coded_list, coded_sum, coded_pair, coded_by, prop_coded, P_prop)

data Color : Type 0 where
  red green blue : Color

axiom coded_color : Coded Color

data Void : Type 0 where

data Wrap (A : Type 0) : Type 0 where
  wrap : A → Wrap A

data Dep (F : ℕ → Type 0) : Type 0 where
  some : (n : ℕ) → F n → P n → Dep F
  several : List Color → Dep F
  none : Dep F

data High {ℓ} (A : Type ℓ) : Type ℓ where
  low : High A
  high : A → ℕ → High A

data Bad : Type 0 where
  fine : ℕ → Bad
  fun : ℕ → (ℕ → ℕ) → Bad

data Circle : Type 0 where
  base : Circle
  loop : (i : 𝕀) → Circle [ i = 0 ↦ base | i = 1 ↦ base ]

data Is (n : ℕ) : ℕ → Type 0 where
  is : Is n n

record Basket : Type 0 where
  top : Wrap Color
  rest : List (Result Color Void)

abbrev found : Coded (Color × Wrap ℕ)
found = hlevel (codes, coded_color)
"#;

/// A data type with no recursion, index or path is a retract of the sum of its constructors' fields.
#[test]
fn a_plain_data_type_is_a_sum() {
    for (goal, proof) in [
        ("Coded Color", "= hlevel codes"),
        ("Coded Void", "= hlevel codes"),
        ("Coded Basket", "= hlevel codes"),
        ("Coded Basket", "= hlevel (coded_result, codes)"),
        ("Coded Basket", "= hlevel (result_set, codes)"),
        (
            "Coded Color",
            "= hlevel (coded_result, coded_unit, coded_by)",
        ),
        ("Coded (Dec (P zero))", "= hlevel codes"),
        (
            "(F : ℕ → Type 0) → ((n : ℕ) → Coded (F n)) → Coded (Dep F)",
            "F c = hlevel codes",
        ),
        ("IsSet Color", "= hlevel sum_set"),
        ("IsProp Void", "= hlevel"),
        ("(n : ℕ) → IsProp (Wrap (P n))", "n = hlevel P_prop"),
        (
            "(A : Type 1) → IsSet A → IsSet (High A)",
            "A s = hlevel (sum_set, ℕ_set)",
        ),
        (
            "(a b : Color) → IsProp (Path Color a b)",
            "a b = hlevel (coded_set, codes)",
        ),
        // (a listed lemma goes first)
        (
            "Path (Coded (Color × Wrap ℕ)) found (coded_pair coded_color (λ _. coded_by ℕ coded_nat (elim [ wrap n ↦ n ]) (λ n. wrap n) (elim [ wrap n ↦ λ _. wrap n ])))",
            "= λ _. found",
        ),
    ] {
        let (status, said, _) = told_after(DATA, goal, proof);
        assert_eq!(status, Status::Admitted, "{goal}: {said}");
    }
    let all = "(coded_result, result_set, sum_set, coded_set, codes)";
    for (goal, list, left) in [
        ("Coded Bad", "codes", "Coded (ℕ → ℕ)"),
        ("Coded Bad", "(facts_coded, codes)", "Coded (ℕ → ℕ)"),
        ("Coded (Wrap (List Bad))", all, "Coded (ℕ → ℕ)"),
        ("Coded (Result Bad ℕ ⊎ ℕ)", all, "Coded (ℕ → ℕ)"),
        ("Coded Circle", "codes", "Coded Circle"),
        ("Coded (Is zero zero)", "codes", "Coded (Is 0 0)"),
        ("Coded (List ℕ)", "(coded_by, coded_sum)", "Coded (List ℕ)"),
        ("Coded ⊥", "(coded_by, coded_sum)", "Coded ⊥"),
        ("IsProp Color", "codes", "IsProp Color"),
        ("IsSet Circle", "P_prop", "IsSet Circle"),
    ] {
        let (_, said, steps) = told_after(DATA, goal, &format!("= hlevel {list}"));
        assert!(said.contains(&format!("nothing proves `{left}`")), "{said}");
        assert!(steps < 300_000, "{goal}: {steps}");
    }
    let wide: String = (0..200).map(|n| format!("  c{n} : ℕ → Wide\n")).collect();
    let before = format!("{DATA}\ndata Wide : Type 0 where\n{wide}");
    let (status, said, _) = told_after(&before, "Coded Wide", "= hlevel codes");
    assert_eq!(status, Status::Admitted, "{said}");
}

/// Lemmas whose premises grow have somewhere to go at each data type.
#[test]
fn the_try_by_cases_does_not_multiply() {
    let along = "(to : A → B) (from : B → A) → ((x : A) → Path A (from (to x)) x) → Coded A";
    let before = format!(
        "{DATA}
axiom by_wraps : {{A : Type 0}} (B : Type 0) → Coded (Wrap (Wrap B)) → {along}
axiom by_twice : {{A : Type 0}} (B : Type 0) → Coded (B ⊎ B) → {along}
axiom wrapped : {{A : Type 0}} → Coded (Wrap (Wrap A)) → Coded A
axiom unwrapped : {{A : Type 0}} → Coded (Wrap A) → Coded A
axiom known : Coded (Wrap Bad)
ruleset many = (by_wraps, by_twice, coded_by, coded_sum, coded_unit, coded_nat, wrapped, unwrapped)
"
    );
    let (_, said, steps) = told_after(&before, "Coded (Wrap Bad)", "= hlevel many");
    assert!(said.contains("nothing proves"), "{said}");
    assert!(steps < 100_000, "{steps}");
    let proof = "= first_of (hlevel many, search known)";
    let (status, said, _) = told_after(&before, "Coded (Wrap Bad)", proof);
    assert_eq!(status, Status::Admitted, "{said}");
}

#[test]
fn a_refusal_names_what_is_left() {
    for (ty, left) in [
        ("P n × ℕ × P n", "`IsProp ℕ`"),
        ("(k : ℕ) → P k → S k", "`(x : ℕ) → IsProp (S x)`"),
        ("Path (List (S n)) nil nil", "`IsSet (S n)`"),
        ("(a : S n) → Path (S n) a a", "IsSet (S n)`"),
    ] {
        let goal = format!("(n : ℕ) → IsProp ({ty})");
        let (status, said, _) = told(&goal, "n = hlevel (P_prop, List_set)");
        assert_eq!(status, Status::Rejected, "{ty}");
        assert!(
            said.contains("nothing proves") && said.contains(left),
            "{said}"
        );
    }
}

const SETS: &str = r#"
data At' {A : Type 0} (a : A) : Type 0 where

data Ord : Type 0 where
  zero' : Ord
  limit : ℕ → (ℕ → ℕ → Ord) → Ord → Ord

data Tree {ℓ κ} (A : Type ℓ) (B : A → Type κ) : Type (ℓ ⊔ κ) where
  sup : (a : A) → (B a → Tree A B) → Tree A B

data Mixed : Type 0 where
  none : Mixed
  some : Mixed → (n : ℕ) → Mixed → S n → (S n → Mixed) → Mixed
  hidden : {n : ℕ} → At' n → Mixed

mutual
  data Small : Type 0 where
    small : Small
  data Large : Type 0 where
    large : Small → S zero → Large → Large
    other : ℕ → List ℕ → ℕ → Large
  data Empty : Type 0 where

data Up' (F : Type 0 → Type 0) (A : Type 0) : Type 0 where
  up : F (F A) → Up' F A → Up' F A

abbrev El : ℕ → Type 0
El zero = Ord
El (suc n) = List (El n)

Shut : Type 0
Shut = ℕ

data Vec : ℕ → Type 0 where
  vnil : Vec zero
"#;

/// A data type with no index and no path constructor is a set by its fields that do not recur.
#[test]
fn a_plain_data_type_is_a_set_by_its_fields() {
    for (goal, proof) in [
        (
            "IsSet ℕ × IsSet Ord × IsSet Small × IsSet Empty",
            "= (hlevel, hlevel, hlevel, hlevel)",
        ),
        (
            "(A : Type 1) (B : A → Type 0) → IsSet A → IsSet (Tree A B)",
            "A B h = hlevel",
        ),
        (
            "((n : ℕ) → IsSet (S n)) → IsSet (Mixed × Large)",
            "h = hlevel",
        ),
        (
            "(A : Type 0) → IsSet A → IsSet (Dec A) × IsSet (Prim.Derive.Or A ℕ)",
            "A h = (hlevel, hlevel)",
        ),
        (
            "IsSet (Up' List (Up' List ℕ)) × IsSet (El (suc (suc zero)))",
            "= (hlevel, hlevel)",
        ),
        (
            "(a b : List Ord) → IsProp (Path (List Ord) a b)",
            "a b = hlevel",
        ),
        // its statement: a premise for each constructor, of the sorts that are reached, that has a field which does not recur
        (
            "(A : Type 0) → IsSet A → IsSet (List A)",
            "= List.set_by_fields",
        ),
        (
            "IsSet ((n : ℕ) × S n) → IsSet ((n : ℕ) × At' n) → IsSet Mixed",
            "= Mixed.set_by_fields",
        ),
        (
            "IsSet (S zero) → IsSet (ℕ × List ℕ × ℕ) → IsSet Large",
            "= Large.set_by_fields",
        ),
        ("IsSet Small", "= Small.set_by_fields"),
        // a listed lemma goes first
        (
            "At' {A = IsSet (List ℕ)} (hlevel (List_set, ℕ_set)) → At' {A = IsSet (List ℕ)} (List_set ℕ_set)",
            "a = a",
        ),
    ] {
        let (status, said, _) = told_after(SETS, goal, proof);
        assert_eq!(status, Status::Admitted, "{goal}: {said}");
    }
    for (goal, left) in [
        ("IsSet Mixed", "(x : ℕ) → IsSet (S x)"),
        ("IsSet (List Shut)", "IsSet Shut"),
        ("IsSet (Vec zero)", "IsSet (Vec 0)"),
        ("IsSet (Up' List (S zero))", "IsSet (S 0)"),
        ("IsProp Ord", "IsProp Ord"),
    ] {
        let (_, said, steps) = told_after(SETS, goal, "= hlevel");
        assert!(said.contains(&format!("nothing proves `{left}`")), "{said}");
        assert_eq!(
            said.contains("has an index"),
            goal.contains("Vec"),
            "{said}"
        );
        assert!(steps < 20_000, "{goal}: {steps}");
    }
}

/// Equality of such a type is decided by its fields, if no recursive field is a function; and the decision computes.
#[test]
fn equality_is_decided_by_the_fields() {
    let more = format!(
        "{SETS}\nrecord Pt : Type 0 where\n  x : ℕ\n  y : List ℕ\n  z : Small\n\n\
         data Three : Type 0 where\n  three : ℕ → Pt → Unit {{0}} → Three → Three\n  stop : Three\n\n\
         abbrev dec : Discrete Three\ndec = hlevel\n\nabbrev says : {{A : Type 0}} → Dec A → ℕ\nsays = elim [ yes _ ↦ suc zero | no _ ↦ zero ]\n\n\
         abbrev at : ℕ → Three\nat n = three zero (record {{ x = n; y = cons n nil; z = small }}) tt stop\n\n\
         axiom hedberg : {{A : Type 0}} → Discrete A → IsSet A\naxiom set_dec : {{A : Type 0}} → IsSet A → Discrete A\n\
         axiom list_dec : {{A : Type 0}} → Discrete A → Discrete (List A)\n"
    );
    for (goal, proof) in [
        ("Id ℕ (says (dec (at zero) (at zero))) (suc zero)", "= refl"),
        ("Id ℕ (says (dec (at zero) (at (suc zero)))) zero", "= refl"),
        (
            "(A : Type 0) → Discrete A → Discrete (List (A × ℕ × A))",
            "A d = hlevel",
        ),
        (
            "Discrete (S zero) → Discrete (List (List (S zero)))",
            "d = hlevel list_dec",
        ),
        (
            "((x y : S zero) → Dec (Path (S zero) y x)) → Discrete (S zero)",
            "flip = hlevel",
        ),
        (
            "Discrete (S zero) → IsSet (List (S zero))",
            "d = hlevel hedberg",
        ),
        (
            "IsSet (S zero) → Discrete (S zero × ℕ)",
            "s = hlevel (hedberg, set_dec)",
        ),
        ("(a b : Pt) → Dec (Path Pt a b)", "a b = hlevel"),
        ("(a b : Pt) → Dec (Path Pt a b)", "a = hlevel"),
        ("(n : ℕ) → Dec (Path Three (at n) stop)", "n = hlevel"),
        (
            "Discrete (S zero) → Discrete (ℕ × List ℕ × ℕ) → Discrete Large",
            "= Large.discrete_by_fields",
        ),
    ] {
        let (status, said, _) = told_after(&more, goal, proof);
        assert_eq!(status, Status::Admitted, "{goal}: {said}");
    }
    for (goal, proof, words) in [
        ("Discrete Ord", "= hlevel", "nothing proves `Discrete Ord`"),
        (
            "(a b : Ord) → Dec (Path Ord a b)",
            "a b = hlevel",
            "nothing proves `(x : Ord) → (y : Ord) → Dec",
        ),
        ("Dec (S zero)", "= hlevel", "The goal is `Dec (S 0)`"),
        (
            "Discrete Large",
            "= hlevel",
            "nothing proves `Discrete (S 0)`",
        ),
        (
            "Discrete (S zero)",
            "= hlevel (hedberg, set_dec)",
            "nothing proves",
        ),
        (
            "IsSet (S zero)",
            "= hlevel (set_dec, hedberg)",
            "nothing proves",
        ),
        (
            "Discrete Ord",
            "= Ord.discrete_by_fields",
            "cannot be decided",
        ),
    ] {
        let (_, said, steps) = told_after(&more, goal, proof);
        assert!(
            said.contains(words) && steps < 30_000,
            "{goal}: {steps} {said}"
        );
    }
}

/// Where a limit has stopped what is derived for the type, the call is told to rest on that, and not that nothing proves its goal.
#[test]
fn a_type_for_which_nothing_could_be_derived_is_named() {
    let text = "data N : Type 0 where\n  z : N\n  s : N → N\n  t : N → N → N\n  u v w a b c d e f g h i j k l m n o p q r x y aa ab ac ad ae af ag ah ai aj ak al am an ao : N → N\n\nit : IsSet N\nit = hlevel\n";
    let said = antt_terms::with_large_stack(move |stack| {
        let mut ladder = [
            20_000, 14_000, 10_000, 7_000, 5_000, 3_500, 2_500, 1_700, 1_200,
        ]
        .into_iter()
        .map(|steps| {
            let limits = antt_terms::store::Limits::on(stack).with_max_steps(steps);
            crate::session::check_file_with(text, crate::session::CheckOptions::under(limits))
        });
        let c = (ladder.find(|c| c.decls[0].status == Status::Rejected))
            .expect("a limit that stops it");
        c.decls[1].errors[0].kind.clone()
    });
    assert_eq!(said, crate::elab::error::ElabErrorKind::DependsOnUnadmitted);
}

/// What a goal shows of such a proof, folded and unfolded, can be written where it is shown, under the `use` lines that it supposes.
#[test]
fn a_set_by_its_fields_reads_back() {
    let (goal, hole) = ("At' {A = IsSet (List Ord)} hlevel", "= ?h");
    let text = move |goal: &str| format!("{PRE}{SETS}\nt : {goal}\nt {hole}\n");
    let shown = antt_terms::with_large_stack(move |stack| {
        let c = check_file(&text(goal), stack);
        let g = &c.decls.last().expect("t").goals[0];
        [
            glued_with_lines(g),
            normal_with_lines(g).expect("it unfolds"),
        ]
    });
    assert_eq!(
        shown[0],
        "At' (List.set_by_fields Ord (Ord.set_by_fields ℕ.set_by_fields))"
    );
    for shown in shown {
        let (lines, shown) = lines_and_text(&shown);
        let (status, said, _) = told_under(&lines, SETS, &format!("{goal} → {shown}"), "a = a");
        assert_eq!(status, Status::Admitted, "{shown}: {said}");
    }
}

/// Goals that convert get one verdict: a rule is fitted, and a premise is placed, by normal forms.
#[test]
fn the_verdict_does_not_turn_on_how_the_goal_is_written() {
    let more = "axiom T : Type 0\naxiom L : Type 0 → Type 0\naxiom M : Type 0 → Type 0\naxiom T_set : IsSet T\n\
                axiom twofold : {A : Type 0} → IsSet A → IsSet (L (L A))\naxiom M_set : {A : Type 0} → IsSet A → IsSet (M A)\n\
                axiom aside : (A : Type 0) → IsSet (M T) → IsSet (L A)\n\n\
                abbrev First : Type 0 → Type 0 → Type 0\nFirst A B = A\n\nabbrev D : Type 0\nD = L (M T)\n\n\
                axiom by_second : (A : Type 0) → M A → IsSet (First T A)\naxiom m : M ℕ\n\n\
                abbrev El : ℕ → Type 0\nEl zero = T\nEl (suc n) = El n × El n\n\naxiom El_set : (n : ℕ) → IsSet (El n)\n\n\
                record Row : Type 1 where\n  Of : Type 0\n  More : Type 0\n\naxiom Z : Row → Type 0\n\n\
                abbrev row : Row\nrow = record { Of = T; More = T }\n\nabbrev next : Row → Row\nnext r = record { Of = r.Of; More = Z r }\n\n\
                axiom next_set : (r : Row) → IsSet (Z (next r))\n\n\
                axiom N {ℓ} : Type ℓ → Type ℓ\naxiom N_set {ℓ} : (A : Type ℓ) → IsSet A → IsSet (N A)\n";
    for (list, admitted, goals) in [
        ("by_second, m", false, ["IsSet (First T ℕ)", "IsSet T"]),
        ("El_set", false, ["IsSet (El zero)", "IsSet T"]),
        (
            "El_set",
            true,
            ["IsSet (El (suc n))", "IsSet (El n × El n)"],
        ),
        (
            "twofold, M_set, T_set",
            true,
            ["IsSet (L D)", "IsSet (L (L (M T)))"],
        ),
        (
            "aside, M_set, T_set",
            false,
            ["IsSet (L (First ℕ (M T)))", "IsSet (L ℕ)"],
        ),
        (
            "N_set, T_set",
            true,
            ["IsSet (N (First T ℕ))", "IsSet (N T)"],
        ),
        (
            "next_set",
            true,
            [
                "IsSet (Z (next row))",
                "IsSet (Z (record { Of = T; More = Z row }))",
            ],
        ),
        (
            "T_set",
            true,
            [
                "IsProp (Path T t t)",
                "(p q : Path T t t) → Path (Path T t t) p q",
            ],
        ),
    ] {
        for goal in goals {
            let goal = format!("(n : ℕ) (t : T) → {goal}");
            let (status, said, _) = told_after(more, &goal, &format!("n t = hlevel ({list})"));
            assert_eq!(status == Status::Admitted, admitted, "{goal}: {said}");
            let a_call = goal.ends_with("(El zero)") || goal.ends_with("(First T ℕ)");
            assert_eq!(
                said.contains("list the lemma applied"),
                a_call,
                "{goal}: {said}"
            );
        }
    }
}

#[test]
fn a_let_may_name_the_type() {
    let more = "record OneAndMore (A : Type 0) : Type 0 where\n  one : A\n  other : List A\n";
    for (fact, ty) in [
        ("IsSet", "List A"),
        ("IsSet", "List (List A)"),
        ("IsSet", "OneAndMore A"),
        ("IsSet", "A × List A"),
        ("Discrete", "List A"),
        ("Discrete", "OneAndMore A"),
    ] {
        let goal = format!("(A : Type 0) → {fact} A → {fact} ({ty})");
        for named in [ty, "List A", "A"] {
            let proof = format!("A h = let X : Type 0 = {named} in hlevel");
            let (status, said, steps) = told_after(more, &goal, &proof);
            assert_eq!(status, Status::Admitted, "{goal}, {named}: {said}");
            assert!(steps < 20_000, "{goal}, {named}: {steps}");
        }
    }
}

/// A call that an `unfolding` line opens has computed: the refusal names the way round, and it serves.
#[test]
fn a_call_that_a_line_opens_shows_no_argument() {
    let more = "Fam : ℕ → Type 0\nFam zero = P zero\nFam (suc n) = P (suc n)\n\n\
                axiom Fam_prop : (n : ℕ) → IsProp (Fam n)\n\n\
                found : IsProp (Fam zero)\nfound = hlevel Fam_prop\n";
    let goal = "IsProp (Fam zero)\nunfolding Fam found";
    let (status, said, _) = told_after(more, goal, "= hlevel Fam_prop");
    assert_ne!(status, Status::Admitted);
    assert!(said.contains("a definition of its own"), "{said}");
    assert_eq!(told_after(more, goal, "= found").0, Status::Admitted);
}

/// Listed terms of a record type close a lemma's premises. The lemma is not copied for each choice of them, unless a term shows what the goal does not.
#[test]
fn listed_facts_do_not_multiply() {
    let more = "axiom J : Type 0 → Type 0 → Type 0\naxiom both3 : (A B C : Type 0) → Coded A → Coded B → Coded C → Coded (J (J A B) C)\n\
                axiom plain2 : (A B : Type 0) → Coded A → Coded B → Coded (J A B)\n\
                axiom by_any : (A : Type 0) → Coded A → IsProp (P zero)\n";
    let steps = |n: usize| {
        let each = |f: &dyn Fn(usize) -> String, by| (0..n).map(f).collect::<Vec<_>>().join(by);
        let goal = format!(
            "({} : Type 0) (c : (A : Type 0) → List A → Coded A) → {} → Coded ({})",
            each(&|i| format!("A{i}"), " "),
            each(&|i| format!("List A{i}"), " → "),
            (1..n).fold("A0".to_string(), |rest, i| format!("J A{i} ({rest})"))
        );
        let proof = format!(
            "{} c {} = hlevel (both3, plain2, {})",
            each(&|i| format!("A{i}"), " "),
            each(&|i| format!("l{i}"), " "),
            each(&|i| format!("c A{i} l{i}"), ", ")
        );
        let (status, said, steps) = told_after(more, &goal, &proof);
        assert_eq!(status, Status::Admitted, "{said}");
        steps
    };
    assert!(steps(16) < 4 * steps(8));
    // (what the goal does not show; and a conclusion that has computed)
    let more = format!(
        "{more}abbrev First : Type 0 → Type 0 → Type 0\nFirst A B = A\n\naxiom dropped : (A B : Type 0) → Coded B → Coded (First A B)\n"
    );
    for (goal, proof) in [
        ("Coded ℕ → IsProp (P zero)", "c = hlevel (by_any, c)"),
        ("Coded ℕ → Coded (List ℕ)", "c = hlevel (dropped, c)"),
    ] {
        let (status, said, _) = told_after(&more, goal, proof);
        assert_eq!(status, Status::Admitted, "{said}");
    }
    // (two lemmas whose names read alike once they are cut short)
    let long = "x".repeat(200);
    let more = more.replace("plain2", &format!("{long}1"));
    let more = more.replace("dropped", &format!("{long}2"));
    for (a, b) in [(1, 2), (2, 1)] {
        let proof = format!("c = hlevel ({long}{a}, {long}{b}, c)");
        let (status, said, _) = told_after(&more, "Coded ℕ → Coded (List ℕ)", &proof);
        assert_eq!(status, Status::Admitted, "{said}");
    }
}

/// An argument that is a path, applied to a dimension, fits a term that is stuck so.
#[test]
fn a_path_that_is_applied_is_shown() {
    let more = "abbrev On : {A B : Type 0} → Path (Type 0) A B → 𝕀 → Type 0\nOn p i = p i\n";
    for its in ["On q i", "q i"] {
        let goal = format!(
            "(i : 𝕀) → ((A B : Type 0) (p : Path (Type 0) A B) → IsSet (On p i)) → (C E : Type 0) (q : Path (Type 0) C E) → IsSet ({its})"
        );
        let (status, said, _) = told_after(more, &goal, "i h C E q = hlevel h");
        assert_eq!(status, Status::Admitted, "{said}");
    }
}

/// An entry that is stuck on the goal's own variable ends as the goal does. One that is a pair, or a universe, does not.
#[test]
fn an_entry_ends_as_the_goal_does_by_its_variable() {
    for (goal, admitted) in [
        ("(s : record { T : Type 0 }) → s.T → s.T", true),
        ("(A : Type 0) → A × A → A × A", false),
        ("(A : Type 0) → Type 0 → Type 0", false),
    ] {
        let (status, said, _) = told(goal, "s x = hlevel x");
        assert_eq!(status == Status::Admitted, admitted, "{goal}: {said}");
    }
}

/// A term of data is a choice, which is not made for the author.
#[test]
fn a_goal_of_data_is_refused() {
    for goal in ["(A : Type 0) → A → A", "(A : Type 0) → ℕ → ℕ"] {
        let (_, said, _) = told(goal, "A x = hlevel (P_prop, coded_nat)");
        assert!(said.contains("`hlevel` proves `IsProp T`"), "{said}");
    }
}

#[test]
fn what_might_not_end_leads_no_further() {
    let list = "(grows, stays, again, coded_set, set_coded, prop_coded)";
    for (goal, proof) in [
        ("IsSet (S zero)", format!("= hlevel {list}")),
        ("Coded (S zero)", format!("= hlevel {list}")),
        ("IsProp (S zero)", "= hlevel S_up".to_string()),
        ("IsProp (S zero)", "= hlevel step".to_string()),
        (
            "IsProp (Fr (Up ((C : Type 0) → IsProp (Fr C) → IsProp C)))",
            "= hlevel mints".to_string(),
        ),
        ("St {0} ℕ", "= hlevel climbs".to_string()),
        ("At zero", "= hlevel keeps".to_string()),
        ("Two (List ℕ) ℕ", "= hlevel (twin, halves)".to_string()),
        ("At2 ℕ zero", "= hlevel renews".to_string()),
        (
            "Mark (List ℕ) → Coded (List ℕ)",
            "m = hlevel (by_a_mark, m)".to_string(),
        ),
        ("Coded ℕ", "= hlevel by_a_name".to_string()),
        ("IsProp (S zero)", "= hlevel by_the_next".to_string()),
        (
            "Coded (ℕ × ℕ × ℕ)",
            "= hlevel (by_both, both_by)".to_string(),
        ),
        ("Coded (R zero)", "= hlevel coded_again".to_string()),
        (
            "IsProp (At2 ℕ (suc zero))",
            "= hlevel lends_by_cases".to_string(),
        ),
        ("IsSet (List (S zero))", "= hlevel lends".to_string()),
        (
            "IsProp (Ap (Lm (λ n. Ap n n)) (Lm (λ n. Ap n n)))",
            "= hlevel beta".to_string(),
        ),
        ("IsProp (Far zero)", "= hlevel by_a_record".to_string()),
        (
            "At (suc zero)",
            "= hlevel (by_a_path, to_a_path)".to_string(),
        ),
        ("IsProp (G S zero)", "= hlevel (there, back)".to_string()),
        ("IsProp (S (suc zero))", "= hlevel brings".to_string()),
        (
            "((A : Type 0) → IsSet (List A) → IsSet A) → IsSet (S zero)",
            "h = hlevel".to_string(),
        ),
    ] {
        let (_, said, steps) = told(goal, &proof);
        assert!(said.contains("nothing proves"), "{said}");
        assert!(steps < 50_000, "{steps}");
    }
    let (_, said, _) = told("IsProp (S zero)", "= hlevel S_up");
    assert!(said.contains("Not every way was tried: `S_up`"), "{said}");
    let (status, said, _) = told("IsSet (List ℕ) → IsSet ℕ", "h = hlevel grows");
    assert_eq!(status, Status::Admitted, "{said}");
}

/// What another part has proved is not at hand, so neither the order of the parts nor a neighbor turns the verdict.
#[test]
fn a_premise_on_other_terms_must_be_at_hand() {
    for ty in [
        "S zero",
        "(P zero × P zero) × S zero",
        "S zero × (P zero × P zero)",
    ] {
        let (_, said, _) = told(&format!("IsProp ({ty})"), "= hlevel (S_prop, P_prop)");
        assert!(said.contains("Not every way was tried: `S_prop`"), "{said}");
    }
}

/// A lemma that turns its goal's terms round serves as often as it takes, whatever stands beside the goal; and statements that imply one another are not tried in every order.
#[test]
fn steps_across_have_no_count_and_no_order() {
    let before = "axiom Rot : ℕ → ℕ → ℕ → ℕ → Type 0
axiom Of : ℕ → ℕ → ℕ → ℕ → Type 0
axiom rot : (x y z w : ℕ) → Rot y z w x → Rot x y z w
axiom of_prop : (x y z w : ℕ) → Rot x y z w → IsProp (Of x y z w)";
    for ty in [
        "Of a b c d",
        "Of a b c d × Of b c d a",
        "Of b c d a × Of a b c d",
    ] {
        let goal = format!("(a b c d : ℕ) → Rot d a b c → IsProp ({ty})");
        let (status, said, _) = told_after(before, &goal, "a b c d h = hlevel (rot, of_prop)");
        assert_eq!(status, Status::Admitted, "{said}");
    }
    // (`K1 n` is first met while `K0 n`, which it needs, is under way)
    let before = "axiom K : ℕ → Type 0
axiom K0 : ℕ → Type 0
axiom K1 : ℕ → Type 0
axiom K2 : ℕ → Type 0
axiom both : (n : ℕ) → K0 n → K1 n → K n
axiom by_1 : (n : ℕ) → K1 n → K0 n
axiom by_0 : (n : ℕ) → K0 n → K1 n
axiom by_2 : (n : ℕ) → K2 n → K0 n
axiom by_k : (n : ℕ) → K n → K2 n";
    for list in [
        "both, by_1, by_0, by_2, by_k",
        "by_k, by_2, by_0, by_1, both",
    ] {
        let goal = "(n : ℕ) → ((k : ℕ) → P k → K2 k) → ((k : ℕ) → P k) → K n";
        let (status, said, _) = told_after(before, goal, &format!("n f p = hlevel ({list})"));
        assert_eq!(status, Status::Admitted, "{said}");
    }
    let pairs = || (0..9).flat_map(|a| (0..9).map(move |b| (a, b)));
    let mut before: String = (0..9)
        .map(|a| format!("axiom M{a} : ℕ → Type 0\n"))
        .collect();
    before.extend(pairs().map(|(a, b)| format!("axiom m{a}{b} : (n : ℕ) → M{a} n → M{b} n\n")));
    let list: Vec<String> = pairs().map(|(a, b)| format!("m{a}{b}")).collect();
    let proof = format!("= hlevel ({})", list.join(", "));
    let (_, said, steps) = told_after(&before, "M0 zero", &proof);
    assert!(said.contains("nothing proves"), "{said}");
    assert!(steps < 500_000, "{steps}");
}

#[test]
fn no_count_of_steps_refuses() {
    let axioms: String = (0..400).map(|n| format!("axiom n{n} : ℕ\n")).collect();
    let in_a_row = (1..400).fold("P n0".into(), |rest, n| format!("P n{n} × ({rest})"));
    let goal = format!("IsProp ({in_a_row})");
    let (status, said, _) = told_after(&axioms, &goal, "= hlevel P_prop");
    assert_eq!(status, Status::Admitted, "{said}");
    let dear = "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\nabbrev Dear : ℕ → Type 0\nDear zero = P zero\nDear (suc n) = Dear n\n";
    let goal = format!(
        "IsProp (Dear ({}suc zero{}))",
        "dbl (".repeat(23),
        ")".repeat(23)
    );
    let (status, said, steps) = told_after(dear, &goal, "= hlevel P_prop");
    assert_eq!(status, Status::Admitted, "{said}");
    assert!(
        steps > 10_000_000,
        "{steps}: the goal is to pass a call's ceiling"
    );
    // (written out, `b30` has 2³⁰ leaves)
    let before = "axiom g : ℕ → ℕ → ℕ
axiom At2_set : (A : Type 0) (n : ℕ) → IsSet A → IsSet (At2 A n)";
    let twice = |n: usize| format!("let b{} : ℕ = g b{n} b{n} in ", n + 1);
    let lets: String = (0..30).map(twice).collect();
    let goal = format!("(b0 : ℕ) → {lets}IsSet (At2 (At2 (At2 ℕ b0) b30) b30)");
    let (status, said, steps) = told_after(before, &goal, "b0 = hlevel (At2_set, ℕ_set)");
    assert_eq!(status, Status::Admitted, "{said}");
    assert!(steps < 50_000, "{steps}");
}

/// A part that fails is met again under each rule that fits a type around it.
#[test]
fn a_refusal_does_not_double_with_each_level() {
    let deep = (0..16).fold("S n".to_string(), |t, _| format!("(P n × {t})"));
    let row = format!("({}ℕ)", "P n → ".repeat(16));
    for (says, ty) in [("IsProp", &deep), ("IsSet", &deep), ("IsProp", &row)] {
        let goal = format!("(n : ℕ) → {says} {ty}");
        let (status, said, steps) = told(&goal, "n = hlevel (pair_prop, twice, P_prop)");
        assert_eq!(status, Status::Rejected);
        assert!(steps < 500_000, "{steps}: {said}");
    }
}

/// A goal that has failed is not tried again under variables that can prove nothing, such as those that `Discrete T` binds; it is under a hypothesis that can.
#[test]
fn a_failure_holds_under_variables_that_prove_nothing() {
    let nest = |first: &str| (0..16).fold(first.to_string(), |t, _| format!("({t} × A)"));
    for (first, wanted) in [("ℕ", Status::Admitted), ("(ℕ → A)", Status::Rejected)] {
        let goal = format!("(A : Type 0) → Discrete A → Discrete {}", nest(first));
        let (status, said, steps) = told(&goal, "= hlevel");
        assert!(status == wanted && steps < 100_000, "{steps}: {said}");
    }
    let before = "axiom T : Type 0\naxiom Foo : Type 0\naxiom foo : Foo\naxiom X : Type 0 → Type 0 → Type 0
axiom hedberg : {A : Type 0} → Discrete A → IsSet A\naxiom set_dec : {A : Type 0} → IsSet A → Discrete A
axiom lent : (ℕ → IsProp T → IsProp T) → IsProp (X T (ℕ → IsProp T))\naxiom alone' : IsProp T → IsProp (X T (ℕ → IsProp T))
abbrev H : Type 0\nH = (u v : T) → Foo → Dec (Path T u v)
axiom plain : Discrete T → IsProp (X T H)\naxiom given : (H → ℕ → Discrete T) → IsProp (X T H)
axiom by_set : (x y : T) → IsSet T → Dec (Path T x y)\naxiom direct : (x y : T) → Foo → Dec (Path T x y)
axiom both : (A : Type 0) → Discrete A → IsSet A → IsProp (X A A × A)\naxiom again' : Discrete T → IsSet T\n";
    for (goal, list) in [
        // (a hypothesis that says a level, and one that ends in `Dec`)
        ("IsProp (X T (ℕ → IsProp T))", "alone', lent"),
        ("IsProp (X T H)", "plain, given, foo"),
        // (`IsSet T` fails while `Discrete T` is under way, and not afterward)
        ("IsProp (X T T × T)", "both, by_set, direct, foo, hedberg"),
    ] {
        let (status, said, _) = told_after(before, goal, &format!("= hlevel ({list})"));
        assert_eq!(status, Status::Admitted, "{goal}: {said}");
    }
    // (a row of steps across is tried again where its goals are bound)
    let row = "axiom Ru : (A : Type 0) → A → A → Type 0\naxiom Rg : (A : Type 0) → A → A → Type 0\naxiom Rw : (A : Type 0) → A → A → Type 0\naxiom Rv : (A : Type 0) → A → A → Type 0
axiom ra : (x y : T) → Ru T x y → Rw T x y → Dec (Path T x y)\naxiom rc : (x y : T) → Rg T x y → Ru T x y\naxiom rd : (x y : T) → Rv T x y → Ru T x y
axiom rv : (x y : T) → Foo → Rv T x y\naxiom re : (x y : T) → Ru T x y → Rg T x y\naxiom rf : (x y : T) → Rg T x y → Rw T x y\n";
    let proof = "= hlevel (hedberg, ra, rc, rd, rv, re, rf, foo)";
    let (status, said, _) = told_after(&format!("{before}{row}"), "IsSet T", proof);
    assert_eq!(status, Status::Admitted, "{said}");
    // (a premise that binds a path's ends anew is a step down once)
    let anew = "axiom anew : ((x y : T) → Foo → Dec (Path T x y)) → Discrete T\n";
    let (_, said, steps) = told_after(&format!("{before}{anew}"), "Discrete T", "= hlevel anew");
    assert!(said.contains("nothing proves") && steps < 30_000, "{said}");
    let once =
        "axiom point : T → IsProp T\naxiom once : ((x y : T) → T → Path T x y) → Discrete T\n";
    let proof = "= hlevel (once, point)";
    let (status, said, _) = told_after(&format!("{before}{once}"), "Discrete T", proof);
    assert_eq!(status, Status::Admitted, "{said}");
    // (a goal that was met under the binders is not held against a later one)
    let proof = "= hlevel (again', hedberg, set_dec)";
    let (_, said, _) = told_after(before, "Discrete T", proof);
    assert!(said.contains("nothing proves"), "{said}");
}

/// What is proved once serves again, in the search and in the term.
#[test]
fn a_shared_part_is_proved_once() {
    let mut before = "abbrev T0 : Type 0\nT0 = P zero\n".to_string();
    for n in 1..=30 {
        let m = n - 1;
        before += &format!("abbrev T{n} : Type 0\nT{n} = T{m} × (ℕ → T{m}) × T{m}\n");
    }
    for goal in ["IsProp T30", "IsSet T30"] {
        let (status, said, steps) = told_after(&before, goal, "= hlevel P_prop");
        assert_eq!(status, Status::Admitted, "{said}");
        assert!(steps < 500_000, "{steps}");
    }
}

/// Where what is left speaks of a type that is stuck on a definition, the refusal asks for that definition, and antt tries the line. Not for one that stands in a data type's argument.
#[test]
fn a_type_that_does_not_unfold_is_asked_for() {
    let before = "F : ℕ → Type 0\nF n = Unit {0}\n\ng : ℕ → ℕ\ng n = n\n";
    for (goal, asks) in [
        ("IsProp (F zero)", true),
        ("IsSet (F zero × Unit {0})", true),
        ("(n : ℕ) → IsProp ((k : ℕ) → F k)", true),
        ("IsProp (Id ℕ (g zero) zero)", false),
        ("(T : ℕ → Type 0) → IsProp (T (g zero))", false),
    ] {
        let src = format!("{PRE}\n{before}\nit : {goal}\nit = hlevel\n");
        let notes = antt_terms::with_large_stack(move |_| {
            let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
            assert_eq!(d.status, Status::Rejected);
            format!("{:?}", d.notes)
        });
        assert_eq!(notes.contains("unfolding"), asks, "{goal}: {notes}");
        assert_eq!(notes.contains("`unfolding F`"), asks, "{goal}: {notes}");
    }
}

/// A statement that is data keeps the row: the code of four fields nests to the right.
#[test]
fn a_code_keeps_the_shape_of_the_row() {
    let more = "data Form : Type 0 where\n  tip : Form\n  fork : Form → Form → Form\n\n\
                record Has (A : Type 0) : Type 0 where\n  is : Form\n\nrecord Four : Type 0 where\n  a : ℕ\n  b : ℕ\n  c : ℕ\n  d : ℕ\n\n\
                abbrev of_nat : Has ℕ\nof_nat = record { is = tip }\n\n\
                abbrev of_pair : {A B : Type 0} → Has A → Has B → Has (A × B)\nof_pair p q = record { is = fork p.is q.is }\n\n\
                abbrev along : {A B : Type 0} (to : A → B) (from : B → A) → ((x : A) → Path A (from (to x)) x) → Has B → Has A\n\
                along to from back q = record { is = q.is }\n\n\
                abbrev found : Has Four\nfound = hlevel (of_nat, of_pair, along)\n";
    let goal = "Path Form found.is (fork tip (fork tip (fork tip tip)))";
    let (status, said, _) = told_after(more, goal, "= λ _. found.is");
    assert_eq!(status, Status::Admitted, "{said}");
    // (also as the premise of a decision)
    let more = format!(
        "{more}\nrecord Coded_by (A : Type 0) : Type 0 where\n  by : Form\n\nabbrev dec_of : {{A : Type 0}} → Has A → Dec (Coded_by A)\ndec_of h = yes (record {{ by = h.is }})\n\n\
         abbrev decided : Dec (Coded_by Four)\ndecided = hlevel (dec_of, of_nat, of_pair, along)\n"
    );
    let goal = "Path (Dec (Coded_by Four)) decided (dec_of found)";
    let (status, said, _) = told_after(&more, goal, "= λ _. decided");
    assert_eq!(status, Status::Admitted, "{said}");
}

#[test]
fn a_wide_record_is_seen_in_halves() {
    let record = |n: usize, first: &str, field: &dyn Fn(usize) -> String| {
        let fields: String = (0..n).map(|i| format!("  f{i} : {}\n", field(i))).collect();
        format!(
            "axiom N : ℕ → ℕ → ℕ\naxiom P_dec : (n : ℕ) → Dec (P n)\naxiom dec_pair : {{A B : Type 0}} → Dec A → Dec B → Dec (A × B)\n\
             axiom dec_by : {{A B : Type 0}} (to : A → B) (from : B → A) → ((x : A) → Path A (from (to x)) x) → Dec B → Dec A\n\n\
             record Wide (R : Type 0) : Type 0 where\n{first}{fields}\n"
        )
    };
    let number = |i: usize| {
        format!(
            "(N {}zero{} zero)",
            "(suc ".repeat(i % 20),
            ")".repeat(i % 20)
        )
    };
    let apart = |i: usize| format!("P (N {} {})", number(i), number(i / 20));
    let named = |i: usize| match i % 2 {
        0 => apart(i),
        _ => format!(
            "Q (N {} {}) f{}",
            number(i - 1),
            number((i - 1) / 20),
            i - 1
        ),
    };
    for (field, goal, list) in [
        (
            &named as &dyn Fn(usize) -> String,
            "IsProp",
            "(P_prop, Q_prop)",
        ),
        (&apart, "Dec", "(dec_by, dec_pair, P_dec)"),
    ] {
        let steps = |n| {
            let (goal, proof) = (format!("{goal} (Wide ℕ)"), format!("= hlevel {list}"));
            let (status, said, steps) = told_after(&record(n, "", field), &goal, &proof);
            assert_eq!(status, Status::Admitted, "{said}");
            steps
        };
        assert!(steps(200) < 3 * steps(100), "{goal}");
    }
    // (an earlier field is a hypothesis of the later ones: that is found in a row)
    let by_the_first = record(20, "  first : IsProp R\n", &|_| "R".into());
    let goal = "(R : Type 0) → IsProp (IsProp R) → IsProp (Wide R)";
    let (status, said, _) = told_after(&by_the_first, goal, "R h = hlevel");
    assert_eq!(status, Status::Admitted, "{said}");
}

/// Each term names the one before it twice. The proof is bound once at each level, at a type that shares its parts too.
#[test]
fn a_proof_over_shared_terms_is_shared() {
    let before = "axiom op : ℕ → ℕ → ℕ\naxiom op_P : (x y : ℕ) → P x → P y → P (op x y)\n";
    let lets: String = (1..=30)
        .map(|n| format!("let y{n} : ℕ = op (op y{m} a) (op a y{m}) in ", m = n - 1))
        .collect();
    let goal = format!("(a y0 : ℕ) → P a → P y0 → {lets}P y30");
    let (status, said, steps) = told_after(before, &goal, "a y0 p q = hlevel op_P");
    assert!(
        status == Status::Admitted && steps < 1_000_000,
        "{steps} {said}"
    );
    // (a listed hypothesis carries a statement along a retract)
    let goal = "((A B : Type 0) (to : A → B) (from : B → A) → ((a : A) → Path A (from (to a)) a) → Coded B → Coded A) → Coded (ℕ × ℕ × ℕ)";
    let (status, said, _) = told(goal, "by = hlevel (by, coded_pair, coded_nat)");
    assert_eq!(status, Status::Admitted, "{said}");
}

/// A lemma that has lost its name would read as "nothing found".
#[test]
#[expect(clippy::disallowed_methods, reason = "a test's look, after the check")]
fn the_prelude_has_each_lemma_that_a_tactic_names() {
    antt_terms::with_large_stack(|stack| {
        let c = crate::session::check_file_with("", crate::session::CheckOptions::on(stack));
        let lost = antt_tactics::lemmas_named().filter(|it| c.globals.lookup(it).is_none());
        assert_eq!(Vec::from_iter(lost), [""; 0]);
    });
}

/// The words of a call that broke off go by this number.
#[test]
fn the_words_know_a_calls_ceiling() {
    assert_eq!(crate::elab::TACTIC_STEPS, antt_tactics::CEILING);
}
