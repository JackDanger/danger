// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `assumption L` proves a goal by its parts from what is at hand (spec §4.13), end to end.

use crate::session::{Status, check_file};

const PRE: &str = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

axiom P : ℕ → Type 0
axiom Q : (n : ℕ) → P n → Type 0
axiom p_one : P (suc zero)
axiom p_up : (n : ℕ) → P n → P (suc n)

axiom Any {ℓ} : Type 0
axiom any {ℓ} : Any {ℓ}
axiom both {ℓ} : Unit {ℓ} × P zero

abbrev first : ℕ → ℕ → ℕ
first a b = a

abbrev twice : ℕ → ℕ
twice zero = zero
twice (suc n) = suc (suc (twice n))

record In (n : ℕ) : Type 0 where
  here : P n
  next : P (suc n)

record Out (n : ℕ) : Type 0 where
  inner : In n
  again : P n

record Big : Type 1 where
  carrier : Type 0
  law : P zero

record Holds : Type 1 where
  big : Big
"#;

/// What is said of `it : goal`, proved by `proof`: nothing if it is admitted.
fn told_after(before: &str, goal: &str, proof: &str) -> (String, u64) {
    let src = format!("{PRE}\n{before}\nit : {goal}\nit {proof}\n");
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        let said = d.errors.first().map(|e| e.message.to_string());
        assert_eq!(said.is_none(), d.status == Status::Admitted);
        (said.unwrap_or_default(), d.steps.elaboration)
    })
}

#[test]
fn a_record_above_type_0_is_entered_last_if_it_holds_no_type() {
    let before = "record Facts : Type 1 where
  some : (b : Big) × P zero
  n : ℕ
  here : P (suc zero)

record Around : Type 1 where
  it : Facts
  m : ℕ

record Further : Type 1 where
  around : Around
";
    for (goal, proof) in [
        ("Around → (b : Big) × P zero", "c = assumption"),
        ("Around → P (suc zero)", "= assumption"),
        ("Further → P (suc zero) × ℕ", "c = assumption"),
        ("Around → P (suc zero)", "c = first_of (assumption, hlevel)"),
        (
            "(c : Around) → (n : ℕ) × Path ℕ n c.m",
            "c = (assumption, λ _. c.m)",
        ),
    ] {
        assert_eq!(told_after(before, goal, proof).0, "", "{goal}");
    }
    let (said, _) = told_after(
        before,
        "Holds → Around → P zero × P zero",
        "h c = assumption",
    );
    assert_eq!(said, "");
    for call in ["assumption", "search (first (assumption) zero)"] {
        let proof = format!("c = (first_of ({call}, search zero), λ _. c.around.m)");
        let goal = "(c : Further) → (n : ℕ) × Path ℕ n c.around.m";
        assert_eq!(told_after(before, goal, &proof).0, "", "{call}");
    }
    let twice: String = (0..30)
        .map(|j| {
            format!(
                "record D{} : Type 1 where\n  l : D{j}\n  r : D{j}\n\n",
                j + 1
            )
        })
        .collect();
    let twice = format!("{before}\nabbrev D0 : Type 1\nD0 = Facts\n\n{twice}");
    let (said, steps) = told_after(&twice, "D30 → P (suc (suc zero))", "c = assumption");
    assert!(
        said.contains("here not `c.") && steps < 20_000,
        "{said} {steps}"
    );
    let (said, _) = told_after(before, "(Around → P (suc zero)) × P zero", "= assumption");
    assert!(said.contains("`P 0`"), "{said}");
    let (said, _) = told_after(before, "Holds → P zero", "h = assumption");
    assert!(said.contains("here not `h.big`"), "{said}");
}

#[test]
fn the_part_that_is_left_is_told_computed() {
    let (said, _) = told_after(
        "",
        "(n : ℕ) → P n → P n × P (twice (suc n))",
        "n p = assumption",
    );
    assert!(
        said.contains("computed, `P (twice (suc n))` reads `P (suc (suc (twice n)))`"),
        "{said}"
    );
}

/// Cost guard: a part of a goal that a long run computes holds the run's whole state.
#[test]
fn a_goal_is_not_read_back_where_nothing_is_open() {
    let run = "abbrev Run : (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ → Type 0\nRun f zero x y = P (first zero x) × Unit {0}\nRun f (suc k) x y = Run f k (f x y) (f y x)\n";
    let goal = "(f : ℕ → ℕ → ℕ) (x y : ℕ) → P zero → Run f 200 x y";
    let steps = |by: &str| told_after(run, goal, &format!("f x y p = ({by}, tt)"));
    let (said, by_hand) = steps("p");
    assert_eq!(said, "");
    for by in ["search", "assumption"] {
        let (said, steps) = steps(by);
        assert!(
            said.is_empty() && steps < by_hand + 2_000,
            "{by}: {said} {steps}"
        );
    }
}

/// Cost guard: the proof of a pair is not read back at each pair around it.
#[test]
fn nested_pairs_cost_in_proportion() {
    let many = "abbrev Many : ℕ → Type 0\nMany zero = P zero\nMany (suc k) = P zero × Many k\n";
    let steps = |n| {
        let (said, steps) = told_after(many, &format!("P zero → Many {n}"), "p = assumption");
        assert_eq!(said, "");
        steps
    };
    let (one, two) = (steps(100), steps(200));
    assert!(two < one * 4, "{one}, then {two}");
}

#[test]
fn every_part_that_is_left_is_named() {
    let goal = "(n : ℕ) → P n → P zero × P n × ((m : ℕ) → P (twice (suc m))) × In n";
    let (said, _) = told_after("", goal, "n p = assumption");
    let told = "the type `P 0`, nor `(m : ℕ) → P (twice (suc m))`, nor `P (suc n)`";
    let computed = "reads `(m : ℕ) → P (suc (suc (twice m)))`";
    assert!(said.contains(told) && said.contains(computed), "{said}");
    let part = |n: usize| format!("P ({}n{})", "suc (".repeat(n), ")".repeat(n));
    let many: Vec<String> = [1, 1].into_iter().chain(2..13).map(part).collect();
    let goal = format!("(n : ℕ) → {}", many.join(" × "));
    let (said, _) = told_after("", &goal, "n = assumption");
    assert_eq!(said.matches("`P (suc").count(), 11, "{said}");
    assert!(said.contains("nor that of some further part"), "{said}");
    // (a later part that computes long does not take the refusal away, and costs the next call of `first_of` nothing)
    let long = format!("{}suc zero{}", "twice (".repeat(24), ")".repeat(24));
    let long = format!("Path ℕ ({long}) (suc ({long}))");
    let goal = format!("{long} → P (suc zero) × {long}");
    let all = format!("axiom all : {goal}\n");
    let proof = "h = first_of (assumption, assumption (all h))";
    let (said, steps) = told_after(&all, &goal, proof);
    assert!(said.is_empty() && steps < 10_000, "{said} {steps}");
    let (said, _) = told_after("", &goal, "h = assumption");
    assert!(said.contains("has the type `P 1`"), "{said}");
}

#[test]
fn a_part_that_is_left_is_told_as_data() {
    use crate::elab::error::Related;
    let src = format!(
        "{PRE}\nabbrev Next : ℕ → Type 0\nNext n = P (suc n)\n\nit : (n : ℕ) → P n → Next n × ((m : ℕ) → P (twice (suc m)) → Out m → In (twice (suc (suc m))))\nit n p = assumption\n"
    );
    let told = antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        let text = |it| crate::message::antt_syntax::part(it).into_owned();
        let parts = d.errors[0].related.iter().filter_map(|it| match it {
            Related::PartLeft(it) => Some(format!(
                "{:?} {} {:?} {:?}",
                Vec::from_iter(
                    it.binders
                        .iter()
                        .map(|(x, ty)| format!("{x} : {}", text(ty)))
                ),
                text(&it.stated),
                it.computed.as_ref().map(text),
                it.within.as_ref().map(|(under, it)| (under, text(it))),
            )),
            _ => None,
        });
        let json = crate::report::related_json(&d.errors[0].related[1], &|_| ().into());
        assert_eq!(json["binders"][1]["type"], "P (suc (suc (twice m)))");
        let json = crate::report::related_json(&d.errors[0].related[0], &|_| ().into());
        assert_eq!(json["normal"], "P (suc n)");
        parts.take(2).collect::<Vec<_>>()
    });
    assert_eq!(
        told,
        [
            r#"[] Next n None None"#,
            r#"["m : ℕ", "x : P (suc (suc (twice m)))", "x' : Out m"] P (twice (suc (suc m))) Some("P (suc (suc (suc (suc (twice m)))))") Some((3, "In (suc (suc (suc (suc (twice m)))))"))"#,
        ]
    );
}

#[test]
fn the_fragment() {
    for (goal, proof) in [
        (
            "Unit {0} × Path ℕ (twice (suc zero)) (suc (suc zero))",
            "= assumption",
        ),
        (
            "(n : ℕ) → P n → Unit {0} × (ℕ → Path ℕ n n)",
            "= assumption",
        ),
        ("(n : ℕ) → P n → P n", "= assumption"),
        ("P (twice zero) → P zero", "p = assumption"),
        ("P (suc zero)", "= assumption p_one"),
        ("(n : ℕ) → P n → P (suc n)", "= assumption p_up"),
        ("(n : ℕ) → P n → P (suc n)", "n p = assumption (p_up n p)"),
        ("(n : ℕ) → Out n → P (suc n)", "n o = assumption"),
        ("(n : ℕ) → Out n → P (suc n)", "= assumption"),
        ("(n : ℕ) → P (suc n) × P n → In n", "n r = assumption"),
        ("(n : ℕ) → Out n → P n", "n o = assumption"),
        ("(n : ℕ) → Out n → Out n", "n o = assumption"),
        ("(n : ℕ) → P n → (k : ℕ) × P (first n k)", "= assumption"),
        ("ℕ → ((k : ℕ) × P k) → (k : ℕ) × P k", "n r = assumption"),
        ("(n : ℕ) → ℕ", "n = let m : ℕ = n in assumption"),
        ("Holds → P zero", "h = assumption h.big"),
        ("ℕ → ℕ → ℕ", "m n = assumption"),
        ("Any {1}", "= assumption any"),
        ("Unit {2} × P zero", "= assumption both"),
        (
            "(n : ℕ) → P n → P n",
            "n p = first_of (assumption p_one, search)",
        ),
    ] {
        let (said, _) = told_after("", goal, proof);
        assert_eq!(said, "", "{goal}");
    }
}

#[test]
fn a_refusal_names_the_part() {
    for (goal, proof, told) in [
        (
            "(n : ℕ) → P n → P (suc n)",
            "n p = assumption p_up",
            "has the type `P (suc n)`",
        ),
        (
            "(n : ℕ) → P n × P (suc n)",
            "= assumption",
            "has the type `(n : ℕ) → P n`",
        ),
        (
            "((n : ℕ) → P n) → P zero",
            "h = assumption",
            "has the type `P 0`",
        ),
        ("Holds → P zero", "h = assumption", "here not `h.big`"),
        (
            "(n : ℕ) → P n → (k : ℕ) × P k",
            "n p = assumption",
            "has the type `(x : ℕ) × P x`",
        ),
    ] {
        let (said, _) = told_after("", goal, proof);
        assert!(said.contains(told), "{said}");
    }
}

#[test]
fn a_fact_may_lie_at_any_depth() {
    let link = |n: usize| format!("record R{} : Type 0 where\n  down : R{n}\n\n", n + 1);
    let chain: String = (0..300).map(link).collect();
    let before = format!("record R0 : Type 0 where\n  it : P zero\n\n{chain}");
    let (said, steps) = told_after(&before, "R300 → P zero", "r = assumption");
    assert_eq!(said, "");
    assert!(steps < 100_000, "{steps}");
    // (a record that holds 2³⁰ fields is not walked whole for what lies near)
    let link = |n: usize| {
        format!(
            "record D{} : Type 0 where\n  l : D{n}\n  r : D{n}\n\n",
            n + 1
        )
    };
    let before = format!(
        "axiom D0 : Type 0\n\n{}",
        (0..30).map(link).collect::<String>()
    );
    for goal in ["D30 → P zero → P zero", "D30 → P zero → D29"] {
        let (said, _) = told_after(&before, goal, "d p = assumption");
        assert_eq!(said, "");
    }
}
