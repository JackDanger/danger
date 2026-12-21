// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types of goals and hovers are printed with the implicit arguments that a reading of the print does not find (`elab/read_again.rs`).

use crate::session::{Status, check_file};

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data List (A : Type 0) : Type 0 where
  [] : List A
  cons : A → List A → List A

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

infix 4 ◌≋◌
◌≋◌ : {A : Type 0} → A → A → Type 0
x ≋ y = ℕ

none : {A : Type 0} → List A
none = []

append : {A : Type 0} → List A → List A → List A
append xs ys = ys

length : {A : Type 0} → List A → ℕ
length xs = zero

map : {A B : Type 0} → (A → B) → List A → List B
map f xs = []

abbrev Tup : ℕ → Type 0
Tup zero = ℕ
Tup (suc n) = ℕ × ℕ

first : ℕ × ℕ → ℕ
first p = p.0

data Tag (n : ℕ) : Type 0 where
  tag : Tag n

box : {A : Type 0} → A → A
box a = a

data Two (A B : Type 0) : Type 0 where
  two : A → B → Two A B

Of : {n : ℕ} → Two (Tup n) (Tag n) → Type 0
Of x = ℕ

second : {A B : Type 0} → A → A → B → B
second a b c = c

ap : {B D : Type 0} → B → (B → ℕ) → D → Two B D
ap b f d = two b d

record Eq (A : Type 0) : Type 1 where
  same : A → A → Type 0

Same : {A : Type 0} ⦃e : Eq A⦄ → A → A → Type 0
Same ⦃e⦄ x y = e.same x y

abbrev T : ℕ → Type 0
T n = ℕ

axiom any : {A : Type 0} → A
";

/// Each type is shown as the goal and as a line of the context, and its print is admitted as the type of a `let`.
#[test]
fn an_argument_is_written_only_if_the_reading_does_not_find_it() {
    let cases = [
        // all that are left out are found
        (
            "(xs : List ℕ)",
            "map (λ x. x) xs ≋ xs",
            "map (λ x. x) xs ≋ xs",
        ),
        (
            "(v : Vec ℕ zero)",
            "vcons zero v ≋ vcons zero vnil",
            "vcons 0 v ≋ vcons 0 vnil",
        ),
        ("(xs : List ℕ)", "none ≋ xs", "none ≋ xs"),
        // of those that are one blank, the outermost
        (
            "(n : ℕ)",
            "length {A = ℕ} (append none none) ≋ n",
            "length {A = ℕ} (append none none) ≋ n",
        ),
        // rather the one that is the blank than the operator's, which holds it
        (
            "(xs : List ℕ)",
            "map {B = ℕ × ℕ} (λ x. (x, x)) xs ≋ []",
            "map {B = ℕ × ℕ} (λ x. (x, x)) xs ≋ []",
        ),
        (
            "(n : ℕ)",
            "◌≋◌ {A = List ℕ} [] []",
            "◌≋◌ {A = List ℕ} [] []",
        ),
        // one that the rule leaves out: the `elim` waits until its type has computed
        (
            "(l : List ℕ) (p : ℕ × ℕ) (t : Tag (suc zero))",
            "Of {n = suc zero} (ap (second [] l p) (λ q. elim (first q) as (λ x. ℕ) [ zero ↦ q.1 | suc j ↦ j ]) t)",
            "Of (ap (second [] l p) (λ q. elim (first q) as (λ x. ℕ) [ zero ↦ q.1 | suc j ↦ j ]) t)",
        ),
        // beside a look-up, and under a dimension
        (
            "⦃e : Eq (List ℕ)⦄ (xs : List ℕ)",
            "Same none xs",
            "Same none xs",
        ),
        ("(p : 𝕀 → List ℕ) (i : 𝕀)", "none ≋ p i", "none ≋ p i"),
    ];
    for (binders, ty, shown) in cases {
        let text = |h: &str, body: &str| {
            format!("{PRE}\nmod _ {binders} where\n  f : {h} → {ty}\n  f h = {body}\n")
        };
        let (holed, pasted) = (
            text(&format!("({ty})"), "?"),
            text("ℕ", &format!("let it : {shown} → ℕ = λ _. zero in any")),
        );
        super::with_large_stack(move |stack| {
            let checked = check_file(&holed, stack);
            let goal = &checked.decls.last().expect("f").goals[0];
            assert_eq!(goal.goal.as_ref().expect("a type").glued, shown);
            assert!(
                goal.context_text().ends_with(&format!("h : {shown}")),
                "{}",
                goal.context_text()
            );
            let back = check_file(&pasted, stack);
            let f = back.decls.last().expect("f");
            assert_eq!(f.status, Status::Admitted, "{shown}: {:?}", f.errors);
        });
    }
}

#[test]
fn no_argument_is_put_back_that_names_what_the_hole_cannot_use() {
    for clause in [
        "f {n = _} m = ?h",
        "f {n} m = elim n [ zero ↦ ?h | suc k ↦ any ]",
    ] {
        let text = format!(
            "{PRE}\nf : {{n : ℕ}} (m : ℕ) → length {{A = T n}} (none {{A = ℕ}}) ≋ m\n{clause}\n"
        );
        super::with_large_stack(move |stack| {
            let checked = check_file(&text, stack);
            let goal = &checked.decls.last().expect("f").goals[0];
            let shown = &goal.goal.as_ref().expect("a type").glued;
            assert_eq!(shown, "length (none {A = ℕ}) ≋ m");
        });
    }
}

/// The texts of the goals of `f`, which stands in `text`. Nothing may have been caught.
fn goals(text: &str) -> Vec<String> {
    let text = format!("{PRE}\n{text}");
    super::with_large_stack(move |stack| {
        let checked = check_file(&text, stack);
        assert!(checked.all_caught().is_empty());
        let f = checked.decls.last().expect("f");
        f.goals.iter().map(|g| g.goal_text()).collect()
    })
}

#[test]
fn the_cases_of_a_catch_all_keep_their_goals() {
    let shown = goals(
        "K : {n : ℕ} → T n → Type 0\nK x = ℕ\n\nf : (n m : ℕ) → {x : T n} → K {n = n} x\nf zero zero = any\nf n m = ?h\n",
    );
    assert_eq!(shown.len(), 2, "{shown:?}");
}

#[test]
fn a_form_that_the_rule_prints_alike_is_not_shown() {
    let shown = goals("f : {n : ℕ} → length {A = T n} (none {A = ℕ}) ≋ zero\nf = ?h\n");
    assert_eq!(shown, ["length (none {A = ℕ}) ≋ 0"]);
}

#[test]
fn a_let_over_the_constant_of_a_form_is_read() {
    let shown = goals(
        "S : ℕ → Type 0\nS n = ℕ\n\nK : (F : ℕ → Type 0) → {n : ℕ} → F n → Type 0\nK F x = ℕ\n\nf : ℕ\n\
         f = let F : ℕ → Type 0 = unfold S in (λ n. S n) in let g : (v : F zero) → K F {n = zero} v = λ v. ?h in zero\n",
    );
    assert!(shown[0].starts_with("K F v  "), "{shown:?}");
}

#[test]
fn what_is_settled_at_one_hole_serves_a_deeper_one() {
    let ty = "K {n = zero} x × ((y : T zero) → K {n = zero} y)";
    let shown = goals(&format!(
        "K : {{n : ℕ}} → T n → Type 0\nK x = ℕ\n\nf : T zero → ℕ\nf x = let a : {ty} = ?a in let b : {ty} = ?b in zero\n"
    ));
    let written = "K {n = 0} x × ((y : T 0) → K {n = 0} y)  ";
    assert!(shown.iter().all(|it| it.starts_with(written)), "{shown:?}");
}

#[test]
fn a_hover_keeps_the_rule_where_a_reading_would_mislead() {
    use antt_ide::Analysis;
    let several_cases = "P : {A : Type 0} → List A → Type 0\nP xs = ℕ\n\n\
        f : (n m : ℕ) (h : P {A = T n} (none {A = ℕ}) → ℕ) → ℕ\nf zero zero h = zero\nf n m h = h any\n";
    let above_the_line = "F : ℕ → Type 0\nF n = ℕ\n\nO : ℕ\nO = zero\n\nK : {n : ℕ} → F n → Type 0\nK x = ℕ\n\n\
        f : unfold F in ((v : F zero) → (h : K {n = zero} v) → cons h none ≋ none)\nunfolding O\nf = any\n";
    for (text, at, shown) in [
        (several_cases, "h any", "P (none {A = ℕ}) → ℕ"),
        (above_the_line, "h none", "K {n = 0} v"),
    ] {
        let text = format!("{PRE}\n{text}");
        super::with_large_stack(move |stack| {
            let analysis = crate::ide::analyze_path(super::scratch_path(), &text, stack, None);
            let hover = analysis.hover(text.rfind(at).expect("a use") as u32);
            let hover = hover.expect("a hover");
            assert_eq!(hover.instantiated.unwrap_or(hover.declared), shown);
        });
    }
}

#[test]
fn a_hover_is_read_back_too() {
    use antt_ide::Analysis;
    let text = format!("{PRE}\nf : (xs : List ℕ) → map (λ x. x) xs ≋ none\nf xs = box any\n");
    super::with_large_stack(move |stack| {
        let analysis = crate::ide::analyze_path(super::scratch_path(), &text, stack, None);
        let hover = analysis.hover(text.rfind("box").expect("a use") as u32);
        let hover = hover.expect("a hover");
        let shown = "map (λ x. x) xs ≋ none → map (λ x. x) xs ≋ none";
        assert_eq!(hover.instantiated.as_deref(), Some(shown));
        let names = hover.instantiated_names.iter();
        let names: Vec<&str> = names
            .map(|it| &shown[it.span.start as usize..it.span.end as usize])
            .collect();
        assert_eq!(names, ["map", "xs", "≋", "none", "map", "xs", "≋", "none"]);
    });
}

#[test]
fn a_refusal_goes_by_the_rule() {
    let text = format!("{PRE}\nf : (xs : List ℕ) → none ≋ xs\nf xs = xs\n");
    super::with_large_stack(move |stack| {
        let checked = check_file(&text, stack);
        let said = checked.decls.last().expect("f").errors[0]
            .message
            .to_string();
        assert!(said.contains("none {A = ℕ} ≋ xs"), "{said}");
    });
}
