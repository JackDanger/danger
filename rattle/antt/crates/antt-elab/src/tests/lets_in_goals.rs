// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A goal names the written `let`s.

use crate::report::{Goal, goal_text, goal_type_text};
use crate::session::{CheckOptions, MemoryModules, Status, check_with};

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

data L : Type 0 where
  nil : L
  cons : ℕ → L → L

abbrev len : L → ℕ
len nil = zero
len (cons _ s) = suc (len s)

abbrev pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

data V : ℕ → Type 0 where
  vnil : V zero
  vcons : {n : ℕ} → ℕ → V n → V (suc n)

data P (n : ℕ) : Type 0 where
  mk : P n

record R (n : ℕ) : Type 0 where
  a : ℕ
  b : a ≡ n

record S : Type 0 where
  x : ℕ
  y : ℕ

k : ℕ → ℕ → ℕ
k a b = a

get : (n : ℕ) → P n → ℕ
get n _ = n

";

/// The goal of the hole `?here` in `text`, which has no error.
fn here(text: &str) -> Goal {
    let src = format!("{PRE}{text}\n");
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        let mut none = MemoryModules(Default::default());
        let c = check_with(&src, "lib.App", &mut none, options);
        let f = (c.decls.into_iter().find(|d| d.name == "f")).expect("f");
        assert_eq!(f.status, Status::HasHoles, "{src}: {:?}", f.errors);
        (f.goals.into_iter())
            .find(|g| g.name.as_deref() == Some("here"))
            .expect("the hole")
    })
}

/// Each form of the goal's type is read at the hole as the type that is expected there.
fn pastes_back(text: &str) {
    let goal = here(text);
    let stated = &goal.goal.as_ref().expect("a type").glued;
    for form in [Some(stated), goal.computed.as_ref()].into_iter().flatten() {
        here(&text.replace("?here", &format!("(let it : {form} = ?here in it)")));
    }
}

/// `n` `let`s over `first`, each of which names the one before twice, and a goal that names the last.
fn doubling(first: &str, n: u32) -> String {
    let lets: String = (1..=n)
        .map(|j| format!("let a{j} : ℕ = k a{0} a{0} in ", j - 1))
        .collect();
    format!("f : L → ℕ\nf s = let a0 : ℕ = {first} in {lets}let p : a{n} ≡ zero = ?here in zero")
}

#[test]
fn a_goal_names_a_let_at_any_size() {
    for n in [1, 3, 8, 11, 13, 16, 40] {
        let text = doubling("len s", n);
        let goal = here(&text);
        assert_eq!(goal.goal.expect("a type").glued, format!("a{n} ≡ 0"));
        assert_eq!(goal.computed, None, "{n}");
        pastes_back(&text);
    }
}

/// A value that came through a solved blank is made of other nodes than the `let`'s, and is known by its definition.
#[test]
fn a_goal_names_a_let_whose_value_came_through_a_blank() {
    for n in [3, 13, 40] {
        let rest = format!("let r : P a{n} = mk in let u : P _ = r in get _ (same u ?here)");
        let text =
            doubling("len s", n).replace(&format!("let p : a{n} ≡ zero = ?here in zero"), &rest);
        let text = format!("same : {{n : ℕ}} → P n → P n → P n\nsame x _ = x\n\n{text}");
        let goal = here(&text);
        assert!(
            goal_text(&goal).contains(&format!("u ≔ r : P a{n}\n")),
            "{n}"
        );
        assert_eq!(goal.goal.expect("a type").glued, format!("P a{n}"));
        pastes_back(&text);
    }
}

/// A `let`'s definition is named below the `let` alone, not in a case of what is matched, and not for what it comes to in one case of a clause.
#[test]
fn where_a_definition_is_not_named() {
    let above =
        here("f : ℕ → ℕ\nf a = let q : P (k a a) = mk in let x : ℕ = k a a in get (k a a) ?here");
    assert!(goal_text(&above).contains("q ≔ mk : P (k a a)\n"));
    assert_eq!(above.goal.expect("a type").glued, "P x");
    let matched =
        "f : ℕ → ℕ\nf a = let x : ℕ = k a a in elim x [ zero ↦ get (k a a) ?here | suc _ ↦ a ]";
    assert_eq!(here(matched).goal.expect("a type").glued, "P (k a a)");
    pastes_back(
        "f : ℕ → ℕ → ℕ\nf (suc (suc n)) a = a\nf n a = let x : ℕ = k n a in get (k zero a) ?here",
    );
}

/// Something computes in the first `let`, so each is written out in the computed form, until that takes too many steps.
#[test]
fn a_let_in_which_something_computes_is_written_out_in_the_computed_form() {
    let computed = |n| here(&doubling("len (cons zero s)", n)).computed;
    assert_eq!(
        computed(1).as_deref(),
        Some("k (suc (len s)) (suc (len s)) ≡ 0")
    );
    assert_eq!(computed(40), None);
}

#[test]
fn the_forms_of_a_goal_under_lets() {
    let of_n = |body: &str| format!("f : ℕ → ℕ\nf n = let a : ℕ = k n n in {body}");
    for (text, shown) in [
        // one that computes beside one that does not
        (
            "f : L → ℕ\nf s = let m : ℕ = len (cons 0 s) in let c : ℕ = k (len s) 1 in let p : k m c ≡ c = ?here in zero".to_string(),
            "k m c ≡ c  (computed: k (suc (len s)) c ≡ c)  (`len s` computes no further: `len` matches on `s`)",
        ),
        // where a proof begins, the name gives way
        (
            of_n("let T : Type 0 = P n × P a in let p : T = ?here in zero"),
            "T  (computed: P n × P a)",
        ),
        // the value sees the index that the match has solved
        (
            "f : {n : ℕ} → V n → ℕ\nf vnil = zero\nf {n = n} (vcons {n = m} a v) = let w : ℕ = pred n in let p : P w = ?here in zero".to_string(),
            "P w  (computed: P m)",
        ),
        // the value holds the call, and not the hypothesis of the recursion
        (
            "f : ℕ → ℕ\nf zero = zero\nf (suc n) = let r : ℕ = f n in let s : ℕ = k r r in let p : P s = ?here in zero".to_string(),
            "P s  (unfolded: P (k (f n) (f n)))",
        ),
        (
            of_n("let h : P a = ? in let p : P (get a h) = ?here in zero"),
            "P (get a h)  (normal form not shown: the type mentions another hole)",
        ),
        // the hole is in a part that the value has dropped
        (
            of_n("let r : S = record { x = k a n; y = ? } in let y : ℕ = r.x in let p : P y = ?here in zero"),
            "P y  (unfolded: P (k (k n n) n))",
        ),
        // a case cannot name what its `elim` matches
        (
            of_n("let h : P a = mk in elim a [ zero ↦ let p : P (get _ h) = ?here in zero | suc m ↦ zero ]"),
            "P (get (k n n) h)  (unfolded: P (get (k n n) mk))",
        ),
        // nor can a text name what a nearer binder hides
        (
            of_n("let g : ℕ → P a = λ a. ?here in zero"),
            "P (k n n)",
        ),
    ] {
        assert_eq!(goal_type_text(&here(&text)), shown, "{text}");
        pastes_back(&text);
    }
    // (a label of the `let`'s spelling does not take the name)
    pastes_back(&of_n(
        "let T : ℕ → Type 0 = λ z. record { a : ℕ; b : P z } in let p : T a → P a = λ r. r.b in let q : T a = ?here in zero",
    ));
}

/// What begins with a `let`'s value, and a field of a `let`'s record, are written from the `let`'s name.
#[test]
fn parts_of_a_let_are_written_from_its_name() {
    let pair = "both : ℕ → S\nboth n = record { x = n; y = n }\n\nsome : (n : ℕ) → (m : ℕ) × P m\nsome n = (n, mk)\n\n";
    let records: String = (1..=16)
        .map(|j| {
            format!(
                "let p{j} : S = record {{ x = k p{0}.x p{0}.x; y = n }} in ",
                j - 1
            )
        })
        .collect();
    for (body, shown) in [
        // a projection of a call, and of a path
        ("let s = both n in let p : P s.x = ?here in zero", "P s.x"),
        ("let r = c.0 in let p : P c.0.x = ?here in zero", "P r.x"),
        // a part that a pattern names, in the type of the next
        (
            "let (m, h) = some n in let p : P (get _ h) = ?here in zero",
            "P (get m h)",
        ),
        (
            &format!(
                "let p0 : S = record {{ x = k n n; y = n }} in {records}let p : P p16.x = ?here in zero"
            ),
            "P p16.x",
        ),
    ] {
        let text = format!("{pair}f : S × S → ℕ → ℕ\nf c n = {body}");
        let goal = here(&text);
        assert_eq!(goal.goal.expect("a type").glued, shown, "{text}");
        assert_eq!(goal.computed, None, "{text}");
        pastes_back(&text);
    }
}

/// In a line, a value that computes to more than a line says less than the name. The goal shows it.
#[test]
fn a_let_that_computes_to_something_long_keeps_its_name_in_a_line() {
    let text = |n: usize| {
        let value = "k (len (cons 0 nil)) (".repeat(n) + "len s" + &")".repeat(n);
        goal_text(&here(&format!(
            "f : L → ℕ\nf s = let m : ℕ = {value} in let g : P m → P m = λ h. ?here in zero"
        )))
    };
    let (short, long) = (text(2), text(20));
    let line = "h : P m  (computed: P (k 1 (k 1 (len s))))";
    assert!(short.contains(line), "{short}");
    assert!(long.contains("h : P m\n  ⊢ P"), "{long}");
    assert!(long.contains("P (k 1 (k 1 "), "{long}");
}

/// A path over a `let` that waits is left alone, also where a nearer binder hides that `let`: to compute it would take the declaration's steps.
#[test]
fn a_goal_computes_no_let_that_waits() {
    let dear = "abbrev twice : ℕ → ℕ\ntwice zero = zero\ntwice (suc n) = suc (suc (twice n))\n\n\
                abbrev power : ℕ → ℕ\npower zero = suc zero\npower (suc n) = twice (power n)\n\n";
    here(&format!(
        "{dear}f : ℕ → ℕ\nf n = let t : ℕ × ℕ = elim (power 40) [ zero ↦ (n, n) | suc m ↦ (m, n) ] in \
         let a : ℕ = t.0 in let g : ℕ → ℕ = λ t. ?here in zero"
    ));
}

#[test]
fn lines_fields_and_faces_name_lets_too() {
    let goal = here(
        "f : ℕ → ℕ\nf n = let a : ℕ = k n n in let g : (c : R a) → k a c.a ≡ n = λ c i. ?here in zero",
    );
    let text = goal_text(&goal);
    assert!(text.contains("c : R a\n"), "{text}");
    assert!(text.contains("i = 0 ↦ k a c.a"), "{text}");
    let fields = &goal.records[0].fields;
    assert_eq!(fields[0].ty.glued, "c.a ≡ a");
}

/// A line whose type names a `let` is computed through it, and held to the length that it has with the value written out.
#[test]
fn a_line_is_computed_through_a_let() {
    let goal = here(
        "f : L → ℕ\nf s = let m : ℕ = len (cons 0 (cons 0 nil)) in let g : P m → ℕ = λ h. ?here in zero",
    );
    let text = goal_text(&goal);
    assert!(text.contains("h : P m  (computed: P 2)"), "{text}");
    // (too wide for a line when written out, so it is opened as such a line is)
    let wide = "k (len s) (".repeat(20) + "0" + &")".repeat(20);
    let goal = here(&format!(
        "abbrev Both : ℕ → Type 0\nBoth n = record {{ one : P n; two : P (suc n) }}\n\n\
         abbrev at : (ℕ → Type 0) → ℕ → Type 0\nat T n = T n\n\n\
         f : L → ℕ\nf s = let m : ℕ = {wide} in let g : at Both m → ℕ = λ h. ?here in zero"
    ));
    let text = goal_text(&goal);
    let line = "h : at Both m  (computed: record {one : P m; two : P (suc m)})";
    assert!(text.contains(line), "{text}");
    // (a computed form that is filled over lines stands under the stated one)
    let wide = "k (len (cons 0 nil)) (".repeat(9) + "len s" + &")".repeat(9);
    let goal = here(&format!(
        "f : L → ℕ\nf s = let m : ℕ = {wide} in let g : P (k m (k m (k m m))) → ℕ = λ h. ?here in zero"
    ));
    let text = goal_text(&goal);
    assert!(text.contains("h : P (k m (k m (k m m)))\n"), "{text}");
    assert_eq!(text.matches("P (k (k 1").count(), 1, "{text}");
}
