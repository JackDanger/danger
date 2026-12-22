// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A level that only a hole's filling can decide waits for that hole, as a blank does (spec §5.7, "A blank that hangs on a hole").

use crate::session::{CheckOptions, Checked, DeclReport, Status, check_file_with};

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ i. a

subst {ℓ κ} : {A : Type ℓ} (P : A → Type κ) {a b : A} → a ≡ b → P a → P b
subst P p u = coe 0 1 (i. P (p i)) u

ph {ℓ κ} : {A : Type ℓ} → A → ℕ
ph a = zero

data U {ℓ} : Type ℓ where
  tt : U

abbrev k : (A : Type 0) → A → ℕ
k A a = zero

pc {ℓ κ} : Type (ℓ ⊔ κ) → ℕ
pc A = zero

";

fn check(text: &str) -> Checked {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        let allow_holes = true;
        check_file_with(
            &src,
            CheckOptions {
                allow_holes,
                ..CheckOptions::on(stack)
            },
        )
    })
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter().find(|d| d.name == name))
        .unwrap_or_else(|| panic!("no {name}: {:?}", c.stopped))
}

/// A hole for a family. The level of the family's universe stands in the hole's own type, and nowhere else: the declaration has a hole
/// and no obligation, it is admitted by its signature, and what uses it is checked. The level is listed with the goal.
#[test]
fn the_level_of_a_holes_own_type_waits_for_the_hole() {
    const OF: &str = "of {κ} : (ℕ → Type κ) → ℕ\nof P = zero\n\n";
    let c = check(&format!(
        "{OF}h : ℕ → ℕ\nh n = of ?\n\nuses : ℕ\nuses = h zero\n"
    ));
    let h = decl(&c, "h");
    assert_eq!(h.status, Status::HasHoles, "{:?}", h.obligations);
    assert!(h.obligations.is_empty(), "{:?}", h.obligations);
    let decides: Vec<&str> = (h.goals.iter().flat_map(|g| &g.decides))
        .map(|o| o.id.as_str())
        .collect();
    assert_eq!(decides.len(), 1, "{decides:?}");
    assert!(decides[0].starts_with("?ℓ"), "{decides:?}");
    assert_eq!(decl(&c, "uses").status, Status::Admitted);
    // the filled twin is admitted
    let c = check(&format!("{OF}h : ℕ → ℕ\nh n = of (λ _. ℕ)\n"));
    assert_eq!(decl(&c, "h").status, Status::Admitted);
    // (where a value of the family is held against a type, the level is that type's, whatever fills the hole)
    let c =
        check("h : (n m : ℕ) (P : ℕ → Type 0) → n ≡ m → P n → P m\nh n m P e u = subst ? e u\n");
    assert_eq!(decl(&c, "h").goals[0].goal_text(), "ℕ → Type 0");
}

/// A level that no filling of the hole can decide stays an obligation: it stands in nothing that is read for the hole. What uses the
/// declaration rests on a refusal. So it is in a declaration with no hole.
#[test]
fn a_level_that_the_hole_cannot_decide_is_still_told() {
    for text in [
        // (beside a hole that has nothing to do with it)
        "t : ℕ → ℕ\nt n = let a : ℕ = ? in ph n\n",
        // (in another argument of the call that the hole stands in)
        "two : ℕ → ℕ → ℕ\ntwo a b = a\n\nt : ℕ → ℕ\nt n = two ? (ph n)\n",
        // (no hole)
        "t : ℕ → ℕ\nt n = ph n\n",
    ] {
        let c = check(&format!("{text}\nuses : ℕ\nuses = t zero\n"));
        let t = decl(&c, "t");
        let told = |o: &crate::report::Obligation| o.id.starts_with("?ℓ");
        assert!(t.obligations.iter().any(told), "{text}{:?}", t.obligations);
        assert!(!t.goals.iter().flat_map(|g| &g.decides).any(told), "{text}");
        assert_eq!(decl(&c, "uses").depends_on_refused, ["t"], "{text}");
    }
}

/// How many levels are listed under the goals of `d`, and how many are its obligations.
fn levels_of(d: &DeclReport) -> (usize, usize) {
    let level = |o: &&crate::report::Obligation| o.id.starts_with("?ℓ");
    let waiting = d
        .goals
        .iter()
        .flat_map(|g| &g.decides)
        .filter(level)
        .count();
    (waiting, d.obligations.iter().filter(level).count())
}

/// More roads by which a level belongs to a hole: the type of a blank that belongs to it; the value of a definition that the text at the
/// hole can name. A constructor that waits for the hole has no level yet. Each beside a filling of the hole that decides the level. (Not pinned here: the type of a variable of the hole's
/// context, and a term that waits.)
#[test]
fn a_level_belongs_to_a_hole_by_more_roads() {
    for (sketch, (waiting, owed), filled) in [
        // (`{A}` hangs on the hole, and `{ℓ}` stands in its type; `{κ}` stands nowhere, and is owed before the filling and after it)
        ("t : ℕ\nt = ph ?\n", (1, 1), "t : ℕ\nt = ph zero\n"),
        ("t : ℕ\nt = k ? tt\n", (0, 0), "t : ℕ\nt = k U tt\n"),
        (
            "t : ℕ\nt = let y : ℕ = ph zero in ?\n",
            (1, 0),
            "t : ℕ\nt = let y : ℕ = ph zero in let w : y ≡ ph {0, 3} zero = refl in zero\n",
        ),
    ] {
        assert_eq!(
            levels_of(decl(&check(sketch), "t")),
            (waiting, owed),
            "{sketch}"
        );
        let c = check(filled);
        assert_eq!(levels_of(decl(&c, "t")), (0, owed), "{filled}");
        assert_eq!(
            decl(&c, "t").status == Status::Admitted,
            owed == 0,
            "{filled}"
        );
    }
}

/// A cost: both levels of `Type (?ℓ ⊔ ?κ)` stand in the hole's goal, so they wait, though a filling need not decide
/// either. They are told once the hole is filled.
#[test]
fn a_compound_level_in_a_goal_is_told_a_round_late() {
    assert_eq!(levels_of(decl(&check("t : ℕ\nt = pc ?\n"), "t")), (2, 0));
    let filled = check("t : ℕ\nt = pc (Type 0)\n");
    assert_eq!(levels_of(decl(&filled, "t")), (0, 2));
}

/// (Lines of types at a dimension, `Line n i`, whose universe their type says.)
const WRAPPED: &str = "abbrev sel : ℕ → ℕ → ℕ\nsel zero a = suc a\nsel (suc m) a = zero\n\ndata W (n : ℕ) : Type 0 where\n  wc : W n\n\nabbrev R : (n : ℕ) → W n → Type 0\nR n wc = n ≡ n\n\nabbrev id' {ℓ} : {A : Type ℓ} → A → A\nid' x = x\n\nLine : ℕ → (i : 𝕀) → Type 0 [ ]\nLine n = λ i. ℕ\n\non : (i : 𝕀) (n : ℕ) → Line n i\nunfolding Line\non i n = n\n\ng : (i : 𝕀) (n : ℕ) (w : W n) → R n w → Line n i\ng i n w d = on i n\n\ndata Q : ℕ → Type 0 where\n  q : (n : ℕ) → Q n\n\nabbrev evq : {n : ℕ} → Q n → ℕ\nevq (q n) = n\n\ngt {κ} : (n : ℕ) → Q n\ngt n = q n\n\nh3 : (i : 𝕀) (x : Q (suc zero)) → Line (evq x) i\nh3 i x = on i (evq x)\n\nUp : ℕ → (i : 𝕀) → Type 1 [ ]\nUp n = λ i. Type 0\n\nup : (i : 𝕀) (n : ℕ) → Up n i\nunfolding Up\nup i n = ℕ\n\ndata Big : ℕ → Type 1 where\n  big : (n : ℕ) → Big n\n\nidc {ℓ κ} : {A : Type (ℓ ⊔ κ)} → A → A\nidc x = x\n\nid1 {ℓ} : {A : Type (ℓ + 1)} → A → A\nid1 x = x\n\n";

/// `id'` takes a term whose type hangs on the blank `m`, which waits for the hole. The type's universe does not hang on it, and decides the level. The filled twin is admitted.
#[test]
fn a_universe_is_read_beside_a_blank_that_waits() {
    let c = check(&format!(
        "{WRAPPED}t : (i : 𝕀) (a : ℕ) → ℕ\nt i a = let m : ℕ = _ in let r = id' (g i (sel m a) wc ?) in a\n"
    ));
    let t = decl(&c, "t");
    assert_eq!(levels_of(t), (0, 0), "{:?}", t.obligations);
    assert!(t.obligations.is_empty(), "{:?}", t.obligations);
    let c = check(&format!(
        "{WRAPPED}t : (i : 𝕀) (a : ℕ) → ℕ\nt i a = let m : ℕ = zero in let r = id' (g i (sel m a) wc refl) in a\n"
    ));
    assert_eq!(decl(&c, "t").status, Status::Admitted);
}

/// What stands in a TERM that waits does not belong to the hole. `gt`'s level stands in the call `gt ?`, with which nothing is compared, and no filling decides it: it is
/// told, before the filling and after.
#[test]
fn a_level_in_a_term_that_waits_is_told() {
    let c = check(&format!(
        "{WRAPPED}t : (i : 𝕀) → ℕ\nt i = let z = id' (h3 i (gt ?)) in zero\n\nuses : ℕ\nuses = t 0\n"
    ));
    assert_eq!(levels_of(decl(&c, "t")), (0, 1));
    assert_eq!(decl(&c, "uses").status, Status::Skipped);
    let c = check(&format!(
        "{WRAPPED}t : (i : 𝕀) → ℕ\nt i = let z = id' (h3 i (gt (suc zero))) in zero\n"
    ));
    assert!(levels_of(decl(&c, "t")).1 >= 1);
    let c = check(&format!(
        "{WRAPPED}t : (i : 𝕀) → ℕ\nt i = let z = id' (h3 i (gt {{0}} (suc zero))) in zero\n"
    ));
    assert_eq!(decl(&c, "t").status, Status::Admitted);
}

/// A compound level, and a universe that no filling fits, are told at once: the first as unsolved, the second as a mismatch.
#[test]
fn two_levels_in_comparisons_of_universes_are_told_at_once() {
    let one = |body: &str| {
        check(&format!(
            "{WRAPPED}t : (i : 𝕀) → ℕ\nt i = let r = {body} in zero\n"
        ))
    };
    assert_eq!(levels_of(decl(&one("idc (up i ?)"), "t")), (0, 2));
    assert_eq!(levels_of(decl(&one("idc (up i zero)"), "t")), (0, 2));
    assert_eq!(decl(&one("id1 (on i ?)"), "t").status, Status::Rejected);
    assert_eq!(decl(&one("id1 (on i zero)"), "t").status, Status::Rejected);
    assert_eq!(levels_of(decl(&one("idc (big ?)"), "t")), (0, 2));
    assert_eq!(decl(&one("id1 (q ?)"), "t").status, Status::Rejected);
}
