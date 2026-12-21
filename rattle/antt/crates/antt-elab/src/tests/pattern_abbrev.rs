// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `pattern abbrev`: a marked definition heads a pattern, which is read as what its call computes to.

use super::axioms::{Room, over, run_over};
use crate::session::{LibraryChecked, Status};

const LOW: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ

pub data T (A : Type 0) : ℕ → Type 0 where
  nil : T A zero
  cons : {n : ℕ} → A × Unit {0} → T A n → T A (suc n)

pattern abbrev pub None : {A : Type 0} → T A zero
None = nil

pattern abbrev pub Two : ℕ → ℕ → T ℕ (suc (suc zero))
Two a b = cons (a, tt) (cons (b, tt) None)

pub data Bit : Type 0 where\n  o i : Bit

pattern abbrev pub Off : Bit
Off = o
";

fn check(top: &str) -> LibraryChecked {
    let top = format!("from Low use ℕ, zero, suc, T, None, Two, Bit, Off, i\n\n{top}");
    run_over(&[("Low", LOW), ("Top", &top)], &["Top"], |mut opts| {
        opts.allow_holes = true;
        opts
    })
}

fn said(c: &LibraryChecked, name: &str) -> (Status, String) {
    let top = c.module("Top").expect("reported");
    let d = (top.decls.iter().find(|d| d.name == name)).expect("a row");
    let goals = (d.goals.iter().flat_map(|g| &g.goal)).map(|g| g.glued.clone());
    let errors = d.errors.iter().map(|e| e.words().into_owned());
    (d.status, errors.chain(goals).collect())
}

#[test]
fn it_matches_in_clauses_blocks_and_cases_and_its_clause_computes() {
    let c = check(
        "abbrev second : T ℕ (suc (suc zero)) → ℕ\nsecond (Two _ (suc b)) = b\nsecond (Two a zero) = a

computes : (a b : ℕ) → Id ℕ (second (Two a (suc b))) b\ncomputes a b = refl

bare : Bit → ℕ\nbare Off = zero\nbare i = suc zero

in-a-case : Bit → ℕ\nin-a-case x = elim x [ Off ↦ zero | i ↦ go None ]\n  where\n    go : T Bit zero → ℕ\n    go None = zero

mutual\n  one : Bit → ℕ\n  one Off = zero\n  one i = zero\n\n  other : Bit → ℕ\n  other Off = zero\n  other i = zero

abbrev Of : Bit → Type 0\nOf Off = ℕ\nOf i = Bit

abbrev next : (b : Bit) → Of b → ℕ\nnext Off n = n\nnext i _ = zero

data M : Bit → Type 0 where\n  sup : {b : Bit} → (a : Of b) → T ℕ (next b a) → M b

pattern abbrev Tip : M Off\nTip = sup zero None

sorted : M Off → ℕ\nsorted Tip = zero\nsorted (sup (suc n) _) = n

by-a-motive : (n : ℕ) → T ℕ n → ℕ\nby-a-motive n x = elim x as (λ m _. ℕ) [ None ↦ zero | Low.cons y z ↦ zero ]

pattern : ℕ → ℕ\npattern n = n

data Beside : Type 0 where\n  c : ℕ → Beside\n  p : (x : Beside) (t : T ℕ zero) (r : 𝕀) → Beside [ r = 0 ↦ c (elim t [ None ↦ zero ]) | r = 1 ↦ x ]
",
    );
    for name in [
        "second",
        "computes",
        "bare",
        "in-a-case",
        "one",
        "sorted",
        "by-a-motive",
        "pattern",
        "Beside",
    ] {
        assert_eq!(said(&c, name), (Status::Admitted, String::new()), "{name}");
    }
}

#[test]
fn an_argument_stands_again_where_matching_forces_it() {
    let c = check(
        "data P : Type 0 where\n  mk : (a b : ℕ) → Id ℕ a b → P

pattern abbrev both : ℕ → P\nboth x = mk x x refl

pattern abbrev tuple : ℕ → (a : ℕ) × (b : ℕ) × Id ℕ a b\ntuple x = (x, x, refl)

abbrev f : P → (a : ℕ) × (b : ℕ) × Id ℕ a b → ℕ\nf (both zero) (tuple y) = y\nf (both (suc x)) (tuple y) = x

computes : (x y : ℕ) → Id ℕ (f (both (suc x)) (tuple y)) x\ncomputes x y = refl
",
    );
    for name in ["both", "tuple", "f", "computes"] {
        assert_eq!(said(&c, name), (Status::Admitted, String::new()), "{name}");
    }
}

const AT_ONE_INDEX: &str = "from Low use o

data U : Bit → Type 0 where\n  mk : {b : Bit} → ℕ → U b

pattern abbrev on : ℕ → U i\non n = mk n

data W : Type 0 where\n  w : (b : Bit) → U b → W
";

/// A clause with a name where one above it has a constructor stands for its copies, and `on` is held to its call in each, whatever the body is.
/// (`= o` is a wrong body: the words show which refusal is told first.)
#[test]
fn it_is_held_to_its_call_in_each_case_that_its_clause_covers() {
    let c = check(&format!(
        "{AT_ONE_INDEX}
by_clauses : (b : Bit) → U b → ℕ\nby_clauses o (mk n) = n\nby_clauses b (on n) = n

by_cases : W → ℕ\nby_cases x = elim x [ w o (mk n) ↦ n | w b (on n) ↦ n ]

with_a_motive : W → ℕ\nwith_a_motive x = elim x as (λ _. ℕ) [ w o (mk n) ↦ n | w b (on n) ↦ n ]

unnamed : ⦃b : Bit⦄ → U b → ℕ\nunnamed ⦃b = o⦄ (mk n) = n\nunnamed (on n) = n

data V : Type 0 where\n  v : ⦃b : Bit⦄ → U b → V

left_out : V → ℕ\nleft_out (v ⦃b = o⦄ (mk n)) = n\nleft_out (v (on n)) = n

absurd : (b : Bit) → U b → T ℕ zero → Id Bit b o → ℕ\nabsurd o u x q = zero\nabsurd b u None q = elim q [ ]

data Empty : Type 0 where

empty : (b : Bit) → U b → Empty → ℕ\nempty o (mk n) e = n\nempty b (on n) e = elim e [ ]

data WE : Type 0 where\n  we : (b : Bit) → U b → Empty → WE

empty_case : WE → ℕ\nempty_case x = elim x [ we o (mk n) e ↦ n | we b (on n) e ↦ elim e [ ] ]

empty_method : WE → ℕ\nempty_method x = elim x as (λ _. ℕ) [ we o (mk n) e ↦ n | we b (on n) e ↦ elim e [ ] ]

empty_alone : (b : Bit) → U b → Empty → ℕ\nempty_alone b (on n) e = elim e [ ]

empty_at_o : U o → Empty → ℕ\nempty_at_o (on n) e = elim e [ ]

empty_in_part : (b : Bit) → U b → Empty → ℕ\nempty_in_part i (mk n) e = n\nempty_in_part b (on n) e = elim e [ ]

empty_case_alone : WE → ℕ\nempty_case_alone x = elim x [ we b (on n) e ↦ elim e [ ] ]

empty_method_alone : WE → ℕ\nempty_method_alone x = elim x as (λ _. ℕ) [ we b (on n) e ↦ elim e [ ] ]

data X : Type 0 where\n  x0 : X\n  x1 : ⦃b : Bit⦄ → ℕ → X

pattern abbrev at_o : ℕ → X\nat_o n = x1 ⦃b = o⦄ n

takes_more : X → (ℕ → Empty) → ℕ\ntakes_more (at_o n) h = elim (h n) [ ]\ntakes_more _ h = zero

data WF (F : Bit → Bit) : Type 0 where\n  wf : (b : Bit) → U (F b) → WF F

app : {{F : Bit → Bit}} → (WF F → ℕ) → ℕ\napp k = zero

chosen : ℕ\nchosen = app (elim [ wf o (mk n) ↦ n | wf b (on n) ↦ n ])

data By (A : Type 0) : Type 0 where\n  by : A → By A\n  y0 : By A

pattern abbrev pb : {{A : Type 0}} → A → By A\npb a = by a

pattern abbrev pn : ℕ → By ℕ\npn a = by a

app_by : {{A : Type 0}} → (By A → ℕ) → ℕ\napp_by k = zero

forced : ℕ\nforced = app_by (elim [ y0 ↦ zero | pn a ↦ a ])

told_later : By ℕ → ℕ\ntold_later x = let k : By _ → ℕ = elim [ y0 ↦ zero | pb a ↦ zero ] in k x

data P : Bit → Type 0 where\n  p : P i

opened : (r : Bit × Bit) → P r.0 → U r.0 → ℕ\nopened r p (on n) = n

opened_apart : (r : Bit × Bit) → P r.0 → U r.1 → ℕ\nopened_apart r p (on n) = n

abbrev El : Bit → Type 0\nEl o = Bit\nEl i = ℕ

data S : Bit → Type 0 where\n  s : {{b : Bit}} → El b → S b

pattern abbrev s_i : ℕ → S i\ns_i n = s n

another_domain : (b : Bit) → S b → ℕ\nanother_domain o (s x) = zero\nanother_domain b (s_i n) = n

late : (b : Bit) → U i → El b → ℕ\nlate o u x = zero\nlate b (on n) (suc m) = m\nlate b (on n) zero = n

elsewhere : (b : Bit) → U b → ℕ\nelsewhere o (mk n) = o\nelsewhere b (on n) = n

pattern abbrev off : ℕ → U o\noff n = mk n

by_names : (b : Bit) → U b → ℕ\nby_names b (on n) = n\nby_names b (mk n) = n

early : (b : Bit) → U b → ℕ\nearly o (mk n) = n\nearly b (on n) = n\nearly b (mk zero) = zero

twice : (b : Bit) → U b → ℕ\ntwice o (off n) = n\ntwice b (on n) = n\ntwice i (mk n) = n

another_type : (b : Bit) → W → ℕ\nanother_type o x = zero\nanother_type b (on n) = n

alone : (b : Bit) → U b → ℕ\nalone b (on n) = n

reached : (b : Bit) → U b → Empty → ℕ\nreached b (on n) = elim [ ]

in_part : (b : Bit) → U b → ℕ\nin_part o (mk zero) = zero\nin_part b (on n) = n
"
    ));
    let admitted = "by_clauses by_cases with_a_motive unnamed left_out absurd empty empty_case empty_method forced told_later opened another_domain late";
    for name in admitted.split(' ') {
        assert_eq!(said(&c, name), (Status::Admitted, String::new()), "{name}");
    }
    for (name, words) in [
        ("alone", "what is matched here has the type `U b`"),
        ("reached", "what is matched here has the type `U b`"),
        ("empty_alone", "what is matched here has the type `U b`"),
        ("empty_at_o", "what is matched here has the type `U o`"),
        ("empty_in_part", "This is the case `empty_in_part o (mk"),
        (
            "empty_case_alone",
            "what is matched here has the type `U b`",
        ),
        (
            "empty_method_alone",
            "what is matched here has the type `U b`",
        ),
        ("takes_more", "which is no call of it"),
        ("chosen", "give it as `app {F = …}`"),
        ("opened_apart", "`on` has the type"),
        ("in_part", "what is matched here has the type `U o`"),
        (
            "in_part",
            "`; to name its parts, write it as a case of its own",
        ),
        ("elsewhere", "`o` is not a constructor of `ℕ`"),
        ("by_names", "`on` has the type"),
        ("twice", "clauses 2, 3 all match"),
        ("early", "clauses 2, 3 all match"),
        ("another_type", "what is matched here has the type `W`"),
    ] {
        let (status, said) = said(&c, name);
        assert!(
            status == Status::Rejected && said.contains(words),
            "{name}: {said}"
        );
    }
}

#[test]
fn what_is_no_pattern_is_refused_in_words() {
    for (text, words) in [
        (
            "pattern abbrev U : Unit {0}\nU = tt\n\nit : ℕ → ℕ\nit U = zero",
            "what is matched here has the type `ℕ`",
        ),
        (
            "data D : Type 0 where\n  mk : {n : ℕ} → T Bit n → D\n\npattern abbrev Z : T Bit zero → D\nZ x = mk x\n\nit : D → ℕ\nit d = elim d [ Z x ↦ zero ]",
            "which is no call of it",
        ),
        (
            "data D (A : Type 0) : Type 0 where\n  mk : {n : ℕ} → T Bit n → A → D A\n\npattern abbrev Z : {A : Type 0} → T Bit zero → A → D A\nZ x a = mk x a\n\nit : D Bit → ℕ\nit (Z x a) = zero",
            "which is no call of it",
        ),
        // (the argument is a function where it is declared, and is not applied where it is a `Bit`)
        (
            "data Bx (k : ℕ) (A : Type 0) : Type 0 where\n  bx : A → Bx k A\n\npattern abbrev F : (p : ℕ → ℕ) → Bx (p zero) (ℕ → ℕ)\nF p = bx p\n\nit : Bx zero Bit → ℕ\nit (bx i) = zero\nit (F y) = zero",
            "what is matched here has the type `Bx",
        ),
        (
            "pattern abbrev it : ℕ → T ℕ (suc (suc zero))\nit n = Two n n",
            "Here nothing does: the pattern would match",
        ),
        (
            "abbrev k : Bit → ℕ → ℕ\nk i n = n\nk _ n = suc n\n\ndata I : ℕ → ℕ → Type 0 where\n  same : (n : ℕ) → I n n\n\ndata P : Bit → Type 0 where\n  mk : {b : Bit} (m n : ℕ) → I m (k b m) → P b\n\npattern abbrev it : ℕ → P i\nit n = mk n n (same n)",
            "Here nothing does: the pattern would match",
        ),
        (
            "pattern abbrev P : ℕ → ℕ → ℕ × ℕ\nP a b = (a, b)\n\nit : ℕ × ℕ → ℕ\nit p = elim p [ P a b ↦ a ]",
            "which heads no case",
        ),
        (
            "pattern abbrev it : ℕ → ℕ → ℕ\nit n m = suc n",
            "does not hold argument 2",
        ),
        (
            "pattern abbrev it : ℕ × ℕ → ℕ\nit p = suc p.0",
            "no further than `p.0`",
        ),
        ("pattern abbrev it : ℕ → ℕ\nit n = n", "no further than `n`"),
        (
            "pattern abbrev it : (r : 𝕀) → [ r = 0 ∧ r = 1 ] → ℕ\nit r = zero",
            "no further than",
        ),
        (
            "pattern abbrev it : (r : 𝕀) → [ r = 0 ∨ r = 1 ] → ℕ\nit r = zero",
            "no further than",
        ),
        (
            "pattern abbrev mutual\n  it : ℕ\n  it = zero",
            "outside any `mutual` block",
        ),
        (
            "it : T ℕ (suc (suc zero)) → ℕ\nit (Two a) = a",
            "takes 2 here",
        ),
        (
            "mutual\n  it : (b : Bit) → (elim b as (λ _. Type 0) [ Off x ↦ ℕ | i ↦ ℕ ]) → ℕ\n  it Off n = zero\n  it i n = zero\n  other : Bit → ℕ\n  other Off = zero\n  other i = zero",
            "takes 0 here",
        ),
        (
            "record it (b : Bit) : Type 0 where\n  n : (elim b as (λ _. Type 0) [ Off x ↦ ℕ | i ↦ ℕ ])",
            "takes 0 here",
        ),
        // (beside a recursive field)
        (
            "data it : Type 0 where\n  c : ℕ → it\n  p : (x : it) (b : Bit) (r : 𝕀) → it [ r = 0 ↦ c (elim b [ Off ↦ zero ]) | r = 1 ↦ x ]",
            "no case of the `elim` covers",
        ),
        (
            "it : T Bit (suc (suc zero)) → ℕ\nit (Two a b) = zero",
            "what is matched here has the type `T Bit",
        ),
        (
            "abbrev s : ℕ → ℕ\ns n = suc n\n\nit : ℕ → ℕ\nit (s n) = n",
            "nor declared `pattern abbrev`",
        ),
        (
            "s : ℕ → ℕ\ns n = suc n\n\npattern abbrev S : ℕ → ℕ\nunfolding s\nS n = s n\n\nit : ℕ → ℕ\nit zero = zero\nit (S n) = n",
            "name it on this declaration's `unfolding` line",
        ),
    ] {
        let (status, said) = said(&check(text), "it");
        assert!(
            status == Status::Rejected && said.contains(words),
            "{text}: {said}"
        );
    }
}

/// Only where the kernel finds the call equal to the constructors, at the type of their place.
#[test]
fn a_goal_shows_the_name_at_its_own_type() {
    let c = check(
        "it : (P : (A : Type 0) → T A (suc (suc zero)) → Type 0) (t : T ℕ (suc (suc zero))) (u : T Bit (suc (suc zero))) → P ℕ t → P Bit u
it P (Two a b) (Low.cons (x, _) (Low.cons (y, _) None)) = ?",
    );
    let (_, goal) = said(&c, "it");
    assert!(
        goal.starts_with("P ℕ (Two a b) → P Bit ") && goal.contains("(cons "),
        "{goal}"
    );
}

#[test]
fn a_clause_has_the_call_itself() {
    let c = check(
        "mod _ (f : T ℕ (suc (suc zero)) → ℕ) where
  abbrev Same : ℕ → ℕ → Type 0
  Same a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]

  by-the-lemma : ((a b : ℕ) → Same (f (Two a b)) zero) → (t : T ℕ (suc (suc zero))) → (n : ℕ) → Same (f t) n → Same n zero
  by-the-lemma e (Two a b) n h = cc (e a b)

  end : (t : T ℕ (suc (suc zero))) → Same (f t) (f t)
  end (Two a b) = λ i. zero

abbrev Of : Bit → Type 0\nOf Off = Unit {0}\nOf i = ℕ

data D : Type 0 where\n  mk : {b : Bit} → Of b → Id Bit Off b → D

pattern abbrev E : D\nE = mk tt refl

told-later : D → ℕ\ntold-later E = zero
",
    );
    assert_eq!(said(&c, "by-the-lemma"), (Status::Admitted, String::new()));
    assert_eq!(said(&c, "told-later"), (Status::Admitted, String::new()));
    let (_, refused) = said(&c, "end");
    assert!(refused.contains("`f (Two a b)`"), "{refused}");
}

#[test]
fn a_refusals_computed_sides_show_the_name() {
    let c = check(
        "abbrev swap : T ℕ (suc (suc zero)) → T ℕ (suc (suc zero))\nswap (Two a b) = Two b (suc a)

t : (a b : ℕ) → Id (T ℕ (suc (suc zero))) (swap (Two a b)) (Two a b)\nt a b = refl

abbrev same : ℕ → ℕ\nsame n = n

pattern abbrev Three : ℕ → ℕ → ℕ → T ℕ (suc (suc (suc zero)))\nThree a b c = Low.cons (a, tt) (Two b c)

data Tag : T ℕ (suc (suc (suc zero))) → ℕ → Type 0 where

inner : (a b : ℕ) → Tag (Three a (same b) a) zero → Tag (Three a b b) (suc zero)\ninner a b x = x

bare : (a b : ℕ) → Tag (Three a b a) zero → Tag (Low.cons (a, tt) (Low.cons (b, tt) (Low.cons (a, tt) None))) (suc zero)\nbare a b x = x",
    );
    for (name, words) in [
        ("t", "are `Two b (suc a)` (the constructor's)"),
        // (an argument that lies under another pattern's call is computed)
        ("inner", "`Tag (Three a b a) 0` (found)"),
        ("bare", "differ only where one has `1` (expected)"),
    ] {
        let (_, said) = said(&c, name);
        assert!(said.contains(words), "{said}");
    }
}

#[test]
fn a_goal_lists_an_argument_at_its_declared_type() {
    let c = check(
        "abbrev Of : Type 0 → Type 0\nOf A = T A zero\n
data Box (A : Type 0) : Type 0 where\n  box : T A zero × Unit {0} → Box A\n
pattern abbrev B : {A : Type 0} → Of A → Box A\nB t = box (t, tt)\n
un : Box Bit → Unit {0}\nun b = tt\n
it : (Q : Unit {0} → Type 0) (b : Box Bit) → Q (un b)\nit Q (B t) = ?",
    );
    let top = c.module("Top").expect("reported");
    let goal = &top.decls.last().expect("a row").goals[0];
    let line =
        |e: &crate::report::Entry| (e.ty.as_ref()).map(|ty| format!("{} : {}", e.name, ty.glued));
    let lines: Vec<_> = goal.context.iter().filter_map(line).collect();
    assert_eq!(lines, ["Q : Unit {0} → Type 0", "t : Of Bit"]);
    assert_eq!(goal.computed, None, "it named the blank that has no line");
}

/// The mark and the body are both read: a user follows either from the cache as it does without.
#[test]
fn a_user_follows_the_mark_and_the_body() {
    let room = Room::new("pattern");
    let low = format!("{LOW}\npattern abbrev pub S : ℕ → ℕ\nS x = suc x\n");
    let in_a_pattern = "from Low use Bit, Off, i\n\nf : Bit → Bit\nf Off = i\nf i = i\n";
    let in_a_call = "from Low use ℕ, zero, suc, S

f : ℕ → ℕ\nf zero = zero\nf (suc zero) = zero\nf (suc (suc x)) = f (S x)
";
    for (name, top, body, other) in [
        ("Off", in_a_pattern, "Off = o", "Off = i"),
        ("S", in_a_call, "S x = suc x", "S x = suc (suc x)"),
    ] {
        let marked = format!("pattern abbrev pub {name}");
        for edited in [
            low.clone(),
            low.replace(body, other),
            low.replace(&marked, &format!("abbrev pub {name}")),
            low.clone(),
        ] {
            let texts = [("Low", edited.as_str()), ("Top", top)];
            let cached = run_over(&texts, &["Top"], over(room.0.join(name), false));
            assert_eq!(
                cached.module("Top").expect("reported").verdict().builds(),
                edited == low,
                "{name}"
            );
        }
    }
}

/// In the argument of a recursive call a marked name is read as in a pattern.
#[test]
fn a_recursive_call_may_write_it() {
    let c = check(
        "data Part : Type 0 where\n  whole : Part\n  several : ℕ → Part

abbrev arity : Bit → ℕ\narity Off = zero\narity i = suc zero

data Tree : Part → Type 0 where
  sup : (a : Bit × (ℕ × Unit {0})) → Tree (several (arity a.0)) → Tree whole
  end : Tree (several zero)
  more : {n : ℕ} → Tree whole → Tree (several n) → Tree (several (suc n))

pattern abbrev Nil : ℕ → Tree whole\nNil x = sup (Off, (x, tt)) end

pattern abbrev Cons : ℕ → Tree whole → Tree whole\nCons x r = sup (i, (x, tt)) (more r end)

abbrev last : Tree whole → ℕ
last (Cons x (Cons y r)) = last (Cons y r)\nlast (Cons x (Nil y)) = x\nlast (Nil x) = x

data L (A : Type 0) : Type 0 where\n  none : L A\n  some : A → L A → L A

mod _ (A : Type 0) where\n  pattern abbrev K : A → L A → L A\n  K x r = some x r

outside : L ℕ → ℕ
outside (K x (K y r)) = outside (K ℕ y r)\noutside (K x none) = x\noutside none = zero

abbrev either : ℕ → ℕ → ℕ → ℕ\neither zero a b = a\neither (suc n) a b = b

abbrev merge : Tree whole → Tree whole → ℕ
merge (Nil x) (Nil y) = zero
merge (Nil x) (Cons y s) = suc (merge (Nil x) s)
merge (Cons x r) (Nil y) = suc (merge r (Nil y))
merge (Cons x r) (Cons y s) = either x (merge r (Cons y s)) (merge (Cons x r) s)

computes : (a b : ℕ) → Id ℕ (last (Cons a (Cons b (Nil a)))) b\ncomputes a b = refl

again : Tree whole → ℕ\nagain (Nil x) = x\nagain (Cons x r) = again (Cons x r)

swaps : Tree whole → ℕ
swaps (Nil x) = x\nswaps (Cons x (Nil y)) = x\nswaps (Cons x (Cons y r)) = swaps (Cons x r)
",
    );
    for name in ["last", "outside", "merge", "computes"] {
        assert_eq!(said(&c, name), (Status::Admitted, String::new()), "{name}");
    }
    for name in ["again", "swaps"] {
        let (status, words) = said(&c, name);
        assert_eq!(status, Status::Rejected);
        assert!(words.contains("is not structural"), "{name}: {words}");
    }
    let inside = "only at a field inside the pattern of argument 1";
    assert!(said(&c, "swaps").1.contains(inside));
}

/// So is one that no pattern of the function names: the call fares as the one that writes the constructors.
#[test]
fn a_recursive_call_may_write_one_that_no_pattern_names() {
    let c = check(
        "pattern abbrev S : ℕ → ℕ\nS x = suc x

pattern abbrev two+ : ℕ → ℕ\ntwo+ n = suc (suc n)

up : ℕ → ℕ\nup x = suc x

pattern abbrev Up : ℕ → ℕ\nunfolding up\nUp x = up x

none : ℕ → ℕ\nnone zero = zero\nnone (suc zero) = zero\nnone (suc (suc x)) = none (S x)

another : ℕ → ℕ\nanother zero = zero\nanother (suc zero) = zero\nanother (two+ x) = another (S x)

nested : ℕ → ℕ
nested zero = zero\nnested (suc zero) = zero\nnested (suc (suc zero)) = zero
nested (suc (suc (suc x))) = nested (S (S x))

helper : ℕ → ℕ
helper n = k n
  where
    k : ℕ → ℕ
    k zero = zero
    k (suc zero) = zero
    k (suc (suc x)) = k (S x)

mutual
  even : ℕ → ℕ
  even zero = zero
  even (suc zero) = zero
  even (suc (suc x)) = odd (S x)

  odd : ℕ → ℕ
  odd zero = zero
  odd (suc x) = even x

opened : ℕ → ℕ
unfolding up
opened zero = zero\nopened (suc zero) = zero\nopened (suc (suc x)) = opened (Up x)

shut : ℕ → ℕ\nshut zero = zero\nshut (suc zero) = zero\nshut (suc (suc x)) = shut (Up x)

passed : ℕ → ℕ → ℕ\npassed zero a = a\npassed (suc n) a = passed n (Up a)

again : ℕ → ℕ\nagain zero = zero\nagain (suc x) = again (S x)
",
    );
    for name in [
        "none", "another", "nested", "helper", "even", "odd", "opened", "passed",
    ] {
        assert_eq!(said(&c, name), (Status::Admitted, String::new()), "{name}");
    }
    for name in ["shut", "again"] {
        let (status, words) = said(&c, name);
        assert_eq!(status, Status::Rejected);
        assert!(words.contains("is not structural"), "{name}: {words}");
    }
}

/// Two do not share a name, nor one with a constructor: the second import is refused, as for any two items.
#[test]
fn two_of_one_name_clash() {
    for second in ["Off as K", "i as K"] {
        let top = format!("from Low use None as K, {second}\n");
        let c = run_over(&[("Low", LOW), ("Top", &top)], &["Top"], |opts| opts);
        let stopped = c.module("Top").and_then(|top| top.stopped.as_ref());
        let said = stopped.expect("refused").words();
        assert!(said.contains("names something else"), "{said}");
    }
}

#[test]
fn the_builder_and_the_formatter_say_what_the_text_says() {
    let src = format!("{LOW}\nf : T ℕ (suc (suc zero)) → ℕ\nf (Two a b) = a\n");
    let (stack, path) = (
        antt_terms::StackBudget::UNLIMITED,
        std::path::Path::new("Main.antt"),
    );
    let (rebuilt, driven) = super::entry::replayed_through_the_builder(path, &src, stack, None);
    assert!(driven && rebuilt == 7, "{rebuilt} groups were built again");
    let formatted = crate::fmt::format(&src, stack).expect("it parses");
    assert!(
        formatted.contains("pattern abbrev pub Two : "),
        "{formatted}"
    );
}

/// The text at the place of each warning of the module `Top`, over `Low` and `Bad`.
fn warned(top: &str) -> (LibraryChecked, Vec<String>) {
    let bad = "from Low use Bit, ℕ\n\npattern abbrev pub Off : Bit\nOff = nowhere\n\nabbrev pub few : ℕ\nfew = nowhere\n";
    let c = run_over(
        &[("Low", LOW), ("Bad", bad), ("Top", top)],
        &["Top"],
        |opts| opts,
    );
    let rows = &c.module("Top").expect("reported").decls;
    let warnings = (rows.iter().flat_map(|d| &d.noted)).filter(|n| n.kind.is_a_warning());
    let at = warnings.map(|n| n.at.text(top).to_string()).collect();
    (c, at)
}

#[test]
fn an_unused_variable_that_may_have_been_meant_as_a_pattern_is_warned_of() {
    let f = |x: &str, body: &str| format!("f : Bit → ℕ → ℕ\nf {x} n = {body}\n");
    let one = "abbrev one : Bit\none = i\n\n";
    let on = "pattern abbrev Lit1 : Bit\nLit1 = i\n\n";
    let takes =
        "abbrev flip : Bit → Bit\nflip b = b\n\npattern abbrev Wrap : ℕ → ℕ\nWrap n = suc n\n\n";
    let head = "from Low use ℕ, suc, Bit, i, None\n\n";
    for (text, warnings) in [
        (format!("{head}{}", f("Off", "n")), vec!["Off"]),
        (format!("from Low use ℕ, Bit\n\n{}", f("Off", "n")), vec![]),
        (format!("{head}{one}{}", f("one", "n")), vec!["one"]),
        (format!("{head}{}\n{on}", f("Lit1", "n")), vec!["Lit1"]),
        (format!("{head}{on}{}", f("Lit2", "n")), vec!["Lit2"]),
        (format!("{head}{}", f("Nane", "n")), vec!["Nane"]),
        (format!("{head}{takes}{}", f("flip", "n")), vec![]),
        (format!("{head}{takes}{}", f("wrap", "n")), vec![]),
        (format!("{head}{}", f("tr", "n")), vec![]),
        (format!("{head}{one}{}", f("one", "search")), vec![]),
        (
            format!(
                "from Low use ℕ, Bit, i\n\n{one}f : Bit → ℕ → ℕ\nf i m = assumption\nf one n = n\n"
            ),
            vec!["one"],
        ),
        (format!("{head}b : Bit\nb = i\n\n{}", f("b", "n")), vec![]),
        (
            format!(
                "{head}[] : Bit\n[] = i\n\ninfixr 5 ◌∷◌\n◌∷◌ : ℕ → Bit → ℕ\na ∷ b = a\n\n{}",
                f("[]", "[ n ]")
            ),
            vec!["[]"],
        ),
        (
            format!("{head}𝟙 : Bit\n𝟙 = i\n\n{}", f("𝟙", "n")),
            vec!["𝟙"],
        ),
        // (a sign also where it is used, or a tactic follows; not where it hides nothing, or has a letter)
        (
            format!("{head}𝟙 : Bit\n𝟙 = i\n\ng : Bit → Bit → Bit\ng 𝟙 i = 𝟙\ng a b = b\n"),
            vec!["𝟙"],
        ),
        (
            format!("{head}𝟙 : Bit\n𝟙 = i\n\n{}", f("𝟙", "assumption")),
            vec!["𝟙"],
        ),
        (format!("{head}g : Bit → Bit\ng 𝟙 = 𝟙\n"), vec![]),
        (
            format!("{head}¬b : Bit\n¬b = i\n\ng : Bit → Bit\ng ¬b = ¬b\n"),
            vec![],
        ),
        (
            format!(
                "{head}{one}{}",
                f("one", "elim one as (λ _. ℕ) [ Bit.o ↦ n | i ↦ n ]")
            ),
            vec![],
        ),
    ] {
        let (c, at) = warned(&text);
        assert!(c.accepted(), "{text}");
        assert_eq!(at, warnings, "{text}");
    }
}

const SPECS: &str = "pub data K : Type 0 where\n  good bad : K\n  wrap : K → K

pattern abbrev pub all_fine : K\nall_fine = good

pattern abbrev pub twice : K → K\ntwice k = wrap (wrap k)

abbrev pub plain : K\nplain = good
";

#[test]
fn an_unused_variable_spelled_like_a_pattern_behind_a_modules_name_is_warned_of() {
    let other =
        "from Specs use K\n\npattern abbrev pub all_fine : K → K\nall_fine k = Specs.wrap k\n";
    let child = "from Specs use K\n\npattern abbrev pub kid : K\nkid = Specs.bad\n";
    let hides_it = "\nmod _ (s : K) where";
    let names_it = "\nk : K\nk = C.kid\n";
    for (head, above, x, body, write) in [
        ("use Specs", "", "all_fine", "d", Some("Specs.all_fine")),
        ("use Specs as s", "", "all_fine", "d", Some("s.all_fine")),
        (
            "use Other\nuse Specs",
            "",
            "all_fine",
            "d",
            Some("Specs.all_fine"),
        ),
        (
            "use Specs\nuse Twin",
            "",
            "all_fine",
            "d",
            Some("Specs.all_fine"),
        ),
        ("mod C", names_it, "kid", "d", Some("C.kid")),
        ("use Specs as s", "", "s.all_fine", "d", None),
        ("mod C", names_it, "C.kid", "d", None),
        ("use Specs", "", "all_fine", "all_fine", None),
        ("use Specs", "", "plain", "d", None),
        ("use Specs", "", "twice", "d", None),
        ("use Specs as s", hides_it, "all_fine", "d", None),
    ] {
        let margin = if above == hides_it { "  " } else { "" };
        let top = format!(
            "{head}\nfrom Specs use K, wrap\n{above}\n{margin}f : K → K → K\n{margin}f k d = elim k [ wrap {x} ↦ {body} | _ ↦ d ]\n"
        );
        let texts = [
            ("Specs", SPECS),
            ("Other", other),
            ("Twin", "pub from Specs use all_fine\n"),
            ("Top", &top),
            ("Top.C", child),
        ];
        let c = run_over(&texts, &["Top"], |opts| opts);
        assert!(c.accepted(), "{top}");
        let rows = &c.module("Top").expect("reported").decls;
        let noted = (rows.iter().flat_map(|d| &d.noted)).filter(|n| n.kind.is_a_warning());
        let said: Vec<String> = noted.map(|n| n.words()).collect();
        let advised = |path| said.len() == 1 && said[0].contains(&format!("write `{path}`;"));
        assert!(write.map_or(said.is_empty(), advised), "{top}: {said:?}");
    }
}

#[test]
fn a_hosts_unused_variable_behind_a_lent_module_is_warned_of() {
    use crate::session::entry::{Entry, GuestScope, ImportLine};
    use crate::span::Span;
    let said = antt_terms::with_large_stack(|stack| {
        let src = "f|Specs.K → Specs.K|λ k. elim k [ Specs.wrap all_fine ↦ Specs.good | r ↦ r ]";
        let place = |what: &str| {
            let at = src.find(what).expect("in the text");
            Span::new(at, at + what.len())
        };
        let files = [("Specs".to_string(), SPECS.to_string())]
            .into_iter()
            .collect();
        let lines = [ImportLine::new("Specs", Span::default())];
        let opts = crate::session::CheckOptions::on(stack);
        let mut files = crate::session::MemoryModules(files);
        let mut entry = Entry::open("Mine", &lines, &mut files, opts).expect("it opens");
        let mut names = crate::names::NameTable::unbranded(src);
        let scope = GuestScope {
            uses: super::leaves(&["Specs"]),
            ..GuestScope::default()
        };
        let mut g = entry.builder().group(&[], &[]);
        let (ty, body) = src[2..].split_once('|').expect("two terms");
        let [ty, body] = [ty, body]
            .map(|it| (entry.term(&mut names, &mut g, place(it), &scope)).expect("it is read"));
        g.clause(crate::build::Lhs::Alias, body, Vec::new(), place("f"));
        let f = names.name(&super::nm("f"), place("f")).expect("a name");
        let submitted = entry.submit(&names, &g.function(f, ty).expect("closes"));
        assert_eq!(submitted.reports[0].status, Status::Admitted);
        submitted.reports[0].notes.clone()
    });
    assert!(
        matches!(&said[..], [(_, one)] if one.contains("write `Specs.all_fine`;")),
        "{said:?}"
    );
}

#[test]
fn a_definition_that_does_not_scope_keeps_its_marks() {
    let (c, _) = warned(
        "from Low use ℕ, zero, Bit\nfrom Bad use Off, few\n\nf : Bit → ℕ\nf Off = zero\n\ng : ℕ\nunfolding few\ng = zero\n",
    );
    assert_eq!(said(&c, "f").0, Status::Skipped);
    assert!(
        said(&c, "g").1.contains("was not admitted"),
        "{:?}",
        said(&c, "g")
    );
}

#[test]
fn a_lambdas_named_implicit_takes_no_name_that_would_match() {
    let h = |x: &str| {
        let text = format!("h : {{n : ℕ}} → T ℕ n → ℕ\nh = λ {{n = {x}}} t. zero\n");
        said(&check(&text), "h")
    };
    assert_eq!(h("m").0, Status::Admitted);
    for (x, is) in [("zero", "a constructor"), ("Off", "a `pattern abbrev`")] {
        let words =
            format!("`{x}` is {is} here, and the pattern of a λ or a `let` only binds names");
        assert!(h(x).1.contains(&words), "{x}: {:?}", h(x));
    }
    // (a constructor that is being declared, and hides a definition of the prelude)
    let text = "data G : Type 0 where\n  absurd : G\n  hh : (λ (absurd, b). b) (ℕ, G) → G\n";
    let words = said(&check(text), "G").1;
    assert!(words.contains("`absurd` is a constructor here"), "{words}");
}

#[test]
fn a_missing_case_is_proposed_by_names_that_share_it_out() {
    let low = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n
pub data T (A : Type 0) : Type 0 where\n  tip : T A\n  bin : A → T A → T A\n
pattern abbrev pub Done : T ℕ\nDone = tip\n
pattern abbrev pub Next : ℕ → T ℕ → T ℕ\nNext n r = bin n r\n
pub data L : Type 0 where\n  End : L\n  More : L → L\n";
    let own = "from Low use ℕ, zero, suc, T, L, End, More, Done, Next\n
pattern abbrev One : T ℕ → T ℕ\nOne r = Low.bin (suc zero) r\n
pattern abbrev O : L → T (L × L) → T (L × L)\nO l r = Low.bin (End, l) r\n
pattern abbrev I : L → L → T (L × L) → T (L × L)\nI k l r = Low.bin (More k, l) r\n
pattern abbrev Last : L → T L\nLast l = Low.bin l Low.tip\n
pattern abbrev Refused : T ℕ\nRefused = zero\n\n";
    for (text, words) in [
        ("it : T ℕ → ℕ\nit Done = zero", "`it (Next _ _) = …`"),
        (
            "it : T ℕ → ℕ\nit Done = zero\nit (Next zero r) = zero",
            "`it (Next (suc _) r) = …`",
        ),
        (
            "it : T (L × L) → ℕ\nit t = elim t [ Low.tip ↦ zero ]",
            "cases:\n  O _ _ ↦ …\n  I _ _ _ ↦ …",
        ),
        (
            "it : (A : Type 0) → T A → ℕ\nit A Low.tip = zero",
            "`it A (Low.bin _ _) = …`",
        ),
        // (`Last` leaves the longer ones)
        ("it : T L → ℕ\nit Low.tip = zero", "`it (Low.bin _ _) = …`"),
    ] {
        let top = format!("{own}{text}");
        let c = run_over(&[("Low", low), ("Top", &top)], &["Top"], |opts| opts);
        let said = said(&c, "it").1;
        assert!(said.contains(words), "{text}: {said}");
    }
}

#[test]
fn goals_are_shown_beside_a_long_list() {
    let own = "data L : Type 0 where\n  nil : L\n  cons : ℕ → L → L\n\npattern abbrev One : ℕ → L\nOne a = cons a nil\n\n";
    let long = |last: &str| format!("{}{last}{}", "(cons x ".repeat(3_000), ")".repeat(3_000));
    for text in [
        format!(
            "it : (x : ℕ) (l : L) → Id L l {} → ℕ\nit x (One a) p = ?\nit x l p = zero",
            long("nil")
        ),
        format!(
            "it : ℕ → L → ℕ\nit x (One a) = let l : L = {} in let p : Id L l l = refl in ?\nit x l = zero",
            long("(cons ? nil)")
        ),
        format!(
            "it : ℕ → L → ℕ\nit x (One a) = let p : Id L nil {} → ℕ = λ q. x in ?\nit x l = zero",
            long("(cons ? nil)")
        ),
    ] {
        let (status, said) = said(&check(&format!("{own}{text}")), "it");
        assert_eq!(
            (status, said.trim_start_matches('ℕ')),
            (Status::HasHoles, "")
        );
    }
}

/// A missing case is proposed by a definition whose implicit argument an index tells.
#[test]
fn a_case_is_proposed_by_a_definition_with_an_implicit_argument() {
    let src = "data N : Type 0 where\n  z : N\n  s : N → N\ndata V : N → Type 0 where\n  vn : V z\n  vc : {n : N} → V n → V (s n)\n\
        pattern abbrev more : {n : N} → V n → V (s n)\nmore r = vc r\nf : {n : N} → V n → N\nf vn = z\n";
    let c = antt_terms::with_large_stack(move |stack| crate::session::check_file(src, stack));
    let said = c.decls.last().expect("f").errors[0].message.to_string();
    assert!(said.contains("`f (more _) = …`"), "{said}");
}
