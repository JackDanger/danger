// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `rw L t` with a list, bare lemmas, `← e` and givens, and `rw L at h` (spec §4.13), end to end.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = src.to_string();
    antt_terms::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
}

/// (status, first error kind, first error message) of declaration `n`.
fn verdict(c: &Checked, n: &str) -> (Status, Option<EK>, String) {
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    let first = d.errors.first();
    (
        d.status,
        first.map(|e| e.kind.clone()),
        first.map(|e| e.message.finding()).unwrap_or_default(),
    )
}

fn admitted(c: &Checked, n: &str) {
    let (s, k, m) = verdict(c, n);
    assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
}

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

abbrev ap {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
ap f p = λ i. f (p i)

abbrev +-zero : (n : ℕ) → n + zero ≡ n
+-zero zero = refl
+-zero (suc n) = ap suc (+-zero n)

abbrev +-suc : (n k : ℕ) → n + suc k ≡ suc (n + k)
+-suc zero k = refl
+-suc (suc n) k = ap suc (+-suc n k)
";

/// Three places where two terms that must be one can differ in type; each is refused in plain words here, not as an internal error:
/// - `by-rw`, `by-simp`: a variable that the equation's side shows twice, met as `p : Rr × Rr` and again at `(d0 , d0) : D × D`.
/// - `under`: the same under a λ.
/// - `hetero`: a side condition that is a path over a line of types from `Rr` to `D`, whose two ends are asked to be one term.
#[test]
fn two_terms_of_two_types_are_not_put_to_typed_conversion() {
    let src = "\
data D : Type 0 where
  d0 : D

record Rr : Type 0 where
  fld : D

mod _ (Pr : Type 0) (u w : Pr) (r : Rr)
    (two : (S : Type 0) → S → (T : Type 0) → T → Pr)
    (h : (A : Type 0) (x : A × A) → (i : 𝕀) → Pr [ i = 0 ↦ two (A × A) x (A × A) x | i = 1 ↦ two (A × A) x (A × A) x ])
    (g : (A : Type 0) (x : A × A) → (i : 𝕀) → Pr [ i = 0 ↦ two (D → A × A) (λ _. x) (D → A × A) (λ _. x) | i = 1 ↦ w ])
    (L : (i : 𝕀) → Type 0 [ i = 0 ↦ Rr | i = 1 ↦ D ])
    (e : ((i : 𝕀) → L i [ i = 0 ↦ r | i = 1 ↦ d0 ]) → (i : 𝕀) → Pr [ i = 0 ↦ u | i = 1 ↦ w ])
    (Q : Pr → Type 0) (p : Rr × Rr) (q : Q w) where

  by-rw : Q (two (Rr × Rr) p (D × D) (d0 , d0))
  by-rw = rw h ?

  by-simp : Q (two (Rr × Rr) p (D × D) (d0 , d0))
  by-simp = simp h ?

  under : Q (two (D → Rr × Rr) (λ _. p) (D → D × D) (λ _. (d0 , d0)))
  under = simp g q

  hetero : Q u
  hetero = simp e q
";
    with(src, |c| {
        for n in ["by-rw", "by-simp", "under", "hetero"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::RewriteNoOccurrence)),
                "{n}: {m}"
            );
        }
    });
}

/// A lemma's arguments are read off the goal: all of them, the last ones, or the ones left blank.
#[test]
fn the_arguments_of_a_lemma_are_found_in_the_goal() {
    let src = format!(
        "{PRE}
abbrev bare : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
bare f k = rw +-zero refl

abbrev partly : (f : ℕ → ℕ) (k n : ℕ) → f (k + suc n) ≡ f (suc (k + n))
partly f k n = rw (+-suc k) refl

abbrev blank : (f : ℕ → ℕ) (k n : ℕ) → f (k + suc n) ≡ f (suc (k + n))
blank f k n = rw (+-suc _ n) refl
"
    );
    with(&src, |c| {
        admitted(c, "bare");
        admitted(c, "partly");
        admitted(c, "blank");
    });
}

/// In a face of a constructor that has a recursive field `rw` finds the arguments of its equation as it does anywhere.
#[test]
fn an_argument_that_is_not_written_is_found_in_a_boundary_beside_a_recursive_field() {
    let declared = |name: &str, proof: &str| {
        format!(
            "
data {name} : Type 0 where
  pt{name} : (k : ℕ) → P k → {name}
  seg{name} : (r : {name}) (k : ℕ) (i : 𝕀) → {name}
        [ i = 0 ↦ pt{name} (k + zero) ({proof}) | i = 1 ↦ pt{name} (k + zero) ({proof}) ]
"
        )
    };
    let src = format!(
        "{PRE}
data P : ℕ → Type 0 where
  mkP : (n : ℕ) → P n
{}{}{}",
        declared("Bare", "rw +-zero (mkP k)"),
        declared("Written", "rw (+-zero k) (mkP k)"),
        declared("Simp", "simp +-zero (mkP k)"),
    );
    with(&src, |c| {
        admitted(c, "Bare");
        admitted(c, "Written");
        admitted(c, "Simp");
    });
}

/// The second equation meets the goal that the first has left: only `+-suc` brings `k + zero` about, so the
/// other order finds no instance. A recursive call stands in the list like any equation.
#[test]
fn the_equations_of_a_list_apply_in_the_order_written() {
    let src = format!(
        "{PRE}
abbrev ordered : (f : ℕ → ℕ) (k : ℕ) → f (k + suc zero) ≡ f (suc k)
ordered f k = rw (+-suc, +-zero) refl

abbrev reversed : (f : ℕ → ℕ) (k : ℕ) → f (k + suc zero) ≡ f (suc k)
reversed f k = rw (+-zero, +-suc) refl

abbrev +-comm : (m n : ℕ) → m + n ≡ n + m
+-comm zero n = rw +-zero refl
+-comm (suc k) n = rw (+-suc, +-comm k n) refl
"
    );
    with(&src, |c| {
        admitted(c, "ordered");
        admitted(c, "+-comm");
        let (s, k, m) = verdict(c, "reversed");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
    });
}

/// `← e` looks for `e`'s right side. A side that is a bare variable fits everything, and is refused.
#[test]
fn an_arrow_takes_an_equation_the_other_way() {
    let src = format!(
        "{PRE}
abbrev back : (f : ℕ → ℕ) (k n : ℕ) → f (suc (k + n)) ≡ f (k + suc n)
back f k n = rw (← +-suc) refl

abbrev anything : (f : ℕ → ℕ) (k : ℕ) → f k ≡ f (k + zero)
anything f k = rw (← +-zero) refl
"
    );
    with(&src, |c| {
        admitted(c, "back");
        let (s, k, m) = verdict(c, "anything");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{m}"
        );
        assert!(
            m.contains("is a bare variable, which every part of the goal fits"),
            "{m}"
        );
    });
}

/// `←` is no reserved word. It names a function here, and at the head of a list's entry it is still the marker. First in a bracket, where bare it would begin a
/// nested action, the name is written `«←»`.
#[test]
fn the_arrow_is_a_name_everywhere_but_at_the_head_of_an_entry() {
    let src = format!(
        "{PRE}
abbrev ← : ℕ → ℕ
← n = n

abbrev named : (k : ℕ) → ← k ≡ k
named k = refl

abbrev marker : (f : ℕ → ℕ) (k n : ℕ) → f («←» (suc (k + n))) ≡ f (k + suc n)
marker f k n = rw (← +-suc) refl
"
    );
    with(&src, |c| {
        admitted(c, "named");
        admitted(c, "marker");
    });
}

/// As a tactic's list `(← e)` is one entry with the mark, in a statement of a `do` block too. A nested action is refused in a tactic's call,
/// as the term after the list, inside an entry, and in the scrutinee of an `elim` there.
#[test]
fn in_a_tactics_call_an_arrow_first_in_brackets_is_the_mark() {
    let src = format!(
        "{PRE}
abbrev ◌>>=◌ : {{A B : Type 0}} → A → (A → B) → B
◌>>=◌ a f = f a

abbrev marked : (k n : ℕ) → suc (k + n) ≡ k + suc n
marked k n = do rw (← +-suc) refl

abbrev after-the-list : (k n : ℕ) → k + suc n ≡ k + suc n → suc (k + n) ≡ k + suc n
after-the-list k n e = do rw (← +-suc) (← e)

abbrev in-an-entry : (k n : ℕ) → (ℕ → k + suc n ≡ suc (k + n)) → suc (k + n) ≡ k + suc n
in-an-entry k n e = do rw (← e (← n), +-suc) refl

abbrev in-a-scrutinee : (k n m : ℕ) → suc (k + n) ≡ k + suc n
in-a-scrutinee k n m = do rw (← +-suc) (elim (← m) [ zero ↦ refl | suc a ↦ refl ])
"
    );
    with(&src, |c| {
        admitted(c, "marked");
        for name in ["after-the-list", "in-an-entry", "in-a-scrutinee"] {
            let (s, _, m) = verdict(c, name);
            assert_eq!(s, Status::Rejected, "{name}: {m}");
            assert!(
                m.contains("a nested action `(← t)` runs just before the statement"),
                "{name}: {m}"
            );
        }
    });
}

/// What matching cannot reach comes from the list: a side condition, and a law record that fixes the operation
/// at the head of the lemma's side. The hypothesis `h` is an equation too, and need not be applied once used.
#[test]
fn a_given_fills_what_the_goal_does_not_show() {
    let src = format!(
        "{PRE}
abbrev cond : (n : ℕ) → n ≡ zero → n + n ≡ zero
cond n h = rw h refl

abbrev side : (f : ℕ → ℕ) (k : ℕ) → k ≡ zero → f (k + k) ≡ f zero
side f k h = rw (cond, h) refl

record IsComm (A : Type 0) (op : A → A → A) : Type 0 where
  comm : (a b : A) → op a b ≡ op b a

abbrev op-comm : (A : Type 0) (op : A → A → A) (L : IsComm A op) (a b : A) → op a b ≡ op b a
op-comm A op L a b = L.comm a b

abbrev law : (A : Type 0) (op : A → A → A) (L : IsComm A op) (f : A → A) (x y : A) → f (op x y) ≡ f (op y x)
law A op L f x y = rw (op-comm, L) refl

abbrev unlisted : (A : Type 0) (op : A → A → A) (L : IsComm A op) (f : A → A) (x y : A) → f (op x y) ≡ f (op y x)
unlisted A op L f x y = rw op-comm refl
"
    );
    with(&src, |c| {
        admitted(c, "side");
        admitted(c, "law");
        let (s, k, m) = verdict(c, "unlisted");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
    });
}

/// A constant that a `mod _` block defines stands applied to the block's parameters: inside the block it takes
/// no further argument, so it is a given.
#[test]
fn a_constant_of_the_enclosing_block_is_a_given() {
    let src = format!(
        "{PRE}
record IsComm (A : Type 0) (op : A → A → A) : Type 0 where
  comm : (a b : A) → op a b ≡ op b a

abbrev op-comm : (A : Type 0) (op : A → A → A) (L : IsComm A op) (a b : A) → op a b ≡ op b a
op-comm A op L a b = L.comm a b

mod _ (A : Type 0) (op : A → A → A) (c : (a b : A) → op a b ≡ op b a) where
  abbrev laws : IsComm A op
  laws = record {{ comm = c }}

  abbrev uses : (f : A → A) (x y : A) → f (op x y) ≡ f (op y x)
  uses f x y = rw (op-comm, laws) refl
"
    );
    with(&src, |c| admitted(c, "uses"));
}

/// A path given fits a path argument only if its type and its two ends may fit: `e : a ≡ b`, listed before the
/// proof `h : k ≡ zero` that `cond` wants, is not taken for it.
#[test]
fn a_path_given_is_matched_by_its_ends() {
    let src = format!(
        "{PRE}
abbrev cond : (n : ℕ) → n ≡ zero → n + n ≡ zero
cond n h = rw h refl

abbrev before : (f : ℕ → ℕ → ℕ) (k a b : ℕ) (e : a ≡ b) (h : k ≡ zero) → f (k + k) a ≡ f zero b
before f k a b e h = rw (cond, e, h) refl

abbrev after : (f : ℕ → ℕ → ℕ) (k a b : ℕ) (e : a ≡ b) (h : k ≡ zero) → f (k + k) a ≡ f zero b
after f k a b e h = rw (cond, h, e) refl
"
    );
    with(&src, |c| {
        admitted(c, "before");
        admitted(c, "after");
    });
}

/// `refl`, whose type is open, must not settle `n` as `zero` while the goal shows `k + k`.
/// Nor does a listed proof choose among instances: the first is taken, and the proof must fit it.
#[test]
fn a_side_condition_waits_for_the_search() {
    let src = format!(
        "{PRE}
abbrev cond : (n : ℕ) → n ≡ zero → n + n ≡ zero
cond n h = rw h refl

abbrev early : (f : ℕ → ℕ) (k : ℕ) → f (k + k) ≡ f zero
early f k = rw (cond, refl) refl

abbrev no-choice : (f : ℕ → ℕ → ℕ) (j k : ℕ) → k ≡ zero → f (j + j) (k + k) ≡ f (j + j) zero
no-choice f j k h = rw (cond, h) refl

abbrev written : (f : ℕ → ℕ → ℕ) (j k : ℕ) → k ≡ zero → f (j + j) (k + k) ≡ f (j + j) zero
written f j k h = rw (cond k, h) refl
"
    );
    with(&src, |c| {
        let (s, k, m) = verdict(c, "early");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{m}"
        );
        assert!(
            m.contains("looks as if it fitted an argument of type `k ≡ 0`"),
            "{m}"
        );
        let (s, k, m) = verdict(c, "no-choice");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{m}"
        );
        admitted(c, "written");
    });
}

/// A given whose own type is still open fits, and taking it settles that type: `refl`, at `?a ≡ ?a`, for the proof
/// of `zero ≡ zero` that `cond` wants.
#[test]
fn a_given_whose_type_is_still_open_fits() {
    let src = format!(
        "{PRE}
abbrev cond : (n : ℕ) → n ≡ zero → n + n ≡ zero
cond n h = rw h refl

abbrev open-given : (f : ℕ → ℕ) → f (zero + zero) ≡ f zero
open-given f = rw (cond, refl) refl
"
    );
    with(&src, |c| admitted(c, "open-given"));
}

/// An entry whose type a later argument decides may be an equation: a check that is refused without it waits for the type. What passes without it is made at once.
#[test]
fn a_refusal_waits_for_an_entry_of_an_unknown_type() {
    let src = format!(
        "{PRE}
axiom one : {{A C : Type 0}} → (A → C) → A → C
axiom never : {{A C : Type 0}} → (A → C) → C
axiom two : {{A B C : Type 0}} → (A → B → C) → A → B → C

mod _ (a w : ℕ) (P : ℕ → Type 0) (e : a ≡ w) (k : P a) (h : w ≡ zero) where
  by-rw : P zero → P a
  by-rw p = one (λ l. rw (e, l) p) h
  by-simp : P zero → P a
  by-simp p = one (λ l. simp (e, l) p) h
  at-a-term : P zero
  at-a-term = one (λ l. rw (e, l) at k) h
  in-a-list : P zero
  in-a-list = one (λ l. search only (rw (e, l) at k)) h
  a-given : P w → P a
  a-given p = one (λ l. rw (e, l) p) w
  types-it : (lem : P w → a ≡ zero) → P zero → P w × P a
  types-it lem p = never (λ l. (assumption, rw (lem, l) p))
  the-next-call : (g : ℕ → P zero) (t : P (suc a) → P zero) → P zero
  the-next-call g t = never (λ l. first_of (search only (t (search only (rw (e, l) at k))), search only (g l)))
  on-a-later-try : (t : a ≡ suc w → P a → P w) (g : ℕ → P zero) → P w → P a
  on-a-later-try t g p = two (λ j l. rw (e, l) (first_of (search only (t (cc only j) (search only k)), search only (p, g l)))) a w
  passed-over : (t : P (suc a) → ℕ → P zero) → P zero → P zero
  passed-over t p = one (λ l. first_of (search only p, search only (t (search only (rw (e, l) at k)) l))) a
  after-all-calls : P zero
  after-all-calls = one (λ l. first_of (search only (rw (e, l) at k), search only k)) h
  a-younger-blank : P w
  a-younger-blank = one (λ l. search only (rw (e, l) at k, let g = one {{C = ℕ}} (λ y. search only (y, a)) in g a)) a
"
    );
    with(&src, |c| {
        // (the match alone would tell the type of `l`, which is a blank from outside the call; or only a later call's text would)
        let refused = Vec::from_iter(c.decls.iter().filter(|d| !d.errors.is_empty()));
        assert_eq!(
            Vec::from_iter(refused.iter().map(|d| &*d.name)),
            ["types-it", "the-next-call"]
        );
        assert!(
            refused
                .iter()
                .all(|d| d.errors[0].words().contains("`never {A = …}`"))
        );
    });
}

/// A given whose type is a variable does not fit an argument of function type: `top : A`, listed before the law
/// record, is not taken for the relation that `le-top` leaves open.
#[test]
fn a_given_of_a_variable_type_fits_no_function_argument() {
    let src = format!(
        "{PRE}
record IsTop (A : Type 0) (le : A → A → Type 0) (top : A) : Type 0 where
  meet : A → A
  meet-top : meet top ≡ top

abbrev meet-top' : (A : Type 0) (le : A → A → Type 0) (top : A) (L : IsTop A le top) → L.meet top ≡ top
meet-top' A le top L = L.meet-top

abbrev uses : (A : Type 0) (le : A → A → Type 0) (top : A) (L : IsTop A le top) (f : A → A) → f (L.meet top) ≡ f top
uses A le top L f = rw (meet-top', top, L) refl
"
    );
    with(&src, |c| admitted(c, "uses"));
}

/// An open argument that is itself a type takes no given, and the refusal does not advise listing one.
#[test]
fn an_open_argument_that_is_a_type_is_to_be_written() {
    let src = format!(
        "{PRE}
abbrev typed : {{A : Type 0}} (a : A) (n : ℕ) → n + zero ≡ n
typed a n = +-zero n

abbrev listed : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
listed f k = rw (typed, ℕ, k) refl
"
    );
    with(&src, |c| {
        let (s, k, m) = verdict(c, "listed");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{m}"
        );
        assert!(m.ends_with("of type `Type 0`; write it"), "{m}");
    });
}

/// A call that reads a field of a record is opened where the record cannot be rebuilt around the rewritten field, so that the call and what it stands for get one verdict.
#[test]
fn a_call_is_opened_where_its_record_cannot_be_rebuilt() {
    let src = format!(
        "{PRE}
record T (P : ℕ → Type 0) : Type 0 where
  hi : ℕ × ℕ
  ok : P hi.0

abbrev top : {{P : ℕ → Type 0}} → T P → ℕ
top s = s.hi.0

abbrev next : {{P : ℕ → Type 0}} → T P → ℕ
next s = top s + zero

abbrev low : {{P : ℕ → Type 0}} → T P → ℕ
low s = s.hi.1

mod _ (P : ℕ → Type 0) (a b : T P) (g : T P → ℕ) (t : ℕ) (e : b.hi ≡ a.hi) (Q : ℕ → ℕ → Type 0) where
  a-call : top a ≡ t → top b ≡ t
  a-call h = rw e h

  two-calls : next a ≡ t → next b ≡ t
  two-calls h = rw e h

  beside-the-record : g b ≡ top a → g b ≡ top b
  beside-the-record h = rw e h

  before-the-record : Q (top a) (g b) → Q (top b) (g b)
  before-the-record h = rw e h

  after-the-record : Q (g b) (top a) → Q (g b) (top b)
  after-the-record h = rw e h

  both-calls : Q (top a) (low a) → Q (top b) (low b)
  both-calls h = rw e h

  both-calls-turned : Q (low a) (top a) → Q (low b) (top b)
  both-calls-turned h = rw e h

  the-record-alone : g a ≡ t → g b ≡ t
  the-record-alone h = rw e h
"
    );
    with(&src, |c| {
        for n in [
            "a-call",
            "two-calls",
            "beside-the-record",
            "before-the-record",
            "after-the-record",
            "both-calls",
            "both-calls-turned",
        ] {
            admitted(c, n);
        }
        let refused = verdict(c, "the-record-alone").1;
        assert_eq!(refused, Some(EK::RewriteMotiveIllTyped));
    });
}

/// A lemma over a bundle: its side is a field of the bundle it takes, `𝓜.op a b`, which fits the goal's `𝓜.op x y` and
/// takes `𝓜`. Nothing is listed.
#[test]
fn a_variable_under_a_projection_takes_the_goals_record() {
    let src = format!(
        "{PRE}
record Magma : Type 1 where
  Carrier : Type 0
  op : Carrier → Carrier → Carrier
  comm : (a b : Carrier) → op a b ≡ op b a

abbrev op-comm : (𝓜 : Magma) (a b : 𝓜.Carrier) → 𝓜.op a b ≡ 𝓜.op b a
op-comm 𝓜 a b = 𝓜.comm a b

abbrev bundle : (𝓜 : Magma) (f : 𝓜.Carrier → ℕ) (x y : 𝓜.Carrier) → f (𝓜.op x y) ≡ f (𝓜.op y x)
bundle 𝓜 f x y = rw op-comm refl
"
    );
    with(&src, |c| admitted(c, "bundle"));
}

/// `rw⁻¹` takes every equation of its list right to left, and `←` under it left to right.
#[test]
fn the_inverse_form_takes_a_list_too() {
    let src = format!(
        "{PRE}
abbrev both : (f : ℕ → ℕ) (k n : ℕ) → f (suc (k + n) + zero) ≡ f (k + suc n)
both f k n = rw⁻¹ (← +-zero, +-suc) refl
"
    );
    with(&src, |c| admitted(c, "both"));
}

/// A list must hold an equation.
#[test]
fn a_list_without_an_equation_is_refused() {
    let src = format!(
        "{PRE}
abbrev given-only : (k : ℕ) → k ≡ k
given-only k = rw (k, zero) refl
"
    );
    with(&src, |c| {
        let (s, k, m) = verdict(c, "given-only");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNeedsPath)),
            "{m}"
        );
        assert!(m.contains("needs an equation in its list"), "{m}");
    });
}

/// A function that ends in no path is no equation. Beside one it is a rule and a given for a side condition. Alone, it is taken for the
/// equation, gets its blanks, and is refused for what its type then is.
#[test]
fn a_sole_entry_that_is_no_equation_is_refused() {
    let src = format!(
        "{PRE}
abbrev idf : {{A : Type 0}} → A → A
idf x = x

abbrev listed : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
listed f k = rw (+-zero, f) refl

abbrev alone : (n : ℕ) → n ≡ n
alone n = rw idf refl

abbrev aloneAtℕ : (n : ℕ) → n ≡ n
aloneAtℕ n = rw suc refl
"
    );
    with(&src, |c| {
        admitted(c, "listed");
        let (s, k, m) = verdict(c, "alone");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{m}"
        );
        let (s, k, m) = verdict(c, "aloneAtℕ");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNeedsPath)),
            "{m}"
        );
        assert!(m.contains("`ℕ → ℕ`, which ends in no path type"), "{m}");
    });
}

/// A declared constant that does not unfold here is a given, in the list of `rw` and of `simp`, by its name or through a set.
#[test]
fn a_constant_that_does_not_unfold_is_a_given() {
    let uses = |kw: &str| {
        format!(
            "
fact-{kw} : f (suc zero) ≡ suc zero
fact-{kw} = {kw} (l, fact) refl

set-{kw} : f (suc zero) ≡ suc zero
set-{kw} = {kw} both refl

laws-{kw} : (n : ℕ) → f (g n) ≡ f n
laws-{kw} n = {kw} (by-laws, laws) refl

level-{kw} : f zero ≡ zero
level-{kw} = {kw} (by-any, any) refl

idle-{kw} : (n : ℕ) → f (n + zero) ≡ f n
idle-{kw} n = {kw} (+-zero, fact, any, fact) refl

meant-to-open-{kw} : (n : ℕ) → f (n + zero) ≡ f (n + none)
meant-to-open-{kw} n = {kw} (+-zero, none) refl
"
        )
    };
    let src = format!(
        "{PRE}
data Pos : ℕ → Type 0 where
  pos : (n : ℕ) → Pos (suc n)

data Any {{ℓ}} : Type ℓ where
  one : Any

record Laws : Type 0 where
  k : ℕ

axiom f : ℕ → ℕ
axiom g : ℕ → ℕ
axiom l : (m : ℕ) → Pos m → f m ≡ m
axiom by-laws : (L : Laws) (n : ℕ) → g n ≡ n
axiom by-any : Any {{0}} → f zero ≡ zero

fact : Pos (suc zero)
fact = pos zero

laws : Laws
laws = record {{ k = zero }}

any {{ℓ}} : Any {{ℓ}}
any = one

none : ℕ
none = zero

axiom anything {{ℓ}} : Any {{ℓ}}

by-an-axiom : f zero ≡ zero
by-an-axiom = simp (by-any, anything) refl

ruleset both = (l, fact)
{}{}",
        uses("rw"),
        uses("simp")
    );
    with(&src, |c| {
        admitted(c, "by-an-axiom");
        for kw in ["rw", "simp"] {
            let of = |n: &str| {
                let n = format!("{n}-{kw}");
                (c.decls.iter().find(|d| d.name == n)).expect("declared")
            };
            for n in ["fact", "set", "laws", "level"] {
                admitted(c, &of(n).name);
                assert!(of(n).notes.is_empty(), "{n}-{kw}: {:?}", of(n).notes);
            }
            admitted(c, &of("idle").name);
            for idle in ["`fact` does not unfold", "`any` does not unfold"] {
                let told = of("idle").notes.iter().filter(|n| n.1.contains(idle));
                assert_eq!(told.count(), 1, "{kw}: {:?}", of("idle").notes);
            }
            let (s, _, m) = verdict(c, &of("meant-to-open").name);
            assert_eq!(s, Status::Rejected, "{kw}: {m}");
            assert!(m.contains("Besides, `none` does not unfold"), "{kw}: {m}");
        }
    });
}

/// A message quotes an entry whole. A bracket is no part of the term that it encloses, so an application's place in the text
/// ends before the bracket that shuts its last argument, and begins after one that opens its function.
#[test]
fn an_entry_is_quoted_with_the_brackets_at_its_ends() {
    let src = format!(
        "{PRE}
abbrev at-the-end : (g : ℕ → ℕ → ℕ → ℕ) (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
at-the-end g f k = rw (+-zero, g (f (f k))) refl

abbrev at-both : (g : ℕ → ℕ → ℕ → ℕ) (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
at-both g f k = rw (+-zero, (g k) (f k)) refl
"
    );
    with(&src, |c| {
        for (name, entry) in [("at-the-end", "g (f (f k))"), ("at-both", "(g k) (f k)")] {
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            let quoted = format!("made no use of `{entry}`");
            assert!(d.notes[0].1.contains(&quoted), "{name}: {:?}", d.notes);
        }
    });
}

/// No part of the goal fits; or the only part that fits names a variable bound inside the goal, which `rw`
/// passes by.
#[test]
fn a_goal_without_an_instance_is_refused() {
    let src = format!(
        "{PRE}
abbrev none : (f : ℕ → ℕ) (k : ℕ) → f k ≡ f k
none f k = rw +-suc refl

abbrev bound : (k : ℕ) → ((n : ℕ) → n + zero ≡ n)
bound k = rw +-zero (λ n. refl)
"
    );
    with(&src, |c| {
        for n in ["none", "bound"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::RewriteNoOccurrence)),
                "{n}: {m}"
            );
            assert!(m.contains("no part of the goal"), "{n}: {m}");
        }
    });
}

/// `double (suc k)` computes to `suc (k + suc k)`, which holds the written instance. (Bare, `+-suc` fits at the
/// call itself, whose unfolding is `suc k + suc k`.)
#[test]
fn a_call_that_computes_is_looked_into() {
    let src = format!(
        "{PRE}
abbrev double : ℕ → ℕ
double n = n + n

abbrev inside : (f : ℕ → ℕ) (k : ℕ) → f (double (suc k)) ≡ f (suc (suc (k + k)))
inside f k = rw (+-suc k k) refl

abbrev at-the-call : (f : ℕ → ℕ) (k : ℕ) → f (double (suc k)) ≡ f (suc (suc (k + k)))
at-the-call f k = rw +-suc refl
"
    );
    with(&src, |c| {
        admitted(c, "inside");
        admitted(c, "at-the-call");
    });
}

/// A call whose eliminator waits on an argument APPLIED is stuck like one that waits on the argument itself: it
/// stays a call, and its other arguments are positions.
#[test]
fn a_call_stuck_on_an_argument_applied_stays_a_call() {
    let src = format!(
        "{PRE}
abbrev ap0 : (ℕ → ℕ) → ℕ → ℕ
ap0 x y = elim (x zero) [ zero ↦ y | suc _ ↦ y ]

abbrev bare : (f : ℕ → ℕ) (h : ℕ → ℕ) (k : ℕ) → f (ap0 h (k + zero)) ≡ f (ap0 h k)
bare f h k = rw +-zero refl

abbrev written : (f : ℕ → ℕ) (h : ℕ → ℕ) (k : ℕ) → f (ap0 h (k + zero)) ≡ f (ap0 h k)
written f h k = rw (+-zero k) refl
"
    );
    with(&src, |c| {
        admitted(c, "bare");
        admitted(c, "written");
    });
}

/// A call that has fired on one argument and now waits on another is shown as written, so that what its first
/// argument holds is a position. Naming it shows what it has computed to, whose scrutinee is one; so does the last walk.
#[test]
fn a_call_that_fired_and_waits_on_another_argument_is_shown_as_written() {
    let src = format!(
        "{PRE}
abbrev mx : ℕ → ℕ → ℕ
mx zero n = n
mx (suc m) zero = suc m
mx (suc m) (suc n) = suc (mx m n)

abbrev argument : (f : ℕ → ℕ) (k n : ℕ) → f (mx (suc (k + zero)) n) ≡ f (mx (suc k) n)
argument f k n = rw +-zero refl

data Bool : Type 0 where
  true false : Bool

abbrev ff : Bool → (ℕ → ℕ) → ℕ
ff true g = elim (g zero) [ zero ↦ zero | suc n ↦ n ]
ff false g = zero

abbrev shut : (f : ℕ → ℕ) (g : ℕ → ℕ) (m : ℕ) → g zero ≡ m → f (elim m [ zero ↦ zero | suc n ↦ n ]) ≡ zero → f (ff true g) ≡ zero
shut f g m e h = rw e h

abbrev named : (f : ℕ → ℕ) (g : ℕ → ℕ) (m : ℕ) → g zero ≡ m → f (elim m [ zero ↦ zero | suc n ↦ n ]) ≡ zero → f (ff true g) ≡ zero
named f g m e h = rw (e, ff) h
"
    );
    with(&src, |c| {
        for n in ["argument", "named", "shut"] {
            admitted(c, n);
        }
    });
}

/// A stuck call hides what its eliminator waits on, where it has computed that from its arguments: `gE a b` shows `a` and
/// `b`, not `a + b`. Naming `gE` opens the call, through a wrapper too, and then `a + b` is seen; so does the last walk.
#[test]
fn naming_a_stuck_definition_shows_what_its_eliminator_waits_on() {
    let src = format!(
        "{PRE}
abbrev gE : ℕ → ℕ → ℕ
gE n m = elim (n + m) [ zero ↦ zero | suc k ↦ k ]

abbrev wE : ℕ → ℕ → ℕ
wE n m = gE n m

abbrev hidden : (f : ℕ → ℕ) (a b c : ℕ) → a + b ≡ c → f (elim c [ zero ↦ zero | suc k ↦ k ]) ≡ zero → f (gE a b) ≡ zero
hidden f a b c e t = rw e t

abbrev named : (f : ℕ → ℕ) (a b c : ℕ) → a + b ≡ c → f (elim c [ zero ↦ zero | suc k ↦ k ]) ≡ zero → f (gE a b) ≡ zero
named f a b c e t = rw (e, gE) t

abbrev wrapped : (f : ℕ → ℕ) (a b c : ℕ) → a + b ≡ c → f (elim c [ zero ↦ zero | suc k ↦ k ]) ≡ zero → f (wE a b) ≡ zero
wrapped f a b c e t = rw (e, gE) t
"
    );
    with(&src, |c| {
        for n in ["named", "wrapped", "hidden"] {
            admitted(c, n);
        }
    });
}

/// Which instance a bare lemma takes first. `suc (a + suc b) + c` computes, and `a + suc b` is left where the computation is stuck.
/// There it is no call. So `d + suc e` is the first instance of `+-suc`; in `late` the second `+-suc` has no other.
#[test]
fn a_bare_lemma_takes_a_call_before_what_a_stuck_eliminator_waits_on() {
    let src = format!(
        "{PRE}
abbrev first : (P : ℕ → ℕ → Type 0) (a b c d e : ℕ) (h : P (suc (a + suc b) + c) (suc (d + e))) → P (suc (a + suc b) + c) (d + suc e)
first P a b c d e h = rw +-suc h

infixr 5 ◌∷◌
data List (A : Type 0) : Type 0 where
  [] : List A
  ◌∷◌ : A → List A → List A

abbrev pad : ℕ → List ℕ → List ℕ
pad zero x = x
pad (suc n) x = zero ∷ pad n x

abbrev late : (k : ℕ) (x : List ℕ) → pad (k + suc (suc zero)) x ≡ zero ∷ zero ∷ pad (k + zero) x
late k x = rw (+-suc, +-suc) refl
"
    );
    with(&src, |c| {
        admitted(c, "first");
        admitted(c, "late");
    });
}

/// A variable that the side mentions twice: `x + y` is no instance of `n + n`, and `z + z`, further on, is the first.
#[test]
fn a_variable_met_twice_must_stand_for_one_term() {
    let src = format!(
        "{PRE}
abbrev twice : (n : ℕ) → n + n ≡ n + n
twice n = refl

abbrev second : (f : ℕ → ℕ → ℕ) (x y z : ℕ) → f (x + y) (z + z) ≡ f (x + y) (z + z)
second f x y z = rw twice refl

abbrev none : (f : ℕ → ℕ) (x y : ℕ) → f (x + y) ≡ f (x + y)
none f x y = rw twice refl
"
    );
    with(&src, |c| {
        admitted(c, "second");
        let d = c
            .decls
            .iter()
            .find(|d| d.name == "second")
            .expect("reported");
        assert!(
            d.notes
                .iter()
                .all(|(_, m)| !m.contains("took the first instance")),
            "{:?}",
            d.notes
        );
        let (s, k, m) = verdict(c, "none");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
        assert!(m.contains("no part of the goal"), "{m}");
    });
}

/// Under the face `i = 0` of a dimension bound in the goal, `g i + zero` is `g 0 + zero`: what stands for the
/// variable is read there, and names nothing bound in the goal. So too for an instance that is not the first.
#[test]
fn an_instance_under_a_face_is_read_under_that_face() {
    let src = format!(
        "{PRE}
abbrev first : (f : ℕ → ℕ) (g : 𝕀 → ℕ) (v : (i : 𝕀) → ℕ [ i = 0 ↦ f (g 0) ]) → (i : 𝕀) → ℕ [ i = 0 ↦ f (g i + zero) ]
first f g v = rw +-zero v

abbrev hyp : (f : ℕ → ℕ) (g : 𝕀 → ℕ) (v : (i : 𝕀) → ℕ [ i = 0 ↦ f (g i + zero) ]) → (i : 𝕀) → ℕ [ i = 0 ↦ f (g 0) ]
hyp f g v = rw +-zero at v

abbrev later : (T : ℕ → Type 0) (g : 𝕀 → ℕ) (k : ℕ) (h : ℕ → T (k + zero)) → ℕ
later T g k h = let r : ((i : 𝕀) → T (k + zero) [ i = 0 ↦ h (g i + zero) ]) → ℕ = rw +-zero (λ _. zero) in zero
"
    );
    with(&src, |c| {
        admitted(c, "first");
        admitted(c, "hyp");
        let (s, k, m) = verdict(c, "later");
        assert_ne!(k, Some(EK::Internal), "{s:?} {m}");
    });
}

/// An instance under a binder that does not name the bound variable is an instance like any other.
#[test]
fn an_instance_under_a_binder_that_does_not_name_it_is_taken() {
    let src = format!(
        "{PRE}
abbrev under : (P : ℕ → ℕ → Type 0) (k : ℕ) → ((n : ℕ) → P n k) → (n : ℕ) → P n (k + zero)
under P k h = rw +-zero h
"
    );
    with(&src, |c| admitted(c, "under"));
}

/// A definition that only stands for something is opened, whether the list names it or not: `quadruple n` shows
/// `double n`. So are a constant and a `where`-bound function.
#[test]
fn what_only_stands_for_something_is_opened() {
    let src = format!(
        "{PRE}
abbrev double : ℕ → ℕ
double n = n + n

abbrev quadruple : ℕ → ℕ
quadruple n = double (double n)

abbrev unnamed : (n m k : ℕ) → double n ≡ m → double m ≡ k → quadruple n ≡ k
unnamed n m k e h = rw e h

abbrev named : (n m k : ℕ) → double n ≡ m → double m ≡ k → quadruple n ≡ k
named n m k e h = rw (e, quadruple) h

abbrev one : ℕ
one = suc zero

abbrev constant : (f : ℕ → ℕ) (m : ℕ) → zero ≡ m → f (suc m) ≡ m → f one ≡ zero
constant f m e h = rw e h

abbrev local : (Q : ℕ → Type 0) (n m : ℕ) → suc n ≡ m → Q (suc m) → ℕ
local Q n m e h = let r : Q (up n) = rw e h in zero
  where
    up : ℕ → ℕ
    up n = suc (suc n)

abbrev local-named : (Q : ℕ → Type 0) (n m : ℕ) → suc n ≡ m → Q (suc m) → ℕ
local-named Q n m e h = let r : Q (up n) = rw (e, up) h in zero
  where
    up : ℕ → ℕ
    up n = suc (suc n)
"
    );
    with(&src, |c| {
        for n in ["unnamed", "named", "constant", "local", "local-named"] {
            admitted(c, n);
        }
    });
}

/// The next equation of a list meets what the one before has left, and there what was opened on the way to a rewritten place
/// stays open. That is the price of leaving it open, and it goes both ways.
/// - `found`: after `+-zero` has rewritten under the call `Le …`, `Le-is` finds its arguments under the binders of what `Le` stands for.
/// - `next-round` is admitted and `next-round-took-b` refused. `pr2` drops `b`. The first round of `simp` leaves `R (y , y)`, in which
///   nothing settles `L`'s `b`, so `L` is not applied.
#[test]
fn the_next_equation_meets_what_the_one_before_left_open() {
    let src = format!(
        "{PRE}
abbrev Le : ℕ → ℕ → Type 0
Le m n = (k : ℕ) → k + m ≡ n → ℕ

abbrev Le-is : (a b : ℕ) → Le a b ≡ ((j : ℕ) → j + a ≡ b → ℕ)
Le-is a b = refl

abbrev found : (f : ℕ → ℕ) (k : ℕ) → Le (f (k + zero)) (f zero)
found f k = rw (+-zero, Le-is) (λ j p. zero)

abbrev found-written-out : (f : ℕ → ℕ) (k : ℕ) → Le (f k) (f zero)
found-written-out f k = rw Le-is (λ j p. zero)

data Three : Type 0 where
  three : ℕ → (ℕ → ℕ) → ℕ → Three

abbrev G : ℕ → (ℕ → ℕ) → Three
G m h = three (h m) h m

abbrev G-suc : (a : ℕ) → G a (λ y. suc y) ≡ three (suc a) (λ y. suc y) a
G-suc a = refl

abbrev misled : (P : Three → Three → Type 0) (k c : ℕ) → P (three zero (λ y. zero) k) (three (suc c) (λ y. suc y) c)
    → P (G (k + zero) (λ y. zero)) (G c (λ y. suc y))
misled P k c h = rw (+-zero, G-suc) h

abbrev misled-written-out : (P : Three → Three → Type 0) (k c : ℕ) → P (three zero (λ y. zero) k) (three (suc c) (λ y. suc y) c)
    → P (G k (λ y. zero)) (G c (λ y. suc y))
misled-written-out P k c h = rw G-suc h

abbrev pr2 : ℕ → ℕ → ℕ × ℕ
pr2 a b = (a , a)

abbrev next-round : (R : ℕ × ℕ → Type 0) (c : ℕ → ℕ × ℕ) (y z : ℕ) → zero ≡ y → ((b : ℕ) → pr2 y b ≡ c b) → R (y , y) → R (pr2 zero z)
next-round R c y z e L h = simp (e, L) h

abbrev next-round-took-b : (R : ℕ × ℕ → Type 0) (c : ℕ → ℕ × ℕ) (y z : ℕ) → zero ≡ y → ((b : ℕ) → pr2 y b ≡ c b) → R (c z) → R (pr2 zero z)
next-round-took-b R c y z e L h = simp (e, L) h
"
    );
    with(&src, |c| {
        admitted(c, "found");
        admitted(c, "found-written-out");
        admitted(c, "next-round");
        let (s, k, m) = verdict(c, "next-round-took-b");
        assert_eq!((s, k), (Status::Rejected, Some(EK::TypeMismatch)), "{m}");
        // (In `misled-written-out`, `G k (λ y. zero)` looks like an instance of `G a (λ y. suc y)`, since two λs fit unread. It is
        // none, and is passed over. In `misled` the first step has left that call open, so there is nothing to be misled by.)
        admitted(c, "misled");
        admitted(c, "misled-written-out");
    });
}

/// Of two parts that fit with different arguments the first is rewritten and the second is left. A note says so at data that others
/// may read, and beside a refusal or a hole.
#[test]
fn the_first_of_several_instances_is_taken_and_the_others_are_told() {
    let src = format!(
        "{PRE}
abbrev first : (P : ℕ → ℕ → Type 0) (a b : ℕ) → P a (b + zero) → P (a + zero) (b + zero)
first P a b h = rw +-zero h

shut : (P : ℕ → ℕ → Type 0) (a b : ℕ) → P a (b + zero) → P (a + zero) (b + zero)
shut P a b h = rw +-zero h

abbrev proof : (f : ℕ → ℕ → ℕ) (a b : ℕ) → f (a + zero) (b + zero) ≡ f a (b + zero)
proof f a b = rw +-zero

data Two : ℕ → ℕ → Type 0 where
  two : (a b : ℕ) → Two a b

abbrev indexed : (a b : ℕ) → Two a (b + zero) → Two (a + zero) (b + zero)
indexed a b h = rw +-zero h

holed : (f : ℕ → ℕ → ℕ) (a b : ℕ) → f (a + zero) (b + zero) ≡ f a b
holed f a b = rw +-zero ?

rest : (P : ℕ → ℕ → Type 0) (a b : ℕ) → P (a + zero) b → P (a + zero) (b + zero)
rest P a b h = rw +-zero h

closed : (f : ℕ → ℕ → ℕ) (a b : ℕ) → f (a + zero) (b + zero) ≡ f a b
closed f a b = rw +-zero

in-hand : (P : ℕ → ℕ → Type 0) (a b : ℕ) → P (a + zero) (b + zero) → P (a + zero) (suc b)
in-hand P a b h = rw +-zero at h

abbrev lhs : {{a b : ℕ}} → a ≡ b → ℕ
lhs {{a}} _ = a

abbrev by-its-type : (a b : ℕ) → a + zero ≡ b + zero → ℕ
by-its-type a b h = lhs (rw +-zero at h)
"
    );
    with(&src, |c| {
        for (name, status, told) in [
            ("first", Status::Admitted, true),
            ("shut", Status::Admitted, false),
            ("proof", Status::Admitted, false),
            ("indexed", Status::Admitted, true),
            ("holed", Status::HasHoles, true),
            ("rest", Status::Rejected, true),
            ("closed", Status::Rejected, true),
            ("in-hand", Status::Rejected, true),
            ("by-its-type", Status::Admitted, true),
        ] {
            let d = c.decls.iter().find(|d| d.name == name).expect("reported");
            let note =
                |m: &String| m.contains("took the first instance") && m.contains("1 other part(s)");
            let said = (d.status, d.notes.iter().any(|it| note(&it.1)));
            assert_eq!(said, (status, told), "{name}: {:?}", d.notes);
        }
    });
}

/// The search for an instance ends at the one that is taken: what stands after it may be too large to walk. One that fits only at
/// a bundle that is looked up gives way to a later one that fits plainly.
#[test]
fn the_search_for_an_instance_ends_at_the_one_that_is_taken() {
    let src = format!(
        "{PRE}
data Tree : Type 0 where
  leaf : ℕ → Tree
  node : Tree → Tree → Tree

abbrev full : ℕ → ℕ → Tree
full zero k = leaf k
full (suc n) k = node (full n (k + k)) (full n (suc (k + k)))

abbrev five : ℕ
five = suc (suc (suc (suc (suc zero))))

before : (P : ℕ → Tree → Type 0) (a : ℕ) → P a (full (five + five + five + five + five) zero)
    → P (a + zero) (full (five + five + five + five + five) zero)
before P a h = rw +-zero h

record Op (A : Type 0) : Type 0 where
  op : A → A
  twice : (x : A) → (i : 𝕀) → A [ i = 0 ↦ op (op x) | i = 1 ↦ x ]

abbrev twice : {{A : Type 0}} ⦃o : Op A⦄ (x : A) → o.op (o.op x) ≡ x
twice ⦃o⦄ x = o.twice x

mod _ (flip : ℕ → ℕ) (law : (x : ℕ) → flip (flip x) ≡ x) (B : Type 0) (p : Op B) (P : ℕ → B → Type 0) (a : ℕ) (b : B) where
  instance abbrev flips : Op ℕ
  flips = record {{ op = flip; twice = law }}

  plain-later : P (flip (flip a)) b → P (flip (flip a)) (p.op (p.op b))
  plain-later h = rw twice h

  late-alone : P a b → P (flip (flip a)) b
  late-alone h = rw twice h
"
    );
    with(&src, |c| {
        for name in ["before", "plain-later", "late-alone"] {
            admitted(c, name);
        }
    });
}

/// `rw L at h` gives the hypothesis at its rewritten type, and states that type itself.
#[test]
fn rw_in_rewrites_the_type_of_a_term_in_hand() {
    let src = format!(
        "{PRE}
abbrev one : (P : ℕ → Type 0) (k : ℕ) → P (k + zero) → P k
one P k h = rw +-zero at h

abbrev two : (P : ℕ → Type 0) (k n : ℕ) → P (k + suc (n + zero)) → P (suc (k + n))
two P k n h = rw (+-zero, +-suc) at h

abbrev back : (P : ℕ → Type 0) (k : ℕ) → P k → P (k + zero)
back P k h = rw (← (+-zero k)) at h

abbrev named : (P : ℕ → Type 0) (k : ℕ) → P (k + zero) → P k
named P k h = let h' = rw +-zero at h in h'

abbrev absent : (P : ℕ → Type 0) (k n : ℕ) → P k → P k
absent P k n h = rw (+-zero n) at h
"
    );
    with(&src, |c| {
        for n in ["one", "two", "back", "named"] {
            admitted(c, n);
        }
        let (s, k, m) = verdict(c, "absent");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
        assert!(
            m.contains("endpoint in the hypothesis's type") && m.contains("`rw (e, d) at h`"),
            "{m}"
        );
        assert!(m.contains("`subst (λ x. …) e h`"), "{m}");
    });
}

/// A blank that stands under a binder inside an entry is admitted where it names none of the binders.
/// Under `let`s it always is: its spine names none of them, and the goal settles it as it settles any blank.
/// `inctx` and `settled₁` hold this. A blank that nothing settles is refused as such.
#[test]
fn a_blank_under_a_binder_inside_an_entry_is_moved_out_or_left_out() {
    let src = format!(
        "{PRE}
abbrev pk : ℕ → zero ≡ zero
pk m = refl

abbrev noctx : ℕ
noctx = rw (pk (let w : ℕ = _ in let e : ℕ = _ in e)) zero

abbrev inctx : (f : ℕ → ℕ) (k : ℕ) → f zero ≡ f zero
inctx f k = rw (pk (let w : ℕ = _ in let e : ℕ = _ in e)) refl

data Bx (A : Type 0) : Type 0 where
  mk : A → Bx A

abbrev bxr : (A : Type 0) → Bx A ≡ Bx A
bxr A = refl

abbrev settled₀ : Bx ℕ
settled₀ = rw (bxr (let y : ℕ = zero in _)) (mk zero)

abbrev settled₁ : ℕ → Bx ℕ
settled₁ k = rw (bxr (let y : ℕ = zero in _)) (mk zero)

abbrev underλ : (g : (ℕ → ℕ) → ℕ) (e : (h : ℕ → ℕ) → g h ≡ zero) (f : ℕ → ℕ) → f (g (λ x. x)) ≡ f zero
underλ g e f = rw (e (λ x. _)) refl
"
    );
    with(&src, |c| {
        admitted(c, "settled₀");
        admitted(c, "settled₁");
        for n in ["noctx", "inctx", "underλ"] {
            let d = (c.decls.iter().find(|d| d.name == n)).expect("reported");
            assert_ne!(d.status, Status::Admitted, "{n}");
            let said: Vec<String> = (d.errors.iter().map(|e| e.message.finding()))
                .chain(d.notes.iter().map(|(_, m)| m.clone()))
                .collect();
            assert!(
                !(said.iter()).any(|m| m.contains("kernel invariant") || m.contains("internal")),
                "{n}: {said:?}"
            );
        }
        for n in ["noctx", "inctx"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::RewriteUndetermined)),
                "{n}: {m}"
            );
            assert!(m.contains("that this equation leaves open"), "{n}: {m}");
        }
    });
}

/// Two λs can look alike though they differ: `F (λ x. x) a` looks like an instance of `F (λ x. suc x) n`.
/// It is none, and is passed over, with nothing settled: the next part is taken.
/// So too for a written blank, at a level that the goal shows, and where every part that looks like an instance is none,
/// which is refused as a goal with no instance is.
#[test]
fn a_part_that_only_looks_like_an_instance_is_passed_over() {
    let src = format!(
        "{PRE}
abbrev later : (F : (ℕ → ℕ) → ℕ → ℕ) (lem : (n : ℕ) → F (λ x. suc x) n ≡ n) (P : ℕ → ℕ → Type 0) (a b : ℕ)
  → P (F (λ x. x) a) b → P (F (λ x. x) a) (F (λ x. suc x) b)
later F lem P a b q = rw lem q

abbrev blank : (F : (ℕ → ℕ) → ℕ → ℕ) (lem : (n : ℕ) → F (λ x. suc x) n ≡ n) (P : ℕ → ℕ → Type 0) (a b : ℕ)
  → P (F (λ x. x) a) b → P (F (λ x. x) a) (F (λ x. suc x) b)
blank F lem P a b q = rw (lem _) q

abbrev iter {{ℓ}} : {{A : Type ℓ}} → (A → A) → ℕ → A → A
iter f zero a = a
iter f (suc n) a = f (iter f n a)

abbrev const-iter {{ℓ}} : {{A : Type ℓ}} (n : ℕ) (a : A) → iter (λ x. a) n a ≡ a
const-iter zero a = refl
const-iter (suc n) a = refl

abbrev levels : (P : ℕ → ℕ → Type 0) (m a b : ℕ) → P (iter (λ x. x) m a) b → P (iter (λ x. x) m a) (iter (λ x. b) m b)
levels P m a b q = rw const-iter q

abbrev none : (F : (ℕ → ℕ) → ℕ → ℕ) (lem : (n : ℕ) → F (λ x. suc x) n ≡ n) (P : ℕ → Type 0) (a : ℕ)
  → P a → P (F (λ x. x) a)
none F lem P a q = rw lem q
"
    );
    with(&src, |c| {
        admitted(c, "later");
        admitted(c, "blank");
        admitted(c, "levels");
        let (s, k, m) = verdict(c, "none");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
        assert!(m.contains("no part of the goal"), "{m}");
    });
}

/// An argument of a declared record type is filled from the list. A given that only looks fitting (its type's parameter is a
/// λ that differs from the wanted one) is passed over. Of two that fit, the first with which the goal holds something to
/// rewrite is taken: `second`'s goal is about `times`'s operation, and `plus` stands first in the list. With neither, the
/// form is refused. `a : A` is such an argument once `b₀ : Box Pt` has settled `A`, so it takes `p₀`, not the goal's `p₁`.
#[test]
fn of_the_givens_that_fit_a_record_argument_the_first_with_something_to_rewrite_is_taken() {
    let src = format!(
        "{PRE}
record Fixes (f : ℕ → ℕ) : Type 0 where
  at-zero : f zero ≡ zero

abbrev looks : (G : ℕ → ℕ) (e : Fixes (λ x. x) → (n : ℕ) → G n ≡ n) (r₁ : Fixes (λ x. x + x)) (r₂ : Fixes (λ x. x))
  (P : ℕ → Type 0) (a : ℕ) → P a → P (G a)
looks G e r₁ r₂ P a q = rw (e, r₁, r₂) q

record Mag : Type 0 where
  op : ℕ → ℕ → ℕ
  unit : (a : ℕ) → op a zero ≡ a

abbrev unit-of : (M : Mag) (a : ℕ) → M.op a zero ≡ a
unit-of M a = M.unit a

abbrev plus : Mag
plus = record {{ op = ◌+◌ ; unit = +-zero }}

infixl 7 ◌*'◌
abbrev ◌*'◌ : ℕ → ℕ → ℕ
zero *' n = zero
suc m *' n = suc (m *' n)

abbrev *'-zero : (n : ℕ) → n *' zero ≡ n
*'-zero zero = refl
*'-zero (suc n) = ap suc (*'-zero n)

abbrev times : Mag
times = record {{ op = ◌*'◌ ; unit = *'-zero }}

abbrev second : (P : ℕ → Type 0) (c : ℕ) → P c → P (c *' zero)
second P c q = rw (unit-of, plus, times) q

abbrev first : (P : ℕ → Type 0) (c : ℕ) → P c → P (c + zero)
first P c q = rw (unit-of, plus, times) q

abbrev neither : (P : ℕ → Type 0) (c : ℕ) → P c → P (suc c)
neither P c q = rw (unit-of, plus, times) q

record Pt : Type 0 where
  px : ℕ

record Box (A : Type 0) : Type 0 where
  val : A

abbrev settled : (H : (A : Type 0) → Box A → A → ℕ) (e : (A : Type 0) (b : Box A) (a : A) → H A b a ≡ zero)
  (b₀ : Box Pt) (p₀ p₁ : Pt) (P : ℕ → ℕ → Type 0) → P (H Pt b₀ p₁) zero → P (H Pt b₀ p₁) (H Pt b₀ p₀)
settled H e b₀ p₀ p₁ P q = rw (e, b₀, p₀) q
"
    );
    with(&src, |c| {
        admitted(c, "looks");
        admitted(c, "second");
        admitted(c, "first");
        admitted(c, "settled");
        let (s, k, m) = verdict(c, "neither");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
        assert!(m.contains("no part of the goal"), "{m}");
    });
}

/// A side condition takes the first given that is of its type, not the first that looks so: `h₁`'s type differs from the
/// wanted one under a λ.
#[test]
fn a_side_condition_takes_the_first_given_of_its_type() {
    let src = format!(
        "{PRE}
abbrev side : (Q : (ℕ → ℕ) → Type 0) (e : (n : ℕ) → Q (λ x. n) → n + zero ≡ zero) (P : ℕ → Type 0) (k : ℕ)
  → Q (λ x. x) → Q (λ x. k) → P zero → P (k + zero)
side Q e P k h₁ h₂ q = rw (e, h₁, h₂) q
"
    );
    with(&src, |c| admitted(c, "side"));
}

/// What an earlier equation has put into the goal carries that equation's levels, and they count as settled:
/// `spin'`, which `swap` has put, and the goal's `Box {ℓ} α` show one level for `still`.
/// So too for a `simp` that meets what an `rw` has left.
#[test]
fn a_level_that_an_earlier_equation_has_settled_is_read_as_settled() {
    let src = format!(
        "{PRE}
data Box {{ℓ}} (A : Type ℓ) : Type ℓ where
  box : A → Box A

mod _ {{ℓ}} {{A : Type ℓ}} where
  abbrev spin : ℕ → Box A → Box A
  spin zero x = x
  spin (suc n) x = spin n x

  abbrev spin' : ℕ → Box A → Box A
  spin' zero x = x
  spin' (suc n) x = spin' n x

  abbrev swap : (n : ℕ) (x : Box A) → spin n x ≡ spin' n x
  swap zero x = refl
  swap (suc n) x = swap n x

  abbrev still : (n : ℕ) (x : Box A) → spin' n x ≡ x
  still zero x = refl
  still (suc n) x = still n x

mod _ {{ℓ}} {{α : Type ℓ}} where
  abbrev both : (n : ℕ) (x : Box α) → spin n x ≡ x
  both n x = rw (swap, still) refl

  abbrev both-simp : (n : ℕ) (x : Box α) → spin n x ≡ x
  both-simp n x = rw swap (simp still refl)

abbrev mono : (n : ℕ) (x : Box ℕ) → spin n x ≡ x
mono n x = rw (swap, still) refl
"
    );
    with(&src, |c| {
        admitted(c, "both");
        admitted(c, "both-simp");
        admitted(c, "mono");
    });
}

/// Where `simp` opens its list, the types of two givens show one level for a lemma if the two read alike:
/// the type of `mkR ◌+◌ zero`, which is elaborated in the list, and the type of `r`, at `0`.
#[test]
fn two_givens_show_one_level_if_the_two_read_alike() {
    let src = format!(
        "{PRE}
record R {{ℓ}} (A : Type ℓ) (op : A → A → A) : Type ℓ where
  tag : A

abbrev mkR {{ℓ}} : {{A : Type ℓ}} (op : A → A → A) → A → R A op
mkR op a = record {{ tag = a }}

infixl 7 ◌*◌
abbrev ◌*◌ : ℕ → ℕ → ℕ
zero * n = zero
suc m * n = n + (m * n)

mod _ {{ℓ}} {{A : Type ℓ}} where
  abbrev pk : ℕ → A → A → A
  pk zero a b = a
  pk (suc k) a b = pk k a b

  abbrev pk' : ℕ → A → A → A
  pk' zero a b = a
  pk' (suc k) a b = pk' k a b

  abbrev pk-eq : (k : ℕ) (a b : A) → pk k a b ≡ pk' k a b
  pk-eq zero a b = refl
  pk-eq (suc k) a b = pk-eq k a b

  abbrev e : (op op' : A → A → A) (L : R A op) (M : R A op') (k : ℕ) (a b c : A) → op (op' (pk k a b) c) c ≡ op (op' (pk' k a b) c) c
  e op op' L M k a b c = ap (λ z. op (op' z c) c) (pk-eq k a b)

abbrev mixed : (r : R ℕ ◌*◌) (k a b c : ℕ) → pk k a b * c + c ≡ pk' k a b * c + c
mixed r k a b c = simp (e, mkR ◌+◌ zero, r) refl

abbrev both-synth : (k a b c : ℕ) → pk k a b * c + c ≡ pk' k a b * c + c
both-synth k a b c = simp (e, mkR ◌+◌ zero, mkR ◌*◌ zero) refl
"
    );
    with(&src, |c| {
        admitted(c, "mixed");
        admitted(c, "both-synth");
    });
}

/// Where more than one place of a round is at fault, the places that are not at fault are still rewritten.
/// The two `n + zero` need one another, and go in together; `h a` and `h b`, on which the types of `v₁` and `v₂` depend, are left
/// alone, and a note says so.
/// The two that need one another may stand at two depths (`h c` in a Π's domain and under it). One place of the same term may
/// be at fault (`w`'s type depends on it), at their depth or at another: the others go in without it, if the term stands at no
/// more than eight places. At nine, each is tried alone, and the two that need one another go in in the next round, in which
/// the term stands at three.
#[test]
fn places_at_fault_do_not_take_with_them_places_that_need_one_another() {
    let src = format!(
        "{PRE}
abbrev whole : (W : ℕ → Type 0) (g : (m : ℕ) → W m) (Q : (m : ℕ) → W m → Type 0) (U : ℕ → Type 0)
  → (T : (m : ℕ) → U m → (m' : ℕ) → U m' → Type 0) (h : ℕ → ℕ) (a b n : ℕ) (e : (x : ℕ) → h x ≡ x)
  → (v₁ : U (h a)) (v₂ : U (h b))
  → (Q n (g n) → T (h a) v₁ (h b) v₂) → Q (n + zero) (g (n + zero)) → T (h a) v₁ (h b) v₂
whole W g Q U T h a b n e v₁ v₂ t = simp (+-zero, e) t

abbrev two-depths : (U : ℕ → Type 0) (T : (m : ℕ) → U m → (m' : ℕ) → U m' → Type 0) (h : ℕ → ℕ) (e : (x : ℕ) → h x ≡ x)
  → (R : (m : ℕ) → U m → Type 0) (a b c : ℕ) (v₁ : U (h a)) (v₂ : U (h b))
  → (((x : U c) → R c x) → T (h a) v₁ (h b) v₂) → ((x : U (h c)) → R (h c) x) → T (h a) v₁ (h b) v₂
two-depths U T h e R a b c v₁ v₂ t = simp e t

abbrev deeper-fault : (W : ℕ → Type 0) (g : (m : ℕ) → W m) (Q : (m : ℕ) → W m → Type 0) (U : ℕ → Type 0)
  → (T : (m : ℕ) → U m → Type 0) (h : ℕ → ℕ) (e : (x : ℕ) → h x ≡ x) (b c : ℕ) (w : U (h c)) (v : U (h b))
  → (Q c (g c) → T (h c) w → T (h b) v) → Q (h c) (g (h c)) → T (h c) w → T (h b) v
deeper-fault W g Q U T h e b c w v t = simp e t

abbrev one-of-them : (W : ℕ → Type 0) (g : (m : ℕ) → W m) (U : ℕ → Type 0) (T : (m : ℕ) → U m → Type 0) (h : ℕ → ℕ)
  → (e : (x : ℕ) → h x ≡ x) (Qb : (m : ℕ) → W m → (m' : ℕ) → U m' → Type 0) (b c : ℕ) (w : U (h c)) (v : U (h b))
  → (Qb c (g c) (h c) w → T (h b) v) → Qb (h c) (g (h c)) (h c) w → T (h b) v
one-of-them W g U T h e Qb b c w v t = simp e t

abbrev one-of-them-deeper : (U : ℕ → Type 0) (T : (m : ℕ) → U m → Type 0) (h : ℕ → ℕ) (e : (x : ℕ) → h x ≡ x)
  → (R : (m : ℕ) → U m → Type 0) (S : Type 0 → Type 0 → Type 0 → Type 0) (b c : ℕ) (w : U (h c)) (v : U (h b))
  → S ((x : U c) → R c x) ((z₁ z₂ : ℕ) → T (h c) w) (T (h b) v)
  → S ((x : U (h c)) → R (h c) x) ((z₁ z₂ : ℕ) → T (h c) w) (T (h b) v)
one-of-them-deeper U T h e R S b c w v t = simp e t

abbrev eight : (W : ℕ → Type 0) (g : (m : ℕ) → W m) (U : ℕ → Type 0) (T : (m : ℕ) → U m → Type 0) (h : ℕ → ℕ)
  → (e : (x : ℕ) → h x ≡ x) (R : (m : ℕ) → W m → (m' : ℕ) → U m' → ℕ → ℕ → ℕ → ℕ → ℕ → Type 0) (b c : ℕ)
  → (w : U (h c)) (v : U (h b)) → (R c (g c) (h c) w c c c c c → T (h b) v)
  → R (h c) (g (h c)) (h c) w (h c) (h c) (h c) (h c) (h c) → T (h b) v
eight W g U T h e R b c w v t = simp e t

abbrev nine : (W : ℕ → Type 0) (g : (m : ℕ) → W m) (U : ℕ → Type 0) (T : (m : ℕ) → U m → Type 0) (h : ℕ → ℕ)
  → (e : (x : ℕ) → h x ≡ x) (R : (m : ℕ) → W m → (m' : ℕ) → U m' → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Type 0) (b c : ℕ)
  → (w : U (h c)) (v : U (h b)) → (R c (g c) (h c) w c c c c c c → T (h b) v)
  → R (h c) (g (h c)) (h c) w (h c) (h c) (h c) (h c) (h c) (h c) → T (h b) v
nine W g U T h e R b c w v t = simp e t
"
    );
    with(&src, |c| {
        let all = [
            "whole",
            "two-depths",
            "deeper-fault",
            "one-of-them",
            "one-of-them-deeper",
            "eight",
            "nine",
        ];
        for n in all {
            admitted(c, n);
            let d = (c.decls.iter().find(|d| d.name == n)).expect("reported");
            assert!(
                d.notes.iter().any(|(_, m)| m.contains("left alone")),
                "{n}: {:?}",
                d.notes
            );
        }
    });
}

/// A call whose goal still holds a blank waits for the rest of the application that it stands in (spec §4.5), also where its list names a
/// lemma bare, with arguments not written. An entry of the list may be what decides the goal.
/// What only the call's own last argument would decide is still refused.
#[test]
fn a_call_with_a_bare_lemma_waits_for_its_goal() {
    let src = format!(
        "{PRE}
g : {{A : Type 0}} → ((x : A) → x ≡ x) → ℕ
g _ = zero

mod _ (P : ℕ → ℕ → Type 0) (f : ℕ → ℕ) (k : ℕ) where
  written : (tk : (b : ℕ) → P (k + zero) b → b ≡ k + zero → ℕ) → P k k → ℕ
  written tk h = tk _ (rw (+-zero k) h) refl

  bare : (tk : (b : ℕ) → P (k + zero) b → b ≡ k + zero → ℕ) → P k k → ℕ
  bare tk h = tk _ (rw +-zero h) refl

  two-bare : (tk : (b : ℕ) → P (k + zero + zero) b → b ≡ k + zero → ℕ) → P k k → ℕ
  two-bare tk h = tk _ (rw (+-zero, +-zero) h) refl

  an-entry-decides : ℕ
  an-entry-decides = g (λ x. rw⁻¹ (+-zero x) refl)

  an-entry-decides-before-a-bare-one : ℕ
  an-entry-decides-before-a-bare-one = g (λ x. rw (← (+-zero x), +-zero) refl)

  only-itself : (tk : (b : ℕ) → f (k + zero) ≡ b → ℕ) → ℕ
  only-itself tk = tk _ (rw +-zero refl)
"
    );
    with(&src, |c| {
        for n in [
            "written",
            "bare",
            "two-bare",
            "an-entry-decides",
            "an-entry-decides-before-a-bare-one",
        ] {
            admitted(c, n);
        }
        let (s, k, m) = verdict(c, "only-itself");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{m}"
        );
    });
}

/// A call waits for its goal also where its list leaves something to be inferred (spec §4.5, condition (2)):
/// a lemma with a level parameter and an implicit argument, which the entry's own arguments decide (`applied`),
/// and an implicit argument that only the goal decides (`left-open`).
/// Each is admitted as the text with everything written is.
#[test]
fn a_call_whose_list_makes_a_metavariable_waits_for_its_goal() {
    let src = format!(
        "{PRE}
poly {{ℓ}} : {{A : Type ℓ}} (f : ℕ → A) (n : ℕ) → f (n + zero) ≡ f n
poly f n = ap f (+-zero n)

+-zero' : {{n : ℕ}} → n + zero ≡ n
+-zero' {{n = n}} = +-zero n

mod _ (f : ℕ → ℕ) (k : ℕ) (tr : (a b c : ℕ) → a ≡ b → b ≡ c → a ≡ c) where
  written : f (k + zero) ≡ f k
  written = tr _ _ _ (rw (poly {{0}} {{A = ℕ}} f k) refl) refl

  applied : f (k + zero) ≡ f k
  applied = tr _ _ _ (rw (poly f) refl) refl

  left-open : f (k + zero) ≡ f k
  left-open = tr _ _ _ (rw +-zero' refl) refl

  by-simp : f (k + zero) ≡ f k
  by-simp = tr _ _ _ (simp (poly f) refl) refl

  two-wait : (both : (a b : ℕ) → f (k + zero) ≡ a → f (k + zero) ≡ b → a ≡ f k → b ≡ f k → ℕ) → ℕ
  two-wait both = both _ _ (rw (poly f) refl) (rw +-zero' refl) refl refl
"
    );
    with(&src, |c| {
        for n in ["written", "applied", "left-open", "by-simp", "two-wait"] {
            admitted(c, n);
        }
    });
}

/// What `rw` reports, as data: of each row's text the place of the refusal and its whole matter, as `antt report` writes it,
/// so that every field is held, printed or not. Every kind of refusal has a row.
#[test]
fn refusals_as_data() {
    use super::matter_decl::{bare, first_error, hold, hold_words};
    use serde_json::{Value, json};
    let by = |tactic: &str, code: &str, class: &str, found: Value| json!({ "code": code, "class": class, "tactic": bare(tactic), "found": found });
    let goal = || json!({ "form": "the-goal" });
    let open = |nth: u32, among: u32, named: Option<&str>| json!({ "nth": nth, "among": among, "named": named.map(bare) });
    // (two types that look alike, so that what stands for `f` is of another type than `f`; and a λ, which has no type of its own to settle the level by)
    const SHAPES: &str = "\
data U : Type 0 where
  u0 : U
  u1 : U

data B : Type 0 where
  tt : B
  ff : B

abbrev flip : U → U
flip u0 = u1
flip u1 = u0

axiom hh {ℓ} : {D : Type ℓ} (d : D) → U

axiom lq : (f : B → B) → hh {D = B → B} f ≡ u0

axiom lv {ℓ} : (f : Type (ℓ + 1) → B) → hh {D = Type (ℓ + 1) → B} f ≡ u0
";
    let looks_like = |whole: &str, side: &str, stands_there: &str| {
        let named = if stands_there == "y" { "n" } else { "f" };
        json!({ "looks_like": {
            "tactic": bare("rw"), "rewrites": goal(), "whole": whole, "side": side, "stands_there": stands_there, "argument": open(1, 1, Some(named)),
        } })
    };
    let rows: Vec<(String, &str, Value)> = vec![
        (
            "t : (k : ℕ) → k ≡ k\nt k = rw (k, zero) refl".into(),
            "(k, zero)",
            by("rw", "rw-list-has-no-equation", "call-ill-formed", json!({ "tactic": bare("rw") })),
        ),
        // (`rw⁻¹` is told by its own name)
        (
            "t : (k : ℕ) → k ≡ k\nt k = rw⁻¹ (k, zero) refl".into(),
            "(k, zero)",
            by("rw⁻¹", "rw-list-has-no-equation", "call-ill-formed", json!({ "tactic": bare("rw⁻¹") })),
        ),
        (
            "t : (f : ℕ → ℕ) (k : ℕ) → f k ≡ f (k + zero)\nt f k = rw (← +-zero) refl".into(),
            "+-zero",
            by("rw", "rw-side-to-find-is-a-bare-variable", "entry-unusable", json!({ "tactic": bare("rw"), "rewrites": goal() })),
        ),
        (
            "t : (f : ℕ → ℕ) (k : ℕ) → f k ≡ f k\nt f k = rw +-suc refl".into(),
            "+-suc",
            by(
                "rw",
                "rw-no-part-is-an-instance",
                "nothing-found",
                json!({ "tactic": bare("rw"), "rewrites": goal(), "whole": "f k ≡ f k", "side": "?0 f k + suc (?1 f k)", "the_other_side_fits": null }),
            ),
        ),
        // (the type of a term in hand)
        (
            "t : (f : ℕ → ℕ) (k : ℕ) → f k ≡ f k → f k ≡ f k\nt f k h = rw +-suc at h".into(),
            "+-suc",
            by(
                "rw",
                "rw-no-part-is-an-instance",
                "nothing-found",
                json!({ "tactic": bare("rw"), "rewrites": { "form": "the-type-of-a-hypothesis" }, "whole": "f k ≡ f k", "side": "?4 f k h + suc (?5 f k h)", "the_other_side_fits": null }),
            ),
        ),
        (
            "cond : (n : ℕ) → n ≡ zero → n + n ≡ zero\ncond n h = rw h refl\n\nt : (f : ℕ → ℕ) (k : ℕ) → f (k + k) ≡ f zero\nt f k = rw (cond, refl) refl".into(),
            "cond",
            by("rw", "rw-given-does-not-fit", "entry-unusable", json!({ "given": "refl {A = ℕ} {a = k}", "wanted": "k ≡ 0" })),
        ),
        (
            format!("{SHAPES}\nt : hh {{D = U → U}} flip ≡ u0\nt = rw lq refl"),
            "lq",
            by(
                "rw",
                "rw-part-is-not-of-the-arguments-type",
                "nothing-found",
                looks_like("hh flip ≡ u0", "hh {D = B → B} ?0", "flip"),
            ),
        ),
        (
            format!("{SHAPES}\nt : hh {{D = Type 1 → B}} (λ _. tt) ≡ u0\nt = rw lv refl"),
            "lv",
            by(
                "rw",
                "rw-part-cannot-be-checked-yet",
                "not-determined-yet",
                looks_like(
                    "hh {D = Type 1 → B} (λ x. tt) ≡ u0",
                    "hh {?ℓ2 + 2} {D = Type (?ℓ2 + 1) → B} ?1",
                    "λ x. tt",
                ),
            ),
        ),
    ];
    let mut rows = rows;
    // (Under the face `j = 0`, `y` is a number, so what is noted there is held to the argument's type. In the call's own context it is of the type `L j`, so it is not taken.)
    rows.push((
        format!(
            "{SHAPES}\nt : (L : (i : 𝕀) → Type 0 [ i = 0 ↦ ℕ | i = 1 ↦ U ]) (c₀ : (n : ℕ) (k : 𝕀) → ℕ [ k = 0 ↦ zero ]) (Q : ℕ → Type 0) (j : 𝕀) (y : L j) (w : Q zero) → Q (hcom 0 1 zero [ j = 0 ↦ k. c₀ (y + zero) k ])\nt L c₀ Q j y w = rw +-zero _"
        ),
        "+-zero",
        by(
            "rw",
            "rw-part-is-not-of-the-arguments-type",
            "nothing-found",
            looks_like(
                "Q (hcom 0 1 0 [ j = 0 ↦ k. c₀ (y + 0) k ])",
                "?0 L c₀ Q j y w + 0",
                "y",
            ),
        ),
    ));
    // (`ℓ + 1` alone does not settle `c`. The type of `f₂` settles `c` as `c₂`, and the other choice for `c` does not fit.)
    rows.push((
        format!(
            "{SHAPES}\naxiom two {{ℓ ℓ'}} : {{A : Type ℓ}} {{C : Type ℓ'}} (a : A) (b : C) → U\naxiom F {{ℓ}} : (Type ℓ → B) → Type 0\naxiom lem4 {{ℓ}} : (c : Type (ℓ + 1) → B) (f : ℕ → F c) → two {{A = Type (ℓ + 1) → B}} {{C = ℕ → F c}} c f ≡ u0\nt : (c₂ : Type 1 → B) (f₂ : ℕ → F c₂) → two {{A = Type 1 → B}} {{C = ℕ → F c₂}} (λ _. tt) f₂ ≡ u0\nt c₂ f₂ = rw lem4 refl"
        ),
        "lem4",
        by(
            "rw",
            "rw-first-instance-does-not-fit",
            "nothing-found",
            json!({ "tactic": bare("rw"), "rewrites": goal(), "stands_there": "λ x. tt", "argument": open(1, 2, Some("c")) }),
        ),
    ));
    // an argument that nothing settles: a side condition that was looked for in vain; a datum, which is not looked for; a type, which no listed term fills
    let not_settled = |argument: Value, of_type: &str, sought: Value, listed: bool| {
        by(
            "rw",
            "rw-argument-is-not-settled",
            "entry-unusable",
            json!({ "what": {
                "tactic": bare("rw"), "rewrites": goal(), "argument": argument, "of_type": of_type, "sought": sought, "a_listed_term_could_fill_it": listed,
            } }),
        )
    };
    rows.push((
        "cond : (n : ℕ) → n ≡ zero → n + n ≡ zero\ncond n h = rw h refl\n\nt : (f : ℕ → ℕ) (k : ℕ) → f (k + k) ≡ f zero\nt f k = rw cond refl".into(),
        "cond",
        not_settled(open(2, 2, None), "k ≡ 0", json!({ "form": "in-vain", "cut_short_by": null }), true),
    ));
    rows.push((
        "t : (f : ℕ → ℕ) (c : ℕ) (e : (a : ℕ) → c ≡ f a) (n : ℕ) → c ≡ f n\nt f c e n = rw e refl"
            .into(),
        "e",
        not_settled(open(1, 1, Some("a")), "ℕ", json!({ "form": "no" }), true),
    ));
    rows.push((
        "t : (c d : ℕ) (e : (A : Type 0) → c ≡ d) → c ≡ d\nt c d e = rw e refl".into(),
        "e",
        not_settled(
            open(1, 1, Some("A")),
            "Type 0",
            json!({ "form": "no" }),
            false,
        ),
    ));
    // (the search for a side condition, cut short by each of its two bounds: one hypothesis that leads ever on stops it by depth, six by their number)
    let cut_short = |form: &str, most: u32| json!({ "form": "in-vain", "cut_short_by": { "form": form, "most": most } });
    for (on_and_on, form, most) in [("s0", "depth", 3), ("s0 s1 s2 s3 s4 s5", "count", 200)] {
        rows.push((
            format!("t : (P : ℕ → Type 0) (c d k : ℕ) ({on_and_on} : (n : ℕ) → P (suc n) → P n) (e : P k → c ≡ d) → c ≡ d\nt P c d k {on_and_on} e = rw e refl"),
            "e",
            not_settled(open(1, 1, None), "P k", cut_short(form, most), true),
        ));
    }
    // no occurrence of the endpoint
    let hypothesis = || json!({ "form": "the-type-of-a-hypothesis" });
    let own = |name: &str| json!({ "module": "scratch.T", "spelled": name, "whole": format!("scratch.T.{name}") });
    let eq = || json!([own("◌≡◌")]);
    let none_found = |tactic: &str,
                      rewrites: Value,
                      side: &str,
                      [endpoint, whole]: [&str; 2],
                      more: Value| {
        let mut what = json!({
            "tactic": bare(tactic), "rewrites": rewrites, "side": { "form": side }, "endpoint": endpoint, "whole": whole,
            "the_whole_shows_the_endpoint": false, "under": [], "looked_inside": [], "looked_inside_in_all": 0,
            "left_as_they_stand": 0, "not_tested": 0, "said_of_those": null, "stands_inside_a_call_of": null, "the_other_endpoint_occurs": null,
        });
        for (key, value) in more.as_object().expect("an object") {
            what[key] = value.clone();
        }
        by(
            tactic,
            "rw-no-occurrence-of-the-endpoint",
            "nothing-found",
            json!({ "what": what }),
        )
    };
    let turned =
        |by: &str| json!({ "the_other_endpoint_occurs": { "entry": "e", "by": { "form": by } } });
    const HALF: &str = "half : ℕ → ℕ\nhalf zero = zero\nhalf (suc zero) = zero\nhalf (suc (suc n)) = suc (half n)\n\npick : ℕ → ℕ → ℕ\npick n zero = half n\npick n (suc k) = k\n\n";
    const TWIN: &str =
        "abbrev twin : ℕ → ℕ × ℕ\ntwin n = (n, n)\n\nabbrev first : ℕ × ℕ → ℕ\nfirst p = p.0\n\n";
    let from = rows.len();
    // neither endpoint; the other one, by each way to turn the entry; `rw⁻¹`; a hypothesis's type, both ways
    rows.push((
        "t : (n k m : ℕ) → n ≡ m → k ≡ k\nt n k m e = rw e refl".into(),
        "rw e refl",
        none_found("rw", goal(), "left", ["n", "k ≡ k"], json!({})),
    ));
    rows.push((
        "t : (f : ℕ → ℕ) (n m : ℕ) → n ≡ m → f m ≡ f m\nt f n m e = rw e refl".into(),
        "rw e refl",
        none_found(
            "rw",
            goal(),
            "left",
            ["n", "f m ≡ f m"],
            turned("writing-the-arrow"),
        ),
    ));
    rows.push((
        "t : (f : ℕ → ℕ) (n m : ℕ) → n ≡ m → f n ≡ f n\nt f n m e = rw (← e) refl".into(),
        "rw (← e) refl",
        none_found(
            "rw",
            goal(),
            "right",
            ["m", "f n ≡ f n"],
            turned("dropping-the-arrow"),
        ),
    ));
    rows.push((
        "t : (f : ℕ → ℕ) (n m : ℕ) → n ≡ m → f n ≡ f n\nt f n m e = rw⁻¹ e refl".into(),
        "rw⁻¹ e refl",
        none_found(
            "rw⁻¹",
            goal(),
            "right",
            ["m", "f n ≡ f n"],
            turned("writing-the-arrow"),
        ),
    ));
    rows.push((
        "t : (n k m : ℕ) → n ≡ m → k ≡ k → k ≡ k\nt n k m e h = rw e at h".into(),
        "rw e at h",
        none_found("rw", hypothesis(), "left", ["n", "k ≡ k"], json!({})),
    ));
    rows.push((
        "t : (n k m : ℕ) → n ≡ m → k ≡ k → k ≡ k\nt n k m e h = rw (← e) at h".into(),
        "rw (← e) at h",
        none_found("rw", hypothesis(), "right", ["m", "k ≡ k"], json!({})),
    ));
    // what is rewritten shows the endpoint, which has computed away
    rows.push((
        format!("{TWIN}t : (a : ℕ) (q : ℕ × ℕ) → twin a ≡ q → first (twin a) ≡ first (twin a)\nt a q e = rw e refl"),
        "rw e refl",
        none_found(
            "rw",
            goal(),
            "left",
            ["twin a", "first (twin a) ≡ first (twin a)"],
            json!({ "the_whole_shows_the_endpoint": true, "looked_inside": [own("◌≡◌"), own("first"), own("twin")], "looked_inside_in_all": 3 }),
        ),
    ));
    // the endpoint stands inside a call that the search left shut (and the other one occurs)
    rows.push((
        format!("{HALF}t : (n m : ℕ) → half n ≡ zero → pick n m ≡ zero\nunfolding pick\nt n m e = rw e"),
        "rw e",
        none_found(
            "rw",
            goal(),
            "left",
            ["half n", "pick n m ≡ 0"],
            json!({
                "looked_inside": eq(), "looked_inside_in_all": 1,
                "stands_inside_a_call_of": { "item": own("pick"), "to_write": "pick" },
                "the_other_endpoint_occurs": { "entry": "e", "by": { "form": "writing-the-arrow" } },
            }),
        ),
    ));
    // in a branch of an extension type's boundary
    rows.push((
        "t : (n k m : ℕ) (e : n ≡ m) (i : 𝕀) → (k ≡ k) [ i = 0 ↦ rw e refl ]\nt n k m e i = refl"
            .into(),
        "rw e refl",
        none_found(
            "rw",
            goal(),
            "left",
            ["n", "k ≡ k"],
            json!({ "under": ["i = 0"], "looked_inside": eq(), "looked_inside_in_all": 1 }),
        ),
    ));
    // as many definitions looked inside as the sentence names, one more, and two more
    let six = (1..=6)
        .map(|i| format!("abbrev a{i} : ℕ → ℕ\na{i} x = x\n\n"))
        .collect::<String>();
    for (calls, in_all) in [
        ("a1 (a2 (a3 (a4 k)))", 5),
        ("a1 (a2 (a3 (a4 (a5 k))))", 6),
        ("a1 (a2 (a3 (a4 (a5 (a6 k)))))", 7),
    ] {
        rows.push((
            format!("{six}t : (k m : ℕ) → suc k ≡ m → {calls} ≡ k\nt k m e = rw e refl"),
            "rw e refl",
            none_found(
                "rw",
                goal(),
                "left",
                ["suc k", &format!("{calls} ≡ k")],
                json!({ "looked_inside": [own("◌≡◌"), own("a1"), own("a2"), own("a3"), own("a4")], "looked_inside_in_all": in_all }),
            ),
        ));
    }
    // nothing looked inside
    rows.push((
        "t : (Q : ℕ → Type 0) (n k m : ℕ) → n ≡ m → Q k → Q k\nt Q n k m e q = rw e q".into(),
        "rw e q",
        none_found(
            "rw",
            goal(),
            "left",
            ["n", "Q k"],
            json!({ "looked_inside": [], "looked_inside_in_all": 0 }),
        ),
    ));
    // the other endpoint, in a hypothesis's type
    rows.push((
        "t : (n q : ℕ) → q ≡ n → (q ≡ zero) → zero ≡ zero\nt n q e h = rw (← e) at h".into(),
        "rw (← e) at h",
        none_found(
            "rw",
            hypothesis(),
            "right",
            ["n", "q ≡ 0"],
            turned("dropping-the-arrow"),
        ),
    ));
    // what is rewritten shows the endpoint, and the other endpoint occurs: the order of the two sentences
    rows.push((
        format!("{TWIN}abbrev konst : ℕ → ℕ → ℕ\nkonst a b = a\n\nt : (a : ℕ) (q : ℕ × ℕ) → twin a ≡ q → konst (first q) (first (twin a)) ≡ first q\nt a q e = rw e refl"),
        "rw e refl",
        none_found(
            "rw",
            goal(),
            "left",
            ["twin a", "konst (first q) (first (twin a)) ≡ first q"],
            json!({
                "the_whole_shows_the_endpoint": true,
                "the_other_endpoint_occurs": { "entry": "e", "by": { "form": "writing-the-arrow" } },
                "looked_inside": [own("◌≡◌"), own("konst")],
                "looked_inside_in_all": 2,
            }),
        ),
    ));
    // two faces assumed at once
    rows.push((
        format!("{HALF}t : (n k m : ℕ) (e : n ≡ m) (i j : 𝕀) → k ≡ k\nunfolding pick\nt n k m e i j = hcom 0 1 (refl {{a = k}}) [ i = 0 ↦ _. hcom 0 1 (refl {{a = k}}) [ j = 1 ↦ _. rw e refl ] ]"),
        "rw e refl",
        none_found("rw", goal(), "left", ["n", "k ≡ k"], json!({ "under": ["i = 0", "j = 1"], "looked_inside": eq(), "looked_inside_in_all": 1 })),
    ));
    // a position that the search does not go into (the coercion has computed to a box, and is printed so)
    const BOXED: &str = "Q (let x' : hcom 0 1 ℕ [ i = 0 ↦ x'. ℕ ] = ([ i = 0 ↦ x ], hcom 0 1 (hcom 0 1 x [ i = 0 ↦ j. x ]) [ i = 0 ↦ z. x ]) in x')";
    rows.push((
        "abbrev FD : 𝕀 → 𝕀 → Type 0\nFD i j = hcom 0 1 ℕ [ i = 0 ↦ _. ℕ | j = 0 ↦ _. ℕ ]\n\nt : (n m : ℕ) (i : 𝕀) (Q : FD i 1 → Type 0) (x : FD i 0) → n ≡ m → Q (coe 0 1 (j. FD i j) x) → Q (coe 0 1 (j. FD i j) x)\nt n m i Q x e q = rw e q".into(),
        "rw e q",
        none_found(
            "rw",
            goal(),
            "left",
            ["n", BOXED],
            json!({
                "left_as_they_stand": 1,
                "said_of_those": { "not_yet_data": "what-a-search-left-unsearched" },
                "looked_inside": [],
                "looked_inside_in_all": 0,
            }),
        ),
    ));
    let texts: Vec<String> = (rows.iter())
        .map(|(text, ..)| format!("{PRE}\n{text}\n"))
        .collect();
    let rows: Vec<(&str, &str, Value)> = (texts.iter().zip(&rows))
        .map(|(text, (_, at, matter))| (&**text, *at, matter.clone()))
        .collect();
    hold(&rows);
    // The sentences whole, and what each advises: no other test spells them whole.
    const OPEN: &str = "that the equation leaves open (implicit ones counted)";
    let said = [
        ("`rw` needs an equation in its list: none of these entries has a type that ends in a path `a ≡ b`".to_string(), None),
        ("`rw⁻¹` needs an equation in its list: none of these entries has a type that ends in a path `a ≡ b`".to_string(), None),
        ("`rw`: the side of this equation that is to be found in the goal is a bare variable, which every part of the goal fits".to_string(), Some("give the equation its arguments")),
        ("`rw`: no part of the goal `f k ≡ f k` is an instance of `?0 f k + suc (?1 f k)`, where each `?n …` is an argument that the equation leaves open".to_string(), None),
        ("`rw`: no part of the hypothesis's type `f k ≡ f k` is an instance of `?4 f k h + suc (?5 f k h)`, where each `?n …` is an argument that the equation leaves open".to_string(), None),
        ("the listed `refl {A = ℕ} {a = k}` looks as if it fitted an argument of type `k ≡ 0` that this equation leaves open, and does not".to_string(), Some("write that argument")),
        (format!("`rw`: a part of the goal `hh flip ≡ u0` looks like an instance of `hh {{D = B → B}} ?0`, but `flip`, which stands there for argument 1 (`f`) of the 1 {OPEN}, is not of that argument's type"), Some("write the equation's arguments")),
        (format!("`rw`: a part of the goal `hh {{D = Type 1 → B}} (λ x. tt) ≡ u0` looks like an instance of `hh {{?ℓ2 + 2}} {{D = Type (?ℓ2 + 1) → B}} ?1`, but `λ x. tt`, which stands there for argument 1 (`f`) of the 1 {OPEN}, cannot be checked until what its type turns on is known"), Some("write the equation's arguments")),
        (format!("`rw`: a part of the goal `Q (hcom 0 1 0 [ j = 0 ↦ k. c₀ (y + 0) k ])` looks like an instance of `?0 L c₀ Q j y w + 0`, but `y`, which stands there for argument 1 (`n`) of the 1 {OPEN}, is not of that argument's type"), Some("write the equation's arguments")),
        (format!("`rw`: the first part of the goal that looks like an instance of this equation's side does not fit it: `λ x. tt` stands there for argument 1 (`c`) of the 2 {OPEN}, and cannot be that argument"), Some("write the equation's arguments")),
        ("`rw`: neither the goal nor the list settles argument 2 of the 2 that this equation leaves open (implicit ones counted), of type `k ≡ 0`, and no proof of it was found among the hypotheses and the list; write it, or list a term of that type".to_string(), None),
        ("`rw`: neither the goal nor the list settles argument 1 (`a`) of the 1 that this equation leaves open (implicit ones counted), of type `ℕ`; write it, or list a term of that type".to_string(), None),
        ("`rw`: neither the goal nor the list settles argument 1 (`A`) of the 1 that this equation leaves open (implicit ones counted), of type `Type 0`; write it".to_string(), None),
        ("`rw`: neither the goal nor the list settles argument 1 of the 1 that this equation leaves open (implicit ones counted), of type `P k`, and no proof of it was found among the hypotheses and the list (the search stopped 3 rules deep, with rules still to try); write it, or list a term of that type".to_string(), None),
        ("`rw`: neither the goal nor the list settles argument 1 of the 1 that this equation leaves open (implicit ones counted), of type `P k`, and no proof of it was found among the hypotheses and the list (the search stopped after 200 rules had fitted); write it, or list a term of that type".to_string(), None),
    ];
    // (the sentence of "no occurrence" as far as "Looked for `", with its holes)
    let frame = |kw: &str,
                 side: &str,
                 whole: &str,
                 by_hand: &str,
                 stands: &str,
                 turned: &str,
                 caveats: &str| {
        let named = match whole {
            "the goal" => format!("`{kw} (e, d) t`"),
            _ => format!("`{kw} (e, d) at h`"),
        };
        let write = if turned.is_empty() {
            "Write"
        } else {
            "Else write"
        };
        format!(
            "`{kw}`: no occurrence of the path's {side} endpoint in {whole}.{turned} {write} the family yourself and transport, {by_hand}.{stands} The search is in what {whole} computes to. A call of which no clause has fired shows only its arguments, unless the list names its definition, as in {named}{caveats}. Looked for `"
        )
    };
    let none_with = |kw: &str,
                     side: &str,
                     whole: &str,
                     by_hand: &str,
                     [stands, turned, caveats]: [&str; 3],
                     [endpoint, shown]: [&str; 2],
                     tail: &str| {
        let head = frame(kw, side, whole, by_hand, stands, turned, caveats);
        (
            format!("{head}{endpoint}` in {whole} `{shown}`{tail}"),
            None,
        )
    };
    let none = |kw: &str,
                side: &str,
                whole: &str,
                by_hand: &str,
                stands: &str,
                turned: &str,
                terms: [&str; 2],
                tail: &str| {
        none_with(kw, side, whole, by_hand, [stands, turned, ""], terms, tail)
    };
    const STANDS: &str = " The goal as printed shows that endpoint, but it is printed as written: either the endpoint stands under a call that computes, and what that computes to keeps only its parts or drops it (a projection of a pair or record has fired, a function by cases has taken a step, a definition does not use that argument), or it stands at a place that is not searched (a dimension, a face, a constructor's parameter), or what the goal shows is another term that is written alike (a path at the dimension `0` is written as a function at the number `0` is).";
    const EQ: &str = " (looked inside `◌≡◌`)";
    let other = |whole: &str, entry: &str| {
        format!(" The path's other endpoint does occur in {whole}: {entry} rewrites that one.")
    };
    let (g, h) = ("the goal", "the hypothesis's type");
    let mut said = Vec::from(said);
    assert_eq!(said.len(), from);
    said.extend([
        none("rw", "left", g, "`subst (λ x. …) (sym e) t`", "", "", ["n", "k ≡ k"], ""),
        none("rw", "left", g, "`subst (λ x. …) (sym e) t`", "", &other(g, "`← e` in the list"), ["n", "f m ≡ f m"], ""),
        none("rw", "right", g, "`subst (λ x. …) e t`", "", &other(g, "`e` in the list, without the `←`,"), ["m", "f n ≡ f n"], ""),
        none("rw⁻¹", "right", g, "`subst (λ x. …) e t`", "", &other(g, "`← e` in the list"), ["m", "f n ≡ f n"], ""),
        none("rw", "left", h, "`subst (λ x. …) e h`", "", "", ["n", "k ≡ k"], ""),
        none("rw", "right", h, "`subst (λ x. …) (sym e) h`", "", "", ["m", "k ≡ k"], ""),
        none("rw", "left", g, "`subst (λ x. …) (sym e) t`", STANDS, "", ["twin a", "first (twin a) ≡ first (twin a)"], " (looked inside `◌≡◌`, `first`, `twin`)"),
        none("rw", "left", g, "`subst (λ x. …) (sym e) t`", "", &format!(" The endpoint stands inside a call of `pick`, which the search left shut: put `pick` in the list as well, and that call is opened.{}", other(g, "`← e` in the list")), ["half n", "pick n m ≡ 0"], EQ),
        none("rw", "left", g, "`subst (λ x. …) (sym e) t`", "", "", ["n", "k ≡ k"], &format!(" under the hypothesis `i = 0`{EQ}")),
        none("rw", "left", g, "`subst (λ x. …) (sym e) t`", "", "", ["suc k", "a1 (a2 (a3 (a4 k))) ≡ k"], " (looked inside `◌≡◌`, `a1`, `a2`, `a3`, `a4`)"),
        none("rw", "left", g, "`subst (λ x. …) (sym e) t`", "", "", ["suc k", "a1 (a2 (a3 (a4 (a5 k)))) ≡ k"], " (looked inside `◌≡◌`, `a1`, `a2`, `a3`, `a4` and 1 more definitions)"),
        none("rw", "left", g, "`subst (λ x. …) (sym e) t`", "", "", ["suc k", "a1 (a2 (a3 (a4 (a5 (a6 k))))) ≡ k"], " (looked inside `◌≡◌`, `a1`, `a2`, `a3`, `a4` and 2 more definitions)"),
        none("rw", "left", g, "`subst (λ x. …) (sym e) t`", "", "", ["n", "Q k"], ""),
        none("rw", "right", h, "`subst (λ x. …) (sym e) h`", "", &other(h, "`e` in the list, without the `←`,"), ["n", "q ≡ 0"], ""),
        none("rw", "left", g, "`subst (λ x. …) (sym e) t`", STANDS, &other(g, "`← e` in the list"), ["twin a", "konst (first q) (first (twin a)) ≡ first q"], " (looked inside `◌≡◌`, `konst`)"),
        none("rw", "left", g, "`subst (λ x. …) (sym e) t`", "", "", ["n", "k ≡ k"], &format!(" under the hypothesis `i = 0 ∧ j = 1`{EQ}")),
        none_with("rw", "left", g, "`subst (λ x. …) (sym e) t`", ["", "", " [1 position(s) of a shape this version does not search inside were left as they stand: the components of a box (formal composite introduction) (at the goal › argument 1 of `Q`)]"], ["n", BOXED], ""),
    ]);
    let words: Vec<&str> = said.iter().map(|(words, _)| &**words).collect();
    hold_words(&rows, &words);
    // (No text here draws a position that was searched inside and not tested: a value made by hand.)
    {
        use crate::elab::forms::rw::{Endpoint, Finding, NoOccurrence, Rewritten};
        use crate::matter::{NamedItem, NotWritten, NotYet, Outstanding, ShownTerm};
        let a_term = || ShownTerm::NotWritten(NotWritten::APretype);
        let left = NotYet::of_our_tactics(
            Outstanding::WhatASearchLeftUnsearched,
            "so many were left; so many were not tested"
                .to_string()
                .into(),
        );
        let what = Box::new(NoOccurrence {
            tactic: NamedItem::as_code_spells_it("rw"),
            rewrites: Rewritten::TheTypeOfAHypothesis,
            side: Endpoint::Left,
            endpoint: a_term(),
            whole: a_term(),
            the_whole_shows_the_endpoint: false,
            under: vec![a_term(), a_term()],
            looked_inside: Vec::new(),
            looked_inside_in_all: 0,
            left_as_they_stand: 2,
            not_tested: 1,
            said_of_those: Some(left),
            stands_inside_a_call_of: None,
            the_other_endpoint_occurs: None,
        });
        let at = crate::tactic::At(crate::span::Span::default());
        let whole = "the hypothesis's type";
        let head = frame(
            "rw",
            "left",
            whole,
            "`subst (λ x. …) e h`",
            "",
            "",
            " [so many were left; so many were not tested]",
        );
        assert_eq!(
            at.found(Finding::NoOccurrenceOfTheEndpoint { what })
                .message
                .finding(),
            format!(
                "{head}(a pretype)` in {whole} `(a pretype)` under the hypothesis `(a pretype) ∧ (a pretype)`"
            )
        );
    }
    // (No text is known to draw an argument whose type is not known: a value made by hand.)
    {
        use crate::elab::forms::rw::{
            Finding, LeftOpen, NotSettled, Rewritten, SoughtAsASideCondition,
        };
        use crate::matter::NamedItem;
        let bound = crate::elab::forms::simp::BoundMet::Depth { most: 7 };
        let what = Box::new(NotSettled {
            tactic: NamedItem::as_code_spells_it("rw⁻¹"),
            rewrites: Rewritten::TheTypeOfAHypothesis,
            argument: LeftOpen {
                nth: 2,
                among: 3,
                named: None,
            },
            of_type: None,
            sought: SoughtAsASideCondition::InVain {
                cut_short_by: Some(bound),
            },
            a_listed_term_could_fill_it: false,
        });
        let at = crate::tactic::At(crate::span::Span::default());
        assert_eq!(
            at.found(Finding::ArgumentIsNotSettled { what })
                .message
                .finding(),
            "`rw⁻¹`: neither the hypothesis's type nor the list settles argument 2 of the 3 that this equation leaves open (implicit ones counted), of type ``, and no proof of it was found among the hypotheses and the list (the search stopped 7 rules deep, with rules still to try); write it"
        );
    }
    for ((text, ..), (_, advised)) in rows.iter().zip(&said) {
        let e = first_error(text).expect("refused");
        let advice = e.message.advice().map(crate::message::antt_syntax::parts);
        assert_eq!(advice.as_deref(), *advised, "{text}");
    }
}

/// What a call is to rewrite is a pretype, a finding that `rw`, `rw⁻¹` and `simp` share: the place, the whole matter, and the sentence whole. With each of the two
/// clauses on the type of lines, and with none; of the goal, and of the type of a term in hand.
#[test]
fn what_is_to_be_rewritten_is_a_pretype() {
    use super::matter_decl::{bare, hold, hold_words};
    use serde_json::{Value, json};
    let by = |tactic: &str, rewrites: &str, whole: &str, only_lines: Value| {
        json!({ "code": "tactic-rewrites-into-a-pretype", "class": "call-ill-formed", "tactic": bare(tactic), "found": {
            "tactic": bare(tactic), "rewrites": { "form": rewrites }, "whole": whole, "only_lines": only_lines,
        } })
    };
    let rows: Vec<(&str, &str, Value, &str)> = vec![
        // (a function out of `𝔽`: no clause)
        (
            "t : (n m : ℕ) (e : n ≡ m) → ℕ\nt n m e = let q : (φ : 𝔽) → ℕ = rw e (λ φ. m) in n",
            "rw e (λ φ. m)",
            by("rw", "the-goal", "𝔽 → ℕ", Value::Null),
            "`rw` rewrites by a coercion, which needs the goal to be a type in some `Type ℓ`; the goal `𝔽 → ℕ` is a pretype",
        ),
        (
            "t : (n m : ℕ) (e : n ≡ m) → ℕ\nt n m e = let q : (φ : 𝔽) → ℕ = rw⁻¹ e (λ φ. m) in n",
            "rw⁻¹ e (λ φ. m)",
            by("rw⁻¹", "the-goal", "𝔽 → ℕ", Value::Null),
            "`rw⁻¹` rewrites by a coercion, which needs the goal to be a type in some `Type ℓ`; the goal `𝔽 → ℕ` is a pretype",
        ),
        (
            "t : (n m : ℕ) (e : n ≡ m) → ℕ\nt n m e = let q : (φ : 𝔽) → ℕ = simp e (λ φ. m) in n",
            "simp e (λ φ. m)",
            by("simp", "the-goal", "𝔽 → ℕ", Value::Null),
            "`simp` rewrites by a coercion, which needs the goal to be a type in some `Type ℓ`; the goal `𝔽 → ℕ` is a pretype",
        ),
        // (functions from `𝕀` alone; into a subtype with no faces)
        (
            "t : (n m : ℕ) (e : n ≡ m) → ℕ\nt n m e = let q : (i : 𝕀) → ℕ = rw e (λ i. m) in n",
            "rw e (λ i. m)",
            by("rw", "the-goal", "𝕀 → ℕ", json!({ "form": "lines" })),
            "`rw` rewrites by a coercion, which needs the goal to be a type in some `Type ℓ`; the goal `𝕀 → ℕ` is a pretype; `(i : 𝕀) → A` is a pretype: the type of lines is the extension type with no faces, `(i : 𝕀) → A [ ]`, with the same `λ i. t` and `p i` (several dimensions share one binder, `(i j : 𝕀) → A [ ]`; an `A` made with `→`, `×` or an operator goes in parentheses)",
        ),
        (
            "t : (n m : ℕ) (e : n ≡ m) → ℕ\nt n m e = let q : (i : 𝕀) → (ℕ [ ]) = rw e (λ i. m) in n",
            "rw e (λ i. m)",
            by(
                "rw",
                "the-goal",
                "𝕀 → (ℕ [ ])",
                json!({ "form": "lines-into-a-subtype-with-no-faces" }),
            ),
            "`rw` rewrites by a coercion, which needs the goal to be a type in some `Type ℓ`; the goal `𝕀 → (ℕ [ ])` is a pretype; the `[ ]` in that type makes a subtype with no faces of what stands just before it, and a function from `𝕀` into that is a pretype; the type of lines is the extension type with no faces, `(i : 𝕀) → A [ ]`: name the binder, and let the `[ ]` follow the whole of `A` (a function type in parentheses: `(i : 𝕀) → (B → C) [ ]`)",
        ),
        // (the type of a term in hand)
        (
            "t : (n m : ℕ) (e : n ≡ m) (h : (φ : 𝔽) → ℕ) → ℕ\nt n m e h = let q = rw e at h in n",
            "rw e at h",
            by("rw", "the-type-of-a-hypothesis", "𝔽 → ℕ", Value::Null),
            "`rw` rewrites by a coercion, which needs the hypothesis's type to be a type in some `Type ℓ`; the hypothesis's type `𝔽 → ℕ` is a pretype",
        ),
    ];
    let texts: Vec<String> = (rows.iter())
        .map(|(text, ..)| format!("{PRE}{text}\n"))
        .collect();
    let held: Vec<(&str, &str, Value)> = (texts.iter().zip(&rows))
        .map(|(text, (_, at, matter, _))| (text.as_str(), *at, matter.clone()))
        .collect();
    let said: Vec<&str> = rows.iter().map(|(.., said)| *said).collect();
    hold_words(&held, &said);
    hold(&held);
}

/// What a call is to rewrite, or a part of its equation's path, is not determined yet: the place, the whole matter, and the whole message with its advice, which is that of the elaborator's own
/// refusal.
#[test]
fn what_a_call_goes_by_is_not_determined() {
    use super::matter_decl::{bare, first_error, hold};
    use serde_json::{Value, json};
    const MORE: &str = "abbrev dep : {B : 𝕀 → Type 0} (b : (i : 𝕀) → B i) → (i : 𝕀) → B i [ i = 0 ↦ b 0 | i = 1 ↦ b 1 ]\ndep b = λ i. b i\n\nany : {A : Type 0} → A → ℕ\nany x = zero\n\n";
    const NO_GOAL: &str = " (`rw L at h` needs no goal: it rewrites the type of a term `h` that you already have, each equation's left side to its right";
    const CHAIN: &str = "; and if this call is a step of a chain, `p ∙ q`, beside another such call, nothing states the point between the two: one call with both equations in its list, `";
    let by = |code: &str, tactic: &str, rewrites: &str, (field, value): (&str, Value)| {
        json!({ "code": code, "class": "not-determined-yet", "tactic": bare(tactic), "found": {
            "tactic": bare(tactic), "rewrites": { "form": rewrites }, field: value, "refusal": { "kind": "CannotInfer", "matter": "…" },
        } })
    };
    let whole = |tactic: &str, rewrites: &str, an_end_is_open: bool| {
        let code = "rw-what-it-rewrites-is-not-determined";
        let open = ("an_end_is_open", json!(an_end_is_open));
        by(code, tactic, rewrites, open)
    };
    let path = |tactic: &str, rewrites: &str, part: &str| {
        let part = ("part", json!({ "form": part }));
        by("rw-path-is-not-determined", tactic, rewrites, part)
    };
    let rows: Vec<(&str, &str, Value, String)> = vec![
        // the goal: by either tactic; with an argument that is not written
        (
            "t : (n : ℕ) → ℕ\nt n = any (rw (+-zero n) n)",
            "rw (+-zero n) n",
            whole("rw", "the-goal", false),
            format!("`rw`: the goal is not yet determined — it mentions ?0 (the implicit argument {{A}} of `any`). `rw` needs the goal fully determined before it searches the goal{NO_GOAL}); give that argument as `any {{A = …}}`"),
        ),
        (
            "t : (n : ℕ) → ℕ\nt n = any (rw⁻¹ (+-zero n) n)",
            "rw⁻¹ (+-zero n) n",
            whole("rw⁻¹", "the-goal", false),
            format!("`rw⁻¹`: the goal is not yet determined — it mentions ?0 (the implicit argument {{A}} of `any`). `rw⁻¹` needs the goal fully determined before it searches the goal{NO_GOAL}); give that argument as `any {{A = …}}`"),
        ),
        (
            "t : (n : ℕ) → ℕ\nt n = any (rw +-zero n)",
            "rw +-zero n",
            whole("rw", "the-goal", false),
            format!("`rw`: the goal is not yet determined — it mentions ?0 (the implicit argument {{A}} of `any`). `rw` needs the goal fully determined before it searches the goal{NO_GOAL}); give that argument as `any {{A = …}}`"),
        ),
        // an end of the goal is open
        (
            "t : (f : ℕ → ℕ) (k : ℕ) → ℕ\nt f k = let x : f (k + zero) ≡ _ = rw (+-zero k) refl in zero",
            "rw (+-zero k) refl",
            whole("rw", "the-goal", true),
            format!("`rw`: the goal is not yet determined — it mentions ?2 (`_`). `rw` needs the goal fully determined before it searches the goal{NO_GOAL}{CHAIN}rw (e₁, e₂) t`, needs none); replace that `_` with the term it stands for"),
        ),
        (
            "t : (f : ℕ → ℕ) (k : ℕ) → ℕ\nt f k = let x : f k ≡ _ = rw⁻¹ +-zero refl in zero",
            "rw⁻¹ +-zero refl",
            whole("rw⁻¹", "the-goal", true),
            format!("`rw⁻¹`: the goal is not yet determined — it mentions ?2 (`_`). `rw⁻¹` needs the goal fully determined before it searches the goal{NO_GOAL}{CHAIN}rw⁻¹ (e₁, e₂) t`, needs none); replace that `_` with the term it stands for"),
        ),
        // the type of a term in hand: nothing is said of a chain
        (
            "t : ℕ\nt = any (rw (+-zero zero) at refl)",
            "rw (+-zero zero) at refl",
            whole("rw", "the-type-of-a-hypothesis", true),
            "`rw`: the hypothesis's type is not yet determined — it mentions ?2 (the implicit argument {a} of `refl`). `rw` needs the hypothesis's type fully determined before it searches the hypothesis's type; give that argument as `refl {a = …}` ({A} beside it is not determined yet either, and may need the same)".into(),
        ),
        // the path's type; its endpoint
        (
            "t : (n : ℕ) → n ≡ n\nt n = rw (dep _) refl",
            "dep _",
            path("rw", "the-goal", "type"),
            "`rw`: the path's type is not yet determined — it mentions ?2 (the implicit argument {B} of `dep`). `rw` needs the path's type fully determined before it searches the goal; give that argument as `dep {B = …}`".into(),
        ),
        (
            "t : (n : ℕ) (h : n ≡ n) → ℕ\nt n h = any (rw (dep _) at h)",
            "dep _",
            path("rw", "the-type-of-a-hypothesis", "type"),
            "`rw`: the path's type is not yet determined — it mentions ?3 (the implicit argument {B} of `dep`). `rw` needs the path's type fully determined before it searches the hypothesis's type; give that argument as `dep {B = …}`".into(),
        ),
        (
            "t : (n : ℕ) (f : (k : ℕ) → k ≡ n) → n ≡ n\nt n f = let e : _ ≡ n = f _ in rw e refl",
            "e",
            path("rw", "the-goal", "endpoint"),
            "`rw`: the path's endpoint is not yet determined — it mentions ?5 (`_`). `rw` needs the path's endpoint fully determined before it searches the goal; replace that `_` with the term it stands for".into(),
        ),
        (
            "t : (n : ℕ) (f : (k : ℕ) → n ≡ k) → n ≡ n\nt n f = let e : n ≡ _ = f _ in rw⁻¹ e refl",
            "e",
            path("rw⁻¹", "the-goal", "endpoint"),
            "`rw⁻¹`: the path's endpoint is not yet determined — it mentions ?6 (`_`). `rw⁻¹` needs the path's endpoint fully determined before it searches the goal; replace that `_` with the term it stands for".into(),
        ),
        (
            "t : (n : ℕ) (f : (k : ℕ) → k ≡ n) (h : n ≡ n) → ℕ\nt n f h = let e : _ ≡ n = f _ in any (rw e at h)",
            "e",
            path("rw", "the-type-of-a-hypothesis", "endpoint"),
            "`rw`: the path's endpoint is not yet determined — it mentions ?5 (`_`). `rw` needs the path's endpoint fully determined before it searches the hypothesis's type; replace that `_` with the term it stands for".into(),
        ),
    ];
    let texts: Vec<String> = (rows.iter())
        .map(|(text, ..)| format!("{PRE}\n{MORE}{text}\n"))
        .collect();
    let held: Vec<(&str, &str, Value)> = (texts.iter().zip(&rows))
        .map(|(text, (_, at, matter, _))| (text.as_str(), *at, matter.clone()))
        .collect();
    hold(&held);
    for (text, (.., said)) in texts.iter().zip(&rows) {
        let e = first_error(text).expect("refused");
        let told = super::matter_decl::past_what_to_write(super::without_the_place(&e.message));
        assert_eq!(super::renumbered(&told), super::renumbered(said), "{text}");
    }
}

/// The refusals of an equation, and of what `cap` is given, for its type: the place; the whole matter; how many places the error names besides, and whether it is about an unknown, for which the
/// call can wait; and the whole message. (A place in a message is a line and a column of `PRE`, `MORE` and the row's text.)
#[test]
fn an_equation_or_a_capped_term_is_refused_for_its_type() {
    use super::matter_decl::{first_error, hold};
    const MORE: &str = "data List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\nabbrev nilOf : {A : Type 0} → List A\nnilOf = nil\n\nabbrev half : {A : Type 0} (a : A) → (i : 𝕀) → A [ i = 0 ↦ a ]\nhalf a = λ i. a\n\ndata S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\nabbrev app : {A : Type 0} (f : A → ℕ) (g : ℕ → A) → ℕ\napp f g = f (g zero)\n\n";
    let rows = [
        // no path: a data type, with no unknown and with one; a cube; the identity family; something else
        (
            "t : (n : ℕ) → n ≡ n\nt n = rw (nilOf {A = ℕ}) refl",
            "nilOf {A = ℕ}",
            r#"{"class":"entry-unusable","code":"rw-equation-is-no-path","found":{"it_is":{"form":"a-data-type"},"its_type":"List ℕ","tactic":{"spelled":"rw"},"whose":[]},"tactic":{"spelled":"rw"}}"#,
            (0, false),
            "`rw` needs a homogeneous path `e : a ≡ b` for an equation; this has type `List ℕ`, a data type, not a path type",
        ),
        (
            "t : (n : ℕ) → n ≡ n\nt n = rw nilOf refl",
            "nilOf",
            r#"{"class":"entry-unusable","code":"rw-equation-is-no-path","found":{"it_is":{"form":"a-data-type"},"its_type":"List (?2 n)","tactic":{"spelled":"rw"},"whose":[{"decided":[],"form":"what-is-shown","shown":[{"at":"nilOf","form":"introduced","shown_as":"?2","stands_for":{"a_part":false,"of":{"binder":{"spelled":"A"},"form":"implicit","head":{"spelled":"nilOf"}}}}]}]},"tactic":{"spelled":"rw"}}"#,
            (1, false),
            "`rw` needs a homogeneous path `e : a ≡ b` for an equation; this has type `List (?2 n)`, a data type, not a path type — here `?2` is the implicit argument {A} of `nilOf` (introduced at 46:10)",
        ),
        (
            "t : (n : ℕ) (s : (i j : 𝕀) → ℕ [ i = 0 ↦ n | i = 1 ↦ n ]) → n ≡ n\nt n s = rw⁻¹ s refl",
            "s",
            r#"{"class":"entry-unusable","code":"rw-equation-is-no-path","found":{"it_is":{"dimensions":2,"form":"a-cube"},"its_type":"(i j : 𝕀) → ℕ [ i = 0 ↦ n | i = 1 ↦ n ]","tactic":{"spelled":"rw⁻¹"},"whose":[]},"tactic":{"spelled":"rw⁻¹"}}"#,
            (0, false),
            "`rw⁻¹` needs a homogeneous path `e : a ≡ b` for an equation, and its type ends in a 2-dimensional cube: rewrite along one dimension at a time, with `coe`/`com` by hand; the type is `(i j : 𝕀) → ℕ [ i = 0 ↦ n | i = 1 ↦ n ]`",
        ),
        (
            "t : (n : ℕ) (e : Id {0} ℕ n n) → n ≡ n\nt n e = rw e refl",
            "e",
            r#"{"class":"entry-unusable","code":"rw-equation-is-no-path","found":{"it_is":{"form":"the-identity-family"},"its_type":"Id ℕ n n","tactic":{"spelled":"rw"},"whose":[]},"tactic":{"spelled":"rw"}}"#,
            (0, false),
            "`rw` needs a homogeneous path `e : a ≡ b` for an equation, and its type ends in the identity family `Prim.Id`, not in a cubical path: `rw` along `Id` is not supported, so go through its path form; the type is `Id ℕ n n`",
        ),
        (
            "t : (l : 𝕀 → ℕ) (n : ℕ) → n ≡ n\nt l n = rw l refl",
            "l",
            r#"{"class":"entry-unusable","code":"rw-equation-is-no-path","found":{"it_is":{"form":"something-else"},"its_type":"𝕀 → ℕ","tactic":{"spelled":"rw"},"whose":[]},"tactic":{"spelled":"rw"}}"#,
            (0, false),
            "`rw` needs a homogeneous path `e : a ≡ b` for an equation; this has type `𝕀 → ℕ`, not a path type",
        ),
        // a function is shown as it is stated
        (
            "t : (l : (m : ℕ) → m ≡ m → List ℕ) (n : ℕ) → n ≡ n\nt l n = rw l refl",
            "l",
            r#"{"class":"entry-unusable","code":"rw-equation-is-no-path","found":{"it_is":{"form":"a-function-type"},"its_type":"(m : ℕ) → m ≡ m → List ℕ","tactic":{"spelled":"rw"},"whose":[]},"tactic":{"spelled":"rw"}}"#,
            (0, false),
            "`rw` needs a homogeneous path `e : a ≡ b` for an equation; this has type `(m : ℕ) → m ≡ m → List ℕ`, which ends in no path type",
        ),
        (
            "t : (l : (m : ℕ) → 𝕀 → m ≡ m) (n : ℕ) → n ≡ n\nt l n = rw l refl",
            "l",
            r#"{"class":"entry-unusable","code":"rw-equation-is-no-path","found":{"it_is":{"form":"something-else"},"its_type":"(m : ℕ) → 𝕀 → m ≡ m","tactic":{"spelled":"rw"},"whose":[]},"tactic":{"spelled":"rw"}}"#,
            (0, false),
            "`rw` needs a homogeneous path `e : a ≡ b` for an equation; this has type `(m : ℕ) → 𝕀 → m ≡ m`, not a path type",
        ),
        (
            "t : (l : (m : ℕ) → Id ℕ m m) (n : ℕ) → n ≡ n\nt l n = rw l refl",
            "l",
            r#"{"class":"entry-unusable","code":"rw-equation-is-no-path","found":{"it_is":{"form":"the-identity-family"},"its_type":"(m : ℕ) → Id ℕ m m","tactic":{"spelled":"rw"},"whose":[]},"tactic":{"spelled":"rw"}}"#,
            (0, false),
            "`rw` needs a homogeneous path `e : a ≡ b` for an equation, and its type ends in the identity family `Prim.Id`, not in a cubical path: `rw` along `Id` is not supported, so go through its path form; the type is `(m : ℕ) → Id ℕ m m`",
        ),
        // one end only
        (
            "t : (n : ℕ) → n ≡ n\nt n = rw (half n) refl",
            "half n",
            r#"{"class":"entry-unusable","code":"rw-equation-shows-not-both-ends","found":{"its_type":"(i : 𝕀) → ℕ [ i = 0 ↦ n ]","tactic":{"spelled":"rw"},"whose":[]},"tactic":{"spelled":"rw"}}"#,
            (0, false),
            "`rw` needs a path with both endpoints, `a ≡ b`; this has type `(i : 𝕀) → ℕ [ i = 0 ↦ n ]`, whose boundary does not give both endpoints",
        ),
        (
            "t : (n : ℕ) → n ≡ n\nt n = rw⁻¹ (half _) refl",
            "half _",
            r#"{"class":"entry-unusable","code":"rw-equation-shows-not-both-ends","found":{"its_type":"(i : 𝕀) → ?2 n [ i = 0 ↦ ?3 n ]","tactic":{"spelled":"rw⁻¹"},"whose":[{"decided":[],"form":"what-is-shown","shown":[{"at":"half _","form":"introduced","shown_as":"?2","stands_for":{"a_part":false,"of":{"binder":{"spelled":"A"},"form":"implicit","head":{"spelled":"half"}}}},{"at":"_","form":"blank","shown_as":"?3"}]}]},"tactic":{"spelled":"rw⁻¹"}}"#,
            (2, false),
            "`rw⁻¹` needs a path with both endpoints, `a ≡ b`; this has type `(i : 𝕀) → ?2 n [ i = 0 ↦ ?3 n ]`, whose boundary does not give both endpoints — here `?2` is the implicit argument {A} of `half` (introduced at 46:13), `?3` is the `_` written at 46:18",
        ),
        // over a line that varies
        (
            "t : (F : S¹ → Type 0) (a : F base) (q : (i : 𝕀) → F (loop i) [ i = 0 ↦ a | i = 1 ↦ a ]) (n : ℕ) → n ≡ n\nt F a q n = rw q refl",
            "q",
            r#"{"class":"entry-unusable","code":"rw-equation-lies-over-a-line-that-varies","found":{"its_type":"(i : 𝕀) → F (loop i) [ i = 0 ↦ a | i = 1 ↦ a ]","tactic":{"spelled":"rw"},"whose":[]},"tactic":{"spelled":"rw"}}"#,
            (0, false),
            "`rw` needs a homogeneous path `a ≡ b` (both endpoints in one type), and this path lies over a line of types that varies: transport with `coe`/`com` and a line of types you write yourself; its type is `(i : 𝕀) → F (loop i) [ i = 0 ↦ a | i = 1 ↦ a ]`",
        ),
        (
            "t : (F : S¹ → Type 0) (a : ℕ → F base) (q : (x : ℕ) → (i : 𝕀) → F (loop i) [ i = 0 ↦ a x | i = 1 ↦ a x ]) (n : ℕ) → n ≡ n\nt F a q n = rw (q _) refl",
            "q _",
            r#"{"class":"entry-unusable","code":"rw-equation-lies-over-a-line-that-varies","found":{"its_type":"(i : 𝕀) → F (loop i) [ i = 0 ↦ a (?2 F a q n) | i = 1 ↦ a (?2 F a q n) ]","tactic":{"spelled":"rw"},"whose":[{"decided":[],"form":"what-is-shown","shown":[{"at":"_","form":"blank","shown_as":"?2"}]}]},"tactic":{"spelled":"rw"}}"#,
            (1, false),
            "`rw` needs a homogeneous path `a ≡ b` (both endpoints in one type), and this path lies over a line of types that varies: transport with `coe`/`com` and a line of types you write yourself; its type is `(i : 𝕀) → F (loop i) [ i = 0 ↦ a (?2 F a q n) | i = 1 ↦ a (?2 F a q n) ]` — here `?2` is the `_` written at 46:19",
        ),
        // the equation's type is an unknown
        (
            "axiom any : {A : Type 0} → A\n\nt : (n : ℕ) → n ≡ n\nt n = rw (let e = any in e) refl",
            "let e = any in e",
            r#"{"class":"not-determined-yet","code":"rw-equation-has-an-unknown-type","found":{"its_type":{"decided_by":{"not_yet_data":"what-decides-a-metavariable"},"waits_for":null,"which":{"introduced_at":"any","shown_as":"?1","stands_for":{"a_part":false,"of":{"binder":{"spelled":"A"},"form":"implicit","head":{"spelled":"any"}}}}},"tactic":{"spelled":"rw"}},"tactic":{"spelled":"rw"}}"#,
            (1, true),
            "`rw`: the type of this path is not yet determined — it depends on ?1 (the implicit argument {A} of `any`); give it as `any {A = …}`, or name the path with a typed `let`",
        ),
        (
            "axiom any : {A : Type 0} → A\n\nt : (n : ℕ) → n ≡ n\nt n = rw⁻¹ (let e = any in e) refl",
            "let e = any in e",
            r#"{"class":"not-determined-yet","code":"rw-equation-has-an-unknown-type","found":{"its_type":{"decided_by":{"not_yet_data":"what-decides-a-metavariable"},"waits_for":null,"which":{"introduced_at":"any","shown_as":"?1","stands_for":{"a_part":false,"of":{"binder":{"spelled":"A"},"form":"implicit","head":{"spelled":"any"}}}}},"tactic":{"spelled":"rw⁻¹"}},"tactic":{"spelled":"rw⁻¹"}}"#,
            (1, true),
            "`rw⁻¹`: the type of this path is not yet determined — it depends on ?1 (the implicit argument {A} of `any`); give it as `any {A = …}`, or name the path with a typed `let`",
        ),
        (
            "t : (n : ℕ) (f : (A : Type 0) → A) → n ≡ n\nt n f = rw (f _) refl",
            "f _",
            r#"{"class":"not-determined-yet","code":"rw-equation-has-an-unknown-type","found":{"its_type":{"decided_by":{"not_yet_data":"what-decides-a-metavariable"},"waits_for":null,"which":{"introduced_at":"_","shown_as":"?2","stands_for":{"a_part":false,"of":{"form":"blank"}}}},"tactic":{"spelled":"rw"}},"tactic":{"spelled":"rw"}}"#,
            (1, true),
            "`rw`: the type of this path is not yet determined — it depends on ?2 (`_`); replace that `_` with the term it stands for, or name the path with a typed `let`",
        ),
        // `cap`
        (
            "t : (n : ℕ) → ℕ\nt n = cap n",
            "cap n",
            r#"{"class":"call-ill-formed","code":"cap-of-what-is-of-no-composite-type","found":{"its_type":"ℕ"},"tactic":{"spelled":"cap"}}"#,
            (0, false),
            "`cap` takes the cap of an element of a composite type, `hcom r s A [ φ ↦ z. B ]`, but this has type `ℕ` (where the context makes `r` equal to `s` such a type IS `A`, and where it makes a face hold it is that face's `B` at `s`: no `cap` is written there)",
        ),
        (
            "t : (n : ℕ) (f : (A : Type 0) → A) → ℕ\nt n f = cap (f _)",
            "cap (f _)",
            r#"{"class":"not-determined-yet","code":"cap-of-what-has-an-unknown-type","found":{"its_type":{"decided_by":{"not_yet_data":"what-decides-a-metavariable"},"waits_for":null,"which":{"introduced_at":"_","shown_as":"?0","stands_for":{"a_part":false,"of":{"form":"blank"}}}}},"tactic":{"spelled":"cap"}}"#,
            (1, true),
            "`cap` takes the cap of an element of a composite type, but this has a type not yet determined here — it depends on ?0 (`_`); replace that `_` with the term it stands for, or give the element a type (annotate its binder, or bind it with a typed `let`)",
        ),
    ];
    let texts: Vec<String> = (rows.iter())
        .map(|(text, ..)| format!("{PRE}\n{MORE}{text}\n"))
        .collect();
    let held: Vec<(&str, &str, serde_json::Value)> = (texts.iter().zip(&rows))
        .map(|(text, (_, at, matter, ..))| {
            let matter = serde_json::from_str(matter).expect("JSON");
            (text.as_str(), *at, matter)
        })
        .collect();
    hold(&held);
    for (text, (.., besides, said)) in texts.iter().zip(&rows) {
        let e = first_error(text).expect("refused");
        let names = (e.related.len(), e.undetermined().is_some());
        assert_eq!(
            (
                names,
                super::renumbered(&super::matter_decl::past_what_to_write(
                    super::without_the_place(&e.message)
                ))
            ),
            (*besides, super::renumbered(said)),
            "{text}"
        );
    }
}

/// The refusals that quote the kernel, what `cc` needs determined, and what cannot be abstracted: the place, the whole matter, and the whole message, unchanged.
#[test]
fn a_refusal_that_quotes_the_kernel_is_data() {
    use super::matter_decl::{first_error, hold};
    const MORE: &str = "abbrev any : {A : Type 0} → ℕ → A → A\nany n a = a\n\nabbrev T : ℕ → Type 0\nT zero = ℕ → ℕ\nT (suc _) = ℕ\n\n";
    let rows = [
        (
            "t : (F : ℕ → Type 0) (Q : (m : ℕ) → F m → Type 0) (n : ℕ) (e : n + zero ≡ n) (v : F (n + zero)) → Q (n + zero) v\nt F Q n e v = rw e ?",
            "rw e ?",
            r#"{"class":"kernel-refused-what-was-built","code":"rw-motive-is-ill-typed","found":{"motive":{"gave_up":false,"left_unsearched":null,"occurrences":1,"refusal":{"sentence":{"not_yet_data":"sentence-of-the-kernel"},"whose":[]},"rewrites":{"form":"the-goal"},"shown":"Q x v","tactic":{"spelled":"rw"},"under":[],"variable":{"spelled":"x"},"where_they_stand":{"not_yet_data":"where-occurrences-stand"}}},"tactic":{"spelled":"rw"}}"#,
            "`rw`: the motive that it builds is not a well-typed family: beneath `x`, `v` has type `F (n + 0)` but is expected to have type `F x`. If a hypothesis in the context has a type mentioning the rewritten term, move it into the goal through a typed `let` (`let r : (v : …) → … = rw e q in r v`); if a face of a square in the goal is a path out of the rewritten endpoint, transport with `coe`/`com` and a written line instead; otherwise write the motive yourself with `subst`. The motive, with its variable `x` in place of the 1 occurrence [(1) the goal › argument 1 of `Q`]: `Q x v`",
        ),
        (
            "t : (F : ℕ → Type 0) (Q : (m : ℕ) → F m → Type 0) (n : ℕ) (e : n + zero ≡ n) (v : F (n + zero)) (h : Q (n + zero) v) → ℕ\nt F Q n e v h = let r = rw e at h in zero",
            "rw e at h",
            r#"{"class":"kernel-refused-what-was-built","code":"rw-motive-is-ill-typed","found":{"motive":{"gave_up":false,"left_unsearched":null,"occurrences":1,"refusal":{"sentence":{"not_yet_data":"sentence-of-the-kernel"},"whose":[]},"rewrites":{"form":"the-type-of-a-hypothesis"},"shown":"Q x v","tactic":{"spelled":"rw"},"under":[],"variable":{"spelled":"x"},"where_they_stand":{"not_yet_data":"where-occurrences-stand"}}},"tactic":{"spelled":"rw"}}"#,
            "`rw`: the motive that it builds is not a well-typed family: beneath `x`, `v` has type `F (n + 0)` but is expected to have type `F x`. If a face of a square in the hypothesis's type is a path out of the rewritten endpoint, transport with `coe`/`com` and a written line instead; otherwise write the motive yourself with `subst`. The motive, with its variable `x` in place of the 1 occurrence [(1) the hypothesis's type › argument 1 of `Q`]: `Q x v`",
        ),
        (
            "t : (F : ℕ → Type 0) (Q : (m : ℕ) → F m → Type 0) (n : ℕ) (e : n + zero ≡ n) (v : F (n + zero)) (i : 𝕀) → (Q (n + zero) v → ℕ) → ℕ [ i = 0 ↦ zero ]\nt F Q n e v i g = hcom 0 1 zero [ i = 0 ↦ _. any (g (rw e ?)) zero ]",
            "rw e ?",
            r#"{"class":"kernel-refused-what-was-built","code":"rw-motive-is-ill-typed","found":{"motive":{"gave_up":false,"left_unsearched":null,"occurrences":1,"refusal":{"sentence":{"not_yet_data":"sentence-of-the-kernel"},"whose":[]},"rewrites":{"form":"the-goal"},"shown":"Q x' v","tactic":{"spelled":"rw"},"under":["i = 0"],"variable":{"spelled":"x'"},"where_they_stand":{"not_yet_data":"where-occurrences-stand"}}},"tactic":{"spelled":"rw"}}"#,
            "`rw`: the motive that it builds is not a well-typed family: beneath `x'`, `v` has type `F (n + 0)` but is expected to have type `F x'`. If a hypothesis in the context has a type mentioning the rewritten term, move it into the goal through a typed `let` (`let r : (v : …) → … = rw e q in r v`); if a face of a square in the goal is a path out of the rewritten endpoint, transport with `coe`/`com` and a written line instead; otherwise write the motive yourself with `subst`. The motive, with its variable `x'` in place of the 1 occurrence [(1) the goal › argument 1 of `Q`] under the hypothesis `i = 0`: `Q x' v`",
        ),
        (
            "t : (F : ℕ → Type 0) (Q : (m : ℕ) → F m → Type 0) (n : ℕ) (e : n + zero ≡ n) (v : F (n + zero)) → Q (n + zero) v\nt F Q n e v = simp (e) ?",
            "simp (e) ?",
            r#"{"class":"kernel-refused-what-was-built","code":"simp-applies-only-where-the-kernel-refuses","found":{"could_apply":[{"brought_by":null,"item":null,"written":"e"}],"line":{"beneath":{"a_dimension":true,"name":{"spelled":"i"}},"shown":"Q (e i) v"},"refusal":{"sentence":{"not_yet_data":"sentence-of-the-kernel"},"whose":[]},"rewrites":{"form":"the-goal"}},"tactic":{"spelled":"simp"}}"#,
            "`simp` could apply `e` in the goal only where the kernel refuses what is rewritten (as it does where the type of something beside the place depends on the place): beneath `(i : 𝕀)`, `v` has type `F (n + 0)` but is expected to have type `F (e i)`. The line of types that the kernel refused, beneath `(i : 𝕀)`: `Q (e i) v`",
        ),
        (
            "t : (F : ℕ → Type 0) (Q : (m : ℕ) → F m → Type 0) (n : ℕ) (e : n + zero ≡ n) (v : F (n + zero)) (h : Q (n + zero) v) → ℕ\nt F Q n e v h = let r = simp (+-zero, e) at h in zero",
            "simp (+-zero, e) at h",
            r#"{"class":"kernel-refused-what-was-built","code":"simp-applies-only-where-the-kernel-refuses","found":{"could_apply":[{"brought_by":null,"item":{"module":"scratch.T","spelled":"+-zero","whole":"scratch.T.+-zero"},"written":"+-zero"}],"line":{"beneath":{"a_dimension":true,"name":{"spelled":"i"}},"shown":"Q (+-zero n i) v"},"refusal":{"sentence":{"not_yet_data":"sentence-of-the-kernel"},"whose":[]},"rewrites":{"form":"the-type-of-a-hypothesis"}},"tactic":{"spelled":"simp"}}"#,
            "`simp` could apply `+-zero` in the hypothesis's type only where the kernel refuses what is rewritten (as it does where the type of something beside the place depends on the place): beneath `(i : 𝕀)`, `v` has type `F (n + 0)` but is expected to have type `F (+-zero n i)`. The line of types that the kernel refused, beneath `(i : 𝕀)`: `Q (+-zero n i) v`",
        ),
        (
            "t : (u : (n : ℕ) → T n) (f : ℕ → ℕ) (m n : ℕ) → suc m ≡ suc n → f (u (suc m)) ≡ f (u (suc n))\nt u f m n p = cc",
            "cc",
            r#"{"class":"kernel-refused-what-was-built","code":"cc-proof-is-ill-typed","found":{"refusal":{"sentence":{"not_yet_data":"sentence-of-the-kernel"},"whose":[]},"tried_again":{"form":"without-each"},"went_by":{"not_yet_data":"how-a-proof-of-cc-went"}},"tactic":{"spelled":"cc"}}"#,
            "`cc`: the equations join the two sides, but the proof that is read off is not well typed: beneath `(i : 𝕀)`, `u (p i)` has type `T (p i)` but is expected to have type `ℕ`. The closure goes by how terms are built and by the types that the way down to them tells, and a step may still rewrite what a type beside it depends on. `cc` tried again without each of the proof's equations in turn. Leave out what is not needed, or prove the goal by `rw` or by hand. The proof went by 1 step(s): p",
        ),
        (
            "t : (n : ℕ) → ℕ\nt n = let x = any zero cc in n",
            "cc",
            r#"{"class":"not-determined-yet","code":"cc-not-determined","found":{"refusal":{"kind":"CannotInfer","matter":"…"},"what":{"form":"the-goal"}},"tactic":{"spelled":"cc"}}"#,
            "`cc`: the goal is not yet determined — it mentions ?0 (the implicit argument {A} of `any`). `cc` needs the goal fully determined; give that argument as `any {A = …}`",
        ),
        (
            "t : (n : ℕ) (e : (k : ℕ) → n ≡ n) → n ≡ n\nt n e = cc (e _)",
            "e _",
            r#"{"class":"not-determined-yet","code":"cc-not-determined","found":{"refusal":{"kind":"CannotInfer","matter":"…"},"what":{"form":"an-entry"}},"tactic":{"spelled":"cc"}}"#,
            "`cc`: this entry is not yet determined — it mentions ?4 (`_`). `cc` needs this entry fully determined; replace that `_` with the term it stands for",
        ),
        (
            "t : (n : ℕ) (g h : ℕ → ℕ) (e : (k : ℕ) → g k ≡ h k) → suc n ≡ n\nt n g h e = cc (e _)",
            "e _",
            r#"{"class":"not-determined-yet","code":"cc-not-determined","found":{"refusal":{"kind":"CannotInfer","matter":"…"},"what":{"form":"an-entry-with-no-instance"}},"tactic":{"spelled":"cc"}}"#,
            "`cc`: this entry is not yet determined — it mentions ?4 (`_`). `cc` needs this entry fully determined: what an entry leaves open is looked for in the terms of the goal and of the other equations, and none of those is an instance of a side of this entry that shows all of it; replace that `_` with the term it stands for",
        ),
        (
            "data D (A : Type 0) : ℕ → Type 0 where\n  d : A → D A zero\n\nt : (L : 𝕀 → Type 0) (g : ℕ → D (L 0) zero) (Q : D (L 1) zero → Type 0) (n : ℕ) (e : n + zero ≡ n) → Q (tcoe 0 1 (z. D (L z)) (g (n + zero)))\nt L g Q n e = simp (e) ?",
            "simp (e) ?",
            r#"{"class":"not-yet-supported","code":"tactic-occurrence-cannot-be-abstracted-yet","found":{"beneath":{"form":"tcoe"}},"tactic":{"spelled":"simp"}}"#,
            "an occurrence beneath a stuck total-space coercion cannot be abstracted yet; write the motive with `subst`",
        ),
        (
            "t : (A : Type 0) (i : 𝕀) (g : ℕ → hcom 0 1 A [ i = 0 ↦ z. A ]) (Q : A → Type 0) (n : ℕ) (e : n + zero ≡ n) → Q (cap (g (n + zero)))\nt A i g Q n e = rw e ?",
            "rw e ?",
            r#"{"class":"not-yet-supported","code":"tactic-occurrence-cannot-be-abstracted-yet","found":{"beneath":{"form":"vproj-or-cap"}},"tactic":{"spelled":"rw"}}"#,
            "an occurrence beneath a stuck `vproj` or `cap` cannot be abstracted yet; write the motive with `subst`",
        ),
    ];
    let texts: Vec<String> = (rows.iter())
        .map(|(text, ..)| format!("{PRE}\n{MORE}{text}\n"))
        .collect();
    let held: Vec<(&str, &str, serde_json::Value)> = (texts.iter().zip(&rows))
        .map(|(text, (_, at, matter, _))| {
            let matter = serde_json::from_str(matter).expect("JSON");
            (text.as_str(), *at, matter)
        })
        .collect();
    hold(&held);
    for (text, (.., said)) in texts.iter().zip(&rows) {
        let e = first_error(text).expect("refused");
        let told = super::matter_decl::past_what_to_write(super::without_the_place(&e.message));
        assert_eq!(super::renumbered(&told), super::renumbered(said), "{text}");
    }
}

/// A hypothesis whose name needs marks is named with them, and what is said of the print of a hypothesis's type is said of that type.
#[test]
fn a_hypothesis_is_named_with_its_marks_and_its_type_is_no_goal() {
    use super::matter_decl::first_error;
    const MORE: &str = "abbrev twin : ℕ → ℕ × ℕ\ntwin a = (a, a)\n\nabbrev first : ℕ × ℕ → ℕ\nfirst p = p.0\n\nany : {A : Type 0} → A → ℕ\nany x = zero\n\n";
    for (text, says) in [
        (
            "t : (a b c : ℕ) («in» : a ≡ c) → a ≡ b\nt a b c «in» = cc",
            "1 equation(s) were taken: `«in»`",
        ),
        (
            "t : (L : (k m : ℕ) → k ≡ zero → k + m ≡ m) (f : ℕ → ℕ) (k m : ℕ) («in» : (k ≡ zero) × ℕ) → f (k + m) ≡ f m\nt L f k m «in» = simp (L) refl",
            "list `«in».0`",
        ),
        (
            "t : (L : (k m : ℕ) → k ≡ zero → k + m ≡ m) (f : ℕ → ℕ) (k m : ℕ) (h : record { «in» : k ≡ zero }) → f (k + m) ≡ f m\nt L f k m h = simp (L) refl",
            "list `h.«in»`",
        ),
        (
            "t : (a : ℕ) (q : ℕ × ℕ) (e : twin a ≡ q) (h : first (twin a) ≡ a) → ℕ\nt a q e h = any (rw e at h)",
            "That type as printed shows that endpoint",
        ),
    ] {
        let text = format!("{PRE}\n{MORE}{text}\n");
        let said = first_error(&text).expect("refused").message.to_string();
        assert!(said.contains(says), "{said}");
    }
}

/// A call whose own eliminator stands on a stuck argument is shown as a call, though a projection has fired inside that argument; not if a recursion has left that eliminator, a projection of the call has fired, or the eliminator comes from a function that the call was given.
#[test]
fn a_call_is_stuck_though_something_fired_in_its_argument() {
    let text = format!(
        "{PRE}
data L : Type 0 where\n  nil : L\n  cons : ℕ → L → L

abbrev len : L → ℕ\nlen nil = zero\nlen (cons x xs) = suc (len xs)

abbrev drop : ℕ → L → L\ndrop zero xs = xs\ndrop (suc n) nil = nil\ndrop (suc n) (cons x xs) = drop n xs

abbrev last : L → ℕ\nlast nil = zero\nlast (cons x xs) = last xs

record S : Type 0 where\n  xs : L\n  n : ℕ

abbrev view : S → L × ℕ\nview c = (c.xs, c.n)

abbrev more : ℕ → S → L × ℕ\nmore a c = (cons a c.xs, c.n)

mod _ (e : (l : L) → drop (len l) l ≡ nil) (c : S) where
  by-rw : len (drop (len (view c).0) (view c).0) ≡ zero\n  by-rw = rw (e _)
  by-simp : len (drop (len (view c).0) (view c).0) ≡ zero\n  by-simp = simp e

abbrev map : (ℕ → ℕ) → L → L\nmap f nil = nil\nmap f (cons x xs) = cons (f x) (map f xs)

abbrev ends : ℕ → L → L × ℕ\nends n nil = (nil, n)\nends n (cons x xs) = (xs, n)

mod _ (g : ℕ → ℕ → ℕ) (a b : ℕ) (e : a ≡ b) (c : S) (P : L → Type 0) (Q : ℕ → Type 0) where
  after_a_blank : (t : (ℕ → ℕ) → L → L) → ((f : ℕ → ℕ) (l : L) → t f l ≡ map f l) → P (map (g b) c.xs) → P (t (g a) (view c).0)
  after_a_blank t is p = rw (is, e) p
  for_a_blank : (u : ℕ → ℕ) → ((n : ℕ) → u n ≡ n) → Q (ends b c.xs).1 → Q (u (ends a c.xs).1)\n  for_a_blank u is q = rw (is, e) q

fired : (g : ℕ → ℕ) (a b : ℕ) (c : S) (P : ℕ → ℕ → Type 0) → ((n : ℕ) → g n ≡ zero) → P (last c.xs) zero → P (last (more (g a) c).0) (g b)
fired g a b c P e p = rw e p

mod _ (F : ℕ → Type 0) (n m : ℕ) (v : F n) (c : S) (Q : ℕ → ℕ → Type 0) (e : n ≡ m) where
  abbrev pair : L → (k : ℕ) → F k → ℕ × ℕ\n  pair l k w = (elim l as (λ _. ℕ) [ nil ↦ zero | cons _ _ ↦ zero ], k)
  projected : Q m (pair (view c).0 n v).0 → Q n (pair (view c).0 n v).0\n  projected p = rw e p
  abbrev apply : (L → ℕ) → (k : ℕ) → F k → L → ℕ\n  apply h k w l = h l
  applied : Q m (len c.xs) → Q n (apply (λ l. elim l as (λ _. ℕ) [ nil ↦ zero | cons _ (_ → r) ↦ suc r ]) n v (view c).0)\n  applied p = rw e p
"
    );
    antt_terms::with_large_stack(move |stack| {
        let c = crate::session::check_file(&text, stack);
        let refused = (c.decls.iter()).filter(|d| d.status != Status::Admitted);
        let refused: Vec<&str> = refused.map(|d| d.name.as_str()).collect();
        assert!(refused.is_empty(), "{refused:?}");
    });
}

/// A lemma about a function fits the bare eliminator that a clause of the function leaves once it has fired, and not that of another function. A call as it is written goes first.
#[test]
fn a_lemma_fits_the_eliminator_that_a_fired_clause_leaves() {
    let many = (0..70).fold("a".to_string(), |t, _| {
        format!("w (sub (suc zero) (suc ({t}))) a")
    });
    let ten = (0..10).fold("zero".to_string(), |t, _| format!("suc ({t})"));
    let text = format!(
        "{PRE}
data L : Type 0 where\n  nil : L\n  cons : ℕ → L → L

abbrev app : L → L → L\napp nil ys = ys\napp (cons x xs) ys = cons x (app xs ys)

abbrev bump : L → L\nbump nil = nil\nbump (cons x xs) = cons (suc x) (bump xs)

abbrev tail : L → L\ntail nil = nil\ntail (cons x xs) = xs

abbrev sub : ℕ → ℕ → ℕ\nsub m zero = m\nsub zero (suc n) = zero\nsub (suc m) (suc n) = sub m n

mod _ (P : L → Type 0) (x : ℕ) (a b c : L) (assoc : (a b c : L) → app (app a b) c ≡ app a (app b c)) (none : (a : L) → app a nil ≡ a) (less : (n : ℕ) → sub zero n ≡ zero) where
  as_written : (w : L → L) → ((a : L) → bump a ≡ w a) → bump (cons x a) ≡ w (cons x a)\n  as_written w is = simp is
  first_as_written : (w : L → L) → ((a : L) → bump a ≡ w a) → (Q : L → L → Type 0) → Q (bump (cons x a)) (w b) → Q (cons (suc x) (app nil (tail (bump (cons x a))))) (bump b)\n  first_as_written w is Q q = rw is q
  twice : P (cons x (app a (cons x (app b (cons x c))))) → P (app (app (app (cons x nil) a) (app (app (cons x nil) b) (cons x nil))) c)\n  twice p = simp assoc p
  by_rw : sub (suc zero) (suc x) ≡ zero\n  by_rw = rw less
  by_simp : sub (suc zero) (suc x) ≡ zero\n  by_simp = simp less
  another : P (cons (suc x) a) → P (bump (cons x a))\n  another p = simp none p

record K : Type 0 where\n  n : ℕ

axiom shut : ℕ → ℕ

abbrev cut : ℕ → ℕ → ℕ\ncut zero x = zero\ncut (suc k) zero = zero\ncut (suc k) (suc x) = suc (cut k x)

mod _ (Q : ℕ → ℕ → Type 0) (w : ℕ → ℕ → ℕ) (is : (r : K) (m : ℕ) → sub r.n m ≡ w r.n m) (less : (n : ℕ) → sub zero n ≡ zero) (r s : K) (a b : ℕ) where
  filling : Q (sub (suc r.n) (suc a)) (w s.n b) → Q (sub (suc r.n) (suc a)) (sub s.n b)\n  filling q = rw (is, r, s) q
  used_up : ((m n : ℕ) → sub (suc m) (suc n) ≡ suc (sub m n)) → Q ({ten}) a → Q (cut ({ten}) (sub a b)) a\n  used_up nests q = simp nests q
  for_ever : ((m n : ℕ) → sub (suc m) (suc n) ≡ shut (sub m n)) → Q (shut (sub a b)) a → Q (sub (suc a) (suc b)) a\n  for_ever nests q = simp nests q
  under_an_axiom : (f h : ℕ → ℕ) → ((n : ℕ) → f n ≡ shut (f (h n))) → Q a a → Q (f a) a\n  under_an_axiom f h nests q = simp nests q
  after_many : Q ({many}) zero → Q ({many}) (sub zero b)\n  after_many q = rw less q
"
    );
    antt_terms::with_large_stack(move |stack| {
        let c = crate::session::check_file(&text, stack);
        let refused = (c.decls.iter()).filter(|d| d.status.is_rejected());
        let refused: Vec<&str> = refused.map(|d| d.name.as_str()).collect();
        assert_eq!(refused, ["another", "for_ever", "under_an_axiom"]);
        let loops = [
            "that copy too, 8 rounds in a row",
            "fits its own result again",
        ];
        for (d, words) in c.decls[c.decls.len() - 3..].iter().zip(loops) {
            let said = d.errors[0].message.to_string();
            assert!(said.contains("`nests` ") && said.contains(words), "{said}");
        }
    });
}

/// `rw` finds an argument that the lemma's side shows only under a binder, and passes over a place that does not fit there. The goal goes before the list.
#[test]
fn rw_reads_under_binders() {
    let text = format!(
        "{PRE}
axiom hh {{ℓ}} : {{D : Type ℓ}} (d : D) → ℕ\n\naxiom lv {{ℓ}} : (f : Type ℓ → ℕ) → hh {{D = Type ℓ → ℕ}} f ≡ zero

data Fam (c : ℕ) : Type 0 where\n  mk : Fam c

record Op : Type 0 where\n  op : ℕ → ℕ → ℕ\n\nabbrev plus : Op\nplus = record {{ op = λ x y. suc (x + y) }}

mod _ (M : (ℕ → ℕ) → ℕ → ℕ) (k : ℕ → ℕ → ℕ) (L : (c n : ℕ) → M (λ x. k x c) n ≡ c) (P : ℕ → Type 0) (T : Type 0 → ℕ) (a b : ℕ) where
  bare : M (λ x. k x a) b ≡ a\n  bare = rw L
  blank : M (λ x. k x a) b ≡ a\n  blank = rw (L _ b)
  at_a_term : P (M (λ x. k x a) b) → P a\n  at_a_term h = rw L at h
  eta : ((c : ℕ) → M (λ x. k c x) b ≡ c) → M (λ x. k a x) b ≡ a\n  eta E = rw E
  pi : ((c : ℕ) → T ((x : ℕ) → P (k x c)) ≡ c) → T ((x : ℕ) → P (k x a)) ≡ a\n  pi E = rw E
  applied : ((f g : ℕ → ℕ) → M (λ x. k (f x) (g x)) b ≡ k (M f b) (M g b)) → M (λ x. k (suc x) (k x a)) b ≡ k (M (λ x. suc x) b) (M (λ x. k x a) b)\n  applied E = rw E
  past_another : k (M (λ x. suc x) a) (M (λ x. k x a) b) ≡ k (M (λ x. suc x) a) a\n  past_another = rw L
  past_the_bound : k (M (λ x. k x x) a) (M (λ x. k x a) b) ≡ k (M (λ x. k x x) a) a\n  past_the_bound = rw L
  a_condition : ((c : ℕ) → P c → M (λ x. k x c) b ≡ c) → P a → M (λ x. k x a) b ≡ a\n  a_condition E p = rw E
  the_goal_first : k (M (λ x. k x a) b) (M (λ x. k x b) b) ≡ k a (M (λ x. k x b) b)\n  the_goal_first = rw (L _ b, b)
  a_level : hh {{D = Type 0 → ℕ}} (λ _. a) ≡ zero\n  a_level = rw lv
  at_a_constructor : (N : (e : ℕ → ℕ) → Fam (e zero) → ℕ) → ((c : ℕ) (x : Fam c) → N (λ _. c) x ≡ c) → (z : Fam b) → k (N (λ _. a) mk) (N (λ _. b) z) ≡ k a (N (λ _. b) z)\n  at_a_constructor N E z = rw E
  a_bundle : (N : Op → (ℕ → ℕ) → ℕ) → ((R : Op) (c : ℕ) → N R (λ x. R.op c x) ≡ c) → N plus (λ x. plus.op a x) ≡ a\n  a_bundle N E = rw E
  listed : ((f : ℕ → ℕ) → M (λ x. f (suc x)) b ≡ a) → (h : ℕ → ℕ) → M (λ x. h (suc x)) b ≡ a\n  listed E h = rw (E, h)
  no_pattern : ((f : ℕ → ℕ) → M (λ x. f (suc x)) b ≡ a) → (h : ℕ → ℕ) → M (λ x. h (suc x)) b ≡ a\n  no_pattern E h = rw E
  none : M (λ x. suc x) b ≡ a\n  none = rw L
"
    );
    with(&text, |c| {
        let refused = (c.decls.iter()).filter(|d| d.status.is_rejected());
        let refused: Vec<_> =
            (refused.map(|d| (d.name.as_str(), d.errors[0].kind.clone()))).collect();
        let wanted = [
            ("no_pattern", EK::RewriteUndetermined),
            ("none", EK::RewriteUndetermined),
        ];
        assert_eq!(refused, wanted);
    });
}

/// A blank that a written argument's type decides under an eliminator is not taken from the goal.
#[test]
fn rw_takes_a_blank_from_a_written_arguments_type() {
    let text = format!(
        "{PRE}
abbrev half : ℕ → ℕ\nhalf zero = zero\nhalf (suc n) = suc (half n)

mod _ (M : (ℕ → ℕ) → ℕ) (P : ℕ → Type 0) (k : ℕ → ℕ → ℕ) (L : (c : ℕ) → P (half c) → M (λ x. k x c) ≡ c) (a b : ℕ) (p : P (half b)) where
  t : k (M (λ x. k x a)) (M (λ x. k x b)) ≡ k (M (λ x. k x a)) b\n  t = rw (L _ p)
  u : M (λ x. k x a) ≡ M (λ x. k x b) → a ≡ b → M (λ x. k x a) ≡ b\n  u e f = cc (L _ p)
"
    );
    with(&text, |c| ["t", "u"].map(|n| admitted(c, n)));
}

/// A nest of calls under a binder is not walked again at each level, whether or not it fits.
#[test]
fn a_nest_under_a_binder_takes_few_steps() {
    let nest =
        |f: &str, x: &str, y: &str| (0..24).fold(x.to_string(), |t, _| format!("{f} ({t}) {y}"));
    let mut text = format!(
        "{PRE}
mod _ (g : ℕ → ℕ → ℕ) (h : ℕ → ℕ) (M : (ℕ → ℕ) → ℕ) (a b : ℕ) where
  abbrev f : ℕ → ℕ → ℕ\n  f x y = g x y\n\n  abbrev d : ℕ → ℕ → ℕ\n  d x y = h x\n\n"
    );
    for (n, call) in ["rw e", "search e", "cc (e _)"].iter().enumerate() {
        let (side, place) = (nest("f", "z", "w"), nest("f", "w", "w"));
        text += &format!(
            "  no{n} : ((z : ℕ) → M (λ w. {side}) ≡ z) → M (λ w. {place}) ≡ a\n  no{n} e = {call}\n"
        );
        let (side, place) = (nest("d", "g z w", "a"), nest("d", "g b w", "b"));
        text += &format!(
            "  yes{n} : ((z : ℕ) → M (λ w. {side}) ≡ z) → M (λ w. {place}) ≡ b\n  yes{n} e = {call}\n"
        );
    }
    // (a refusal at one place does not change what is found at another)
    text += "\n  abbrev first : ℕ → ℕ → ℕ\n  first u v = u\n\n  abbrev next : ℕ → ℕ\n  next y = suc y\n\n  abbrev turned : ℕ → ℕ → ℕ\n  turned u v = g v u\n
  yes : (N : (ℕ → ℕ → ℕ) → ℕ) → ((F : ℕ → ℕ) → N (λ x z. turned (next (F x)) (F x)) ≡ a) → N (λ x z. turned (next (first x z)) x) ≡ a\n  yes N e = rw e\n";
    with(&text, |c| {
        for d in &c.decls[c.decls.len() - 10..] {
            let (refused, steps) = (d.status.is_rejected(), d.steps.elaboration);
            let right = refused == d.name.starts_with("no") && steps < 30_000;
            assert!(right, "{}: {steps}", d.name);
        }
    });
}

/// Before they refuse, `search`, `cc` and `grw` look at a place with all that has been settled by then, and under its binders.
#[test]
fn the_other_tactics_read_late_before_they_refuse() {
    let text = format!(
        "{PRE}
abbrev sub : ℕ → ℕ → ℕ\nsub zero n = zero\nsub (suc m) zero = suc m\nsub (suc m) (suc n) = sub m n

abbrev bus : ℕ → ℕ → ℕ\nbus zero n = n\nbus (suc m) zero = m\nbus (suc m) (suc n) = bus m n

axiom hh {{ℓ}} : {{D : Type ℓ}} (d : D) → ℕ\n\naxiom lv {{ℓ}} : (f : Type ℓ → ℕ) → hh {{D = Type ℓ → ℕ}} f ≡ zero

abbrev Sub : (ℕ → Type 0) → (ℕ → Type 0) → Type 0\nSub P Q = (x : ℕ) → P x → Q x\n\naxiom on : (P Q R : ℕ → Type 0) → Sub P Q → Sub Q R → Sub P R

abbrev even : ℕ → Type 0\neven zero = ℕ\neven (suc n) = ℕ → even n

mod _ (via : (a b c : ℕ) → a ≡ b → b ≡ c → a ≡ c) (l : (n : ℕ) → sub n zero ≡ n) (w : ℕ → ℕ) (M : (ℕ → ℕ) → ℕ) (k : ℕ → ℕ → ℕ) (L : (c : ℕ) → M (λ x. k x c) ≡ c) (a : ℕ) where
  search_fired : sub (suc a) (suc zero) ≡ a\n  search_fired = search l
  search_inside : w (sub (suc a) (suc zero)) ≡ w a\n  search_inside = search l
  search_type : ((n : ℕ) → even n) → even (suc a)\n  search_type e = λ x. search
  search_under : w (M (λ x. k x a)) ≡ w a\n  search_under = search L
  cc_fired : sub (suc a) (suc zero) ≡ a\n  cc_fired = cc (l _)
  cc_under : w (M (λ x. k x a)) ≡ w a\n  cc_under = cc (L _)
  cc_level : hh {{D = Type 0 → ℕ}} (λ _. a) ≡ zero\n  cc_level = cc (lv _)
  grw_function : (P Q R : ℕ → Type 0) → Sub P Q → Sub Q R → Sub P R\n  grw_function P Q R h q = grw (on, h) q
  rw_applied : ((f : ℕ → ℕ) (x : ℕ) → k (f x) (M f) ≡ x) → k (w a) (M w) ≡ a\n  rw_applied e = rw e
  simp_applied : ((f : ℕ → ℕ) (x : ℕ) → k (f x) (M f) ≡ x) → k (w a) (M w) ≡ a\n  simp_applied e = simp e
  search_applied : ((f : ℕ → ℕ) (x : ℕ) → k (M f) (f x) ≡ x) → k (M w) (w a) ≡ a\n  search_applied e = search
  cc_applied : ((f : ℕ → ℕ) (x : ℕ) → k (f x) (M f) ≡ x) → k (w a) (M w) ≡ a\n  cc_applied e = cc (e _ _)
  grw_applied : ((f : ℕ → ℕ) (x : ℕ) → k (f x) (M f) ≡ x) → k (w a) (M w) ≡ a\n  grw_applied e = grw (via, e) refl
  grw_fired : sub (suc a) (suc zero) ≡ a\n  grw_fired = grw (via, l) refl
  grw_under : M (λ x. k x a) ≡ a\n  grw_under = grw (via, L) refl
  tried : sub (suc a) (suc zero) ≡ a\n  tried = first_of (assumption, search l)
  search_another : bus (suc a) (suc zero) ≡ a\n  search_another = search l
  cc_another : bus (suc a) (suc zero) ≡ a\n  cc_another = cc (l _)
  grw_another : bus (suc a) (suc zero) ≡ a\n  grw_another = grw (via, l) refl
  cc_bound : M (λ x. k x x) ≡ a\n  cc_bound = cc (L _)
"
    );
    with(&text, |c| {
        let refused = (c.decls.iter()).filter(|d| d.status.is_rejected());
        let refused: Vec<&str> = refused.map(|d| d.name.as_str()).collect();
        let wanted = ["search_another", "cc_another", "grw_another", "cc_bound"];
        assert_eq!(refused, wanted);
    });
}

/// A clause that fires may leave an argument in the cases of the eliminator. `simp` enters them last.
#[test]
fn the_cases_of_a_stuck_eliminator_are_entered() {
    let text = format!(
        "{PRE}
abbrev add : ℕ → ℕ → ℕ\nadd n zero = n\nadd n (suc m) = suc (add n m)

abbrev each : (ℕ → ℕ) → ℕ → ℕ\neach f zero = zero\neach f (suc n) = f (each f n)

abbrev less : ℕ → ℕ → ℕ\nless zero n = zero\nless (suc m) zero = suc m\nless (suc m) (suc n) = less m n

abbrev the : (T : ℕ → Type 0) → ((x : ℕ) → T x) → (x : ℕ) → ℕ → T x\nthe T t x zero = t x\nthe T t x (suc n) = the T t x n

mod _ (P : ℕ → Type 0) (f g : ℕ → ℕ) (e : (x : ℕ) → f x ≡ x) (a b m : ℕ) (p : a ≡ b) where
  by_rw : add (a) (suc m) ≡ add (b) (suc m)\n  by_rw = rw p
  by_simp : add (a) (suc m) ≡ add (b) (suc m)\n  by_simp = simp p
  a_lemma : add (f a) (suc m) ≡ add (a) (suc m)\n  a_lemma = rw e
  at_a_term : P (add (a) (suc m)) → P (add (b) (suc m))\n  at_a_term h = rw p at h
  both : f ≡ g → each f (suc m) ≡ each g (suc m)\n  both q = rw q
  both_by_simp : g a + (add (a) (suc m)) ≡ g b + (add (b) (suc m))\n  both_by_simp = simp p
  written : ◌≡◌ {{A = ℕ}} (elim m [ zero ↦ f a | suc _ ↦ b ]) (elim m [ zero ↦ a | suc _ ↦ b ])\n  written = simp e
  outside_first : P (g b + (add (a) (suc m))) → P (g a + (add (a) (suc m)))\n  outside_first h = simp p h
  tried : ((x : ℕ) → P x → g x ≡ x) → add (g a) (suc m) ≡ b → add (g a) (suc m) ≡ b\n  tried l h = first_of (rw l, assumption)
  tried_last : add (a) (suc m) ≡ add (b) (suc m)\n  tried_last = first_of (rw p, assumption)
  tied : (T : ℕ → Type 0) (t : (x : ℕ) → T x) (Q : (x : ℕ) → T x → ℕ) → Q a (the T t a (suc m)) ≡ Q b (the T t b (suc m))\n  tied T t Q = rw p
  both_runs : ((x : ℕ) → P (less x zero)) → ((x : ℕ) → P x → g x ≡ x) → g a + add (g (less (suc m) (suc zero))) (suc m) ≡ g b + add (less (suc m) (suc zero)) (suc m)\n  both_runs h l = simp (p, l, h)
  both_means : ((x : ℕ) → P (less x zero)) → ((x : ℕ) → P x → g x ≡ x) → add (g (less (suc m) (suc zero))) (suc m) ≡ add (less (suc m) (suc zero)) (suc m)\n  both_means h l = first_of (rw (l, h), assumption)
  idle : (K : ℕ → (ℕ → ℕ) → ℕ) → ((h : ℕ → ℕ) (x : ℕ) → K (h x) h ≡ x) → P (add b (suc m) + K (f m) f) → P (add a (suc m) + K (f m) f)\n  idle K l h = simp (p, l) h
  idle_at_first : (K : ℕ → (ℕ → ℕ) → ℕ) → ((h : ℕ → ℕ) (x : ℕ) → K (h x) h ≡ x) → P (g b + K (f m) f) → P (g a + K (f m) f)\n  idle_at_first K l h = simp (p, l) h
  for_ever : ((x : ℕ) → suc (f x) ≡ suc (g x)) → ((x : ℕ) → suc (g x) ≡ suc (f (f x))) → add (suc (f a)) (suc m) ≡ b\n  for_ever e₁ e₂ = simp (e₁, e₂)
  beside : (K : ℕ → (ℕ → ℕ) → ℕ) → ((h : ℕ → ℕ) (x : ℕ) → K (h x) h ≡ x) → (M : (ℕ → ℕ) → ℕ) → ((x : ℕ) → M (λ y. K y (λ _. x)) ≡ x) → K (K (f m) f) (λ _. M (λ y. g y)) ≡ K m (λ _. M g)\n  beside K l M l' = simp (l, l')
  another : (K : ℕ → (ℕ → ℕ) → ℕ) → ((h : ℕ → ℕ) (x : ℕ) → K (h x) h ≡ x) → K (f m) g ≡ m\n  another K l = first_of (rw l, simp l, search l)
  nowhere : add (b) (suc m) ≡ add (m) (suc m)\n  nowhere = rw p
  bound : each f (suc m) ≡ f m\n  bound = rw e
"
    );
    with(&text, |c| {
        let refused = (c.decls.iter()).filter(|d| d.status.is_rejected());
        let refused: Vec<&str> = refused.map(|d| d.name.as_str()).collect();
        assert_eq!(refused, ["for_ever", "another", "nowhere", "bound"]);
        let said = verdict(c, "for_ever").2;
        assert!(said.contains("found no instance"), "{said}");
    });
    // (each level writes the one below it twice)
    let nest = (0..16).fold("a".to_string(), |it, _| format!("(times {it} (suc m))"));
    let times =
        "abbrev times : ℕ → ℕ → ℕ\ntimes n zero = zero\ntimes n (suc m) = add (times n m) n";
    let module = text.find("mod _ (P").expect("it is written above");
    let text = format!(
        "{}{times}\n\nmod _ (a b m : ℕ) (p : a ≡ b) where\n  t : {nest} ≡ m\n  t = rw p\n  u : {nest} ≡ m\n  u = simp p\n",
        &text[..module]
    );
    with(&text, |c| {
        for d in &c.decls[c.decls.len() - 2..] {
            let steps = d.steps.elaboration;
            assert!(d.status.is_rejected() && steps < 200_000, "{steps}");
        }
    });
}

/// A call of which a clause has fired is opened, by `simp` last of all, however the function was compiled and whatever it waits on now.
#[test]
fn a_call_of_which_a_clause_has_fired_is_opened() {
    let many = (0..300).fold("zero".to_string(), |n, _| format!("(suc {n})"));
    let text = format!(
        "{PRE}
mutual
  data F : Type 0 where\n    num : F\n    ite : F → F → F\n    fg : G → F
  data G : Type 0 where\n    gf : F → G

mutual
  fw : ℕ → F → ℕ\n  fw r num = r\n  fw r (ite c a) = elim (fw r c) [ zero ↦ r | suc k ↦ fw r a ]\n  fw r (fg g) = gw r g

  gw : ℕ → G → ℕ\n  gw r (gf f) = fw r f

abbrev same : F → F\nsame num = num\nsame (ite c a) = ite c a\nsame (fg g) = fg g

shut : ℕ → ℕ\nshut n = n\n\nother : ℕ → ℕ\nother n = n

abbrev ex : F → ℕ\nex num = zero\nex (ite c a) = elim (shut (ex c)) [ zero ↦ zero | suc k ↦ ex a ]\nex (fg g) = zero

record Mon : Type 0 where\n  one : ℕ\n  mul : ℕ → ℕ → ℕ

abbrev pow : Mon → ℕ → ℕ → ℕ\npow m x zero = m.one\npow m x (suc k) = m.mul x (pow m x k)

abbrev run : ℕ → ℕ → ℕ → ℕ\nrun zero a s = a\nrun (suc n) a s = shut a + s

abbrev long : ℕ → ℕ → ℕ → ℕ\nlong zero x w = x\nlong (suc n) x zero = long n (shut (suc x)) zero\nlong (suc n) x (suc w) = long n (shut (suc x)) w

abbrev most : ℕ → ℕ → ℕ\nmost a b = elim (shut a) [ zero ↦ b | suc _ ↦ a ]

abbrev of_two : ℕ × ℕ → ℕ\nof_two (zero, m) = m\nof_two (suc n, m) = shut n

abbrev both : ℕ → ℕ × ℕ\nboth x = (shut x, other x)

data V : ℕ → Type 0 where\n  vz : V zero\n  vs : {{n : ℕ}} → V n → V (suc n)

abbrev size : {{n : ℕ}} → V n → ℕ\nsize vz = zero\nsize (vs v) = suc (size v)

mod _ (P : ℕ → Type 0) (m : Mon) (c a : F) (r n x y k : ℕ) where
  lifted : fw r c ≡ suc n → fw r (ite c a) ≡ fw r a\n  unfolding fw\n  lifted p = rw p
  lifted_simp : fw r c ≡ suc n → fw r (ite c a) ≡ fw r a\n  unfolding fw\n  lifted_simp p = simp (p, fw)
  behind : shut (ex c) ≡ zero → ex (same (ite c a)) ≡ zero\n  behind p = simp (p, ex)
  a_lemma : ((z : ℕ) → shut z ≡ zero) → ex (same (ite c a)) ≡ zero\n  a_lemma l = rw l
  a_field : pow m x k ≡ y → pow m x (suc k) ≡ m.mul x y\n  a_field ih = rw ih
  a_field_simp : pow m x k ≡ y → pow m x (suc k) ≡ m.mul x y\n  a_field_simp ih = simp ih
  at_a_term : pow m x k ≡ y → P (pow m x (suc k)) → P (m.mul x y)\n  at_a_term ih h = rw ih at h
  one_shows : pow m x k ≡ y → pow m x k + pow m x (suc k) ≡ y + m.mul x y\n  one_shows ih = rw ih
  one_shows_simp : pow m x k ≡ y → pow m x k + pow m x (suc k) ≡ y + m.mul x y\n  one_shows_simp ih = simp ih
  tried : pow m x k ≡ y → pow m x (suc k) ≡ m.mul x y\n  tried ih = first_of (rw ih, assumption)
  tried_simp : pow m x k ≡ y → pow m x (suc k) ≡ m.mul x y\n  tried_simp ih = first_of (simp ih, assumption)
  a_function : (Q : (ℕ → ℕ) → Type 0) → shut x ≡ y → Q (λ s. y + s) → Q (run (suc n) x)\n  a_function Q e q = rw e q
  sorted : ((u v : ℕ) → m.mul u v ≡ m.mul v u) → m.mul (other x) (shut y) ≡ m.mul (both y).0 (both x).1\n  sorted comm = simp comm
  indexed : (p q : (i : ℕ) × V i) → p ≡ q → m.mul x (pow m (size p.1) (suc k)) ≡ m.mul x (m.mul (size q.1) (pow m (size q.1) k))\n  indexed p q e = rw e
  in_a_case : pow m x k ≡ y → P (elim n [ zero ↦ m.mul x y | suc _ ↦ r ]) → P (elim n [ zero ↦ pow m x (suc k) | suc _ ↦ r ])\n  in_a_case ih h = rw ih h
  a_condition : ((u : ℕ) → pow m x (suc k) ≡ u → shut u ≡ r) → pow m x k ≡ y → shut (m.mul x y) ≡ r\n  a_condition l ih = simp (l, ih)
  beside : (Q : ℕ → ℕ → Type 0) → pow m x k ≡ y → Q (long {many} x n) (m.mul x y) → Q (long {many} x n) (pow m x (suc k))\n  beside Q ih q = simp ih q
  still_waits : shut (suc x) ≡ y → long (suc r) x n ≡ y\n  still_waits e = rw e
  tested : x ≡ y → P (most x r) → P (most y r)\n  tested e h = rw e at h
  the_test : shut x ≡ zero → most x r ≡ r\n  the_test e = rw e
  the_call_stays : shut x ≡ zero → most x r ≡ y → P (zero + y) → P (shut x + most x r)\n  the_call_stays e q h = rw (q, e) h
  a_tuple : shut x ≡ y → of_two (suc x, k) ≡ y\n  a_tuple e = rw e
  as_written : x ≡ y → P (pow m y (suc k)) → P (pow m x (suc k))\n  as_written e h = rw e h
  nowhere : pow m y k ≡ y → pow m x (suc k) ≡ m.mul x y\n  nowhere ih = rw ih
  not_fired : shut x ≡ y → run n x k ≡ run n y k\n  not_fired e = simp e
"
    );
    with(&text, |c| {
        let refused = (c.decls.iter()).filter(|d| d.status != Status::Admitted);
        let refused: Vec<&str> = refused.map(|d| d.name.as_str()).collect();
        assert_eq!(refused, ["still_waits", "nowhere", "not_fired"]);
        let said = verdict(c, "still_waits").2;
        assert!(said.contains("no occurrence"), "{said}");
    });
}

/// What a call computes to may be ill typed once a place is abstracted, where the call itself is not. Then the calls are taken as they are written.
#[test]
fn the_calls_are_taken_as_written_where_the_motive_is_ill_typed() {
    let text = format!(
        "{PRE}
abbrev along : (x y : ℕ) → x ≡ y → ℕ → ℕ\nalong x y p v = coe 0 1 (_. ℕ) v

upon : (P : Type 0) → (P → ℕ) → ℕ\nupon P f = zero

abbrev put : ℕ → ℕ → ℕ → ℕ\nput l v i = upon (i ≡ l) (λ h. along i l h v)

mod _ (Q : ℕ → Type 0) (l k v i : ℕ) (e : l ≡ k) where
  by_rw : Q (put k v i) → Q (put l v i)\n  by_rw h = rw e h
  at_a_term : Q (put k v i) → Q (put l v i)\n  at_a_term h = rw (← e) at h
  by_simp : put l v i ≡ put k v i\n  by_simp = simp e
  tried : put l v i ≡ put k v i\n  tried = first_of (rw e, assumption)
  tried_simp : put l v i ≡ put k v i\n  tried_simp = first_of (simp e, assumption)
  tied : (D : ℕ → Type 0) (d : D l) (R : (n : ℕ) → D n → Type 0) → R l d → R l d\n  tied D d R h = rw e h
  tied_simp : (D : ℕ → Type 0) (d : D l) (R : (n : ℕ) → D n → Type 0) → R l d → R l d\n  tied_simp D d R h = simp e h
"
    );
    with(&text, |c| {
        let refused = (c.decls.iter()).filter(|d| d.status != Status::Admitted);
        let refused: Vec<&str> = refused.map(|d| d.name.as_str()).collect();
        assert_eq!(refused, ["tied", "tied_simp"]);
        let said = verdict(c, "tied_simp").2;
        assert!(said.contains("could apply `e` in the goal"), "{said}");
        for d in (c.decls.iter()).filter(|d| ["at_a_term", "by_simp"].contains(&d.name.as_str())) {
            let notes: Vec<_> = d.notes.iter().map(|n| &n.1).collect();
            assert!(
                notes.len() == 1 && !notes[0].contains("⁻¹") && notes[0].contains("kept the calls"),
                "{notes:?}"
            );
        }
    });
}

/// `λ x̄. f x̄` is read as `f`, in the goal and in the lemma.
#[test]
fn a_function_is_matched_up_to_eta() {
    let text = format!(
        "{PRE}
op : ℕ → ℕ → ℕ\nop a b = a\n\nat : ℕ → ℕ → ℕ → ℕ\nat k a b = a\n\nall : (ℕ → ℕ → ℕ) → ℕ → ℕ\nall f n = n

mod _ (short : (n : ℕ) → all op n ≡ n) (long : (n : ℕ) → all (λ a b. op a b) n ≡ n) (any : (k n : ℕ) → all (at k) n ≡ k) (m : ℕ) where
  by-rw : all (λ a b. op a b) m ≡ m\n  by-rw = rw short
  by-simp : all (λ a b. op a b) m ≡ m\n  by-simp = simp short
  by-search : all (λ a b. op a b) (suc m) ≡ suc m\n  by-search = search short
  the-lemmas : all op m ≡ m\n  the-lemmas = rw long
  an-argument : all (λ a b. at zero a b) m ≡ zero\n  an-argument = rw any
  turned : all (λ a b. op b a) m ≡ m\n  turned = rw short
  named-inside : all (λ a b. at a a b) m ≡ zero\n  named-inside = rw any
"
    );
    antt_terms::with_large_stack(move |stack| {
        let c = crate::session::check_file(&text, stack);
        let refused = (c.decls.iter()).filter(|d| d.status != crate::session::Status::Admitted);
        let refused: Vec<&str> = refused.map(|d| d.name.as_str()).collect();
        assert_eq!(refused, ["turned", "named-inside"]);
    });
}

/// Both sides come to their values through many tests that fire, each a call under a waiting eliminator. A nest of 32 is checked in few steps.
#[test]
fn a_pattern_that_computes_through_tests_is_not_held_against_each_test_of_the_place() {
    let steps = |deep: usize| {
        let nest = |x: &str| (0..deep).fold(x.to_string(), |t, _| format!("turn (suc zero) ({t})"));
        let text = format!(
            "{PRE}
data B : Type 0 where\n  yes no : B

abbrev zero? : ℕ → B\nzero? zero = yes\nzero? (suc n) = no\n\nabbrev test : ℕ → B\ntest n = zero? n

abbrev turn : ℕ → ℕ → ℕ\nturn n p = elim (test n) as (λ _. ℕ) [ yes ↦ p | no ↦ p ]

t : (P : ℕ → ℕ → Type 0) (a b : ℕ) → ((k : ℕ) → P ({}) k ≡ ℕ) → P ({}) zero → ℕ\nt P a b e h = rw e at h
",
            nest("a"),
            nest("b")
        );
        antt_terms::with_large_stack(move |stack| {
            let c = crate::session::check_file(&text, stack);
            c.decls.last().expect("declared").steps.elaboration
        })
    };
    assert!(steps(32) < 70_000, "steps of a nest of 32: {}", steps(32));
}

/// Where a value has parts, or the pattern names a variable, the calls on the way are still tried: they show a variable that the value drops, spare a large value, and fit up to η.
#[test]
fn the_calls_that_a_match_needs_are_still_tried() {
    let thirty = (0..30).fold("zero".to_string(), |n, _| format!("suc ({n})"));
    let text = format!(
        "{PRE}
data B : Type 0 where\n  yes no : B

abbrev test : ℕ → B\ntest n = yes

abbrev g : ℕ → ℕ → ℕ\ng x y = elim (test x) as (λ _. ℕ) [ yes ↦ y | no ↦ y ]

abbrev h : ℕ → ℕ → ℕ\nh x y = elim (test x) as (λ _. ℕ) [ yes ↦ y | no ↦ y ]

dropped : (P : ℕ → Type 0) (a b : ℕ) → ((x y : ℕ) → g x y ≡ y) → P b → P (h a b)\ndropped P a b e p = rw e p

data T : Type 0 where\n  leaf : T\n  node : T → T → T

abbrev tree : ℕ → T\ntree zero = leaf\ntree (suc n) = let s = tree n in node s s

abbrev n : ℕ\nn = {thirty}\n\nabbrev same : {{A : Type 0}} → A → A\nsame t = t

large : (P : T → ℕ → Type 0) → ((k : ℕ) → P (same (same (tree n))) k ≡ ℕ) → P (tree ({thirty})) zero → ℕ\nlarge P e h = rw e at h

abbrev U : Type 0\nU = Unit {{0}}

data W : Type 0 where\n  w : ℕ → W

abbrev run : (ℕ → U) → W\nrun F = w zero

abbrev one : (ℕ → U) → U\none F = elim (run F) as (λ _. U) [ w m ↦ F m ]

abbrev other : (ℕ → U) → U\nother F = elim (run F) as (λ _. U) [ w m ↦ F m ]

by-eta : (x y : U) (P : U → ℕ → Type 0) → ((k : ℕ) → P (same (one (λ _. x))) k ≡ ℕ) → P (other (λ _. y)) zero → ℕ\nby-eta x y P e h = rw e at h
"
    );
    antt_terms::with_large_stack(move |stack| {
        let c = crate::session::check_file(&text, stack);
        let refused = (c.decls.iter()).filter(|d| d.status != Status::Admitted);
        let refused: Vec<&str> = refused.map(|d| d.name.as_str()).collect();
        assert!(refused.is_empty(), "{refused:?}");
    });
}

/// A goal that is a pretype is still told as one.
#[test]
fn a_goal_that_is_plainly_a_type_is_typed_once() {
    let deep = format!("{}c{}", "f (".repeat(300), ")".repeat(300));
    let src = format!(
        "{PRE}
mod _ (f : ℕ → ℕ) (P : ℕ → ℕ → Type 0) (a b c : ℕ) (e : a ≡ b) where
  once : P b ({deep}) → P a ({deep})
  once h = rw e h

  a-pretype : ((i : 𝕀) → P b c) → ℕ → ℕ
  a-pretype h n = let g : (i : 𝕀) → P a c = rw e h in n
"
    );
    with(&src, |c| {
        admitted(c, "once");
        let d = (c.decls.iter().find(|d| d.name == "once")).expect("a report");
        assert!(d.steps.elaboration < 14_500, "{:?}", d.steps);
        assert!(verdict(c, "a-pretype").2.contains("pretype"));
    });
}

/// The line of a coercion that is stuck has computed, so what a clause has taken apart in it is no occurrence.
#[test]
fn the_line_of_a_stuck_coercion_is_read_as_it_has_computed() {
    let src = format!(
        "{PRE}
data S1 : Type 0 where
  base : S1
  loop : (i : 𝕀) → S1 [ i = 0 ↦ base | i = 1 ↦ base ]

once_more : base ≡ base → base ≡ base
once_more p = λ i. hcom 0 1 (p i) [ i = 0 ↦ _. base | i = 1 ↦ j. loop j ]

abbrev loops : ℕ → base ≡ base
loops zero = refl
loops (suc n) = once_more (loops n)

abbrev Code : S1 → Type 0
Code base = ℕ
Code (loop i) = ℕ

abbrev wind : base ≡ base → ℕ
wind p = coe 0 1 (i. Code (p i)) zero

mod _ (Q : ℕ → ℕ → Type 0) (k m : ℕ) where
  back : wind (loops (suc m)) ≡ suc m → wind (loops (suc m)) ≡ suc m
  back e = rw (← e)
  beside : suc m ≡ k → Q (wind (loops (suc m))) k → Q (wind (loops (suc m))) (suc m)
  beside e h = rw e h
  written : suc m ≡ k → Q (coe 0 1 (i. Code (loops (suc m) i)) zero) k → Q (coe 0 1 (i. Code (loops (suc m) i)) zero) (suc m)
  written e h = rw e h
  inside : m ≡ k → Q (wind (loops (suc k))) k → Q (wind (loops (suc m))) m
  inside e h = rw e h
"
    );
    with(&src, |c| {
        for it in ["back", "beside", "written", "inside"] {
            admitted(c, it);
        }
    });
}

/// A `where`-bound lemma proves a side condition as a declared one does, with its implicit arguments too.
#[test]
fn a_where_bound_lemma_proves_a_side_condition() {
    for call in [
        "rw (lc, c) h",
        "simp (lc, c) h",
        "rw (lc, d) h",
        "simp (lc, d) h",
    ] {
        let src = format!(
            "{PRE}
mod _ (C P : ℕ → Type 0) (t u : ℕ → ℕ) (lc : (y : ℕ) → C y → t y ≡ u y) (all : ((y : ℕ) → C y) × ℕ) where
  it : (n : ℕ) → P (u n) → P (t n)
  it n h = {call}
    where
      c : (y : ℕ) → C y
      c = all.0
      d : {{y : ℕ}} → C y
      d {{y}} = all.0 y
"
        );
        with(&src, |c| admitted(c, "it"));
    }
    let src = format!(
        "{PRE}
it : (P : ℕ → Type 0) (a b : ℕ) → a ≡ b → P (suc b) → P (suc a)
it P a b e h = let k : P (g a) = simp (e, g) h in k
  where
    g : ℕ → ℕ
    g n = suc n
"
    );
    with(&src, |c| {
        admitted(c, "it");
        assert!(c.decls.iter().all(|d| d.notes.is_empty()));
    });
}

/// The lemma's `⦃p⦄` is looked up, and with a hole for its body it leaves the side condition to another entry.
#[test]
fn a_where_bound_lemma_is_a_rule_like_a_declared_one() {
    let src = format!(
        "{PRE}
record Pt (n : ℕ) : Type 0 where
  val : ℕ

instance abbrev any_pt : {{n : ℕ}} → Pt n
any_pt = record {{ val = zero }}

mod _ (C : ℕ → Type 0) (t u : ℕ → ℕ) (lc : (y : ℕ) → C y → t y ≡ u y) (n : ℕ) where
  looked-up : ((y : ℕ) → Pt y → C y) × ℕ → (t n ≡ u n) × (t n ≡ u n)
  looked-up all = (rw (lc, c), simp (lc, c))
    where
      c : (y : ℕ) ⦃p : Pt y⦄ → C y
      c y ⦃p⦄ = all.0 y p

  a-hole : ((y : ℕ) → C y) × ℕ → t n ≡ u n
  a-hole all = rw (lc, c, all.0)
    where
      c : (y : ℕ) → C y
      c y = ?
"
    );
    with(&src, |c| {
        admitted(c, "looked-up");
        assert_eq!(verdict(c, "a-hole").0, Status::HasHoles);
    });
}

/// The side is a definition short of an argument, so a λ. A function that is stuck is no instance of it.
#[test]
fn a_side_short_of_an_argument_is_not_found_at_a_stuck_function() {
    let src = format!(
        "{PRE}
abbrev both : {{I A B : Type 0}} → (I → A) → (I → B) → I → A × B
both f g i = (f i, g i)

shut : {{I A B : Type 0}} → (I → A) → (I → B) → I → A × B
shut f g = both f g

law : {{I A B : Type 0}} (f : I → A) (g : I → B) → both f g ≡ shut f g
unfolding shut
law f g = refl

mod _ {{I A B : Type 0}} (f : I → A) (g : I → B) (P : (I → A × B) → Type 0) where
  goal : P (shut f g) → P (both f g)
  goal h = rw law h

  hypothesis : P (both f g) → P (shut f g)
  hypothesis h = rw law at h

  none : (k : I → A × B) → P k → P k
  none k h = rw law h

over : {{I : Type 0}} {{B : I → Type 0}} (f : (i : I) → B i) → both (λ (_ : I). f) (λ i. i) ≡ shut (λ _. f) (λ i. i)
over f = rw law
"
    );
    with(&src, |c| {
        admitted(c, "goal");
        admitted(c, "hypothesis");
        admitted(c, "over");
        assert_eq!(verdict(c, "none").1, Some(EK::RewriteNoOccurrence));
    });
}

/// A listed term whose level has a bound fills an argument at that bound.
#[test]
fn a_listed_term_fills_an_argument_at_the_bound_of_its_level() {
    let src = r#"infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

data N : Type 0 where
  z : N

data P {h ≥ 1} : Type h where
  p0 : P

data Q {ℓ (h ≥ ℓ + 1)} (A : Type ℓ) : Type h where
  q0 : Q A

from {h ≥ 1} : N → P {h}
from n = p0

mod _ (f : N → N) where
  at_the_bound : ((n : N) → P {1} → f n ≡ z) → f z ≡ z
  at_the_bound l = rw (l, p0)

  above : ((n : N) → P {2} → f n ≡ z) → f z ≡ z
  above l = rw (l, p0)

  a_call : ((n : N) → P {1} → f n ≡ z) → f z ≡ z
  a_call l = rw (l, from z)

  over_a_parameter {a} : (A : Type a) → ((n : N) → Q {a, a + 1} A → f n ≡ z) → f z ≡ z
  over_a_parameter A l = rw (l, q0)

  another_type : ((n : N) → Q {0, 1} N → f n ≡ z) → f z ≡ z
  another_type l = rw (l, p0)
"#;
    with(src, |c| {
        for n in ["at_the_bound", "above", "a_call", "over_a_parameter"] {
            admitted(c, n);
        }
        assert_eq!(verdict(c, "another_type").1, Some(EK::RewriteUndetermined));
    });
}

/// A call that has computed stays shut if the side is written in its arguments, also where a type that the match has found binds a variable or is a universe.
#[test]
fn a_call_stays_shut_around_a_side_whose_found_type_binds() {
    let src = format!(
        "{PRE}
data List {{ℓ}} (A : Type ℓ) : Type ℓ where
  nil : List A

size {{ℓ}} : {{A : Type ℓ}} → A → ℕ
size _ = zero

of-a-type {{ℓ}} : (A : Type ℓ) → size (List A) ≡ zero
unfolding size
of-a-type A = refl

abbrev after : (ℕ → ℕ) → ℕ → ℕ → ℕ
after f a = λ x. f (a + x)

mod _ (W : (ℕ → ℕ) → Type 0) (f g : ℕ → ℕ) (m n : ℕ) (e : (h : ℕ → ℕ) (a : ℕ) → after h a ≡ g) (w : W g) where
  pairs : (xs : List (ℕ × ℕ)) → ((A C : Type 0) (ys : List (A × C)) → size ys ≡ m) → W (after f (size xs))
  pairs xs l = rw (l, e) w
  then-simp : (xs : List (ℕ × ℕ)) → ((A C : Type 0) (ys : List (A × C)) → size ys ≡ m) → W (after f (size xs))
  then-simp xs l = rw l (simp e w)
  paths : (xs : List ((i : 𝕀) → ℕ [ i = 0 ↦ suc m | i = 1 ↦ n ]))
    → ((a b : ℕ) (ys : List ((i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ])) → size ys ≡ m) → W (after f (size xs))
  paths xs l = rw (l, e) w
  universe : W (after f (size (List ℕ)))
  universe = rw (of-a-type, e) w
"
    );
    with(&src, |c| {
        for it in ["pairs", "then-simp", "paths", "universe"] {
            admitted(c, it);
        }
    });
}

/// A side that shows its blank only in what a comparison has found is sought last, under a field, a `where`-bound function and a written `_` too.
#[test]
fn a_side_that_a_comparison_has_found_is_sought_last_under_any_head() {
    let src = format!(
        "{PRE}
record Flips (A : Type 0) : Type 0 where
  flip : {{a b : A}} → a ≡ b → b ≡ a

mod _ (C : ℕ → Type 0) (Q : ℕ → ℕ → Type 0) (f : ℕ → ℕ) (m n k : ℕ) (c : (x : ℕ) → C x → f x ≡ m) (E : Flips ℕ) (p : C n) (h : Q (f k) m) where
  a-field : Q (f k) (f n)
  a-field = rw (← E.flip (c _ _), p) h
  a-where : Q (f k) (f n)
  a-where = rw (← fl (c _ _), p) h
    where
      fl : {{a : ℕ}} → a ≡ m → m ≡ a
      fl e = E.flip e
  blanks : ((a b : ℕ) → a ≡ b → b ≡ a) → Q (f k) (f n)
  blanks fl = rw (← fl _ _ (c _ _), p) h
  shown : ((a b : ℕ) → a ≡ b → b ≡ a) → Q (f k) (f n)
  shown fl = rw (← fl (f _) _ (c _ _), p) h
"
    );
    with(&src, |c| {
        for it in ["a-field", "a-where", "blanks"] {
            admitted(c, it);
        }
        assert_eq!(verdict(c, "shown").1, Some(EK::RewriteUndetermined));
    });
}

/// A level that the entry leaves open inside a join is told by the place, for `rw` and for `cc`.
#[test]
fn a_level_inside_a_join_is_found_at_the_place() {
    let src = format!(
        "{PRE}
abbrev As {{a b}} : Type a → Type (a ⊔ (b + 1))
As M = M → Type b

size {{k}} : {{β : Type k}} (op : β → β → β) → β → ℕ
size op x = zero

none {{k}} : {{β : Type k}} (op : β → β → β) (x : β) → size op x ≡ zero
unfolding size
none op x = refl

mod _ {{ℓ}} (M : Type ℓ) where
  both {{p q}} : As {{ℓ, p}} M → As {{ℓ, q}} M → As {{ℓ, ℓ ⊔ p ⊔ q}} M
  both x y = λ m. M × x m × y m

  by-rw {{κ}} : (y : As {{ℓ, ℓ ⊔ κ}} M) → size (both {{ℓ ⊔ κ, ℓ ⊔ κ}}) y ≡ zero
  by-rw y = rw (none both _)

data P {{ℓ}} : Type 0 where
  p : P

F {{a b}} : P {{a}} → ℕ
F x = zero

low {{a}} : (x : P {{a ⊔ 3}}) → F {{a ⊔ 3, a}} x ≡ zero
unfolding F
low x = refl

by-cc : (x : P {{3}}) → F {{3, 1}} x ≡ zero
by-cc x = cc (low _)
"
    );
    with(&src, |c| {
        admitted(c, "by-rw");
        admitted(c, "by-cc");
    });
}

/// A λ of the side is not found at a function by making up what would shorten it: the instance that is written is taken.
#[test]
fn a_lambda_of_the_side_is_not_made_short_to_fit_a_function() {
    let src = format!(
        "{PRE}
mod _ (S : (ℕ → ℕ) → ℕ) (g k : ℕ → ℕ) (r : (ℕ → ℕ) → ℕ) (D : ℕ → ℕ → Type 0)
    (e : (f : ℕ → ℕ) → S (λ x. g (f x)) ≡ r f) where
  later : D (S g) (r k) → D (S g) (S (λ x. g (k x)))
  later h = rw e h

  none : D (r (λ x. x)) zero → D (S g) zero
  none h = rw e h

noted : (G : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ) (k h : ℕ → ℕ) (a b : ℕ)
    → ((c : ℕ) (f : ℕ → ℕ) → G c (λ _. c) (λ y. suc (f y)) ≡ c)
    → G a k (λ y. suc (h y)) ≡ b
    → G a k (λ y. suc (h y)) ≡ G b (λ _. b) (λ y. suc (h y))
noted G k h a b e p = rw e p
"
    );
    with(&src, |c| {
        admitted(c, "later");
        admitted(c, "noted");
        assert_eq!(verdict(c, "none").1, Some(EK::RewriteNoOccurrence));
    });
}

/// A field that a call's own comparison leaves open under a binder is no argument to find, and the refusal can be told.
#[test]
fn a_part_that_is_split_off_under_a_binder_is_not_chosen() {
    let src = format!(
        "{PRE}
record R : Type 0 where
  a : ℕ
  b : ℕ

data W (i : ℕ) (g : ℕ → ℕ) (k : ℕ) : Type 0 where
  w : W i g k

f : ℕ → ℕ
f k = k

l : (i : ℕ) {{k : ℕ}} → W i (λ n. n) k → f k ≡ k
unfolding f
l i x = refl

chosen : (u : ℕ) (s : ℕ → R) (m : ℕ) → W u (λ n. (s n).a) (s zero).b
chosen u s zero = w
chosen u s (suc m) = let e : f u ≡ u = rw (l u, chosen _ _ m) in w

shown : (s : ℕ → (T : Type 0) × (T → T)) → ((a : ℕ) → (s a).0) → (n : ℕ) → f n ≡ n
unfolding f
shown s h n = refl

told : (x : ℕ) (T : ℕ → Type 0) (h : (a : ℕ) → T a) → f x ≡ x
told x T h = rw (shown, h)
"
    );
    with(&src, |c| {
        assert_eq!(verdict(c, "chosen").1, Some(EK::RewriteUndetermined));
        let told = verdict(c, "told").1;
        assert!(
            matches!(told, Some(EK::CannotInfer | EK::RewriteUndetermined)),
            "{told:?}"
        );
    });
}
