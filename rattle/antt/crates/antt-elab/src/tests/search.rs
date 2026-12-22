// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `search L` (spec §4.13), end to end.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = src.to_string();
    antt_terms::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
}

/// (status, first error kind, first error message: what was found and then the advice, as antt prints them) of declaration `n`.
fn verdict(c: &Checked, n: &str) -> (Status, Option<EK>, String) {
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    let first = d.errors.first();
    (
        d.status,
        first.map(|e| e.kind.clone()),
        first
            .map(|e| crate::message::antt_syntax::message(&e.message))
            .unwrap_or_default(),
    )
}

/// The matter of declaration `n`'s first error, as the report writes it.
fn data(c: &Checked, n: &str) -> String {
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    let mut o = serde_json::json!({});
    crate::report::matter_json(&mut o, &d.errors[0].message, &|_| serde_json::Value::Null);
    o.to_string()
}

/// The steps of the own work of `d`'s dearest call, in which its bounds are stated; 0 if the declaration is cheap.
pub(super) fn own_steps(d: &crate::session::DeclReport) -> u64 {
    d.spent
        .as_ref()
        .and_then(|it| it.tactic_calls.first())
        .map_or(0, |it| it.steps)
}

/// How many searches of the kind `form` the refusal of `d` lists as made.
pub(super) fn passes_told(d: &crate::session::DeclReport, form: &str) -> usize {
    let mut o = serde_json::json!({});
    for e in d.errors.iter().take(1) {
        crate::report::matter_json(&mut o, &e.message, &|_| serde_json::Value::Null);
    }
    let passes = o["matter"]["found"]["searched"]["passes"].as_array();
    let made = |it: &&serde_json::Value| it["form"] == form && !it["ended"].is_null();
    passes.into_iter().flatten().filter(made).count()
}

const PRE: &str = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

infix 4 ◌≤◌
data ◌≤◌ : ℕ → ℕ → Type 0 where
  z≤ : (n : ℕ) → zero ≤ n
  s≤ : (m n : ℕ) → m ≤ n → suc m ≤ suc n

≤-zero : (n : ℕ) → zero ≤ n
≤-zero n = z≤ n

≤-suc : (m n : ℕ) → m ≤ n → suc m ≤ suc n
≤-suc m n h = s≤ m n h

≤-refl : (n : ℕ) → n ≤ n
≤-refl zero = z≤ zero
≤-refl (suc n) = s≤ n n (≤-refl n)

≤-step : (m n : ℕ) → m ≤ n → m ≤ suc n
≤-step zero n h = z≤ (suc n)
≤-step (suc m) zero h = elim h [ ]
≤-step (suc m) (suc n) (s≤ _ _ h) = s≤ m (suc n) (≤-step m n h)

≤-trans : (a b c : ℕ) → a ≤ b → b ≤ c → a ≤ c
≤-trans zero b c p q = z≤ c
≤-trans (suc a) zero c p q = elim p [ ]
≤-trans (suc a) (suc b) zero p q = elim q [ ]
≤-trans (suc a) (suc b) (suc c) (s≤ _ _ p) (s≤ _ _ q) = s≤ a c (≤-trans a b c p q)

suc-path : (m n : ℕ) → m ≡ n → suc m ≡ suc n
suc-path m n p = λ i. suc (p i)
"#;

/// What `search` proves: by a hypothesis, by a listed term, by `refl`, by lemmas applied backward (abstract ones too), their
/// premises proved in turn; a function type is entered; a lemma that ends in a path is applied whole; a set's members are rules.
/// A hypothesis counts whether or not it is listed.
#[test]
fn search_proves_by_hypotheses_and_listed_lemmas() {
    let src = format!(
        "{PRE}
by-a-hypothesis : (m n : ℕ) → m ≤ n → m ≤ n
by-a-hypothesis m n h = search m

by-refl : (n : ℕ) → suc n ≡ suc n
by-refl n = search n

one-lemma : (n : ℕ) → n ≤ n
one-lemma n = search ≤-refl

three-deep : (k : ℕ) → k ≤ suc (suc k)
three-deep k = search (≤-step, ≤-refl)

on-a-hypothesis : (m n : ℕ) → m ≤ n → suc m ≤ suc (suc n)
on-a-hypothesis m n h = search (≤-step, ≤-suc)

entered : (m n : ℕ) → m ≤ n → m ≤ suc n
entered = search ≤-step

a-hypothesis-that-is-a-function : (P : ℕ → Type 0) (step : (n : ℕ) → P n → P (suc n)) (base : P zero) → P (suc (suc zero))
a-hypothesis-that-is-a-function P step base = search base

a-path-whole : (m n : ℕ) → m ≡ n → suc (suc m) ≡ suc (suc n)
a-path-whole m n p = search suc-path

a-listed-term : (m n : ℕ) → suc m ≤ suc (suc m)
a-listed-term m n = search (≤-suc, ≤-step m m (≤-refl m))

twice : ℕ → ℕ
twice n = suc n

twice-zero : twice zero ≡ suc zero
unfolding twice
twice-zero = λ _. suc zero

ruleset Twice = (twice-zero, ≤-refl)

a-constant : twice zero ≡ suc zero
a-constant = search twice-zero

a-constant-of-a-set : twice zero ≡ suc zero
a-constant-of-a-set = search Twice

-- a term that is a function is a given and a rule at once: here the given closes the goal, and no note calls the entry idle
a-function-given : (m n : ℕ) → m ≤ n → m ≤ suc n
a-function-given m = search (≤-step m)

ruleset Order = (≤-step, ≤-refl, ≤-suc)

by-a-set : (k : ℕ) → suc k ≤ suc (suc k)
by-a-set k = search Order
"
    );
    with(&src, |c| {
        for n in [
            "by-a-hypothesis",
            "by-refl",
            "one-lemma",
            "three-deep",
            "on-a-hypothesis",
            "entered",
            "a-hypothesis-that-is-a-function",
            "a-path-whole",
            "a-listed-term",
            // (a declared constant is a rule with no premise, a set's member like an entry)
            "a-constant",
            "a-constant-of-a-set",
            "a-function-given",
            "by-a-set",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        let d = (c.decls.iter().find(|d| d.name == "a-function-given")).expect("declared");
        assert!(d.notes.is_empty(), "{:?}", d.notes);
    });
}

/// `search` with no list proves what the hypotheses prove: by one of the goal's type, by `refl`, by one that is a function, its
/// premises proved in turn, and through a function type, whose argument becomes a hypothesis. The bare name is a call at the end
/// of a clause (before a `where` too), before `in`, as the last of a function's arguments and in parentheses. Where a lemma is
/// wanted it is refused, and the refusal says that this call has no list, and how to give it one.
#[test]
fn search_with_no_list_proves_by_the_hypotheses() {
    let src = format!(
        "{PRE}
by-a-hypothesis : (m n : ℕ) → m ≤ n → m ≤ n
by-a-hypothesis m n h = search

by-refl : (n : ℕ) → suc n ≡ suc n
by-refl n = search

by-a-function : (P : ℕ → Type 0) (step : (n : ℕ) → P n → P (suc n)) (base : P zero) → P (suc (suc zero))
by-a-function P step base = search

entered : (P Q : Type 0) → (P → Q) → P → Q
entered P Q = search

the-last-argument : (f : (m n : ℕ) → m ≤ n → ℕ) (m n : ℕ) → m ≤ n → ℕ
the-last-argument f m n h = f m n search

in-parentheses : (f : (m n : ℕ) → m ≤ n → ℕ → ℕ) (m n : ℕ) → m ≤ n → ℕ
in-parentheses f m n h = f m n (search) zero

before-a-where : (m n : ℕ) → m ≤ n → m ≤ n
before-a-where m n h = search
  where
    k : ℕ
    k = zero

in-a-let : (m n : ℕ) → m ≤ n → m ≤ n
in-a-let m n h = let p : m ≤ n = search in p

wants-a-lemma : (n : ℕ) → n ≤ n
wants-a-lemma n = search
"
    );
    with(&src, |c| {
        for n in [
            "by-a-hypothesis",
            "by-refl",
            "by-a-function",
            "entered",
            "the-last-argument",
            "in-parentheses",
            "before-a-where",
            "in-a-let",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        let (s, k, m) = verdict(c, "wants-a-lemma");
        assert_eq!((s, k), (Status::Rejected, Some(EK::NoProofFound)), "{m}");
        assert!(
            m.contains("No hypothesis fits the goal as it stands")
                && m.contains("this `search` has no list")
                && !m.contains("of the list")
                && !m.contains("listed term"),
            "{m}"
        );
    });
}

/// An UNKNOWN (spec §4.13, "`search`"): an argument of a rule that the goal does not show, and on which a premise depends, is settled by the
/// hypothesis or the listed term that closes that premise. If a later premise then fails, the next one that closes it is taken. The premises
/// that are left, which then hold no unknown, are searched for like any goal. No lemma is applied to a premise that holds an unknown. The
/// search with unknowns is made only where the search without them has found nothing.
#[test]
fn search_settles_an_unknown_by_what_closes_a_premise() {
    let src = format!(
        "{PRE}
abbrev middle-term : (a b c : ℕ) → a ≤ b → b ≤ c → a ≤ c
middle-term a b c p q = search ≤-trans

what-was-found : (a b c : ℕ) (p : a ≤ b) (q : b ≤ c) → middle-term a b c p q ≡ ≤-trans a b c p q
what-was-found a b c p q = λ _. ≤-trans a b c p q

-- the innermost hypothesis that closes the first premise, `r`, leaves the second unproved: `p` is taken next
abbrev goes-back : (a b d c : ℕ) → a ≤ b → b ≤ c → a ≤ d → a ≤ c
goes-back a b d c p q r = search ≤-trans

by-the-second : (a b d c : ℕ) (p : a ≤ b) (q : b ≤ c) (r : a ≤ d) → goes-back a b d c p q r ≡ ≤-trans a b c p q
by-the-second a b d c p q r = λ _. ≤-trans a b c p q

a-listed-term : (a b c : ℕ) → ((x : ℕ) → x ≤ b) → b ≤ c → a ≤ c
a-listed-term a b c f q = search (≤-trans, f a)

≤-two : (n : ℕ) → n ≤ suc (suc n)
≤-two n = ≤-step n (suc n) (≤-step n n (≤-refl n))

then-by-a-lemma : (a b : ℕ) → a ≤ b → a ≤ suc (suc b)
then-by-a-lemma a b p = search (≤-trans, ≤-two)

a-hypothesis-is-the-rule : (P : ℕ → Type 0) (Q : Type 0) (f : (n : ℕ) → P n → Q) (k : ℕ) → P k → Q
a-hypothesis-is-the-rule P Q f k h = search

two-at-once : (R : ℕ → ℕ → Type 0) (Q : Type 0) (f : (m n : ℕ) → R m n → Q) (a b : ℕ) → R a b → Q
two-at-once R Q f a b h = search

one-after-the-other : (P S : ℕ → Type 0) (Q : Type 0) (f : (m n : ℕ) → P m → S n → Q) (a b : ℕ) → P a → S b → Q
one-after-the-other P S Q f a b h g = search

-- the later of two is settled first
out-of-order : (P S : ℕ → Type 0) (Q : Type 0) (f : (m n : ℕ) → S n → P m → Q) (a b : ℕ) → P a → S b → Q
out-of-order P S Q f a b h g = search

-- `Bound b a` does not depend on `b`, by computing, though it mentions it: it is proved, by a lemma, once `p` has settled `b`
abbrev Bound : ℕ → ℕ → Type 0
Bound limit m = m ≤ m

bound-by : (limit m : ℕ) → Bound limit m
bound-by limit m = ≤-refl m

bounded-trans : (a b c : ℕ) → Bound b a → a ≤ b → b ≤ c → a ≤ c
bounded-trans a b c _ p q = ≤-trans a b c p q

a-premise-that-drops-it : (a b c : ℕ) → a ≤ b → b ≤ c → a ≤ c
a-premise-that-drops-it a b c p q = search (bound-by, bounded-trans)

-- what is proved without an unknown keeps its proof, though one through `≤-trans` is shallower
abbrev as-before : (a b c : ℕ) → a ≤ b → b ≤ suc (suc c) → a ≤ c → a ≤ suc (suc c)
as-before a b c p q r = search (≤-step, ≤-trans)

by-the-steps : (a b c : ℕ) (p : a ≤ b) (q : b ≤ suc (suc c)) (r : a ≤ c) → as-before a b c p q r ≡ ≤-step a (suc c) (≤-step a c r)
by-the-steps a b c p q r = λ _. ≤-step a (suc c) (≤-step a c r)

≤-next : (n : ℕ) → n ≤ suc n
≤-next n = ≤-step n n (≤-refl n)

-- nothing closes `a ≤ ?`; `h` closes `? ≤ c`, and `a ≤ suc a` is then a goal like any other
the-second-premise-settles-it : (a c : ℕ) → suc a ≤ c → a ≤ c
the-second-premise-settles-it a c h = search (≤-trans, ≤-next)

-- a listed constant closes a premise as any listed term does
one≤two : suc zero ≤ suc (suc zero)
one≤two = ≤-next (suc zero)

two≤three : suc (suc zero) ≤ suc (suc (suc zero))
two≤three = ≤-next (suc (suc zero))

by-constants : suc zero ≤ suc (suc (suc zero))
by-constants = search (≤-trans, one≤two, two≤three)

-- a hypothesis comes before a listed constant, as at a goal
abbrev the-hypothesis-first : suc zero ≤ suc (suc zero) → suc (suc zero) ≤ suc (suc (suc zero)) → suc zero ≤ suc (suc (suc zero))
the-hypothesis-first h q = search (≤-trans, one≤two)

by-the-hypothesis : (h : suc zero ≤ suc (suc zero)) (q : suc (suc zero) ≤ suc (suc (suc zero))) → the-hypothesis-first h q ≡ ≤-trans (suc zero) (suc (suc zero)) (suc (suc (suc zero))) h q
by-the-hypothesis h q = λ _. ≤-trans (suc zero) (suc (suc zero)) (suc (suc (suc zero))) h q

-- it would be proved if `≤-next` were applied at `a ≤ ?`
no-lemma-at-an-unknown : (a : ℕ) → a ≤ suc (suc a)
no-lemma-at-an-unknown a = search (≤-trans, ≤-next)

-- a premise that is the unknown itself would be closed by anything
nothing-is-guessed : (Q : Type 0) (f : (A : Type 0) → A → Q) → ℕ → Q
nothing-is-guessed Q f n = search
"
    );
    with(&src, |c| {
        for n in [
            "middle-term",
            "what-was-found",
            "goes-back",
            "by-the-second",
            "a-listed-term",
            "then-by-a-lemma",
            "a-hypothesis-is-the-rule",
            "two-at-once",
            "one-after-the-other",
            "out-of-order",
            "the-second-premise-settles-it",
            "by-constants",
            "the-hypothesis-first",
            "by-the-hypothesis",
            "a-premise-that-drops-it",
            "as-before",
            "by-the-steps",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        // (the constant closed a premise in no proof: a note says that it was of no use)
        let d = (c.decls.iter().find(|d| d.name == "the-hypothesis-first")).expect("declared");
        assert!(
            (d.notes.iter()).any(|(_, m)| m.contains("`search` made no use of `one≤two`")),
            "{:?}",
            d.notes
        );
        for n in ["no-lemma-at-an-unknown", "nothing-is-guessed"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::NoProofFound)),
                "{n}: {m}"
            );
        }
    });
}

#[test]
fn a_level_that_only_a_premise_shows_is_settled_by_what_closes_it() {
    let src = format!(
        "{PRE}
axiom As {{κ}} : Type (κ + 1)

axiom Ent {{α β}} : As {{α}} → As {{β}} → Type (α ⊔ β)

axiom via {{α β γ}} : (P : As {{α}}) (Q : As {{β}}) (R : As {{γ}}) → Ent P Q → Ent Q R → Ent P R

the-middle {{κ}} : (P R : As {{0}}) (Q : As {{κ}}) → Ent P Q → Ent Q R → Ent P R
the-middle P R Q h k = search via

goes-back {{κ}} : (P R : As {{0}}) (Q : As {{1}}) (S : As {{κ}}) → Ent P Q → Ent Q R → Ent P S → Ent P R
goes-back P R Q S h k j = search via

twice {{κ}} : (P S : As {{0}}) (Q : As {{1}}) (R : As {{κ}}) → Ent P Q → Ent Q R → Ent R S → Ent P S
twice P S Q R h k j = search via

by-grw {{κ}} : (P Q R : As {{κ}}) → Ent P Q → Ent Q R → Ent P R
by-grw P Q R h k = grw (h, via) k

axiom and {{α β}} : As {{α}} → As {{β}} → As {{α ⊔ β}}

axiom and-mono {{α β γ δ}} : (P : As {{α}}) (P' : As {{β}}) (Q : As {{γ}}) (Q' : As {{δ}}) → Ent P P' → Ent Q Q' → Ent (and P Q) (and P' Q')

axiom same {{α}} : (P : As {{α}}) → Ent P P

under-a-congruence {{κ}} : (P Q : As {{κ}}) (R : As {{1}}) → Ent P Q → Ent (and P R) (and Q R)
under-a-congruence P Q R h = grw (h, via, and-mono, same)

axiom top {{κ}} : As {{κ}}

axiom Good : ℕ → Type 0

axiom good {{κ}} : (n : ℕ) → Ent (top {{κ}}) (top {{κ}}) → Good n

no-term-is-open {{κ}} : Ent (top {{κ}}) (top {{κ}}) → Good zero
no-term-is-open h = search good

axiom Fixes {{κ}} : (ℕ → ℕ) → Type 0

axiom fixes {{μ ν}} : Fixes {{μ ⊔ ν}} (λ y. y)

in-a-join {{κ}} : Fixes {{κ}} (λ y. y)
in-a-join = search fixes

axiom equal {{α}} : (A : Type α) (x y : A) → x ≡ y → Good (suc zero) → Good zero

by-a-type {{κ}} : (P Q : As {{κ}}) → P ≡ Q → Good (suc zero) → Good zero
by-a-type P Q e g = search equal

data Box {{κ}} : Type κ where
  box : ℕ → Box

axiom boxed {{κ}} : (x : ℕ) → ◌≡◌ {{A = Box {{κ}}}} (box zero) (box x) → Good zero

refl-tells-no-level : Good zero
refl-tells-no-level = search boxed

nothing-closes-it {{κ}} : Ent (top {{κ}}) (top {{0}}) → Good zero
nothing-closes-it h = search good
"
    );
    with(&src, |c| {
        for n in "the-middle goes-back twice by-grw under-a-congruence in-a-join by-a-type no-term-is-open"
            .split(' ')
        {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        let (status, kind, said) = verdict(c, "refl-tells-no-level");
        assert!(
            status == Status::Admitted || kind == Some(EK::NoProofFound),
            "{said}"
        );
        let (_, kind, said) = verdict(c, "nothing-closes-it");
        assert_eq!(kind, Some(EK::NoProofFound));
        assert!(said.contains("left unproved: `good`"), "{said}");
    });
}

/// The hypotheses are what the author could write where `search` stands, the last bound in the text first. The
/// right-hand side of a clause that matches is read twice, in two kernel contexts, and both readings find one proof.
#[test]
fn the_hypotheses_are_what_the_author_could_write() {
    let src = format!(
        "{PRE}
data One (A : Type 0) : Type 0 where
  one : A → One A

data T : ℕ → Type 0 where
  tz : T zero
  ts : (n : ℕ) → T n → T (suc n)

-- at the compiler's leaf `q` is bound again after the field `p`
abbrev the-last-in-the-text : (a b : ℕ) → a ≤ b → One (a ≤ b) → a ≤ b
the-last-in-the-text a b q (one p) = search

it-is-p : (a b : ℕ) (q p : a ≤ b) → the-last-in-the-text a b q (one p) ≡ p
it-is-p a b q p = λ _. p

abbrev the-last-again : (a b : ℕ) → One (a ≤ b) → a ≤ b → a ≤ b
the-last-again a b (one p) q = search

it-is-q : (a b : ℕ) (p q : a ≤ b) → the-last-again a b (one p) q ≡ q
it-is-q a b p q = λ _. q

-- the induction hypothesis has no name here
abbrev not-the-hypothesis : ℕ → ℕ
not-the-hypothesis zero = zero
not-the-hypothesis (suc n) = search

it-is-n : (n : ℕ) → not-the-hypothesis (suc n) ≡ n
it-is-n n = λ _. n

-- here it has one
named : (n : ℕ) → T n
named = elim [ zero ↦ tz | suc (n → ih) ↦ ts n (search) ]

-- `search` writes no recursive call
no-recursive-call : (n : ℕ) → T n
no-recursive-call zero = tz
no-recursive-call (suc n) = ts n (search)

-- a variable that is bound as `_`, and one that another of its name hides
blank : (a b : ℕ) → a ≤ b → a ≤ b
blank a b _ = search

hidden : (a b : ℕ) → a ≤ b → ℕ → a ≤ b
hidden a b p = λ p. search

-- an implicit argument that the text does not bind, and one that it binds
unbound : {{n : ℕ}} → T n → ℕ
unbound t = search

bound : {{n : ℕ}} → T n → ℕ
bound {{n = n}} t = search

-- the scrutinee of an `elim` may not be written in its cases
scrutinee : ℕ → ℕ
scrutinee b = elim b [ zero ↦ search | suc _ ↦ zero ]

-- a `where`-bound function is no variable
helper : (a : ℕ) → ℕ → a ≤ a
helper a zero = ≤-refl a
helper a (suc n) = search
  where
    r : a ≤ a
    r = ≤-refl a

-- what `search` has entered counts, whatever it is called
entered : (a b : ℕ) → a ≤ b → a ≤ b
entered a b = search
"
    );
    with(&src, |c| {
        for n in [
            "the-last-in-the-text",
            "it-is-p",
            "the-last-again",
            "it-is-q",
            "not-the-hypothesis",
            "it-is-n",
            "named",
            "bound",
            "entered",
        ] {
            let (s, _, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {m}");
        }
        for n in [
            "no-recursive-call",
            "blank",
            "hidden",
            "unbound",
            "scrutinee",
            "helper",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::NoProofFound)),
                "{n}: {m}"
            );
            // (the refusal says what counts)
            assert!(
                m.contains("the hypotheses, which are the variables that can be written where the call stands"),
                "{n}: {m}"
            );
        }
    });
}

/// A hypothesis whose match with a premise settles no unknown is not compared with it. The matcher's first reading takes two Πs for a fit
/// unread, so every function-typed hypothesis would be compared with every premise that shows its unknown under a binder, at each rule
/// that fits, and no count bounds that. Here a call that fails: three such premises, twelve such hypotheses, and three rules
/// `Q → Q` on which the count is spent. (It takes 142,980 steps; compared, it took 347,577; the search without unknowns alone takes 58,629.)
#[test]
fn a_closer_that_settles_no_unknown_is_not_compared() {
    let hyps = |of: &dyn Fn(usize) -> String| (0..12).map(of).collect::<Vec<_>>().join(" ");
    let src = format!(
        "{PRE}
data Holds (A : Type 0) : A → Type 0 where
  mk : (a : A) → Holds A a

dear : (Q : Type 0) (f0 f1 f2 : ℕ → ℕ → ℕ) (t : (b : ℕ) → ((x : ℕ) → Holds ℕ (f0 x b)) → ((x : ℕ) → Holds ℕ (f1 x b)) → ((x : ℕ) → Holds ℕ (f2 x b)) → Q) (g0 g1 g2 : Q → Q) {} → Q
dear Q f0 f1 f2 t g0 g1 g2 {} = search
",
        hyps(&|n| format!("(h{n} : (x : ℕ) → Holds ℕ (f{} x x))", n % 3)),
        hyps(&|n| format!("h{n}")),
    );
    with(&src, |c| {
        let (s, k, m) = verdict(c, "dear");
        assert_eq!((s, k), (Status::Rejected, Some(EK::NoProofFound)), "{m}");
        let d = (c.decls.iter().find(|d| d.name == "dear")).expect("declared");
        assert!(d.steps.elaboration < 200_000, "{}", d.steps.elaboration);
    });
}

/// What it refuses, and what the refusal tells: that every way was tried, or the bound that was met; and the rules that fit the
/// goal. A lemma with an argument that its conclusion does not show (transitivity's middle term) fits, and fails if nothing at hand shows that argument. `←` stands
/// only on an entry that ends in a path. The name is `Prim`'s, and a file's own `search` shadows it.
#[test]
fn what_search_refuses() {
    let src = format!(
        "{PRE}
nothing-fits : (m n : ℕ) → m ≤ n
nothing-fits m n = search ≤-refl

a-premise-fails : (m n : ℕ) → m ≤ suc n
a-premise-fails m n = search ≤-step

too-deep : (k : ℕ) → k ≤ suc (suc (suc (suc (suc k))))
too-deep k = search (≤-step, ≤-refl)

nothing-shows-the-middle-term : (a c : ℕ) → a ≤ c
nothing-shows-the-middle-term a c = search ≤-trans

many : (P : ℕ → Type 0) (f : ℕ → ℕ → ℕ → ℕ) (a b c d e : ℕ) (s : (n : ℕ) → P (f a n n) → P n) (t : (n : ℕ) → P (f b n n) → P n)
    (u : (n : ℕ) → P (f c n n) → P n) (v : (n : ℕ) → P (f d n n) → P n) (w : (n : ℕ) → P (f e n n) → P n) → P a
many P f a b c d e s t u v w = search s

-- six points, each `≤` each other, none `≤ c`: every field that closes `… ≤ ?` leads on to five more
many-ways : (a b d e f g c : ℕ) → (a ≤ b) × (a ≤ d) × (a ≤ e) × (a ≤ f) × (a ≤ g) × (b ≤ a) × (b ≤ d) × (b ≤ e) × (b ≤ f) × (b ≤ g) × (d ≤ a) × (d ≤ b) × (d ≤ e) × (d ≤ f) × (d ≤ g) × (e ≤ a) × (e ≤ b) × (e ≤ d) × (e ≤ f) × (e ≤ g) × (f ≤ a) × (f ≤ b) × (f ≤ d) × (f ≤ e) × (f ≤ g) × (g ≤ a) × (g ≤ b) × (g ≤ d) × (g ≤ e) × (g ≤ f) → a ≤ c
many-ways a b d e f g c h = search ≤-trans

turned : (n : ℕ) → n ≤ n
turned n = search (← ≤-refl)

-- the two ends convert at the start of the line of types, and the constant path is still ill typed
over-a-line : (n : ℕ) (p : n ≡ n) (P : ℕ → Type 0) (x : P n) → (i : 𝕀) → P (p i) [ i = 0 ↦ x | i = 1 ↦ x ]
over-a-line n p P x = search x

-- there is no `Prop`: a goal that is data is proved like any other, and a note tells of the entry that was of no use
data-too : (m n : ℕ) → ℕ
data-too m n = search ≤-refl

-- in a signature the term found is part of what others read: a note shows it
abbrev Fam : (n : ℕ) → n ≤ suc n → Type 0
Fam n _ = ℕ

in-a-signature : (n : ℕ) → Fam n (search (≤-step, ≤-refl))
in-a-signature n = n

data Box : Type 0 where
  box : (n : ℕ) → Fam n (search (≤-step, ≤-refl)) → Box

record Rec : Type 0 where
  size : ℕ
  held : Fam size (search (≤-step, ≤-refl))

in-a-body : (n : ℕ) → n ≤ suc n
in-a-body n = search (≤-step, ≤-refl)

-- others compute with the body of an `abbrev`, its `where`-bound functions included: there too a note shows the term found
abbrev in-an-abbrev : (n : ℕ) → n ≤ suc n
in-an-abbrev n = search (≤-step, ≤-refl)

abbrev under-an-abbrev : (n : ℕ) → n ≤ suc n
under-an-abbrev n = go
  where
    go : n ≤ suc n
    go = search (≤-step, ≤-refl)

-- (a call in the signature of an `abbrev` gets the note for signatures)
abbrev an-abbrevs-signature : (n : ℕ) → Fam n (search (≤-step, ≤-refl))
an-abbrevs-signature n = n

-- the mark of a `mutual` block stands on the block
mutual
  data E : Type 0 where
    ez : E
    es : O → E
  data O : Type 0 where
    os : E → O

abbrev mutual
  in-an-abbrev-block : E → zero ≤ suc zero
  in-an-abbrev-block ez = search (≤-step, ≤-refl)
  in-an-abbrev-block (es o) = its-twin o
  its-twin : O → zero ≤ suc zero
  its-twin (os e) = in-an-abbrev-block e

mutual
  in-an-abstract-block : E → zero ≤ suc zero
  in-an-abstract-block ez = search (≤-step, ≤-refl)
  in-an-abstract-block (es o) = the-other o
  the-other : O → zero ≤ suc zero
  the-other (os e) = in-an-abstract-block e

by-its-full-name : (n : ℕ) → n ≤ n
by-its-full-name n = Prim.search ≤-refl
"
    );
    with(&src, |c| {
        let refused = |n: &str| {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::NoProofFound)),
                "{n}: {m}"
            );
            m
        };
        let m = refused("nothing-fits");
        assert!(
            m.contains("A deeper search would find nothing either")
                && m.contains("No hypothesis and no lemma of the list was found to fit the goal"),
            "{m}"
        );
        let m = refused("a-premise-fails");
        assert!(
            m.contains("A deeper search would find nothing either")
                && m.contains("a premise of each was left unproved: `≤-step`"),
            "{m}"
        );
        assert!(
            refused("too-deep").contains("stopped 5 lemmas deep"),
            "{}",
            refused("too-deep")
        );
        let m = refused("nothing-shows-the-middle-term");
        assert!(
            m.contains("A deeper search would find nothing either")
                && m.contains("a premise of each was left unproved: `≤-trans`")
                && m.contains("list the lemma for that premise with its arguments"),
            "{m}"
        );
        refused("over-a-line");
        let (s, k, m) = verdict(c, "data-too");
        assert_eq!(s, Status::Admitted, "{k:?} {m}");
        let d = (c.decls.iter().find(|d| d.name == "data-too")).expect("declared");
        assert!(
            (d.notes.iter()).any(|(_, m)| m.contains("`search` made no use of `≤-refl`")),
            "{:?}",
            d.notes
        );
        assert!(
            refused("many").contains("stopped after 1000 lemmas had fitted"),
            "{}",
            refused("many")
        );
        let m = refused("many-ways");
        assert!(
            m.contains("its count of 1000 was spent: each lemma that fits takes 1")
                && m.contains("takes 10"),
            "{m}"
        );
        const SIGNATURE: &str = "`search` stands in a signature";
        const ABBREV: &str = "`search` stands in the body of an `abbrev`";
        for (n, found) in [
            ("in-a-signature", Some((SIGNATURE, "≤-step n n (≤-refl n)"))),
            ("Box", Some((SIGNATURE, "≤-step n n (≤-refl n)"))),
            ("Rec", Some((SIGNATURE, "≤-step size size (≤-refl size)"))),
            ("in-a-body", None),
            ("in-an-abbrev", Some((ABBREV, "≤-step n n (≤-refl n)"))),
            ("under-an-abbrev", Some((ABBREV, "≤-step n n (≤-refl n)"))),
            (
                "an-abbrevs-signature",
                Some((SIGNATURE, "≤-step n n (≤-refl n)")),
            ),
            ("in-an-abbrev-block", Some((ABBREV, "≤-step"))),
            ("its-twin", None),
            ("in-an-abstract-block", None),
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
            let d = (c.decls.iter().find(|d| d.name == n)).expect("declared");
            let told: Vec<&str> = (d.notes.iter().map(|(_, m)| m.as_str()))
                .filter(|m| m.contains("`search` stands in"))
                .collect();
            match (found, &told[..]) {
                (Some((place, found)), [m]) => {
                    assert!(m.contains(place) && m.contains(found), "{n}: {m}")
                }
                (None, []) => {}
                _ => panic!("{n}: {told:?}"),
            }
        }
        let (s, k, m) = verdict(c, "turned");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNeedsPath)),
            "{m}"
        );
        let (s, k, m) = verdict(c, "by-its-full-name");
        assert_eq!(s, Status::Admitted, "{k:?} {m}");
    });
}

/// A hypothesis or a listed term that is a record or a pair is read by its fields, and theirs, where nothing else proves the goal:
/// a field closes a goal and proves a lemma's premise. One that is a function closes a goal of its own type, and is no
/// rule unless it is listed. What is proved without the fields keeps its proof.
#[test]
fn a_records_fields_are_hypotheses_in_a_last_pass() {
    let src = format!(
        "{PRE}
record Earlier : Type 0 where
  i : ℕ
  low : zero ≤ i
  up : (n : ℕ) → i ≤ n → i ≤ suc n

record Later : Type 0 where
  before : Earlier
  j : ℕ
  grew : before.i ≤ j

a-field : (c : Later) → c.before.i ≤ c.j
a-field c = search

a-field-of-a-field : (c : Later) → zero ≤ c.before.i
a-field-of-a-field c = search

a-premise : (c : Later) → suc c.before.i ≤ suc c.j
a-premise c = search ≤-suc

-- a field that is a function: no rule by itself; a rule where it is listed; and it closes a goal of its own type
no-rule-by-itself : (c : Later) → c.before.i ≤ suc c.j
no-rule-by-itself c = search

a-rule-where-it-is-listed : (c : Later) → c.before.i ≤ suc c.j
a-rule-where-it-is-listed c = search c.before.up

a-function-field-closes : (c : Later) → (n : ℕ) → c.before.i ≤ n → c.before.i ≤ suc n
a-function-field-closes c = search

a-pair : (m n : ℕ) → (m ≤ n) × (n ≤ m) → n ≤ m
a-pair m n h = search

a-listed-record : (c : Later) (f : Later → Earlier) → zero ≤ (f c).i
a-listed-record c f = search (f c)

-- the hypothesis, and not the field of the same type
abbrev kept : (c : Later) → c.before.i ≤ c.j → c.before.i ≤ c.j
kept c h = search

it-is-h : (c : Later) (h : c.before.i ≤ c.j) → kept c h ≡ h
it-is-h c h = λ _. h

-- the first search's lemma, and not the field `low`, which is shallower
abbrev by-the-lemma : (c : Later) → zero ≤ c.before.i
by-the-lemma c = search ≤-zero

it-is-the-lemma : (c : Later) → by-the-lemma c ≡ ≤-zero c.before.i
it-is-the-lemma c = λ _. ≤-zero c.before.i

-- a clause that matches is read twice: one proof, the last bound in the text first
data One (A : Type 0) : Type 0 where
  one : A → One A

abbrev twice : (a b : ℕ) → ℕ × (a ≤ b) → One (ℕ × (a ≤ b)) → a ≤ b
twice a b q (one p) = search

it-is-p : (a b : ℕ) (q p : ℕ × (a ≤ b)) → twice a b q (one p) ≡ p.1
it-is-p a b q p = λ _. p.1

-- `refl` closes a premise before a field does
record Loop : Type 0 where
  x : ℕ
  round : x ≡ x
  low : zero ≤ x

data Done : ℕ → Type 0 where
  done : (a : ℕ) → Done a

needs : (a : ℕ) → a ≡ a → zero ≤ a → Done a
needs a _ _ = done a

abbrev by-the-loop : (c : Loop) → Done c.x
by-the-loop c = search needs

it-is-refl : (c : Loop) → by-the-loop c ≡ needs c.x (λ _. c.x) c.low
it-is-refl c = λ _. needs c.x (λ _. c.x) c.low

-- a record that is listed and is a hypothesis too is walked once
listed-and-in-reach : (c : Later) → c.j ≤ c.before.i
listed-and-in-reach c = search c

none : (c : Later) → c.j ≤ c.before.i
none c = search
"
    );
    with(&src, |c| {
        for n in [
            "a-field",
            "a-field-of-a-field",
            "a-premise",
            "a-rule-where-it-is-listed",
            "a-function-field-closes",
            "a-pair",
            "a-listed-record",
            "kept",
            "it-is-h",
            "by-the-lemma",
            "it-is-the-lemma",
            "twice",
            "it-is-p",
            "by-the-loop",
            "it-is-refl",
        ] {
            assert_eq!(
                verdict(c, n).0,
                Status::Admitted,
                "{n}: {:?}",
                verdict(c, n)
            );
        }
        let (status, kind, said) = verdict(c, "none");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::NoProofFound)),
            "{said}"
        );
        assert!(data(c, "none").contains(r#""tried":6}"#));
        let (status, kind, _) = verdict(c, "no-rule-by-itself");
        assert_eq!((status, kind), (Status::Rejected, Some(EK::NoProofFound)));
        assert!(data(c, "listed-and-in-reach").contains(r#""tried":6}"#));
        // (no note says that the listed record was of no use)
        let notes: Vec<String> = (c.decls.iter().filter(|d| d.name == "a-listed-record"))
            .flat_map(|d| d.notes.iter().map(|(_, m)| m.to_string()))
            .collect();
        assert!(
            notes.iter().all(|n| !n.contains("made no use of")),
            "{notes:?}"
        );
    });
}

/// What the walk could not look into is told: a definition that does not unfold where the call stands.
#[test]
fn a_seal_that_stops_the_walk_is_named() {
    let src = format!(
        "{PRE}
Both : ℕ → ℕ → Type 0
Both m n = (m ≤ n) × (n ≤ m)

sealed : (m n : ℕ) → Both m n → n ≤ m
sealed m n h = search

opened : (m n : ℕ) → Both m n → n ≤ m
unfolding Both
opened m n h = search
"
    );
    with(&src, |c| {
        assert_eq!(
            verdict(c, "opened").0,
            Status::Admitted,
            "{:?}",
            verdict(c, "opened")
        );
        let (status, _, said) = verdict(c, "sealed");
        assert_eq!(status, Status::Rejected, "{said}");
        assert!(
            said.contains(
                "It could not look into what is stated by `Both`, which does not unfold here; what is tried: "
            ),
            "{said}"
        );
    });
}

/// Where to see what the fields say, or to hold them against the goal, takes much computing, the last search breaks off in words, and not at
/// the task's step limit. The size of the bound is held: a call takes no more than a few times its count. What is proved
/// without the fields is not touched. Fields that are functions, and end in what is dear to compute, cost nothing: no field is a rule, so
/// what they end in is never asked for.
#[test]
fn the_search_with_the_fields_breaks_off() {
    let dear = |n: usize, ty: &dyn Fn(String) -> String| -> String {
        (0..n)
            .map(|i| {
                format!(
                    "  f{i} : {}\n",
                    ty(format!("{}many{}", "(suc ".repeat(i), ")".repeat(i)))
                )
            })
            .collect()
    };
    let src = format!(
        "{PRE}
abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

-- 2 ^ 20
abbrev many : ℕ
many = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero))))))))))))))))))))

-- a type that is seen only after `n` steps of computing
abbrev After : ℕ → ℕ → Type 0
After zero m = zero ≤ m
After (suc n) m = After n m

record Dear : Type 0 where
  a : ℕ
{}  last : suc zero ≤ suc a

in-the-walk : (c : Dear) → suc zero ≤ suc c.a
in-the-walk c = search

untouched : (c : Dear) → suc zero ≤ suc c.a → suc zero ≤ suc c.a
untouched c h = search

record DearFunctions : Type 0 where
  a : ℕ
{}  last : suc zero ≤ suc a

dear-functions : (c : DearFunctions) → suc (suc zero) ≤ suc c.a
dear-functions c = search

-- The one field is cheap to see and dear to hold against the goal: two numerals that differ at the far end. That one comparison overruns
-- the count, and the search breaks off at the next look. (That is the look before the listed lemma is tried. Were it not there, the one
-- before the field is held against the lemma's premise would do the same: no test tells the two apart.)
data Wrap : ℕ → Type 0 where
  wrap : (n : ℕ) → Wrap n

data Never : ℕ → Type 0 where

by-never : (n : ℕ) → Never n → Wrap n
by-never n _ = wrap n

record DearToCompare : Type 0 where
  w : Wrap (suc many)

before-a-rule : (c : DearToCompare) → Wrap many
before-a-rule c = search by-never
",
        dear(64, &|n| format!("After {n} (suc a)")),
        dear(64, &|n| format!("(m : ℕ) → After {n} (suc m)")),
    );
    with(&src, |c| {
        assert_eq!(
            verdict(c, "untouched").0,
            Status::Admitted,
            "{:?}",
            verdict(c, "untouched")
        );
        {
            let (status, kind, said) = verdict(c, "dear-functions");
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::NoProofFound)),
                "{said}"
            );
            assert!(data(c, "dear-functions").contains(r#""tried":66}"#));
            let d = (c.decls.iter().find(|d| d.name == "dear-functions")).expect("a report");
            assert!(
                d.steps.elaboration < 100_000,
                "{} steps",
                d.steps.elaboration
            );
        }
        for n in ["in-the-walk", "before-a-rule"] {
            let (status, kind, said) = verdict(c, n);
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::NoProofFound)),
                "{n}: {said}"
            );
            assert!(
                said.contains("The search with them broke off: it may take 1000000 steps"),
                "{n}: {said}"
            );
            assert!(
                !said.contains("lemmas had fitted") && !said.contains("steps of computing"),
                "{n}: {said}"
            );
            let d = (c.decls.iter().find(|d| d.name == n)).expect("a report");
            assert!(own_steps(d) < 6_000_000, "{n}: {} steps", own_steps(d));
        }
    });
}

/// The work of one call of a tactic has a ceiling in steps. A trial that computes without end in sight ends the call in
/// words, and not the declaration at the task's step limit: the refusal is the call's, names it and its place, and is no "could not
/// tell". The terms that the user wrote inside a call are not the call's work.
#[test]
fn a_call_whose_work_runs_away_breaks_off_in_words() {
    let src = format!(
        "{PRE}
abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

-- 2 ^ 21
abbrev big : ℕ
big = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero)))))))))))))))))))))

-- 2 ^ 27
abbrev many : ℕ
many = dbl (dbl (dbl (dbl (dbl (dbl big)))))

-- its head form takes as many turns as its argument is large
abbrev spin : ℕ → ℕ
spin zero = suc zero
spin (suc n) = spin n

data Q : ℕ → Type 0 where
  q : (n : ℕ) → Q (suc n)

data Rm : ℕ → Type 0 where
  rm : (m : ℕ) → Rm m

q-suc : (n : ℕ) → Q (suc n)
q-suc n = q n

-- two premises: only a field closes the first, and the second's goal holds what is dear to compute
step : (m : ℕ) → zero ≤ zero → Q (spin m) → Rm m
step m _ _ = rm m

record Facts : Type 0 where
  low : zero ≤ zero

-- a listed lemma is matched against a goal that computes: reached through a field, and with the field listed
through-a-field : (c : Facts) → Rm many
through-a-field c = search (step, q-suc)

with-the-field-listed : (c : Facts) → Rm many
with-the-field-listed c = search (step, q-suc, c.low)

of-type : (A : Type 0) → A → A
of-type A a = a

-- a call inside a call's text: the inner one breaks off (that it is the one named: `crates/antt/tests/cli_a_call_breaks_off.rs`)
the-inner-call : Q (spin many)
the-inner-call = search (of-type (Q (spin many)) (search q-suc))

-- by clauses, which are read before they are compiled
by-clauses : ℕ → Q (spin many)
by-clauses zero = search q-suc
by-clauses (suc n) = by-clauses n

-- in a block of functions, whose task is another
mutual
  data Ev : Type 0 where
    ez : Ev
    es : Od → Ev
  data Od : Type 0 where
    os : Ev → Od

mutual
  in-a-block : Ev → Q (spin many)
  in-a-block ez = search q-suc
  in-a-block (es o) = the-other o
  the-other : Od → Q (spin many)
  the-other (os e) = in-a-block e

data Ok : ℕ → Type 0 where
  ok : Ok (suc zero)

second : (A : Type 0) → A → Ok (suc zero)
second A a = ok

-- the entry takes many steps to elaborate: it is the user's text, and is not counted
a-dear-entry : Ok (suc zero)
a-dear-entry = search (second (Ok (spin big)) ok)

-- computes to `suc zero`, dearly, and only once its argument is known
abbrev dear : ℕ → ℕ
dear zero = zero
dear (suc n) = spin big

g : ℕ → ℕ
g n = n

-- `ok`'s type waits for the `_`. `rw`'s match settles that, and the comparison is run again in the middle of `rw`'s work: it is the user's text
a-comparison-that-waited : (h : (k : ℕ) → Ok (dear k) → g k ≡ zero) → Rm zero → Rm (g (suc zero))
a-comparison-that-waited h t = rw (h _ ok) t

data Same : ℕ → ℕ → Type 0 where
  same : (n : ℕ) → Same n n

-- stuck on its argument, and cheap once that is known
abbrev cheap : ℕ → ℕ
cheap zero = suc zero
cheap (suc n) = suc zero

both : (k : ℕ) → Ok (cheap k) → Same k zero → (A : Type 0) → A → Ok (suc zero)
both k a s A x = ok

-- The two nest. Inside the entry the first `ok` waits for the `_`; `same zero` settles that, and the comparison is run again and ends. The rest of the
-- entry is still the user's text: the last `ok` computes `spin big`.
a-comparison-that-waited-inside-an-entry : Ok (suc zero)
a-comparison-that-waited-inside-an-entry = search (both _ ok (same zero) (Ok (spin big)) ok)
"
    );
    with(&src, |c| {
        let of = |n: &str| (c.decls.iter().find(|d| d.name == n)).expect("a report");
        for n in [
            "through-a-field",
            "with-the-field-listed",
            "the-inner-call",
            "by-clauses",
            "in-a-block",
        ] {
            let d = of(n);
            let e = d.errors.first().unwrap_or_else(|| panic!("{n}: no error"));
            let said = e.message.finding();
            assert_eq!(
                (d.status, &e.kind),
                (Status::Rejected, &EK::TacticRefused),
                "{n}: {said}"
            );
            assert!(!e.at_a_limit(), "{n}: a refusal, and no \"could not tell\"");
            assert!(
                said.contains("`search` broke off: the call's work took more than 10000000 steps"),
                "{n}: {said}"
            );
            assert!(
                d.steps.elaboration < 40_000_000,
                "{n}: {} steps",
                d.steps.elaboration
            );
            // the report tells the call that broke off, at the bound
            let calls = &d.spent.as_ref().expect("a dear task").tactic_calls;
            let it = calls.first().expect("a row");
            assert_eq!((&*it.tactic, it.steps), ("search", 10_000_000), "{n}");
        }
        // (a call inside a call's text has a row of its own; the outer call is not made)
        let calls = &of("the-inner-call")
            .spent
            .as_ref()
            .expect("as above")
            .tactic_calls;
        let steps: Vec<u64> = calls.iter().map(|c| c.steps).collect();
        assert_eq!(steps, [10_000_000]);
        for n in [
            "a-dear-entry",
            "a-comparison-that-waited",
            "a-comparison-that-waited-inside-an-entry",
        ] {
            let d = of(n);
            assert_eq!(
                d.status,
                Status::Admitted,
                "{n}: {:?}",
                d.errors.first().map(|e| e.message.finding())
            );
            let (all, own) = (d.steps.elaboration + d.steps.kernel, own_steps(d));
            assert!(all > 1_000_000 && own < 10_000, "{n}: {own} of {all} steps");
        }
    });
}

/// A probe whose contents are the call itself fits where the call would. At the compiler's leaf `q` is bound again after the field `p`, so an order by the context's
/// levels would give the two readings of the clause two proofs. (The run that judges a probe reads a copy of the tree in which such
/// contents stand at the probe's own node, which has an entry of its own in the table of orders. In a text the order
/// that a call with no entry falls back on is the same one, so this test does not tell the two apart.)
#[test]
fn a_probe_that_is_a_call_fits_where_the_call_would() {
    let src = format!(
        "{PRE}
data One (A : Type 0) : Type 0 where
  one : A → One A

abbrev probed : (a b : ℕ) → a ≤ b → One (a ≤ b) → a ≤ b
probed a b q (one p) = {{! search !}}
"
    );
    with(&src, |c| {
        let d = (c.decls.iter().find(|d| d.name == "probed")).expect("reported");
        let probes: Vec<_> = d.goals.iter().filter_map(|g| g.probe.clone()).collect();
        let [probe] = &probes[..] else {
            panic!("one probe: {:?}", d.goals)
        };
        assert!(probe.fits && probe.error.is_none(), "{probe:?}");
    });
}

const WORDS: &str = "
data W : Type 0 where
  nil : W
  p : ℕ → W → W

data Good : (W → W) → Type 0 where
  base : Good (λ w. w)
  step : (n : ℕ) (f : W → W) → Good f → Good (λ w. p n (f w))
";

/// Whether a refusal of `it` tells of the pass with the matcher's second reading, the verdict on `it`, and its call's own steps.
fn read_beneath(text: &str) -> (usize, (Status, Option<EK>, String), u64) {
    let src = format!("{PRE}{WORDS}\n{text}\n");
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        (
            passes_told(d, "under-binders"),
            verdict(&c, "it"),
            own_steps(d),
        )
    })
}

/// The matcher's first reading goes under no binder, so a lemma whose arguments stand only under one is left: `n` and `f` of `step`. Where the
/// other searches find nothing and have left such a lemma, a last one reads under binders too. Lemmas of the list,
/// constructors and hypotheses are all read so, and the premises in their turn.
#[test]
fn what_stands_under_a_binder_is_read_in_a_last_pass() {
    for text in [
        "it : (x y : ℕ) → Good (λ w. p x (p y w))\nit x y = search (base, step)",
        "it : (x y : ℕ) → Good (λ w. p x (p y (p x (p y w))))\nit x y = search (base, step)",
        "it : (G : (W → W) → Type 0) (b : G (λ w. w)) (st : (n : ℕ) (f : W → W) → G f → G (λ w. p n (f w))) (x y : ℕ) → G (λ w. p x (p y w))\nit G b st x y = search",
        // (under a Π)
        "it : (Q : Type 0 → Type 0) (q : (n : ℕ) → Q ((m : ℕ) → n ≤ m)) (x : ℕ) → Q ((m : ℕ) → x ≤ m)\nit Q q x = search",
        // (an argument after a premise is read where a listed term of exactly the premise's type fills that premise)
        "it : (G : (W → W) → Type 0) (B : Type 0) (b : B) (r : B → (n : ℕ) → G (λ w. p n w)) (x : ℕ) → G (λ w. p x w)\nit G B b r x = search (b, r)",
        // (the pass takes no field of a record, but a field that is listed is a listed term)
        "record Kit (B : Type 0) : Type 0 where\n  b : B\n\nit : (G : (W → W) → Type 0) (B : Type 0) (k : Kit B) (r : B → (n : ℕ) → G (λ w. p n w)) (x : ℕ) → G (λ w. p x w)\nit G B k r x = search (k.b, r)",
        // (nothing stands under a binder, or a search before it finds the proof)
        "it : (Q : W → Type 0) (b : Q nil) (st : (n : ℕ) (w : W) → Q w → Q (p n w)) (x y : ℕ) → Q (p x (p y nil))\nit Q b st x y = search",
        "it : (x y : ℕ) → Good (λ w. p x (p y w)) → Good (λ w. p x (p y w))\nit x y h = search (base, step)",
    ] {
        let (_, (status, kind, said), _) = read_beneath(text);
        assert_eq!(status, Status::Admitted, "{text}: {kind:?} {said}");
    }
}

/// The proof that the pass finds is the one that one would write, and it is shown where others read it.
#[test]
fn the_proof_found_under_a_binder_is_shown() {
    let src = format!(
        "{PRE}{WORDS}
abbrev shown : (x y : ℕ) → Good (λ w. p x (p y w))
shown x y = search (base, step)

by-hand : (x y : ℕ) → shown x y ≡ step x (λ w. p y w) (step y (λ w. w) base)
by-hand x y = λ i. shown x y
"
    );
    with(&src, |c| {
        for n in ["shown", "by-hand"] {
            assert_eq!(verdict(c, n).0, Status::Admitted, "{:?}", verdict(c, n));
        }
        let d = (c.decls.iter().find(|d| d.name == "shown")).expect("a report");
        let notes: Vec<String> = d.notes.iter().map(|(_, m)| m.to_string()).collect();
        assert!(
            notes.iter().any(|n| {
                n.contains("`step x (λ x'. p y x') (step y (λ x'. x') base)`")
                    && n.contains("write that term in place of the call of `search`")
            }),
            "{notes:?}"
        );
    });
}

/// What the pass refuses, and what it says. A call that fails pays for the search only if a lemma was left for want of an argument under a
/// binder. The bounds are the other searches': five deep.
#[test]
fn what_the_pass_under_binders_refuses() {
    // (no base: every way is tried, by this reading too, and the lemma that fits by it is named)
    let (made, (status, kind, said), _) =
        read_beneath("it : (x y : ℕ) → Good (λ w. p x (p y w))\nit x y = search step");
    assert_eq!(
        (made, status, kind),
        (1, Status::Rejected, Some(EK::NoProofFound)),
        "{said}"
    );
    assert!(
        said.contains("A deeper search would find nothing either")
            && said.contains("a premise of each was left unproved: `step`"),
        "{said}"
    );
    // (six words want six lemmas and the base)
    let (made, (status, _, said), _) = read_beneath(
        "it : (x : ℕ) → Good (λ w. p x (p x (p x (p x (p x (p x w))))))\nit x = search (base, step)",
    );
    assert_eq!((made, status), (1, Status::Rejected), "{said}");
    assert!(said.contains("It stopped 5 lemmas deep"), "{said}");
    // (no binder anywhere: no pass, and no word of one)
    let (made, (status, _, said), _) = read_beneath(
        "it : (Q : W → Type 0) (st : (n : ℕ) (w : W) → Q w → Q (p n w)) (x : ℕ) → Q (p x nil)\nit Q st x = search",
    );
    assert_eq!((made, status), (0, Status::Rejected), "{said}");
    assert!(!said.contains("under binders"), "{said}");
    // (A proof that needs a field and a reading under a binder is not found, and the refusal says what to do.)
    let (made, (status, _, said), _) = read_beneath(
        "record Kit (B : Type 0) : Type 0 where\n  b : B\n\nit : (G : (W → W) → Type 0) (B : Type 0) (k : Kit B) (r : B → (n : ℕ) → G (λ w. p n w)) (x : ℕ) → G (λ w. p x w)\nit G B k r x = search (k, r)",
    );
    assert_eq!((made, status), (1, Status::Rejected), "{said}");
    assert!(
        said.contains(
            "under binders takes no field: list the field that is meant; what is tried: "
        ),
        "{said}"
    );
    // (What the reading notes is only proposed. Here it notes `f := λ w. w` for a lemma that says something else of `f`, and conversion refuses it.)
    let (made, (status, _, said), _) = read_beneath(
        "it : (G : (W → W) → Type 0) (st : (n : ℕ) (f : W → W) → G (λ w. p n (f (f w)))) (x y : ℕ) → G (λ w. p x (p y w))\nit G st x y = search",
    );
    assert_eq!((made, status), (1, Status::Rejected), "{said}");
}

/// A lemma's level may show only in the type of something under a binder: `ℓ'` of `→-prop`. Its conclusion stands at `ℓ ⊔ ℓ'`, which the matcher does not read, and
/// `B : Type ℓ'` stands under the binder of `A → B`. The search under binders finds `B` and reads the level from its type. Without that the lemma is not fitted,
/// though its copy at `Type 0` is. A level that a listed law record has settled stands against one that is read so: `with-a-law`'s `ℓ` is that of `M₀`, so the lemma does
/// not fit `B : Type 1`, and the next lemma, or the next record, is taken.
#[test]
fn a_level_that_only_what_stands_under_a_binder_tells_is_found() {
    let src = format!(
        "{PRE}
abbrev IsProp {{ℓ}} : Type ℓ → Type ℓ
IsProp A = (x y : A) → x ≡ y

→-prop {{ℓ ℓ'}} : {{A : Type ℓ}} {{B : Type ℓ'}} → IsProp B → IsProp (A → B)
→-prop p f g = λ i x. p (f x) (g x) i

Π-prop {{ℓ ℓ'}} : {{A : Type ℓ}} {{B : A → Type ℓ'}} → ((x : A) → IsProp (B x)) → IsProp ((x : A) → B x)
Π-prop p f g = λ i x. p x (f x) (g x) i

×-prop {{ℓ ℓ'}} : {{A : Type ℓ}} {{B : Type ℓ'}} → IsProp A → IsProp B → IsProp (A × B)
×-prop p q x y = λ i. (p x.0 y.0 i, q x.1 y.1 i)

arrow : (A B : Type 0) → IsProp B → IsProp (A → B)
arrow A B p = search →-prop

pi : (A : Type 0) (B : A → Type 0) → ((x : A) → IsProp (B x)) → IsProp ((x : A) → B x)
pi A B p = search Π-prop

times : (A B : Type 0) → IsProp A → IsProp B → IsProp (A × B)
times A B p q = search ×-prop

at-two-levels : (A : Type 0) (B : Type 1) → IsProp B → IsProp (A → B)
at-two-levels A B p = search →-prop

at-open-levels {{ℓ ℓ'}} : (A : Type ℓ) (B : Type ℓ') → IsProp B → IsProp (A → B)
at-open-levels A B p = search →-prop

nested : (A B C : Type 0) → IsProp C → IsProp (A → B → C)
nested A B C p = search →-prop

no-premise : (A B : Type 0) → IsProp (A → B)
no-premise A B = search →-prop

data One : Type 0 where
  one : One

record Mag {{ℓ}} (A : Type ℓ) : Type ℓ where
  op : A → A → A

with-a-law {{ℓ ℓ'}} : {{A : Type ℓ}} {{B : Type ℓ}} {{C : Type ℓ'}} → (M : Mag A) → IsProp C → IsProp (ℕ → B → C)
with-a-law M p f g = λ i n b. p (f n b) (g n b) i

other : {{B : Type 1}} {{C : Type 0}} → One → IsProp C → IsProp (ℕ → B → C)
other _ p f g = λ i n b. p (f n b) (g n b) i

the-law-is-at-another-level : (M₀ : Mag ℕ) (B : Type 1) (C : Type 0) → IsProp C → IsProp (ℕ → B → C)
the-law-is-at-another-level M₀ B C p = search (with-a-law, M₀)

the-second-law-fits : (X : Type 1) (M₀ : Mag ℕ) (M₁ : Mag X) (B : Type 1) (C : Type 0) → IsProp C → IsProp (ℕ → B → C)
the-second-law-fits X M₀ M₁ B C p = search (with-a-law, M₀, M₁)

the-next-lemma-is-taken : (M₀ : Mag ℕ) (B : Type 1) (C : Type 0) → IsProp C → One → IsProp (ℕ → B → C)
the-next-lemma-is-taken M₀ B C p u = search (with-a-law, other, M₀)
"
    );
    with(&src, |c| {
        for n in [
            "arrow",
            "pi",
            "times",
            "at-two-levels",
            "at-open-levels",
            "nested",
            "the-second-law-fits",
            "the-next-lemma-is-taken",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        for n in ["no-premise", "the-law-is-at-another-level"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::NoProofFound)),
                "{n}: {m}"
            );
        }
    });
}

/// A goal that computes to a record type with no field is closed before the list's names are read; a term in the list is still elaborated.
#[test]
fn a_goal_with_one_element_needs_no_list() {
    let src = format!(
        "{PRE}
abbrev Is : ℕ → Type 0\nIs zero = Unit\nIs (suc n) = zero ≤ n

bare : Is zero\nbare = search

listed : Is zero\nlisted = search (≤-step, ≤-refl, ≤-trans, s≤)

a-term : Is zero\na-term = search (≤-step ≤-step)

at-0 : Is zero\nat-0 = search depth 0
"
    );
    with(&src, |c| {
        let row = |n: &str| (c.decls.iter().find(|d| d.name == n)).expect("a report");
        assert_eq!(row("listed").status, Status::Admitted);
        assert_eq!(
            row("listed").steps.elaboration,
            row("bare").steps.elaboration
        );
        assert_eq!(row("a-term").status, Status::Rejected);
        assert_eq!(row("at-0").status, Status::Rejected);
    });
}

/// A call gives `search`'s two bounds after its list, each by a word and a numeral, in any order. One that it does not give has its default:
/// five lemmas deep, 1,000 lemmas that fit. The words are names everywhere else.
#[test]
fn a_call_gives_its_bounds() {
    let src = format!(
        "{PRE}
six-deep : (k : ℕ) → k ≤ suc (suc (suc (suc (suc k))))
six-deep k = search (≤-step, ≤-refl)

with-depth : (k : ℕ) → k ≤ suc (suc (suc (suc (suc k))))
with-depth k = search (≤-step, ≤-refl) depth 6

both : (k : ℕ) → k ≤ suc (suc (suc (suc (suc k))))
both k = search (≤-step, ≤-refl) fits 50 depth 6

too-shallow : (k : ℕ) → k ≤ suc (suc k)
too-shallow k = search (≤-step, ≤-refl) depth 2

too-few-fits : (k : ℕ) → k ≤ suc (suc k)
too-few-fits k = search (≤-step, ≤-refl) fits 1

one-deep : (k : ℕ) → k ≤ suc (suc k)
one-deep k = search (≤-step, ≤-refl) depth 1

none-applied : (k : ℕ) → k ≤ k
none-applied k = search ≤-refl depth 0

by-a-hypothesis-alone : (m n : ℕ) → m ≤ n → m ≤ n
by-a-hypothesis-alone m n h = search ≤-refl depth 0

no-list : (m n : ℕ) → m ≤ n → m ≤ n
no-list m n h = search depth 1

a-lemma-of-that-name : (depth : (n : ℕ) → n ≤ n) (k : ℕ) → k ≤ k
a-lemma-of-that-name depth k = search depth

and-the-option : (depth : (n : ℕ) → n ≤ n) (k : ℕ) → k ≤ k
and-the-option depth k = search depth depth 1

an-argument : (f : zero ≤ zero → ℕ) → ℕ
an-argument f = f (search ≤-refl depth 1)

twice : (k : ℕ) → k ≤ k
twice k = search ≤-refl depth 1 depth 2

loops : (P Q : Type 0) → (P → Q) → (Q → P) → P
loops P Q f g = search depth 100000000 fits 100000000

options-first : (k : ℕ) → k ≤ k
options-first k = search depth 1 fits 2 ≤-refl

under-an-untyped-let : (k : ℕ) → k ≤ k
under-an-untyped-let k = let x = search depth 1 in x

under-a-projection : (k : ℕ) → ℕ
under-a-projection k = (search depth 1).0

no-numeral : (k n : ℕ) → k ≤ k
no-numeral k n = search ≤-refl depth n

no-numeral-and-no-list : (k n : ℕ) → k ≤ k
no-numeral-and-no-list k n = search depth n
"
    );
    with(&src, |c| {
        for n in [
            "with-depth",
            "both",
            "by-a-hypothesis-alone",
            "no-list",
            "a-lemma-of-that-name",
            "and-the-option",
            "an-argument",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        for (n, says) in [
            ("six-deep", "It stopped 5 lemmas deep"),
            ("too-shallow", "It stopped 2 lemmas deep"),
            ("too-few-fits", "It stopped after 1 lemma had fitted"),
            ("one-deep", "It stopped 1 lemma deep"),
            (
                "none-applied",
                "These fit the goal, and were not applied: `≤-refl`",
            ),
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::NoProofFound)),
                "{n}: {m}"
            );
            assert!(m.contains(says), "{n}: {m}");
        }
        let (s, _, m) = verdict(c, "twice");
        assert_eq!(s, Status::Rejected, "{m}");
        assert!(m.contains("is given its option `depth` twice"), "{m}");
        // Two slips, each told what an option wants.
        let whole = |n: &str| {
            let d = (c.decls.iter().find(|d| d.name == n)).expect("reported");
            assert_eq!(d.status, Status::Rejected, "{n}");
            d.errors[0].message.to_string()
        };
        let m = whole("options-first");
        assert!(
            m.contains(
                "An option ends its call: nothing after `depth 1 fits 2` belongs to the call"
            ) && m.contains("write it before them, `search L depth 1 fits 2`"),
            "{m}"
        );
        for n in ["under-an-untyped-let", "under-a-projection"] {
            let m = whole(n);
            assert!(
                m.contains("bind the call with a typed `let x : T = search depth 1 in …`"),
                "{n}: {m}"
            );
        }
        let remark = "`depth` is not in scope. (As an option of `search`, `depth` wants a numeral after it: `depth 7`.)";
        for n in ["no-numeral", "no-numeral-and-no-list"] {
            let (s, _, m) = verdict(c, n);
            assert_eq!(s, Status::Rejected, "{m}");
            assert!(m.contains(remark), "{n}: {m}");
        }
        // (no bound of its own is left: the call's count of steps ends it, with a refusal)
        let (s, k, m) = verdict(c, "loops");
        assert_eq!((s, k), (Status::Rejected, Some(EK::TacticRefused)), "{m}");
    });
}

#[test]
fn a_nest_of_function_types_is_searched_once_more_with_each_lemma_fitted_once() {
    let arrows = "W → ".repeat(12);
    let text = format!(
        "abbrev IsProp : Type 0 → Type 0
IsProp A = (x y : A) → x ≡ y

Π-prop : {{A : Type 0}} {{B : A → Type 0}} → ((x : A) → IsProp (B x)) → IsProp ((x : A) → B x)
Π-prop h f g = λ i x. h x (f x) (g x) i

it : (B : Type 0) → IsProp (B × B) → IsProp ({arrows}B × B)
it B b = search Π-prop depth 16"
    );
    // (An element of a function type that ends in `B` serves no goal that ends in a path. So too with a pair type, a variable that
    // the search has entered, a field of a variable, and an axiom.)
    let more = "record S : Type 1 where\n  T : Type 0\n\naxiom Ax : Type 0\n\n";
    for text in [
        text.replace("B × B", "B"),
        text.clone(),
        text.replace("B × B", "B").replace("it B b =", "it ="),
        (text.replace("(B : Type 0)", "(B : S)")).replace("B × B", "B.T"),
        text.replace("B × B", "Ax"),
        text.replace("B × B", "W"),
        (text.replace("0) → IsProp (B", "0) → (B × B → W) → IsProp (B"))
            .replace("it B b", "it B k b"),
    ] {
        let (_, (status, _, said), steps) = read_beneath(&format!("{more}{text}"));
        assert!(
            status == Status::Admitted && steps < 50_000,
            "{steps} steps: {said}\n{text}"
        );
    }
    // (what was entered does serve a premise that ends as it does)
    for ty in ["(W × W)", "(Type 0)", "Ax"] {
        let (_, (status, _, said), _) = read_beneath(&format!(
            "{more}data D : {ty} → Type 1 where\n  d : (x : {ty}) → D x

by : {ty} → (x : {ty}) → D x
by _ x = d x

it : (x : {ty}) → D x
it = search by"
        ));
        assert_eq!(status, Status::Admitted, "{ty}: {said}");
    }
    // (or one of a hypothesis that is entered later)
    let (_, (status, _, said), _) = read_beneath(
        "it : (B : Type 0) → (((W → B) → B) → (x y : W) → x ≡ y) → (x y : W) → x ≡ y
it B k = search",
    );
    assert_eq!(status, Status::Admitted, "{said}");
    // (an element of `W` does, by `from`)
    let (_, (status, _, said), _) = read_beneath(
        "data C : Type 0 where\n  c : W → C

data D : W → Type 0 where\n  d : (x : W) → D x

by : C → (x : W) → D x
by _ x = d x

from : W → C
from w = c w

it : (x : W) → D x
it = search (by, from)",
    );
    assert_eq!(status, Status::Admitted, "{said}");
    // (a face is not entered to see what a type ends in)
    let (_, (_, kind, said), _) = read_beneath(
        "data C : Type 0 where\n\nby : ([ 0 = 1 ] → ℕ) → C → W → C\nby _ c _ = c\n\nit : W → C\nit = search by",
    );
    assert_eq!(kind, Some(EK::NoProofFound), "{said}");
    // (a type along a path may come to anything, so the first pass meets its bound, and the second try proves it)
    let text = (text.replace("(B : Type 0)", "(B : W ≡ W) (i : 𝕀)")).replace("B × B", "B i");
    let text = text.replace("it B b", "it B i b");
    let (_, (status, _, said), steps) = read_beneath(&text);
    assert_eq!(status, Status::Admitted, "{said}");
    assert!((50_000..1_500_000).contains(&steps), "{steps} steps");
    // (the call's ceiling falls inside the second try: the refusal stands)
    let (_, (_, kind, said), _) = read_beneath(&format!("{text} steps {}", steps - 100));
    assert_eq!(kind, Some(EK::NoProofFound), "{said}");
}

/// The pass takes at most 1,000,000 steps, a count that is looked at before each lemma is tried. Here the first lemma's trial
/// counts down from 2 ^ 20 under the binder, which overruns the count, and the search breaks off at the next look. The refusal says so, and
/// does not read under binders again to say which lemmas fit.
#[test]
fn the_pass_under_binders_breaks_off() {
    let (made, (status, kind, said), steps) = read_beneath(
        "abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev many : ℕ
many = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero))))))))))))))))))))

abbrev slow : ℕ → ℕ → ℕ
slow zero m = m
slow (suc n) m = slow n m

it : (G : (W → W) → Type 0) (s1 : (f : W → W) → G f → G (λ w. p (slow many zero) (f w)))
  (s2 : (f : W → W) → G f → G (λ w. p (slow many (suc (suc zero))) (f w))) → G (λ w. p (suc zero) w)
it G s1 s2 = search",
    );
    assert_eq!(
        (made, status, kind),
        (1, Status::Rejected, Some(EK::NoProofFound)),
        "{said}"
    );
    assert!(
        said.contains(
            "which reads what stands under binders too, broke off: it may take 1000000 steps"
        ) && said.contains("No hypothesis fits the goal as it stands"),
        "{said}"
    );
    assert!(steps < 8_000_000, "{steps} steps");
}

/// The refusal after the pass says which lemmas fit by the second reading too. It holds no premise against a field of a record: here each of 64
/// fields is dear to compare with the lemma's premise, and the refusal stays cheap.
#[test]
fn the_refusal_after_the_pass_under_binders_asks_nothing_of_the_fields() {
    let fields: String = (0..64)
        .map(|i| {
            format!(
                "  f{i} : Wr2 (suc {}many{})\n",
                "(suc ".repeat(i),
                ")".repeat(i)
            )
        })
        .collect();
    let (made, (status, kind, said), steps) = read_beneath(&format!(
        "abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev many : ℕ
many = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero))))))))))))))))))

data Wr : ℕ → (W → W) → Type 0 where
  wr : (n : ℕ) (f : W → W) → Wr n f

data Wr2 : ℕ → Type 0 where
  wr2 : (n : ℕ) → Wr2 n

record Many : Type 0 where
{fields}
by-wr2 : (n m : ℕ) (f : W → W) → Wr2 n → Wr n (λ w. p m (f w))
by-wr2 n m f _ = wr n (λ w. p m (f w))

it : (c : Many) → Wr many (λ w. p zero w)
it c = search by-wr2"
    ));
    assert_eq!(
        (made, status, kind),
        (1, Status::Rejected, Some(EK::NoProofFound)),
        "{said}"
    );
    assert!(steps < 100_000, "{steps} steps");
}

/// A listed term that fills a lemma's premise as the lemma is fitted, which for `search` happens only in the pass under binders, is shown as it is written in the
/// list, like one that closes a premise later. Here it is a recursive call, which reads back to an induction hypothesis that no
/// text can name. The second text is the same with nothing under a binder.
#[test]
fn a_listed_term_that_fills_a_premise_at_once_is_shown_as_it_is_written() {
    let src = format!(
        "{PRE}{WORDS}
data Gd : ℕ → (W → W) → Type 0 where
  g0 : Gd zero (λ w. p zero w)
  gr : (k : ℕ) → Gd k (λ w. p k w) → (n : ℕ) → Gd (suc k) (λ w. p n w)

abbrev under : (k : ℕ) → Gd k (λ w. p k w)
under zero = g0
under (suc k) = search (under k, gr)

data Gf : ℕ → ℕ → Type 0 where
  f0 : Gf zero zero
  fr : (k : ℕ) → Gf k k → (n : ℕ) → Gf (suc k) n

abbrev plain : (k : ℕ) → Gf k k
plain zero = f0
plain (suc k) = search (plain k, fr)

-- what the first note shows, in the call's place
abbrev by-hand : (k : ℕ) → Gd k (λ w. p k w)
by-hand zero = g0
by-hand (suc k) = gr k (by-hand k) (suc k)
"
    );
    with(&src, |c| {
        for (n, shown) in [
            ("under", "`gr k (under k) (suc k)`"),
            ("plain", "`fr k (plain k) (suc k)`"),
        ] {
            assert_eq!(verdict(c, n).0, Status::Admitted, "{:?}", verdict(c, n));
            let d = (c.decls.iter().find(|d| d.name == n)).expect("a report");
            let notes: Vec<String> = d.notes.iter().map(|(_, m)| m.to_string()).collect();
            assert!(
                notes.iter().any(|m| {
                    m.contains(shown)
                        && m.contains("write that term in place of the call of `search`")
                }),
                "{n}: {notes:?}"
            );
        }
        assert_eq!(
            verdict(c, "by-hand").0,
            Status::Admitted,
            "{:?}",
            verdict(c, "by-hand")
        );
    });
}

#[test]
fn no_written_form_is_kept_of_a_side_conditions_proof() {
    let lets: String = (1..=20)
        .map(|i| format!("  let b{i} : T = node b{} b{} in\n", i - 1, i - 1))
        .collect();
    let src = format!(
        "{PRE}
data T : Type 0 where
  leaf : T
  node : T → T → T

grow : T → T
grow t = node t t

data Gu : ℕ → ℕ → Type 0 where
  ur : (k : ℕ) → T → (n : ℕ) → Gu (suc k) n

by-a-variable : (c d : ℕ → ℕ → ℕ) (e : (k n : ℕ) → Gu (suc k) n → c k n ≡ d k n) (K N : ℕ) → c K N ≡ d K N
by-a-variable c d e K N =
  let b0 : T = leaf in
{lets}  simp (e, ur, b20)

by-a-call : (c d : ℕ → ℕ → ℕ) (e : (k n : ℕ) → Gu (suc k) n → c k n ≡ d k n) (K N : ℕ) → c K N ≡ d K N
by-a-call c d e K N =
  let b0 : T = leaf in
{lets}  simp (e, ur, grow b20)

-- the rule is a hypothesis: each given is then asked whether it is that hypothesis
by-a-hypothesis : (c d : ℕ → ℕ → ℕ) (e : (k n : ℕ) → Gu (suc k) n → c k n ≡ d k n) (ur' : (k : ℕ) → T → (n : ℕ) → Gu (suc k) n) (K N : ℕ) → c K N ≡ d K N
by-a-hypothesis c d e ur' K N =
  let b0 : T = leaf in
{lets}  simp (e, ur', grow b20)
"
    );
    with(&src, |c| {
        for n in ["by-a-variable", "by-a-call", "by-a-hypothesis"] {
            assert_eq!(verdict(c, n).0, Status::Admitted, "{:?}", verdict(c, n));
            let d = (c.decls.iter().find(|d| d.name == n)).expect("a report");
            assert!(
                d.steps.elaboration < 50_000,
                "{n}: {} steps",
                d.steps.elaboration
            );
        }
    });
}

/// A hypothesis that a `let` bound is tried as a rule by its variable, and its value is not read back to see that it is no variable: here the value is a λ
/// over a graph of some twenty nodes, a tree of 2 ^ 20 leaves. The hypothesis is only tried: the proof is `h zero x`.
#[test]
fn a_hypothesis_that_is_tried_as_a_rule_is_not_read_back() {
    let lets: String = (1..=20)
        .map(|i| format!("  let b{i} : T = node b{} b{} in\n", i - 1, i - 1))
        .collect();
    let src = format!(
        "{PRE}
data T : Type 0 where
  leaf : T
  node : T → T → T

data P : ℕ → Type 0 where
  mkP : (n : ℕ) → P n

data Q : ℕ → Type 0 where
  mkQ : (n : ℕ) → Q n

data U : ℕ → Type 0 where
  mkU : (n : ℕ) → U n

use-it : T → (n : ℕ) → U n
use-it _ n = mkU n

it : (h : (n : ℕ) → P n → Q n) (x : P zero) → Q zero
it h x =
  let b0 : T = leaf in
{lets}  let g : (n : ℕ) → P n → U n = λ n p. use-it b20 n in
  search
"
    );
    with(&src, |c| {
        assert_eq!(
            verdict(c, "it").0,
            Status::Admitted,
            "{:?}",
            verdict(c, "it")
        );
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        assert!(
            d.steps.elaboration < 50_000,
            "{} steps",
            d.steps.elaboration
        );
    });
}

/// `search` writes no tree of a goal whose parts are shared, nor of its proof: the goal that it asks whether it is determined, the proof of a goal that it
/// entered, and the proof that it hands back are written with their sharing kept. Here the goal is a `Π` over a graph of some twenty
/// nodes, a tree of 2 ^ 20 leaves, shared through a variable's calls and through a constructor's. The kernel gets `let`s, so its steps stay small too.
#[test]
fn a_goal_whose_parts_are_shared_is_proved_with_no_tree() {
    let lets: String = (1..=20)
        .map(|i| format!("  let b{i} : T = nd b{} b{} in\n", i - 1, i - 1))
        .collect();
    let src = format!(
        "{PRE}
data T : Type 0 where
  leaf : T
  node : T → T → T

data Of : T → Type 0 where
  mkOf : (t : T) → Of t

through-calls : (nd : T → T → T) (h : (t : T) → Of t) → ℕ → ℕ
through-calls nd h =
  let b0 : T = leaf in
{lets}  let q : ℕ → Of b20 = search in
  λ x. x

through-constructors : (h : (t : T) → Of t) → ℕ → ℕ
through-constructors h =
  let nd : T → T → T = node in
  let b0 : T = leaf in
{lets}  let q : ℕ → Of b20 = search in
  λ x. x
"
    );
    with(&src, |c| {
        for n in ["through-calls", "through-constructors"] {
            assert_eq!(
                verdict(c, n).0,
                Status::Admitted,
                "{n}: {:?}",
                verdict(c, n)
            );
            let d = (c.decls.iter().find(|d| d.name == n)).expect("a report");
            assert!(
                d.steps.elaboration < 50_000 && d.steps.kernel < 50_000,
                "{n}: {} and {} steps",
                d.steps.elaboration,
                d.steps.kernel
            );
        }
    });
}

/// A level and a blank are open in the goal, and what follows the call settles both. The goal as it is read with its sharing kept shows the level first, whose
/// refusal would be final; its tree shows the blank first, and that refusal waits. So the tree is asked after all, and the call waits.
#[test]
fn a_goal_that_holds_a_level_and_a_blank_waits() {
    let lets: String = (1..=12)
        .map(|i| format!("  let b{i} : T = node b{} b{} in\n", i - 1, i - 1))
        .collect();
    let src = format!(
        "{PRE}
data T : Type 0 where
  leaf : T
  node : T → T → T

data Of : T → Type 0 where
  mkOf : (t : T) → Of t

data Same (x : T) : T → Type 0 where
  same : Same x x

lv {{ℓ}} : T
lv = leaf

decided : (v w g : T) → Of g → Same v (lv {{0}}) → Same w leaf → ℕ
decided v w g x e1 e2 = zero

it : (h : (t : T) → Of t) → ℕ
it h =
  let p : T = _ in
  let v : T = lv in
  let b0 : T = p in
{lets}  let g : T = node (node v leaf) (node b12 b12) in
  decided v p g (search) same same
"
    );
    with(&src, |c| {
        assert_eq!(
            verdict(c, "it").0,
            Status::Admitted,
            "{:?}",
            verdict(c, "it")
        );
    });
}

/// An argument of a lemma that the goal does not show is taken from a field of a record, or a component of a tuple, as it is from a hypothesis
/// (the goals are those that were asked for). Here `lt-length`'s `n` is shown by its premise `length xs ≡ n` alone. A field that is a function is
/// still no rule, and the refusal says how to list it. The two false goals stay refused.
#[test]
fn an_unknown_is_taken_from_a_field() {
    let src = format!(
        "{PRE}
data List (X : Type 0) : Type 0 where
  nil : List X
  cons : X → List X → List X

length : {{X : Type 0}} → List X → ℕ
length nil = zero
length (cons _ xs) = suc (length xs)

infix 4 ◌<◌
data ◌<◌ : ℕ → ℕ → Type 0 where
  z<s : (n : ℕ) → zero < suc n
  s<s : (m n : ℕ) → m < n → suc m < suc n

abbrev one : ℕ
one = suc zero

abbrev two : ℕ
two = suc (suc zero)

lt-length : {{X : Type 0}} (xs : List X) (i n : ℕ) → length xs ≡ n → i < n → i < length xs
lt-length xs i n e h = coe 1 0 (j. i < e j) h

a-hypothesis : (xs : List ℕ) → length xs ≡ two → zero < length xs
a-hypothesis xs h = search (z<s, s<s, lt-length)

false-by-a-hypothesis : (xs : List ℕ) → length xs ≡ two → two < length xs
false-by-a-hypothesis xs h = search (z<s, s<s, lt-length)

record Len (xs : List ℕ) : Type 0 where
  len : length xs ≡ two

a-field : (xs : List ℕ) → Len xs → one < length xs
a-field xs c = search (z<s, s<s, lt-length)

record Deep (xs : List ℕ) : Type 0 where
  given : Len xs

two-records-deep : (xs : List ℕ) → Deep xs → one < length xs
two-records-deep xs c = search (z<s, s<s, lt-length)

a-component : (xs : List ℕ) → ℕ × (length xs ≡ two) → one < length xs
a-component xs g = search (z<s, s<s, lt-length)

two-pairs-deep : (xs : List ℕ) → (ℕ × (length xs ≡ two)) × (ℕ × ℕ) → one < length xs
two-pairs-deep xs g = search (z<s, s<s, lt-length)

record Lent (xs : List ℕ) : Type 0 where
  lent : (ℕ × (length xs ≡ two)) × (ℕ × ℕ)

a-tuple-in-a-field : (xs : List ℕ) → Lent xs → one < length xs
a-tuple-in-a-field xs c = search (z<s, s<s, lt-length)

false-by-a-field : (xs : List ℕ) → Len xs → two < length xs
false-by-a-field xs c = search (z<s, s<s, lt-length)

record Within (xs : List ℕ) : Type 0 where
  within : (i : ℕ) → i < two → i < length xs

a-function : (xs : List ℕ) → Within xs → one < length xs
a-function xs c = search (z<s, s<s, lt-length)

a-function-listed : (xs : List ℕ) → Within xs → one < length xs
a-function-listed xs c = search (z<s, s<s, c.within)

listed-and-still-refused : (xs : List ℕ) → Within xs → two < length xs
listed-and-still-refused xs c = search (z<s, s<s, c.within)

record Two (xs : List ℕ) : Type 0 where
  within : (i : ℕ) → i < two → i < length xs
  beyond : (i : ℕ) → two < i → length xs < i

one-of-two-listed : (xs : List ℕ) → Two xs → two < length xs
one-of-two-listed xs c = search (z<s, s<s, c.within)

data Pp : Type 0 where
  pp : Pp

data Goal : List ℕ → Type 0 where
  goal : (xs : List ℕ) → Goal xs

record Both (xs : List ℕ) : Type 0 where
  kp : Pp
  klen : length xs ≡ two

first : (xs : List ℕ) → Pp → one < length xs → Goal xs
first xs _ _ = goal xs

only-the-fields-reach-the-lemma : (xs : List ℕ) → Both xs → Goal xs
only-the-fields-reach-the-lemma xs c = search (z<s, s<s, lt-length, first)
"
    );
    with(&src, |c| {
        for n in [
            "a-hypothesis",
            "a-field",
            "two-records-deep",
            "a-component",
            "two-pairs-deep",
            "a-tuple-in-a-field",
            "a-function-listed",
            // (`first`'s premise `Pp` is closed by a field alone, so no search before the one with the fields comes to `lt-length`)
            "only-the-fields-reach-the-lemma",
        ] {
            assert_eq!(
                verdict(c, n).0,
                Status::Admitted,
                "{n}: {:?}",
                verdict(c, n)
            );
        }
        for n in [
            "false-by-a-hypothesis",
            "false-by-a-field",
            "a-function",
            "listed-and-still-refused",
            "one-of-two-listed",
        ] {
            let (status, kind, _) = verdict(c, n);
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::NoProofFound)),
                "{n}"
            );
        }
        let told = verdict(c, "a-function").2;
        assert!(
            told.contains(
                "A field that is a function, such as `c.within`, is a lemma only where it is listed; what is tried: "
            ),
            "{told}"
        );
        // A field that IS listed is not advised to be listed. The next that is not listed is.
        let told = verdict(c, "listed-and-still-refused").2;
        assert!(!told.contains("A field that is a function"), "{told}");
        let told = verdict(c, "one-of-two-listed").2;
        assert!(
            told.contains(
                "A field that is a function, such as `c.beyond`, is a lemma only where it is listed"
            ),
            "{told}"
        );
    });
}

/// The last search, with the fields and with unknowns, does not read under binders. So where it has tried every way, a bound that the search under binders met
/// is still the one told.
#[test]
fn the_last_search_does_not_hide_a_bound_met_under_binders() {
    let src = format!(
        "{PRE}
data W : Type 0 where
  nil : W
  p : ℕ → W → W

data Good : (W → W) → Type 0 where
  base : Good (λ w. w)
  step : (n : ℕ) (f : W → W) → Good f → Good (λ w. p n (f w))

c0 : ℕ
c0 = zero

data Bad : ℕ → Type 0 where
  bad : Bad (suc (suc zero))

record H : Type 0 where
  f : c0 ≡ suc zero

deep : H → (via : (f : W → W) (n : ℕ) → c0 ≡ n → Bad n → Good f) (x : ℕ)
     → Good (λ w. p x (p x (p x (p x (p x (p x (p x (p x w))))))))
deep c via x = search step
"
    );
    with(&src, |c| {
        let (status, kind, told) = verdict(c, "deep");
        assert_eq!((status, kind), (Status::Rejected, Some(EK::NoProofFound)));
        assert!(told.contains("It stopped 5 lemmas deep"), "{told}");
    });
}

/// The last search comes after all the others, tries a hypothesis before a field, and looks at its count of steps before each field that it holds against a
/// premise.
#[test]
fn the_last_search_keeps_its_place_its_order_and_its_count() {
    let dear: String = (0..30)
        .map(|i| {
            format!(
                "  f{i} : slow many {}two{} ≡ two\n",
                "(suc ".repeat(i),
                ")".repeat(i)
            )
        })
        .collect();
    let src = format!(
        "{PRE}
data List (X : Type 0) : Type 0 where
  nil : List X
  cons : X → List X → List X

length : {{X : Type 0}} → List X → ℕ
length nil = zero
length (cons _ xs) = suc (length xs)

infix 4 ◌<◌
data ◌<◌ : ℕ → ℕ → Type 0 where
  z<s : (n : ℕ) → zero < suc n
  s<s : (m n : ℕ) → m < n → suc m < suc n

abbrev two : ℕ
two = suc (suc zero)

lt-length : {{X : Type 0}} (xs : List X) (i n : ℕ) → length xs ≡ n → i < n → i < length xs
lt-length xs i n e h = coe 1 0 (j. i < e j) h

data W : Type 0 where
  end : W
  p : ℕ → W → W

data Good : (W → W) → Type 0 where
  base : Good (λ w. w)
  step : (n : ℕ) (f : W → W) → Good f → Good (λ w. p n (f w))

c0 : ℕ
c0 = zero

data Bad : ℕ → Type 0 where
  bad : Bad two

record H : Type 0 where
  f : c0 ≡ two

abbrev under-binders-first : H → (via : (f : W → W) (n : ℕ) → c0 ≡ n → Bad n → Good f) (x y : ℕ) → Good (λ w. p x (p y w))
under-binders-first c via x y = search (base, step, bad)

data Q : ℕ → Type 0 where
  q2 : Q two
  q3 : Q (suc two)

lem : (xs : List ℕ) (n : ℕ) → length xs ≡ n → Q n → Q (length xs)
lem xs n e b = coe 1 0 (j. Q (e j)) b

record R (xs : List ℕ) : Type 0 where
  e3 : length xs ≡ suc two
  r3 : Q (suc two)
  r2 : Q two

abbrev a-hypothesis-first : (xs : List ℕ) (h : length xs ≡ two) (c : R xs) → Q (length xs)
a-hypothesis-first xs h c = search lem

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

abbrev slow : ℕ → ℕ → ℕ
slow zero m = m
slow (suc n) m = slow n m

abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev many : ℕ
many = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero)))))))))))))))))))

record Dear (xs : List ℕ) : Type 0 where
{dear}
dear-fields : (xs : List ℕ) → Dear xs → two < length xs
dear-fields xs c = search (z<s, s<s, lt-length)
"
    );
    with(&src, |c| {
        let shown = |n: &str| -> String {
            assert_eq!(
                verdict(c, n).0,
                Status::Admitted,
                "{n}: {:?}",
                verdict(c, n)
            );
            let d = (c.decls.iter().find(|d| d.name == n)).expect("a report");
            d.notes.iter().map(|(_, m)| m.to_string()).collect()
        };
        // (the search under binders proves it, as ever: the field and `via` would too)
        let note = shown("under-binders-first");
        assert!(note.contains("step x") && !note.contains("via"), "{note}");
        let note = shown("a-hypothesis-first");
        assert!(note.contains("lem xs two h c.r2"), "{note}");
        let (status, kind, told) = verdict(c, "dear-fields");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::NoProofFound)),
            "{told}"
        );
        assert!(told.contains("The search with them broke off"), "{told}");
        let d = (c.decls.iter().find(|d| d.name == "dear-fields")).expect("a report");
        assert!(own_steps(d) < 3_000_000, "{} steps", own_steps(d));
    });
}

/// What a law record settled when the list was opened is held to its argument's type at the place. `M₀ : Mag ℕ` settles `A := ℕ` at `ℓ := 0`, and the goal
/// shows `ℓ := 1`. The conclusion names neither `A` nor `M`, so it converts all the same. Guards against an ill-typed proof sent to the kernel, whose bare `TypeMismatch` came
/// back.
#[test]
fn what_a_law_record_settled_is_held_to_its_type_at_the_place() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev IsProp {ℓ} : Type ℓ → Type ℓ
IsProp A = (x y : A) → x ≡ y

record Mag {ℓ} (A : Type ℓ) : Type ℓ where
  op : A → A → A

lem {ℓ} : {A : Type ℓ} {B : Type ℓ} → (M : Mag A) → IsProp ℕ → IsProp (B → ℕ)
lem M p f g = λ i b. p (f b) (g b) i

at-two-levels : (M₀ : Mag ℕ) (B : Type 1) → IsProp ℕ → IsProp (B → ℕ)
at-two-levels M₀ B p = search (lem, M₀)

at-one-level : (M₀ : Mag ℕ) (B : Type 0) → IsProp ℕ → IsProp (B → ℕ)
at-one-level M₀ B p = search (lem, M₀)
";
    with(src, |c| {
        let (s, k, m) = verdict(c, "at-two-levels");
        assert_eq!((s, k), (Status::Rejected, Some(EK::NoProofFound)), "{m}");
        let (s, _, m) = verdict(c, "at-one-level");
        assert_eq!(s, Status::Admitted, "{m}");
    });
}

const RECORDS: &str = r#"
record Small (n : ℕ) : Type 0 where
  small : n ≤ suc zero

record Both (a b : ℕ) : Type 0 where
  lo : a ≤ b
  hi : b ≤ a

data Ok : ℕ → Type 0 where
  ok : (n : ℕ) → Ok n

use-small : (n : ℕ) → Small n → Ok n
use-small n s = ok n
"#;

/// Whether a refusal of `it`, which `text` declares, tells of the pass with a record's constructor; `it`'s verdict; its steps.
fn built(text: &str) -> (usize, (Status, Option<EK>, String), u64) {
    built_within(None, text)
}

/// [`built`], where that pass may take `most` steps, so that a small text meets its count.
fn built_within(most: Option<u64>, text: &str) -> (usize, (Status, Option<EK>, String), u64) {
    let src = format!("{PRE}{RECORDS}\n{text}\n");
    antt_terms::with_large_stack(move |_| {
        crate::session::hooks::COUNTS_OF_SEARCH.set([most, None]);
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        crate::session::hooks::COUNTS_OF_SEARCH.set([None; 2]);
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        (
            passes_told(d, "building-records"),
            verdict(&c, "it"),
            own_steps(d),
        )
    })
}

/// A goal or a premise that is a record or a pair is proved by its fields: its constructor is one more rule, in a search that is made
/// when the others have found nothing. A field is proved as any goal is: by a hypothesis, by a lemma, by a field of a hypothesis, by its own fields.
/// A field on which a later field's type depends is taken from what proves the later one, as a lemma's middle term is.
#[test]
fn a_goal_that_is_a_record_is_proved_by_its_fields() {
    for text in [
        // (a premise of a listed lemma; the goal itself; a pair; three parts; a record in a pair in a pair)
        "it : (n : ℕ) → n ≤ suc zero → Ok n\nit n h = search use-small",
        "it : (n : ℕ) → n ≤ suc zero → Small n\nit n h = search",
        "it : (a b : ℕ) → a ≤ b → b ≤ a → (a ≤ b) × (b ≤ a)\nit a b p q = search",
        "it : (a b : ℕ) → a ≤ b → b ≤ a → (a ≤ b) × (b ≤ a) × (a ≤ b)\nit a b p q = search",
        "it : (a b : ℕ) → a ≤ b → Small a → ((a ≤ b) × Small a) × (a ≤ b)\nit a b p s = search",
        // (fields by lemmas; out of one record into another; a function into a pair; a pair of functions)
        "it : (a b : ℕ) → a ≤ b → (a ≤ suc b) × (suc a ≤ suc b)\nit a b h = search (≤-step, ≤-suc)",
        "it : (a b : ℕ) → Both a b → Both b a\nit a b c = search",
        "it : (a b : ℕ) → a ≤ b → (c : ℕ) → b ≤ c → (a ≤ b) × (b ≤ c)\nit a b h = search",
        "it : (a b : ℕ) → (a ≤ b → a ≤ b) × (b ≤ a → b ≤ a)\nit a b = search",
        // (the first field is shown by the hypothesis that proves the second)
        "it : (P : ℕ → Type 0) (k : ℕ) → P k → (n : ℕ) × P n\nit P k h = search",
    ] {
        let (_, (status, kind, message), _) = built(text);
        assert_eq!(
            (status, kind),
            (Status::Admitted, None),
            "{text}: {message}"
        );
    }
}

/// What an earlier search proves keeps its proof, at the steps that it took: the pass with the constructor is not made. A hypothesis or a lemma that proves the
/// record whole is such a proof.
#[test]
fn the_pass_with_the_constructor_is_made_last_and_only_at_need() {
    for text in [
        "it : (a b : ℕ) → (a ≤ b) × (b ≤ a) → a ≤ b → b ≤ a → (a ≤ b) × (b ≤ a)\nit a b w p q = search",
        "it : (mk : (n : ℕ) → n ≤ suc zero → Small n) (n : ℕ) → n ≤ suc zero → Ok n\nit mk n h = search use-small",
        "it : (m n : ℕ) → m ≤ n → suc m ≤ suc n\nit m n h = search ≤-suc",
    ] {
        let (_, (status, kind, message), _) = built(text);
        assert_eq!(
            (status, kind),
            (Status::Admitted, None),
            "{text}: {message}"
        );
    }
    // (nor where no goal that was met is a record: a failing call then costs what it did)
    let (passes, (status, kind, _), _) = built("it : (m n : ℕ) → m ≤ n\nit m n = search ≤-suc");
    assert_eq!((status, kind), (Status::Rejected, Some(EK::NoProofFound)));
    assert_eq!(passes, 0);
}

/// What the pass refuses, and what the refusal tells: the constructor among the rules that fit, and the goal's own fields of which no proof was found.
#[test]
fn what_the_pass_with_the_constructor_refuses() {
    let refused = |text: &str| {
        let (passes, (status, kind, message), _) = built(text);
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::NoProofFound)),
            "{text}: {message}"
        );
        assert_eq!(passes, 1, "{text}");
        message
    };
    let one = refused("it : (a b : ℕ) → a ≤ b → (a ≤ b) × (b ≤ a)\nit a b p = search");
    assert!(one.contains("no proof was found of `.1`. Searched for by itself, the first part that is left is `.1`, `b ≤ a`; what is tried: "), "{one}");
    let two = refused("it : (a b : ℕ) → Both a b\nit a b = search");
    assert!(
        two.contains("no proof was found of `.lo`, `.hi`. Searched for by itself"),
        "{two}"
    );
    // (no hypothesis shows the first field: nothing is guessed for it)
    let none = refused("it : (P : ℕ → Type 0) (k : ℕ) → (n : ℕ) × P n\nit P k = search");
    assert!(!none.contains("Of the goal's own fields"), "{none}");
    // (five lemmas deep, the constructor counted as one: here the hypothesis `f`, and five pairs in its premise)
    let deep = "((((a ≤ b × a ≤ b) × a ≤ b) × a ≤ b) × a ≤ b) × a ≤ b";
    let text =
        format!("it : (G : Type 0) (a b : ℕ) → a ≤ b → ({deep} → G) → G\nit G a b p f = search");
    let met = refused(&text);
    assert!(met.contains("It stopped 5 lemmas deep"), "{met}");
    let (_, (status, ..), _) = built(&format!("{text} depth 6"));
    assert_eq!(status, Status::Admitted);
    // (Six pairs as the call's own goal meet that bound too. Such a goal goes on to its parts, and each part has the call's depth to itself.)
    let (_, (status, ..), _) = built(&format!(
        "it : (a b : ℕ) → a ≤ b → ({deep}) × a ≤ b\nit a b p = search"
    ));
    assert_eq!(status, Status::Admitted);
}

/// A field that is left unproved may be named by a later field's type though nothing depends on it: the later field is still looked for, and what names the first is
/// read back. (A variable of no context stood in for it once, and the kernel panicked at the read-back.)
#[test]
fn a_field_that_is_left_may_be_named_by_a_later_fields_type() {
    let (_, (status, kind, message), _) = built(
        "abbrev Ig : {A : Type 0} → A → Type 0\nIg _ = ℕ\n\nit : (P : Type 0) → (a : P) × (Ig a ≡ Ig a)\nit P = search",
    );
    assert_eq!(
        (status, kind),
        (Status::Rejected, Some(EK::NoProofFound)),
        "{message}"
    );
    assert!(
        message.contains("no proof was found of `.0`. Searched for by itself"),
        "{message}"
    );
}

/// The constructor's type is written with the sharing of the goal's parts kept: a goal that is a small graph and a large tree is proved in few steps.
#[test]
fn a_record_whose_parts_are_shared_is_built_with_no_tree() {
    let lets: String = (1..=24)
        .map(|n| format!("let x{n} : T = nd x{} x{} in ", n - 1, n - 1))
        .collect();
    let (_, (status, kind, message), steps) = built(&format!(
        "data T : Type 0 where\n  lf : T\n  nd : T → T → T\n\ndata Pr : T → Type 0 where\n  pr : (t : T) → Pr t\n\n\
         record Rc (t : T) : Type 0 where\n  f : Pr t\n\nit : (x0 : T) → Rc ({lets}x24)\nit x0 = search pr"
    ));
    assert_eq!((status, kind), (Status::Admitted, None), "{message}");
    assert!(steps < 100_000, "{steps} steps");
}

/// Where the pass with the constructor breaks off, the refusal says so. It does not say of that pass that every way was tried, nor that the search with the
/// fields broke off, and it lists no constructor among the rules that fit.
#[test]
fn the_pass_with_the_constructor_breaks_off_in_words() {
    let (passes, (status, kind, message), steps) = built_within(
        Some(300),
        "Inf : ℕ → ℕ → Type 0\nInf zero m = ℕ\nInf (suc n) m = (zero ≤ m) × Inf n (suc m)\n\n\
         ten : ℕ\nten = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))\n\n\
         add : ℕ → ℕ → ℕ\nadd zero m = m\nadd (suc n) m = suc (add n m)\n\n\
         it : Inf (add ten (add ten ten)) zero\nunfolding Inf add ten\nit = search ≤-zero depth 40",
    );
    assert_eq!(
        (status, kind),
        (Status::Rejected, Some(EK::NoProofFound)),
        "{message}"
    );
    assert!(passes >= 1);
    assert!(steps < 3_000_000, "{steps} steps");
    assert!(
        message.contains("The last search, which proves a record or a pair by its fields, broke off: it may take 1000000 steps."),
        "{message}"
    );
    assert!(
        !message.contains("record { … }") && !message.contains("The search with them broke off"),
        "{message}"
    );
}

/// Where that pass breaks off, the goal's parts are searched for all the same. Only congruence closure proves the last part of this one.
#[test]
fn the_parts_are_searched_for_after_that_pass_broke_off() {
    let (_, (status, kind, message), steps) = built_within(
        Some(300),
        "Inf : ℕ → ℕ → ℕ → ℕ → Type 0\nInf x z zero m = x ≡ z\nInf x z (suc n) m = (zero ≤ m) × Inf x z n (suc m)\n\n\
         ten : ℕ\nten = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))\n\n\
         add : ℕ → ℕ → ℕ\nadd zero m = m\nadd (suc n) m = suc (add n m)\n\n\
         it : (x y z : ℕ) → x ≡ y → y ≡ z → Inf x z (add ten (add ten ten)) zero\nunfolding Inf add ten\nit x y z e f = search ≤-zero depth 40",
    );
    assert_eq!((status, kind), (Status::Admitted, None), "{message}");
    assert!(steps < 2_000_000, "{steps} steps");
}

/// `simp`'s side conditions build none: what `simp` rewrites does not move.
#[test]
fn a_side_condition_that_is_a_record_is_not_built() {
    let (_, (status, kind, _), _) = built(
        "it : (same : (a b : ℕ) → Both a b → suc a ≡ suc b) (a b : ℕ) → a ≤ b → b ≤ a → suc a ≡ suc b\nit same a b p q = simp (same a b) (λ _. suc b)",
    );
    assert_eq!(
        (status, kind),
        (Status::Rejected, Some(EK::RewriteNoOccurrence))
    );
}

/// A tactic's comparisons solve nothing, so a hypothesis whose type is still open fits no goal. Passed over, it left the call another proof than the same text has
/// with antt's own solution written in: `left-open x` computed to `x`, and `written x` to `suc zero`. The call waits while it can, until a
/// later argument has decided the type (spec §4.5), and the two are one term. The other texts are each of a kind of its own:
/// the open part under a computation that is stuck on it, a hypothesis that is listed, and one that would settle a lemma's middle term.
#[test]
fn a_call_waits_for_the_types_of_its_hypotheses() {
    let src = format!(
        "{PRE}
abbrev k9 : {{B : Type 0}} → (B → ℕ) → B → ℕ
k9 f x = f x

abbrev left-open : ℕ → ℕ
left-open x = k9 (λ h. search) (suc zero)

abbrev written : ℕ → ℕ
written x = k9 {{B = ℕ}} (λ h. search) (suc zero)

the-innermost : (x : ℕ) → left-open x ≡ suc zero
the-innermost x = λ _. suc zero

as-written : (x : ℕ) → left-open x ≡ written x
as-written x = λ _. left-open x

abbrev by_first_of : ℕ → ℕ
by_first_of x = k9 (λ h. first_of (first_of (search, assumption), assumption)) (suc zero)

waits_for_its_calls : (x : ℕ) → by_first_of x ≡ suc zero
waits_for_its_calls x = λ _. suc zero

abbrev same : ℕ → ℕ
same a = a

unfoldable same_suc : (a b : ℕ) → same (suc a) ≡ suc a
same_suc a b = λ _. suc a

abbrev after_a_blank : ℕ → ℕ
after_a_blank x = k9 (λ h. first_of (simp (same_suc _ _), search)) (suc zero)

waits_after_a_blank : (x : ℕ) → after_a_blank x ≡ suc zero
waits_after_a_blank x = λ _. suc zero

abbrev id : {{A : Type 0}} → A → A
id a = a

abbrev under-an-inner-call : ℕ → ℕ
under-an-inner-call x = k9 (id (λ h. search)) (suc zero)

waits-past-the-inner-call : (x : ℕ) → under-an-inner-call x ≡ suc zero
waits-past-the-inner-call x = λ _. suc zero

k8 : {{B : Type 0}} → (a b : ℕ) → (B → a ≤ b) → B → ℕ
k8 a b f x = zero

only-the-open-one-proves-it : (a b : ℕ) → a ≤ b → ℕ
only-the-open-one-proves-it a b p = k8 a b (λ h. search) p

abbrev add : ℕ → ℕ → ℕ
add zero m = m
add (suc n) m = suc (add n m)

data W : ℕ → Type 0 where
  w : (n : ℕ) → ℕ → W n

abbrev unw : {{n : ℕ}} → W n → ℕ
unw (w _ k) = k

abbrev k18 : {{n : ℕ}} → (W (add n (suc zero)) → W (suc (suc zero))) → W n → ℕ
k18 {{n}} f u = unw (f (w (add n (suc zero)) zero))

abbrev stuck-on-what-is-open : W (suc (suc zero)) → W (suc zero) → ℕ
stuck-on-what-is-open v u = k18 (λ h. search) u

takes-the-innermost : stuck-on-what-is-open (w _ (suc zero)) (w _ zero) ≡ zero
takes-the-innermost = λ _. zero

abbrev k9b : {{B : Type 0}} → (B → ℕ → ℕ) → B → ℕ → ℕ
k9b f b n = f b n

abbrev listed-and-open : ℕ → ℕ → ℕ
listed-and-open y u = k9b (λ h x. search h) u y

takes-what-is-listed : (y u : ℕ) → listed-and-open y u ≡ u
takes-what-is-listed y u = λ _. u

abbrev mkW : (n : ℕ) → W n
mkW n = w n zero

abbrev k110 : (n : ℕ) → W n → n ≡ suc zero → ℕ
k110 n u e = unw u

abbrev a-listed-term-of-an-open-type : W (suc zero) → ℕ
a-listed-term-of-an-open-type v = let m : ℕ = _ in k110 m (search (mkW m)) (λ _. suc zero)

takes-the-listed-term : a-listed-term-of-an-open-type (w _ (suc zero)) ≡ zero
takes-the-listed-term = λ _. zero
"
    );
    with(&src, |c| {
        for d in &c.decls {
            let (status, kind, message) = verdict(c, &d.name);
            assert_eq!(
                (status, kind),
                (Status::Admitted, None),
                "{}: {message}",
                d.name
            );
            assert!(
                !d.notes.iter().any(|(_, m)| m.contains("was called while")),
                "{}: {:?}",
                d.name,
                d.notes
            );
        }
    });
}

/// A large proof that a `let` binds while nothing is open is not read back to see whether it is determined.
#[test]
fn what_stood_while_nothing_was_open_is_not_read_back() {
    let src = format!(
        "{PRE}
data L : Type 0 where
  nil : L
  cons : ℕ → L → L

abbrev many : ℕ → L → L
many zero xs = xs
many (suc n) xs = cons zero (many n xs)

abbrev twice : ℕ → ℕ
twice zero = zero
twice (suc n) = suc (suc (twice n))

abbrev long : L → L
long xs = many (twice (twice (twice (twice (twice (twice (twice (twice (suc zero))))))))) xs

k : {{B : Type 0}} → (B → ℕ) → B → ℕ
k f x = f x

left_open : (xs ys : L) → xs ≡ ys → ℕ → ℕ
left_open xs ys p n = let e : long xs ≡ long ys = rw p (λ _. long ys) in k (λ h. search) xs

written : (xs ys : L) → xs ≡ ys → ℕ → ℕ
written xs ys p n = let e : long xs ≡ long ys = rw p (λ _. long ys) in k {{B = L}} (λ h. search) xs
"
    );
    with(&src, |c| {
        let steps = |name: &str| {
            assert_eq!(verdict(c, name).0, Status::Admitted, "{name}");
            let d = c.decls.iter().find(|d| d.name == name).expect("reported");
            d.steps.elaboration
        };
        let (left_open, written) = (steps("left_open"), steps("written"));
        assert!(
            left_open < written + 3_000,
            "left open: {left_open} steps; written: {written}"
        );
    });
}

/// So too in a case of a local `elim`. A case is closed before the tree goes on, and what its body has postponed is tried once more at its end (the matches specification, 9.7); but a call that
/// waits for a metavariable that is OLDER than the case, here the `{B}` of `k9`, which the next argument decides, gets no last try there: the case is refused on that wait, the form's check
/// waits with it (16.3), and the form is read again. Tried at the case's end, `search` passed `h` over and took `x`.
#[test]
fn a_call_in_a_case_of_a_local_elim_waits_for_the_types_of_its_hypotheses() {
    let src = format!(
        "{PRE}
abbrev k9 : {{B : Type 0}} → (B → ℕ) → B → ℕ
k9 f x = f x

data Two : Type 0 where
  one two : Two

abbrev in-a-case : Two → ℕ → ℕ
in-a-case t x = k9 (λ h. elim t [ one ↦ search | two ↦ search ]) (suc zero)

takes-the-innermost : (x : ℕ) → in-a-case one x ≡ suc zero
takes-the-innermost x = λ _. suc zero

abbrev in-a-case-of-a-case : Two → Two → ℕ → ℕ
in-a-case-of-a-case t u x = k9 (λ h. elim t [ one ↦ elim u [ one ↦ search | two ↦ x ] | two ↦ x ]) (suc zero)

takes-the-innermost-there-too : (x : ℕ) → in-a-case-of-a-case one one x ≡ suc zero
takes-the-innermost-there-too x = λ _. suc zero
"
    );
    with(&src, |c| {
        for d in &c.decls {
            let (status, kind, message) = verdict(c, &d.name);
            assert_eq!(
                (status, kind),
                (Status::Admitted, None),
                "{}: {message}",
                d.name
            );
            assert!(
                !d.notes.iter().any(|(_, m)| m.contains("was called while")),
                "{}: {:?}",
                d.name,
                d.notes
            );
        }
    });
}

/// A call waits until its text ends. Where nothing has decided the type by then, it is refused; beside a hole it goes by what is known, and says so in a note.
#[test]
fn a_call_that_can_wait_no_longer_says_what_it_passed_over() {
    let src = format!(
        "{PRE}
k10 : {{B : Type 0}} → (B → ℕ) → ℕ
k10 f = zero

at-the-end : ℕ → ℕ
at-the-end x = let c : ℕ = _ in let y : ℕ = k10 {{B = x ≤ c}} (λ h. search) in let e : c ≡ zero = λ _. zero in y

in-no-application : (x : ℕ) → x ≤ zero → ℕ
in-no-application x = let c : ℕ = _ in let f : x ≤ c → ℕ = λ g. search in let e : c ≡ zero = λ _. zero in f

never : ℕ → ℕ
never x = let c : ℕ = _ in let f : x ≤ c → ℕ = λ g. search in x

sketch : ℕ → ℕ
sketch x = let c : ℕ = _ in let f : x ≤ c → ℕ = λ g. search in ?
"
    );
    with(&src, |c| {
        let said = "`search` was called while this was not yet determined: the value of the hypothesis `c`, the type of the hypothesis `g`. It went by what is known";
        for (n, status) in [
            ("at-the-end", Status::Admitted),
            ("in-no-application", Status::Admitted),
            ("never", Status::Rejected),
            ("sketch", Status::HasHoles),
        ] {
            let d = c.decls.iter().find(|d| d.name == n).expect("a report");
            assert_eq!(d.status, status, "{n}: {:?}", d.errors);
            let told = |words| d.notes.iter().any(|(_, m)| m.contains(words));
            assert_eq!(
                [told("was called while"), told(said)],
                [n == "sketch"; 2],
                "{n}: {:?}",
                d.notes
            );
        }
    });
}

/// Each call that passes over an open hypothesis has a note, and only one of the notes says what follows from that.
#[test]
fn what_follows_from_passing_over_a_hypothesis_is_said_once() {
    let src = format!(
        "{PRE}
three : ℕ → ℕ
three x = let c : ℕ = _ in let f : x ≤ c → ℕ = λ g. let a : ℕ = search in let b : ℕ = search in search in ?
"
    );
    with(&src, |c| {
        let d = (c.decls.iter().find(|d| d.name == "three")).expect("a report");
        let told = (d.notes.iter()).filter(|(_, m)| m.contains("was called while"));
        let whole: Vec<bool> = told.map(|(_, m)| m.contains("It went by")).collect();
        assert_eq!(whole, [true, false, false], "{:?}", d.notes);
    });
}

/// The refusal by which a call waits for what it goes by, as data. It is shown where nothing can put the call off: an entry of a list is
/// read by itself. Of each row's text: the place of the refusal and its whole matter, as `antt report` writes it.
#[test]
fn the_refusal_by_which_a_call_waits_is_data() {
    use super::matter_decl::{bare, hold, hold_words};
    use serde_json::{Value, json};
    let waits = |tactic: &str, name: &str, open_in: &str| {
        json!({
            "code": "tactic-waits-for-what-it-goes-by", "class": "not-determined-yet", "tactic": bare(tactic),
            "found": {
                "tactic": bare(tactic), "goes_by": { "form": "hypothesis", "name": bare(name) }, "open_in": { "form": open_in },
                "refusal": { "kind": "CannotInfer", "matter": "…" },
            },
        })
    };
    const OPEN: &str = "over : {B : Type 0} → (B → ℕ) → ℕ\nover f = zero\n";
    let rows: Vec<(String, &str, Value)> = vec![
        (
            format!("{OPEN}t : ℕ → ℕ\nt x = search (over (λ h. search))"),
            "search",
            waits("search", "h", "type"),
        ),
        (
            format!("{OPEN}t : ℕ → ℕ\nt x = search (over (λ h. cc))"),
            "cc",
            waits("cc", "h", "type"),
        ),
        (
            format!("{OPEN}t : ℕ → ℕ\nt x = search (over (λ h. omega))"),
            "omega",
            waits("omega", "h", "type"),
        ),
        // (the value that a `let` has bound, where the type is known)
        (
            format!(
                "{OPEN}t : ℕ → ℕ\nt x = search (let c : ℕ = _ in over {{B = ℕ}} (λ h. search))"
            ),
            "search",
            waits("search", "c", "value"),
        ),
        // (where others read the term, whatever the tactic)
        (
            format!("{OPEN}abbrev t : ℕ → ℕ\nt x = over (λ h. search)"),
            "search",
            json!({
                "code": "tactic-waits-where-its-term-is-read", "class": "not-determined-yet", "tactic": bare("search"),
                "found": { "tactic": bare("search"), "refusal": { "kind": "CannotInfer", "matter": "…" } },
            }),
        ),
    ];
    let texts: Vec<String> = rows
        .iter()
        .map(|(text, ..)| format!("{PRE}\n{text}\n"))
        .collect();
    let rows: Vec<(&str, &str, Value)> = (texts.iter().zip(&rows))
        .map(|(text, (_, at, matter))| (&**text, *at, matter.clone()))
        .collect();
    hold(&rows);
    hold_words(
        &rows,
        &[
            "`search`: the type of the hypothesis `h` is not yet determined — it mentions ?0 (the implicit argument {B} of `over`). `search` goes by that, and waits until it is known",
            "`cc`: the type of the hypothesis `h` is not yet determined — it mentions ?0 (the implicit argument {B} of `over`). `cc` goes by that, and waits until it is known",
            "`omega`: the type of the hypothesis `h` is not yet determined — it mentions ?0 (the implicit argument {B} of `over`). `omega` goes by that, and waits until it is known",
            "`search`: the value of the hypothesis `c` is not yet determined — it mentions ?0 (`_`). `search` goes by that, and waits until it is known",
            "`search`: the type of `h` is not yet determined — it mentions ?0 (the implicit argument {B} of `over`). In a signature, a `data` or `record` declaration, a `mod` or `open` line, or the body of an `abbrev` or `unfoldable` definition, a tactic is called only when its goal and every variable around it are determined",
        ],
    );
}

/// What `search` finds, as data: of each row's text the place of the refusal and its whole matter, as `antt report` writes it, so that every field is held, printed or not.
#[test]
fn refusals_as_data() {
    use super::matter_decl::{admitted, bare, hold, hold_words};
    use serde_json::{Value, json};
    let by = |tactic: &str, code: &str, class: &str, found: Value| json!({ "code": code, "class": class, "tactic": bare(tactic), "found": found });
    let of = |code: &str, class: &str, found: Value| by("search", code, class, found);
    let entry = |written: &str, item: Value, set: Value| json!({ "written": written, "item": item, "brought_by": set });
    let named = |name: &str| entry(name, admitted(name), Value::Null);
    let lemma = |name: &str| json!({ "form": "lemma", "entry": named(name), "shown": name });
    // Three things are tried at every call that fails, and in most rows they find nothing to go by: the walk over the fields of records, the walk that runs lemmas forward, the closure.
    let fields = |tried: usize, a_function: Value| {
        json!({
            "form": "with-fields", "tried": tried, "broke_off_after": null, "a_function": a_function,
            "not_looked_into": { "bound": null, "above_type_0": null, "sealed": [], "and_more_sealed": false },
        })
    };
    let forward =
        || json!({ "form": "forward", "yielded": 0, "ended": null, "walk_stopped_at": null });
    let closure = || json!({ "form": "closure", "came_to": { "form": "nothing-to-go-by" } });
    let found_nothing = |form: &str| json!({ "form": form, "ended": { "form": "found-nothing" } });
    // `told`, with every other field as the plainest refusal of a call with a list of bare names has it
    let searched = |goal: &str, told: Value| {
        let mut all = json!({
            "goal": goal, "depth": 5, "fits": 1000, "has_a_list": true, "fitting": [], "sought_what_fits": true, "end_alike": [], "at_listed_terms": [], "fields_left_unproved": [], "shows_a_call_that_was_read": false,
            "lists_a_bare_name": true, "entered_the_goal": false, "shut": null, "passes": [fields(0, Value::Null), forward(), closure()],
        });
        for (key, value) in told.as_object().expect("an object") {
            all[key] = value.clone();
        }
        all
    };
    // (the first part of the goal of which no proof was found)
    let left = |field: &str, part: &str| {
        json!({ "form": "its-parts", "came_to": {
            "form": "left", "path": [bare(field)], "part": part, "met": null, "by_omega": null, "by_the_closure": { "form": "nothing-to-go-by" },
        } })
    };
    let no_proof = |goal: &str, told: Value| {
        of(
            "search-no-proof",
            "nothing-found",
            json!({ "searched": searched(goal, told) }),
        )
    };
    let within = |met: Value, goal: &str, told: Value| {
        of(
            "search-no-proof-within-its-bounds",
            "bound-met",
            json!({ "met": met, "searched": searched(goal, told) }),
        )
    };
    let no_list = json!({ "has_a_list": false, "lists_a_bare_name": false });
    let with = |mut more: Value, base: &Value| {
        for (key, value) in base.as_object().expect("an object") {
            more[key] = value.clone();
        }
        more
    };
    let rows: Vec<(String, &str, Value)> = vec![
        // every way was tried, and nothing fits
        ("t : (m n : ℕ) → m ≤ n\nt m n = search".into(), "search", no_proof("m ≤ n", no_list.clone())),
        // THE ENTRY AT FAULT: a lemma that fits, with the item that it names, its whole name and its module
        ("t : (m n : ℕ) → suc m ≤ suc n\nt m n = search ≤-suc".into(), "search ≤-suc", no_proof("suc m ≤ suc n", json!({ "fitting": [lemma("≤-suc")] }))),
        // (a constructor is told as the list writes it)
        (
            "t : (m n : ℕ) → suc m ≤ suc n\nt m n = search s≤".into(),
            "search s≤",
            no_proof("suc m ≤ suc n", json!({ "fitting": [{ "form": "lemma", "entry": named("s≤"), "shown": null }] })),
        ),
        // (an entry that is a term names no item)
        (
            "t : (n : ℕ) → zero ≤ suc n\nt n = search (≤-step zero)".into(),
            "search (≤-step zero)",
            no_proof(
                "0 ≤ suc n",
                json!({ "lists_a_bare_name": false, "fitting": [{ "form": "lemma", "entry": entry("≤-step zero", Value::Null, Value::Null), "shown": "≤-step 0" }] }),
            ),
        ),
        // (a set's members, each with the set that brought it)
        (
            "ruleset Order = (≤-step, ≤-suc)\nt : (m n : ℕ) → suc m ≤ suc n\nt m n = search Order".into(),
            "search Order",
            no_proof(
                "suc m ≤ suc n",
                json!({ "fitting": [
                    { "form": "lemma", "entry": entry("≤-step", admitted("≤-step"), json!("Order")), "shown": "≤-step" },
                    { "form": "lemma", "entry": entry("≤-suc", admitted("≤-suc"), json!("Order")), "shown": "≤-suc" },
                ] }),
            ),
        ),
        // (an entry that the list writes itself counts as written there, though a set has brought it first)
        (
            "ruleset Order = (≤-step, ≤-suc)\nt : (m n : ℕ) → suc m ≤ suc n\nt m n = search (Order, ≤-suc)".into(),
            "search (Order, ≤-suc)",
            no_proof(
                "suc m ≤ suc n",
                json!({ "fitting": [
                    { "form": "lemma", "entry": entry("≤-step", admitted("≤-step"), json!("Order")), "shown": "≤-step" },
                    lemma("≤-suc"),
                ] }),
            ),
        ),
        (
            "t : (P : ℕ → Type 0) (step : (n : ℕ) → P n → P (suc n)) → P (suc zero)\nt P step = search".into(),
            "search",
            no_proof("P 1", with(json!({ "fitting": [{ "form": "hypothesis", "shown": "step" }] }), &no_list)),
        ),
        // the call's two bounds
        (
            "t : (k : ℕ) → k ≤ suc (suc k)\nt k = search (≤-step, ≤-refl) depth 1".into(),
            "search (≤-step, ≤-refl) depth 1",
            within(json!({ "form": "depth" }), "k ≤ suc (suc k)", json!({ "depth": 1, "fitting": [lemma("≤-step")] })),
        ),
        (
            "t : (k : ℕ) → k ≤ suc (suc k)\nt k = search (≤-step, ≤-refl) fits 1".into(),
            "search (≤-step, ≤-refl) fits 1",
            within(json!({ "form": "count", "a_way_takes": null }), "k ≤ suc (suc k)", json!({ "fits": 1, "fitting": [lemma("≤-step")] })),
        ),
        // (a bound of 0: nothing is run forward either)
        (
            "t : (k : ℕ) → k ≤ k\nt k = search ≤-refl depth 0".into(),
            "search ≤-refl depth 0",
            within(json!({ "form": "depth" }), "k ≤ k", json!({ "depth": 0, "fitting": [lemma("≤-refl")], "passes": [fields(0, Value::Null), closure()] })),
        ),
        // what was tried besides
        (
            "t : (a c : ℕ) → a ≤ c\nt a c = search ≤-trans".into(),
            "search ≤-trans",
            no_proof("a ≤ c", json!({ "fitting": [lemma("≤-trans")], "passes": [{ "form": "with-unknowns" }, fields(0, Value::Null), forward(), closure()] })),
        ),
        (
            format!("{WORDS}t : (x y : ℕ) → Good (λ w. p x (p y w))\nt x y = search step"),
            "search step",
            no_proof(
                "Good (λ w. p x (p y w))",
                json!({
                    "fitting": [{ "form": "lemma", "entry": named("step"), "shown": null }],
                    "passes": [{ "form": "with-unknowns" }, fields(0, Value::Null), found_nothing("under-binders"), forward(), closure()],
                }),
            ),
        ),
        // (the count, where unknowns were kept: a way of closing a premise that holds one takes 10 of it)
        (
            "t : (a b d e f g c : ℕ) → (a ≤ b) × (a ≤ d) × (a ≤ e) × (a ≤ f) × (a ≤ g) × (b ≤ a) × (b ≤ d) × (b ≤ e) × (b ≤ f) × (b ≤ g) × (d ≤ a) × (d ≤ b) × (d ≤ e) × (d ≤ f) × (d ≤ g) × (e ≤ a) × (e ≤ b) × (e ≤ d) × (e ≤ f) × (e ≤ g) × (f ≤ a) × (f ≤ b) × (f ≤ d) × (f ≤ e) × (f ≤ g) × (g ≤ a) × (g ≤ b) × (g ≤ d) × (g ≤ e) × (g ≤ f) → a ≤ c\nt a b d e f g c h = search ≤-trans".into(),
            "search ≤-trans",
            within(
                json!({ "form": "count", "a_way_takes": 10 }),
                "a ≤ c",
                json!({
                    "fitting": [lemma("≤-trans")],
                    "passes": [
                        { "form": "with-unknowns" },
                        fields(30, Value::Null),
                        { "form": "with-fields-and-unknowns" },
                        forward(),
                        found_nothing("every-premise"),
                        closure(),
                    ],
                }),
            ),
        ),
        (
            "t : (a b : ℕ) → a ≤ b → (a ≤ b) × (b ≤ a)\nt a b p = search".into(),
            "search",
            no_proof(
                "a ≤ b × b ≤ a",
                with(
                    json!({
                        "fitting": [{ "form": "the-goals-constructor" }], "fields_left_unproved": [bare("1")],
                        "passes": [
                            fields(0, Value::Null),
                            found_nothing("building-records"),
                            forward(),
                            closure(),
                            left("1", "b ≤ a"),
                        ],
                    }),
                    &no_list,
                ),
            ),
        ),
        // What a field that stands after one left unproved wanted is told.
        (
            "axiom Q : Type 0\naxiom Q2 : ℕ → Type 0\naxiom cnd2 : ℕ → ℕ\naxiom cnd2-is : (a : ℕ) → Q2 a → cnd2 a ≡ zero\n\nrecord R (a : ℕ) : Type 0 where\n  f0 : Q\n  f1 : cnd2 a ≤ zero\n\nt : (a : ℕ) → R a\nt a = search (cnd2-is, ≤-refl)".into(),
            "search (cnd2-is, ≤-refl)",
            no_proof(
                "R a",
                json!({
                    "fitting": [{ "form": "the-goals-constructor" }], "fields_left_unproved": [bare("f0"), bare("f1")],
                    "passes": [
                        fields(0, Value::Null),
                        found_nothing("building-records"),
                        forward(),
                        {
                            "form": "rewriting", "ended": { "form": "found-nothing" }, "equations": [named("cnd2-is")], "more_equations": 0, "stopped": [],
                            "wanted": [{ "equation": named("cnd2-is"), "fits_a_part_of": "cnd2 a ≤ 0", "premise": "Q2 a" }], "more_wanted": 0, "rewritten_to": null,
                        },
                        closure(),
                        left("f0", "Q"),
                    ],
                }),
            ),
        ),
        (
            "t : (a b c : ℕ) → (a ≤ b) × ((n : ℕ) → n ≤ c) → c ≤ a\nt a b c h = search".into(),
            "search",
            no_proof("c ≤ a", with(json!({ "passes": [fields(2, json!("h.1")), forward(), closure()] }), &no_list)),
        ),
        (
            "t : (a b : ℕ) → a ≤ b → b ≤ a\nt a b h = search ≤-step".into(),
            "search ≤-step",
            within(
                json!({ "form": "depth" }),
                "b ≤ a",
                json!({ "end_alike": [named("≤-step")], "passes": [
                    fields(0, Value::Null),
                    { "form": "forward", "yielded": 5, "ended": { "form": "found-nothing" }, "walk_stopped_at": { "form": "depth" } },
                    closure(),
                ] }),
            ),
        ),
        (
            "t : (a b c : ℕ) → a ≡ b → a ≡ c\nt a b c p = search".into(),
            "search",
            no_proof(
                "a ≡ c",
                with(
                    json!({ "passes": [
                        fields(0, Value::Null),
                        forward(),
                        found_nothing("congruence"),
                        { "form": "closure", "came_to": { "form": "does-not-join-the-sides", "cut_short": false } },
                    ] }),
                    &no_list,
                ),
            ),
        ),
        (
            "t : (a b : ℕ) → a ≡ b → suc a ≤ zero\nt a b p = search p".into(),
            "search p",
            no_proof(
                "suc a ≤ 0",
                json!({
                    "lists_a_bare_name": false, "fitting": [{ "form": "rewriting" }],
                    "passes": [
                        fields(0, Value::Null),
                        forward(),
                        {
                            "form": "rewriting", "ended": { "form": "found-nothing" }, "equations": [entry("p", Value::Null, Value::Null)], "more_equations": 0, "stopped": [],
                            "wanted": [], "more_wanted": 0, "rewritten_to": "suc b ≤ 0",
                        },
                        closure(),
                    ],
                }),
            ),
        ),
        // (an equation that fits a part of the goal, and the premise for want of which it was not applied)
        (
            "axiom cond : (a : ℕ) → a ≤ zero → suc a ≡ zero\nt : (a : ℕ) → suc a ≤ zero\nt a = search cond".into(),
            "search cond",
            no_proof(
                "suc a ≤ 0",
                json!({ "passes": [
                    fields(0, Value::Null),
                    forward(),
                    {
                        "form": "rewriting", "ended": { "form": "found-nothing" }, "equations": [named("cond")], "more_equations": 0, "stopped": [],
                        "wanted": [{ "equation": named("cond"), "fits_a_part_of": null, "premise": "a ≤ 0" }], "more_wanted": 0, "rewritten_to": null,
                    },
                    closure(),
                ] }),
            ),
        ),
        // a hypothesis ends in an empty type, and nothing proves its premise: the search for a proof of that type is listed, last, and no word says so
        (
            "t : (m n : ℕ) → (m ≤ n → ⊥) → n ≤ m\nt m n never = search".into(),
            "search",
            no_proof(
                "n ≤ m",
                with(json!({ "passes": [fields(0, Value::Null), forward(), closure(), found_nothing("an-empty-type")] }), &no_list),
            ),
        ),
        // the refusals of one entry, each at the entry
        (
            "t : (k : ℕ) → k ≤ k\nt k = search (← ≤-refl)".into(),
            "≤-refl",
            of("search-mark-on-what-ends-in-no-path", "entry-unusable", json!({ "entry": entry("← ≤-refl", admitted("≤-refl"), Value::Null) })),
        ),
        (
            "t : (k : ℕ) → k ≤ k → k ≤ k\nt k h = search (← h)".into(),
            "h",
            of("search-mark-on-what-ends-in-no-path", "entry-unusable", json!({ "entry": entry("← h", Value::Null, Value::Null) })),
        ),
        // the goal is open: the elaborator's refusal is held, whole. (That place of the elaborator's is not converted, so what is held has no matter yet.)
        (
            "any : {A : Type 0} → A → ℕ\nany x = zero\nt : ℕ\nt = any (search ≤-refl)".into(),
            "search ≤-refl",
            of("search-goal-is-not-determined", "not-determined-yet", json!({ "refusal": { "kind": "CannotInfer", "matter": "…" } })),
        ),
    ];
    let texts: Vec<String> = rows
        .iter()
        .map(|(text, ..)| format!("{PRE}\n{text}\n"))
        .collect();
    let rows: Vec<(&str, &str, Value)> = (texts.iter().zip(&rows))
        .map(|(text, (_, at, matter))| (&**text, *at, matter.clone()))
        .collect();
    hold(&rows);
    hold_words(
        &rows,
        &[
            "`search`: no proof of `m ≤ n` was found. A deeper search would find nothing either. No hypothesis fits the goal as it stands",
            "`search`: no proof of `suc m ≤ suc n` was found. A deeper search would find nothing either. These fit the goal, but a premise of each was left unproved: `≤-suc`",
            "`search`: no proof of `suc m ≤ suc n` was found. A deeper search would find nothing either. These fit the goal, but a premise of each was left unproved: `s≤`",
            "`search`: no proof of `0 ≤ suc n` was found. A deeper search would find nothing either. These fit the goal, but a premise of each was left unproved: `≤-step 0`",
            "`search`: no proof of `suc m ≤ suc n` was found. A deeper search would find nothing either. These fit the goal, but a premise of each was left unproved: `≤-step`, `≤-suc`",
            "`search`: no proof of `suc m ≤ suc n` was found. A deeper search would find nothing either. These fit the goal, but a premise of each was left unproved: `≤-step`, `≤-suc`",
            "`search`: no proof of `P 1` was found. A deeper search would find nothing either. These fit the goal, but a premise of each was left unproved: `step`",
            "`search`: no proof of `k ≤ suc (suc k)` was found. It stopped 1 lemma deep, with lemmas still to try (`depth n` at the end of the call sets that bound). These fit the goal, but a premise of each was left unproved: `≤-step`",
            "`search`: no proof of `k ≤ suc (suc k)` was found. It stopped after 1 lemma had fitted (`fits n` at the end of the call sets that bound). These fit the goal, but a premise of each was left unproved: `≤-step`",
            "`search`: no proof of `k ≤ k` was found. It stopped 0 lemmas deep, with lemmas still to try (`depth n` at the end of the call sets that bound). These fit the goal, and were not applied: `≤-refl`",
            "`search`: no proof of `a ≤ c` was found. A deeper search would find nothing either. These fit the goal, but a premise of each was left unproved: `≤-trans`. An argument that a lemma's conclusion does not show, such as the middle term of a transitivity, is taken only from a hypothesis or a listed term that proves a premise: list the lemma for that premise with its arguments",
            "`search`: no proof of `Good (λ w. p x (p y w))` was found. A deeper search would find nothing either. These fit the goal, but a premise of each was left unproved: `step`",
            "`search`: no proof of `a ≤ c` was found. It stopped when its count of 1000 was spent: each lemma that fits takes 1, and each hypothesis, listed term or field that is taken to close a premise which holds an argument that the goal does not show takes 10 (`fits n` at the end of the call sets that count). These fit the goal, but a premise of each was left unproved: `≤-trans`",
            "`search`: no proof of `a ≤ b × b ≤ a` was found. A deeper search would find nothing either. These fit the goal, but a premise of each was left unproved: `record { … }`. Of the goal's own fields, no proof was found of `.1`. Searched for by itself, the first part that is left is `.1`, `b ≤ a`",
            "`search`: no proof of `R a` was found. A deeper search would find nothing either. These fit the goal, but a premise of each was left unproved: `record { … }`. Of the goal's own fields, no proof was found of `.f0`, `.f1`. `cnd2-is` fits a part of `cnd2 a ≤ 0`, which the search came to, and was not applied there: no proof was found of its premise `Q2 a`. Searched for by itself, the first part that is left is `.f0`, `Q`",
            "`search`: no proof of `c ≤ a` was found. A deeper search would find nothing either. No hypothesis fits the goal as it stands. A field that is a function, such as `h.1`, is a lemma only where it is listed",
            "`search`: no proof of `b ≤ a` was found. It stopped 5 lemmas deep, with lemmas still to try (`depth n` at the end of the call sets that bound). No hypothesis and no lemma of the list was found to fit the goal as it stands. These lemmas end in the goal's relation, but no arguments were found that make them prove it. If you meant one, give it its arguments in the list: `≤-step`",
            "`search`: no proof of `a ≡ c` was found. A deeper search would find nothing either. No hypothesis fits the goal as it stands. Congruence closure does not join the two sides: `cc` in place of `search` goes further, and says which equations it took",
            "`search`: no proof of `suc a ≤ 0` was found. A deeper search would find nothing either. These fit the goal, but a premise of each was left unproved: `rewriting by the list's equations`. Rewritten, the goal is `suc b ≤ 0`",
            "`search`: no proof of `suc a ≤ 0` was found. A deeper search would find nothing either. No hypothesis and no lemma of the list was found to fit the goal as it stands. `cond` fits a part of the goal, and was not applied there: no proof was found of its premise `a ≤ 0`",
            "`search`: no proof of `n ≤ m` was found. A deeper search would find nothing either. No hypothesis fits the goal as it stands",
            "`←` turns an equation round, and the type of this entry ends in no path `a ≡ b`. `search` applies a lemma as it is stated; the mark counts only where it rewrites a goal by the list's equations",
            "`←` turns an equation round, and the type of this entry ends in no path `a ≡ b`. `search` applies a lemma as it is stated; the mark counts only where it rewrites a goal by the list's equations",
            "`search`: the goal is not yet determined — it mentions ?0 (the implicit argument {A} of `any`). `search` needs the goal fully determined before it looks for a proof",
        ],
    );
}

/// A lemma or a constructor is found at its level parameters, however many it has.
#[test]
fn an_entry_may_have_any_number_of_level_parameters() {
    let each = |of: &dyn Fn(u32) -> String, between: &str| {
        (0..40).map(of).collect::<Vec<_>>().join(between)
    };
    let levels = each(&|i| format!("l{i}"), " ");
    let types = each(&|i| format!("(A{i} : Type l{i})"), " ");
    let names = each(&|i| format!("A{i}"), " ");
    let at = each(&|i| ["ℕ", "(Type 0)"][i as usize % 2].into(), " ");
    let top = each(&|i| format!("l{i}"), " ⊔ ");
    let src = format!(
        "{PRE}
data Many {{{levels}}} {types} : Type ({top}) where
  one : Many {names}

made {{{levels}}} : {types} → Many {names}
made {names} = one

same {{{levels}}} : {types} → made {names} ≡ one
unfolding made
same {names} i = made {names}

by-a-lemma : Many {at}
by-a-lemma = search made

by-a-constructor : Many {at}
by-a-constructor = search one

by-an-equation : (P : Many {at} → Type 0) → P one → P (made {at})
by-an-equation P p = simp same p
"
    );
    with(&src, |c| {
        for name in ["by-a-lemma", "by-a-constructor", "by-an-equation"] {
            let (status, _, said) = verdict(c, name);
            assert_eq!(status, Status::Admitted, "{name}: {said}");
        }
    });
}

/// What the refusal itself searches for, the fields of a goal that is a record, may meet a rewriting that is stopped. That stop is not told, in words or in data: the searches had ended
/// when it was met. (Here the second field's rewriting would never end; the first has no proof, so no search comes to the second.)
#[test]
fn a_stop_that_the_refusal_itself_meets_is_not_told() {
    let src = format!(
        "{PRE}
data Le : ℕ → ℕ → Type 0 where
  le-refl : (n : ℕ) → Le n n

axiom Q : Type 0

grow : ℕ → ℕ
grow n = zero

grow-more : (n : ℕ) → grow n ≡ grow (suc n)
unfolding grow
grow-more n = λ _. zero

record R (a : ℕ) : Type 0 where
  f1 : Q
  f2 : Le (grow a) zero

it : (a : ℕ) → R a
it a = search (grow-more, le-refl)
"
    );
    with(&src, |c| {
        use crate::elab::forms::simp::{Finding, Pass};
        let (status, kind, said) = verdict(c, "it");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::NoProofFound)),
            "{said}"
        );
        assert!(
            said.contains("A deeper search would find nothing either")
                && !said.contains("would never end"),
            "{said}"
        );
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        let by = (d.errors[0].message.matter()).and_then(crate::matter::Matter::by_a_tactic);
        let Some(Finding::NoProof { searched }) = by.and_then(|by| by.as_a()) else {
            panic!("{by:?}")
        };
        let stopped = (searched.passes.iter()).find_map(|pass| match pass {
            Pass::Rewriting { stopped, .. } => Some(stopped),
            _ => None,
        });
        assert_eq!(stopped.map(Vec::len), Some(0), "{searched:?}");
    });
}

/// What two tests declare beside [`PRE`].
const LATER_FIELDS: &str = r#"
data Le : ℕ → ℕ → Type 0 where
  le-refl : (n : ℕ) → Le n n

data Em : Type 0 where

axiom Q : Type 0
axiom L : Type 0
axiom Q2 : ℕ → Type 0
axiom cnd2 : ℕ → ℕ
axiom cnd2-is : (a : ℕ) → Q2 a → cnd2 a ≡ zero
axiom Q3 : L → Type 0
axiom cnd3 : L → ℕ
axiom cnd3-is : (l : L) → Q3 l → cnd3 l ≡ zero
axiom P2 : ℕ → (ℕ → ℕ) → Type 0
axiom P3 : ℕ → Type 0
axiom cnd : ℕ → ℕ
axiom cnd-is : (a : ℕ) → Q → cnd a ≡ zero
axiom W2 : Type 0
axiom mk : Q → W2

abbrev K1 : Q → ℕ
K1 q = suc zero

abbrev K0 : Q → ℕ
K0 q = zero

ruleset conds = (cnd2-is, cnd3-is)

record Has (l : L) : Type 0 where
  some : Q3 l → Q
"#;

#[test]
fn a_circle_stays_cheap() {
    let parts = (0..12).fold("nil".to_string(), |rest, n| {
        format!("({} ++ {rest})", ["b", "c"][n % 2])
    });
    let twelve = (0..12).fold("zero".to_string(), |n, _| format!("(suc {n})"));
    let src = format!(
        "{PRE}
data L : Type 0 where
  nil : L
  cons : ℕ → L → L

infixr 5 ◌++◌
abbrev ◌++◌ : L → L → L
nil ++ ys = ys
cons x xs ++ ys = cons x (xs ++ ys)

axiom In : ℕ → L → Type 0

infix 4 ◌⊑◌
abbrev ◌⊑◌ : L → L → Type 0
a ⊑ b = (x : ℕ) → In x b → In x a

axiom ⊑-refl : (a : L) → a ⊑ a
axiom ⊑-static : (a : L) → a ⊑ nil
axiom ⊑-meet : (a b c : L) → a ⊑ b → a ⊑ c → a ⊑ b ++ c

many : (a b c : L) → a ⊑ b → a ⊑ c → a ⊑ {parts}
many a b c p q = search (⊑-refl, ⊑-static, ⊑-meet) depth 40 fits 20000

none : (a : L) (x : ℕ) → In x a
none a x = search (⊑-refl, ⊑-static) depth 40 fits 20000

-- `far` forces high passes, and the way down `round` comes to `cheap` before `dear` is tried at their height
low : (A T U : Type 0) (B D : ℕ → Type 0) (far : A → B zero → T) (cheap : U → U → A) (dear : D zero → A) (round : A → A)
    (d e : (n : ℕ) → D (suc n) → D n) (b : (n : ℕ) → B (suc n) → B n) → B {twelve} → U → T
low A T U B D far cheap dear round d e b end u = search depth 30
"
    );
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let steps = |n: &str| {
            let d = c.decls.iter().find(|d| d.name == n);
            d.expect("declared").steps.elaboration
        };
        assert_eq!(verdict(&c, "low").0, Status::Admitted);
        assert_eq!(verdict(&c, "many").0, Status::Admitted);
        assert!(steps("many") < 250_000, "{}", steps("many"));
        let said = verdict(&c, "none").2;
        assert!(
            said.contains("A deeper search would find nothing either"),
            "{said}"
        );
        assert!(steps("none") < 20_000, "{}", steps("none"));
    });
}

#[test]
fn a_goal_that_fails_often_stays_cheap() {
    let src = format!(
        "{PRE}
axiom A : Type 0
axiom B : Type 0
axiom C : Type 0
axiom D : Type 0
axiom G : Type 0
axiom from-a : A → B
axiom from-b : B → C
axiom early : B → D → A → G
axiom whole : C → C → A → G

-- `B` fails under `early`, is remembered under `whole`, and `C` is proved inside
inside : A → G
inside = search (from-a, from-b, early, whole) depth 9

twice : (P : ℕ → Type 0) (l r : (n : ℕ) → P n → P (suc n)) → P {}
twice P l r = search depth 30 fits 100000
",
        (0..20).fold("zero".to_string(), |n, _| format!("(suc {n})"))
    );
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        assert_eq!(verdict(&c, "inside").0, Status::Admitted);
        // (the count is spent as before, at few steps)
        let said = verdict(&c, "twice").2;
        assert!(said.contains("stopped after 100000 lemmas"), "{said}");
        let twice = c.decls.last().expect("declared").steps.elaboration;
        assert!(twice < 100_000, "{twice}");
    });
}

#[test]
fn what_a_later_field_wanted_is_told_as_it_was_wanted() {
    // (the text; the fields that are named as left unproved; the premises that are told, all of them)
    type Row = (
        &'static str,
        &'static [&'static str],
        &'static [&'static str],
    );
    let rows: [Row; 14] = [
        // two earlier fields
        (
            "record R (l : L) (a : ℕ) : Type 0 where\n  f0 : Q\n  f1 : Q\n  f2 : Le (cnd2 a) (suc zero)\n\nit : (l : L) (a : ℕ) → R l a\nit l a = search (cnd2-is, le-refl)",
            &["f0", "f1", "f2"],
            &["Q2 a"],
        ),
        // one, and the premise names the outermost variable: this was the panic
        (
            "record R (l : L) (a : ℕ) : Type 0 where\n  f0 : Q\n  f1 : Le (cnd3 l) (suc zero)\n\nit : (l : L) (a : ℕ) → R l a\nit l a = search (cnd3-is, le-refl)",
            &["f0", "f1"],
            &["Q3 l"],
        ),
        // the same of a pair
        (
            "it : (l : L) (a : ℕ) → Q × Le (cnd3 l) (suc zero)\nit l a = search (cnd3-is, le-refl)",
            &["0", "1"],
            &["Q3 l"],
        ),
        // one, and the premise names an inner variable: `Q2 l` was told
        (
            "record R (l : L) (a : ℕ) : Type 0 where\n  f0 : Q\n  f1 : Le (cnd2 a) (suc zero)\n\nit : (l : L) (a : ℕ) → R l a\nit l a = search (cnd2-is, le-refl)",
            &["f0", "f1"],
            &["Q2 a"],
        ),
        // a set brings the equations, and a hypothesis is a record
        (
            "record R (l : L) (a : ℕ) : Type 0 where\n  fits : Q\n  f1 : Le (cnd3 l) (suc zero)\n  f2 : Le (cnd2 a) (suc zero)\n\nit : (l : L) (a : ℕ) → Has l → R l a\nit l a h = search (conds, le-refl)",
            &["fits", "f1", "f2"],
            &["Q3 l", "Q2 a"],
        ),
        // no field before it is left unproved: it stands in the call's own context, and its premise was told all along
        (
            "record R (l : L) (a : ℕ) : Type 0 where\n  f0 : Le (cnd3 l) (suc zero)\n  f1 : Q\n\nit : (l : L) (a : ℕ) → R l a\nit l a = search (cnd3-is, le-refl)",
            &["f0", "f1"],
            &["Q3 l"],
        ),
        // an equation: as one writes it, it comes as the call of `≡`, whose arguments the memory goes into
        (
            "record R (l : L) (a : ℕ) : Type 0 where\n  f0 : Q\n  f1 : cnd2 a ≡ suc zero\n\nit : (l : L) (a : ℕ) → R l a\nit l a = search (cnd2-is)",
            &["f0", "f1"],
            &["Q2 a"],
        ),
        // THE FIELD'S TYPE NAMES THE EARLIER FIELD (nothing depends on it, by conversion): it cannot be shown in the call's context, and nothing is told. So of an equation,
        (
            "record R (l : L) (a : ℕ) : Type 0 where\n  f0 : Q\n  f1 : K1 f0 ≡ cnd2 a\n\nit : (l : L) (a : ℕ) → R l a\nit l a = search (cnd2-is)",
            &["f0", "f1"],
            &[],
        ),
        // and of a data type.
        (
            "record R (l : L) (a : ℕ) : Type 0 where\n  f0 : Q\n  f1 : Le (cnd2 a) (K1 f0)\n\nit : (l : L) (a : ℕ) → R l a\nit l a = search (cnd2-is, le-refl)",
            &["f0", "f1"],
            &[],
        ),
        // a type that holds a λ, which names no earlier field
        (
            "record R (l : L) (a : ℕ) : Type 0 where\n  f0 : Q\n  f1 : P2 (cnd2 a) (λ z. z)\n\nit : (l : L) (a : ℕ) → R l a\nit l a = search (cnd2-is, le-refl)",
            &["f0", "f1"],
            &["Q2 a"],
        ),
        // (the same without the λ)
        (
            "record R (l : L) (a : ℕ) : Type 0 where\n  f0 : Q\n  f1 : P3 (cnd2 a)\n\nit : (l : L) (a : ℕ) → R l a\nit l a = search (cnd2-is, le-refl)",
            &["f0", "f1"],
            &["Q2 a"],
        ),
        // The premise that a later field wants is the very type of the earlier one: under the binder the variable that stands for `f0` proves it, so `f1` is not left, and nothing is noted.
        (
            "record R (l : L) (a : ℕ) : Type 0 where\n  f0 : Q\n  f1 : Le (cnd a) zero\n\nit : (l : L) (a : ℕ) → R l a\nit l a = search (cnd-is, le-refl)",
            &["f0"],
            &[],
        ),
        // (so too where the type names `f0`)
        (
            "record R (l : L) (a : ℕ) : Type 0 where\n  f0 : Q\n  f1 : Le (cnd a) (K0 f0)\n\nit : (l : L) (a : ℕ) → R l a\nit l a = search (cnd-is, le-refl)",
            &["f0"],
            &[],
        ),
        // With no equation in the list there is no memory: nothing is noted.
        (
            "record R (l : L) (a : ℕ) : Type 0 where\n  f0 : Q\n  f1 : W2\n\nit : (l : L) (a : ℕ) → R l a\nit l a = search (mk)",
            &["f0", "f1"],
            &[],
        ),
    ];
    for (text, left, premises) in rows {
        let src = format!("{PRE}{LATER_FIELDS}\n{text}\n");
        antt_terms::with_large_stack(move |_| {
            let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let (status, kind, said) = verdict(&c, "it");
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::NoProofFound)),
                "{text}: {said}"
            );
            // (the list of names ends at the first word after which no comma stands)
            let mut named = Vec::new();
            if let Some((_, rest)) =
                said.split_once("Of the goal's own fields, no proof was found of ")
            {
                for word in rest.split(' ') {
                    named.push(word.trim_matches(['`', ',', '.', ';']));
                    if !word.ends_with(',') {
                        break;
                    }
                }
            }
            assert_eq!(named, left, "{text}: {said}");
            assert_eq!(
                said.matches("of its premise").count(),
                premises.len(),
                "{text}: {said}"
            );
            for premise in premises {
                let told = format!("no proof was found of its premise `{premise}`");
                assert!(said.contains(&told), "{text}: {said}");
            }
        });
    }
}

/// The refusing end may still prove the goal, after the loop over its fields.
#[test]
fn a_goal_may_be_proved_after_the_loop_over_its_fields() {
    for text in [
        "record R (a : ℕ) : Type 0 where\n  f0 : Q\n  f1 : Le (cnd2 a) (suc zero)\n\nit : (a : ℕ) → Em → R a\nit a h = search (cnd2-is, le-refl)",
        "it : (a : ℕ) → Em → Q × Le (cnd2 a) (suc zero)\nit a h = search (cnd2-is, le-refl)",
    ] {
        let src = format!("{PRE}{LATER_FIELDS}\n{text}\n");
        antt_terms::with_large_stack(move |_| {
            let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let (status, _, said) = verdict(&c, "it");
            assert_eq!(status, Status::Admitted, "{text}: {said}");
        });
    }
}

/// Of what later fields wanted, with what the call's own context wanted, three premises are told in all, in the fields' order, each once; the rest are counted.
#[test]
fn what_later_fields_wanted_is_told_once_and_three_at_the_most() {
    // (the text; the premises that are told, in order; how many more are counted)
    let rows: [(&str, &[&str], usize); 4] = [
        // five later fields
        (
            "record R (a b c d e : ℕ) : Type 0 where\n  f0 : Q\n  f1 : Le (cnd2 a) (suc zero)\n  f2 : Le (cnd2 b) (suc zero)\n  f3 : Le (cnd2 c) (suc zero)\n  f4 : Le (cnd2 d) (suc zero)\n  f5 : Le (cnd2 e) (suc zero)\n\nit : (a b c d e : ℕ) → R a b c d e\nit a b c d e = search (cnd2-is, le-refl)",
            &["Q2 a", "Q2 b", "Q2 c"],
            2,
        ),
        // the first field stands in the call's own context: what it wanted comes first, and counts
        (
            "record R (a b c d : ℕ) : Type 0 where\n  f0 : Le (cnd2 a) (suc zero)\n  f1 : Le (cnd2 b) (suc zero)\n  f2 : Le (cnd2 c) (suc zero)\n  f3 : Le (cnd2 d) (suc zero)\n\nit : (a b c d : ℕ) → R a b c d\nit a b c d = search (cnd2-is, le-refl)",
            &["Q2 a", "Q2 b", "Q2 c"],
            1,
        ),
        // two later fields want one premise
        (
            "record R (a : ℕ) : Type 0 where\n  f0 : Q\n  f1 : Le (cnd2 a) (suc zero)\n  f2 : Le (cnd2 a) (suc (suc zero))\n\nit : (a : ℕ) → R a\nit a = search (cnd2-is, le-refl)",
            &["Q2 a"],
            0,
        ),
        // a later field wants what the first one wanted
        (
            "record R (a : ℕ) : Type 0 where\n  f0 : Le (cnd2 a) (suc zero)\n  f1 : Le (cnd2 a) (suc (suc zero))\n\nit : (a : ℕ) → R a\nit a = search (cnd2-is, le-refl)",
            &["Q2 a"],
            0,
        ),
    ];
    for (text, premises, more) in rows {
        let src = format!("{PRE}{LATER_FIELDS}\n{text}\n");
        with(&src, move |c| {
            let (status, kind, said) = verdict(c, "it");
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::NoProofFound)),
                "{text}: {said}"
            );
            let told: Vec<&str> = (said.split("no proof was found of its premise `").skip(1))
                .map(|rest| rest.split('`').next().expect("a split has a first part"))
                .collect();
            assert_eq!(told, premises, "{text}: {said}");
            let counted = format!(". So it is with {more} more premises");
            assert_eq!(
                (said.contains(&counted), said.contains("So it is with")),
                (more > 0, more > 0),
                "{text}: {said}"
            );
        });
    }
}

/// The note on chosen data is made also where a host's option puts a mark into the print.
#[test]
fn a_note_on_chosen_data_may_hold_a_mark() {
    let made = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub record G : Type 0 where\n  pub a : N\n  pub b : N\n  pub c : N\n\npub of : N → N → N → N\nof a b c = a\n";
    let app = "from lib.Made use N, G, of\n\nt : G → N × N\nt g = search (of g.a g.b g.c)\n";
    antt_terms::with_large_stack(move |stack| {
        use crate::session::{CheckOptions, MemoryModules, check_with};
        let mut below = MemoryModules([("lib.Made".into(), made.into())].into_iter().collect());
        let options = CheckOptions {
            folds: Some(|name| name.starts_with("lib.Made.")),
            ..CheckOptions::on(stack)
        };
        let c = check_with(app, "lib.App", &mut below, options);
        let t = c.decls.last().expect("t");
        assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
        let marked = |it: &(_, String)| it.1.contains("that is data") && it.1.contains("‹g..›");
        assert!(t.notes.iter().any(marked), "{:?}", t.notes);
    });
}

#[test]
fn a_note_tells_that_data_was_chosen() {
    use crate::report::NoteKind::{TacticChoseData, TacticReadByOthers};
    let dear = (0..40).fold("suc zero".to_string(), |n, _| format!("twice ({n})"));
    let dups = (0..30).fold("zero".to_string(), |n, _| format!("dup ({n})"));
    let src = format!(
        "{PRE}
data Or (A B : Type 0) : Type 0 where\n  l : A → Or A B\n  r : B → Or A B

in-a-type : (i : ℕ) → (P : ℕ → Type 0) → P search → ℕ\nin-a-type i P p = i

shut : ℕ → ℕ × ℕ\nshut n = search

a-sum : (A B : Type 0) → A → Or A B\na-sum A B a = search (l, r)

with-a-proof : (n : ℕ) → ℕ × (n ≡ n)\nwith-a-proof n = search

abbrev Dear : ℕ → Type 0\nDear zero = ℕ\nDear (suc n) = Dear n

abbrev twice : ℕ → ℕ\ntwice zero = zero\ntwice (suc n) = suc (suc (twice n))

dear : (x : ℕ × Dear ({dear})) → ℕ × Dear ({dear})\ndear x = search

unfoldable larger : (A : Type 0) → A → A → A\nlarger A a b = search

abbrev a-path : (n : ℕ) → n ≡ n\na-path n = search

dup : {{A : Type 0}} → A → A × A\ndup a = (a, a)

kk : {{A : Type 0}} → A → ℕ\nkk a = zero

big : ℕ\nbig = search (kk ({dups}))
"
    );
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        for (name, kinds) in [
            ("in-a-type", &[TacticReadByOthers, TacticChoseData][..]),
            ("shut", &[TacticChoseData]),
            ("a-sum", &[]),
            ("with-a-proof", &[]),
            ("dear", &[]),
            ("larger", &[TacticReadByOthers]),
            ("a-path", &[TacticReadByOthers]),
            ("big", &[TacticChoseData]),
        ] {
            let d = (c.decls.iter().find(|d| d.name == name)).expect("a report");
            assert_eq!(d.status, Status::Admitted, "{name}");
            let told = d.noted.iter().map(|n| n.kind);
            let told: Vec<_> = told.filter(|kind| kind.name().is_some()).collect();
            assert_eq!(told, kinds, "{name}");
        }
        let shut = (c.decls.iter().find(|d| d.name == "shut")).expect("a report");
        let said = &shut.notes[0].1;
        assert!(said.contains("that is data, `(n, n)`, where"), "{said}");
    });
}

/// A bundle that unfolds may be met in the type of an argument, too.
#[test]
fn a_bundle_that_unfolds_is_read_in_an_arguments_type() {
    let src = format!(
        "{PRE}
record Ty : Type 1 where\n  D : Type 0

abbrev nat : Ty\nnat = record {{ D = ℕ }}

axiom Q : (T : Ty) → T.D → Type 0
axiom lem : (T : Ty) (x : T.D) → Q T x

it : (n : ℕ) → Q nat n\nit n = search lem

axiom P : (T : Ty) → {{A : Type 0}} → A → Type 0
axiom at-its-type : (T : Ty) (x : T.D) → P T x

no : (p : ℕ × ℕ) → P nat p\nno p = search at-its-type
"
    );
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        assert_eq!(verdict(&c, "it").0, Status::Admitted);
        assert_eq!(verdict(&c, "no").1, Some(EK::NoProofFound));
    });
}

/// What one call does at many goals, or for many lemmas, it does once. Each search here finds nothing.
#[test]
fn three_kinds_of_refusal_stay_cheap() {
    let each = |n: u32, f: &dyn Fn(u32) -> String| (1..=n).map(f).collect::<String>();
    let src = format!(
        "{PRE}
abbrev g : ℕ → ℕ
g n = n

abbrev w0 : ℕ → ℕ
w0 n = n

{}data A : ℕ → Type 0 where

data B : ℕ → Type 0 where

data D : ℕ → Type 0 where

abbrev Named : ℕ → Type 0
Named n = A n

abbrev W0 : ℕ → Type 0
W0 n = D n

{}record Far (y : ℕ) : Type 0 where
{}
record Other (y : ℕ) : Type 0 where
{}
{}-- each lemma looks for its own call on the way from `w200 x` down to `x`
ways : (x : ℕ) → A (w200 x)
ways x = search ({}a1)

-- the goal comes again at each depth, and each field is dear to tell from it
fields : (x y : ℕ) → Far y → ((n : ℕ) → B n → Named n) → ((n : ℕ) → Named n → B n) → Named (g x)
fields x y c ab ba = search

-- each lemma's premise is held against each field
forward : (x y : ℕ) → Other y → B x
forward x y c = search ({}c1)
",
        each(200, &|k| format!(
            "abbrev w{k} : ℕ → ℕ\nw{k} n = w{} n\n\n",
            k - 1
        )),
        each(50, &|k| format!(
            "abbrev W{k} : ℕ → Type 0\nW{k} n = W{} n\n\n",
            k - 1
        )),
        each(40, &|k| format!("  f{k} : A (w200 (suc (w{k} y)))\n")),
        each(60, &|k| format!("  o{k} : B y\n")),
        each(30, &|k| format!(
            "abbrev h{k} : ℕ → ℕ\nh{k} n = suc n\n\naxiom a{k} : (n : ℕ) → D n → A (h{k} n)\n\naxiom c{k} : (n : ℕ) → W50 n → A n\n\n"
        )),
        each(30, &|k| format!("a{k}, ")),
        each(30, &|k| format!("c{k}, ")),
    );
    with(&src, |c| {
        // (done anew each time, they took 14,353, 116,877 and 314,313 steps)
        for (n, most) in [("ways", 5_000), ("fields", 50_000), ("forward", 170_000)] {
            assert_eq!(verdict(c, n).1, Some(EK::NoProofFound), "{n}");
            let d = c.decls.iter().find(|d| d.name == n).expect("declared");
            assert!(
                d.steps.elaboration < most,
                "{n}: {} steps",
                d.steps.elaboration
            );
        }
    });
}

/// The look at the formers costs nothing where they agree: this proof is found with a tenth of the search's steps left.
#[test]
fn fields_that_begin_like_the_goal_cost_one_comparison_each() {
    let each = |f: &dyn Fn(u32) -> String| (1..=580).map(f).collect::<String>();
    let src = format!(
        "{PRE}
data A : ℕ → Type 0 where

{}
record Far (x : ℕ) : Type 0 where
{}  last : A ({}x{})

axiom up : (n : ℕ) → A (suc n) → A n

it : (x : ℕ) → Far x → A x
it x r = search (up) depth 32
",
        each(&|k| format!("axiom c{k} : ℕ\n")),
        each(&|k| format!("  f{k} : A c{k}\n")),
        "suc (".repeat(30),
        ")".repeat(30)
    );
    with(&src, |c| assert_eq!(verdict(c, "it").0, Status::Admitted));
}

/// The walk over a goal that is rewritten ends soon after its search's count. This goal doubles with each `let`, since a part under a binder is walked again.
#[test]
fn a_walk_that_runs_on_is_broken_off() {
    let lets: String = (0..24)
        .map(|n| format!("let a{} : T = sep (λ _. a{n}) a{n} in ", n + 1))
        .collect();
    let src = format!(
        "{PRE}
axiom back : ℕ → ℕ
axiom back-is : (n : ℕ) → back n ≡ n

data W : ℕ → Type 0 where
  w : (n : ℕ) → W n

data T : Type 0 where
  leaf : (n : ℕ) → W n → T
  sep : (ℕ → T) → T → T

t : (n : ℕ) (v : W (back n)) (P : T → Type 0) → (let a0 : T = leaf (back n) v in {lets}P a24)
t n v P = search back-is
"
    );
    with(&src, |c| {
        let (_, kind, said) = verdict(c, "t");
        assert_eq!(kind, Some(EK::NoProofFound), "{said}");
        assert!(said.contains("Not every way was tried"), "{said}");
    });
}

/// At a goal that takes arguments, a lemma whose end has another former is not tried. One whose end is stuck is.
#[test]
fn a_goal_that_takes_arguments_passes_over_other_ends() {
    let each = |f: &dyn Fn(u32) -> String| (1..=40).map(f).collect::<String>();
    let src = format!(
        "{PRE}
data A : ℕ → Type 0 where

axiom S : ℕ → Type 0

abbrev Waits : ℕ → Type 0
Waits zero = S zero
Waits (suc n) = A n

axiom waits : (n : ℕ) → A n → Waits n

{}found : (n : ℕ) → A n → Waits n
found = search ({}waits) depth 1
",
        each(&|k| format!(
            "axiom l{k} : (a b c : ℕ) → a ≤ b → b ≤ c → A a → {}\n\n",
            ["A c", "S c", "a ≡ c", "a ≤ c"][k as usize % 4]
        )),
        each(&|k| format!("l{k}, ")),
    );
    with(&src, |c| {
        assert_eq!(verdict(c, "found").0, Status::Admitted);
        // (with every lemma tried: 6,313)
        let steps = c.decls.last().expect("declared").steps.elaboration;
        assert!(steps < 4_000, "{steps}");
    });
}

/// A lemma of which a listed term settles an argument is taken at such terms alone, and the refusal says so.
#[test]
fn a_lemma_that_a_listed_term_settles_is_told() {
    let src = format!(
        "{PRE}
axiom Hd : ℕ → Type 0

record R (n : ℕ) : Type 0 where
  it : Hd n

axiom f : ℕ → ℕ → ℕ
axiom by : (x : ℕ) → x ≤ x → R x
axiom join : (x y : ℕ) → R x → R y → R (f x y)

listed : (a b : ℕ) → a ≤ a → b ≤ b → R (f (f a b) a)
listed a b p q = search (join, by a p, by b q)

bound : (a b : ℕ) → a ≤ a → b ≤ b → R (f (f a b) a)
bound a b p q = let r = by a p in let s = by b q in search join
"
    );
    with(&src, |c| {
        let said = verdict(c, "listed").2;
        assert!(said.contains("Not every way was tried"), "{said}");
        assert!(said.contains("of a record type: `join`."), "{said}");
        assert_eq!(verdict(c, "bound").0, Status::Admitted);
    });
}

/// An argument that nothing at hand settles is settled by `refl`, between two applications of constructors or in a record that is built.
#[test]
fn refl_settles_an_argument() {
    let src = format!(
        "{PRE}
data Node : Type 0 where
  key : ℕ → Node
  obj : ℕ → Node

mod _ (s : ℕ) (f : ℕ → ℕ) (Q : Type 0) (R : ℕ → Type 0) where
  a-premise : ((x : ℕ) → key s ≡ key x → Q) → Q
  a-premise = search

  turned : ((x : ℕ) → key x ≡ key s → ⊥) → Q
  turned never = search

  a-field : (x : ℕ) × (y : ℕ) × (key s ≡ key x) × (f s ≡ y)
  a-field = search

  another : ((x : ℕ) → obj s ≡ key x → Q) → Q
  another = search

  bare : ((x y : ℕ) → x ≡ y → R y) → R s
  bare = search

  last : ((x : ℕ) → key s ≡ key x → Q) → ((x : ℕ) → R x → Q) → R s → Q
  last by-refl by-a-fact r = search
"
    );
    with(&src, |c| {
        for (name, admitted) in [
            ("a-premise", true),
            ("turned", true),
            ("a-field", true),
            ("another", false),
            ("bare", false),
            ("last", true),
        ] {
            assert_eq!(verdict(c, name).0 == Status::Admitted, admitted, "{name}");
        }
    });
}

#[test]
fn a_table_stays_cheap_and_a_listed_hypothesis_is_one_rule() {
    let rows = (0..80).fold("none".to_string(), |it, _| {
        format!("(row (λ _. zero) {it})")
    });
    let nine = (0..9).fold("zero".to_string(), |it, _| format!("(suc {it})"));
    let src = format!(
        "{PRE}
data Rows : Type 0 where\n  none : Rows\n  row : (ℕ → ℕ) → Rows → Rows

data Each : Rows → Type 0 where
  end : Each none
  more : (r : ℕ → ℕ) (rs : Rows) → ((x : ℕ) → r x ≤ x) → Each rs → Each (row r rs)

table : Each {rows}\ntable = search (end, more, ≤-zero) depth 90 fits 10000

listed : (P R : ℕ → Type 0) → ((n : ℕ) → P n → R n → P (suc n)) → ((n : ℕ) → R n) → P zero → P {nine}
listed P R st r b = search (st, r) depth 10
"
    );
    with(&src, |c| {
        for d in &c.decls {
            let steps = d.steps.elaboration;
            let right = d.status == Status::Admitted
                && (d.notes.is_empty() || d.name != "listed")
                && steps < 2_000_000;
            assert!(right, "{}: {steps} {:?}", d.name, d.notes);
        }
    });
}

/// The type of a shared term holds a stuck eliminator, whose cases are written as a tree. That reading is broken off.
#[test]
fn a_type_that_cannot_be_shared_is_given_up() {
    let lets: String = (1..=24)
        .map(|n| format!("let y{n} : ℕ = op y{m} y{m} in ", m = n - 1))
        .collect();
    let long = (1..=26).fold("zero".to_string(), |it, n| {
        format!("(op {}zero{} {it})", "(suc ".repeat(n), ")".repeat(n))
    });
    let w = "W (elim b as (λ _. ℕ) [ zero ↦ x | suc _ ↦ x ])";
    let src = format!(
        "{PRE}
axiom op : ℕ → ℕ → ℕ\naxiom W : ℕ → Type 0\naxiom C : ℕ → Type 0
axiom c : (b x t : ℕ) → {w}\naxiom one : (b x : ℕ) → {w} → C zero\naxiom other : (b x : ℕ) → {w} → C (suc zero)
axiom both : C zero → C (suc zero) → W zero

it : (b y0 : ℕ) → W zero\nit b y0 = {lets}search (both, one b y24, other b y24, c b y24 {long}) depth 4
"
    );
    with(&src, |c| {
        let d = c.decls.last().expect("declared");
        let steps = d.steps.elaboration;
        assert!(d.status == Status::Admitted && steps < 200_000, "{steps}");
    });
}

/// A listed constructor that is no rule is named among the lemmas that end in the goal's relation.
#[test]
fn a_constructor_that_is_no_rule_is_named() {
    let src = "data N : Type 0 where\n  z : N\n  s : N → N\n
data V : N → Type 0 where\n  vn : V z\n  vc : {n : N} → V n → V (s n)\n
t : V (s z)\nt = search (vc {n = z}, vn)\n";
    with(src, |c| {
        let said = verdict(c, "t").2;
        assert!(said.contains("its arguments in the list: `vc"), "{said}");
    });
}

/// A lemma whose instance the goal reaches by another road is not taken; the fixture runs the way out.
#[test]
fn a_lemma_by_another_road_is_not_taken() {
    let fixture =
        include_str!("../../../../fixtures/surface/accept/core/AnInstanceComesByAnotherRoad.antt");
    let src = format!(
        "{fixture}\nit : (a : N) → Path N (double ⦃p = own⦄ a) (sum a a)\nit a = search built\n"
    );
    with(&src, |c| {
        assert_eq!(verdict(c, "by-search").0, Status::Admitted);
        let (status, _, said) = verdict(c, "it");
        assert_eq!(status, Status::Rejected);
        assert!(
            said.contains("no lemma of the list was found to fit"),
            "{said}"
        );
    });
}

/// A premise that something at hand or `refl` settles is put into the types after it, and the rule's end is still held against the goal.
#[test]
fn a_settled_premise_leaves_nothing_unchecked() {
    let src = format!(
        "{PRE}
abbrev K : (X : Type 0) → X → Type 0
K X v = ℕ

record C (A : Type 0) : Type 0 where
  c : A

axiom D : (A : Type 0) → C A → Type 0
axiom G : Type 0
axiom g : (n : ℕ) (h : suc n ≡ suc zero) ⦃i : C (K (suc n ≡ suc zero) h)⦄ (q : D ℕ i) → G

by-refl : G
by-refl = search g

axiom V : ℕ → Type 0
axiom v : V zero

abbrev First : Type 0 → ℕ → Type 0
First A n = A

abbrev Drops : (X : Type 0) → X → ℕ
Drops X x = zero

waits : (R : ℕ → Type 0 → Type 0) (P : ℕ → Type 0)
    (f : (n m : ℕ) (x : First (ℕ → V n) m) (y : P m) → R (Drops (ℕ → V n) x) (ℕ → V n))
    → (ℕ → V (suc zero)) → P zero → R (Drops (ℕ → V zero) (λ z. v)) (ℕ → V zero)
waits R P f h p = search
"
    );
    with(&src, |c| {
        for n in ["by-refl", "waits"] {
            assert_eq!(verdict(c, n).1, Some(EK::NoProofFound), "{n}");
        }
    });
}

/// Where a rule is not fitted a second time inside a function type, it still serves the same goal as a premise.
#[test]
fn a_rule_that_is_off_inside_serves_a_premise() {
    let src = format!(
        "{PRE}
axiom T : Type 0
axiom S : ℕ → Type 0
axiom V : T → Type 0
axiom by-refl : (a b : ℕ) → suc a ≡ suc b → T → S a
axiom whole : S zero → (u : T) → V u
axiom again : (u : T) → V u → V u

it : (u : T) → V u
it = search (by-refl, whole, again)
"
    );
    with(&src, |c| assert_eq!(verdict(c, "it").0, Status::Admitted));
}

/// A lemma that ends in its own family, applied, fits a function type whole.
#[test]
fn a_lemma_on_any_family_fits_a_function_type_whole() {
    let src = format!(
        "{PRE}
axiom next : ℕ → ℕ

abbrev From : (ℕ → Type 0) → ℕ → Type 0
From P n = (k : ℕ) → n ≤ k → P k

axiom later : {{P : ℕ → Type 0}} (n : ℕ) → From P n → From P (next n)

it : (n : ℕ) → From (λ k. n ≤ k) n × ℕ → From (λ k. n ≤ k) (next n)
it n c = search later
"
    );
    with(&src, |c| assert_eq!(verdict(c, "it").0, Status::Admitted));
}

/// What depends on an argument outside a face keeps it from being a premise inside.
#[test]
fn a_listed_lemma_has_its_premises_under_a_face() {
    let src = format!(
        "{PRE}
it : (c d : ℕ) (k g : ℕ → ℕ) (F : (x : ℕ) → c ≡ k x) (G S : ℕ → Type 0) (e : (n : ℕ) → G n → g n ≡ n)
    (h : (i : 𝕀) (n x : ℕ) → S (F x i) → G n) (mk : (j : 𝕀) (w : ℕ) → S w)
    (i : 𝕀) (P : ([ i = 0 ] → ℕ) → Type 0) → P ([ i = 0 ↦ d ]) → P ([ i = 0 ↦ g d ])
it c d k g F G S e h mk i P t = search (e, h i, mk i)
"
    );
    with(&src, |c| {
        assert_eq!(verdict(c, "it").1, Some(EK::NoProofFound));
    });
}

/// A premise tells a level that stands in a join alone, and `refl` settles a field behind one that its type names in vain.
#[test]
fn a_join_and_a_field_are_settled_by_what_they_come_to() {
    let src = format!(
        "{PRE}
axiom L {{κ}} : Type 0
axiom lower {{κ μ}} : L {{κ ⊔ μ}} → L {{κ}}

a-join {{κ μ}} : L {{κ ⊔ μ}} → L {{κ}}
a-join h = search lower

abbrev K : {{A : Type 0}} → A → Type 0 → Type 0
K a B = B

a-field : (a b : ℕ) → (p : ℕ) × (q : ℕ) × K p (q ≡ b)
a-field a b = search
"
    );
    with(&src, |c| {
        for n in ["a-join", "a-field"] {
            assert_eq!(verdict(c, n).0, Status::Admitted, "{n}");
        }
    });
}

/// The type of what the goal shows tells an argument, also one on which nothing depends.
#[test]
fn an_index_that_a_type_drops_is_read_off_the_type() {
    let src = format!(
        "{PRE}
axiom B : Type 0

abbrev Word : ℕ → Type 0
Word w = B

axiom Ok : B → Type 0
axiom ok : {{w : ℕ}} (x : Word w) → Ok x
axiom f : B → B
axiom f-is : (b : B) → Ok b → f b ≡ b

abbrev by-search : (n : ℕ) (x : Word zero) → Ok x
by-search n x = search ok

at-zero : (n : ℕ) (x : Word zero) → by-search n x ≡ ok {{w = zero}} x
at-zero n x = λ _. ok {{w = zero}} x

by-simp : (x : Word zero) → f x ≡ x
by-simp x = simp (f-is, ok)

by-rw : (x : Word zero) → f x ≡ x
by-rw x = rw (f-is, ok)
"
    );
    with(&src, |c| {
        for n in ["by-search", "at-zero", "by-simp", "by-rw"] {
            assert_eq!(verdict(c, n).0, Status::Admitted, "{n}");
        }
    });
}
