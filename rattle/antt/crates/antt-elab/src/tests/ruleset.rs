// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `ruleset S = (…)`: a name for a list of lemmas, end to end in one file.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = src.to_string();
    antt_terms::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
}

fn verdict(c: &Checked, n: &str) -> (Status, Option<EK>, String) {
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    let first = d.errors.first();
    (
        d.status,
        first.map(|e| e.kind.clone()),
        first.map(|e| e.message.finding()).unwrap_or_default(),
    )
}

const PRE: &str = "\
pub data ℕ : Type 0 where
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

/// A set stands for its members, in its place in the list; a set may list a set; one entry needs no parentheses.
#[test]
fn a_set_stands_for_its_members() {
    let src = format!(
        "{PRE}
ruleset Nat·simp = (+-zero, +-suc)

ruleset One = +-zero

ruleset Both = (One, +-suc)

abbrev a : (f : ℕ → ℕ) (k : ℕ) → f (k + suc zero) ≡ f (suc k)
a f k = simp Nat·simp refl

abbrev b : (f : ℕ → ℕ) (k : ℕ) → f (k + suc zero) ≡ f (suc k)
b f k = simp Both refl

abbrev c : (f g : ℕ → ℕ) (e : (n : ℕ) → g n ≡ n) (k : ℕ) → f (g k + zero) ≡ f k
c f g e k = simp (One, e) refl
"
    );
    with(&src, |c| {
        for n in ["Nat·simp", "One", "Both", "a", "b", "c"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
    });
}

/// `←` marks a member where the set is declared: the equation is taken right to left.
#[test]
fn a_member_may_be_marked_back() {
    let src = format!(
        "{PRE}
abbrev suc-+ : (n k : ℕ) → suc (n + k) ≡ n + suc k
suc-+ zero k = refl
suc-+ (suc n) k = ap suc (suc-+ n k)

ruleset Turned = (← suc-+, +-zero)

ruleset Forth = (suc-+, +-zero)

abbrev turned : (f : ℕ → ℕ) (k : ℕ) → f (k + suc zero) ≡ f (suc k)
turned f k = simp Turned refl

abbrev forth : (f : ℕ → ℕ) (k : ℕ) → f (k + suc zero) ≡ f (suc k)
forth f k = simp Forth refl
"
    );
    with(&src, |c| {
        let (s, k, m) = verdict(c, "turned");
        assert_eq!(s, Status::Admitted, "{k:?} {m}");
        // (left to right the same lemma leads away from the goal's other side)
        let (s, _, m) = verdict(c, "forth");
        assert_ne!(s, Status::Admitted, "{m}");
    });
}

/// What a set may not list, and where its name may not stand.
#[test]
fn what_is_refused() {
    let src = format!(
        "{PRE}
ruleset Applied = (+-zero zero, +-suc)

ruleset Sort = (ℕ, +-suc)

data Even : Type 0 where
  base : Even

data Odd : Type 0 where
  base : Odd

ruleset Shared = (base, +-suc)

ruleset Each = (Even.base, Odd.base)

data Bad : Type 0 where
  bad : zero → Bad

ruleset OnBadCon = (bad)

ruleset Good = (+-zero, +-suc)

ruleset BackSet = (← Good)

abbrev term : ℕ
term = Good

abbrev backuse : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
backuse f k = simp (← Good) refl

ruleset OnBad = (Applied, +-suc)
"
    );
    with(&src, |c| {
        let (s, _, m) = verdict(c, "Applied");
        assert_eq!(s, Status::Rejected, "{m}");
        assert!(m.contains("lists the bare names of declared lemmas"), "{m}");
        let (s, _, m) = verdict(c, "Sort");
        assert_eq!(s, Status::Rejected, "{m}");
        assert!(m.contains("and `ℕ` is none of these"), "{m}");
        // (written out one by one, the two would not be the shared name: `rw` refuses a shared name but takes each constructor alone)
        let (s, _, m) = verdict(c, "Shared");
        assert_eq!(s, Status::Rejected, "{m}");
        assert!(
            m.contains("2 constructors in scope here share this name"),
            "{m}"
        );
        let (s, _, m) = verdict(c, "Each");
        assert_eq!(s, Status::Admitted, "{m}");
        // (what was not admitted is the data type: a constructor is no declaration)
        let d = (c.decls.iter().find(|d| d.name == "OnBadCon")).expect("a report");
        assert_ne!(d.status, Status::Admitted);
        assert_eq!(d.depends_on_unadmitted, ["Bad"]);
        let (s, _, m) = verdict(c, "BackSet");
        assert_eq!(s, Status::Rejected, "{m}");
        assert!(m.contains("`←` marks one equation"), "{m}");
        let (s, _, m) = verdict(c, "term");
        assert_eq!(s, Status::Rejected, "{m}");
        assert!(m.contains("is a `ruleset`"), "{m}");
        let (s, _, m) = verdict(c, "backuse");
        assert_eq!(s, Status::Rejected, "{m}");
        assert!(m.contains("`←` marks one equation"), "{m}");
        let (s, _, m) = verdict(c, "OnBad");
        assert_ne!(s, Status::Admitted, "{m}");
    });
}

/// The note on what was never applied goes by the entries as they are written: a set is named if none of its members
/// was applied, and no member is named by itself. A name met twice in one direction counts to each set that has it.
#[test]
fn the_note_names_a_set_and_not_its_members() {
    let src = format!(
        "{PRE}
ruleset A = (+-zero, +-suc)

ruleset Idle = +-suc

abbrev some : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
some f k = simp A refl

abbrev none : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
none f k = simp (+-zero, Idle) refl

abbrev twice : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
twice f k = simp (A, Idle) refl

abbrev shared : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
shared f k = simp (+-zero, A) refl

data Le : ℕ → ℕ → Type 0 where
  z≤ : (n : ℕ) → Le zero n
  s≤ : (m n : ℕ) → Le m n → Le (suc m) (suc n)

ruleset Intro = (z≤, s≤)

ruleset Mixed = (+-zero, z≤)

one-of-two : (n : ℕ) → Le zero n
one-of-two n = search Intro

one-of-two-written : (n : ℕ) → Le zero n
one-of-two-written n = search (z≤, s≤)

abbrev beside : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
beside f k = simp Mixed refl

abbrev beside-written : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
beside-written f k = simp (+-zero, z≤) refl

same : ℕ → ℕ
same n = n

ruleset Opens = (same, +-suc)

opening : (f : ℕ → ℕ) (k : ℕ) → f (same (k + zero)) ≡ f k
unfolding same
opening f k = simp (+-zero, Opens)

if-le : (n : ℕ) → Le zero n → same n ≡ n
unfolding same
if-le n h = refl

zero-le : (n : ℕ) → Le zero n
zero-le n = z≤ n

ruleset Proves = (zero-le, +-suc)

proving : (k : ℕ) → same k ≡ k
proving k = simp (if-le, Proves)

if-one : Le zero (suc zero) → (n : ℕ) → same n ≡ n
unfolding same
if-one h n = refl

zero-le-one : Le zero (suc zero)
zero-le-one = z≤ (suc zero)

ruleset Fills = (zero-le-one, +-suc)

filling : (k : ℕ) → same k ≡ k
filling k = simp (if-one, Fills)
"
    );
    with(&src, |c| {
        let notes = |n: &str| {
            let d = (c.decls.iter().find(|d| d.name == n)).expect("declared");
            assert_eq!(d.status, Status::Admitted, "{n}: {:?}", d.errors);
            d.notes.iter().map(|(_, m)| m.clone()).collect::<Vec<_>>()
        };
        assert!(notes("some").is_empty(), "{:?}", notes("some"));
        assert!(
            notes("none")
                .iter()
                .any(|m| m.ends_with("never applied `Idle`")),
            "{:?}",
            notes("none")
        );
        // (`+-suc` came in with `A`, so `Idle` brings nothing)
        assert!(notes("twice").is_empty(), "{:?}", notes("twice"));
        // (`+-zero` was applied, and `A` has it too)
        assert!(notes("shared").is_empty(), "{:?}", notes("shared"));
        // (a set has done something if it holds a definition to open, or a lemma that has proved a side condition or filled an argument)
        for busy in ["opening", "proving", "filling"] {
            assert!(notes(busy).is_empty(), "{:?}", notes(busy));
        }
        // (a constructor that did nothing is named where it is written, and not where a set brought it)
        for (by_the_set, written, idle) in [
            (
                "one-of-two",
                "one-of-two-written",
                "`search` made no use of `s≤`",
            ),
            ("beside", "beside-written", "`simp` made no use of `z≤`"),
        ] {
            assert!(notes(by_the_set).is_empty(), "{:?}", notes(by_the_set));
            assert!(
                notes(written).iter().any(|m| m.starts_with(idle)),
                "{:?}",
                notes(written)
            );
        }
    });
}

/// A name that a set has brought in may stand in the list again, and is then a given as any written name is.
#[test]
fn a_name_written_after_a_set_that_holds_it_is_still_a_given() {
    let src = format!(
        "{PRE}
ruleset Z = +-zero

abbrev first : (f g : ℕ → ℕ) (post : ((n : ℕ) → n + zero ≡ n) → (n : ℕ) → g n ≡ n) (k : ℕ) → f (g k) ≡ f k
first f g post k = simp (+-zero, Z, post) refl

abbrev after : (f g : ℕ → ℕ) (post : ((n : ℕ) → n + zero ≡ n) → (n : ℕ) → g n ≡ n) (k : ℕ) → f (g k) ≡ f k
after f g post k = simp (Z, +-zero, post) refl

-- the set supplies no argument, but its equation proves the condition once that is entered
abbrev alone : (f g : ℕ → ℕ) (post : ((n : ℕ) → n + zero ≡ n) → (n : ℕ) → g n ≡ n) (k : ℕ) → f (g k) ≡ f k
alone f g post k = simp (Z, post) refl

abbrev unproved : (f g : ℕ → ℕ) (post : ((n : ℕ) → n + zero ≡ suc n) → (n : ℕ) → g n ≡ n) (k : ℕ) → f (g k) ≡ f k
unproved f g post k = simp (Z, post) refl
"
    );
    with(&src, |c| {
        for n in ["first", "after", "alone"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        // (what filled the argument is the name as written: the set did nothing)
        let d = (c.decls.iter().find(|d| d.name == "after")).expect("declared");
        assert!(
            (d.notes.iter()).any(|(_, m)| m.ends_with("never applied `Z`")),
            "{:?}",
            d.notes
        );
        let (s, _, m) = verdict(c, "unproved");
        assert_eq!(s, Status::Rejected, "{m}");
        assert!(m.contains("nothing supplies that argument"), "{m}");
    });
}

/// The word is reserved: a text that declares it as a name is told so, and a reserved word as a set's name likewise.
#[test]
fn the_word_is_reserved() {
    for (src, says) in [
        (
            "ruleset : Type 1\nruleset = Type 0\n",
            "cannot be declared as a name",
        ),
        ("ruleset in = (x)\n", "«in»"),
    ] {
        with(src, move |c| {
            let all = format!("{:?} {:?}", c.stopped, c.decls);
            assert!(all.contains(says), "{says}: {all}");
        });
    }
}

/// The same of a constant: a law record that a set lists (where it is only a definition to open) and the list names again.
#[test]
fn a_law_record_written_after_a_set_that_lists_it_is_still_a_given() {
    let src = format!(
        "{PRE}
record IsUR (A : Type 0) (op : A → A → A) : Type 0 where
  unit : A
  unit-r : (a : A) → op a unit ≡ a

abbrev op-unit-r : (A : Type 0) (op : A → A → A) (L : IsUR A op) (a : A) → op a L.unit ≡ a
op-unit-r A op L a = L.unit-r a

abbrev plusL : IsUR ℕ ◌+◌
plusL = record {{ unit = zero ; unit-r = +-zero }}

ruleset S = (op-unit-r, plusL)

abbrev before : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
before f k = simp (plusL, S) refl

abbrev after : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
after f k = simp (S, plusL) refl
"
    );
    with(&src, |c| {
        for n in ["S", "before", "after"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
    });
}

/// A set may stand in a `mod _` block and list the block's own definitions. Used inside the block, such a member
/// shares the block's parameters with the declaration at hand, as its bare name written there would. After the block the
/// set's name is still in scope, and a member's block parameters are arguments like any others: found by the match, or
/// filled from the list. Nothing is asked of a lemma where a set that lists it is declared.
#[test]
fn a_set_may_stand_in_a_module_block() {
    let src = format!(
        "{PRE}
pub record IsComm (G : Type 0) (mul : G → G → G) : Type 0 where
  pub comm : (a b : G) → mul a b ≡ mul b a
  pub assoc : (a b c : G) → mul (mul a b) c ≡ mul a (mul b c)

mod _ (G : Type 0) (mul : G → G → G) (𝓒 : IsComm G mul) where
  open 𝓒 use comm as commˢ, assoc as assocˢ

  abbrev pub assoc·s : (a b c : G) → mul (mul a b) c ≡ mul a (mul b c)
  assoc·s = assocˢ

  abbrev pub comm·s : (a b : G) → mul a b ≡ mul b a
  comm·s = commˢ

  abbrev pub left-comm·s : (a b c : G) → mul a (mul b c) ≡ mul b (mul a c)
  left-comm·s a b c = rw (← assocˢ, commˢ a b, assocˢ) refl

  pub ruleset laws = (assoc·s, comm·s, left-comm·s)

  abbrev pub inside : (a b c : G) → mul (mul c b) a ≡ mul a (mul b c)
  inside a b c = simp laws refl

  pub ruleset Opened = (assocˢ, commˢ)

  ruleset hidden = (assoc·s, +-zero)

  abbrev pub by-hidden : (a b c : G) → mul (mul a b) c ≡ mul a (mul b c)
  by-hidden a b c = simp hidden refl

  mod _ (u : G) (unit : (a : G) → mul u a ≡ a) where
    abbrev pub unit·s : (a : G) → mul u a ≡ a
    unit·s = unit

    pub ruleset deeper = (laws, unit·s)

    abbrev pub nested : (a b : G) → mul (mul u b) a ≡ mul a b
    nested a b = simp deeper refl

abbrev pub outside : (G : Type 0) (mul : G → G → G) (𝓒 : IsComm G mul) (a b c : G) → mul (mul c b) a ≡ mul a (mul b c)
outside G mul 𝓒 a b c = simp (laws, 𝓒) refl

abbrev pub outside-bare : (G : Type 0) (mul : G → G → G) (𝓒 : IsComm G mul) (a b c : G) → mul (mul c b) a ≡ mul a (mul b c)
outside-bare G mul 𝓒 a b c = simp laws refl

mod _ (k : ℕ) where
  abbrev pub bare-side : (n : ℕ) → n ≡ n + zero
  bare-side zero = refl
  bare-side (suc n) = ap suc (bare-side n)

  ruleset Bad = (bare-side, +-suc)
"
    );
    with(&src, |c| {
        for n in [
            "laws",
            "inside",
            "hidden",
            "by-hidden",
            "deeper",
            "nested",
            "outside",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        // (a name that `open` brings in is the block's own, and no declared definition)
        let (s, _, m) = verdict(c, "Opened");
        assert_eq!(s, Status::Rejected, "{m}");
        assert!(m.contains("lists the bare names of declared lemmas"), "{m}");
        // (after the block nothing supplies the law record, which the goal does not show)
        let (s, k, m) = verdict(c, "outside-bare");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
        // (`simp` could not take `bare-side`: a call will be told so, as of a list)
        let (s, k, m) = verdict(c, "Bad");
        assert_eq!(s, Status::Admitted, "{k:?} {m}");
    });
}

/// A `where` block holds no set, whether its declaration stands at the top level or inside `mod _`: the parser refuses
/// the word there.
#[test]
fn a_set_does_not_stand_in_a_where_block() {
    for src in [
        "f : Type 1\nf = Type 0\n  where\n    ruleset W = f\n",
        "mod _ (A : Type 0) where\n  f : Type 1\n  f = Type 0\n    where\n      ruleset W = f\n",
    ] {
        with(src, move |c| {
            let all = format!("{:?} {:?}", c.stopped, c.decls);
            assert!(
                all.contains("`ruleset` cannot appear in a `where` block"),
                "{all}"
            );
        });
    }
}

/// A SET IS A NAMED LIST. A call with a set's name in its list, and the same call with the set's list written in the name's
/// place, have one verdict, take the same steps in the elaborator and in the kernel, and say the same, but that a refusal at
/// the set's name adds what the set stands for. Nothing is asked of a lemma where a set is declared. (What differs on purpose is
/// notes, which name no member: [`the_note_names_a_set_and_not_its_members`].)
#[test]
fn a_set_can_be_replaced_by_its_list() {
    let lemmas = "
abbrev sym {ℓ} : {A : Type ℓ} {a b : A} → a ≡ b → b ≡ a
sym {a = a} p = coe 0 1 (i. p i ≡ a) refl

abbrev grows : (n : ℕ) → n + zero ≡ (n + zero) + zero
grows n = sym (+-zero (n + zero))

abbrev over : (B : 𝕀 → Type 0) (x : B 0) → (i : 𝕀) → B i [ i = 0 ↦ x | i = 1 ↦ coe 0 1 (j. B j) x ]
over B x = λ i. coe 0 i (j. B j) x

abbrev Injective : (ℕ → ℕ) → Type 0
Injective f = (a b : ℕ) → f a ≡ f b → a ≡ b

abbrev cancel : (f : ℕ → ℕ) → Injective f → (a : ℕ) → f (a + zero) ≡ f a
cancel f _ a = ap f (+-zero a)

abbrev pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

abbrev suc-inj : Injective suc
suc-inj a b p = λ i. pred (p i)

dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

infix 4 ◌≤◌
data ◌≤◌ : ℕ → ℕ → Type 0 where
  z≤ : {n : ℕ} → zero ≤ n
  s≤ : {m n : ℕ} → m ≤ n → suc m ≤ suc n

data Even : ℕ → Type 0 where
  base : Even zero
  step : {n : ℕ} → Even n → Even (suc (suc n))

data Odd : ℕ → Type 0 where
  base : Odd (suc zero)
  step : {n : ℕ} → Odd n → Odd (suc (suc n))

record Pos (n : ℕ) : Type 0 where
  out : ℕ

pos-one : Pos (suc zero)
pos-one = record { out = zero }

dbl-at : {n : ℕ} → Pos n → dbl (n + zero) ≡ dbl n
dbl-at {n} _ = ap dbl (+-zero n)
";
    const F: &str = "(f : ℕ → ℕ) (k : ℕ) → f (k + suc zero) ≡ f (suc k)";
    // (the sets, each with its list; the declaration's type; its body, with each set's name where its list may stand)
    type Case = (
        &'static [(&'static str, &'static str)],
        &'static str,
        &'static str,
    );
    let cases: &[Case] = &[
        // accepted: alone, among other entries, twice, nested, marked
        (&[("S", "+-zero, +-suc")], F, "t f k = simp (S) refl"),
        (&[("S", "+-suc")], F, "t f k = simp (+-zero, S) refl"),
        (
            &[("S", "+-zero, +-suc")],
            F,
            "t f k = simp (S, +-zero, S) refl",
        ),
        (
            &[("S", "+-zero"), ("T", "S, +-suc")],
            F,
            "t f k = simp (T) refl",
        ),
        (
            &[("S", "← +-suc")],
            "(f : ℕ → ℕ) (k : ℕ) → f (suc (k + zero)) ≡ f (k + suc zero)",
            "t f k = simp (S) refl",
        ),
        // a member fills an argument by its type, as a written name does
        (
            &[("S", "cancel, suc-inj")],
            "(k : ℕ) → suc (k + zero) ≡ suc k",
            "t k = simp (S) refl",
        ),
        // a member of a record type beside a lemma with such a premise
        (
            &[("S", "dbl-at, pos-one")],
            "dbl (suc zero + zero) ≡ dbl (suc zero)",
            "t = simp (S) refl",
        ),
        // a member that is a definition to open, where it does not unfold
        (
            &[("S", "+-zero, dbl")],
            "(k : ℕ) → dbl (k + zero) ≡ dbl k",
            "t k = simp (S) refl",
        ),
        // refused by `simp`: a line of types that varies; a side that is a bare variable; an equation that goes on for ever
        (&[("S", "+-zero, over")], F, "t f k = simp (S) refl"),
        (&[("S", "+-suc, ← +-zero")], F, "t f k = simp (S) refl"),
        (
            &[("S", "grows")],
            "(f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k",
            "t f k = simp (S) refl",
        ),
        // every tactic's list
        (&[("S", "+-suc, +-zero")], F, "t f k = rw (S) refl"),
        (&[("S", "+-zero, +-suc")], F, "t f k = rw (S) refl"),
        (
            &[("S", "+-zero")],
            "(k : ℕ) → k + zero ≡ k",
            "t k = search (S)",
        ),
        (
            &[("S", "← +-zero")],
            "(k : ℕ) → k + zero ≡ k",
            "t k = search (S)",
        ),
        // constructors: alone, beside a lemma and through a set; of two data types that share their names; too few for the goal; to `grw`,
        // which reads one by synthesis; marked
        (
            &[("S", "z≤, s≤")],
            "(n : ℕ) → suc (suc zero) ≤ suc (suc n)",
            "t n = search (S)",
        ),
        (
            &[("S", "s≤, +-zero"), ("T", "z≤, S")],
            "(n : ℕ) → suc zero ≤ suc n",
            "t n = search (T)",
        ),
        (
            &[("S", "Even.base, Odd.base, Odd.step")],
            "Odd (suc (suc (suc zero)))",
            "t = search (S)",
        ),
        (&[("S", "s≤")], "(n : ℕ) → zero ≤ n", "t n = search (S)"),
        (&[("S", "z≤")], "(n : ℕ) → zero ≤ n", "t n = grw (S) z≤"),
        (&[("S", "← z≤")], "(n : ℕ) → zero ≤ n", "t n = search (S)"),
    ];
    for (sets, ty, body) in cases {
        let declared: String = (sets.iter())
            .map(|(name, list)| format!("ruleset {name} = ({list})\n\n"))
            .collect();
        // (innermost last: a set that lists a set is written out first)
        let written = sets
            .iter()
            .rev()
            .fold(body.to_string(), |text, (name, list)| {
                let one = |t: &str, from: String, to: String| t.replace(&from, &to);
                let text = one(&text, format!("({name})"), format!("({list})"));
                let text = one(&text, format!("({name}, "), format!("({list}, "));
                let text = one(&text, format!(", {name}, "), format!(", {list}, "));
                one(&text, format!(", {name})"), format!(", {list})"))
            });
        let told = |src: String| {
            with(&src, |c| {
                let d = (c.decls.iter().find(|d| d.name == "t")).expect("a report for t");
                // (a refusal at the set's name says besides what the set stands for)
                let said: Vec<String> = (d.errors.iter())
                    .map(|e| {
                        let said = e.message.finding();
                        let own = said.find(". (`S` is a set: it stands here for ");
                        let own = own.or_else(|| said.find(". (`T` is a set: it stands here for "));
                        said[..own.unwrap_or(said.len())].to_string()
                    })
                    .collect();
                let kinds: Vec<EK> = d.errors.iter().map(|e| e.kind.clone()).collect();
                // (all but `t`: the lemmas, and the sets, of which nothing is asked)
                let sets_stand = (c.decls.iter())
                    .filter(|d| d.name != "t")
                    .all(|d| d.status == Status::Admitted);
                (
                    (d.status, kinds, said, d.steps.elaboration, d.steps.kernel),
                    sets_stand,
                )
            })
        };
        let (by_the_set, sets_stand) = told(format!("{PRE}{lemmas}\n{declared}t : {ty}\n{body}\n"));
        let (by_the_list, _) = told(format!("{PRE}{lemmas}\nt : {ty}\n{written}\n"));
        assert!(sets_stand, "{declared}");
        assert_ne!(*body, written, "the case names no set");
        assert_eq!(by_the_set, by_the_list, "{declared}{body}\n{written}");
    }
}

/// A member is `pub` too if it comes through a module that another passes on, which no line of the file names, or behind a data type that is passed on.
#[test]
fn a_pub_set_may_list_what_comes_through_a_module_that_is_passed_on() {
    let texts = [
        (
            "Low",
            "pub it : Unit {0}\nit = tt\n\npub data D : Type 0 where\n  d : D\n",
        ),
        ("Mid", "pub from Low use it, D\n"),
        ("Face", "pub use Mid\n"),
        (
            "Top",
            "from Face.Mid use it, D\n\npub ruleset S = (it, D.d)\n",
        ),
    ];
    let c = super::axioms::run_over(&texts, &["Top"], |opts| opts);
    assert!(c.module("Top").expect("reported").verdict().builds());
}

/// A `pub` set has only `pub` members, sets and constructors among them too. A set that is not `pub` lists what it likes.
#[test]
fn a_pub_set_has_only_pub_members() {
    let lemmas = "
abbrev pub open-lemma : (n : ℕ) → n + zero ≡ n
open-lemma = +-zero

abbrev shut-lemma : (n k : ℕ) → n + suc k ≡ suc (n + k)
shut-lemma = +-suc

ruleset Shut = (open-lemma, shut-lemma)

pub ruleset Open = open-lemma

pub data Seen : Type 0 where
  seen : Seen

data Unseen : Type 0 where
  unseen : Unseen
";
    for (line, says) in [
        ("pub ruleset S = (open-lemma, Open)", ""),
        ("ruleset S = (shut-lemma, Shut, Open)", ""),
        (
            "pub ruleset S = (open-lemma, shut-lemma)",
            "`S` is `pub` and its member `shut-lemma` is not: whoever names the set from outside could not write its list",
        ),
        (
            "pub ruleset S = (← shut-lemma)",
            "its member `shut-lemma` is not",
        ),
        ("pub ruleset S = Shut", "its member `Shut` is not"),
        // (a constructor is `pub` as its data type is)
        ("pub ruleset S = (open-lemma, seen)", ""),
        ("ruleset S = (unseen, seen)", ""),
        (
            "pub ruleset S = (seen, unseen)",
            "its member `unseen` is not: whoever names the set from outside could not write its list. Mark its data type `pub`",
        ),
    ] {
        let src = format!("{PRE}{lemmas}\n{line}\n");
        with(&src, move |c| {
            let (s, _, m) = verdict(c, "S");
            match says {
                "" => assert_eq!(s, Status::Admitted, "{line}: {m}"),
                _ => {
                    assert_eq!(s, Status::Rejected, "{line}");
                    assert!(m.contains(says), "{line}: {m}");
                }
            }
        });
    }
}

/// Two definitions of two modules that have one name are two entries, by a set as by the list: `simp` tells entries apart by the
/// definition that each names. (By their text, which for a member is its bare name, the second would be no given, and the
/// call by the set would be refused.)
#[test]
fn two_members_of_one_name_are_two_entries() {
    use crate::session::{CheckOptions, MemoryModules, check_with};
    let base = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
  alt : ℕ → ℕ

infixl 6 ◌+◌
abbrev pub ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)
alt m + n = alt (m + n)

infix 4 ◌≡◌
abbrev pub ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev pub refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

abbrev pub ap {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
ap f p = λ i. f (p i)

abbrev pub +-zero : (n : ℕ) → n + zero ≡ n
+-zero zero = refl
+-zero (suc n) = ap suc (+-zero n)
+-zero (alt n) = ap alt (+-zero n)

abbrev pub pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n
pred (alt n) = n

abbrev pub Injective : (ℕ → ℕ) → Type 0
Injective f = (a b : ℕ) → f a ≡ f b → a ≡ b

pub data W : Type 0 where
  wrap : (ℕ → ℕ) → ℕ → W

abbrev pub cancel : (f : ℕ → ℕ) → Injective f → (a : ℕ) → wrap f (a + zero) ≡ wrap f a
cancel f _ a = ap (wrap f) (+-zero a)
";
    let p = "from Base use ℕ, suc, pred, ◌≡◌, Injective\n\nabbrev pub inj : Injective suc\ninj a b e = λ i. pred (e i)\n";
    let q = "from Base use ℕ, alt, pred, ◌≡◌, Injective\n\nabbrev pub inj : Injective alt\ninj a b e = λ i. pred (e i)\n";
    let head = "from Base use ℕ, zero, suc, alt, W, wrap, ◌+◌, ◌≡◌, refl, cancel\nuse P\nuse Q\n\n";
    let ty = "t : (h : W → W → ℕ) (k : ℕ) → h (wrap suc (k + zero)) (wrap alt (k + zero)) ≡ h (wrap suc k) (wrap alt k)\n";
    let told = |entry: String| {
        let map: crate::hash::Map<String, String> = [("Base", base), ("P", p), ("Q", q)]
            .into_iter()
            .map(|(n, s)| (n.to_string(), s.to_string()))
            .collect();
        antt_terms::with_large_stack(move |stack| {
            let c = check_with(
                &entry,
                "M",
                &mut MemoryModules(map),
                CheckOptions::on(stack),
            );
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            let (s, k, m) = verdict(&c, "t");
            let d = (c.decls.iter().find(|d| d.name == "t")).expect("a report for t");
            (s, k, m, d.steps.elaboration, d.steps.kernel)
        })
    };
    let by_the_set = told(format!(
        "{head}ruleset S = (cancel, P.inj, Q.inj)\n\n{ty}t h k = simp S refl\n"
    ));
    let by_the_list = told(format!(
        "{head}{ty}t h k = simp (cancel, P.inj, Q.inj) refl\n"
    ));
    assert_eq!(by_the_list.0, Status::Admitted, "{}", by_the_list.2);
    assert_eq!(by_the_set, by_the_list);
}

/// A refusal names a member as the call could write it: its own last word may be a variable there, or another module's item.
#[test]
fn a_member_is_named_as_the_call_could_write_it() {
    use crate::session::{CheckOptions, MemoryModules, check_with};
    let low = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub data E : N → Type 0 where\n  es : (n : N) → E n → E (s (s n))\n\n\
               pub f : N → N\nf n = n\n\npub law : (n : N) → Path N (f n) (f (f n))\nunfolding f\nlaw n = λ _. n\n\n\
               pub ruleset on = (law)\npub ruleset back = (← law)\npub ruleset up = (es)\n\n\
               pub c : N\nc = z\n\npub ruleset odd = (c)\n";
    for (ty, call, said) in [
        (
            "Path N (f n) n",
            "rw back ?",
            "`lib.Low.law` in the list, without",
        ),
        ("Path N (f n) n", "simp on ?", "`lib.Low.law`"),
        ("Path N (f n) n", "cc on", "the entry `lib.Low.law` is no"),
        ("Path N (f n) n", "grw odd ?", "`lib.Low.c`"),
        (
            "Path N (f n) n",
            "simp (on, lib.Low.law) ?",
            "`lib.Low.law`",
        ),
        // (a name that is bound elsewhere hides nothing at the call)
        ("((h : N) → N) → E n", "λ u. rw own ?", "here for `h`"),
        ("E n", "search up", "in the list: `lib.Low.es`"),
        ("E n", "rw up ?", "it stands here for `lib.Low.es`"),
    ] {
        let app = format!(
            "from lib.Low use N, E, f, on, back, up, odd\n\nh : N → N\nh n = n\n\nruleset own = (h)\n\nt : (law es n : N) → {ty}\nt law es n = {call}\n"
        );
        let m = antt_terms::with_large_stack(move |stack| {
            let mut low = MemoryModules([("lib.Low".into(), low.into())].into_iter().collect());
            let c = check_with(&app, "lib.App", &mut low, CheckOptions::on(stack));
            (c.decls
                .iter()
                .flat_map(|d| &d.errors)
                .map(|e| e.message.to_string()))
            .collect::<String>()
        });
        assert!(m.contains(said) && !m.contains("`law`"), "{call}: {m}");
    }
}

/// A law whose side is a parameter of its `mod _` block may stand in a set of the block, and serves the calls inside the
/// block. After the block that side is an argument of the law, a bare variable: a call there is refused, by the set as by
/// the list.
#[test]
fn a_blocks_own_hypothesis_may_stand_in_its_set() {
    let block = "
mod _ (n : ℕ) (h : n ≡ zero) where
  abbrev h·s : n ≡ zero
  h·s = h

  ruleset H = (h·s)

  abbrev inside : (f : ℕ → ℕ) → f n ≡ f zero
  inside f = simp H refl
";
    let after = |list: &str| {
        format!(
            "{PRE}{block}
abbrev after : (f : ℕ → ℕ) (m : ℕ) → m ≡ zero → f m ≡ f zero
after f m e = simp {list} refl
"
        )
    };
    let by_the_list = with(&after("(h·s)"), |c| verdict(c, "after"));
    with(&after("H"), move |c| {
        for n in ["h·s", "H", "inside"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        let (s, k, m) = verdict(c, "after");
        assert_eq!(
            (s, k.clone()),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{m}"
        );
        let own = m
            .find(". (`H` is a set: ")
            .expect("what the set stands for");
        assert_eq!((s, k, m[..own].to_string()), by_the_list);
    });
}

/// A set that stands for more entries than antt writes out is a limit: nothing is said against the text.
#[test]
fn a_set_of_too_many_entries_is_a_limit() {
    let sets = (1..=17).map(|k| format!("ruleset S{k} = (S{0}, S{0})\n", k - 1));
    let sets = String::from_iter(sets);
    let src = format!("{PRE}\nruleset S0 = refl\n{sets}\nt : zero ≡ zero\nt = search only S17\n");
    with(&src, |c| {
        let t = c.decls.last().expect("t");
        assert_eq!(
            (t.errors[0].kind.clone(), t.errors[0].limit),
            (EK::ResourceLimit, Some(crate::elab::error::Limit::Rows))
        );
        let verdict = crate::session::Verdict::of(&c.decls, c.stopped.as_ref());
        assert_eq!(verdict, crate::session::Verdict::MemoryLimit);
    });
}

/// A member that cannot be read as an entry is named, and the refusal says what the set stands for.
#[test]
fn a_member_that_is_a_square_is_named() {
    let src = format!(
        "{PRE}data T : Type 0 where
  b : T
  sq : (i j : 𝕀) → T [ i = 0 ↦ b | i = 1 ↦ b | j = 0 ↦ b | j = 1 ↦ b ]

ruleset S = (sq)

by_simp : (g : T → ℕ) → Path ℕ (g b) zero → Path ℕ (g b) zero
by_simp g h = simp S h

by_search : (g : T → ℕ) → Path ℕ (g b) zero → Path ℕ (g b) zero
by_search g h = search S
"
    );
    with(&src, |c| {
        for name in ["by_simp", "by_search"] {
            let said = verdict(c, name).2;
            assert!(
                said.starts_with("path constructor `sq` short of its fields or dimensions is a cube of 2 dimensions")
                    && said.ends_with("(`S` is a set: it stands here for `sq`.)"),
                "{said}"
            );
        }
    });
}
