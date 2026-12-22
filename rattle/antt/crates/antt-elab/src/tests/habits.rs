// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The table of what is written so elsewhere ([`crate::habits`]): it is well formed, each spelling's refusal says antt's way, what a
//! hint says to write is admitted, and a hint stands only where it has something to say.

use crate::habits::{NAMES, OPENERS, SLIPS, STRAYS, Slip, WAYS};
use crate::habits::{of_a_slip, way, way_of_a_name, way_of_a_stray};
use crate::session::{CheckOptions, Checked, check_file_with};

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

record Pair (A B : Type 0) : Type 0 where
  fst : A
  snd : B

infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

";

fn check(header: &str, text: &str) -> Checked {
    let src = format!("{header}{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        check_file_with(
            &src,
            CheckOptions {
                allow_holes: true,
                ..CheckOptions::on(stack)
            },
        )
    })
}

/// All that the check of `text` says in refusal.
fn said(text: &str) -> String {
    let c = check("", text);
    let of_decls = c.decls.iter().flat_map(|d| &d.errors);
    (c.stopped.iter().chain(of_decls))
        .map(|e| e.words().into_owned())
        .collect::<Vec<_>>()
        .join("\n")
}

#[test]
fn the_table_is_well_formed() {
    let mut seen = crate::hash::Set::<&str>::default();
    for (spellings, _) in WAYS.iter().chain(NAMES) {
        assert!(!spellings.is_empty());
        for s in *spellings {
            assert!(seen.insert(*s), "`{s}` stands twice");
        }
    }
    for o in OPENERS {
        assert!(
            seen.contains(o),
            "`{o}` opens a form and is not in the table"
        );
    }
    let of_slips = SLIPS.iter().map(|s| s.1);
    for way in (WAYS.iter().chain(NAMES).map(|w| w.1))
        .chain(STRAYS.iter().map(|s| s.1))
        .chain(of_slips)
    {
        // a clause that can follow "…; " and "(note: …)", and that shows what to write
        let first = way.chars().next().expect("words");
        assert!(first == '`' || first.is_lowercase(), "{way}");
        assert!(!way.ends_with('.'), "{way}");
        let ticks = way.matches('`').count();
        assert!(ticks >= 2 && ticks % 2 == 0, "{way}");
    }
}

/// Each spelling, written where a term is expected, is refused, and the refusal goes on with antt's way.
#[test]
fn a_refusal_at_each_spelling_says_antts_way() {
    for (spellings, way) in WAYS.iter().chain(NAMES) {
        for s in *spellings {
            let said = said(&format!("t : ℕ\nt = {s}\n"));
            assert!(said.contains(way), "`{s}`: {said}");
        }
    }
}

/// For each hint, by its first spelling, a text that does what the hint says to write: it is admitted. So a hint cannot outlive the
/// syntax that it shows. Four want a second module, and other tests hold them: a `mod` line (`tests/visibility.rs`); `V`, `vin` and
/// `vproj`, whose equivalence is a library's (`docs/primer/src/Cubes.antt`, which `crates/antt/tests/primer.rs` checks); and `grind` and the line for `arith` (`crates/antt/tests/grind.rs`).
#[test]
fn what_a_hint_says_to_write_is_admitted() {
    let texts: &[(&str, &str, &str)] = &[
        ("->", "", "f : ℕ → ℕ\nf n = n\n"),
        (
            "=>",
            "",
            "f : ℕ → ℕ\nf = λ x. elim x [ zero ↦ zero | suc n ↦ n ]\n",
        ),
        ("fun", "", "f : ℕ → ℕ\nf = λ x. x\n"),
        ("λx", "", "f : ℕ → ℕ\nf = λ x. x\n"),
        ("\\", "", "f : ℕ → ℕ\nf = λ x. x\n"),
        (
            "∀",
            "",
            "f : (x : ℕ) → ℕ\nf x = x\n\ng : (i : 𝕀) → ℕ [ ∀ j. i = 0 ∨ j = 0 ↦ zero ]\ng i = zero\n",
        ),
        (
            "Set",
            "",
            "A : Type 1\nA = Type 0\n\nB {ℓ} : Type ℓ → Type ℓ\nB X = X\n",
        ),
        ("Level", "", "f {ℓ} : Type ℓ → Type ℓ\nf A = A\n"),
        (
            "lsuc",
            "",
            "U {ℓ} : Type (ℓ + 1)\nU = Type ℓ\n\nP {ℓ κ} : Type ℓ → Type κ → Type (ℓ ⊔ κ)\nP A B = A × B\n",
        ),
        (
            "by",
            "",
            "r : (n m : ℕ) → n ≡ m → suc n ≡ suc m\nr n m p = rw p\n\ns : (n m : ℕ) → n ≡ m → suc n ≡ suc m\ns n m p = simp p\n\nq : (P : ℕ → Type 0) → P zero → P zero\nq P h = search\n",
        ),
        (
            "begin",
            "",
            "infixr 2 ◌≡⟨◌⟩◌\ninfix 3 ◌∎\n◌≡⟨◌⟩◌ : (a : ℕ) {b c : ℕ} → a ≡ b → b ≡ c → a ≡ c\na ≡⟨ p ⟩ q = rw p q\n\n◌∎ : (a : ℕ) → a ≡ a\na ∎ = λ _. a\n\nt : (a b : ℕ) → a ≡ b → a ≡ b\nt a b p = a ≡⟨ p ⟩ b ≡⟨ (λ _. b) ⟩ b ∎\n",
        ),
        ("sorry", "", "f : ℕ\nf = ?\n"),
        (
            "match",
            "",
            "f : ℕ → ℕ\nf n = elim n [ zero ↦ zero | suc m ↦ m ]\n\ng : ℕ → ℕ\ng zero = zero\ng (suc m) = m\n",
        ),
        (
            "with",
            "",
            "f : ℕ → ℕ\nf n = go (suc n)\n  where\n    go : ℕ → ℕ\n    go zero = zero\n    go (suc m) = m\n",
        ),
        (
            "rewrite",
            "",
            "r : (n m : ℕ) (P : ℕ → Type 0) → n ≡ m → P m → P n\nr n m P e t = rw e t\n",
        ),
        (
            "only",
            "",
            "r : (a b c : ℕ) (f : a ≡ c → ℕ) → a ≡ b → b ≡ c → ℕ\nr a b c f p q = f (cc only (p, q))\n",
        ),
        (
            "[x]",
            "",
            "r : (a b c : ℕ) → a ≡ b → b ≡ c → suc a ≡ suc c\nr a b c p q = rw (p, q)\n\nf : ℕ → ℕ\nf n = elim n [ zero ↦ zero | suc m ↦ m ]\n",
        ),
        (
            "←x",
            "",
            "r : (n m : ℕ) → n ≡ m → suc m ≡ suc n\nr n m p = rw (← p)\n\n◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n\nt : ℕ\nt = do suc (← zero)\n",
        ),
        ("Σ", "", "P : Type 0\nP = (x : ℕ) × (x ≡ x)\n"),
        (
            "∧",
            "",
            "P : Type 0\nP = ℕ × ℕ\n\ng : (i j : 𝕀) → ℕ [ i = 0 ∧ j = 0 ↦ zero ]\ng i j = zero\n",
        ),
        (
            "&&",
            "",
            "data Bool : Type 0 where\n  true : Bool\n  false : Bool\n\ninfixl 3 ◌&&◌\n◌&&◌ : Bool → Bool → Bool\ntrue && b = b\nfalse && b = false\n\nt : Bool\nt = true && false\n\nP : Type 0\nP = ℕ × ℕ\n",
        ),
        (
            "∨",
            "",
            "data ◌⊎◌ (A B : Type 0) : Type 0 where\n  inl : A → ◌⊎◌ A B\n  inr : B → ◌⊎◌ A B\ninfixr 1 ◌⊎◌\n\nP : Type 0\nP = ℕ ⊎ ℕ\n\ng : (i : 𝕀) → ℕ [ i = 0 ∨ i = 1 ↦ zero ]\ng i = zero\n",
        ),
        (
            "||",
            "",
            "data Bool : Type 0 where\n  true : Bool\n  false : Bool\n\ninfixl 2 ◌||◌\n◌||◌ : Bool → Bool → Bool\ntrue || b = true\nfalse || b = b\n\nt : Bool\nt = true || false\n\ndata Either (A B : Type 0) : Type 0 where\n  inl : A → Either A B\n  inr : B → Either A B\n\ninfixr 2 ◌∨₁◌\nabbrev ◌∨₁◌ : Type 0 → Type 0 → Type 0\nA ∨₁ B = ∥ Either A B ∥₁\n\nP : Type 0\nP = ℕ ∨₁ ℕ\n",
        ),
        (
            "⟨",
            "",
            "p : ℕ × ℕ\np = (zero , zero)\n\nq : Pair ℕ ℕ\nq = record { fst = zero; snd = zero }\n",
        ),
        (":=", "", "f : ℕ → ℕ\nf x = let y = x in y\n"),
        (
            "::",
            "",
            "data List (A : Type 0) : Type 0 where\n  [] : List A\n  ◌∷◌ : A → List A → List A\ninfixr 5 ◌∷◌\n\nl : List ℕ\nl = zero ∷ []\n",
        ),
        (
            "==",
            "",
            "E : ℕ → ℕ → Type 0\nE a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]\n\nF : ℕ → ℕ → Type 0\nF a b = a ≡ b\n",
        ),
        (
            "·",
            "",
            "infixr 30 ◌∙◌\n◌∙◌ : {a b c : ℕ} → a ≡ b → b ≡ c → a ≡ c\np ∙ q = λ i. hcom 0 1 (p i) [ i = 0 ↦ _. p 0 | i = 1 ↦ j. q j ]\n\nt : (a b : ℕ) → a ≡ b → b ≡ a → a ≡ a\nt a b p q = p ∙ q\n",
        ),
        ("!=", "", "D : ℕ → ℕ → Type 0\nD a b = ¬ (a ≡ b)\n"),
        (
            "<=",
            "",
            "infix 4 ◌≤◌ ◌<◌\ndata ◌≤◌ : ℕ → ℕ → Type 0 where\n  zero-le : {n : ℕ} → zero ≤ n\n  suc-le-suc : {n m : ℕ} → n ≤ m → suc n ≤ suc m\n\nabbrev ◌<◌ : ℕ → ℕ → Type 0\nn < m = suc n ≤ m\n\nP : ℕ → ℕ → Type 0\nP a b = (a ≤ b) × (a < b)\n",
        ),
        ("def", "", "f : ℕ → ℕ\nf x = x\n"),
        ("inductive", "", "data T : Type 0 where\n  c : ℕ → T\n"),
        ("structure", "", "record R : Type 0 where\n  f : ℕ\n"),
        (
            "Instance",
            "",
            "record Monoid (A : Type 0) : Type 0 where\n  unit : A\n\ninstance m : Monoid ℕ\nm = record { unit = zero }\n\nf : {A : Type 0} ⦃m : Monoid A⦄ → A\nf ⦃m⦄ = m.unit\n",
        ),
        (
            "postulate",
            "",
            "f : {A B : Type 0} (h : A) → (A → B) → B\nf h g = g h\n\naxiom k : ℕ\n",
        ),
        ("variable", "", "mod _ (x : ℕ) where\n  f : ℕ\n  f = x\n"),
        (
            "private",
            "",
            "pub T : Type 1\nT = Type 0\n\nf : ℕ\nf = zero\n\ne : f ≡ zero\nunfolding f\ne = λ _. zero\n",
        ),
        (
            "end",
            "",
            "mod _ (x : ℕ) where\n  f : ℕ\n  f = x\n\ng : ℕ\ng = zero\n",
        ),
        (
            "import",
            "from Prim.Axiom use Lem, Ac\n\n",
            "f : ℕ\nf = zero\n",
        ),
        (
            "notation",
            "",
            "infixl 6 ◌+◌\n◌+◌ : ℕ → ℕ → ℕ\na + b = a\n\nt : ℕ\nt = zero + zero\n",
        ),
        ("field", "", "record R : Type 0 where\n  f : ℕ\n  g : ℕ\n"),
        (
            "constructor",
            "",
            "record R : Type 0 where\n  f : ℕ\n\nr : R\nr = record { f = zero }\n",
        ),
        ("/-", "", "-- a comment\n{- another -}\nf : ℕ\nf = zero\n"),
        ("$", "", "f : ℕ\nf = suc (suc zero)\n"),
        ("5u32", "", "t : ℕ\nt = 5\n"),
        (
            "-5",
            "",
            "data ℤ : Type 0 where\n  pos : ℕ → ℤ\n\nneg_ℤ : ℤ → ℤ\nneg_ℤ k = k\n\nt : ℤ\nt = neg_ℤ (pos 5)\n",
        ),
        ("'a'", "", "t : ℕ\nt = 97\n"),
        (
            "b\"a\"",
            "",
            "data L : Type 0 where\n  [] : L\n  ◌∷◌ : ℕ → L → L\n  infixr 5 ◌∷◌\n\nt : L\nt = b'a' ∷ b'b' ∷ []\n",
        ),
        (
            "fst",
            "",
            "a : ℕ × ℕ → ℕ\na p = p.0\n\nb : ℕ × ℕ → ℕ\nb p = p.1\n\nc : Pair ℕ ℕ → ℕ\nc r = r.fst\n",
        ),
        (
            "<-",
            "",
            "◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n\nt : ℕ\nt = do\n  a ← zero\n  a\n\nu : ℕ\nu = do suc (← zero)\n\nr : (n m : ℕ) → n ≡ m → suc m ≡ suc n\nr n m p = rw (← p)\n",
        ),
        (
            "←",
            "",
            "r : (n m : ℕ) → n ≡ m → suc m ≡ suc n\nr n m p = rw (← p)\n",
        ),
        ("have", "", "f : ℕ → ℕ\nf n = let h : ℕ = suc n in h\n"),
        ("the", "", "f : ℕ → ℕ\nf n = let x : ℕ = suc n in x\n"),
        (
            "()",
            "",
            "u : Unit {0}\nu = tt\n\nabs : ⊥ → ℕ\nabs = elim [ ]\n",
        ),
        ("⊤", "", "u : Unit {0}\nu = tt\n"),
        ("False", "", "f : ⊥ → ℕ\nf e = absurd e\n"),
        (
            "isProp",
            "",
            "P : Type 0 → Type 0\nP A = IsProp A × IsSet A\n",
        ),
        (
            "i0",
            "",
            "f : (𝕀 → ℕ) → ℕ\nf p = p 0\n\ng : (𝕀 → ℕ) → ℕ\ng p = p 1\n",
        ),
        (
            "~",
            "",
            "f : (𝕀 → ℕ) → 𝕀 → ℕ\nf p i = p i\n\nsym : {a b : ℕ} → a ≡ b → b ≡ a\nsym {a = a} p = λ i. hcom 0 1 a [ i = 0 ↦ k. p k | i = 1 ↦ _. a ]\n\nback : {a b : ℕ} → a ≡ b → b ≡ a\nback p = sym p\n",
        ),
        (
            "hcomp",
            "",
            "then : {a b c : ℕ} → a ≡ b → b ≡ c → a ≡ c\nthen {a = a} p q = λ i. hcom 0 1 (p i) [ i = 0 ↦ _. a | i = 1 ↦ k. q k ]\n\nalso : {a b c : ℕ} → a ≡ b → b ≡ c → a ≡ c\nalso {a = a} p q = λ i. com 0 1 (_. ℕ) (p i) [ i = 0 ↦ _. a | i = 1 ↦ k. q k ]\n\nfiller : {a b c : ℕ} → a ≡ b → b ≡ c → 𝕀 → 𝕀 → ℕ\nfiller {a = a} p q j i = hcom 0 j (p i) [ i = 0 ↦ _. a | i = 1 ↦ k. q k ]\n",
        ),
        (
            "transp",
            "",
            "move : (A : 𝕀 → Type 0) → A 0 → A 1\nmove A a = coe 0 1 (k. A k) a\n",
        ),
        (
            "Partial",
            "",
            "f : (φ : 𝔽) → ([ φ ] → ℕ) → ℕ\nf φ u = zero\n\ng : (φ : 𝔽) → [ φ ] → ℕ\ng φ = zero\n",
        ),
    ];
    for (spellings, way) in WAYS {
        let first = spellings[0];
        let Some((_, header, text)) = texts.iter().find(|t| t.0 == first) else {
            assert!(
                matches!(first, "namespace" | "Glue" | "decide" | "arith"),
                "no text for: {way}"
            );
            continue;
        };
        let c = check(header, text);
        let fine = c.stopped.is_none()
            && (c.decls.iter()).all(|d| d.errors.is_empty() && d.obligations.is_empty());
        assert!(
            fine,
            "{way}\n{text}{:?}\n{:?}",
            c.stopped,
            c.decls.iter().flat_map(|d| &d.errors).collect::<Vec<_>>()
        );
    }
    assert!(texts.iter().all(|t| WAYS.iter().any(|w| w.0[0] == t.0)));
}

/// Texts as somebody might first write them, each with the spelling whose hint it is told.
#[test]
fn what_is_written_so_elsewhere_is_told_antts_way() {
    for (text, spelling) in [
        ("f : ℕ -> ℕ\nf n = n\n", "->"),
        ("f : ℕ → ℕ\nf = fun x => x\n", "fun"),
        ("f : ℕ → ℕ\nf = fun x ↦ x\n", "fun"),
        ("f : ℕ → ℕ\nf = λn. n\n", "λx"),
        (
            "r : (n m : ℕ) → n ≡ m → suc n ≡ suc m\nr n m p = rw [p]\n",
            "[x]",
        ),
        (
            "r : (n m : ℕ) → n ≡ m → suc m ≡ suc n\nr n m p = rw [←p]\n",
            "[x]",
        ),
        (
            "r : (n m : ℕ) → n ≡ m → suc m ≡ suc n\nr n m p = rw [← p]\n",
            "[x]",
        ),
        (
            "r : (n m : ℕ) → n ≡ m → suc m ≡ suc n\nr n m p = rw ←p\n",
            "←x",
        ),
        (
            "r : (n m : ℕ) → n ≡ m → suc m ≡ suc n\nr n m p = rw ← p\n",
            "←",
        ),
        // (a nested action set tight, as Lean allows it)
        (
            "◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n\nt : ℕ\nt = do suc (←zero)\n",
            "←x",
        ),
        ("f : ℕ → ℕ\nf = λn.n\n", "λx"),
        ("f : ℕ → ℕ\nf = λ n => n\n", "=>"),
        (
            "f : ℕ → ℕ\nf n = elim n [ zero => zero | suc m => m ]\n",
            "=>",
        ),
        ("f : ℕ → ℕ\nf = \\n. n\n", "\\"),
        ("f : ℕ → ℕ\nf = \\x -> x\n", "\\"),
        ("f : ∀ (n : ℕ) → ℕ\nf n = n\n", "∀"),
        ("f : ∀ {n : ℕ} → ℕ\nf = zero\n", "∀"),
        ("f : forall (n : ℕ), ℕ\nf n = n\n", "forall"),
        ("f : Π (n : ℕ), ℕ\nf n = n\n", "Π"),
        ("Id : Set → Set\nId A = A\n", "Set"),
        ("P : Prop\nP = ℕ\n", "Prop"),
        ("data T : Set where\n  a : T\n", "Set"),
        ("Id : {ℓ : Level} → Type ℓ → Type ℓ\nId A = A\n", "Level"),
        ("f : ℕ → ℕ\nf n := n\n", ":="),
        ("f : ℕ → ℕ\nf n = let m := n in m\n", ":="),
        ("f : ℕ → ℕ\nf n = let m : ℕ := n; m\n", ":="),
        ("f :: ℕ → ℕ\nf n = n\n", "::"),
        ("def f (n : ℕ) : ℕ := n\n", "def"),
        ("theorem t : ℕ := zero\n", "theorem"),
        ("Definition f (n : ℕ) : ℕ := n.\n", "Definition"),
        ("Fixpoint f (n : ℕ) : ℕ := n.\n", "Fixpoint"),
        ("inductive T where\n  | a : T\n  | b : T\n", "inductive"),
        ("Inductive T : Type := a : T | b : T.\n", "Inductive"),
        ("structure S where\n  x : ℕ\n", "structure"),
        ("class C (A : Type 0) where\n  x : A\n", "class"),
        ("postulate\n  ax : ℕ\n", "postulate"),
        ("variable (n : ℕ)\n", "variable"),
        ("namespace Foo\nf : ℕ\nf = zero\nend Foo\n", "namespace"),
        ("section\nf : ℕ\nf = zero\nend\n", "section"),
        ("notation \"x\" => zero\n", "notation"),
        ("import Lib2\n", "import"),
        ("open import Lib2\n", "import"),
        ("Require Import Lib2.\n", "Require"),
        ("record R : Type 0 where\n  field\n    x : ℕ\n", "field"),
        ("record R : Type 0 where\n  field\n    fun : ℕ\n", "field"),
        ("private\n  variable\n    n : ℕ\n", "private"),
        ("f : ℕ → ℕ\nf n rewrite n | n = n\n", "rewrite"),
        (
            "infixl 6 ◌-◌\n◌-◌ : ℕ → ℕ → ℕ\na - b = a\n\nt : ℕ\nt = suc (-3)\n",
            "-5",
        ),
        (
            "record R : Type 0 where\n  constructor mk\n  x : ℕ\n",
            "constructor",
        ),
        (
            "f : ℕ → ℕ\nf n with n\n... | zero = zero\n... | suc m = m\n",
            "...",
        ),
        (
            "f : ℕ → ℕ\nf n = match n with\n  | zero => zero\n  | suc m => m\n",
            "match",
        ),
        (
            "f : ℕ → ℕ\nf n = case n of λ { zero → zero ; (suc m) → m }\n",
            "case",
        ),
        (
            "f : ℕ → ℕ\nf n = case n of\n  zero → zero\n  suc m → m\n",
            "case",
        ),
        ("P : Type 0\nP = Σ ℕ (λ n. ℕ)\n", "Σ"),
        ("P : Type 0\nP = Σ (n : ℕ) , ℕ\n", "Σ"),
        ("P : Type 0\nP = Σ[ n ∈ ℕ ] ℕ\n", "Σ["),
        ("P : Type 0\nP = ∃[ n ] ℕ\n", "∃["),
        ("P : Type 0\nP = ∃ n , ℕ\n", "∃"),
        ("P : Type 0\nP = exists n , ℕ\n", "exists"),
        ("P : Type 0\nP = ℕ ∧ ℕ\n", "∧"),
        ("P : Type 0\nP = ℕ ∨ ℕ\n", "∨"),
        ("f : Pair ℕ ℕ → ℕ\nf p = fst p\n", "fst"),
        ("p : ℕ × ℕ → ℕ\np x = proj₁ x\n", "proj₁"),
        ("abs : ⊥ → ℕ\nabs ()\n", "()"),
        ("g : ℕ → ℕ\ng (suc()) = zero\n", "()"),
        (
            "g : ℕ → ℕ\ng n = elim n [ zero() ↦ zero | suc m ↦ m ]\n",
            "()",
        ),
        ("abs : ⊥ → ℕ\nabs = λ ()\n", "()"),
        ("u : Unit {0}\nu = ()\n", "()"),
        ("t : ℕ\nt = by rfl\n", "by"),
        ("f : ℕ → ℕ\nf n = sorry\n", "sorry"),
        ("f : ℕ → ℕ\nf n = have m : ℕ := n\n  m\n", "have"),
        ("f : ℕ → ℕ\nf n = suc $ n\n", "$"),
        ("/- a comment -/\nf : ℕ\nf = zero\n", "/-"),
        ("P : Type 0\nP = ⊤\n", "⊤"),
        ("f : ℕ → ℕ\nf d = elim d with\n  | zero ↦ zero\n", "with"),
        ("P : ℕ → Type 0\nP a = a <= zero\n", "<="),
        ("t : ℕ\nt = suc 12usize\n", "5u32"),
        ("t : ℕ\nt = 'z'\n", "'a'"),
        ("t : ℕ\nt = b'é'\n", "'a'"),
        ("t : ℕ\nt = b'ab'\n", "'a'"),
        ("t : ℕ\nt = b'\\u{41}'\n", "'a'"),
        ("t : ℕ\nt = suc b\"abc\"\n", "b\"a\""),
        // (read in order, this statement is refused first for want of a `◌>>◌`)
        (
            "◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n\nt : ℕ\nt = do\n  a <- zero\n  a\n",
            "<-",
        ),
        // (… and these at `a`)
        (
            "◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n\n◌>>◌ : ℕ → ℕ → ℕ\n◌>>◌ m n = n\n\nt : ℕ\nt = do\n  a <- zero\n  a\n",
            "<-",
        ),
        (
            "◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n\n◌>>◌ : ℕ → ℕ → ℕ\n◌>>◌ m n = n\n\nt : ℕ\nt = do\n  (a , b) <- zero\n  a\n",
            "<-",
        ),
        (
            "◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n\n◌>>◌ : ℕ → ℕ → ℕ\n◌>>◌ m n = n\n\nt : ℕ\nt = do\n  a <- zero\n",
            "<-",
        ),
        // (`a` is bound, so the first refusal is already that of the `<-`)
        (
            "◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n\n◌>>◌ : ℕ → ℕ → ℕ\n◌>>◌ m n = n\n\nt : ℕ → ℕ\nt a = do\n  a <- zero\n  a\n",
            "<-",
        ),
        // (in a tactic's list)
        (
            "r : (n m : ℕ) → n ≡ m → suc m ≡ suc n\nr n m p = rw (<- p)\n",
            "<-",
        ),
        // (a nested action)
        (
            "◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n\nt : ℕ\nt = do suc (<- zero)\n",
            "<-",
        ),
        ("t : (n : ℕ) (p : n ≡ n) → ℕ\nt n p = p i0\n", "i0"),
        (
            "t : (n m : ℕ) → n ≡ m → m ≡ n\nt n m p = λ i. p (~ i)\n",
            "~",
        ),
        ("t : ℕ → ℕ\nt n = transp (λ i. ℕ) i0 n\n", "transp"),
        ("U {ℓ} : Type (lsuc ℓ)\nU = Type ℓ\n", "lsuc"),
        ("U : Type lzero\nU = ℕ\n", "lzero"),
    ] {
        let (said, way) = (said(text), way(spelling).expect(spelling));
        assert!(said.contains(way), "{text}{said}");
    }
    for (text, sign) in [
        ("p : ℕ × ℕ\np = zero , zero\n", ","),
        ("p : ℕ × ℕ\np = ⟨zero, zero⟩\n", ","),
        ("p : ℕ × ℕ\np = ⟨ zero , zero ⟩\n", ","),
        ("t : zero = zero\nt = λ _. zero\n", "="),
        ("f : ℕ = zero\n", "="),
    ] {
        let (said, way) = (said(text), way_of_a_stray(sign).expect(sign));
        assert!(said.contains(way), "{text}{said}");
    }
}

/// Each slip of form: texts that make it, which are told its hint, and a text that does as the hint says, which is admitted.
#[test]
fn a_slip_of_form_is_told_antts_way() {
    let plus = "infixl 6 ◌+◌\n◌+◌ : ℕ → ℕ → ℕ\na + b = a\n\n";
    let slips: &[(Slip, &[&str], &str)] = &[
        (
            Slip::Ascription,
            &[
                "t : ℕ\nt = (zero : ℕ)\n",
                "t : ℕ\nt = (? : ℕ)\n",
                "t : ℕ\nt = suc (zero : ℕ)\n",
                "t : ℕ\nt = (0 : (x : ℕ) → ℕ)\n",
                "t : Type 0\nt = f (0 : ℕ) → ℕ\n",
                "t : Type 0\nt = (suc 0 : ℕ) → ℕ\n",
                "t : ℕ → ℕ\nt n = (suc n : ℕ)\n",
                "◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n\nt : ℕ\nt = do\n  x ← (zero : ℕ)\n  x\n",
            ],
            "t : ℕ\nt = let x : ℕ = zero in x\n",
        ),
        (
            Slip::BindersBeforeTheColon,
            &[
                "t (n : ℕ) : ℕ\nt n = n\n",
                "t (n : ℕ) : ℕ = n\n",
                "t (n m : ℕ) (p : n ≡ m) : m ≡ n\nt = ?\n",
                "t (n : ℕ) = n\n",
                "pub t (n : ℕ) : ℕ\nt n = n\n",
            ],
            "t : (n : ℕ) → ℕ\nt n = n\n",
        ),
        (
            Slip::LetOfTwo,
            &[
                "t : ℕ\nt = let a = zero\n        b = suc a\n    in b\n",
                "t : ℕ\nt = let a = zero; b = suc a in b\n",
                "t : ℕ\nt = let a : ℕ = zero\n        b : ℕ = suc a\n    in b\n",
                "t : ℕ\nt = let a = zero : ℕ in a\n",
            ],
            "t : ℕ\nt = let a = zero in let b = suc a in b\n\nu : ℕ\nu = let a : ℕ = zero in a\n",
        ),
        (
            Slip::LetWithNoIn,
            &[
                "t : ℕ\nt =\n  let a = zero\n  suc a\n",
                "t : ℕ\nt = let a = zero\n\nu : ℕ\nu = t\n",
            ],
            "t : ℕ\nt =\n  let a = zero in\n  suc a\n",
        ),
        (
            Slip::InEndsAStatement,
            &[
                "◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n\nt : ℕ\nt = do\n  x ← zero\n  let y = x in\n  y\n",
            ],
            "◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n\nt : ℕ\nt = do\n  x ← zero\n  let y = x\n  y\n",
        ),
        (
            Slip::CommaInAName,
            &[
                "C[◌,◌] : ℕ → ℕ → ℕ\n",
                "C⟨◌, ◌⟩ : ℕ → ℕ → ℕ\n",
                "record R : Type 0 where\n  C[◌,◌] : ℕ → ℕ → ℕ\n",
            ],
            "C⟦◌∣◌⟧ : ℕ → ℕ → ℕ\nC⟦ a ∣ b ⟧ = a\n",
        ),
        (
            Slip::SeveralInABrace,
            &[
                "t : Pair ℕ ℕ → Pair ℕ ℕ\nt p = p { fst = zero; snd = zero }\n",
                "t : Pair ℕ ℕ\nt = { fst = zero, snd = zero }\n",
            ],
            "t : Pair ℕ ℕ → Pair ℕ ℕ\nt p = record p { fst = zero; snd = zero }\n",
        ),
        (
            Slip::SeveralNamesBeforeAColon,
            &[
                "record R : Type 0 where\n  pub a b : ℕ\n",
                "record R : Type 0 where\n  a, b : ℕ\n",
                "T : Type 0\nT = record { a b : ℕ }\n",
                "a b : ℕ\na = zero\nb = zero\n",
                "◌*◌,◌-◌ : ℕ → ℕ → ℕ\n",
            ],
            "record R : Type 0 where\n  a : ℕ\n  b : ℕ\n\ndata C : Type 0 where\n  c d : C\n\nf : (x : ℕ) → ℕ\nf x = x\n",
        ),
        (
            Slip::LetOfAFunction,
            &[
                "t : ℕ\nt = let f x = suc x in f zero\n",
                "t : ℕ\nt = let f (x : ℕ) : ℕ = suc x in f zero\n",
            ],
            "t : ℕ\nt = let f : ℕ → ℕ = λ x. suc x in f zero\n",
        ),
        (
            Slip::CallAsACap,
            &["t : ℕ\nt = hcom 0 1 suc zero [ ]\n"],
            "t : ℕ\nt = hcom 0 1 (suc zero) [ ]\n",
        ),
        (
            Slip::BracesAfterALambda,
            &[
                "t : ℕ → ℕ\nt = λ { zero → zero ; (suc n) → n }\n",
                "t : ℕ → ℕ\nt = λ { zero ↦ zero | suc n ↦ n }\n",
                "t : ℕ → ℕ\nt = λ where\n  zero → zero\n  (suc n) → n\n",
                "t : ⊥ → ℕ\nt = λ { }\n",
                "t : {x y : ℕ} → ℕ\nt = λ {x y}. x\n",
                "t : {x : ℕ} → ℕ\nt = λ {x : ℕ}. x\n",
            ],
            "t : ℕ → ℕ\nt = elim [ zero ↦ zero | suc n ↦ n ]\n\nu : {x y : ℕ} → x ≡ y → ℕ\nu = λ {x} {y} p. x\n",
        ),
        (
            Slip::InstanceBracketsAfterALambda,
            &[
                "t : ⦃x y : ℕ⦄ → ℕ\nt = λ ⦃x y⦄. x\n",
                "t : ⦃x : ℕ⦄ → ℕ\nt = λ ⦃x : ℕ⦄. x\n",
                "t : ℕ → ⦃x : ℕ⦄ → ℕ\nt = λ n ⦃x : ℕ⦄. x\n",
            ],
            "t : ⦃x y : ℕ⦄ → ℕ\nt = λ ⦃x⦄ ⦃y⦄. x\n",
        ),
        (
            Slip::InstanceOfAnotherForm,
            &[
                "instance\n  t : Pair ℕ ℕ\n  t = record { fst = zero; snd = zero }\n",
                "instance t : Pair ℕ ℕ where\n  fst = zero\n  snd = zero\n",
                "record R : Type 0 where\n  instance f : ℕ\n",
            ],
            "instance t : Pair ℕ ℕ\nt = record { fst = zero; snd = zero }\n",
        ),
        (
            Slip::UnnamedInInstanceBrackets,
            &[
                "t : ⦃Pair ℕ ℕ⦄ → ℕ\nt = zero\n",
                "t : ⦃x : ℕ⦄ → ℕ\nt = zero\n\nu : ℕ\nu = t ⦃suc zero⦄\n",
            ],
            "t : ⦃x : Pair ℕ ℕ⦄ → ℕ\nt = zero\n",
        ),
        (
            Slip::TwoBraces,
            &[
                "t : {A : Type 0} {{x : A}} → ℕ\nt = zero\n",
                "t : {{x : ℕ}} → ℕ\nt = zero\n",
                "t : ⦃x : ℕ⦄ → ℕ\nt {{x}} = x\n",
                "t : ⦃x : ℕ⦄ → ℕ\nt = λ {{x}}. x\n",
                "t : ⦃x : ℕ⦄ → ℕ\nt = zero\n\nu : ℕ\nu = t {{x = zero}}\n",
                "mod _ {{x : ℕ}} where\n  t : ℕ\n  t = x\n",
            ],
            "t : ⦃x : ℕ⦄ → ℕ\nt ⦃x⦄ = x\n\nu : ℕ\nu = t ⦃x = zero⦄\n",
        ),
        (
            Slip::LeadingBar,
            &[
                "t : ℕ → ℕ\n| zero = zero\n| suc n = n\n",
                "t : ℕ → ℕ\n  | zero = zero\n  | suc n = n\n",
                "data T : Type 0 where\n  | a : T\n  | b : T\n",
            ],
            "t : ℕ → ℕ\nt zero = zero\nt (suc n) = n\n\ndata T : Type 0 where\n  c : ℕ → T\n",
        ),
        (
            Slip::DataWithNoType,
            &[
                "data T = A | B\n",
                "data T : Type 0 = A | B\n",
                "data T where\n  a : T\n",
            ],
            "data T : Type 0 where\n  c : ℕ → T\n",
        ),
        (
            Slip::CommaInARecord,
            &[
                "q : Pair ℕ ℕ\nq = record { fst = zero, snd = zero }\n",
                "q : Type 0\nq = record { f : ℕ, g : ℕ }\n",
                "q : Pair ℕ ℕ\nq = record {\n  fst = zero\n  snd = zero }\n",
            ],
            "q : Pair ℕ ℕ\nq = record { fst = zero; snd = zero }\n\nr : Type 0\nr = record { f : ℕ; g : ℕ }\n",
        ),
        (
            Slip::Copattern,
            &[
                "q : Pair ℕ ℕ\nq .fst = zero\nq .snd = zero\n",
                "data Is : ℕ → Type 0 where\n  is : (n : ℕ) → Is n\n\nt : (n : ℕ) → Is n → ℕ\nt .m (is m) = m\n",
            ],
            "q : Pair ℕ ℕ\nq = record { fst = zero; snd = zero }\n\ndata Is : ℕ → Type 0 where\n  is : (n : ℕ) → Is n\n\nt : (n : ℕ) → Is n → ℕ\nt _ (is m) = m\n",
        ),
        (
            Slip::ColonSetTight,
            &[
                "q : Type 0\nq = record { f: ℕ }\n",
                "q : Type 0\nq = record { 0: ℕ, 1: ℕ }\n",
                "q: ℕ\nq = zero\n",
                "q : ℕ\nq = let x: ℕ = zero in x\n",
                "q : {n: ℕ} → ℕ\nq = zero\n",
                "q : ℕ → ℕ\nq = λ (x: ℕ). x\n",
                "data D : Type 0 where\n  d: D\n",
                "record R : Type 0 where\n  f: ℕ\n",
            ],
            "q : Type 0\nq = record { f : ℕ }\n",
        ),
        (
            Slip::FunctionTypeInTheMiddle,
            &["⌜◌⌝ : Type 0 → Type 0\n⌜ A ⌝ = A\n\nt : Type 0\nt = ⌜ (n : ℕ) → ℕ ⌝\n"],
            "⌜◌⌝ : Type 0 → Type 0\n⌜ A ⌝ = A\n\nt : Type 0\nt = ⌜ ((n : ℕ) → ℕ) ⌝\n",
        ),
        (
            Slip::Section,
            &["t : ℕ → ℕ\nt = (zero +)\n", "t : ℕ → ℕ\nt = (+ zero)\n"],
            "t : ℕ → ℕ\nt = (zero +◌)\n\nu : ℕ → ℕ\nu = (◌+ zero)\n",
        ),
        (
            Slip::CallAfterElim,
            &[
                "t : (ℕ → ℕ) → ℕ\nt f = elim f zero [ zero ↦ zero | suc n ↦ n ]\n",
                "t : (ℕ → ℕ) → ℕ\nt f = elim f (suc zero) as (λ x. ℕ) [ zero ↦ zero | suc n ↦ n ]\n",
            ],
            "t : (ℕ → ℕ) → ℕ\nt f = elim (f zero) [ zero ↦ zero | suc n ↦ n ]\n",
        ),
        (
            Slip::UnnamedInBraces,
            &[
                "t : {n : ℕ} → n ≡ n → ℕ\nt {zero} p = zero\nt {suc k} p = k\n",
                "t : {m n : ℕ} → m ≡ n → ℕ\nt {m n} p = m\n",
            ],
            "t : {m n : ℕ} → m ≡ n → ℕ\nt {m} {n = zero} p = m\nt {n = suc k} p = k\n",
        ),
        (
            Slip::PastedMark,
            &["q : Pair ℕ ℕ\nq = record { fst = zero; ‹private a.Pair.snd› = zero }\n"],
            "q : Pair ℕ ℕ\nq = record { fst = zero; snd = zero }\n",
        ),
        (
            Slip::AsInARecordsValue,
            &[
                "t : Pair ℕ ℕ\nt = record { fst as a = zero; snd = zero }\n",
                "t : Pair ℕ ℕ\nt = record { fst = zero; snd as b = zero }\n",
            ],
            "t : Pair ℕ ℕ\nt = record { fst = zero; snd = zero }\n",
        ),
        (
            Slip::BareNumber,
            &[
                "3 : ℕ\n3 = zero\n",
                "t : (0 : ℕ) → ℕ\nt n = n\n",
                "T : Type 0\nT = (0 : (ℕ)) × ℕ\n",
                "t : ℕ\nt = coe 0 1 (0. ℕ) zero\n",
                "t : {0 : ℕ} → ℕ\nt = zero\n",
                "t : ℕ\nt = suc {0 = zero} zero\n",
                "t : ℕ → ℕ\nt = λ 0. zero\n",
                "t : ℕ\nt = let 0 = zero in zero\n",
                "data D : Type 0 where\n  3 : D\n",
                "record R : Type 0 where\n  x as 0 : ℕ\n",
            ],
            "«3» : («0» : ℕ) → ℕ\n«3» = λ «0». let «1» = «0» in «1»\n",
        ),
        (
            Slip::DottedLabelInALiteral,
            &[
                "t : record { p : record { x : ℕ } }\nt = record { p.x = zero }\n",
                "t : record { p : record { x : ℕ } } → ℕ\nt record { p.x = n } = n\n",
            ],
            "t : record { p : record { x : ℕ } }\nt = record { p = record { x = zero } }\n",
        ),
        (
            Slip::EmptyParenthesesAfterAName,
            &[
                "t : ℕ → ℕ\nt s = s.len()\n",
                "t : ℕ → ℕ\nt s = suc (s).len()\n",
                "t : ℕ\nt = zero()\n",
            ],
            "record S : Type 0 where\n  len : ℕ\n\nt : S → ℕ\nt s = suc s.len\n",
        ),
        (
            Slip::OrPattern,
            &[
                "t : ℕ → ℕ\nt n = elim n [ zero | suc zero ↦ zero | suc (suc k) ↦ k ]\n",
                "t : ℕ → ℕ\nt (zero | suc zero) = zero\nt (suc (suc k)) = k\n",
            ],
            "t : ℕ → ℕ\nt n = elim n [ suc (suc k) ↦ k | _ ↦ zero ]\n",
        ),
        (
            Slip::AsPattern,
            &[
                "t : ℕ → ℕ\nt zero = zero\nt n@(suc m) = n\n",
                "t : ℕ → ℕ\nt n@zero = n\nt (suc m) = m\n",
                "t : ℕ → ℕ\nt zero = zero\nt n @ (suc m) = n\n",
                "t : ℕ → ℕ\nt zero = zero\nt (suc n@(suc m)) = n\nt (suc zero) = zero\n",
                "t : ℕ → ℕ\nt = elim [ zero ↦ zero | n@(suc m) ↦ n ]\n",
                "infixl 7 ◌*◌\n◌*◌ : ℕ → ℕ → ℕ\nk * zero = k\nk * n@(suc m) = n\n",
                "t : ℕ × ℕ → ℕ\nt (k , zero) = k\nt (k , n@(suc m)) = n\n",
            ],
            "t : ℕ → ℕ\nt zero = zero\nt (suc m) = let n = suc m in n\n",
        ),
    ];
    assert_eq!(slips.len(), SLIPS.len());
    for (slip, made, right) in slips {
        for text in *made {
            let said = said(&format!("{plus}{text}"));
            assert!(said.contains(of_a_slip(*slip)), "{text}{said}");
            assert_eq!(said.matches("(note:").count(), 1, "{text}{said}");
        }
        let c = check("", &format!("{plus}{right}"));
        let fine = c.stopped.is_none()
            && (c.decls.iter()).all(|d| d.errors.is_empty() && d.obligations.is_empty());
        assert!(fine, "{right}{:?}", c.stopped);
    }
}

/// A hint is added to a refusal and to nothing else, and only where the spelling may be what went wrong. A file that declares such a
/// spelling as a name of its own is admitted, and a syntax error further on in that declaration is told nothing of it. Nor is it told
/// of a word that only stands before it, left of the last `=`: a clause's variable, a record's field. No refusal has two hints of the
/// table, and one that says what to write says it once.
#[test]
fn a_hint_stands_only_where_it_has_something_to_say() {
    let c = check(
        "",
        "abbrev Set : Type 1\nSet = Type 0\n\nend : Set\nend = ℕ\n\nf : (fst : ℕ) → ℕ\nf fst = fst\n\ninfix 4 ◌<-◌\n◌<-◌ : ℕ → ℕ → ℕ\na <- b = a\n\nt : ℕ\nt = do\n  zero <- zero\n",
    );
    assert!(c.stopped.is_none() && c.decls.iter().all(|d| d.errors.is_empty()));
    for text in [
        "f : ℕ → ℕ → ℕ\nf fst end = ( fst\n",
        "f : ℕ → ℕ → ℕ\nf fst end\n",
        "f : ℕ\nf = let x be zero in x\n",
        "f : ℕ\nf = let mut x = zero in x\n",
        "f : ℕ\nf = hcom 0 1 zero [[ ]\n",
        "f : ℕ → ℕ\nf n = elim n zero ↦ zero\n",
        "f : ℕ → ℕ\nf n = elim n [ zero ↦ (zero | suc k ↦ k ]\n",
        "f : 𝕀 → ℕ\nf i = hcom 0 1 zero [ (i = 0 | i = 1) ↦ k. zero ]\n",
        "f : {A B} → A → ℕ\nf a = zero\n",
        "data () : Type 0 where\n",
        "data arith arith : Type 0 where\n",
        "end : ℕ\nend = suc ( zero\n",
        "lemma : ℕ\nlemma = ( zero\n",
        "Set : ( Type 1\n",
        "record R : Type 0 where\n  end : ( ℕ\n",
        "record Iso : Type 0 where\n  fun : ℕ → ℕ\n  inv : ℕ → ℕ\n\ni : Iso\ni = record { fun = λ x. x; inv = ( λ x. x }\n",
        "f : ℕ → ℕ\nf case = ( case\n",
        "f : ℕ → ℕ\nf have = suc ( have\n",
        "f : ℕ → ℕ → ℕ\nf match n = suc ( match\n",
        "r : Pair ℕ ℕ\nr = record { fst = zero; snd = zero }\n\nopen r use\n",
        "f : ℕ → ℕ\nf = λ x, x\n",
        "f : ℕ → ℕ\nf = λ x. suc ( x\n",
        "◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n\nt : ℕ\nt = do\n  a ← zero\n  b = a\n  a\n",
        "t : (n m : ℕ) (p : n ≡ m) : m ≡ n\nt = ?\n",
        "t : (b : ℕ)\nt = zero\n",
        "T : Type 0\nT = (k : ℕ) (k ≡ k)\n",
        "t : {A : Type 0}\nt = zero\n",
        "t : ℕ → ℕ\nt = elim [ (x : ℕ) ↦ x ]\n",
        "infixl 6 ◌+◌\n◌+◌ : ℕ → ℕ → ℕ\na + b = a\n\nt : ℕ\nt = zero +\n",
        "infixl 6 ◌+◌\n◌+◌ : ℕ → ℕ → ℕ\nzero + = zero\n",
        "P : Type 0\nP = (ℕ ×)\n",
        "g {ν λ'} : (ι : Type ν) → (ι → Type λ') → (ι → ℕ\n",
        "t : (i : 𝕀) → ℕ\nt i = hcom 0 1 zero [ i = 0 ↦ j. zero ]\n  | i = 1 ↦ j. zero ]\n",
        "record R where\n  x : ℕ\n",
        "t : ℕ\nt = do\n  let y = zero in\n",
        "◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n\nt : ℕ\nt = do\n  a ← zero\n    | a\n",
        "◌+◌ : ℕ → ℕ → ℕ\na + b = a\n◌*◌ : ℕ → ℕ → ℕ\na * b = a\ninfixl 6 ◌+◌, ◌*◌\n",
    ] {
        let said = said(text);
        assert!(!said.is_empty() && !said.contains("(note:"), "{text}{said}");
    }
    let a_sign = said("f : ℕ → ℕ → ℕ\nf fst snd := fst\n");
    assert!(
        a_sign.contains(way(":=").expect("in the table")),
        "{a_sign}"
    );
    let near = said("arith2 : ℕ\narith2 = zero\n\nt : ℕ\nt = arith\n");
    assert!(
        near.contains("did you mean `arith2`?") && near.contains("Prim.Native.Nat.Arith"),
        "{near}"
    );
    let one_note = said("P : Type 0\nP = ∃ n , ℕ\n");
    assert_eq!(one_note.matches("(note:").count(), 1, "{one_note}");
    // (the first case of an `elim` set tight has its own note, and none of a tactic's list)
    let tight = said("f : ℕ → ℕ\nf n = elim n [zero ↦ zero | suc m ↦ m ]\n");
    assert!(
        !tight.is_empty() && !tight.contains(way("[x]").expect("in the table")),
        "{tight}"
    );
}

/// A spelling of the table that the file binds or declares somewhere is the file's own name. Where it is not in scope it is refused as
/// any other name is, and one that is declared further down is told so. A record's field does not count.
#[test]
fn a_name_of_the_files_own_gets_no_hint() {
    for (text, name) in [
        // (a lemma that a program cut out of the proof whose `λ` binds the variable)
        ("g5 : ℕ\ng5 = suc i0\n\ng2 : ℕ → ℕ\ng2 = λ i0. i0\n", "i0"),
        ("g2 : (i0 : ℕ) → ℕ\ng2 n = n\n\ng5 : ℕ\ng5 = i0\n", "i0"),
        (
            "g2 : ℕ → ℕ\ng2 (suc i1) = i1\ng2 zero = zero\n\ng5 : ℕ\ng5 = i1\n",
            "i1",
        ),
        (
            "g2 : ℕ → ℕ\ng2 n = let the = n in the\n\ng5 : ℕ\ng5 = the\n",
            "the",
        ),
        (
            "g2 : ℕ → ℕ\ng2 = elim [ zero ↦ zero | suc end ↦ end ]\n\ng5 : ℕ\ng5 = end\n",
            "end",
        ),
        (
            "g2 : Type 0\ng2 = (case : ℕ) × (case ≡ case)\n\ng5 : ℕ\ng5 = case\n",
            "case",
        ),
        (
            "mod _ (import : ℕ) where\n  g2 : ℕ\n  g2 = import\n\ng5 : ℕ\ng5 = import\n",
            "import",
        ),
        (
            "g5 : ℕ\ng5 = exact\n\ndata T : Type 0 where\n  exact : T\n",
            "exact",
        ),
        (
            "g5 : ℕ → Type 0\ng5 n = n > n\n\nmod _ (◌>◌ : ℕ → ℕ → Type 0) where\n  g2 : Type 0\n  g2 = ℕ\n",
            ">",
        ),
        (
            "g5 : ℕ\ng5 = zero by zero\n\n◌by◌ : ℕ → ℕ → ℕ\n◌by◌ a b = a\n",
            "by",
        ),
        (
            "g2 : (i : 𝕀) → ℕ [ ∀ i1. i = 0 ∨ i1 = 0 ↦ zero ]\ng2 i = zero\n\ng5 : ℕ\ng5 = i1\n",
            "i1",
        ),
        (
            "g5 : ℕ\ng5 = by\n\ne : zero ≡ zero\ne = λ _. zero\n\nruleset by = e\n",
            "by",
        ),
        (
            "mod _ (r : Pair ℕ ℕ) where\n  open r use fst as end\n  g2 : ℕ\n  g2 = end\n\ng5 : ℕ\ng5 = end\n",
            "end",
        ),
    ] {
        assert!(way(name).is_some(), "`{name}` is not in the table");
        assert_eq!(said(text), format!("`{name}` is not in scope"), "{text}");
    }
    let below = said("t : Type 1\nt = Set\n\nabbrev Set : Type 1\nSet = Type 0\n");
    assert!(
        below.contains("the file declares it further down"),
        "{below}"
    );
    let dotted = said("g2 : ℕ → ℕ\ng2 = λ fun. fun\n\ng5 : ℕ\ng5 = fun.x\n");
    assert!(
        !dotted.contains(way("fun").expect("in the table")),
        "{dotted}"
    );
    for (text, spelling) in [
        ("f : Pair ℕ ℕ → ℕ\nf p = fst p\n", "fst"),
        // (`the_rest` is no operator's name)
        ("f : (the_rest : ℕ) → ℕ\nf r = the r\n", "the"),
    ] {
        let (said, way) = (said(text), way(spelling).expect(spelling));
        assert!(said.contains(way), "{text}{said}");
    }
}

/// A name that a library may declare keeps the plain refusal as its data, so that a front end can still advise an import.
#[test]
fn a_librarys_name_is_told_as_a_guess() {
    use crate::matter::Matter;
    use crate::matter::scope::{Finding, Guess, Unbound};
    let c = check("", "t : ℕ → ℕ\nt n = if n then n else n\n");
    let refusal = c
        .decls
        .iter()
        .flat_map(|d| &d.errors)
        .next()
        .expect("refused");
    let Some(Matter::Scope(found)) = refusal.message.matter() else {
        panic!("{refusal:?}")
    };
    assert!(matches!(&**found, Finding::NotInScope { what }
        if matches!((&what.why, &what.guess), (Unbound::NothingMoreIsKnown, Some(Guess::NamedSoElsewhere)))));
    for (own, name) in [
        ("f : ℕ → ℕ\nf id = id\n\nt : ℕ\nt = id\n", "id"),
        ("record R : Type 0 where\n  id : ℕ\n\nt : ℕ\nt = id\n", "id"),
        ("trans' : ℕ\ntrans' = zero\n\nt : ℕ\nt = trans\n", "trans"),
    ] {
        let (said, way) = (said(own), way_of_a_name(name).expect(name));
        assert!(!said.contains(way), "{said}");
    }
}

/// A sign in front of a name is offered as the operator in scope only where the text would then read.
#[test]
fn a_sign_is_set_apart_only_where_it_has_its_operands() {
    let infix = "infixl 6 ◌-◌\n◌-◌ : ℕ → ℕ → ℕ\na - b = a\n\n";
    let prefix = "infix 8 -◌\n-◌ : ℕ → ℕ\n- a = a\n\n";
    let bars = &format!("{infix}∣◌∣ : ℕ → ℕ\n∣ a ∣ = a\n\n");
    for (ops, term, offered) in [
        (infix, "x -3", true),
        (infix, "(suc x) -x", true),
        (prefix, "-3", true),
        (bars, "∣ x ∣ -3", true),
        (infix, "-x", false),
        (infix, "x - -3", false),
        (infix, "suc (-x)", false),
    ] {
        let said = said(&format!("{ops}t : ℕ → ℕ\nt x = {term}\n"));
        assert_eq!(said.contains("write `- "), offered, "{term}: {said}");
    }
}

/// A pattern variable that is spelled `rewrite` or `::` is noted beside a refusal, and only there.
#[test]
fn a_foreign_word_among_the_patterns_is_noted() {
    let notes = |text: &str| {
        let c = check("", text);
        let all = c.decls.iter().flat_map(|d| &d.notes);
        all.map(|note| format!("{note:?}")).collect::<String>()
    };
    for (text, spelling) in [
        ("f : ℕ → ℕ\nf n rewrite n = n\n", "rewrite"),
        ("f : ℕ → ℕ\nf n rewrite e = n\n", "rewrite"),
        ("f : ℕ → ℕ\nf (x :: xs) = x\n", "::"),
    ] {
        let (notes, way) = (notes(text), way(spelling).expect(spelling));
        assert!(notes.contains(way), "{text}{notes}");
    }
    assert_eq!(notes("f : ℕ → ℕ\nf rewrite = rewrite\n"), "");
}

/// A term that is read alone, as a front end hands one over, begins no declaration. So a syntax error further on does not take its first
/// word for a declaration's: it may be a parameter's name. An error at a spelling of the table still has its hint.
#[test]
fn the_first_word_of_a_term_read_alone_is_a_name() {
    let refusal = |src: &str| {
        let (start, end) = (0, src.len() as u32);
        crate::fmt::format_term(
            src,
            crate::span::Span { start, end },
            &[],
            &crate::plugin::Plugins::default(),
            crate::fmt::Place {
                column: 0,
                indent: 0,
            },
            antt_terms::StackBudget::UNLIMITED,
        )
        .expect_err(src)
        .message
        .to_string()
    };
    for src in ["import ≡ ( zero", "end x )", "variable , x"] {
        assert!(!refusal(src).contains("(note:"), "{src}: {}", refusal(src));
    }
    let at_one = refusal("let x := y in x");
    assert!(
        at_one.contains(way(":=").expect("in the table")),
        "{at_one}"
    );
}
