-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- What std.M was landed for, in miniature: a formula of a separation logic that holds itself below a borrow, as a recursive Rust type behind a
-- `&mut` needs. A small Fml with two held slots, as ν H. μ F. G(F, H): FmlG is an ordinary data type with a parameter, and Held is ONE M-type, whose
-- shapes are formulas with holes. Then a knot for `c : X → FmlG (X ⊎ Held)`, and `enum ListM<'a> { Nil, Cons(u64, &'a mut ListM<'a>) }`.
-- By the sealed interface alone.
from std.Nat use ℕ, suc
from std.Path use ◌≡◌, refl, ap, ap₂, fun_ext, ◌∙◌
from std.Logic use ◌⊎◌, inl, inr
from std.M use F, M, hold, out, out-hold, corec, out-corec, corec-hold, apo, apo_k, out-apo

pub data FmlG (H : Type 1) : Type 1 where
  ftrue : FmlG H
  fpt : ℕ → ℕ → FmlG H
  fsep : FmlG H → FmlG H → FmlG H
  fex : (A : Type 0) → (A → FmlG H) → FmlG H
  fbor : ℕ → H → FmlG H
  ffrac : ℕ → (ℕ → H) → FmlG H

abbrev pub Sh : Type 1
Sh = FmlG (Unit {1})

abbrev pub Pos : Sh → Type 0
Pos ftrue = ⊥
Pos (fpt a b) = ⊥
Pos (fsep P Q) = Pos P ⊎ Pos Q
Pos (fex A Φ) = (a : A) × Pos (Φ a)
Pos (fbor κ u) = Unit {0}
Pos (ffrac κ u) = ℕ

abbrev pub shape : {H : Type 1} → FmlG H → Sh
shape ftrue = ftrue
shape (fpt a b) = fpt a b
shape (fsep P Q) = fsep (shape P) (shape Q)
shape (fex A Φ) = fex A (λ a. shape (Φ a))
shape (fbor κ h) = fbor κ tt
shape (ffrac κ Φ) = ffrac κ (λ _. tt)

abbrev pub get : {H : Type 1} (P : FmlG H) → Pos (shape P) → H
get ftrue e = absurd e
get (fpt a b) e = absurd e
get (fsep P Q) (inl p) = get P p
get (fsep P Q) (inr q) = get Q q
get (fex A Φ) w = get (Φ w.0) w.1
get (fbor κ h) u = h
get (ffrac κ Φ) q = Φ q

abbrev pub fill : {H : Type 1} (s : Sh) → (Pos s → H) → FmlG H
fill ftrue g = ftrue
fill (fpt a b) g = fpt a b
fill (fsep P Q) g = fsep (fill P (λ p. g (inl p))) (fill Q (λ q. g (inr q)))
fill (fex A Φ) g = fex A (λ a. fill (Φ a) (λ p. g (a, p)))
fill (fbor κ u) g = fbor κ (g tt)
fill (ffrac κ u) g = ffrac κ g

abbrev pub Held : Type 1
Held = M Sh Pos

abbrev pub Fml : Type 1
Fml = FmlG Held

abbrev pub unroll : Held → Fml
unroll h = fill (out Sh Pos h).0 (out Sh Pos h).1

abbrev pub roll : Fml → Held
roll P = hold Sh Pos (shape P, get P)

-- the knot: B p = ∃ q. (p ↦ q) ∗ &0 (B q), from a coalgebra on ℕ (Type 0)
abbrev pub cB : ℕ → F Sh Pos ℕ
cB p = (fex ℕ (λ q. fsep (fpt p q) (fbor 0 tt)), λ w. w.0)

abbrev pub BH : ℕ → Held
BH p = corec Sh Pos cB p

-- the shape of what is held, by the β path (over the construction itself it is `refl`; the finite approximations cannot be stated here at all)
pub B-shape : (p : ℕ) → (out Sh Pos (BH p)).0 ≡ fex ℕ (λ q. fsep (fpt p q) (fbor 0 tt))
B-shape p = ap (λ (t : F Sh Pos Held). t.0) (out-corec Sh Pos cB p)

-- the unfolding, by the β path; its right-hand side is reached by computation
pub B-unroll : (p : ℕ) → unroll (BH p) ≡ fex ℕ (λ q. fsep (fpt p q) (fbor 0 (BH q)))
B-unroll p = ap (λ (t : F Sh Pos Held). fill t.0 t.1) (out-corec Sh Pos cB p)

-- the meaning never enters a held child
mod _ (SP : Type 2) (strue : SP) (spt : ℕ → ℕ → SP) (ssep : SP → SP → SP) (sex : (A : Type 0) → (A → SP) → SP) (bor : ℕ → Held → SP) (frac : ℕ → (ℕ → Held) → SP) where
  abbrev pub sem : Fml → SP
  sem ftrue = strue
  sem (fpt a b) = spt a b
  sem (fsep P Q) = ssep (sem P) (sem Q)
  sem (fex A Φ) = sex A (λ a. sem (Φ a))
  sem (fbor κ h) = bor κ h
  sem (ffrac κ Φ) = frac κ Φ

  -- what the world reads of a cell that holds BH p
  pub B-read : (p : ℕ) → sem (unroll (BH p)) ≡ sex ℕ (λ q. ssep (spt p q) (bor 0 (BH q)))
  B-read p = ap sem (B-unroll p)

  -- an ordinary formula goes in, and a rule's own held formula
  pub nest : ℕ → Fml → Fml
  nest κ P = fbor κ (roll P)

  pub nest-reads : (κ : ℕ) (P : Fml) → sem (nest κ P) ≡ bor κ (roll P)
  unfolding nest
  nest-reads κ P = refl

-- THE ROUND TRIP at a variable formula, `open (hold P) = P` in the words of the question that this module answers: a path, and not by computation.
-- Then the unfolding equation of the knot as an equation in Held.
pub fg : {H : Type 1} (P : FmlG H) → fill (shape P) (get P) ≡ P
fg ftrue = refl
fg (fpt a b) = refl
fg (fsep P Q) = ap₂ fsep (fg P) (fg Q)
fg (fex A Φ) = ap (fex A) (fun_ext (λ a. fg (Φ a)))
fg (fbor κ h) = refl
fg (ffrac κ Φ) = refl

pub unroll-roll : (P : Fml) → unroll (roll P) ≡ P
unroll-roll P = ap (λ (t : F Sh Pos Held). fill t.0 t.1) (out-hold Sh Pos (shape P, get P)) ∙ fg P

abbrev pub B : ℕ → Fml
B p = fex ℕ (λ q. fsep (fpt p q) (fbor 0 (BH q)))

kidB : (p q : ℕ) (v : ⊥ ⊎ Unit {0}) → BH q ≡ get (fsep (fpt p q) (fbor 0 (BH q))) v
kidB p q (inl e) = absurd e
kidB p q (inr u) = refl

pub B-eq : (p : ℕ) → BH p ≡ roll (B p)
B-eq p = corec-hold Sh Pos cB p ∙ ap (λ (g : Pos (cB p).0 → Held). hold Sh Pos ((cB p).0, g)) (fun_ext (λ w. kidB p w.0 w.1))

abbrev pub map : {H K : Type 1} → (H → K) → FmlG H → FmlG K
map f ftrue = ftrue
map f (fpt a b) = fpt a b
map f (fsep P Q) = fsep (map f P) (map f Q)
map f (fex A Φ) = fex A (λ a. map f (Φ a))
map f (fbor κ h) = fbor κ (f h)
map f (ffrac κ Φ) = ffrac κ (λ q. f (Φ q))

pub fill-map : {H K : Type 1} (f : H → K) (P : FmlG H) → fill (shape P) (λ p. f (get P p)) ≡ map f P
fill-map f ftrue = refl
fill-map f (fpt a b) = refl
fill-map f (fsep P Q) = ap₂ fsep (fill-map f P) (fill-map f Q)
fill-map f (fex A Φ) = ap (fex A) (fun_ext (λ a. fill-map f (Φ a)))
fill-map f (fbor κ h) = refl
fill-map f (ffrac κ Φ) = refl

mod _ {X : Type 0} (c : X → FmlG (X ⊎ Held)) where
  abbrev pub cc : X → F Sh Pos (X ⊎ Held)
  cc x = (shape (c x), get (c x))

  abbrev pub knot : X → Held
  knot x = apo Sh Pos cc x

  abbrev pub knotK : X ⊎ Held → Held
  knotK z = apo_k Sh Pos cc z

  pub unroll-knot : (x : X) → unroll (knot x) ≡ map knotK (c x)
  unroll-knot x = ap (λ (t : F Sh Pos Held). fill t.0 t.1) (out-apo Sh Pos cc x) ∙ fill-map knotK (c x)

-- a knot that also holds a formula that was there before: D h p = ∃ q. &1 h ∗ &0 (D h q)
abbrev pub cD : Held → ℕ → FmlG (ℕ ⊎ Held)
cD h p = fex ℕ (λ q. fsep (fbor 1 (inr h)) (fbor 0 (inl q)))

pub D-unroll : (h : Held) (p : ℕ) → unroll (knot (cD h) p) ≡ fex ℕ (λ q. fsep (fbor 1 h) (fbor 0 (knot (cD h) q)))
D-unroll h p = unroll-knot (cD h) p

-- ListM in miniature: enum ListM<'a> { Nil, Cons(u64, &'a mut ListM<'a>) }. fpt g v stands for the atoms obs g v and cur g v.
pub data ListD : Type 0 where
  Nil : ListD
  Cons : ℕ → ℕ → ℕ → ListD → ListD

abbrev pub code : ListD → ℕ
code Nil = 0
code (Cons n p g t) = suc (code t)

abbrev pub ownX : ListD → FmlG ((ℕ × ℕ) ⊎ Held)
ownX Nil = ftrue
ownX (Cons n p g t) = fsep (fpt g (code t)) (fbor 0 (inl (p, g)))

abbrev pub cL : ℕ × ℕ → FmlG ((ℕ × ℕ) ⊎ Held)
cL s = fex ListD (λ y. fsep (ownX y) (fpt s.1 (code y)))

abbrev pub Body : ℕ × ℕ → Held
Body s = knot cL s

abbrev pub own : ListD → Fml
own Nil = ftrue
own (Cons n p g t) = fsep (fpt g (code t)) (fbor 0 (Body (p, g)))

own-map : (y : ListD) → map (knotK cL) (ownX y) ≡ own y
own-map Nil = refl
own-map (Cons n p g t) = refl

-- the borrow's body holds every list, and each Cons in it holds the same borrow again
pub Body-unroll : (s : ℕ × ℕ) → unroll (Body s) ≡ fex ListD (λ y. fsep (own y) (fpt s.1 (code y)))
Body-unroll s = unroll-knot cL s ∙ ap (fex ListD) (fun_ext (λ y. ap (λ (Z : Fml). fsep Z (fpt s.1 (code y))) (own-map y)))
