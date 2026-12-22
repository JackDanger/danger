// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `simp L t` and `simp L at h` (spec §4.13), end to end.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{CheckOptions, Checked, Status, check_file, check_file_with};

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

const PROGRAMS: &str = r#"data ℕ : Type 0 where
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

-- one lemma, one place
abbrev s1 : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
s1 f k = simp +-zero refl

-- two differing instances in one round
abbrev s2 : (f : ℕ → ℕ → ℕ) (a b : ℕ) → f (a + zero) (b + zero) ≡ f a b
s2 f a b = simp +-zero refl

-- two lemmas, several rounds, whatever the order listed
abbrev s3 : (f : ℕ → ℕ) (k n : ℕ) → f (k + suc (n + zero)) ≡ f (suc (k + n))
s3 f k n = simp (+-suc, +-zero) refl

abbrev s4 : (f : ℕ → ℕ) (k : ℕ) → f (k + suc (suc (suc zero))) ≡ f (suc (suc (suc k)))
s4 f k = simp (+-zero, +-suc) refl

-- under a binder: the instance names the bound variable
abbrev s5 : (F : (ℕ → ℕ) → ℕ) → F (λ n. n + zero) ≡ F (λ n. n)
s5 F = simp +-zero refl

abbrev s6 : (P : (ℕ → ℕ) → Type 0) → P (λ n. n) → P (λ n. n + zero)
s6 P h = simp +-zero h

abbrev s7 : (Q : ℕ → Type 0) → ((n : ℕ) → Q n) → (n : ℕ) → Q (n + zero)
s7 Q h = simp +-zero h

-- a hypothesis
abbrev s8 : (P : ℕ → Type 0) (k : ℕ) → P (k + suc zero) → P (suc k)
s8 P k h = simp (+-zero, +-suc) at h

-- the other way
abbrev s9 : (f : ℕ → ℕ) (k n : ℕ) → f (suc (k + n)) ≡ f (k + suc n)
s9 f k n = simp (← +-suc) refl

-- a local equation
abbrev s10 : (f : ℕ → ℕ) (a b : ℕ) → a ≡ b → f a ≡ f b
s10 f a b e = simp e refl

abbrev s11 : (g : ℕ → ℕ) (f : ℕ → ℕ) (e : (x : ℕ) → g x ≡ x) (a : ℕ) → f (g (g a)) ≡ f a
s11 g f e a = simp e refl

-- a polymorphic lemma
abbrev id' {ℓ} : {A : Type ℓ} → A → A
id' x = x

abbrev wrap {ℓ} : {A : Type ℓ} → A → A
wrap x = id' x

data Box {ℓ} (A : Type ℓ) : Type ℓ where
  box : A → Box A

abbrev unbox {ℓ} : {A : Type ℓ} → Box A → A
unbox (box a) = a

abbrev rebox {ℓ} : {A : Type ℓ} (b : Box A) → box (unbox b) ≡ b
rebox (box a) = refl

abbrev s12 : (f : Box ℕ → ℕ) (b : Box ℕ) → f (box (unbox b)) ≡ f b
s12 f b = simp rebox refl

-- a law record
record IsComm (A : Type 0) (op : A → A → A) : Type 0 where
  unit : A
  unit-l : (a : A) → op unit a ≡ a

abbrev op-unit : (A : Type 0) (op : A → A → A) (L : IsComm A op) (a : A) → op L.unit a ≡ a
op-unit A op L a = L.unit-l a

abbrev s13 : (A : Type 0) (op : A → A → A) (L : IsComm A op) (f : A → A) (x : A) → f (op L.unit (op L.unit x)) ≡ f x
s13 A op L f x = simp (op-unit, L) refl

-- a side condition from the list
abbrev cond : (n : ℕ) → n ≡ zero → n + n ≡ zero
cond n h = rw h refl

abbrev s14 : (f g : ℕ → ℕ) (Pos : ℕ → Type 0) (e : (n : ℕ) → Pos n → g n ≡ n) (k : ℕ) → Pos k → f (g k) ≡ f k
s14 f g Pos e k p = simp (e, p) refl

-- nothing applies; and a loop
abbrev +-comm : (m n : ℕ) → m + n ≡ n + m
+-comm zero n = rw +-zero refl
+-comm (suc k) n = rw (+-suc, +-comm k n) refl

abbrev bad1 : (f : ℕ → ℕ) (k : ℕ) → f k ≡ f k
bad1 f k = simp +-zero refl

-- commutativity is applied only where it makes the term smaller, so it ends, and both sides meet
abbrev s15 : (f : ℕ → ℕ) (a b : ℕ) → f (a + b) ≡ f (b + a)
s15 f a b = simp +-comm refl

abbrev +-assoc : (a b c : ℕ) → (a + b) + c ≡ a + (b + c)
+-assoc zero b c = refl
+-assoc (suc a) b c = ap suc (+-assoc a b c)

abbrev +-left-comm : (a b c : ℕ) → a + (b + c) ≡ b + (a + c)
+-left-comm a b c = rw (← +-assoc, +-comm a b, +-assoc) refl

abbrev s16 : (f : ℕ → ℕ) (a b c : ℕ) → f ((c + a) + b) ≡ f (b + (a + c))
s16 f a b c = simp (+-assoc, +-comm, +-left-comm) refl

-- a side condition that holds by computation, and one that simp proves by the same rules
abbrev s17 : (f g : ℕ → ℕ) (e : (n : ℕ) → zero + n ≡ n → g n ≡ n) (k : ℕ) → f (g k) ≡ f k
s17 f g e k = simp e refl

abbrev s18 : (f g : ℕ → ℕ) (e : (n : ℕ) → n + zero ≡ n → g n ≡ n) (k : ℕ) → f (g k) ≡ f k
s18 f g e k = simp (e, +-zero) refl

-- an equation that unfolds a definition is applied once, and not again to what it has left
abbrev dbl : ℕ → ℕ
dbl n = n + n

abbrev dbl-def : (n : ℕ) → dbl n ≡ n + n
dbl-def n = refl

abbrev s19 : (P : ℕ → Type 0) (k : ℕ) → P (k + k) → P (dbl k)
s19 P k h = simp dbl-def h

abbrev bad2 : (f : ℕ → ℕ) (k : ℕ) → f k ≡ f (k + zero)
bad2 f k = simp (← +-zero) refl

-- `v`'s type depends on the first `n + zero`, so that place is left alone, and the other is rewritten
abbrev s20 : (W : ℕ → Type 0) (P : (m : ℕ) → W m → ℕ → Type 0) (n : ℕ) (v : W (n + zero)) → P (n + zero) v n → P (n + zero) v (n + zero)
s20 W P n v h = simp +-zero h

-- two places that depend on one another are rewritten together
abbrev s21 : (W : ℕ → Type 0) (g : (m : ℕ) → W m) (Q : (m : ℕ) → W m → Type 0) (n : ℕ) → Q n (g n) → Q (n + zero) (g (n + zero))
s21 W g Q n h = simp +-zero h

-- five summands are sorted, in many rounds
abbrev s22 : (f : ℕ → ℕ) (a b c d e : ℕ) → f ((((e + d) + c) + b) + a) ≡ f (a + (b + (c + (d + e))))
s22 f a b c d e = simp (+-assoc, +-comm, +-left-comm) refl

-- a law lemma at its own level: the listed record shows the level
record IsUnit {ℓ} (A : Type ℓ) (op : A → A → A) : Type ℓ where
  unit : A
  unit-l : (a : A) → op unit a ≡ a

abbrev op-unit' {ℓ} : (A : Type ℓ) (op : A → A → A) (L : IsUnit A op) (a : A) → op L.unit a ≡ a
op-unit' A op L a = L.unit-l a

abbrev s23 : (A : Type 0) (op : A → A → A) (L : IsUnit A op) (f : A → A) (x : A) → f (op L.unit x) ≡ f x
s23 A op L f x = simp (op-unit', L) refl

-- a `where`-bound function is named in the list as in `rw`'s
abbrev s24 : (f : ℕ → ℕ) (k : ℕ) → ℕ
s24 f k = let h : f (go k) ≡ f k = simp (+-zero, go) refl in zero
  where
    go : ℕ → ℕ
    go n = n + zero

-- a place that is left alone does not keep the position around it from being rewritten, whatever the order listed
abbrev s25 : (W : ℕ → Type 0) (h : (m : ℕ) → W m → ℕ) (hz : (m : ℕ) (w : W m) → h m w ≡ zero) (n : ℕ) (v : W (n + zero)) → h (n + zero) v ≡ zero
s25 W h hz n v = simp (+-zero, hz) refl

abbrev s26 : (W : ℕ → Type 0) (h : (m : ℕ) → W m → ℕ) (hz : (m : ℕ) (w : W m) → h m w ≡ zero) (n : ℕ) (v : W (n + zero)) → h (n + zero) v ≡ zero
s26 W h hz n v = simp (hz, +-zero) refl

-- two places that go together, beside one that must be left alone
abbrev s27 : (W : ℕ → Type 0) (g : (m : ℕ) → W m) (Q : (m : ℕ) → W m → Type 0) (P : (m : ℕ) → W m → Type 0) (n : ℕ) (v : W (n + zero)) → (P (n + zero) v → Q n (g n)) → P (n + zero) v → Q (n + zero) (g (n + zero))
s27 W g Q P n v h = simp +-zero h

-- the order tells fields and constructors apart
record Pair : Type 0 where
  fst : ℕ
  snd : ℕ

abbrev s28 : (f : ℕ → ℕ) (p : Pair) → f (p.fst + p.snd) ≡ f (p.snd + p.fst)
s28 f p = simp +-comm refl

data D : Type 0 where
  d1 : ℕ → D
  d2 : ℕ → D

abbrev s29 : (op : D → D → D) (comm : (x y : D) → op x y ≡ op y x) (f : D → ℕ) (a : ℕ) → f (op (d1 a) (d2 a)) ≡ f (op (d2 a) (d1 a))
s29 op comm f a = simp comm refl

abbrev s30 : (f : ℕ → ℕ) (p : Pair) (c : ℕ) → f ((p.fst + c) + p.snd) ≡ f (p.snd + (c + p.fst))
s30 f p c = simp (+-assoc, +-comm, +-left-comm) refl

-- `+-suc` is applied only on the way to no proof of `e`'s side condition, so it counts as never applied
abbrev s31 : (f g : ℕ → ℕ) (e : (n : ℕ) → n + suc zero ≡ suc zero → g n ≡ n) (k : ℕ) → f (g k) ≡ f (g (k + zero))
s31 f g e k = simp (e, +-suc, +-zero) refl

-- one value that stands at two places, of which one must be left alone: first the first, then the second
abbrev D1 : (W : ℕ → Type 0) (P : (m : ℕ) → W m → ℕ → Type 0) (x : ℕ) → W x → Type 0
D1 W P x v = P x v x

abbrev s32 : (W : ℕ → Type 0) (P : (m : ℕ) → W m → ℕ → Type 0) (n : ℕ) (v : W (n + zero)) → P (n + zero) v n → D1 W P (n + zero) v
s32 W P n v h = simp +-zero h

abbrev D2 : (W : ℕ → Type 0) (Q : ℕ → (m : ℕ) → W m → Type 0) (x : ℕ) → W x → Type 0
D2 W Q x v = Q x x v

abbrev s33 : (W : ℕ → Type 0) (Q : ℕ → (m : ℕ) → W m → Type 0) (n : ℕ) (v : W (n + zero)) → Q n (n + zero) v → D2 W Q (n + zero) v
s33 W Q n v h = simp +-zero h

-- two places whose ways read alike in words (two implicits named `n`) are two places
abbrev pk : (W Q : ℕ → Type 0) (s : ℕ) {n : ℕ} → W n → {n : ℕ} → Q n → Type 0
pk W Q zero v q = W zero
pk W Q (suc s) v q = W zero

abbrev s34 : (W Q : ℕ → Type 0) (g : (m : ℕ) → Q m) (F : Type 0 → Type 0) (s a b : ℕ) (v : W (a + zero)) (h : F (pk W Q s {n = a + zero} v {n = b} (g b))) → F (pk W Q s {n = a + zero} v {n = b + zero} (g (b + zero)))
s34 W Q g F s a b v h = simp +-zero h

-- a path between functions: the λs are the path's ends
abbrev s36 : (k : ℕ) → ◌≡◌ {A = ℕ → ℕ} (λ n. n + zero) (λ n. n)
s36 k = simp +-zero refl

-- the order tells level arguments apart
abbrev cst {ℓ} : ℕ → ℕ
cst zero = zero
cst (suc n) = zero

abbrev s35 : (f : ℕ → ℕ) (a : ℕ) → f (cst {0} a + cst {1} a) ≡ f (cst {1} a + cst {0} a)
s35 f a = simp +-comm refl

-- a hypothesis of function type fills a side condition, though its own type ends in a path
abbrev s37 : (f g : ℕ → ℕ) (e : ((a b : ℕ) → f a ≡ f b → a ≡ b) → (n : ℕ) → g n ≡ n) (hf : (a b : ℕ) → f a ≡ f b → a ≡ b) (k : ℕ) → f (g k) ≡ f k
s37 f g e hf k = simp (e, hf) refl

-- and so does a function whose type ends in no path
abbrev s38 : (f g : ℕ → ℕ) (e : (d : ℕ → ℕ → ℕ) (n : ℕ) → g n ≡ n) (d : ℕ → ℕ → ℕ) (k : ℕ) → f (g k) ≡ f k
s38 f g e d k = simp (e, d) refl

-- an entry that is no equation and fills nothing is told
abbrev s39 : (f : ℕ → ℕ) (d : ℕ → ℕ → ℕ) (x : (n : ℕ) → n ≡ f n) (k : ℕ) → f (k + zero) ≡ f k
s39 f d x k = simp (+-zero, d, x) refl

-- a λ and a variable are not taken for one another: the equation is no permutation, and is applied
abbrev s40 : (F : (ℕ → ℕ) → ℕ → ℕ) (h : ℕ → ℕ) (e : (n : ℕ) → F h n ≡ F (λ x. zero) n) (k : ℕ) → F h k ≡ F (λ x. zero) k
s40 F h e k = simp e refl

-- a lemma's bare name fills a side condition too, if it has no level of its own to be found
abbrev suc-inj : (a b : ℕ) → suc a ≡ suc b → a ≡ b
suc-inj a b p = λ i. pred (p i)
  where
    pred : ℕ → ℕ
    pred zero = zero
    pred (suc n) = n

abbrev s41 : (f g : ℕ → ℕ) (e : ((a b : ℕ) → suc a ≡ suc b → a ≡ b) → (n : ℕ) → g n ≡ n) (k : ℕ) → f (g k) ≡ f k
s41 f g e k = simp (e, suc-inj) refl

-- a given that was tried for an instance that is not put has filled nothing
abbrev s42 : (f g : ℕ → ℕ) (d : ℕ → ℕ → ℕ) (e : (c : ℕ → ℕ → ℕ) (p : zero ≡ suc zero) (n : ℕ) → g n ≡ n) (k : ℕ) → f (g k + zero) ≡ f (g k)
s42 f g d e k = simp (+-zero, e, d) refl

-- nor has one that filled an argument only on the way to no proof of a side condition
abbrev s43 : (f h g : ℕ → ℕ) (D : Type 0) (d : D) (eg : D → g zero ≡ suc zero) (e : g zero ≡ zero → (n : ℕ) → h n ≡ n) (k : ℕ) → f (h k + zero) ≡ f (h k)
s43 f h g D d eg e k = simp (e, eg, +-zero, d) refl

-- nor one that filled an argument in the proof of a side condition of an instance that is then not put
abbrev s44 : (f h g : ℕ → ℕ) (D Q0 : Type 0) (d : D) (eg : D → g zero ≡ zero) (e : g zero ≡ zero → Q0 → (n : ℕ) → h n ≡ n) (k : ℕ) → f (h k + zero) ≡ f (h k)
s44 f h g D Q0 d eg e k = simp (e, eg, +-zero, d) refl

-- under the face `i = 0`, which the walk enters, the side `p i` is `a`: the place `a` there is an instance, and so is `p i`
abbrev s45 : (a c : ℕ) (p : a ≡ c) (G : (i : 𝕀) → ([ i = 0 ] → ℕ) → ℕ) (i : 𝕀) (h : p i ≡ c) → G i ([ i = 0 ↦ a ]) ≡ G i ([ i = 0 ↦ c ])
s45 a c p G i h = simp h refl

abbrev s46 : (a c : ℕ) (p : a ≡ c) (G : (i : 𝕀) → ([ i = 0 ] → ℕ) → ℕ) (i : 𝕀) (h : p i ≡ c) → G i ([ i = 0 ↦ p i ]) ≡ G i ([ i = 0 ↦ c ])
s46 a c p G i h = simp h refl

-- the same with an equation applied to the dimension; in the tubes of an `hcom`; and under a cofibration variable, where a
-- variable of a subtype is what the subtype says
abbrev s47 : (A : Type 0) (x y c : A) (p : x ≡ y) (e : (i : 𝕀) → p i ≡ c) (i : 𝕀) (P' : ([ i = 0 ] → A) → Type 0) → P' ([ i = 0 ↦ c ]) → P' ([ i = 0 ↦ x ])
s47 A x y c p e i P' t = simp (e i) t

abbrev s48 : (y y' : ℕ) (p : y ≡ y') (g : ℕ → ℕ) (Q : ℕ → Type 0) (d : ℕ) → ((i : 𝕀) → p i ≡ d) → ((i : 𝕀) → Q (hcom 0 1 (g d) [ i = 0 ↦ j. g d | i = 1 ↦ j. g d ])) → (i : 𝕀) → Q (hcom 0 1 (g (p i)) [ i = 0 ↦ j. g y | i = 1 ↦ j. g y' ])
s48 y y' p g Q d e t = λ i. simp (e i) (t i)

abbrev s49 : (φ : 𝔽) (A : Type 0) (u : [ φ ] → A) (s : A [ φ ↦ u ]) (c : A) (P' : ([ φ ] → A) → Type 0) → ◌≡◌ {A = A} s c → P' ([ φ ↦ c ]) → P' u
s49 φ A u s c P' e t = simp e t

-- a side condition met under the face: the nested round proves `k d ≡ x` only if it finds `q i`'s side `p i` as `x` there
abbrev s50 : (x y c d : ℕ) (p : x ≡ y) (q : (i : 𝕀) → p i ≡ c) (k g : ℕ → ℕ) (e : (n : ℕ) → k n ≡ x → g n ≡ n) (kd : k d ≡ c) (i : 𝕀) (P' : ([ i = 0 ] → ℕ) → Type 0) → P' ([ i = 0 ↦ d ]) → P' ([ i = 0 ↦ g d ])
s50 x y c d p q k g e kd i P' t = simp (e, q i, kd) t

-- a side condition whose path's TYPE mentions `x`: in the nested round the `x` of `F x` stands under no face of that round's
-- walk, only under the outer `i = 0`, where `q i`'s side `p i` is `x`
abbrev s51 : (x y c d : ℕ) (p : x ≡ y) (q : (i : 𝕀) → p i ≡ c) (F : ℕ → Type 0) (g h : (n : ℕ) → F n) (gh : ◌≡◌ {A = F c} (g c) (h c)) (k : ℕ → ℕ) (e : (n : ℕ) → ◌≡◌ {A = F x} (g x) (h x) → k n ≡ n) (i : 𝕀) (P' : ([ i = 0 ] → ℕ) → Type 0) → P' ([ i = 0 ↦ d ]) → P' ([ i = 0 ↦ k d ])
s51 x y c d p q F g h gh k e i P' t = simp (e, q i, gh) t

-- a pretype; a path over a line of types that varies
abbrev bad4 : (P : ℕ → Type 0) (k : ℕ) (h : (φ : 𝔽) → P (k + zero)) → (φ : 𝔽) → P k
bad4 P k h = simp +-zero at h

abbrev bad5 : (B : 𝕀 → Type 0) (x : B 0) (y : B 1) (p : (i : 𝕀) → B i [ i = 0 ↦ x | i = 1 ↦ y ]) (g : B 0 → ℕ) (h : ℕ → ℕ) → h (g x) ≡ h (g x)
bad5 B x y p g h = simp p refl

-- the same of a top-level lemma, whose line of types is its own argument
abbrev over : (B : 𝕀 → Type 0) (x : B 0) → (i : 𝕀) → B i [ i = 0 ↦ x | i = 1 ↦ coe 0 1 (j. B j) x ]
over B x = λ i. coe 0 i (j. B j) x

abbrev bad9 : (h : ℕ → ℕ) (k : ℕ) → h k ≡ h k
bad9 h k = simp over refl

-- a goal that is not yet determined
abbrev bad8 : (f : ℕ → ℕ) (k : ℕ) → ℕ
bad8 f k = let x : f (k + zero) ≡ _ = simp +-zero refl in zero

-- an equation that looks fitting and cannot be applied: a side condition that nothing proves; a level that nothing shows
abbrev bad6 : (f g h : ℕ → ℕ) (e : (n : ℕ) → h n ≡ zero → g n ≡ n) (a : ℕ) → f (g a) ≡ f a
bad6 f g h e a = simp e refl

abbrev phantom {ℓ} : (n : ℕ) → n + zero ≡ n
phantom n = +-zero n

abbrev bad7 : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
bad7 f k = simp phantom refl

-- no place but one that must be left alone
abbrev bad3 : (W : ℕ → Type 0) (P : (m : ℕ) → W m → Type 0) (n : ℕ) (v : W (n + zero)) → P (n + zero) v → P (n + zero) v
bad3 W P n v h = simp +-zero h
"#;

/// One file of small programs, each headed by what it shows: one place, several instances in a round, several
/// rounds, instances that name a bound variable, a hypothesis, `←`, local equations, a lemma at its own level, a
/// law record, a side condition from the list, commutativity, which ends because it is applied only where the
/// term grows smaller, side conditions that hold by computation or that `simp` proves by the same rules, an
/// equation that unfolds a definition, which is applied once and not again to what it has left, places on which
/// the type of something beside them depends, a law lemma at its own level, a `where`-bound function named in the
/// list, and summands that differ in a field or a constructor.
#[test]
fn the_small_programs_are_admitted() {
    with(PROGRAMS, |c| {
        for n in 1..=51 {
            let name = format!("s{n}");
            let (s, k, m) = verdict(c, &name);
            assert_eq!(s, Status::Admitted, "{name}: {k:?} {m}");
        }
    });
}

/// No instance anywhere is a refusal, and so is a side that is a bare variable.
#[test]
fn what_cannot_be_applied_is_refused() {
    with(PROGRAMS, |c| {
        let (s, k, m) = verdict(c, "bad1");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
        let (s, k, m) = verdict(c, "bad2");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{m}"
        );
        assert!(
            m.contains("is a bare variable, which everything fits"),
            "{m}"
        );
        let (s, k, m) = verdict(c, "bad4");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteIntoPretype)),
            "{m}"
        );
        let (s, k, m) = verdict(c, "bad5");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNeedsPath)),
            "{m}"
        );
        assert!(m.contains("a path over a line of types that varies"), "{m}");
        let (s, k, m) = verdict(c, "bad9");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNeedsPath)),
            "{m}"
        );
        assert!(m.contains("a path over a line of types that varies"), "{m}");
        let (s, k, m) = verdict(c, "bad8");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{m}"
        );
    });
}

/// Where an equation looks fitting and cannot be applied, the refusal says why, and does not say "no instance".
#[test]
fn an_equation_that_fits_and_cannot_be_applied_is_told_with_its_reason() {
    with(PROGRAMS, |c| {
        for (name, said) in [
            (
                "bad6",
                "a part looks like an instance of `e`, but the match does not settle one of its arguments",
            ),
            (
                "bad7",
                "shows one of its level parameters: write its level arguments",
            ),
        ] {
            let (s, k, m) = verdict(c, name);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::RewriteNoOccurrence)),
                "{name}: {m}"
            );
            assert!(
                m.contains(said) && !m.contains("found no instance"),
                "{name}: {m}"
            );
        }
    });
}

/// The note on equations that were never applied names one that was applied only in a side condition's rounds that
/// came to no proof.
#[test]
fn what_was_applied_on_the_way_to_no_proof_counts_as_never_applied() {
    with(PROGRAMS, |c| {
        let d = (c.decls.iter().find(|d| d.name == "s31")).expect("declared");
        assert!(
            (d.notes.iter()).any(|(_, m)| m.contains("never applied")
                && m.contains("`+-suc`")
                && m.contains("`e`")),
            "{:?}",
            d.notes
        );
    });
}

/// A place that cannot be rewritten alone, because the type of something beside it depends on it, is left as it
/// stands and told in a note; the other places are rewritten. Where there is no other place the form is refused.
#[test]
fn a_place_that_the_kernel_refuses_is_left_alone_and_told() {
    with(PROGRAMS, |c| {
        let d = (c.decls.iter().find(|d| d.name == "s20")).expect("declared");
        assert!(
            d.notes.iter().any(|(_, m)| m.contains(
                "`simp` left alone at least one place where it could have applied `+-zero`: the kernel refuses the goal rewritten there"
            )),
            "{:?}",
            d.notes
        );
        let d = (c.decls.iter().find(|d| d.name == "s21")).expect("declared");
        assert!(
            !d.notes.iter().any(|(_, m)| m.contains("left alone")),
            "{:?}",
            d.notes
        );
        let (s, k, m) = verdict(c, "bad3");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteMotiveIllTyped)),
            "{m}"
        );
        assert!(
            m.contains(
                "`simp` could apply `+-zero` in the goal only where the kernel refuses what is rewritten"
            ),
            "{m}"
        );
        // the kernel's reason stands before the line of types, which can be long: a long message is cut at its end
        let opening = ". The line of types that the kernel refused, beneath `(i : 𝕀)`: `";
        let (before, line) = m.split_once(opening).unwrap_or_else(|| panic!("{m}"));
        let reason = before.split_once("depends on the place): ").map(|(_, r)| r);
        assert!(
            reason.is_some_and(|r| !r.is_empty()) && line.ends_with('`'),
            "{m}"
        );
    });
}

/// A step limit that stops a declaration inside `simp`'s rounds says so, with the list and the ways round.
#[test]
fn a_step_limit_inside_the_rounds_names_the_form_and_its_list() {
    let checked = |max_steps: Option<u64>| {
        antt_terms::with_large_stack(move |_| {
            let limits = antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED);
            check_file_with(
                PROGRAMS,
                CheckOptions::under(max_steps.map_or(limits, |n| limits.with_max_steps(n))),
            )
        })
    };
    let whole = (checked(None).decls.iter())
        .find(|d| d.name == "s22")
        .expect("declared")
        .steps
        .elaboration;
    // (from half of its steps on: under less, what it depends on is not admitted either)
    let refusals: Vec<String> = (4..8)
        .flat_map(|j| {
            let c = checked(Some(whole * j / 8));
            (c.decls.iter())
                .filter(|d| d.name == "s22")
                .flat_map(|d| d.errors.iter().map(|e| e.message.finding()))
                .collect::<Vec<_>>()
        })
        .collect();
    assert!(
        refusals.iter().any(|m| {
            m.contains("it stopped while deciding where the equations of `simp`'s list `(+-assoc, +-comm, +-left-comm)` apply in the goal")
                && m.contains("take out of the list what the proof does not need")
        }),
        "{whole}: {refusals:?}"
    );
}

/// Rounds that are seen, or taken, not to come to rest are refused early, and the refusal names the equations; forms that only
/// look so are left to run (spec §4.13, "What goes on for ever"). What each declaration is for stands beside it.
#[test]
fn rounds_that_are_seen_never_to_end_are_refused_at_once() {
    let prelude = (PROGRAMS.split("-- one lemma, one place").next()).expect("the prelude");
    let peeled = format!("hd ({}S{})", "tl (".repeat(20), ")".repeat(20));
    let src = format!(
        "{prelude}
-- REFUSED: `e` puts back the very term that it has rewritten, round after round
abbrev ever1 : (g f : ℕ → ℕ) (e : (x : ℕ) → g x ≡ g (g x)) (a : ℕ) → f (g a) ≡ f (g a)
ever1 g f e a = simp e refl

-- REFUSED: two equations undo one another, so a round begins with the goal that an earlier one began with
abbrev ever2 : (f : ℕ → ℕ) (a b : ℕ) (p : a ≡ b) (q : b ≡ a) → f a ≡ f a
ever2 f a b p q = simp (p, q) refl

data T : Type 0 where
  s : ℕ → T
  t0 : T

-- REFUSED: three do, at different places
abbrev ring : (Q : T → Type 0) (b c : ℕ) (p : t0 ≡ s b) (q : b ≡ c) (r : s c ≡ t0) → Q t0 → Q t0
ring Q b c p q r t = simp (p, q, r) t

data T9 : Type 0 where
  c0 c1 c2 c3 c4 c5 c6 c7 c8 : T9

-- REFUSED: the longest ring that is seen
abbrev r8 : (Q : T9 → Type 0) (e0 : c0 ≡ c1) (e1 : c1 ≡ c2) (e2 : c2 ≡ c3) (e3 : c3 ≡ c4) (e4 : c4 ≡ c5) (e5 : c5 ≡ c6) (e6 : c6 ≡ c7) (e7 : c7 ≡ c0) → Q c0
r8 Q e0 e1 e2 e3 e4 e5 e6 e7 = simp (e0, e1, e2, e3, e4, e5, e6, e7) ?

-- THE LIMIT: a longer one
abbrev r9 : (Q : T9 → Type 0) (e0 : c0 ≡ c1) (e1 : c1 ≡ c2) (e2 : c2 ≡ c3) (e3 : c3 ≡ c4) (e4 : c4 ≡ c5) (e5 : c5 ≡ c6) (e6 : c6 ≡ c7) (e7 : c7 ≡ c8) (e8 : c8 ≡ c0) → Q c0
r9 Q e0 e1 e2 e3 e4 e5 e6 e7 e8 = simp (e0, e1, e2, e3, e4, e5, e6, e7, e8) ?

-- ADMITTED, with a note: as `ever1`, in the rounds of `e`'s side condition, which is then not proved; `e` is not applied
abbrev ever3 : (f : ℕ → ℕ → ℕ) (g h : ℕ → ℕ) (e : (n : ℕ) → h n ≡ n → g n ≡ n) (loop : (n : ℕ) → h n ≡ h (h n)) (k : ℕ) → f (g k) (k + zero) ≡ f (g k) k
ever3 f g h e loop k = simp (e, loop, +-zero) refl

-- REFUSED for `outer`, and the note about `e`'s side condition is made all the same
abbrev ever6 : (f : ℕ → ℕ → ℕ) (g h w : ℕ → ℕ) (e : (n : ℕ) → h n ≡ n → g n ≡ n) (loop : (n : ℕ) → h n ≡ h (h n)) (outer : (n : ℕ) → w n ≡ w (w n)) (k : ℕ) → f (g k) (w k) ≡ f (g k) (w k)
ever6 f g h w e loop outer k = simp (e, loop, outer) refl

infixr 5 ◌∷◌
data List (A : Type 0) : Type 0 where
  [] : List A
  ◌∷◌ : A → List A → List A

abbrev hd : List ℕ → ℕ
hd [] = zero
hd (x ∷ xs) = x

abbrev tl : List ℕ → List ℕ
tl [] = []
tl (x ∷ xs) = xs

-- COMES TO REST: each `tl` around the place uses up a layer that `e` puts
abbrev peel : (Q : ℕ → Type 0) (a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → Q ({peeled})
peel Q a S e = simp e ?

-- COMES TO REST: the same in both ends of a path goal, which stand under faces
abbrev peel-in-a-path : (f : ℕ → ℕ) (a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → f (hd (tl (tl (tl S)))) ≡ f a
peel-in-a-path f a S e = simp e refl

abbrev appn : (ℕ → ℕ) → ℕ → ℕ
appn f x = f x

abbrev pz : ℕ → ℕ
pz zero = zero
pz (suc n) = n

abbrev Kn : ℕ → ℕ
Kn m = pz zero

abbrev two-off : ℕ → ℕ
two-off zero = zero
two-off (suc zero) = zero
two-off (suc (suc k)) = Kn k

-- COMES TO REST: `appn` only stands for `f x`, but what that is turns on `f`, which here computes on what `e` puts
abbrev handed : (Q : ℕ → Type 0) (n : ℕ) (e : n ≡ suc n) → Q (appn two-off n)
handed Q n e = simp e ?

data U : Type 0 where
  g2 : ℕ → ℕ → U
  h3 : (ℕ → ℕ → ℕ → U) → U

data C : ℕ → Type 0 where
  cz : C zero

-- COMES TO REST: the second round's term is written as the first's, but under binders of what was put, so it names other
-- variables; a given proves the side condition for these two and for no third
abbrev deeper : (R : U → Type 0) (lem : (y w : ℕ) → C w → g2 y w ≡ h3 (λ z1 z2 z3. g2 z1 y)) (a : ℕ) (d : ℕ) (ha : C a) (b : ℕ) (hb : C b) → R (g2 b a)
deeper R lem a d ha b hb = simp (lem, ha, hb) ?

-- COMES TO REST: only the matcher's second reading applies `e`, so between two rounds that do, a round tries `f` around the place
abbrev between : (Q : ℕ → Type 0) (g : (ℕ → ℕ) → ℕ) (h : ℕ → ℕ) (a : ℕ) (e : (c : ℕ) → g (λ x. x + c) ≡ h (g (λ x. x + c))) (f : (y : ℕ) → h (h y) ≡ zero) → Q (g (λ x. x + a))
between Q g h a e f = simp (e, f) ?

shut-f : ℕ → ℕ
shut-f n = n

shut-g : ℕ → ℕ
shut-g zero = zero
shut-g (suc n) = n

-- REFUSED: as `ever1`, at and under calls of definitions that do not unfold here, which are stuck whatever their arguments are
abbrev ever5 : (e : (x : ℕ) → shut-g x ≡ shut-g (shut-g x)) (a : ℕ) → shut-f (shut-g a) ≡ shut-f (shut-g a)
ever5 e a = simp e refl

-- REFUSED: as `ever1`, in a list that has an equation in the other direction too
abbrev two-ways : (Q : List ℕ → Type 0) (a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) (u : a ≡ zero) → Q S
two-ways Q a S e u = simp (e, ← u) ?
"
    );
    let c = antt_terms::with_large_stack(move |_| {
        check_file_with(
            &src,
            CheckOptions::under(
                antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED)
                    .with_max_steps(100_000),
            ),
        )
    });
    for (name, says) in [
        (
            "ever1",
            "`e` has rewritten a term to one that contains that same term",
        ),
        (
            "ever5",
            "`e` has rewritten a term to one that contains that same term",
        ),
        (
            "ever6",
            "`outer` has rewritten a term to one that contains that same term",
        ),
        (
            "two-ways",
            "`e` has rewritten a term to one that contains that same term",
        ),
        ("ever2", "`p`, `q` undo one another"),
        ("ring", "`p`, `q`, `r` undo one another"),
        ("r8", "`e7` undo one another"),
    ] {
        let (s, k, m) = verdict(&c, name);
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{name}: {m}"
        );
        assert!(m.contains(says) && m.contains("for ever"), "{name}: {m}");
    }
    let (s, _, m) = verdict(&c, "ever3");
    assert_eq!(s, Status::Admitted, "{m}");
    let d = (c.decls.iter().find(|d| d.name == "ever3")).expect("reported");
    assert!(
        (d.notes.iter()).any(|(_, m)| m.contains("never applied `e`, `loop`"))
            && (d.notes.iter()).any(|(_, m)| m.contains("did not apply `e` at one place")
                && m.contains("`loop` has rewritten a term to one that contains that same term")),
        "{:?}",
        d.notes
    );
    let d = (c.decls.iter().find(|d| d.name == "ever6")).expect("reported");
    assert!(
        (d.notes.iter()).any(|(_, m)| m.contains("did not apply `e` at one place")),
        "{:?}",
        d.notes
    );
    let (s, _, m) = verdict(&c, "peel-in-a-path");
    assert_eq!(s, Status::Admitted, "{m}");
    for (name, left) in [
        ("peel", Some("Q (hd (a ∷ S))")),
        ("handed", None),
        ("deeper", None),
        ("between", Some("Q 0")),
    ] {
        let d = (c.decls.iter().find(|d| d.name == name)).expect("reported");
        assert!(d.errors.is_empty(), "{name}: {:?}", d.errors);
        if let Some(left) = left {
            assert_eq!(
                d.goals[0].goal.as_ref().expect("a goal").glued,
                left,
                "{name}"
            );
        }
    }
    let (s, _, m) = verdict(&c, "r9");
    assert_eq!(s, Status::Rejected, "{m}");
    assert!(m.contains("stopped at the step limit"), "{m}");
}

/// The test for an equation that puts its own term back is a rule of thumb (spec §4.13, "What goes on for ever", (ii)),
/// and this is the known kind of text that it loses. `hx` turns `x` into `f x`, round after round, in a branch of a
/// stuck `pick`. `+-suc` meanwhile brings the guard to a value, a `suc` a round, and then the branch is thrown away. Where that takes
/// three rounds the form is refused, though its rounds would come to rest. The refusal names `hx`, which the proof does not need.
#[test]
fn an_entry_that_runs_on_in_what_is_thrown_away_later_is_refused_all_the_same() {
    let prelude = (PROGRAMS.split("-- one lemma, one place").next()).expect("the prelude");
    let src = format!(
        "{prelude}
data Bool : Type 0 where
  tt : Bool
  ff : Bool

abbrev le : ℕ → ℕ → Bool
le zero n = tt
le (suc m) zero = ff
le (suc m) (suc n) = le m n

abbrev pick : Bool → ℕ → ℕ → ℕ
pick tt x y = x
pick ff x y = y

abbrev two-rounds : (f : ℕ → ℕ) (k x : ℕ) (hx : x ≡ f x) → pick (le (suc (suc zero)) (k + suc (suc zero))) k x ≡ k
two-rounds f k x hx = simp (+-suc, hx) refl

abbrev three-rounds : (f : ℕ → ℕ) (k x : ℕ) (hx : x ≡ f x) → pick (le (suc (suc (suc zero))) (k + suc (suc (suc zero)))) k x ≡ k
three-rounds f k x hx = simp (+-suc, hx) refl

abbrev without-it : (f : ℕ → ℕ) (k x : ℕ) (hx : x ≡ f x) → pick (le (suc (suc (suc zero))) (k + suc (suc (suc zero)))) k x ≡ k
without-it f k x hx = simp +-suc refl
"
    );
    with(&src, |c| {
        for n in ["two-rounds", "without-it"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        let (s, k, m) = verdict(c, "three-rounds");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{m}"
        );
        for says in [
            "`hx` has rewritten a term to one that contains that same term, and then that copy too, 3 rounds in a row",
            "by a rule of thumb, without proof",
            "Take `hx` out of the list",
        ] {
            assert!(m.contains(says), "{m}");
        }
    });
}

/// Whether an equation is taken to go on for ever (spec §4.13, "What goes on for ever", (ii)) does not turn on how the goal is written.
/// Each text but the last nests `e`'s term in a branch of a stuck `ite` or `keep` whose guard takes three rounds to settle. Such a text would
/// come to rest, and the rule of thumb refuses it all the same: all of them are refused. The last,
/// `two-rounds`, whose guard settles in two rounds, is admitted. In most of them the term also stands under `hd`, which uses up what is put
/// there. The texts of a group differ in whether the two places hold one value, in which of them the walk meets first, or in how the
/// goal writes the term.
#[test]
fn whether_an_equation_is_taken_to_go_on_for_ever_does_not_turn_on_how_the_goal_is_written() {
    let prelude = (PROGRAMS.split("-- one lemma, one place").next()).expect("the prelude");
    let src = format!(
        "{prelude}
infixr 5 ◌∷◌
data List (A : Type 0) : Type 0 where
  [] : List A
  ◌∷◌ : A → List A → List A

data Bool : Type 0 where
  tt : Bool
  ff : Bool

abbrev le : ℕ → ℕ → Bool
le zero n = tt
le (suc m) zero = ff
le (suc m) (suc n) = le m n

abbrev ite : Bool → List ℕ → List ℕ → List ℕ
ite tt x y = x
ite ff x y = y

abbrev hd : List ℕ → ℕ
hd [] = zero
hd (x ∷ xs) = x

data Two : Type 0 where
  mk : ℕ → List ℕ → Two
  km : List ℕ → ℕ → Two

data Pr : Type 0 where
  pr : List ℕ → List ℕ → Pr

abbrev use1 : Pr → ℕ
use1 (pr x y) = hd x

abbrev snd2 : Pr → List ℕ
snd2 (pr x y) = y

abbrev keep : Bool → Pr → List ℕ
keep tt p = []
keep ff p = snd2 p

abbrev both : ℕ → List ℕ → List ℕ
both k x = hd x ∷ ite (le (suc (suc (suc zero))) (k + suc (suc (suc zero)))) [] x

abbrev ts : (List ℕ → List ℕ) → List ℕ → List ℕ
ts t S = t S

-- a term that stands twice: two values, or one
abbrev written-out : (t : List ℕ → List ℕ) (k a : ℕ) (S : List ℕ) (e : t S ≡ a ∷ t S) → hd (t S) ∷ ite (le (suc (suc (suc zero))) (k + suc (suc (suc zero)))) [] (t S) ≡ a ∷ []
written-out t k a S e = simp (+-suc, e) refl

abbrev by-a-let : (t : List ℕ → List ℕ) (k a : ℕ) (S : List ℕ) (e : t S ≡ a ∷ t S) → (let x : List ℕ = t S in hd x ∷ ite (le (suc (suc (suc zero))) (k + suc (suc (suc zero)))) [] x) ≡ a ∷ []
by-a-let t k a S e = simp (+-suc, e) refl

abbrev by-a-call : (t : List ℕ → List ℕ) (k a : ℕ) (S : List ℕ) (e : t S ≡ a ∷ t S) → both k (t S) ≡ a ∷ []
by-a-call t k a S e = simp (+-suc, e) refl

-- shared two deep
abbrev written-out-2 : (t : List ℕ → List ℕ) (k a : ℕ) (S : List ℕ) (e : t S ≡ a ∷ t S) → mk (use1 (pr (t S) (t S))) (keep (le (suc (suc (suc zero))) (k + suc (suc (suc zero)))) (pr (t S) (t S))) ≡ mk a []
written-out-2 t k a S e = simp (+-suc, e) refl

abbrev by-two-lets : (t : List ℕ → List ℕ) (k a : ℕ) (S : List ℕ) (e : t S ≡ a ∷ t S) → (let x : List ℕ = t S in let y : Pr = pr x x in mk (use1 y) (keep (le (suc (suc (suc zero))) (k + suc (suc (suc zero)))) y)) ≡ mk a []
by-two-lets t k a S e = simp (+-suc, e) refl

-- the order of the walk: a constructor's arguments, and a variable's
abbrev con-1 : (k a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → mk (hd S) (ite (le (suc (suc (suc zero))) (k + suc (suc (suc zero)))) [] S) ≡ mk a []
con-1 k a S e = simp (+-suc, e) refl

abbrev con-2 : (k a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → km (ite (le (suc (suc (suc zero))) (k + suc (suc (suc zero)))) [] S) (hd S) ≡ km [] a
con-2 k a S e = simp (+-suc, e) refl

abbrev var-1 : (f : ℕ → List ℕ → Two) (k a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → f (hd S) (ite (le (suc (suc (suc zero))) (k + suc (suc (suc zero)))) [] S) ≡ f a []
var-1 f k a S e = simp (+-suc, e) refl

abbrev var-2 : (f : List ℕ → ℕ → Two) (k a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → f (ite (le (suc (suc (suc zero))) (k + suc (suc (suc zero)))) [] S) (hd S) ≡ f [] a
var-2 f k a S e = simp (+-suc, e) refl

-- how the goal writes the term
abbrev as-the-equation-has-it : (t : List ℕ → List ℕ) (k a : ℕ) (S : List ℕ) (e : t S ≡ a ∷ t S) → ite (le (suc (suc (suc zero))) (k + suc (suc (suc zero)))) [] (t S) ≡ []
as-the-equation-has-it t k a S e = simp (+-suc, e) refl

abbrev through-an-abbreviation : (t : List ℕ → List ℕ) (k a : ℕ) (S : List ℕ) (e : t S ≡ a ∷ t S) → ite (le (suc (suc (suc zero))) (k + suc (suc (suc zero)))) [] (ts t S) ≡ []
through-an-abbreviation t k a S e = simp (+-suc, e) refl

-- ADMITTED: the guard settles in two rounds
abbrev two-rounds : (k a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → hd S ∷ ite (le (suc (suc zero)) (k + suc (suc zero))) [] S ≡ a ∷ []
two-rounds k a S e = simp (+-suc, e) refl
"
    );
    with(&src, |c| {
        for n in [
            "written-out",
            "by-a-let",
            "by-a-call",
            "written-out-2",
            "by-two-lets",
            "con-1",
            "con-2",
            "var-1",
            "var-2",
            "as-the-equation-has-it",
            "through-an-abbreviation",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::RewriteUndetermined)),
                "{n}: {m}"
            );
            assert!(
                m.contains("`e` has rewritten a term to one that contains that same term"),
                "{n}: {m}"
            );
        }
        let (s, k, m) = verdict(c, "two-rounds");
        assert_eq!(s, Status::Admitted, "{k:?} {m}");
    });
}

/// What a stuck eliminator waits on is a place (spec §4.13, "Where it looks"). A definition by clauses that has fired
/// leaves such an eliminator under no call, and so does a definition that the list names. What it waits on may be a variable, a
/// call that does not unfold here, a stuck call (which is shown as a call), or another such eliminator.
#[test]
fn what_a_stuck_eliminator_waits_on_is_a_place() {
    let prelude = (PROGRAMS.split("-- one lemma, one place").next()).expect("the prelude");
    let src = format!(
        "{prelude}
infixr 5 ◌∷◌
data List (A : Type 0) : Type 0 where
  [] : List A
  ◌∷◌ : A → List A → List A

infixr 5 ◌++◌
abbrev ◌++◌ : List ℕ → List ℕ → List ℕ
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

abbrev ++-nil : (xs : List ℕ) → xs ++ [] ≡ xs
++-nil [] = refl
++-nil (x ∷ xs) = ap (λ t. x ∷ t) (++-nil xs)

abbrev mapid : List ℕ → List ℕ
mapid [] = []
mapid (x ∷ xs) = x ∷ mapid xs

length : List ℕ → ℕ
length [] = zero
length (x ∷ xs) = suc (length xs)

abbrev sec : List ℕ → ℕ
sec [] = zero
sec (x ∷ []) = zero
sec (x ∷ y ∷ xs) = y

abbrev pad : ℕ → List ℕ → List ℕ
pad zero x = x
pad (suc n) x = zero ∷ pad n x

shut : List ℕ → List ℕ
shut xs = xs

abbrev gE : ℕ → ℕ → ℕ
gE n m = elim (n + m) [ zero ↦ zero | suc k ↦ k ]

abbrev plus : (k j m : ℕ) (d : k ≡ j) → suc k + m ≡ suc (j + m)
plus k j m d = simp d refl

abbrev at-a-hypothesis : (k j m : ℕ) (d : k ≡ j) (h : suc k + m ≡ zero) → suc (j + m) ≡ zero
at-a-hypothesis k j m d h = simp d at h

abbrev append : (a : ℕ) (T U W : List ℕ) (d : T ≡ U) → (a ∷ T) ++ W ≡ a ∷ (U ++ W)
append a T U W d = simp d refl

length-2 : (a : ℕ) (T U : List ℕ) (d : T ≡ U) → length (a ∷ a ∷ T) ≡ suc (suc (length U))
unfolding length
length-2 a T U d = simp d refl

abbrev two-rounds : (a b : ℕ) (S T U : List ℕ) (e : S ≡ a ∷ T) (d : T ≡ b ∷ U) → mapid S ≡ a ∷ b ∷ mapid U
two-rounds a b S T U e d = simp (e, d) refl

abbrev second : (a b : ℕ) (S T U : List ℕ) (e : S ≡ a ∷ T) (d : T ≡ b ∷ U) → sec S ≡ b
second a b S T U e d = simp (e, d) refl

abbrev shut-call : (a : ℕ) (T U : List ℕ) (d : shut T ≡ U) → mapid (a ∷ shut T) ≡ a ∷ mapid U
shut-call a T U d = simp d refl

abbrev counter : (k : ℕ) (x : List ℕ) → pad (k + suc (suc zero)) x ≡ zero ∷ zero ∷ pad (k + zero) x
counter k x = simp +-suc refl

abbrev stuck-call : (a : ℕ) (T : List ℕ) → mapid (a ∷ (T ++ [])) ≡ a ∷ mapid T
stuck-call a T = simp ++-nil refl

abbrev second-eliminator : (k j m n : ℕ) (d : k + m ≡ j) → (suc k + m) + n ≡ suc (j + n)
second-eliminator k j m n d = simp d refl

abbrev third-eliminator : (k j m n p : ℕ) (d : (k + m) + n ≡ j) → ((suc k + m) + n) + p ≡ suc (j + p)
third-eliminator k j m n p d = simp d refl

abbrev at-every-layer : (k m n : ℕ) → (suc (k + zero) + (m + zero)) + (n + zero) ≡ suc ((k + m) + n)
at-every-layer k m n = simp +-zero refl

abbrev named : (f : ℕ → ℕ) (a b c : ℕ) → a + b ≡ c → f (elim c [ zero ↦ zero | suc k ↦ k ]) ≡ zero → f (gE a b) ≡ zero
named f a b c e t = simp (e, gE) t

abbrev named-argument : (f : ℕ → ℕ) (a : ℕ) → f (elim a [ zero ↦ zero | suc k ↦ k ]) ≡ zero → f (gE (a + zero) zero) ≡ zero
named-argument f a t = simp (gE, +-zero) t
"
    );
    with(&src, |c| {
        for n in [
            "plus",
            "at-a-hypothesis",
            "append",
            "length-2",
            "two-rounds",
            "second",
            "shut-call",
            "counter",
            "stuck-call",
            "second-eliminator",
            "third-eliminator",
            "at-every-layer",
            "named",
            "named-argument",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
    });
}

/// The record under a projection is a place too (spec §4.13, "Where it looks"): a variable, a call whose arguments are found there, and what stands inside
/// that call. An equation that puts its own side back there, at the same arguments, is refused by name and not at the step limit: whether the projection then computes or stays
/// stuck, and where the field is a path that is applied. An unfolding lemma, which goes on at other arguments in each round, runs a machine to its end.
#[test]
fn the_record_under_a_projection_is_a_place() {
    let prelude = (PROGRAMS.split("-- one lemma, one place").next()).expect("the prelude");
    let src = format!(
        "{prelude}
record R : Type 0 where
  val : ℕ
  k : ℕ

data P : ℕ → Type 0 where
  p : (n : ℕ) → P n

wrap : R → R
wrap r = r

wrap-is : (r : R) → wrap r ≡ r
unfolding wrap
wrap-is r = refl

data Ok : R → Type 0 where
  ok : (r : R) → Ok r

wrap-if : (r : R) → Ok r → wrap r ≡ r
unfolding wrap
wrap-if r o = refl

a-variable : (r q : R) (e : r ≡ q) (h : P q.val) → P r.val
a-variable r q e h = simp e h

at-a-hypothesis : (r q : R) (e : r ≡ q) (h : P r.val) → P q.val
at-a-hypothesis r q e h = simp e at h

two-projections : (r q : ℕ × (ℕ × ℕ)) (e : r ≡ q) (h : P q.1.0) → P r.1.0
two-projections r q e h = simp e h

a-call : (n m : ℕ) → (wrap (record {{ val = n; k = m }})).val ≡ n
a-call n m = simp wrap-is

inside-the-call : (r : R) (h : P r.val) → P (wrap (wrap r)).val
inside-the-call r h = simp wrap-is h

with-a-premise : (n m : ℕ) → (wrap (record {{ val = n; k = m }})).val ≡ n
with-a-premise n m = simp (wrap-if, ok)

comes-to-rest : (X : R) (e : X ≡ record {{ val = zero; k = X.k }}) (h : P zero) → P X.val
comes-to-rest X e h = simp e h

computes-back : (X : R) (e : X ≡ record {{ val = X.val; k = zero }}) (h : P zero) → P X.val
computes-back X e h = simp e h

stays-stuck : (X : R) (e : X ≡ wrap X) (h : P zero) → P X.val
stays-stuck X e h = simp e h

one-entry-with-a-comma : (X : R) (e : (n : ℕ) (c : R × ℕ) → X ≡ record {{ val = X.val; k = zero }}) (h : P zero) → P X.val
one-entry-with-a-comma X e h = simp (e zero (X, zero)) h

record W : Type 0 where
  pth : zero ≡ zero
  m : ℕ

a-field-that-is-a-path : (g : W → ℕ → ℕ) (X : W) (e : X ≡ record {{ pth = λ i. X.pth i + zero; m = zero }}) (i : 𝕀) → g X (X.pth i) ≡ g (record {{ pth = λ i. X.pth i + zero; m = zero }}) (X.pth i)
a-field-that-is-a-path g X e i = simp e refl

record M : Type 0 where
  pc : ℕ
  acc : ℕ

abbrev stepc : ℕ → ℕ → M
stepc zero a = record {{ pc = zero; acc = a }}
stepc (suc n) a = record {{ pc = n; acc = suc a }}

abbrev step : M → M
step s = stepc s.pc s.acc

run-to-the-end : (run : M → M) (halt : (a : ℕ) → run (record {{ pc = zero; acc = a }}) ≡ record {{ pc = zero; acc = a }}) (unf : (s : M) → run s ≡ record {{ pc = (run (step s)).pc; acc = (run (step s)).acc }}) → (run (record {{ pc = suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))); acc = zero }})).acc ≡ suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))
run-to-the-end run halt unf = simp (halt, unf) refl

another-field-ends-it : (h f : R → R) (e : (x : R) → f x ≡ record {{ val = (f (h x)).k; k = zero }}) (x : R) (w : P zero) → P (f x).val
another-field-ends-it h f e x w = simp e w
"
    );
    with(&src, |c| {
        for n in [
            "a-variable",
            "at-a-hypothesis",
            "two-projections",
            "a-call",
            "inside-the-call",
            "with-a-premise",
            "comes-to-rest",
            "another-field-ends-it",
            // (nine rounds of an unfolding lemma, each on the last one's result, and then the halted state's equation)
            "run-to-the-end",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        let (s, _, m) = verdict(c, "computes-back");
        assert_eq!(s, Status::Rejected, "{m}");
        assert!(
            m.contains("what `e` rewrites a term to computes back to that term"),
            "{m}"
        );
        // (one equation, though its entry is written with a comma)
        let (s, _, m) = verdict(c, "one-entry-with-a-comma");
        assert_eq!(s, Status::Rejected, "{m}");
        assert!(m.contains("computes back to that term"), "{m}");
        for n in ["stays-stuck", "a-field-that-is-a-path"] {
            let (s, _, m) = verdict(c, n);
            assert_eq!(s, Status::Rejected, "{n}: {m}");
            assert!(m.contains("3 rounds in a row"), "{n}: {m}");
        }
    });
}

/// Eliminators that wait on one another are one spine, and the walk goes through it in one pass. `((suc k + m) + m) + …`, 128 deep, fires
/// at every layer and leaves 128 of them. Were the spine typed again from its head at each, the steps would grow with the square of
/// the depth, and the form would meet the limit that is set here.
#[test]
fn eliminators_that_wait_on_one_another_are_walked_in_one_pass() {
    let prelude = (PROGRAMS.split("-- one lemma, one place").next()).expect("the prelude");
    let (mut l, mut r) = ("suc k + m".to_string(), "j + m".to_string());
    for _ in 1..128 {
        (l, r) = (format!("({l}) + m"), format!("({r}) + m"));
    }
    let src = format!(
        "{prelude}
abbrev tower : (k j m : ℕ) (d : k ≡ j) → {l} ≡ suc ({r})
tower k j m d = simp d refl
"
    );
    let c = antt_terms::with_large_stack(move |_| {
        check_file_with(
            &src,
            CheckOptions::under(
                antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED)
                    .with_max_steps(300_000),
            ),
        )
    });
    let (s, k, m) = verdict(&c, "tower");
    assert_eq!(s, Status::Admitted, "{k:?} {m}");
}

/// A goal that grows large when its definitions are opened: `gN f x` is a tree of 2ᴺ leaves, no two of whose calls are written alike (the walk opens a
/// call once for each way that it is written). `simp` meets the limit. Each way round that the refusal names
/// is run here, in its order: the `simp` in a function that takes the large term as a parameter; the definition kept from unfolding, by taking it off
/// the `unfolding` line and by taking `abbrev` off it; a shorter list. `rw` is not among them: it walks the same unfolded goal, and meets the limit
/// sooner.
#[test]
fn the_ways_round_a_limit_are_ways_round() {
    let prelude = (PROGRAMS.split("-- one lemma, one place").next()).expect("the prelude");
    let family = |mark: &str, to: usize| {
        let mut text = format!("{mark}g0 : (ℕ → ℕ → ℕ) → ℕ → ℕ\ng0 f x = x\n\n");
        for n in 1..=to {
            let m = n - 1;
            text += &format!(
                "{mark}g{n} : (ℕ → ℕ → ℕ) → ℕ → ℕ\ng{n} f x = f (g{m} f (f x zero)) (g{m} f (suc x))\n\n"
            );
        }
        text
    };
    let goal =
        |n: usize| format!("(f : ℕ → ℕ → ℕ) (x y : ℕ) → f (g{n} f x) (y + zero) ≡ f (g{n} f x) y");
    let check = |src: String| {
        antt_terms::with_large_stack(move |_| {
            check_file_with(
                &src,
                CheckOptions::under(
                    antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED)
                        .with_max_steps(100_000),
                ),
            )
        })
    };
    let whole = |c: &Checked, n: &str| {
        let d = (c.decls.iter().find(|d| d.name == n)).expect("declared");
        d.errors[0].message.to_string()
    };
    let at_a_limit = Some(EK::KernelRejected(antt_terms::ErrorKind::ResourceLimit));
    let admitted = |c: &Checked, n: &str| {
        let (s, k, m) = verdict(c, n);
        assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
    };
    let open = check(format!(
        "{prelude}{}by-simp : {goal}
by-simp f x y = simp +-zero refl

by-rw : {goal}
by-rw f x y = rw +-zero refl

as-a-parameter : {goal}
as-a-parameter f x y = over (g13 f x)
  where
    over : (t : ℕ) → f t (y + zero) ≡ f t y
    over t = simp +-zero refl
",
        family("abbrev ", 13),
        goal = goal(13)
    ));
    let (s, k, _) = verdict(&open, "by-simp");
    assert_eq!((s, k), (Status::Rejected, at_a_limit.clone()));
    let said = whole(&open, "by-simp");
    assert!(
        said.contains("It was in its first round. Ways round it: do the `simp` in a function that takes the term that grows large as a parameter (a `where`-function will do); or keep the definition that grows large from unfolding here (take it off the `unfolding` line, or take `abbrev` off it); or take out of the list what the proof does not need"),
        "{said}"
    );
    assert!(!said.contains("with `rw`"), "{said}");
    let (s, k, m) = verdict(&open, "by-rw");
    assert_eq!((s, k), (Status::Rejected, at_a_limit.clone()), "{m}");
    // (it stopped in its search of the goal, as `simp` did)
    let said = whole(&open, "by-rw");
    assert!(said.contains("left endpoint"), "{said}");
    admitted(&open, "as-a-parameter");
    // kept from unfolding
    let names: Vec<String> = (0..=13).map(|n| format!("g{n}")).collect();
    let shut = check(format!(
        "{prelude}{}on-the-line : {goal}
unfolding {}
on-the-line f x y = simp +-zero refl

off-the-line : {goal}
off-the-line f x y = simp +-zero refl
",
        family("", 13),
        names.join(" "),
        goal = goal(13)
    ));
    let (s, k, m) = verdict(&shut, "on-the-line");
    assert_eq!((s, k), (Status::Rejected, at_a_limit.clone()), "{m}");
    admitted(&shut, "off-the-line");
    // a shorter list (`e` fits at every left branch of the tree, and the proof does not need it), and `rw`, which passes by what lacks `y`
    let smaller = check(format!(
        "{prelude}{}a-long-list : (f : ℕ → ℕ → ℕ) (e : (a : ℕ) → f a zero ≡ a) (x y : ℕ) → f (g10 f x) (y + zero) ≡ f (g10 f x) y
a-long-list f e x y = simp (e, +-zero) refl

a-short-list : (f : ℕ → ℕ → ℕ) (e : (a : ℕ) → f a zero ≡ a) (x y : ℕ) → f (g10 f x) (y + zero) ≡ f (g10 f x) y
a-short-list f e x y = simp +-zero refl

by-rw : {goal}
by-rw f x y = rw +-zero refl
",
        family("abbrev ", 10),
        goal = goal(10)
    ));
    let (s, k, m) = verdict(&smaller, "a-long-list");
    assert_eq!((s, k), (Status::Rejected, at_a_limit.clone()), "{m}");
    admitted(&smaller, "a-short-list");
    admitted(&smaller, "by-rw");
}

/// An equation that puts its own term back where a recursion waits goes on for ever. The rule of thumb sees it, since a place that an
/// eliminator waits on counts as that eliminator (spec §4.13, "What goes on for ever", (ii)). Layers that are used
/// up with nothing put around them come to rest. So does `take`, which takes its bound apart first. `ekat` takes the list apart first: `list-first` would come to rest too, and is refused;
/// the round at the call as it is written does not count, so `list-first-2` ends in time.
#[test]
fn an_equation_that_feeds_a_recursion_for_ever_is_refused_by_name() {
    let prelude = (PROGRAMS.split("-- one lemma, one place").next()).expect("the prelude");
    let src = format!(
        "{prelude}
infixr 5 ◌∷◌
data List (A : Type 0) : Type 0 where
  [] : List A
  ◌∷◌ : A → List A → List A

infixr 5 ◌++◌
abbrev ◌++◌ : List ℕ → List ℕ → List ℕ
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

abbrev ++-nil : (xs : List ℕ) → xs ++ [] ≡ xs
++-nil [] = refl
++-nil (x ∷ xs) = ap (λ t. x ∷ t) (++-nil xs)

abbrev mapid : List ℕ → List ℕ
mapid [] = []
mapid (x ∷ xs) = x ∷ mapid xs

abbrev len : List ℕ → ℕ
len [] = zero
len (x ∷ xs) = suc (len xs)

abbrev hd : List ℕ → ℕ
hd [] = zero
hd (x ∷ xs) = x

abbrev tl : List ℕ → List ℕ
tl [] = []
tl (x ∷ xs) = xs

abbrev nth4 : List ℕ → ℕ
nth4 [] = zero
nth4 (x ∷ []) = zero
nth4 (x ∷ y ∷ []) = zero
nth4 (x ∷ y ∷ z ∷ []) = zero
nth4 (x ∷ y ∷ z ∷ w ∷ xs) = w

abbrev take : ℕ → List ℕ → List ℕ
take zero xs = []
take (suc n) [] = []
take (suc n) (x ∷ xs) = x ∷ take n xs

abbrev ekat : List ℕ → ℕ → List ℕ
ekat [] n = []
ekat (x ∷ xs) zero = []
ekat (x ∷ xs) (suc n) = x ∷ ekat xs n

abbrev map : (a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → mapid S ≡ a ∷ mapid S
map a S e = simp e refl

abbrev with-an-argument : (a : ℕ) (S W : List ℕ) (e : S ≡ a ∷ S) → S ++ W ≡ a ∷ (S ++ W)
with-an-argument a S W e = simp e refl

abbrev two-deep : (a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → len (mapid S) ≡ suc (len (mapid S))
two-deep a S e = simp e refl

abbrev once : (P : List ℕ → Type 0) (a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) (h : P (a ∷ mapid S)) → P (mapid S)
once P a S e h = simp e h

abbrev once-by-rw : (P : List ℕ → Type 0) (a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) (h : P (a ∷ mapid S)) → P (mapid S)
once-by-rw P a S e h = rw e h

abbrev fourth : (a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → nth4 S ≡ a
fourth a S e = simp e refl

abbrev under-tails : (a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → hd (tl (tl (tl (tl (mapid S))))) ≡ a
under-tails a S e = simp e refl

abbrev take-3 : (a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → take (suc (suc (suc zero))) S ≡ a ∷ a ∷ a ∷ []
take-3 a S e = simp e refl

abbrev take-4 : (a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → take (suc (suc (suc (suc zero)))) S ≡ a ∷ a ∷ a ∷ a ∷ []
take-4 a S e = simp e refl

abbrev list-first : (a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → ekat S (suc (suc (suc zero))) ≡ a ∷ a ∷ a ∷ []
list-first a S e = simp e refl

abbrev list-first-2 : (a : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → ekat S (suc (suc zero)) ≡ a ∷ a ∷ []
list-first-2 a S e = simp e refl

abbrev last : ℕ → ℕ → List ℕ → ℕ
last zero y l = y
last (suc n) y [] = y
last (suc n) y (x ∷ l) = last n x l

abbrev last-9 : (a b : ℕ) (S : List ℕ) (e : S ≡ a ∷ S) → last (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) b S ≡ a
last-9 a b S e = simp e refl
"
    );
    with(&src, |c| {
        for n in [
            "once-by-rw",
            "fourth",
            "under-tails",
            "take-3",
            "take-4",
            "list-first-2",
            "last-9",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        for n in ["map", "with-an-argument", "two-deep", "once", "list-first"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::RewriteUndetermined)),
                "{n}: {m}"
            );
            assert!(m.contains("by a rule of thumb, without proof"), "{n}: {m}");
        }
    });
}

/// Nothing but the task's limits ends the rounds of equations that go on for ever in a way that is not seen. The refusal
/// there says how many rounds were made, names the equations of the last, and says what to do with such an equation.
#[test]
fn equations_that_go_on_for_ever_unseen_end_at_the_step_limit_and_are_named() {
    // (Two equations that feed one another, and each round rewrites another term than the last. Neither holds an instance of its own
    // side.)
    let prelude = (PROGRAMS.split("-- one lemma, one place").next()).expect("the prelude");
    let src = format!(
        "{prelude}
ever4 : (f g : ℕ → ℕ) (ping : (x : ℕ) → f x ≡ g (suc x)) (pong : (x : ℕ) → g x ≡ f (suc x)) (n : ℕ) → f n ≡ f n
ever4 f g ping pong n = simp (ping, pong) refl
"
    );
    let c = antt_terms::with_large_stack(move |_| {
        check_file_with(
            &src,
            CheckOptions::under(
                antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED)
                    .with_max_steps(100_000),
            ),
        )
    });
    let (s, _, m) = verdict(&c, "ever4");
    assert_eq!(s, Status::Rejected, "{m}");
    assert!(
        m.contains("stopped at the step limit")
            && m.contains("it stopped while deciding where the equations of `simp`'s list")
            && m.contains("round(s), the last by `p")
            && m.contains("go on for ever, and only a limit ends them"),
        "{m}"
    );
}

/// A law that permutes its variables is applied only where that makes the term smaller, also where the entry applies it to
/// a call that holds an implicit argument. That argument is a metavariable, solved, which stands for its solution. (Otherwise
/// the law counts as no permutation and is applied until the step limit.) In `sorted` the law would not make the goal
/// smaller, so the form is refused. In `unsorted` it is applied once, which leaves `sorted`'s goal. The
/// refusal quotes the entry whole, with the bracket that ends it.
///
/// A `where`-bound function is a solved metavariable too, but a definition: it is held as it is written. So `wdbl m ≡ m + m`
/// is no permutation, and is applied (`unfolds`), while `g a b ≡ g b a` is one (`swaps`). In `both` the implicit argument of
/// `tk-swap p` stands for a call of a `where`-bound function, on either side.
#[test]
fn a_law_is_seen_to_permute_through_an_implicit_argument_and_a_where_bound_function() {
    let prelude = (PROGRAMS.split("-- one lemma, one place").next()).expect("the prelude");
    let src = format!(
        "{prelude}
record Comm (G : Type 0) : Type 0 where
  mul : G → G → G
  swap : (a b c : G) → mul a (mul b c) ≡ mul b (mul a c)

abbrev same : {{G : Type 0}} → Comm G → Comm G
same S = S

abbrev law : {{G : Type 0}} (S : Comm G) (a b c : G) → S.mul a (S.mul b c) ≡ S.mul b (S.mul a c)
law S = S.swap

abbrev sorted : (N : Comm ℕ) (Q : ℕ → Type 0) (a b c : ℕ) → Q ((same N).mul a ((same N).mul b c))
sorted N Q a b c = simp (law (same N)) ?

abbrev unsorted : (N : Comm ℕ) (Q : ℕ → Type 0) (a b c : ℕ) → Q ((same N).mul b ((same N).mul a c))
unsorted N Q a b c = simp (law (same N)) ?

abbrev unfolds : (Q : ℕ → Type 0) (k : ℕ) → Q (k + k) → Q (k + k)
unfolds Q k q = go
  where
    wdbl : ℕ → ℕ
    wdbl m = m + m
    wdbl-def : (m : ℕ) → wdbl m ≡ m + m
    wdbl-def m = refl
    go : Q (wdbl k)
    go = simp wdbl-def q

abbrev swaps : (Q : ℕ → Type 0) (j k : ℕ) → Q (j + k) → Q (j + k)
swaps Q j k q = q
  where
    g : ℕ → ℕ → ℕ
    g a b = a + b
    go : ((a b : ℕ) → g a b ≡ g b a) → Q (g j k)
    go c = simp c ?

data W (n : ℕ) : Type 0 where
  w : W n

abbrev Tk : {{n : ℕ}} → W n → ℕ → ℕ → ℕ
Tk x a b = zero

abbrev tk-swap : {{n : ℕ}} (x : W n) (a b : ℕ) → Tk x a b ≡ Tk x b a
tk-swap x a b = refl

abbrev both : (Q : ℕ → Type 0) (j k : ℕ) → Q zero → Q zero
both Q j k q = q
  where
    h : ℕ → ℕ
    h m = m + zero
    go : (p : W (h k)) → Q (Tk p j k) → Q (Tk p k j)
    go p r = simp (tk-swap p) r
"
    );
    with(&src, |c| {
        let (s, k, m) = verdict(c, "sorted");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
        assert!(
            m.contains("`law (same N)` permutes or repeats its variables"),
            "{m}"
        );
        let d = (c.decls.iter().find(|d| d.name == "unsorted")).expect("reported");
        assert!(d.errors.is_empty(), "{:?}", d.errors);
        let left = &d.goals[0].goal.as_ref().expect("a goal").glued;
        assert!(
            left.contains(".mul a (") && left.ends_with(".mul b c))"),
            "{left}"
        );
        let (s, _, m) = verdict(c, "unfolds");
        assert_eq!(s, Status::Admitted, "{m}");
        let (s, k, m) = verdict(c, "swaps");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
        assert!(m.contains("`c` permutes or repeats its variables"), "{m}");
        let (s, _, m) = verdict(c, "both");
        assert_eq!(s, Status::Admitted, "{m}");
    });
}

/// A round has no endpoint, so it skips nothing: a closed instance is found under a face as it is under none.
#[test]
fn a_closed_instance_under_a_face_is_found() {
    let src = "\
infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

data Seg : Type 0 where
  l : Seg
  r : Seg
  seg : (i : 𝕀) → Seg [ i = 0 ↦ l | i = 1 ↦ r ]

abbrev l≡r : l ≡ r
l≡r = λ i. seg i

abbrev under-a-face : (i : 𝕀) (P : ([ i = 0 ] → Seg) → Type 0) → P ([ i = 0 ↦ r ]) → P ([ i = 0 ↦ l ])
under-a-face i P h = simp l≡r h

abbrev under-none : (P : Seg → Type 0) → P r → P l
under-none P h = simp l≡r h

abbrev by-rw : (i : 𝕀) (P : ([ i = 0 ] → Seg) → Type 0) → P ([ i = 0 ↦ r ]) → P ([ i = 0 ↦ l ])
by-rw i P h = rw l≡r h

abbrev left-one : (i : 𝕀) (P : ([ i = 0 ] → Seg) → Seg → Type 0) → P ([ i = 0 ↦ l ]) r → P ([ i = 0 ↦ l ]) l
left-one i P h = simp l≡r h
";
    with(src, |c| {
        for n in ["under-a-face", "under-none", "by-rw"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        // (both are rewritten, so an `h` that keeps the one under the face does not fit)
        let (s, k, m) = verdict(c, "left-one");
        assert_eq!((s, k), (Status::Rejected, Some(EK::TypeMismatch)), "{m}");
    });
}

/// The instance in scope is not the goal's: the refusal says how to give the other, also beside a name that does not unfold.
#[test]
fn where_the_goal_has_another_instance_the_refusal_says_to_write_it() {
    let src = "infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

data N : Type 0 where
  z : N
  s : N → N

record Mon (A : Type 0) : Type 0 where
  e : A

instance abbrev mp : Mon N
mp = record { e = z }

abbrev mx : Mon N
mx = record { e = s z }

size : {A : Type 0} → (A → A) → N
size f = z

map-e : {A : Type 0} ⦃m : Mon A⦄ → size (λ (x : A). m.e) ≡ z
unfolding size
map-e = λ _. z

other : N → N
other n = n

ruleset both = (map-e, other)

alone : (P : N → Type 0) → P z → P (size (λ x. mx.e))
alone P h = simp map-e h

beside : (P : N → N → Type 0) → P z (other z) → P (size (λ x. mx.e)) (other z)
beside P h = simp both h

written : (P : N → N → Type 0) → P z (other z) → P (size (λ x. mx.e)) (other z)
written P h = simp (map-e ⦃m = mx⦄) h

listed : (P : N → N → Type 0) → P z (other z) → P (size (λ x. mx.e)) (other z)
listed P h = simp (map-e, mx) h
";
    with(src, |c| {
        for n in ["alone", "beside"] {
            let d = c.decls.iter().find(|d| d.name == n).expect("a report");
            let told = d.errors[0].message.to_string();
            assert!(told.contains("or the goal has another, write it"), "{told}");
        }
        for n in ["written", "listed"] {
            assert_eq!(verdict(c, n).0, Status::Admitted, "{n}");
        }
    });
}

/// An entry that is no equation that `simp` can apply (a function whose type ends in no path; one whose side is a bare
/// variable) is a given. If it fills no argument either, a note says so.
#[test]
fn an_entry_that_does_nothing_is_told() {
    with(PROGRAMS, |c| {
        let d = (c.decls.iter().find(|d| d.name == "s39")).expect("declared");
        assert!(
            (d.notes.iter()).any(|(_, m)| m
                .contains("`simp` made no use of `d`, `x`: what is named there is no equation")),
            "{:?}",
            d.notes
        );
        for n in ["s42", "s43", "s44"] {
            let d = (c.decls.iter().find(|d| d.name == n)).expect("declared");
            assert!(
                (d.notes.iter()).any(|(_, m)| m.contains("`simp` made no use of `d`")),
                "{n}: {:?}",
                d.notes
            );
        }
        for n in ["s37", "s38", "s41"] {
            let d = (c.decls.iter().find(|d| d.name == n)).expect("declared");
            assert!(
                !d.notes.iter().any(|(_, m)| m.contains("made no use of")),
                "{n}: {:?}",
                d.notes
            );
        }
    });
}

/// What a call of `simp` used is shown at the tactic's name, where it is asked for (hover, `antt info`): the entries that were
/// used, in the list's order, with a set's members in the place of the set's name. An idle member and an idle entry are left
/// out; a `←`, a given that filled an argument, a fact that proved a side condition and a definition to open are kept. And a call with the list that is shown is admitted too, and uses all of it.
#[test]
fn what_simp_used_is_shown_at_its_name() {
    let prelude = &PROGRAMS[..PROGRAMS
        .find("-- one lemma, one place")
        .expect("the prelude's end")];
    let lemmas = "
abbrev dbl : ℕ → ℕ
dbl n = n + n

data Pos : ℕ → Type 0 where
  pos : (n : ℕ) → Pos (suc n)

pos-suc : (n : ℕ) → Pos (suc n)
pos-suc n = pos n

ruleset Arith = (+-zero, +-suc, pos-suc)
";
    let call = |list: &str| {
        format!(
            "{prelude}{lemmas}
abbrev t : (f g : ℕ → ℕ) (e : (n : ℕ) → Pos n → g n ≡ n) (idle : (n : ℕ) → f (f n) ≡ n) (k : ℕ) → f (g (suc k) + zero) ≡ f (suc k)
t f g e idle k = simp {list} refl
"
        )
    };
    let other = |list: &str| {
        format!(
            "{prelude}{lemmas}
abbrev t : (f : ℕ → ℕ → ℕ) (g : ℕ → ℕ) (e : (n : ℕ) → Pos n → g n ≡ n) (m k n : ℕ) (h : Pos m) (spare : Pos k) → f (g m) (suc (k + n)) ≡ f m (k + suc n)
t f g e m k n h spare = simp {list} refl
"
        )
    };
    let shown = |src: String| {
        antt_terms::with_large_stack(move |_| {
            let opts = CheckOptions {
                record_info: true,
                ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
            };
            let c = check_file_with(&src, opts);
            let (s, _, m) = verdict(&c, "t");
            assert_eq!(s, Status::Admitted, "{m}");
            let note =
                (c.info.iter().find(|i| i.ty.starts_with("`simp`: "))).expect("what simp used");
            assert_eq!(
                &src[note.span.start as usize..note.span.end as usize],
                "simp"
            );
            note.ty.clone()
        })
    };
    let first = shown(call("(idle, Arith, e)"));
    assert!(
        first.ends_with("3 of the 5 entries of its list were used (each member of a set counts as an entry): `(+-zero, pos-suc, e)`"),
        "{first}"
    );
    // (a member that a variable hides at the call is not written bare)
    let hidden = shown(call("(idle, Arith, e)").replace("idle", "pos-suc"));
    assert!(!hidden.contains("(+-zero, pos-suc, e)"), "{hidden}");
    let again = shown(call("(+-zero, pos-suc, e)"));
    assert!(again.contains("3 of the 3 entries"), "{again}");
    let first = shown(other("(e, h, spare, ← +-suc, dbl)"));
    assert!(
        first.contains("4 of the 5 entries") && first.ends_with("`(e, h, ← +-suc, dbl)`"),
        "{first}"
    );
    let again = shown(other("(e, h, ← +-suc, dbl)"));
    assert!(again.contains("4 of the 4 entries"), "{again}");
    // (`e` fits `h a`, on which the type of `v` depends, so the kernel refuses the goal rewritten there and the place is left
    // alone: `e` holds it all the same, and so does the given that filled `e`'s argument)
    let held = shown(format!(
        "{prelude}{lemmas}
abbrev t : (U : ℕ → Type 0) (T : (m : ℕ) → U m → ℕ → Type 0) (h : ℕ → ℕ) (e : (x : ℕ) → Pos x → h x ≡ x) (a n : ℕ) (hp : Pos a) (v : U (h a)) → T (h a) v n → T (h a) v (n + zero)
t U T h e a n hp v x = simp (+-zero, e, hp) x
"
    ));
    assert!(held.ends_with("`(+-zero, e, hp)`"), "{held}");
}

/// At a place `simp` tries only the equations that the index by head gives it. With the index set aside, every program above and the two accept
/// fixtures give the same verdicts, words and terms, for more steps.
#[test]
fn the_index_passes_over_nothing_that_fits() {
    let texts = [
        PROGRAMS,
        include_str!("../../../../fixtures/surface/accept/core/Simp.antt"),
        include_str!("../../../../fixtures/surface/accept/core/SimpSet.antt"),
    ];
    for text in texts {
        let [indexed, not] = [false, true].map(|every| {
            antt_terms::with_large_stack(move |stack| {
                crate::session::hooks::EVERY_EQUATION_IS_TRIED.set(every);
                let c = check_file(text, stack);
                crate::session::hooks::EVERY_EQUATION_IS_TRIED.set(false);
                let printer = antt_text::print::Printer::of(&c.globals, stack);
                let bodies = (c.globals.defs().iter().flatten()).filter_map(|d| {
                    Some(format!(
                        "{} = {}",
                        d.name,
                        printer.term(&[], d.body.term()?)
                    ))
                });
                let said = c
                    .decls
                    .iter()
                    .map(|d| format!("{:?} {:?}", verdict(&c, &d.name), d.notes));
                let steps: u64 = c.decls.iter().map(|d| d.steps.elaboration).sum();
                (Vec::from_iter(said.chain(bodies)), steps)
            })
        });
        (indexed.0.iter().zip(&not.0)).for_each(|(a, b)| assert_eq!(a, b));
        assert!(
            indexed.0.len() == not.0.len() && indexed.1 < not.1,
            "{} and {} steps",
            indexed.1,
            not.1
        );
    }
}

/// `simp` asks whether a rewrite would leave its place as it is written, and reads the place back for that as a graph.
/// How a λ is written turns on the type at its place: `λ p. p 0` is `λ p. a` where `p : a ≡ b`, and `λ p. id a` where
/// `p : id a ≡ b`. Here ONE λ, bound by a `let`, stands at both types. A read-back that wrote a node of the store as it was read at its first
/// place gave `λ p. a` twice. So the first text's rewrite counted as no step and a right proof was refused, and the second's, which is no
/// step, was made. In the third the two types are one.
#[test]
fn whether_a_rewrite_is_a_step_does_not_turn_on_what_the_store_shares() {
    let head = "infix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n\
                ◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]\n\n\
                abbrev id : {A : Type 0} → A → A\nid x = x\n\n";
    let shared = "(let l : (a ≡ b) → A = λ p. p 0 in F l (G l))";
    let text = |name: &str, g: &str, left: &str, right: &str, goal: &str| {
        format!(
            "{name} : (A : Type 0) (a b : A) (F : ((a ≡ b) → A) → A → A) (G : (({g} ≡ b) → A) → A) (P : A → Type 0)\n    \
             (e : {left} ≡ {right}) (x : P ({right})) → P {goal}\n{name} A a b F G P e x = simp e x\n\n"
        )
    };
    let twice = "F (λ p. p 0) (G (λ p. p 0))";
    let no_step = format!(
        "no-step : (A : Type 0) (a b : A) (F : ((a ≡ b) → A) → A → A) (G : ((id a ≡ b) → A) → A) (P : A → Type 0)\n    \
         (e : F (λ _. a) (G (λ _. id a)) ≡ {shared}) (x : P (F (λ _. a) (G (λ _. id a))))\n    \
         → P (F (λ _. a) (G (λ _. id a)))\nno-step A a b F G P e x = simp e x\n\n"
    );
    // The same further in: the λ's body is a stuck call on its variable; the λ is a record's field; and it stands under a stuck call whose head
    // is bound by another shared λ, which is itself read at two types.
    let further_in = "\
a-call-on-its-variable : (A : Type 0) (a b : A) (H : A → A) (F : ((a ≡ b) → A) → A → A) (G : ((id a ≡ b) → A) → A) (P : A → Type 0)
    (e : F (λ p. H (p 0)) (G (λ p. H (p 0))) ≡ F (λ _. H a) (G (λ _. H a))) (x : P (F (λ _. H a) (G (λ _. H a))))
  → P (let l : (a ≡ b) → A = λ p. H (p 0) in F l (G l))
a-call-on-its-variable A a b H F G P e x = simp e x

no-step-at-a-call : (A : Type 0) (a b : A) (H : A → A) (F : ((a ≡ b) → A) → A → A) (G : ((id a ≡ b) → A) → A) (P : A → Type 0)
    (e : F (λ _. H a) (G (λ _. H (id a))) ≡ (let l : (a ≡ b) → A = λ p. H (p 0) in F l (G l)))
    (x : P (F (λ _. H a) (G (λ _. H (id a))))) → P (F (λ _. H a) (G (λ _. H (id a))))
no-step-at-a-call A a b H F G P e x = simp e x

in-a-record : (A : Type 0) (a b : A) (F : (((a ≡ b) → A) × A) → A → A) (G : (((id a ≡ b) → A) × A) → A) (P : A → Type 0)
    (e : F ((λ p. p 0) , a) (G ((λ p. p 0) , a)) ≡ F ((λ _. a) , a) (G ((λ _. a) , a))) (x : P (F ((λ _. a) , a) (G ((λ _. a) , a))))
  → P (let r : ((a ≡ b) → A) × A = ((λ p. p 0) , a) in F r (G r))
in-a-record A a b F G P e x = simp e x

under-a-bound-head : (A : Type 0) (a b : A) (F : ((((a ≡ b) → A) → A) → A) → A → A) (G : ((((id a ≡ b) → A) → A) → A) → A)
    (P : A → Type 0) (e : F (λ g. g (λ p. p 0)) (G (λ g. g (λ p. p 0))) ≡ F (λ g. g (λ _. a)) (G (λ g. g (λ _. a))))
    (x : P (F (λ g. g (λ _. a)) (G (λ g. g (λ _. a)))))
  → P (let l : (a ≡ b) → A = λ p. p 0 in let m : (((a ≡ b) → A) → A) → A = λ g. g l in F m (G m))
under-a-bound-head A a b F G P e x = simp e x
";
    let src = format!(
        "{head}{}{no_step}{}{further_in}",
        text("a-step", "id a", twice, "F (λ _. a) (G (λ _. a))", shared),
        text("one-type", "a", twice, "F (λ _. a) (G (λ _. id a))", shared),
    );
    with(&src, |c| {
        for n in [
            "a-step",
            "one-type",
            "a-call-on-its-variable",
            "in-a-record",
            "under-a-bound-head",
        ] {
            let (s, _, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {m}");
        }
        for n in ["no-step", "no-step-at-a-call"] {
            let (s, k, m) = verdict(c, n);
            let refused = (Status::Rejected, Some(EK::RewriteNoOccurrence));
            assert_eq!((s, k), refused, "{n}: {m}");
        }
    });
}

/// The matcher holds the type of what it has noted for a variable against the variable's own. Where the walk does not know a
/// λ's type, as in a `V` type's equivalence, it binds the λ's variable at `Pretype`, which is no type: the question is skipped. Were `Pretype` held
/// against `ℕ`, `g x` would be passed over in the equivalence's first field and rewritten in `pf`'s argument, and the kernel would refuse the line.
#[test]
fn of_a_variable_that_the_walk_bound_at_no_type_no_type_is_asked() {
    let src = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n\
               ◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]\n\n\
               t : (c g : ℕ → ℕ) (h : (y : ℕ) → g y ≡ y) (pf : (f : ℕ → ℕ) (b : ℕ) → Prim.IsContr (Prim.Fiber ℕ ℕ f b))\n    \
               (P : Type 0 → Type 0) (i : 𝕀) (u : P (V i ℕ ℕ (λ x. c x, pf (λ x. c x))))\n  \
               → P (V i ℕ ℕ (λ x. c (g x), pf (λ x. c (g x))))\nt c g h pf P i u = simp h u\n";
    with(src, |c| {
        let (s, _, m) = verdict(c, "t");
        assert_eq!(s, Status::Admitted, "{m}");
    });
}

/// What `simp` builds binds a value that stands twice by a `let`, at the value's type. That type is no part of the goal's
/// tree. Here the call stands under a λ whose variables' types hold an unknown, `{A}` or the level `{ℓ}`, which only the last argument settles, and
/// the goal mentions neither. A `let` at `A` would bring the unknown into the line, and the in-task kernel would refuse a right proof. The shared
/// value stands in an equation's argument, and in a part that `simp`, or `rw`, leaves alone. (At an open level the kernel takes the line either way.)
#[test]
fn a_let_is_given_no_type_that_is_still_open() {
    let z = (0..24).fold("x".to_string(), |t, _| format!("sc ({t})"));
    let twice = |ty: &str| format!("(let z : {ty} = {z} in sep (q z) (q z))");
    let over = |ty: &str| format!("(sc : {ty} → {ty}) (x : {ty}) (q : {ty} → Pr)");
    let src = format!(
        "data N : Type 0 where\n  n0 : N\n\ninfix 4 ◌≡◌\nabbrev ◌≡◌ {{ℓ}} : {{A : Type ℓ}} → A → A → Type ℓ\n\
         ◌≡◌ {{A = A}} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]\n\n\
         mod _ (Pr : Type 0) (a : Pr) (g : Pr → Pr) (sep : Pr → Pr → Pr) (R : Pr → Type 0) (R₂ : Pr → Pr → Type 0)\n    \
         (h : (x : Pr) → g x ≡ x) (h₀ : g a ≡ a)\n    \
         (k₁ : {n} → R {at_n})\n    (k₂ : {n} → R₂ a {at_n})\n    (k₃ : {u} → R {at_u}) where\n\n  \
         i₁ : {{A : Type 0}} → ({a_} → R (g {at_a})) → Pr\n  i₁ f = a\n\n  \
         i₂ : {{A : Type 0}} → ({a_} → R₂ (g a) {at_a}) → Pr\n  i₂ f = a\n\n  \
         i₃ {{ℓ}} : ({l} → R (g {at_l})) → Pr\n  i₃ f = a\n\n  \
         in-an-argument : Pr\n  in-an-argument = i₁ (λ sc x q. simp h (k₁ sc x q))\n\n  \
         in-what-is-left-alone : Pr\n  in-what-is-left-alone = i₂ (λ sc x q. simp h₀ (k₂ sc x q))\n\n  \
         by-rw : Pr\n  by-rw = i₂ (λ sc x q. rw h₀ (k₂ sc x q))\n\n  \
         at-an-open-level : Pr\n  at-an-open-level = i₃ (λ sc x q. simp h (k₃ sc x q))\n",
        n = over("N"),
        at_n = twice("N"),
        u = over("Type 0"),
        at_u = twice("Type 0"),
        a_ = over("A"),
        at_a = twice("A"),
        l = over("Type ℓ"),
        at_l = twice("Type ℓ"),
    );
    with(&src, |c| {
        for n in [
            "in-an-argument",
            "in-what-is-left-alone",
            "by-rw",
            "at-an-open-level",
        ] {
            let (s, _, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {m}");
        }
    });
}

/// Each time an equation has fitted at a place, `simp` reads back what stood there, what the equation makes of it and the equation's side, to ask
/// whether that is a step and, of a law that permutes its variables, whether it makes the term smaller. What it has read and counted is kept:
/// the places of a chain of one operator overlap almost wholly. The text has
/// three laws of `bitXor` over terms in which `xtime` is opened three deep, with unary numbers, so that 256, 128 and 27
/// are towers of `suc` and a place has over a thousand nodes. If each fit reads its place three times and counts it twice, the call takes 49 million
/// steps, and it is refused at its 10,000,000.
#[test]
fn what_a_call_has_read_back_and_counted_is_kept() {
    let src = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  true : Bool
  false : Bool

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

abbrev cond : Bool → ℕ → ℕ → ℕ
cond true x y = x
cond false x y = y

-- (what these compute does not matter here: each is stuck on a variable)
abbrev double : ℕ → ℕ
double zero = zero
double (suc n) = suc (suc (double n))

abbrev rem : ℕ → ℕ → ℕ
rem zero m = zero
rem (suc n) m = rem n m

abbrev leb : ℕ → ℕ → Bool
leb zero n = true
leb (suc m) zero = false
leb (suc m) (suc n) = leb m n

abbrev bitXor : ℕ → ℕ → ℕ
bitXor zero b = b
bitXor (suc a) b = bitXor a b

unfoldable xtime : ℕ → ℕ
xtime b = bitXor (rem (double b) 256) (cond (leb 128 b) 27 zero)

unfoldable by9 : ℕ → ℕ
unfolding xtime
by9 b = bitXor (xtime (xtime (xtime b))) b

unfoldable by13 : ℕ → ℕ
unfolding xtime
by13 b = bitXor (bitXor (xtime (xtime (xtime b))) (xtime (xtime b))) b

t : (xor-assoc : (a b c : ℕ) → bitXor (bitXor a b) c ≡ bitXor a (bitXor b c)) (xor-comm : (a b : ℕ) → bitXor a b ≡ bitXor b a)
    (xor-left-comm : (a b c : ℕ) → bitXor a (bitXor b c) ≡ bitXor b (bitXor a c)) (a b : ℕ)
  → bitXor (bitXor a b) (bitXor (xtime (xtime a)) (bitXor (xtime (xtime (xtime a))) (xtime (xtime (xtime b))))) ≡ bitXor (by13 a) (by9 b)
unfolding by13 by9
t xor-assoc xor-comm xor-left-comm a b = simp (xor-assoc, xor-comm, xor-left-comm) refl
"#;
    with(src, |c| {
        let (s, _, m) = verdict(c, "t");
        assert_eq!(s, Status::Admitted, "{m}");
        let d = c.decls.iter().find(|d| d.name == "t").expect("t");
        // last measured: 4,375,018 elaboration steps, 964,119 of the kernel's
        assert!(
            d.steps.elaboration <= 6_200_000,
            "`t` took {} elaboration steps (bound 6,200,000; 4,791,745 when set)",
            d.steps.elaboration
        );
    });
}

const ONE_VALUE_UNDER_TWO_FACES: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n\
               ◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]\n\n\
               abbrev Tg : (j : 𝕀) (G : ([ (j = 0) ∨ (j = 1) ] → ℕ) → ℕ) (n : ℕ) → ℕ\nTg j G n = G ([ j = 0 ↦ n | j = 1 ↦ n ])\n\n\
               t : (a b c c' : ℕ) (g : ℕ → ℕ) (p : a ≡ b) (e1 : c ≡ c' → g a ≡ c) (e3 : g a ≡ g a) (e2 : g b ≡ g a) (j : 𝕀)\n    \
               (G : ([ (j = 0) ∨ (j = 1) ] → ℕ) → ℕ) (P : ℕ → Type 0) (w : (i : 𝕀) → P (G ([ j = 0 ↦ g a | j = 1 ↦ g a ])) [ ])\n  \
               → (i : 𝕀) → P (Tg j G (g (p j))) [ ]\nt a b c c' g p e1 e3 e2 j G P w = simp (e1, e3, e2) w\n";

/// What is kept of a read-back is kept by where the place stands: the walk, its branch, its context's dimensions. One value,
/// `g (p j)`, stands under the faces `j = 0` and `j = 1`, where it reads back to `g a` and to `g b`. At the first, `e1` fits, and its side condition
/// `c ≡ c'` is put to rounds of its own, which fail; then `e3` fits. If those rounds left their own last place behind as the place at hand, `e3`'s
/// reading would be kept for the second face, `g b` would be taken for `g a` there, and `e2` would be passed over as no step.
#[test]
fn what_is_kept_of_a_read_back_is_kept_by_where_the_place_stands() {
    with(ONE_VALUE_UNDER_TWO_FACES, |c| {
        let (s, _, m) = verdict(c, "t");
        assert_eq!(s, Status::Admitted, "{m}");
    });
}

/// For the tests of `Spent::tactic_calls`: a dear call, `DEAR`, of some 10,000 steps, and a cheap one, `CHEAP`.
const CALLS_HEAD: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n\
     ◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]\n\nabbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a\nrefl {a = a} = λ _. a\n\n";
const LAWS: &str = "(f : ℕ → ℕ → ℕ) (ac : (a b c : ℕ) → f (f a b) c ≡ f a (f b c)) (cm : (a b : ℕ) → f a b ≡ f b a)\n    \
     (lc : (a b c : ℕ) → f a (f b c) ≡ f b (f a c)) (a b p q r : ℕ)";
const DEAR_GOAL: &str = "(f (f (f a b) (f p q)) (f (f r a) (f b (f p (f q r)))) ≡ f (f (f r q) (f p (f b a))) (f (f r q) (f p (f b a))))";
const DEAR: &str = "simp (ac, cm, lc) refl";
const CHEAP: &str = "simp cm refl";

/// The rows of `Spent::tactic_calls` of the declaration `n`: where each call begins, the text that stands there, and its steps.
fn calls_told(src: &str, c: &Checked, n: &str) -> Vec<(u32, &'static str, u64)> {
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    let spent = d
        .spent
        .as_ref()
        .unwrap_or_else(|| panic!("{n}: a task of 10,000 steps or more"));
    (spent.tactic_calls.iter())
        .map(|it| {
            let at = it.at;
            assert_eq!(it.tactic, "simp");
            let text = &src[at.start as usize..at.end as usize];
            let which = [DEAR, CHEAP].into_iter().find(|call| *call == text);
            (
                at.start,
                which.unwrap_or_else(|| panic!("{n}: a row at {text:?}")),
                it.steps,
            )
        })
        .collect()
}

/// A call of the text has one row, though it is run more than once in a task: a clause with a pattern is read twice (matches §13).
#[test]
fn a_call_of_the_text_has_one_row() {
    let src = format!(
        "{CALLS_HEAD}t : {LAWS} (n : ℕ)\n  → (f a b ≡ f b a) × {DEAR_GOAL}\n\
         t f ac cm lc a b p q r zero = ({CHEAP} , {DEAR})\nt f ac cm lc a b p q r (suc n) = ({CHEAP} , {DEAR})\n"
    );
    with(&src.clone(), move |c| {
        assert_eq!(verdict(c, "t").0, Status::Admitted, "{}", verdict(c, "t").2);
        let rows = calls_told(&src, c, "t");
        let texts: Vec<&str> = rows.iter().map(|r| r.1).collect();
        assert_eq!(texts, [DEAR, DEAR, CHEAP, CHEAP]);
        let mut places: Vec<u32> = rows.iter().map(|r| r.0).collect();
        places.sort();
        places.dedup();
        assert_eq!(places.len(), 4, "{rows:?}");
    });
}

/// At most five rows, the dearest first. A call in the header of a `mod _` round the declaration has none.
#[test]
fn five_calls_are_told_and_none_of_a_header() {
    let src = format!(
        "{CALLS_HEAD}data W (A : Type 0) (x : A) : Type 0 where\n  w : W A x\n\n\
         mod _ {LAWS} (e : W {DEAR_GOAL} ({DEAR})) where\n  \
         t : (f a b ≡ f b a) × (f a p ≡ f p a) × (f a q ≡ f q a) × (f a r ≡ f r a) × (f b p ≡ f p b) × {DEAR_GOAL}\n  \
         t = ({CHEAP} , {CHEAP} , {CHEAP} , {CHEAP} , {CHEAP} , {DEAR})\n"
    );
    with(&src.clone(), move |c| {
        assert_eq!(verdict(c, "t").0, Status::Admitted, "{}", verdict(c, "t").2);
        let rows = calls_told(&src, c, "t");
        let texts: Vec<&str> = rows.iter().map(|r| r.1).collect();
        assert_eq!(texts, [DEAR, CHEAP, CHEAP, CHEAP, CHEAP]);
        let body = src.find("  t = ").expect("the body") as u32;
        assert!(
            rows.iter().all(|r| r.0 > body),
            "a call of the header is told: {rows:?}"
        );
    });
}

/// A declaration that is refused, or stops at a limit, is run once more for its words. The row of a call stays, with its steps.
#[test]
fn a_run_that_only_prints_leaves_the_calls_that_were_told() {
    let src = format!(
        "{CALLS_HEAD}abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\n\
         abbrev big : ℕ\nbig = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero))))))))))))))))\n\n\
         data P : ℕ → Type 0 where\n  mk : (n : ℕ) → P n\n\nabbrev have : P big\nhave = mk big\n\n\
         t : {LAWS}\n  → {DEAR_GOAL} × P (suc big)\nt f ac cm lc a b p q r = ({DEAR} , (let h : P (suc big) = have in h))\n"
    );
    let told = |max_steps: Option<u64>| {
        let src = src.clone();
        antt_terms::with_large_stack(move |_| {
            let limits = antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED);
            let under = CheckOptions::under(max_steps.map_or(limits, |n| limits.with_max_steps(n)));
            let c = check_file_with(&src, under);
            let (status, _, said) = verdict(&c, "t");
            assert_eq!(status, Status::Rejected, "{said}");
            (calls_told(&src, &c, "t"), said)
        })
    };
    let (whole, _) = told(None);
    let [(_, DEAR, steps)] = whole[..] else {
        panic!("one call, one row: {whole:?}");
    };
    assert!(steps > 5_000, "{whole:?}");
    let (stopped, said) = told(Some(30_000));
    assert!(said.contains("stopped at the step limit"), "{said}");
    assert!(
        matches!(stopped[..], [(at, DEAR, took)] if at == whole[0].0 && took.abs_diff(steps) < steps / 20),
        "{stopped:?}"
    );
}

/// With the index a round costs no more for the equations that fit nowhere: 200 idle lemmas in the list add what it
/// costs to open them, once, and nothing for each further round.
#[test]
fn idle_equations_cost_nothing_at_a_place() {
    let mut src = PROGRAMS[..PROGRAMS
        .find("-- one lemma, one place")
        .expect("the prelude's end")]
        .to_string();
    for i in 0..200 {
        src.push_str(&format!(
            "\nabbrev f{i} : ℕ → ℕ\nf{i} zero = zero\nf{i} (suc n) = suc (f{i} n)\n\nabbrev l{i} : (n : ℕ) → f{i} n ≡ n\nl{i} zero = refl\nl{i} (suc n) = ap suc (l{i} n)\n"
        ));
    }
    let all: Vec<String> = (0..200).map(|i| format!("l{i}")).collect();
    src.push_str(&format!("\nruleset Big = ({})\n", all.join(", ")));
    src.push_str(
        "\nabbrev one-round : (g : ℕ → ℕ) (k : ℕ) → g (f7 k) ≡ g k\none-round g k = simp Big refl\n",
    );
    src.push_str("\nabbrev four-rounds : (g : ℕ → ℕ) (k : ℕ) → g (f0 (f7 (f199 (k + zero)))) ≡ g k\nfour-rounds g k = simp (Big, +-zero) refl\n");
    with(&src, |c| {
        let steps = |n: &str| {
            let d = (c.decls.iter().find(|d| d.name == n)).expect("declared");
            assert_eq!(d.status, Status::Admitted, "{n}: {:?}", d.errors);
            d.steps.elaboration
        };
        let (one, four) = (steps("one-round"), steps("four-rounds"));
        assert!(four < one + 2_000, "one round {one}, four rounds {four}");
    });
}

/// The search for a side condition (spec §4.13, "Side conditions"): hypotheses count though they are not listed; a lemma's premises
/// are proved in turn, three lemmas deep; a function type is entered; a path among the premises is `simp`'s. A lemma that is
/// abstract serves like any other: it is applied, not opened. Where a bound cuts a search short, the refusal says so, and so
/// does a note if the declaration is admitted all the same.
#[test]
fn a_side_condition_is_searched_for() {
    let prelude = &PROGRAMS[..PROGRAMS
        .find("-- one lemma, one place")
        .expect("the prelude's end")];
    let src = format!(
        "{prelude}
infix 4 ◌≤◌
data ◌≤◌ : ℕ → ℕ → Type 0 where
  z≤ : (n : ℕ) → zero ≤ n
  s≤ : (m n : ℕ) → m ≤ n → suc m ≤ suc n

z≤' : (n : ℕ) → zero ≤ n
z≤' n = z≤ n

≤-refl : (n : ℕ) → n ≤ n
≤-refl zero = z≤ zero
≤-refl (suc n) = s≤ n n (≤-refl n)

≤-step : (m n : ℕ) → m ≤ n → m ≤ suc n
≤-step zero n h = z≤ (suc n)
≤-step (suc m) zero h = elim h [ ]
≤-step (suc m) (suc n) (s≤ _ _ h) = s≤ m (suc n) (≤-step m n h)

abbrev max : ℕ → ℕ → ℕ
max zero n = n
max (suc m) zero = suc m
max (suc m) (suc n) = suc (max m n)

max-right : (m n : ℕ) → m ≤ n → max m n ≡ n
max-right zero n h = refl
max-right (suc m) zero h = elim h [ ]
max-right (suc m) (suc n) (s≤ _ _ h) = ap suc (max-right m n h)

two : (f : ℕ → ℕ) (k : ℕ) → f (max k (suc k)) ≡ f (suc k)
two f k = simp (max-right, ≤-step, ≤-refl) refl

three : (f : ℕ → ℕ) (k : ℕ) → f (max k (suc (suc k))) ≡ f (suc (suc k))
three f k = simp (max-right, ≤-step, ≤-refl) refl

four : (f : ℕ → ℕ) (k : ℕ) → f (max k (suc (suc (suc k)))) ≡ f (suc (suc (suc k)))
four f k = simp (max-right, ≤-step, ≤-refl) refl

assumed : (f : ℕ → ℕ) (k n : ℕ) → k ≤ n → f (max k n) ≡ f n
assumed f k n h = simp max-right refl

assumed-function : (f g : ℕ → ℕ) (h : (x : ℕ) → x ≤ g x) (k : ℕ) → f (max k (g k)) ≡ f (g k)
assumed-function f g h k = simp max-right refl

a-step-on-what-is-assumed : (f : ℕ → ℕ) (k n : ℕ) → k ≤ n → f (max k (suc n)) ≡ f (suc n)
a-step-on-what-is-assumed f k n h = simp (max-right, ≤-step) refl

entered : (c : (ℕ → ℕ) → ℕ) (e : (g : ℕ → ℕ) → ((x : ℕ) → zero ≤ g x) → c g ≡ zero) (f g : ℕ → ℕ) → f (c g) ≡ f zero
entered c e f g = simp (e, z≤') refl

a-path-below : (from : (a b : ℕ) → a + zero ≡ b → a ≤ b) (f : ℕ → ℕ) (k : ℕ) → f (max k k) ≡ f k
a-path-below from f k = simp (max-right, +-zero) refl

nothing-fits : (f : ℕ → ℕ) (k n : ℕ) → f (max k n) ≡ f n
nothing-fits f k n = simp (max-right, ≤-refl) refl

round-and-round : (P Q : Type 0) (pq : P → Q) (qp : Q → P) (g : ℕ → ℕ) (e : (n : ℕ) → P → g n ≡ n) (f : ℕ → ℕ) (k : ℕ) → f (g k) ≡ f k
round-and-round P Q pq qp g e f k = simp e refl

many : (T U : Type 0) (t₁ t₂ t₃ t₄ t₅ t₆ : U → T) (u₁ u₂ u₃ u₄ u₅ u₆ : T → U) (g : ℕ → ℕ) (e : (n : ℕ) → T → g n ≡ n) (f : ℕ → ℕ) (k : ℕ) → f (g k) ≡ f k
many T U t₁ t₂ t₃ t₄ t₅ t₆ u₁ u₂ u₃ u₄ u₅ u₆ g e f k = simp e refl

many-below : (T U : Type 0) (t₁ t₂ t₃ t₄ t₅ t₆ : U → T) (u₁ u₂ u₃ u₄ u₅ u₆ : T → U) (g h : ℕ → ℕ) (E2 : (n : ℕ) → T → h n ≡ n) (E1 : (n : ℕ) → h n ≡ n → g n ≡ n) (f : ℕ → ℕ) (k : ℕ) → f (g k) ≡ f k
many-below T U t₁ t₂ t₃ t₄ t₅ t₆ u₁ u₂ u₃ u₄ u₅ u₆ g h E2 E1 f k = simp (E1, E2) refl

-- a premise filled by a given leaves the argument after it to the matcher's second reading
given-then-read : (f g : ℕ → ℕ) (A : Type 0) (R : (ℕ → ℕ) → Type 0) (a : A) (rf : A → (m : ℕ) → R (λ x. x + m)) (e : (n : ℕ) → R (λ x. x + n) → g n ≡ n) (k : ℕ) → f (g k) ≡ f k
given-then-read f g A R a rf e k = simp (e, rf, a) refl

-- whether anything depends on an argument is asked at the equation's own variables: at `true` nothing depends on `h`, at `b` something does
data Bool : Type 0 where
  true : Bool
  false : Bool

pick : Bool → ℕ → ℕ
pick true h = zero
pick false h = h

at-its-own-variables : (f g : ℕ → ℕ) (e : (b : Bool) (h n : ℕ) → g n ≡ pick b h + n) (c k : ℕ) → f (g k) ≡ f k
unfolding pick
at-its-own-variables f g e c k = simp (e true) refl

at-an-instance-only : (f : ℕ → ℕ) (g : Bool → ℕ → ℕ) (e : (b : Bool) (h n : ℕ) → g b n ≡ pick b h + n) (c k : ℕ) → f (g true k) ≡ f k
unfolding pick
at-an-instance-only f g e c k = simp e refl

record Mag : Type 0 where
  op : ℕ → ℕ → ℕ

data Good : Mag → Type 0 where
  good : (M : Mag) → Good M

holds : (M : Mag) → ℕ → Good M
holds M _ = good M

-- `holds` is copied for each of the two givens that fit its law record
one-copy-fits : (f g : ℕ → ℕ) (m n : Mag) (e : (k : ℕ) → Good n → g k ≡ k) (k : ℕ) → f (g k) ≡ f k
one-copy-fits f g m n e k = simp (e, holds, m, n) refl

listing-takes-nothing-away : (f g : ℕ → ℕ) (P : Mag → Type 0) (h : (M : Mag) → P M) (m n : Mag) (e : (k : ℕ) → P n → g k ≡ k) (k : ℕ) → f (g k) ≡ f k
listing-takes-nothing-away f g P h m n e k = simp (e, h, m) refl

noted : (P Q : Type 0) (pq : P → Q) (qp : Q → P) (g : ℕ → ℕ) (e : (n : ℕ) → P → g n ≡ n) (f : ℕ → ℕ) (k : ℕ) → f (g (k + zero)) ≡ f (g k)
noted P Q pq qp g e f k = simp (e, +-zero) refl
"
    );
    with(&src, |c| {
        for n in [
            "two",
            "three",
            "assumed",
            "assumed-function",
            "a-step-on-what-is-assumed",
            "entered",
            "a-path-below",
            "given-then-read",
            // (the copy for `m` fits nothing, and the abstract `holds` is not refused for that)
            "one-copy-fits",
            // (the entry `e true` is an equation of its own, on whose `h` nothing depends: a hypothesis fills it)
            "at-its-own-variables",
            // (listed, `h` is a fact whose law record the given `m` has settled; it is still a hypothesis, open to `n`)
            "listing-takes-nothing-away",
            "noted",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        let refused = |n: &str| {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::RewriteNoOccurrence)),
                "{n}: {m}"
            );
            m
        };
        // (of `e` itself something depends on `h`, though not at the instance `b := true`)
        refused("at-an-instance-only");
        let deep = "the search for a side condition of `max-right` stopped 3 lemmas deep";
        assert!(refused("four").contains(deep), "{}", refused("four"));
        // (`≤-refl`, which is abstract, fits nothing: the refusal tells of the condition, not of an entry that cannot be opened)
        assert!(
            refused("nothing-fits").contains("nothing supplies that argument"),
            "{}",
            refused("nothing-fits")
        );
        assert!(
            !refused("nothing-fits").contains("stopped"),
            "{}",
            refused("nothing-fits")
        );
        let deep = "the search for a side condition of `e` stopped 3 lemmas deep";
        assert!(
            refused("round-and-round").contains(deep),
            "{}",
            refused("round-and-round")
        );
        let spent = "the search for a side condition of `e` stopped after 200 lemmas had fitted";
        assert!(refused("many").contains(spent), "{}", refused("many"));
        // (the count is spent in the rounds of `simp` on `E1`'s condition, a path)
        let spent = "the search for a side condition of `E1` stopped after 200 lemmas had fitted";
        assert!(
            refused("many-below").contains(spent),
            "{}",
            refused("many-below")
        );
        let d = (c.decls.iter().find(|d| d.name == "noted")).expect("declared");
        assert!(
            d.notes.iter().any(|(_, m)| m.contains(deep)),
            "{:?}",
            d.notes
        );
    });
}

/// The refusal for want of an argument shows the argument's type. Where a field of a hypothesis has that type it names the field, and
/// advises to list it as the surface language writes it (spec §4.13, "What the refusal tells"). The type and
/// the field are terms among the message's parts. Followed, the advice proves the goal (`advised`). What is not named: see the cases' notes.
#[test]
fn the_refusal_for_want_of_an_argument_shows_its_type_and_names_a_field_that_has_it() {
    let prelude = (PROGRAMS.split("-- one lemma, one place").next()).expect("the prelude");
    let src = format!(
        "{prelude}
record Both (n m : ℕ) : Type 0 where
  fst0 : n ≡ zero
  snd0 : m ≡ zero

abbrev pair : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (k m : ℕ) (h : (k ≡ zero) × (m ≡ zero)) (f : ℕ → ℕ) → f (k + m) ≡ f m
pair L k m h f = simp L refl

abbrev declared : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (k m : ℕ) (h : Both m k) (f : ℕ → ℕ) → f (k + m) ≡ f m
declared L k m h f = simp L refl

abbrev nested : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (k m : ℕ) (h : ℕ × ((m ≡ zero) × (k ≡ zero))) (f : ℕ → ℕ) → f (k + m) ≡ f m
nested L k m h f = simp L refl

abbrev advised : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (k m : ℕ) (h : ℕ × ((m ≡ zero) × (k ≡ zero))) (f : ℕ → ℕ) → f (k + m) ≡ f m
advised L k m h f = simp (L, h.1.1) refl

abbrev innermost : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (k m : ℕ) (h1 : (k ≡ zero) × ℕ) (h2 : ℕ × (k ≡ zero)) (f : ℕ → ℕ) → f (k + m) ≡ f m
innermost L k m h1 h2 f = simp L refl

abbrev two : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (g : ℕ → ℕ) (M : (n : ℕ) → n ≡ suc zero → g n ≡ n) (k m : ℕ) (h : (k ≡ zero) × (m ≡ suc zero)) (f : ℕ → ℕ → ℕ) → f (k + m) (g m) ≡ f m m
two L g M k m h f = simp (L, M) refl

abbrev no-field : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (k m : ℕ) (h : (m ≡ zero) × ℕ) (f : ℕ → ℕ) → f (k + m) ≡ f m
no-field L k m h f = simp L refl

abbrev bound : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (m : ℕ) (P : (ℕ → ℕ) → Type 0) (t : P (λ x. m)) → P (λ x. x + m)
bound L m P t = simp L t

abbrev depended-on : (L : (n m : ℕ) (p : n ≡ zero) → p ≡ p → n + m ≡ m) (k m : ℕ) (h0 : k ≡ zero) (h : (k ≡ zero) × ℕ) (f : ℕ → ℕ) → f (k + m) ≡ f m
depended-on L k m h0 h f = simp L refl

abbrev shadowed : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (k m : ℕ) (h : (k ≡ zero) × ℕ) (f : ℕ → ℕ) → ℕ → f (k + m) ≡ f m
shadowed L k m h f = λ h. simp L refl

abbrev unnamed : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (k m : ℕ) (h : (k ≡ zero) × ℕ) (f : ℕ → ℕ) → f (k + m) ≡ f m
unnamed L k m _ f = simp L refl

abbrev Deep : ℕ → Type 0 → Type 0
Deep zero A = A
Deep (suc n) A = ℕ × Deep n A

abbrev shallow : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (k m : ℕ) (h : Deep 3 (k ≡ zero)) (f : ℕ → ℕ) → f (k + m) ≡ f m
shallow L k m h f = simp L refl

abbrev deep : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (k m : ℕ) (h : Deep 300 (k ≡ zero)) (f : ℕ → ℕ) → f (k + m) ≡ f m
deep L k m h f = simp L refl

abbrev by-clauses : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (k m : ℕ) (h : ℕ × ℕ) (g : (k ≡ zero) × ℕ) (f : ℕ → ℕ) → ℕ → f (k + m) ≡ f m
by-clauses L k m g h f zero = simp L refl
by-clauses L k m g h f (suc _) = simp (L, h.0) refl

data Wrap (A : Type 0) : Type 0 where
  wrap : A → Wrap A

abbrev renamed : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (k m : ℕ) → Wrap ((k ≡ zero) × ℕ) → ℕ → (f : ℕ → ℕ) → f (k + m) ≡ f m
renamed L k m (wrap p) zero f = simp (L, p.0) refl
renamed L k m (wrap q) (suc _) f = simp L refl

abbrev a-modules-name : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (k m : ℕ) (Prim : (k ≡ zero) × ℕ) (f : ℕ → ℕ) → f (k + m) ≡ f m
a-modules-name L k m Prim f = simp L refl

abbrev cut-short : (Pos : ℕ → Type 0) (L : (n m : ℕ) → Pos n → n + m ≡ m) (step : (n : ℕ) → Pos (suc n) → Pos n) (k m : ℕ) (h : Pos k × ℕ) (f : ℕ → ℕ) → f (k + m) ≡ f m
cut-short Pos L step k m h f = simp L refl
"
    );
    const TO_WRITE: &str = "write the argument that an equation leaves open, or list a term of its type or a lemma that proves it";
    with(&src, |c| {
        let refusal = |n: &str| {
            let d = c.decls.iter().find(|d| d.name == n).expect("a report");
            assert_eq!(d.status, Status::Rejected, "{n}");
            let e = &d.errors[0];
            assert_eq!(e.kind, EK::RewriteNoOccurrence, "{n}");
            let terms = (e.message.found().iter()).filter_map(|part| match part {
                crate::message::Part::Term(term) => Some(crate::message::antt_syntax::term(term)),
                _ => None,
            });
            // (what it advises before what every such refusal advises last)
            let advice = e.message.advice().map(crate::message::antt_syntax::parts);
            let before = (advice.as_deref())
                .and_then(|advice| advice.strip_suffix(TO_WRITE))
                .unwrap_or_else(|| panic!("{n}: {advice:?}"));
            let advice = before.strip_suffix("; ").map(str::to_string);
            (e.message.finding(), terms.collect::<Vec<String>>(), advice)
        };
        for (n, field, written) in [
            ("pair", "h.0", "h.0"),
            ("declared", "h.snd0", "h.snd0"),
            ("nested", "h.1.1", "h.1.1"),
            ("innermost", "h2.1", "h2.1"),
        ] {
            let (m, terms, advice) = refusal(n);
            let told = format!(
                "nothing supplies that argument, whose type is `k ≡ 0`. `{field}` has that type, but `simp` takes no hypothesis apart. Where an equation"
            );
            assert!(m.contains(&told), "{n}: {m}");
            for shown in ["k ≡ 0", field] {
                assert!(terms.iter().any(|t| t == shown), "{n}: {shown}: {terms:?}");
            }
            assert_eq!(advice, Some(format!("list `{written}`")), "{n}");
        }
        assert_eq!(verdict(c, "advised").0, Status::Admitted);
        let (_, _, advice) = refusal("two");
        assert_eq!(advice.as_deref(), Some("list `h.1`; list `h.0`"));
        let (m, _, advice) = refusal("no-field");
        assert!(
            m.contains("that argument, whose type is `k ≡ 0`. Where an equation"),
            "{m}"
        );
        assert_eq!(advice, None);
        // (the type mentions the λ's variable, which the form's context does not hold)
        let (m, _, advice) = refusal("bound");
        assert!(
            m.contains("nothing supplies that argument. Where an equation"),
            "{m}"
        );
        assert_eq!(advice, None);
        // (No hypothesis is tried for an argument that something later depends on. And the text cannot name these two.)
        for n in ["depended-on", "shadowed", "unnamed"] {
            let (m, _, advice) = refusal(n);
            assert!(
                m.contains("that argument, whose type is `k ≡ 0`. Where an equation"),
                "{n}: {m}"
            );
            assert!(
                m.contains(
                    "those of the variables in scope that can be written where the call stands"
                ),
                "{n}: {m}"
            );
            assert_eq!(advice, None, "{n}");
        }
        // (the name is the clause's, not the signature's, which calls the other hypothesis so)
        assert_eq!(refusal("by-clauses").2.as_deref(), Some("list `h.0`"));
        // (a component that two clauses name differently)
        assert_eq!(refusal("renamed").2.as_deref(), Some("list `q.0`"));
        // (a hypothesis whose name is also a module's is printed primed, and written as it is)
        assert_eq!(
            refusal("a-modules-name").2.as_deref(),
            Some("list `Prim.0`")
        );
        // (only so many fields are looked at)
        assert_eq!(refusal("shallow").2.as_deref(), Some("list `h.1.1.1`"));
        assert_eq!(refusal("deep").2, None);
        // (a search that a bound cut short is told right after the type)
        let (m, _, advice) = refusal("cut-short");
        assert!(
            m.contains("whose type is `Pos k` (`simp`: the search for a side condition of `L` stopped 3 lemmas deep, with lemmas still to try). `h.0` has that type"),
            "{m}"
        );
        assert_eq!(advice.as_deref(), Some("list `h.0`"));
    });
}

/// A side condition of the goal's own rounds has one count, for all that is sought below it, and fails whole once that is spent (spec
/// §4.13, "Side conditions"). `c`'s argument `q` is a path that its right side names, so `simp` proves it by rounds of its own. In one
/// end `g k` stands twice, with `w k` between. `Pos k`, for `e` at `g k`, takes one lemma, `mk`. `Bad k`, for `d` at `w k`, is hopeless, and
/// spends the count. So `c` is not applied, however `q` is spelled: whether the two `g k` are one value (`Tw` uses its argument twice),
/// which is met twice, or two. Without `d` in the list it is applied.
#[test]
fn a_side_condition_whose_count_is_spent_fails_whole() {
    let given = "(g f w : ℕ → ℕ) (t : ℕ → ℕ → ℕ → ℕ) (Q Pos Good Bad : ℕ → Type 0) (mk : (n : ℕ) → Good n → Pos n) \
        (b1 b2 b3 b4 b5 b6 b7 : (n : ℕ) → Bad (suc n) → Bad n) (e : (n : ℕ) → Pos n → g n ≡ n) (d : (n : ℕ) → Bad n → w n ≡ zero)";
    let mut src = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev Tw : (t : ℕ → ℕ → ℕ → ℕ) (x y : ℕ) → ℕ
Tw t x y = t x y x
"
    .to_string();
    let spellings = [
        ("one-value", "Tw t (g n) (w n) ≡ Tw t n (w n)"),
        ("two-values", "t (g n) (w n) (g n) ≡ t n (w n) n"),
        ("one-value-right", "Tw t n (w n) ≡ Tw t (g n) (w n)"),
        ("two-values-right", "t n (w n) n ≡ t (g n) (w n) (g n)"),
    ];
    for (name, q) in spellings {
        for (suffix, list) in [("", "(e , d , c)"), ("-without-d", "(e , c)")] {
            src.push_str(&format!(
                "
abbrev {name}{suffix} : {given} (j : (n : ℕ) → {q} → ℕ) (c : (n : ℕ) (q : {q}) → f n ≡ j n q) (k : ℕ) (gk : Good k) → Q (f k)
{name}{suffix} g f w t Q Pos Good Bad mk b1 b2 b3 b4 b5 b6 b7 e d j c k gk = simp {list} ?
"
            ));
        }
    }
    with(&src, move |c| {
        for (name, _) in spellings {
            let (s, k, m) = verdict(c, name);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::RewriteNoOccurrence)),
                "{name}: {m}"
            );
            let spent =
                "the search for a side condition of `c` stopped after 200 lemmas had fitted";
            assert!(m.contains(spent), "{name}: {m}");
            let name = format!("{name}-without-d");
            let d = (c.decls.iter().find(|d| d.name == name)).expect("reported");
            assert_eq!(d.status, Status::HasHoles, "{name}: {:?}", d.errors);
            let left = &d.goals[0].goal.as_ref().expect("a goal").glued;
            assert!(left.starts_with("Q (j k "), "{name}: {left}");
        }
    });
}

/// Whether the count is spent does not turn on sharing where a shared value makes for one walk more. In the rounds for `c`'s condition
/// the kernel refuses the line at `F (g k) (v k)`, since `v k : W (g k)`, and `g k` stands at a good place too. Where the two `g k` are one
/// value (`G` uses its argument twice) the goal is walked once more, to tell the two places apart, and that walk makes its searches
/// again. Each search for `Pos k` takes as many lemmas as there are `p`s and one more. (While that walk drew on the count besides the
/// one before it, the spelling with one value was refused at 25 to 33 of them, where the other went through.)
#[test]
fn the_walk_that_tells_places_apart_counts_in_the_stead_of_the_one_before() {
    one_value_and_two_fare_alike(
        "",
        "(e , c)",
        "G W F t (g n) (v n) ≡ t (F (g n) (v n)) n",
        "t (F (g n) (v n)) (g n) ≡ t (F (g n) (v n)) n",
    );
}

/// The same one level down. `c`'s condition has `h0 k` twice, and `hh`, which rewrites it, has the condition of the test above, which is
/// proved by rounds whose first walk the kernel refuses. Where the two `h0 k` are one value the second is not walked again, and
/// counts what the count fell by at the first: all the walks of those rounds.
#[test]
fn a_hit_of_the_memo_counts_every_walk_of_the_rounds_below_it() {
    one_value_and_two_fare_alike(
        "(h0 : ℕ → ℕ) (hh : (n : ℕ) (r : t (F (g n) (v n)) (g n) ≡ t (F (g n) (v n)) n) → h0 n ≡ n)",
        "(e , hh , c)",
        "D t (h0 n) ≡ D t n",
        "t (h0 n) (h0 n) ≡ t n n",
    );
}

/// `simp LIST ?` at `Q (f k)`, where `c : (q : …) → f n ≡ j n q` has for `q` the path `one`, in which a value is shared, or `two`, which
/// writes it out. Each search for `Pos k` takes as many lemmas as there are `p`s and one more, and the two spellings are held together
/// for a ladder of such sizes that reaches the count: they go through, or are refused, alike.
fn one_value_and_two_fare_alike(more: &str, list: &str, one: &str, two: &str) {
    let mut src = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev D : (t : ℕ → ℕ → ℕ) (x : ℕ) → ℕ
D t x = t x x

abbrev G : (W : ℕ → Type 0) (F : (m : ℕ) → W m → ℕ) (t : ℕ → ℕ → ℕ) (x : ℕ) (y : W x) → ℕ
G W F t x y = t (F x y) x
"
    .to_string();
    let sizes = [
        5, 10, 15, 20, 22, 25, 28, 30, 33, 36, 40, 45, 50, 55, 60, 66, 70, 80, 100, 120, 150, 210,
    ];
    let names = if more.is_empty() { "" } else { "h0 hh " };
    for n in sizes {
        let ps: Vec<String> = (1..n).map(|i| format!("p{i}")).collect();
        let ps = ps.join(" ");
        for (name, q) in [("one-value", one), ("two-values", two)] {
            src.push_str(&format!(
                "
abbrev {name}-{n} : (g f : ℕ → ℕ) (t : ℕ → ℕ → ℕ) (W : ℕ → Type 0) (F : (m : ℕ) → W m → ℕ) (v : (n : ℕ) → W (g n)) (Q Pos Good Dead : ℕ → Type 0) (mk : (n : ℕ) → Good n → Pos n) ({ps} : (n : ℕ) → Dead n → Pos n) (e : (n : ℕ) → Pos n → g n ≡ n) {more} (j : (n : ℕ) → {q} → ℕ) (c : (n : ℕ) (q : {q}) → f n ≡ j n q) (k : ℕ) (gk : Good k) → Q (f k)
{name}-{n} g f t W F v Q Pos Good Dead mk {ps} e {names}j c k gk = simp {list} ?
"
            ));
        }
    }
    with(&src, move |c| {
        let status = |name: String| {
            let d = (c.decls.iter().find(|d| d.name == name)).expect("reported");
            d.status
        };
        let of = |name: &str| -> Vec<Status> {
            (sizes.iter().map(|n| status(format!("{name}-{n}")))).collect()
        };
        let (of_one, of_two) = (of("one-value"), of("two-values"));
        assert_eq!(of_one, of_two);
        // (the sizes reach the count: the smallest goes through, and the largest does not)
        assert_eq!(
            (of_one[0], of_one[sizes.len() - 1]),
            (Status::HasHoles, Status::Rejected)
        );
    });
}

/// What a search finds does not turn on what was sought before it. `em`'s condition, a path, is proved by rounds in which `en`'s
/// condition `Q zero` takes a lemma, `mk`, so the search for it is cut for height in the first pass. At `g a` the search for `Q a` is cut
/// for height for good. (While a cut was noted only if the same one was not noted yet, the second hid the first where `g a` came
/// first in the walk: the search for `em`'s condition then took it that every way had been tried, and went no higher.)
#[test]
fn a_cut_that_is_noted_already_is_seen_all_the_same() {
    let given = "(g f : ℕ → ℕ) (Q G : ℕ → Type 0) (P : ℕ → ℕ → Type 0) (mk : (n : ℕ) → G n → Q n) (gs : (n : ℕ) → G (suc n) → G n) \
        (gz : G zero) (en : (x : ℕ) (q : Q x) → g x ≡ x) (em : (y : ℕ) (c : g (g y) ≡ y) → f y ≡ y) (a : ℕ)";
    let src = format!(
        "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {{ℓ}} : {{A : Type ℓ}} → A → A → Type ℓ
◌≡◌ {{A = A}} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev one-order : {given} → P (g a) (f zero)
one-order g f Q G P mk gs gz en em a = simp (en , em) ?

abbrev the-other : {given} → P (f zero) (g a)
the-other g f Q G P mk gs gz en em a = simp (en , em) ?
"
    );
    with(&src, |c| {
        for (name, left) in [("one-order", "P (g a) 0"), ("the-other", "P 0 (g a)")] {
            let d = (c.decls.iter().find(|d| d.name == name)).expect("reported");
            assert_eq!(d.status, Status::HasHoles, "{name}: {:?}", d.errors);
            assert_eq!(
                d.goals[0].goal.as_ref().expect("a goal").glued,
                left,
                "{name}"
            );
        }
    });
}

/// A premise's type is taken at the proofs of the premises before it. `r`'s `m` is a premise only up to conversion (`kst` drops it), so
/// it still stands, folded, in the type of the premise after it. (With a stand-in left there the path's end could not be read
/// back, and the next rule's own variable was taken for it.)
#[test]
fn a_premise_that_is_one_only_by_conversion_leaves_no_stand_in_behind() {
    let prelude = &PROGRAMS[..PROGRAMS
        .find("-- one lemma, one place")
        .expect("the prelude's end")];
    let src = format!(
        "{prelude}
abbrev kst : ℕ → ℕ → ℕ
kst x m = x

in-a-path : (P : ℕ → Type 0) (r : (m : ℕ) → kst zero m ≡ zero → P zero) (g : ℕ → ℕ) (e : (n : ℕ) → P zero → g n ≡ n) (f : ℕ → ℕ) (k : ℕ) → f (g k) ≡ f k
in-a-path P r g e f k = simp e refl

in-a-match : (P Q : ℕ → Type 0) (q : (y : ℕ) → Q y) (r : (m : ℕ) → Q (kst zero m) → P zero) (g : ℕ → ℕ) (e : (n : ℕ) → P zero → g n ≡ n) (f : ℕ → ℕ) (k : ℕ) → f (g k) ≡ f k
in-a-match P Q q r g e f k = simp e refl
"
    );
    with(&src, |c| {
        for n in ["in-a-path", "in-a-match"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
    });
}

/// The price of `simp` on a path among a lemma's premises: `ping` and `pong` go on for ever there, unseen, and the
/// declaration ends at the step limit, though `e` could have been passed over and `+-zero` alone proves the goal. Where what goes on for
/// ever is seen (`grow`), the condition is not proved, `e` is passed over, and the goal is proved.
#[test]
fn an_equation_that_goes_on_for_ever_is_met_below_a_lemma_too() {
    let prelude = &PROGRAMS[..PROGRAMS
        .find("-- one lemma, one place")
        .expect("the prelude's end")];
    let src = format!(
        "{prelude}
below : (g A B : ℕ → ℕ) (P : ℕ → Type 0) (ping : (n : ℕ) → A n ≡ B (suc n)) (pong : (n : ℕ) → B n ≡ A (suc n)) (r : (m : ℕ) → A m ≡ zero → P m) (e : (n : ℕ) → P n → g n ≡ n) (f : ℕ → ℕ) (k : ℕ) → f (g k + zero) ≡ f (g k)
below g A B P ping pong r e f k = simp (+-zero, e, ping, pong) refl

seen : (g A : ℕ → ℕ) (P : ℕ → Type 0) (grow : (n : ℕ) → A n ≡ A (suc n)) (r : (m : ℕ) → A m ≡ zero → P m) (e : (n : ℕ) → P n → g n ≡ n) (f : ℕ → ℕ) (k : ℕ) → f (g k + zero) ≡ f (g k)
seen g A P grow r e f k = simp (+-zero, e, grow) refl
"
    );
    let c = antt_terms::with_large_stack(move |_| {
        check_file_with(
            &src,
            CheckOptions::under(
                antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED)
                    .with_max_steps(100_000),
            ),
        )
    });
    let (s, _, m) = verdict(&c, "below");
    assert_eq!(s, Status::Rejected, "{m}");
    assert!(
        m.contains("stopped at the step limit") && m.contains("the last by `p"),
        "{m}"
    );
    let (s, _, m) = verdict(&c, "seen");
    assert_eq!(s, Status::Admitted, "{m}");
}

/// A function that does not unfold here passes in a list as a lemma, if some side condition is an instance of what it proves
/// (`a_side_condition_is_searched_for`). If none is, a note says that it cannot be opened, or the call's refusal does. Marked `←` it is
/// no lemma, and is refused. A search that ends well tells of no bound that it met on the way.
#[test]
fn what_a_search_tells_of() {
    let prelude = &PROGRAMS[..PROGRAMS
        .find("-- one lemma, one place")
        .expect("the prelude's end")];
    let src = format!(
        "{prelude}
dbl : ℕ → ℕ
dbl n = n + n

to-dbl : (n : ℕ) → n + n ≡ dbl n
unfolding dbl
to-dbl n = refl

back : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
back f k = simp (+-zero, ← dbl) refl

named : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
named f k = simp (+-zero, dbl) refl

-- beside a condition that nothing proves, the refusal tells of the condition and of `dbl` too
beside-a-condition : (f g h : ℕ → ℕ) (e : (n : ℕ) → h n ≡ zero → g n ≡ n) (k : ℕ) → f (g (dbl k)) ≡ f (dbl k)
beside-a-condition f g h e k = simp (e, dbl) refl

ruleset Holds-dbl = (+-zero, dbl)

-- the rest is refused, and the refusal tells of `dbl` too
beside-a-wrong-term : (f : ℕ → ℕ) (k : ℕ) → f (dbl k + zero) ≡ f (k + k)
beside-a-wrong-term f k = simp Holds-dbl refl

nothing-rewritten : (f : ℕ → ℕ) (k : ℕ) → f (dbl k) ≡ f (k + k)
nothing-rewritten f k = simp Holds-dbl refl

not-in-the-goal : (f : ℕ → ℕ) (k : ℕ) → f k ≡ k
not-in-the-goal f k = simp Holds-dbl refl

not-in-the-rest : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ k
not-in-the-rest f k = simp Holds-dbl refl

abbrev via-dbl : ℕ → ℕ
via-dbl n = dbl n

behind-an-abbrev : (f : ℕ → ℕ) (k : ℕ) → f (k + k) ≡ k → f (via-dbl k + zero) ≡ k
behind-an-abbrev f k q = simp Holds-dbl (search q)

ruleset Brings-dbl = (to-dbl, dbl)

in-the-rest : (f : ℕ → ℕ) (k : ℕ) → f (k + k) ≡ k
in-the-rest f k = simp Brings-dbl refl

goes-on : (k : ℕ) → dbl k ≡ k → dbl k ≡ k
goes-on k h = first_of (simp Holds-dbl, assumption)

goes-on-as-written : (k : ℕ) → dbl k ≡ k → dbl k ≡ k
goes-on-as-written k h = first_of (simp (+-zero, dbl), assumption)

-- no note names a set's member
by-the-set-alone : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
by-the-set-alone f k = simp Holds-dbl refl

after-its-set : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
after-its-set f k = simp (Holds-dbl, dbl) refl

unfolded : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
unfolding dbl
unfolded f k = simp (+-zero, dbl) refl

deeper-each-pass : (g h : ℕ → ℕ) (A B : ℕ → Type 0) (b1 : (n : ℕ) → B n) (a1 : (n : ℕ) → B n → A n) (E2 : (n : ℕ) → A n → h n ≡ n) (E1 : (n : ℕ) → h n ≡ n → g n ≡ n) (f : ℕ → ℕ) (k : ℕ) → f (g k) ≡ f k
deeper-each-pass g h A B b1 a1 E2 E1 f k = simp (E1, E2) refl
"
    );
    with(&src, |c| {
        let m = verdict(c, "not-in-the-goal").2;
        assert!(m.contains("found no instance") && !m.contains("dbl"), "{m}");
        let m = verdict(c, "not-in-the-rest").2;
        assert!(m.contains("expected type") && !m.contains("dbl"), "{m}");
        for n in ["in-the-rest", "behind-an-abbrev"] {
            let m = verdict(c, n).2;
            assert!(m.contains("Besides, `dbl` does not unfold here"), "{m}");
        }
        assert_eq!(verdict(c, "goes-on").0, Status::Admitted);
        assert_eq!(verdict(c, "goes-on-as-written").0, Status::Admitted);
        let (s, _, m) = verdict(c, "beside-a-condition");
        assert_eq!(s, Status::Rejected, "{m}");
        let d = (c.decls.iter().find(|d| d.name == "beside-a-condition")).expect("declared");
        let whole = d.errors[0].message.to_string();
        assert!(
            whole.contains("name it on an `unfolding` line of its own under this declaration's signature, by whatever name this file has for it"),
            "{whole}"
        );
        assert!(
            m.contains("nothing supplies that argument")
                && m.contains("Besides, `dbl` does not unfold here, so its calls cannot be opened"),
            "{m}"
        );
        // (and what is told "besides" is asked for as data too)
        assert!(
            (d.errors[0].related.iter()).any(|r| matches!(r, crate::elab::error::Related::Abstract { definition } if definition.ends_with("dbl"))),
            "{:?}",
            d.errors[0].related
        );
        let (s, _, m) = verdict(c, "beside-a-wrong-term");
        assert_eq!(s, Status::Rejected, "{m}");
        assert!(m.contains("Besides, `dbl` does not unfold here"), "{m}");
        let (_, k, m) = verdict(c, "back");
        assert_eq!(k, Some(EK::RewriteNeedsPath), "{m}");
        assert!(
            m.contains("finds none in this entry's type, `ℕ → ℕ`"),
            "{m}"
        );
        let (_, k, m) = verdict(c, "nothing-rewritten");
        assert_eq!(k, Some(EK::RewriteNoOccurrence), "{m}");
        assert!(
            m.contains("`dbl` does not unfold here, so its calls cannot be opened"),
            "{m}"
        );
        let notes = |n: &str| {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
            let d = (c.decls.iter().find(|d| d.name == n)).expect("declared");
            d.notes.iter().map(|(_, m)| m.clone()).collect::<Vec<_>>()
        };
        for (n, told) in [
            ("named", true),
            ("after-its-set", true),
            ("by-the-set-alone", false),
            ("unfolded", false),
        ] {
            let tells = notes(n).iter().any(|m| m.contains("does not unfold"));
            assert_eq!(tells, told, "{n}: {:?}", notes(n));
        }
        assert!(
            notes("deeper-each-pass").is_empty(),
            "{:?}",
            notes("deeper-each-pass")
        );
    });
}

/// A side condition that is no path is proved by an INSTANCE of a lemma written in the list: its bare name will do, and
/// so will a hypothesis that is a function, and a set's member. An argument of the lemma that the match does not settle is a
/// premise, proved in turn (`a_side_condition_is_searched_for`), or the lemma does not fit.
#[test]
fn a_listed_lemma_proves_an_instance_of_a_side_condition() {
    let prelude = &PROGRAMS[..PROGRAMS
        .find("-- one lemma, one place")
        .expect("the prelude's end")];
    let src = format!(
        "{prelude}
infix 4 ◌≤◌
data ◌≤◌ : ℕ → ℕ → Type 0 where
  z≤ : (n : ℕ) → zero ≤ n
  s≤ : (m n : ℕ) → m ≤ n → suc m ≤ suc n

abbrev ≤-refl : (n : ℕ) → n ≤ n
≤-refl zero = z≤ zero
≤-refl (suc n) = s≤ n n (≤-refl n)

abbrev ≤-step : (m n : ℕ) → m ≤ n → m ≤ suc n
≤-step zero n h = z≤ (suc n)
≤-step (suc m) zero h = elim h [ ]
≤-step (suc m) (suc n) (s≤ _ _ h) = s≤ m (suc n) (≤-step m n h)

abbrev max : ℕ → ℕ → ℕ
max zero n = n
max (suc m) zero = suc m
max (suc m) (suc n) = suc (max m n)

abbrev max-right : (m n : ℕ) → m ≤ n → max m n ≡ n
max-right zero n h = refl
max-right (suc m) zero h = elim h [ ]
max-right (suc m) (suc n) (s≤ _ _ h) = ap suc (max-right m n h)

abbrev bare : (f : ℕ → ℕ) (k : ℕ) → f (max k k) ≡ f k
bare f k = simp (max-right, ≤-refl) refl

abbrev applied : (f : ℕ → ℕ) (k : ℕ) → f (max k k) ≡ f k
applied f k = simp (max-right, ≤-refl k) refl

abbrev without : (f : ℕ → ℕ) (k : ℕ) → f (max k k) ≡ f k
without f k = simp max-right refl

abbrev hypothesis : (f g : ℕ → ℕ) (h : (x : ℕ) → x ≤ g x) (k : ℕ) → f (max k (g k)) ≡ f (g k)
hypothesis f g h k = simp (max-right, h) refl

abbrev premise : (f : ℕ → ℕ) (k : ℕ) → f (max k (suc k)) ≡ f (suc k)
premise f k = simp (max-right, ≤-step, ≤-refl) refl

abbrev negated : (f g : ℕ → ℕ) (P : ℕ → Type 0) (e : (n : ℕ) → ¬ P n → g n ≡ n) (np : (n : ℕ) → ¬ P n) (k : ℕ) → f (g k) ≡ f k
negated f g P e np k = simp (e, np) refl

abbrev raw : (f g : ℕ → ℕ) (P : ℕ → Type 0) (e : (n : ℕ) → (P n → ⊥) → g n ≡ n) (np : (n : ℕ) → P n → ⊥) (k : ℕ) → f (g k) ≡ f k
raw f g P e np k = simp (e, np) refl

abbrev raw-index : (f g : ℕ → ℕ) (P : ℕ → Type 0) (e : (n : ℕ) → (P n → ⊥) → g n ≡ n) (np : (n : ℕ) → P n → ⊥) (k : ℕ) → f (g k) ≡ f k
raw-index f g P e np k = simp (e, np, k) refl

abbrev with-a-given : (f : ℕ → ℕ) (k : ℕ) (hk : k ≤ k) → f (max k (suc k)) ≡ f (suc k)
with-a-given f k hk = simp (max-right, ≤-step, hk) refl

abbrev back : (f : ℕ → ℕ) (k : ℕ) → f (max k k) ≡ f k
back f k = simp (max-right, ← ≤-refl) refl

abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev data-argument : (P : ℕ → Type 0) (g : ℕ → ℕ) (e : (h : ℕ → ℕ) (n : ℕ) → g n ≡ h n) (k : ℕ) → P (g k) → P (g (k + zero))
data-argument P g e k x = simp (+-zero, e, dbl) x

record Laws (n : ℕ) : Type 0 where
  it : ℕ

abbrev Arity : ℕ → Type 0
Arity zero = ℕ
Arity (suc n) = ℕ → Arity n

abbrev grows-when-settled : (n : ℕ) (r : Laws n) → Arity n
grows-when-settled zero r = zero
grows-when-settled (suc n) r = λ _. grows-when-settled n (record {{ it = zero }})

abbrev unblocked : (f : ℕ → ℕ) (g : Laws (suc (suc zero))) (k : ℕ) → f (k + zero) ≡ f k
unblocked f g k = simp (+-zero, grows-when-settled, g) refl

ruleset Both = (max-right, ≤-refl)

abbrev after-the-set : (f : ℕ → ℕ) (k : ℕ) → f (max k k) ≡ f k
after-the-set f k = simp (Both, ≤-refl) refl

abbrev member : (f : ℕ → ℕ) (k : ℕ) → f (max k k) ≡ f k
member f k = simp Both refl
"
    );
    with(&src, |c| {
        // (`negated`: the condition `¬ P k` is itself a function type, and `np` is opened only as far as `¬ P n`)
        for n in [
            "≤-refl",
            "≤-step",
            "max-right",
            "Both",
            "bare",
            "applied",
            "hypothesis",
            "negated",
            // (in a bare Π the variable of `np` is found by the matcher's second reading)
            "raw",
            "raw-index",
            // (a premise is filled by a given of exactly its type, or proved in turn)
            "with-a-given",
            "premise",
            // (a set's member that ends in no path is a fact like an entry of the list)
            "member",
            // (written in the list it is a fact, though a set has brought its name before)
            "after-the-set",
            // (a given that settles an index of a fact may unblock further arguments of it: no harm)
            "unblocked",
            // (`dbl`, listed to be opened, is not put for `h`, on which the equation's other side depends: `e` does not apply)
            "data-argument",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        // (no note says that `h`, a given too, was of no use)
        let d = (c.decls.iter().find(|d| d.name == "hypothesis")).expect("declared");
        assert!(d.notes.is_empty(), "{:?}", d.notes);
        assert_eq!(verdict(c, "back").1, Some(EK::RewriteNeedsPath));
        // (nothing listed proves it)
        let (_, k, m) = verdict(c, "without");
        assert_eq!(k, Some(EK::RewriteNoOccurrence), "{m}");
        assert!(m.contains("nothing supplies that argument"), "{m}");
    });
}

/// The matcher's second reading (spec §4.13, "Under binders"). A variable of an equation that stands only under a binder
/// of its side (a λ, a Π, a record type) is found there, if nothing else supplies it. What stands for it mentions no
/// variable that the binder binds, and is one term wherever the variable stands. What the first reading has settled
/// stands.
#[test]
fn a_variable_that_stands_only_under_a_binder_is_found() {
    let prelude = &PROGRAMS[..PROGRAMS
        .find("-- one lemma, one place")
        .expect("the prelude's end")];
    let src = format!(
        "{prelude}
abbrev under-λ : (g : ℕ → ℕ) (F : (ℕ → ℕ) → ℕ) (e : (c : ℕ) → F (λ x. x + c) ≡ c) (k : ℕ) → g (F (λ x. x + k)) ≡ g k
under-λ g F e k = simp e refl

abbrev under-Π : (g : ℕ → ℕ) (P : ℕ → Type 0) (Q : Type 0 → ℕ) (e : (c : ℕ) → Q ((x : ℕ) → P (x + c)) ≡ c) (k : ℕ) → g (Q ((x : ℕ) → P (x + k))) ≡ g k
under-Π g P Q e k = simp e refl

abbrev in-a-domain : (g : ℕ → ℕ) (P : ℕ → Type 0) (Q : Type 0 → ℕ) (e : (c : ℕ) → Q (P c → ℕ) ≡ c) (k : ℕ) → g (Q (P k → ℕ)) ≡ g k
in-a-domain g P Q e k = simp e refl

abbrev under-a-record : (g : ℕ → ℕ) (P : ℕ → Type 0) (Q : Type 0 → ℕ) (e : (c : ℕ) → Q ((x : ℕ) × P (x + c)) ≡ c) (k : ℕ) → g (Q ((x : ℕ) × P (x + k))) ≡ g k
under-a-record g P Q e k = simp e refl

abbrev two-deep : (g : ℕ → ℕ) (F : (ℕ → ℕ → ℕ) → ℕ) (e : (c : ℕ) → F (λ x y. (x + y) + c) ≡ c) (k : ℕ) → g (F (λ x y. (x + y) + k)) ≡ g k
two-deep g F e k = simp e refl

abbrev names-the-binder : (g : ℕ → ℕ) (F : (ℕ → ℕ) → ℕ) (e : (c : ℕ) → F (λ x. suc c) ≡ c) → g (F (λ x. suc x)) ≡ g zero
names-the-binder g F e = simp e refl

abbrev disagrees : (g : ℕ → ℕ) (F : (ℕ → ℕ) → (ℕ → ℕ) → ℕ) (e : (c : ℕ) → F (λ x. x + c) (λ x. x + c) ≡ c) (k m : ℕ) → g (F (λ x. x + k) (λ x. x + m)) ≡ g k
disagrees g F e k m = simp e refl

abbrev agrees : (g : ℕ → ℕ) (F : (ℕ → ℕ) → (ℕ → ℕ) → ℕ) (e : (c : ℕ) → F (λ x. x + c) (λ x. x + c) ≡ c) (k : ℕ) → g (F (λ x. x + k) (λ x. x + k)) ≡ g k
agrees g F e k = simp e refl

abbrev half-fits : (g : ℕ → ℕ) (F : (ℕ → ℕ) → ℕ) (e : (c : ℕ) → F (λ x. suc (x + c)) ≡ c) (k : ℕ) → g (F (λ x. x + k)) ≡ g k
half-fits g F e k = simp e refl

abbrev firm-first : (g : ℕ → ℕ) (G : ℕ → (ℕ → ℕ) → ℕ) (e : (c d : ℕ) → G c (λ x. (x + c) + d) ≡ c) (k m : ℕ) → g (G k (λ x. (x + m) + k)) ≡ g k
firm-first g G e k m = simp e refl

abbrev then-a-given : (g : ℕ → ℕ) (R : ℕ → Type 0) (F : (ℕ → ℕ) → ℕ) (e : (c : ℕ) → R c → F (λ x. x + c) ≡ c) (k : ℕ) (r : R k) → g (F (λ x. x + k)) ≡ g k
then-a-given g R F e k r = simp (e, r) refl

abbrev a-given-first : (g : ℕ → ℕ) (R : Type 0) (u : R → ℕ) (F : (ℕ → ℕ) → ℕ) (e : (c : R) → F (λ x. x + u c) ≡ zero) (a b : R) → g (F (λ x. x + u a)) ≡ g zero
a-given-first g R u F e a b = simp (e, b) refl

abbrev under-a-projection : (g : ℕ → ℕ) (F : (ℕ → ℕ) → ℕ) (e : (m : ℕ × ℕ) → F (λ x. x + m.0) ≡ zero) (p : ℕ × ℕ) → g (F (λ x. x + p.0)) ≡ g zero
under-a-projection g F e p = simp e refl

abbrev escapes-by-a-frame : (g : ℕ → ℕ) (f : ℕ → ℕ × ℕ) (F : (ℕ → ℕ) → ℕ) (e : (m : ℕ × ℕ) → F (λ x. m.0) ≡ zero) → g (F (λ x. (f x).0)) ≡ g zero
escapes-by-a-frame g f F e = simp e refl

abbrev escapes-in-a-fact : (g : ℕ → ℕ) (A B : ℕ → ℕ) (R : ℕ → Type 0) (f : ℕ → ℕ × ℕ) (ab : (n : ℕ) → ((x : ℕ) → R (f x).0) → A n ≡ B n) (rf : (m : ℕ × ℕ) → (x : ℕ) → R m.0) (k : ℕ) → g (A k) ≡ g (B k)
escapes-in-a-fact g A B R f ab rf k = simp (ab, rf) refl

record U : Type 0 where

abbrev by-a-type : (h : ℕ → ℕ) (T : U → Type 0) (w : ℕ → U) (G : (B : ℕ → U) → (ℕ → T (B zero)) → ℕ) (e : (u : U) (a : T u) → G (λ x. u) (λ y. a) ≡ zero) (k : T (w zero)) → h (G (λ x. w x) (λ y. k)) ≡ h zero
by-a-type h T w G e k = simp e refl

abbrev by-a-type-that-does-not-do : (h : ℕ → ℕ) (P : ℕ → Type 0) (G : (B : ℕ → Type 0) → (ℕ → B zero) → ℕ) (e : (A : Type 0) (a : A) → G (λ x. A) (λ y. a) ≡ zero) (k : P zero) → h (G (λ x. P x) (λ y. k)) ≡ h zero
by-a-type-that-does-not-do h P G e k = simp e refl

abbrev applied : (g : ℕ → ℕ) (F : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) (e : (b : ℕ → ℕ) → F (λ x. x + b zero) ≡ zero) → g (F (λ x. x + f zero)) ≡ g zero
applied g F f e = simp e refl

abbrev a-domain-that-does-not-fit : (g : ℕ → ℕ) (P : ℕ → Type 0) (Q : Type 0 → ℕ) (e : (c : ℕ) → Q (((x : ℕ) → P (suc x)) → P c) ≡ c) (k : ℕ) → g (Q (((x : ℕ) → P x) → P k)) ≡ g k
a-domain-that-does-not-fit g P Q e k = simp e refl

abbrev no-permutation : (g : ℕ → ℕ) (G : ℕ → (ℕ → ℕ) → ℕ) (e : (a : ℕ) → G a (λ x. x) ≡ G a (λ x. suc x)) (k : ℕ) → g (G k (λ x. x)) ≡ g (G k (λ x. suc x))
no-permutation g G e k = simp e refl

abbrev permutes-under : (g : ℕ → ℕ) (F : (ℕ → ℕ) → ℕ) (e : (a b : ℕ) → F (λ x. (x + a) + b) ≡ F (λ x. (x + b) + a)) (k m : ℕ) → g (F (λ x. (x + k) + m)) ≡ g (F (λ x. (x + m) + k))
permutes-under g F e k m = simp e refl
"
    );
    with(&src, |c| {
        for n in [
            "under-λ",
            "under-Π",
            "in-a-domain",
            "under-a-record",
            "two-deep",
            "agrees",
            // (`c` is found under the λ, and then `r` is of the type that is wanted)
            "then-a-given",
            "under-a-projection",
            // (Under the first λ `u` would stand for `w x`, which names `x`: that pair yields nothing. Under the second `a` is `k`,
            // and `u` is found through the type of that, `T u` against `T (w zero)`. η at the empty record confirms it.)
            "by-a-type",
            // (an equation whose sides are instances of one another UNDER a binder is a permutation: it comes to rest)
            "permutes-under",
            // (Its sides differ under the λ, so it is none. While λs were unread it counted as one, and was applied only
            // where that made the term smaller: here, never.)
            "no-permutation",
            // (No reading finds `m`, which would name the Π's own variable. But the condition is entered, and under `x` it is
            // `f x`: the search for a side condition, not the matcher.)
            "escapes-in-a-fact",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        // (What would stand for `c` names the λ's own variable; two places disagree; the λ's body fits in part only. What
        // would stand for `m` has the λ's variable in a frame before the projection. A pair of binders that does not
        // fit, in the DOMAIN of another, undoes the outer pair too.)
        for n in [
            "names-the-binder",
            "disagrees",
            "half-fits",
            "escapes-by-a-frame",
            "a-domain-that-does-not-fit",
            // (`A` is found through the type of `k`, as `P zero`, and conversion then refuses `λ x. P zero` for `λ x. P x`)
            "by-a-type-that-does-not-do",
            // (a variable applied to anything is no pattern)
            "applied",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::RewriteNoOccurrence)),
                "{n}: {m}"
            );
        }
        // (The first reading settles `c` as `k`; the second, which finds `d`, does not hold `m` against that; the instance's
        // side is then not what stands there. And a given of the variable's type is put before a provisional note.)
        for n in ["firm-first", "a-given-first"] {
            let (s, _, m) = verdict(c, n);
            assert_eq!(s, Status::Rejected, "{n}: {m}");
        }
    });
}

/// What stands beneath a binder is read back with its sharing kept, and a `let`'s type is no part of it. The body below is a small graph and
/// a tree of some thousand nodes, so it is the reader that writes it, with `let`s. Each binds a call of `x`, and its type comes of the type of `x`: `K ℕ y`.
/// - `another-binder`: `w` stands applied to `x` alone, and what stands there mentions `x` alone. The `let`s' types mention `y`. The place fits all the same.
/// - `at-no-type`: the side is itself a λ, so the matcher binds `y` at no type, and the kernel refuses a `let` whose type mentions it, where it takes the tree. `w`
///   is met twice, and is not given up.
/// - `names-y-itself`: the other binder is mentioned by the value itself. The place does not fit.
#[test]
fn a_lets_type_is_no_part_of_what_stands_beneath_a_binder() {
    let prelude = &PROGRAMS[..PROGRAMS
        .find("-- one lemma, one place")
        .expect("the prelude's end")];
    let body = |last: &str| {
        let lets: String = (1..=6)
            .map(|i| format!("let s{i} = x (p s{} s{}) in ", i - 1, i - 1))
            .collect();
        format!("let s0 = x (f (f (f (f (f (f (f (f (f (f z)))))))))) in {lets}{last}")
    };
    let (whole, names_y) = (body("p s6 s6"), body("p s6 y"));
    let src = format!(
        "{prelude}
abbrev K : Type 0 → ℕ → Type 0
K A n = A

abbrev another-binder : (G : Type 0 → ℕ) (Q : ℕ → Type 0) (p : ℕ → ℕ → ℕ) (f : ℕ → ℕ) (z : ℕ) (h : (w : (ℕ → ℕ) → ℕ) → G ((y : ℕ) → (x : ℕ → K ℕ y) → Q (w x)) ≡ w (λ _. zero)) → G ((y : ℕ) → (x : ℕ → K ℕ y) → Q ({whole})) ≡ p zero zero
another-binder G Q p f z h = simp h refl

abbrev at-no-type : (Q : ℕ → ℕ → Type 0) (p : ℕ → ℕ → ℕ) (f : ℕ → ℕ) (z : ℕ) (S : ℕ → Type 0) (h : (w : ℕ → (ℕ → ℕ) → ℕ) → (λ (y : ℕ). (x : ℕ → K ℕ y) → Q (w y x) (w y x)) ≡ S) → (λ (y : ℕ). (x : ℕ → K ℕ y) → Q ({whole}) ({whole})) ≡ S
at-no-type Q p f z S h = simp h refl

abbrev names-y-itself : (G : Type 0 → ℕ) (Q : ℕ → Type 0) (p : ℕ → ℕ → ℕ) (f : ℕ → ℕ) (z : ℕ) (h : (w : (ℕ → ℕ) → ℕ) → G ((y : ℕ) → (x : ℕ → K ℕ y) → Q (w x)) ≡ w (λ _. zero)) → G ((y : ℕ) → (x : ℕ → K ℕ y) → Q ({names_y})) ≡ p zero zero
names-y-itself G Q p f z h = simp h refl
"
    );
    with(&src, |c| {
        for n in ["another-binder", "at-no-type"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        let (s, k, m) = verdict(c, "names-y-itself");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
    });
}

/// The second reading comes last: the rounds are made without it until one changes nothing. So what `simp` did without it,
/// it does still, and then perhaps more. In each of these an equation that only the second reading lets apply is listed
/// first, or fits further in, and would lead elsewhere.
#[test]
fn the_second_reading_comes_after_all_that_the_first_can_do() {
    let prelude = &PROGRAMS[..PROGRAMS
        .find("-- one lemma, one place")
        .expect("the prelude's end")];
    let src = format!(
        "{prelude}
abbrev at-one-place : (g : ℕ → ℕ) (F : (ℕ → ℕ) → ℕ) (e₁ : (c : ℕ) → F (λ x. x + c) ≡ zero) (e₂ : (h : ℕ → ℕ) → F h ≡ suc zero) (k : ℕ) → g (F (λ x. x + k)) ≡ g (suc zero)
at-one-place g F e₁ e₂ k = simp (e₁, e₂) refl

abbrev by-a-fact : (g : ℕ → ℕ) (A : ℕ → ℕ) (R : ℕ → Type 0) (E1 : (n : ℕ) → ((x : ℕ) → R (x + n)) → A n ≡ zero) (E2 : (n : ℕ) → A n ≡ suc zero) (rf : (m : ℕ) → (x : ℕ) → R (x + m)) (k : ℕ) → g (A k) ≡ g zero
by-a-fact g A R E1 E2 rf k = simp (E1, E2, rf) refl

abbrev in-a-condition : (g : ℕ → ℕ) (A : ℕ → ℕ) (F : (ℕ → ℕ) → ℕ) (G : ℕ → ℕ) (e : (c : ℕ) → F (λ x. x + c) ≡ G c) (E1 : (n : ℕ) → F (λ x. x + n) ≡ G n → A n ≡ zero) (E2 : (n : ℕ) → A n ≡ suc zero) (k : ℕ) → g (A k) ≡ g zero
in-a-condition g A F G e E1 E2 k = simp (E1, E2, e) refl

abbrev a-fact-under-a-binder : (g : ℕ → ℕ) (A : ℕ → ℕ) (R : (ℕ → ℕ) → Type 0) (E1 : (n : ℕ) → R (λ x. x + n) → A n ≡ zero) (E2 : (n : ℕ) → A n ≡ suc zero) (rf : (m : ℕ) → R (λ x. x + m)) (k : ℕ) → g (A k) ≡ g (suc zero)
a-fact-under-a-binder g A R E1 E2 rf k = simp (E1, E2, rf) refl

abbrev a-condition-under-a-binder : (g : ℕ → ℕ) (A : ℕ → ℕ) (F : (ℕ → ℕ) → ℕ) (e : (c : ℕ) → F (λ x. x + c) ≡ zero) (E1 : (n : ℕ) → F (λ x. x + n) ≡ zero → A n ≡ zero) (E2 : (n : ℕ) → A n ≡ suc zero) (k : ℕ) → g (A k) ≡ g (suc zero)
a-condition-under-a-binder g A F e E1 E2 k = simp (E1, E2, e) refl

abbrev further-in : (g : ℕ → ℕ) (F : (ℕ → ℕ) → ℕ) (G H : ℕ → ℕ) (e : (c : ℕ) → F (λ x. x + c) ≡ G c) (eH : (h : ℕ → ℕ) → H (F h) ≡ zero) (k : ℕ) → g (H (F (λ x. x + k))) ≡ g zero
further-in g F G H e eH k = simp (e, eH) refl

abbrev and-then-more : (g : ℕ → ℕ) (F : (ℕ → ℕ) → ℕ) (e : (c : ℕ) → F (λ x. x + c) ≡ c + zero) (k : ℕ) → g (F (λ x. x + (k + zero))) ≡ g k
and-then-more g F e k = simp (e, +-zero) refl

abbrev alone-in-a-condition : (g : ℕ → ℕ) (A : ℕ → ℕ) (F : (ℕ → ℕ) → ℕ) (G : ℕ → ℕ) (e : (c : ℕ) → F (λ x. x + c) ≡ G c) (E1 : (n : ℕ) → F (λ x. x + n) ≡ G n → A n ≡ zero) (k : ℕ) → g (A k) ≡ g zero
alone-in-a-condition g A F G e E1 k = simp (E1, e) refl

"
    );
    with(&src, |c| {
        for n in [
            "at-one-place",
            // (`E1`'s condition needs no second reading: it is entered, and `rf` proves what is then left. So `E1` is applied.)
            "by-a-fact",
            // (nor does this one: `e`, a hypothesis, proves it whole, its `c` shown by `G c`)
            "in-a-condition",
            // (Here only the second reading shows `m`, or `c`, which stands under a λ alone. So `E2`, which the first reading can
            // apply, is applied, though `E1` is listed before it.)
            "a-fact-under-a-binder",
            "a-condition-under-a-binder",
            "further-in",
            // (rounds without it, one with it, and rounds without it again)
            "and-then-more",
            // (where nothing else applies, a condition's own rounds may use it too)
            "alone-in-a-condition",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
    });
}

/// Rounds after the first: from right to left too, inside a stuck `coe`, and there with a side condition that rounds of its own prove.
#[test]
fn a_later_round_rewrites_what_an_earlier_one_has_left() {
    let prelude = &PROGRAMS[..PROGRAMS
        .find("-- one lemma, one place")
        .expect("the prelude's end")];
    let idle = "abbrev it : (g f : ℕ → ℕ) (e : (n : ℕ) → n ≡ f (f n)) (k : ℕ) → g (k + zero) ≡ g k
it g f e k = simp (+-zero, ← e) refl";
    let two_rounds = "abbrev it : (g : ℕ → ℕ) (k : ℕ) → g ((k + zero) + zero) ≡ g k
it g k = simp +-zero refl";
    let back = "abbrev it : (g f : ℕ → ℕ) (e : (n : ℕ) → n ≡ f (f n)) (k : ℕ) → g (f (f (f (f (k + zero))))) ≡ g k
it g f e k = simp (+-zero, ← e) refl";
    let stuck = "abbrev it : (A : Type 0) (p : A ≡ ℕ) (a : ℕ → A) (g : ℕ → ℕ) (k : ℕ) → g (coe 0 1 (j. p j) (a ((k + zero) + zero))) ≡ g (coe 0 1 (j. p j) (a k))
it A p a g k = simp +-zero refl";
    let condition = "abbrev it : (A : Type 0) (p : A ≡ ℕ) (a : ℕ → A) (g h w : ℕ → ℕ) (e : (n : ℕ) → h n ≡ n → w n ≡ n) (hk : (n : ℕ) → h n ≡ n) (k : ℕ) → g (coe 0 1 (j. p j) (a (w (k + zero)))) ≡ g (coe 0 1 (j. p j) (a k))
it A p a g h w e hk k = simp (+-zero, e, hk) refl";
    for text in [idle, two_rounds, back, stuck, condition] {
        with(&format!("{prelude}\n{text}\n"), |c| {
            let (s, k, m) = verdict(c, "it");
            assert_eq!(s, Status::Admitted, "{k:?} {m}");
        });
    }
}

/// The extra round, with the second reading, finds what stands under a λ or a Π alone, and changes nothing where the first reading has read all.
#[test]
fn the_extra_round_reads_the_binders_that_were_passed_over() {
    let prelude = &PROGRAMS[..PROGRAMS
        .find("-- one lemma, one place")
        .expect("the prelude's end")];
    let admitted = |text: &str| {
        let src = format!("{prelude}\n{text}\n");
        antt_terms::with_large_stack(move |_| {
            let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let (s, k, m) = verdict(&c, "it");
            assert_eq!(s, Status::Admitted, "{k:?} {m}");
        })
    };
    // (`e` fits at `f k`, and nothing proves `C k`: no binder anywhere)
    let none = "abbrev it : (g f : ℕ → ℕ) (C : ℕ → Type 0) (e : (n : ℕ) → C n → f n ≡ n) (k : ℕ) → g (f (k + zero)) ≡ g (f k)
it g f C e k = simp (e, +-zero) refl";
    admitted(none);
    // (Nor does a λ that a variable of the equation stands for count: the first reading has read it. Here `c` is left open
    // and `C c` mentions it, so nothing else keeps the round away.)
    let read = "abbrev it : (g : ℕ → ℕ) (F : (ℕ → ℕ) → ℕ) (C : ℕ → Type 0) (e : (h : ℕ → ℕ) (c : ℕ) → C c → F h ≡ zero) (k : ℕ) → g (F (λ x. x + (k + zero))) ≡ g (F (λ x. x + k))
it g F C e k = simp (e, +-zero) refl";
    admitted(read);
    // (nor a λ of the side, unread, if what is left open is a side condition, which the side cannot show)
    let beside = "abbrev it : (g : ℕ → ℕ) (F : ℕ → (ℕ → ℕ) → ℕ) (C : ℕ → Type 0) (e : (c : ℕ) → C c → F c (λ x. x + c) ≡ zero) (k : ℕ) → g (F k (λ x. x + (k + zero))) ≡ g (F k (λ x. x + k))
it g F C e k = simp (e, +-zero) refl";
    admitted(beside);
    // (`c` stands only under the λ)
    let some = "abbrev it : (g : ℕ → ℕ) (F : (ℕ → ℕ) → ℕ) (e : (c : ℕ) → F (λ x. x + c) ≡ c) (k : ℕ) → g (F (λ x. x + k)) ≡ g k
it g F e k = simp e refl";
    admitted(some);
    // (the condition is a bare Π, in which the fact's `n` stands)
    let fact = "abbrev it : (f g : ℕ → ℕ) (P : ℕ → Type 0) (e : (n : ℕ) → (P n → ⊥) → g n ≡ n) (np : (n : ℕ) → P n → ⊥) (k : ℕ) → f (g k) ≡ f k
it f g P e np k = simp (e, np) refl";
    admitted(fact);
}

/// Where a list is opened, a lemma's record arguments are settled by the givens that fit them, and what a given's type shows
/// for another argument is settled with it. A given does not extend a copy of the lemma that would then be ill typed. Here
/// `x`'s type has `B.op` where the lemma has `M.op`, which would settle `M` as `B`, of another record type.
#[test]
fn a_copy_of_a_lemma_is_made_only_if_its_settled_arguments_are_of_their_types() {
    let prelude = &PROGRAMS[..PROGRAMS
        .find("-- one lemma, one place")
        .expect("the prelude's end")];
    let src = format!(
        "{prelude}
record Mag (A : Type 0) : Type 0 where
  op : A → A → A

record Big (A : Type 0) : Type 0 where
  op : A → A → A
  e : A

record Idem (A : Type 0) (f : A → A → A) : Type 0 where
  idem : (a : A) → f a a ≡ a

abbrev L : (A : Type 0) (M : Mag A) (x : Idem A M.op) (a : A) → M.op a a ≡ a
L A M x a = x.idem a

abbrev listed : (A : Type 0) (B : Big A) (x : Idem A B.op) (g : A → A) (a : A) → g (B.op a a) ≡ g a
listed A B x g a = let M : Mag A = record {{ op = B.op }} in simp (L, M, x) refl

abbrev in-another-order : (A : Type 0) (B : Big A) (x : Idem A B.op) (g : A → A) (a : A) → g (B.op a a) ≡ g a
in-another-order A B x g a = let M : Mag A = record {{ op = B.op }} in simp (x, M, L) refl

abbrev written : (A : Type 0) (B : Big A) (x : Idem A B.op) (g : A → A) (a : A) → g (B.op a a) ≡ g a
written A B x g a = let M : Mag A = record {{ op = B.op }} in simp (L A M x) refl

abbrev no-record : (A : Type 0) (B : Big A) (x : Idem A B.op) (g : A → A) (a : A) → g (B.op a a) ≡ g a
no-record A B x g a = simp (L, x) refl

abbrev a-later-entry : (A : Type 0) (B : Big A) (x : Idem A B.op) (g : A → A) (a : A) (h : B.op a a ≡ a) → g (B.op a a) ≡ g a
a-later-entry A B x g a h = simp (L, x, h) refl

abbrev two : (A : Type 0) (B C : Big A) (x : Idem A B.op) (g : A → A → A) (a : A) → g (B.op a a) (C.op a a) ≡ g a (C.op a a)
two A B C x g a = let M : Mag A = record {{ op = B.op }} in let N : Mag A = record {{ op = C.op }} in simp (L, M, N, x) refl

abbrev shown-by-a-type : (A : Type 0) (M₁ M₂ : Mag A) (x : Idem A M₂.op) (g : A → A) (a : A) → g (M₂.op a a) ≡ g a
shown-by-a-type A M₁ M₂ x g a = simp (L, M₁, x) refl

record Two (A : Type 0) (f g : A → A → A) : Type 0 where
  sw : (a b : A) → f a b ≡ g a a

abbrev L2 : (A : Type 0) (M : Mag A) (x : Two A M.op M.op) (a b : A) → M.op a b ≡ M.op a a
L2 A M x a b = x.sw a b

abbrev shown-twice : (A : Type 0) (B C : Mag A) (x : Two A B.op C.op) (g : A → A) (a b : A) (h : B.op a b ≡ B.op a a) → g (B.op a b) ≡ g (B.op a a)
shown-twice A B C x g a b h = simp (L2, x, h) refl

abbrev shown-twice-alike : (A : Type 0) (B : Mag A) (x : Two A B.op B.op) (g : A → A) (a b : A) → g (B.op a b) ≡ g (B.op a a)
shown-twice-alike A B x g a b = simp (L2, x) refl

record MagL {{ℓ}} (A : Type ℓ) : Type ℓ where
  op : A → A → A

record IdemL {{ℓ}} (A : Type ℓ) (f : A → A → A) : Type ℓ where
  idem : (a : A) → f a a ≡ a

abbrev LL {{ℓ}} : (A : Type ℓ) (M : MagL A) (x : IdemL A M.op) (a : A) → M.op a a ≡ a
LL A M x a = x.idem a

abbrev at-a-level : (M : MagL (Type 0)) (x : IdemL (Type 0) M.op) (g : Type 0 → ℕ) (T : Type 0) → g (M.op T T) ≡ g T
at-a-level M x g T = simp (LL, M, x) refl

record Law {{ℓ}} (X : Type ℓ) : Type ℓ where
  law : (n : ℕ) → n + zero ≡ n

abbrev K2 {{ℓ}} : (X : Type ℓ) (R : Law X) (n : ℕ) → n + zero ≡ n
K2 X R n = R.law n

abbrev only-the-copy : (R₀ : Law (Type 0)) (g : ℕ → ℕ) (n : ℕ) → g (n + zero) ≡ g n
only-the-copy R₀ g n = simp (K2, R₀) refl

abbrev mkLaw {{ℓ}} : {{X : Type ℓ}} → X → Law X
mkLaw x = record {{ law = +-zero }}

abbrev a-map-applied : (g : ℕ → ℕ) (n : ℕ) → g (n + zero) ≡ g n
a-map-applied g n = simp (K2, mkLaw zero) refl

abbrev a-let : (g : ℕ → ℕ) (n : ℕ) → g (n + zero) ≡ g n
a-let g n = let R : Law ℕ = mkLaw zero in simp (K2, R) refl

record BigL {{ℓ}} (A : Type ℓ) : Type ℓ where
  op : A → A → A
  e : A

abbrev mkIdem {{ℓ}} : {{A : Type ℓ}} (f : A → A → A) → ((a : A) → f a a ≡ a) → IdemL A f
mkIdem f h = record {{ idem = h }}

abbrev a-map-applied-that-shows-amiss : (B : BigL ℕ) (h : (a : ℕ) → B.op a a ≡ a) (g : ℕ → ℕ) (a : ℕ) → g (B.op a a) ≡ g a
a-map-applied-that-shows-amiss B h g a = simp (LL, mkIdem B.op h, h) refl

data W : Type 0 where
  w : (ℕ → ℕ) → ℕ → W

record LawP (X : Type 0) (T : Type 0) : Type 0 where
  it : T

abbrev KB : (X : Type 0) (g : ℕ → ℕ) (R : LawP X ((n : ℕ) → g n ≡ n)) (n : ℕ) → w g n ≡ w (λ m. m) n
KB X g R n = λ i. w (λ m. R.it m i) n

abbrev open-under-a-Π : (h : ℕ → ℕ) (R₀ : LawP ℕ ((n : ℕ) → h n ≡ n)) (n : ℕ) → w h n ≡ w (λ m. m) n
open-under-a-Π h R₀ n = simp (KB, R₀) refl

record LawF (X : Type 0) (P : ℕ → ℕ) : Type 0 where
  fix : (n : ℕ) → P n ≡ n

abbrev KF : (X : Type 0) (g : ℕ → ℕ) (R : LawF X (λ m. g m)) (n : ℕ) → w g n ≡ w (λ m. m) n
KF X g R n = λ i. w (λ m. R.fix m i) n

abbrev open-under-a-λ : (h : ℕ → ℕ) (R₀ : LawF ℕ (λ m. h m)) (n : ℕ) → w h n ≡ w (λ m. m) n
open-under-a-λ h R₀ n = simp (KF, R₀) refl

record LawFL {{ℓ}} (X : Type ℓ) (P : ℕ → ℕ) : Type 0 where
  fix : (n : ℕ) → P n ≡ n

abbrev KFL {{ℓ}} : (X : Type ℓ) (g : ℕ → ℕ) (R : LawFL X (λ m. g m)) (n : ℕ) → w g n ≡ w (λ m. m) n
KFL X g R n = λ i. w (λ m. R.fix m i) n

abbrev open-under-a-λ-at-a-level : (h : ℕ → ℕ) (R₀ : LawFL (Type 0) (λ m. h m)) (n : ℕ) → w h n ≡ w (λ m. m) n
open-under-a-λ-at-a-level h R₀ n = simp (KFL, R₀) refl

record LawM (A : Type 0) (f : A → A → A) (T : Type 0) : Type 0 where
  it : T

abbrev KM : (A : Type 0) (g : ℕ → ℕ) (M : Mag A) (R : LawM A M.op ((n : ℕ) → g n ≡ n)) (n : ℕ) → w g n ≡ w (λ m. m) n
KM A g M R n = λ i. w (λ m. R.it m i) n

abbrev a-record-shown-after-an-open-one : (A : Type 0) (M₀ : Mag A) (h : ℕ → ℕ) (R₀ : LawM A M₀.op ((n : ℕ) → h n ≡ n)) (n : ℕ) → w h n ≡ w (λ m. m) n
a-record-shown-after-an-open-one A M₀ h R₀ n = simp (KM, R₀) refl

abbrev levels-clash : (M₀ : MagL ℕ) (M₁ : MagL (Type 0)) (x₀ : IdemL ℕ M₀.op) (hf : (M : MagL (Type 0)) → IdemL (Type 0) M.op) (g₀ : ℕ → Type 0 → ℕ) (n : ℕ) (T : Type 0) → g₀ (M₀.op n n) (M₁.op T T) ≡ g₀ n T
levels-clash M₀ M₁ x₀ hf g₀ n T = simp (LL, M₀, M₁, x₀, hf) refl

abbrev levels-clash-and-a-later-entry : (M₀ : MagL ℕ) (M₁ : MagL (Type 0)) (x₀ : IdemL ℕ M₀.op) (hf : (M : MagL (Type 0)) → IdemL (Type 0) M.op) (g₀ : ℕ → Type 0 → ℕ) (n : ℕ) (T T₂ : Type 0) (h : M₁.op T T ≡ T₂) → g₀ (M₀.op n n) (M₁.op T T) ≡ g₀ n T₂
levels-clash-and-a-later-entry M₀ M₁ x₀ hf g₀ n T T₂ h = simp (LL, M₀, M₁, x₀, hf, h) refl
"
    );
    with(&src, |c| {
        for n in [
            // (`x` does not extend the copy where the list is opened; at the place, with `M` settled, it is of the type that is wanted)
            "listed",
            "in-another-order",
            // (the arguments written: no given is asked)
            "written",
            // (nothing supplies `M`, so `L` is not applied, and the place is free for `h`)
            "a-later-entry",
            // (a copy for each of `M` and `N`, neither extended by `x`; at the place `x` is of the type that the first wants)
            "two",
            // (`x`'s type shows `M₂`, which is a `Mag A`: the copy is well typed, and `M₂` stands, not the listed `M₁`)
            "shown-by-a-type",
            // (`x`'s type shows `M` as `B` and then as `C`: that copy is not well typed, and `L2` is taken as if `x` were not listed)
            "shown-twice",
            "shown-twice-alike",
            // (`x` shows `M`, a record: the copy is looked over at the level that the givens' types show)
            "at-a-level",
            // (What is shown is `X`, no record, so nothing is asked. The side shows neither the record nor the level, so nothing but
            // the settled copy will do.)
            "only-the-copy",
            // (Elaboration leaves such a given's type with a solved level metavariable, and the lemma's level is that. What is shown
            // is `X`, no record, so nothing is asked, and nothing compares that level with the same one written otherwise.)
            "a-map-applied",
            "a-let",
            // (and at such a level the copy IS looked over: this given's type shows `B : BigL ℕ` for `M : MagL ℕ`, so it does not
            // extend the copy, and the place is free for `h`)
            "a-map-applied-that-shows-amiss",
            // (The given's type mentions `g` under a binder, where the matcher reads nothing, so `g` stays open, and `R₀` is of its
            // type only at the `g` that the place will show. Such a copy is made. In the first three nothing is asked at all:
            // what is shown, `X`, is no record. In the last `M` is shown, a record, so the kernel is asked, but only as far as `g`.)
            "open-under-a-Π",
            "open-under-a-λ",
            "open-under-a-λ-at-a-level",
            "a-record-shown-after-an-open-one",
            // (the copy at `M₁`, whose level clashes with `x₀`'s, is not made, so the place is `h`'s)
            "levels-clash-and-a-later-entry",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        // (no copy at `M₁`, whose level clashes with `x₀`'s)
        let (s, _, m) = verdict(c, "levels-clash");
        assert_eq!(s, Status::Rejected, "{m}");
        // (what `x`'s type would show for `M` is no `Mag A`: it is not taken, and nothing else supplies `M`)
        let (s, k, m) = verdict(c, "no-record");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
    });
}

/// A copy of a lemma that is ill typed at a place does not fit that place: each argument that was settled where the list was opened is
/// checked against its type there. Here the listed `r₀` shows `zero` for `x : A`, and `A` stands in its type only under a binder, which
/// the matcher does not read. So the copy of `LP` with `r₀` matches the place at `A := B`, where `zero` is no `B`. (Were it put, the
/// kernel would refuse the line, the place be left alone, and no later equation tried there.) There are two copies with `r₀`. By the matcher's second
/// reading, which reads that λ, `A` is `ℕ`, and `M` is not of its type at the place. By the first reading alone `zero` waits beside the copy, and is not of its type at the place.
#[test]
fn a_copy_of_a_lemma_that_is_ill_typed_at_a_place_does_not_fit_it() {
    let prelude = &PROGRAMS[..PROGRAMS
        .find("-- one lemma, one place")
        .expect("the prelude's end")];
    let lp = "(LP : (A : Type 0) (M : MagI A) (x : A) (r : Pt (λ _. A) x) (a : A) → M.op a a ≡ a) (B : Type 0) (M : MagI B) \
        (r₀ : Pt (λ _. ℕ) zero)";
    let src = format!(
        "{prelude}
record MagI (A : Type 0) : Type 0 where
  op : A → A → A

record Pt (F : ℕ → Type 0) (x : F zero) : Type 0 where
  it : ℕ

abbrev a-later-entry : {lp} (g : B → B) (b : B) (h : M.op b b ≡ b) → g (M.op b b) ≡ g b
a-later-entry LP B M r₀ g b h = simp (LP, r₀, h) refl

abbrev a-later-copy : {lp} (y : B) (r₁ : Pt (λ _. B) y) (g : B → B) (b : B) → g (M.op b b) ≡ g b
a-later-copy LP B M r₀ y r₁ g b = simp (LP, r₀, r₁) refl

abbrev nothing-later : {lp} (g : B → B) (b : B) → g (M.op b b) ≡ g b
nothing-later LP B M r₀ g b = simp (LP, r₀) refl
"
    );
    with(&src, |c| {
        for n in ["a-later-entry", "a-later-copy"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
            let d = (c.decls.iter().find(|d| d.name == n)).expect("reported");
            assert!(
                !(d.notes.iter()).any(|(_, m)| m.contains("left alone")),
                "{n}: {:?}",
                d.notes
            );
        }
        let (s, k, m) = verdict(c, "nothing-later");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
        let why = "a part looks like an instance of `LP`, but with the arguments that `r₀` settled for it the instance is ill typed there";
        assert!(m.contains(why), "{m}");
    });
}

/// In the round with the second reading only those equations are tried that it may treat differently from the round before,
/// which changed nothing. The lines are the same as if all were tried.
#[test]
fn the_round_with_the_second_reading_tries_only_what_it_might_treat_otherwise() {
    let prelude = &PROGRAMS[..PROGRAMS
        .find("-- one lemma, one place")
        .expect("the prelude's end")];
    // (`+-zero` and `+-suc` fit nothing, raise nothing, and are skipped in the round that finds `c`)
    let idle = format!(
        "{prelude}
abbrev idle : (g : ℕ → ℕ) (F : (ℕ → ℕ) → ℕ) (e : (c : ℕ) → F (λ x. x + c) ≡ c) (k : ℕ) → g (F (λ x. x + k)) ≡ g k
idle g F e k = simp (+-zero, +-suc, e) refl
"
    );
    with(&idle, |c| {
        let (s, k, m) = verdict(c, "idle");
        assert_eq!(s, Status::Admitted, "{k:?} {m}");
    });
    let src = format!(
        "{prelude}
abbrev in-a-condition : (g : ℕ → ℕ) (A : ℕ → ℕ) (F : (ℕ → ℕ) → ℕ) (G : ℕ → ℕ) (e : (c : ℕ) → F (λ x. x + c) ≡ G c) (E1 : (n : ℕ) → F (λ x. x + n) ≡ G n → A n ≡ zero) (k : ℕ) → g (A k) ≡ g zero
in-a-condition g A F G e E1 k = simp (+-zero, E1, e) refl

abbrev cst : ℕ → ℕ → ℕ
cst a b = a

abbrev no-round : (f g : ℕ → ℕ) (R : (ℕ → ℕ) → Type 0) (e : (n : ℕ) → R (λ x. cst x n) → g n ≡ n) (rf : (m : ℕ) → R (λ x. cst x m)) (k : ℕ) → f (g k) ≡ f k
no-round f g R e rf k = simp (e, rf) refl

abbrev in-another's-round : (f : ℕ → ℕ → ℕ) (g : ℕ → ℕ) (F : (ℕ → ℕ) → ℕ) (R : (ℕ → ℕ) → Type 0) (e : (n : ℕ) → R (λ x. cst x n) → g n ≡ n) (rf : (m : ℕ) → R (λ x. cst x m)) (t : (c : ℕ) → F (λ x. suc c) ≡ c) (k : ℕ) → f (g k) (F (λ x. suc x)) ≡ f k (F (λ x. suc x))
in-another's-round f g F R e rf t k = simp (e, rf, t) refl

abbrev G' : ((ℕ → ℕ) → ℕ) → ℕ → ℕ
G' F c = F (λ x. x + c)

abbrev fl' : (F : (ℕ → ℕ) → ℕ) (c : ℕ) → F (λ x. x + c) ≡ G' F c
fl' F c = refl

abbrev frozen-first : (F : (ℕ → ℕ) → ℕ) (W : ℕ → Type 0) (H : (n : ℕ) → W n → ℕ → ℕ) (Good : (ℕ → ℕ) → Type 0) (e : (h : ℕ → ℕ) → Good h → F h ≡ zero) (k : ℕ) (gk : Good (λ x. x + k)) (v : W (F (λ x. x + k))) → H (F (λ x. x + k)) v (F (λ x. x + x)) ≡ H (F (λ x. x + k)) v (F (λ x. x + x))
frozen-first F W H Good e k gk v = simp (e, fl' F, gk) refl

abbrev frozen-after : (F : (ℕ → ℕ) → ℕ) (W : ℕ → Type 0) (H : (n : ℕ) → W n → ℕ → ℕ) (Good : (ℕ → ℕ) → Type 0) (e : (h : ℕ → ℕ) → Good h → F h ≡ zero) (k : ℕ) (gk : Good (λ x. x + k)) (v : W (F (λ x. x + k))) → H (F (λ x. x + k)) v (F (λ x. x + x)) ≡ H (F (λ x. x + k)) v (F (λ x. x + x))
frozen-after F W H Good e k gk v = simp (fl' F, e, gk) refl
"
    );
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        for d in &c.decls {
            assert!(
                !d.errors.iter().any(|e| e.kind == EK::Internal),
                "{}: {:?}",
                d.name,
                d.errors
            );
        }
        for n in [
            // (`E1`'s side condition is proved by `e` in rounds of its own, the last of which leaves `e`'s `c` open under a
            // λ. So `E1` is tried again, and so is `e` in its condition's rounds. `+-zero` is listed to be skipped, in
            // both.)
            "in-a-condition",
            // (`e`'s side condition is proved by the fact `rf`, whose `m` stands only under a λ and is a premise by conversion,
            // since `cst x m` is `x`. A premise is searched for, and `k` is of its type.)
            "no-round",
            "in-another's-round",
            // (`fl' F` is listed before `e`, so in the round with the second reading it rewrites `F (λ x. x + k)` before
            // `e` is tried there)
            "frozen-after",
        ] {
            let (s, k, m) = verdict(&c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        // (`e` is put at the `F (λ x. x + k)` on which `v`'s type depends, where the kernel refuses it, in each round. It
        // raises no flag, and is tried again all the same: if it were skipped, `fl' F`, which is listed after it, would be
        // tried there.)
        let (s, k, m) = verdict(&c, "frozen-first");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteMotiveIllTyped)),
            "{m}"
        );
    });
}

/// The goal is read with its solved metavariables written out. Here `dq`'s first argument is a blank that `refl` has solved by
/// `(x, zero)` when `simp` is met, and the goal was made before: as a value it still spells `(?a).0` where `x` stands. This guards against
/// `simp` taking that spelling for another term than `x`, and rewriting it along the loop `e : x ≡ x`, which it passes over where the pair
/// is written.
#[test]
fn a_solved_blank_is_read_as_what_it_stands_for() {
    let src = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

data D : ℕ → Type 0 where
  mk : (n : ℕ) → D n

abbrev dq : (a b : ℕ × ℕ) → a ≡ b → (P : ℕ × ℕ → Type 0) → P a → P a
dq a b w P p = p

abbrev blank : (x : ℕ) → x ≡ x → D x → D x
blank x e d = dq _ (x, zero) refl (λ q. D q.0) (simp e d)

abbrev written : (x : ℕ) → x ≡ x → D x → D x
written x e d = dq (x, zero) (x, zero) refl (λ q. D q.0) (simp e d)
"#;
    with(src, |c| {
        for n in ["blank", "written"] {
            let (status, kind, said) = verdict(c, n);
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::RewriteNoOccurrence)),
                "{n}: {said}"
            );
            assert!(
                said.contains("would leave the term as it is written"),
                "{n}: {said}"
            );
        }
    });
}

/// A `simp` whose call has waited for its goal (spec §4.5 "A check waits for its type") costs the kernel what the same call costs with
/// the implicit written. The first run types the entries of its list before it looks at the goal, and owes each to the
/// declaration's kernel task; that run is dropped, and its debts with it. (Left standing, each entry was checked twice.)
#[test]
fn a_simp_that_has_waited_owes_the_kernel_nothing_twice() {
    let src = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev use1 : {A : Type 0} → A → (A → ℕ) → ℕ
use1 a f = f a

bare : (n : ℕ) (e : n + zero ≡ n) (P : ℕ → Type 0) (q : P n) (f : P (n + zero) → ℕ) → ℕ
bare n e P q f = use1 (simp (e, e, e, e) q) f

written : (n : ℕ) (e : n + zero ≡ n) (P : ℕ → Type 0) (q : P n) (f : P (n + zero) → ℕ) → ℕ
written n e P q f = use1 {A = P (n + zero)} (simp (e, e, e, e) q) f
"#;
    with(src, |c| {
        let kernel = |n: &str| {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
            (c.decls.iter().find(|d| d.name == n).expect("reported"))
                .steps
                .kernel
        };
        assert_eq!(kernel("bare"), kernel("written"));
    });
}

/// An entry that is no bare name is a function of the implicit arguments that come after all that it writes, as it is of the explicit ones
/// that it leaves off: they are found for each instance. A record's field with an implicit argument is such an entry,
/// and has no bare name. One that comes BEFORE a written one is a metavariable, over which the entry is bound if it stays open.
#[test]
fn an_entry_is_a_function_of_the_implicit_arguments_after_all_that_it_writes() {
    let src = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

f : ℕ → ℕ
f n = n

g : ℕ → ℕ → ℕ
g a b = a

data Pos : ℕ → Type 0 where
  pos : (n : ℕ) → Pos (suc n)

wrap {ℓ} : {A : Type ℓ} → A → A
wrap a = a

wrap-is {ℓ} : {A : Type ℓ} (a : A) → wrap a ≡ a
unfolding wrap
wrap-is a = λ i. a

after : (k : ℕ) {a : ℕ} → f a ≡ a
unfolding f
after k {a} = λ i. a

before : {a : ℕ} (k : ℕ) → f a ≡ a
unfolding f
before {a} k = λ i. a

one-element : (k : ℕ) {u : Unit {0}} {v : ℕ → Unit {0} × Unit {0}} → f k ≡ k
unfolding f
one-element k = λ i. k

partial : (n : ℕ) (i : 𝕀) → [ i = 0 ] → {u : Unit {0}} → f n ≡ n
unfolding f
partial n i = λ j. n

partial' : (n : ℕ) (i : 𝕀) {v : Unit {0}} → [ i = 0 ] → {u : Unit {0}} → f n ≡ n
unfolding f
partial' n i = λ j. n

partial'' : (i : 𝕀) → [ i = 0 ] → {a : ℕ} → f a ≡ a
unfolding f
partial'' i {a} = λ j. a

record Law : Type 0 where
  law : {a : ℕ} → f a ≡ a
  back : {a : ℕ} → a ≡ f a
  law-given : (p : Pos (suc zero)) {a : ℕ} → f a ≡ a
  law-after : (k : ℕ) {a : ℕ} → f a ≡ a
  law-before : {a : ℕ} (k : ℕ) → f a ≡ a
  law-if : {a : ℕ} → Pos a → f a ≡ a
  is-pos : {a : ℕ} → Pos (suc a)

-- controls: bare names
bare-after : (n : ℕ) → f n ≡ n
bare-after n = simp (after)

bare-before : (n : ℕ) → f n ≡ n
bare-before n = simp (before)

-- after a written argument
after-a-written-one : (n : ℕ) → f n ≡ n
after-a-written-one n = simp (after zero)

a-fields-after-a-written-one : (L : Law) (n : ℕ) → f n ≡ n
a-fields-after-a-written-one L n = simp (L.law-after zero)

-- a field that writes nothing
a-field : (L : Law) (n : ℕ) → f n ≡ n
a-field L n = simp L.law

-- the level alone is written
the-level-alone : (n : ℕ) → wrap n ≡ n
the-level-alone n = simp (wrap-is {0})

-- one entry, two instances
two-instances : (L : Law) (n m : ℕ) → g (f n) (f m) ≡ g n m
two-instances L n m = simp L.law

right-to-left : (L : Law) (n : ℕ) → f n ≡ n
right-to-left L n = simp (← L.back)

at-a-hypothesis : (L : Law) (Q : ℕ → Type 0) (n : ℕ) → Q (f n) → Q n
at-a-hypothesis L Q n h = simp L.law at h

-- an explicit argument behind the implicit one is a side condition, as for a bare name
a-side-condition : (L : Law) (n : ℕ) → Pos n → f n ≡ n
a-side-condition L n h = simp L.law-if

no-proof-of-the-side-condition : (L : Law) (n : ℕ) → f n ≡ n
no-proof-of-the-side-condition L n = simp L.law-if

declared-if : {a : ℕ} → Pos a → f a ≡ a
unfolding f
declared-if {a} p = λ i. a

no-proof-of-a-bare-names : (n : ℕ) → f n ≡ n
no-proof-of-a-bare-names n = simp (declared-if)

-- a fact, for a side condition and for `search`
a-fact : (L : Law) (n : ℕ) → f (suc n) ≡ suc n
a-fact L n = simp (L.law-if, L.is-pos)

by-search : (L : Law) (n : ℕ) → Pos (suc n)
by-search L n = search L.is-pos

-- a trailing argument whose type has one element is no open argument: it has that element (spec §5.2)
of-one-element-types : (n : ℕ) → f n ≡ n
of-one-element-types n = simp (one-element n)

-- so too behind a face's proof, which is supplied on the way
behind-a-proof : (n : ℕ) → f n ≡ n
behind-a-proof n = simp (partial n 0)

around-a-proof : (n : ℕ) → f n ≡ n
around-a-proof n = simp (partial' n 0)

an-open-one-behind-a-proof : (n : ℕ) → f n ≡ n
an-open-one-behind-a-proof n = simp (partial'' 0)

-- an entry that holds a call of a tactic with a list of its own
a-list-inside : (L : Law) (n : ℕ) → f n ≡ n
a-list-inside L n = simp (L.law-given (search L.is-pos))

-- the implicit argument comes before a written one
before-a-written-one : (n : ℕ) → f n ≡ n
before-a-written-one n = simp (before zero)

a-fields-before-a-written-one : (L : Law) (n : ℕ) → f n ≡ n
a-fields-before-a-written-one L n = simp (L.law-before zero)

-- a blank under a face that the entry itself writes is refused
under-its-own-face : (l : (i : 𝕀) → ([ i = 0 ] → ℕ) → (n : ℕ) → f n ≡ n) (i : 𝕀) (n : ℕ) → f n ≡ n
unfolding g
under-its-own-face l i n = simp (l i ([ i = 0 ↦ _ ]))
"#;
    with(src, |c| {
        for n in [
            "bare-after",
            "bare-before",
            "after-a-written-one",
            "a-fields-after-a-written-one",
            "a-field",
            "the-level-alone",
            "two-instances",
            "right-to-left",
            "at-a-hypothesis",
            "a-side-condition",
            "a-fact",
            "by-search",
            "of-one-element-types",
            "behind-a-proof",
            "around-a-proof",
            "an-open-one-behind-a-proof",
            "a-list-inside",
            "before-a-written-one",
            "a-fields-before-a-written-one",
        ] {
            let (s, _, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {m}");
        }
        // (refused as a bare name is)
        for n in ["no-proof-of-the-side-condition", "no-proof-of-a-bare-names"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::RewriteNoOccurrence)),
                "{n}: {m}"
            );
        }
        let (s, k, m) = verdict(c, "under-its-own-face");
        assert_eq!((s, k), (Status::Rejected, Some(EK::CannotInfer)), "{m}");
    });
}

/// A fact for a side condition may have a level that shows only in the type of something under a binder: `ℓ'` of `→-prop`, whose `B : Type ℓ'` stands under the binder
/// of `A → B`. The round without the second reading asks for one with it, and that round finds the level. The copy at `Type 0` has no level to find.
#[test]
fn a_facts_level_that_only_what_stands_under_a_binder_tells_is_found() {
    let src = "\
infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

data IsP {ℓ} (A : Type ℓ) : Type ℓ where
  is-p : ((x y : A) → x ≡ y) → IsP A

→-prop {ℓ ℓ'} : (A : Type ℓ) (B : Type ℓ') → IsP B → IsP (A → B)
→-prop A B (is-p p) = is-p (λ f g i x. p (f x) (g x) i)

→-prop₀ : (A : Type 0) (B : Type 0) → IsP B → IsP (A → B)
→-prop₀ A B (is-p p) = is-p (λ f g i x. p (f x) (g x) i)

same {ℓ} : (A : Type ℓ) → A → A
same A x = x

same-of-a-prop {ℓ} : (A : Type ℓ) → IsP A → (x : A) → same A x ≡ x
same-of-a-prop A (is-p p) x = p (same A x) x

by-the-fact : (A B : Type 0) → IsP B → (g : A → B) → same (A → B) g ≡ g
by-the-fact A B p g = simp (same-of-a-prop, →-prop, p) (λ _. g)

by-its-copy : (A B : Type 0) → IsP B → (g : A → B) → same (A → B) g ≡ g
by-its-copy A B p g = simp (same-of-a-prop, →-prop₀, p) (λ _. g)
";
    with(src, |c| {
        for n in ["by-the-fact", "by-its-copy"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
    });
}

/// A small prelude for texts that are checked one by one.
const SMALL: &str = r#"data ℕ : Type 0 where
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

axiom +-zero : (n : ℕ) → n + zero ≡ n

axiom zero-+ : (n : ℕ) → n ≡ zero + n

data T : Type 0 where
  pt : T
  glue : (a : T) → a ≡ pt

abbrev over : (B : 𝕀 → Type 0) (x : B 0) → (i : 𝕀) → B i [ i = 0 ↦ x | i = 1 ↦ coe 0 1 (j. B j) x ]
over B x = λ i. coe 0 i (j. B j) x

ruleset Turned = (zero-+)

"#;

/// What `simp` finds of its list, that what it is to rewrite is not determined, and that it leaves no path to close, as data: of each row's text the place of the refusal and its whole matter, as `antt report` writes it, so that every field is held, printed or
/// not; and its words, whole. Every variant that is `simp`'s alone has a row, and every form of [`crate::elab::forms::simp::EntryIs`]. (What `simp` and `search` find alike of an entry: `tests/search.rs`.)
#[test]
fn refusals_as_data() {
    use super::matter_decl::{admitted, bare, first_error, hold, hold_words};
    use serde_json::{Value, json};
    let by = |tactic: &str, code: &str, class: &str, found: Value| json!({ "code": code, "class": class, "tactic": bare(tactic), "found": found });
    let of = |code: &str, class: &str, found: Value| by("simp", code, class, found);
    let entry = |written: &str, item: Value, set: Value| json!({ "written": written, "item": item, "brought_by": set });
    let bare_variable = |entry: Value, entry_is: &str| {
        of(
            "simp-side-to-find-is-a-bare-variable",
            "entry-unusable",
            json!({ "entry": entry, "entry_is": { "form": entry_is } }),
        )
    };
    let rows: Vec<(String, &str, Value, &str)> = vec![
        // the side that is to be found is a bare variable: of a definition, turned round by its mark;
        (
            "t : (f : ℕ → ℕ) (k : ℕ) → f k ≡ f (k + zero)\nt f k = simp (← +-zero) refl".into(),
            "← +-zero",
            bare_variable(entry("← +-zero", admitted("+-zero"), Value::Null), "a-definition-or-a-term"),
            "`simp`: the side of `← +-zero` that is to be found is a bare variable, which everything fits, so `simp` would apply it to its own result for ever",
        ),
        // of a term, which `simp` may fill an argument with too, so that it is refused only since the list holds no equation;
        (
            "t : (f : ℕ → ℕ) (e : (n : ℕ) → n ≡ f n) (k : ℕ) → f k ≡ f k\nt f e k = simp e refl".into(),
            "e",
            bare_variable(entry("e", Value::Null, Value::Null), "a-definition-or-a-term"),
            "`simp`: the side of `e` that is to be found is a bare variable, which everything fits, so `simp` would apply it to its own result for ever",
        ),
        // of a member of a set (the list is that set's name alone, so the refusal stands at the name, and the elaborator says beside it what the set stands for);
        (
            "t : (f : ℕ → ℕ) (k : ℕ) → f k ≡ f k\nt f k = simp Turned refl".into(),
            "Turned",
            {
                let mut matter = bare_variable(entry("zero-+", admitted("zero-+"), json!("Turned")), "a-definition-or-a-term");
                matter["added"] = json!([{ "form": "what-the-set-stands-for", "set": "Turned", "members": ["zero-+"], "and_more": false }]);
                matter
            },
            "`simp`: the side of `zero-+` that is to be found is a bare variable, which everything fits, so `simp` would apply it to its own result for ever. (`Turned` is a set: it stands here for `zero-+`.)",
        ),
        // (which the list writes too, further on: `simp` goes by the first mention; and the place is the whole list, so nothing is said of the set)
        (
            "t : (f : ℕ → ℕ) (k : ℕ) → f k ≡ f k\nt f k = simp (Turned, zero-+) refl".into(),
            "(Turned, zero-+)",
            bare_variable(entry("zero-+", admitted("zero-+"), json!("Turned")), "a-definition-or-a-term"),
            "`simp`: the side of `zero-+` that is to be found is a bare variable, which everything fits, so `simp` would apply it to its own result for ever",
        ),
        // (written first, it is the list's own)
        (
            "t : (f : ℕ → ℕ) (k : ℕ) → f k ≡ f k\nt f k = simp (zero-+, Turned) refl".into(),
            "(zero-+, Turned)",
            bare_variable(entry("zero-+", admitted("zero-+"), Value::Null), "a-definition-or-a-term"),
            "`simp`: the side of `zero-+` that is to be found is a bare variable, which everything fits, so `simp` would apply it to its own result for ever",
        ),
        // of a term that is marked: it is refused at once, though the list holds an equation besides;
        (
            "t : (f : ℕ → ℕ) (e : (n : ℕ) → f n ≡ n) (k : ℕ) → f k ≡ f k\nt f e k = simp (← e, +-zero) refl".into(),
            "(← e, +-zero)",
            bare_variable(entry("← e", Value::Null, Value::Null), "a-definition-or-a-term"),
            "`simp`: the side of `← e` that is to be found is a bare variable, which everything fits, so `simp` would apply it to its own result for ever",
        ),
        // of a constructor of a path;
        (
            "t : (x : T) → x ≡ x\nt x = simp glue refl".into(),
            "glue",
            bare_variable(entry("glue", admitted("glue"), Value::Null), "a-constructor"),
            "`simp`: the side of `glue` that is to be found is a bare variable, which everything fits, so `simp` would apply it to its own result for ever",
        ),
        // of a pair of converse functions.
        (
            "t : (U : ℕ → Type 0) (a : ℕ) (same : (X : Type 0) → (X → X) × (X → X)) → U a → U a\nt U a same h = simp same h".into(),
            "same",
            bare_variable(entry("same", Value::Null, Value::Null), "converse-functions"),
            "`simp`: the side of `same` that is to be found is a bare variable, which everything fits, so `simp` does not rewrite by it",
        ),
        // a path over a line of types that varies: of a term, of a definition
        (
            "t : (B : 𝕀 → Type 0) (x : B 0) (y : B 1) (p : (i : 𝕀) → B i [ i = 0 ↦ x | i = 1 ↦ y ]) (g : B 0 → ℕ) (h : ℕ → ℕ) → h (g x) ≡ h (g x)\nt B x y p g h = simp p refl".into(),
            "p",
            of("simp-entry-lies-over-a-line-that-varies", "entry-unusable", json!({ "entry": entry("p", Value::Null, Value::Null) })),
            "`simp` needs homogeneous paths `a ≡ b` (both ends in one type), and the entry `p` ends in a path over a line of types that varies: transport with `coe`/`com` and a line of types that you write yourself",
        ),
        (
            "t : (h : ℕ → ℕ) (k : ℕ) → h k ≡ h k\nt h k = simp over refl".into(),
            "over",
            of("simp-entry-lies-over-a-line-that-varies", "entry-unusable", json!({ "entry": entry("over", admitted("over"), Value::Null) })),
            "`simp` needs homogeneous paths `a ≡ b` (both ends in one type), and the entry `over` ends in a path over a line of types that varies: transport with `coe`/`com` and a line of types that you write yourself",
        ),
        // a path type that shows one end only
        (
            "t : (p : (i : 𝕀) → ℕ [ i = 0 ↦ zero ]) (k : ℕ) → k ≡ k\nt p k = simp p refl".into(),
            "p",
            of("simp-entry-shows-not-both-ends", "entry-unusable", json!({ "entry": entry("p", Value::Null, Value::Null) })),
            "`simp`: the entry `p` does not end in a path `a ≡ b` with both its ends",
        ),
        // no entry is an equation
        (
            "t : (k : ℕ) → k ≡ k\nt k = simp (k, zero) refl".into(),
            "(k, zero)",
            of("simp-list-has-no-equation", "call-ill-formed", json!({})),
            "`simp` needs an equation in its list: none of these entries has a type that ends in a path `a ≡ b`, or in a pair of converse functions `(A → B) × (B → A)`",
        ),
        // what is to be rewritten is open: the elaborator's refusal is held, whole: the goal; the type of a term in hand
        (
            "t : (f : ℕ → ℕ) (k : ℕ) → ℕ\nt f k = let x : f (k + zero) ≡ _ = simp +-zero refl in zero".into(),
            "simp +-zero refl",
            of("simp-what-it-rewrites-is-not-determined", "not-determined-yet", json!({ "rewrites": { "form": "the-goal" }, "refusal": { "kind": "CannotInfer", "matter": "…" } })),
            "`simp`: the goal is not yet determined — it mentions ?2 (`_`). `simp` needs the goal fully determined before it searches the goal (`simp L at h` needs no goal: it rewrites the type of a term `h` that you already have)",
        ),
        (
            "any : {A : Type 0} → A → ℕ\nany x = zero\nt : ℕ\nt = any (simp +-zero at refl)".into(),
            "simp +-zero at refl",
            of("simp-what-it-rewrites-is-not-determined", "not-determined-yet", json!({ "rewrites": { "form": "the-type-of-a-hypothesis" }, "refusal": { "kind": "CannotInfer", "matter": "…" } })),
            "`simp`: the hypothesis's type is not yet determined — it mentions ?2 (the implicit argument {a} of `refl`). `simp` needs the hypothesis's type fully determined before it searches the hypothesis's type",
        ),
        // no last argument, and what is left is no path whose ends are equal: of `simp`; of `rw`, which shares the finding. (What is left is a value, and is printed as the path type that it is.)
        (
            "t : (k : ℕ) → k + zero ≡ suc k\nt k = simp +-zero".into(),
            "simp +-zero",
            of("tactic-leaves-no-path-to-close", "nothing-found", json!({ "tactic": bare("simp"), "left": "k ≡ suc k" })),
            "`simp` has no last argument, so what it leaves must be a path whose two ends are equal, and `k ≡ suc k` is none",
        ),
        (
            "t : (k : ℕ) → k + zero ≡ suc k\nt k = rw +-zero".into(),
            "rw +-zero",
            by("rw", "tactic-leaves-no-path-to-close", "nothing-found", json!({ "tactic": bare("rw"), "left": "k ≡ suc k" })),
            "`rw` has no last argument, so what it leaves must be a path whose two ends are equal, and `k ≡ suc k` is none",
        ),
    ];
    let texts: Vec<String> = (rows.iter())
        .map(|(text, ..)| format!("{SMALL}{text}\n"))
        .collect();
    let held: Vec<(&str, &str, Value)> = (texts.iter().zip(&rows))
        .map(|(text, (_, at, matter, _))| (text.as_str(), *at, matter.clone()))
        .collect();
    hold(&held);
    let said: Vec<&str> = rows.iter().map(|(.., said)| *said).collect();
    hold_words(&held, &said);
    // What each advises, which `hold_words` leaves out: the first eight of their own; four nothing; the next two what the refusal that they hold advises; the last two of their own.
    let advised = [
        "replace the `_` at 31:32 with the term it stands for",
        "give that argument as `refl {a = …}` ({A} beside it is not determined yet either, and may need the same)",
        "give a proof of that as the last argument, `simp L t` (`simp L ?` shows it as a hole's goal), or add what is missing to the list",
        "give a proof of that as the last argument, `rw L t` (`rw L ?` shows it as a hole's goal), or add what is missing to the list",
    ];
    let of_a_side = ["← +-zero", "e", "zero-+", "zero-+", "zero-+", "← e"].map(|entry| {
        format!("write the argument that the bare side of `{entry}` stands for, or apply that equation by hand")
    });
    let of_a_bare_variable = (of_a_side.iter().map(String::as_str)).chain([
        "write the path itself where you need it, `λ i. glue … i`, or prove it by `search glue`",
        "apply the half that you need yourself, as `(same …).0 t` or `(same …).1 t`",
    ]);
    let advised = (of_a_bare_variable.map(Some))
        .chain(std::iter::repeat_n(None, 4))
        .chain(advised.map(Some));
    for (text, wanted) in texts.iter().zip(advised) {
        let e = first_error(text).expect("refused");
        let advice = e.message.advice().map(crate::message::antt_syntax::parts);
        assert_eq!(advice.as_deref(), wanted, "{text}");
    }
    assert_eq!(texts.len(), 16);
}

/// What is tried for an argument that nothing supplies is said ONCE, behind the reasons, however many equations of the list were passed over for want of one; and each of them has its own reason.
#[test]
fn what_is_tried_for_an_argument_is_said_once() {
    use super::matter_decl::first_error;
    const TRIED: &str = ". Where an equation, other than a congruence, fits a part and leaves an argument open, this is tried for the argument: an entry of the list that has exactly its type;";
    const TO_WRITE: &str = "write the argument that an equation leaves open, or list a term of its type or a lemma that proves it";
    for n in [1usize, 2, 5, 10] {
        let each = |f: &dyn Fn(usize) -> String, between: &str| {
            (1..=n).map(f).collect::<Vec<_>>().join(between)
        };
        let binders = each(
            &|i| format!("(g{i} h{i} : ℕ → ℕ) (e{i} : (n : ℕ) → h{i} n ≡ zero → g{i} n ≡ n)"),
            " ",
        );
        let nest = (1..=n)
            .rev()
            .fold("a".to_string(), |inner, i| match inner.as_str() {
                "a" => format!("g{i} a"),
                _ => format!("g{i} ({inner})"),
            });
        let text = format!(
            "{SMALL}t : (f : ℕ → ℕ) {binders} (a : ℕ) → f ({nest}) ≡ f a\nt f {} a = simp ({}) refl\n",
            each(&|i| format!("g{i} h{i} e{i}"), " "),
            each(&|i| format!("e{i}"), ", "),
        );
        let message = first_error(&text).expect("refused").message;
        let said = message.finding();
        assert_eq!(said.matches(TRIED).count(), 1, "{n}: {said}");
        let advice = message.advice().map(crate::message::antt_syntax::parts);
        assert_eq!(advice.as_deref(), Some(TO_WRITE), "{n}: {said}");
        for i in 1..=n {
            let reason = format!(
                "a part looks like an instance of `e{i}`, but the match does not settle one of its arguments, and nothing supplies that argument, whose type is `h{i} "
            );
            assert_eq!(said.matches(&reason).count(), 1, "{n}, e{i}: {said}");
        }
        // (all five reasons and the paragraph, well under a report's cut)
        assert!(n > 5 || said.len() < 3_000, "{n}: {} bytes", said.len());
    }
    // A list whose last reason is of another kind: the paragraph stands behind that, and says itself what it speaks of. And where no argument was wanting, it is not said.
    let mixed = format!(
        "{SMALL}t : (f g h : ℕ → ℕ) (e : (n : ℕ) → h n ≡ zero → g n ≡ n) (r : (n : ℕ) → f n ≡ f n) (a : ℕ) → f (g a) ≡ f a\nt f g h e r a = simp (e, r) refl\n"
    );
    let said = first_error(&mixed).expect("refused").message.finding();
    assert!(said.contains("nothing supplies that argument, whose type is `h a ≡ 0`; `r` fits only where it would leave the term as it is written. Where an equation, other than a congruence, fits a part and leaves an argument open, this is tried for the argument: "), "{said}");
    assert_eq!(said.matches(TRIED).count(), 1, "{said}");
    let none = format!(
        "{SMALL}t : (f : ℕ → ℕ) (r : (n : ℕ) → f n ≡ f n) (a : ℕ) → f a ≡ f a\nt f r a = simp r refl\n"
    );
    let said = first_error(&none).expect("refused").message.finding();
    assert!(
        said.contains("`r` fits only where it would leave the term as it is written"),
        "{said}"
    );
    assert!(!said.contains("is tried for the argument"), "{said}");
}

/// What `simp` says of rounds that go on for ever, WHOLE (spec §4.13, "What goes on for ever"): its four refusals, none of which advises anything apart, and the note that the rounds for a side condition make of one. Other tests
/// hold parts of these sentences. `search` quotes them too: `equations_that_go_on_for_ever_end_the_rule` in tests/search_rewriting.rs.
#[test]
fn what_goes_on_for_ever_is_said_whole() {
    use super::matter_decl::first_error;
    let rows = [
        // (ii) an equation puts back the very term that it has rewritten
        (
            "t : (g f : ℕ → ℕ) (e : (x : ℕ) → g x ≡ g (g x)) (a : ℕ) → f (g a) ≡ f (g a)\nt g f e a = simp e refl",
            "`simp`: `e` has rewritten a term to one that contains that same term, and then that copy too, 3 rounds in a row. `simp` stops here by a rule of thumb, without proof that `e` would be applied for ever. Take `e` out of the list; if the proof needs it, apply it by hand",
        ),
        // (iii) an equation fits its own result, at other arguments
        (
            "t : (h s : ℕ → ℕ) (a : ℕ) (e : (n k : ℕ) → h (n + k) ≡ h (s n + k)) → h (a + a) ≡ h (a + a)\nt h s a e = simp e refl",
            "`simp`: `e` fits its own result again, whatever its arguments are: what it rewrites a term to holds an instance of the side that it rewrites. `simp` has applied it to its own result 8 rounds in a row, and stops here by a rule of thumb, without proof that `e` would be applied for ever. Take `e` out of the list; if the proof needs it, apply it by hand",
        ),
        // (i) a round begins with the goal that an earlier one began with: two equations undo one another
        (
            "t : (f : ℕ → ℕ) (a b : ℕ) (p : a ≡ b) (q : b ≡ a) → f a ≡ f a\nt f a b p q = simp (p, q) refl",
            "`simp` came back to a goal that it had already rewritten: `p`, `q` undo one another, so it would apply them for ever. Take one of them out of the list",
        ),
        // (i) one equation does it alone
        (
            "record R : Type 0 where\n  val : ℕ\n  k : ℕ\n\nt : (P : ℕ → Type 0) (X : R) (e : X ≡ record { val = X.val; k = zero }) (h : P zero) → P X.val\nt P X e h = simp e h",
            "`simp` came back to a goal that it had already rewritten: what `e` rewrites a term to computes back to that term, so `simp` would apply it for ever. Take it out of the list; if the proof needs it, apply it by hand",
        ),
    ];
    let mut wrong = Vec::new();
    for (text, said) in rows {
        let e = first_error(&format!("{SMALL}{text}\n")).expect("refused");
        assert_eq!(e.kind, EK::RewriteUndetermined, "{text}");
        let (found, advice) = (e.message.finding(), e.message.advice().is_some());
        // (the place is the call, which is all that follows the last `= `; nothing is related)
        let src = format!("{SMALL}{text}\n");
        let at_the_call = text.ends_with(&format!("= {}", e.span.text(&src)));
        if found != said || advice || !at_the_call || !e.related.is_empty() {
            wrong.push(format!(
                "SAID {found:?} (advises apart: {advice}; at {:?}; related: {})",
                e.span.text(&src),
                e.related.len()
            ));
        }
    }
    assert!(
        wrong.is_empty(),
        "these say something else:\n{}",
        wrong.join("\n")
    );
    // Admitted, with the note: the rounds of `e`'s side condition go on for ever, so it is not proved, and `e` is not applied. The note quotes the sentence: without the "`simp`: " that it begins with; or, where it begins
    // "`simp` came back …", as it is.
    for (text, note) in [
        (
            "t : (f : ℕ → ℕ → ℕ) (g h : ℕ → ℕ) (e : (n : ℕ) → h n ≡ n → g n ≡ n) (loop : (n : ℕ) → h n ≡ h (h n)) (k : ℕ) → f (g k) (k + zero) ≡ f (g k) k\nt f g h e loop k = simp (e, loop, +-zero) refl",
            "`simp` did not apply `e` at one place: proving its side condition with `simp` would never end. `loop` has rewritten a term to one that contains that same term, and then that copy too, 3 rounds in a row. `simp` stops here by a rule of thumb, without proof that `loop` would be applied for ever. Take `loop` out of the list; if the proof needs it, apply it by hand",
        ),
        (
            "t : (f : ℕ → ℕ → ℕ) (g : ℕ → ℕ) (a b c : ℕ) (e : (n : ℕ) → a ≡ c → g n ≡ n) (p : a ≡ b) (q : b ≡ a) (k : ℕ) → f (g k) (k + zero) ≡ f (g k) k\nt f g a b c e p q k = simp (e, p, q, +-zero) refl",
            "`simp` did not apply `e` at one place: proving its side condition with `simp` would never end. `simp` came back to a goal that it had already rewritten: `p`, `q` undo one another, so it would apply them for ever. Take one of them out of the list",
        ),
    ] {
        let src = format!("{SMALL}{text}\n");
        let whole = src.clone();
        with(&src, move |c| {
            let d = (c.decls.iter().find(|d| d.name == "t")).expect("reported");
            assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
            let notes: Vec<(&str, &str)> = (d.notes.iter())
                .filter(|(_, m)| m.contains("would never end"))
                .map(|(at, m)| (at.text(&whole), &**m))
                .collect();
            let call = text.rsplit("= ").next().expect("a call");
            assert_eq!(notes, [(call, note)]);
        });
    }
}

/// What `simp` finds of rounds that go on for ever, as data: each of the four forms; entries that a set brought; entries that are constructors. (The words: `what_goes_on_for_ever_is_said_whole`.)
#[test]
fn what_goes_on_for_ever_as_data() {
    use super::matter_decl::{admitted, bare, hold};
    use serde_json::{Value, json};
    let of = |how: Value| json!({ "code": "simp-goes-on-for-ever", "class": "entry-unusable", "tactic": bare("simp"), "found": { "how": how } });
    let entry = |written: &str, item: Value, set: Value| json!({ "written": written, "item": item, "brought_by": set });
    let term = |written: &str| entry(written, Value::Null, Value::Null);
    let rows = [
        (
            "t : (g f : ℕ → ℕ) (e : (x : ℕ) → g x ≡ g (g x)) (a : ℕ) → f (g a) ≡ f (g a)\nt g f e a = simp e refl",
            "simp e refl",
            of(json!({ "form": "puts-its-own-term-back", "entry": term("e"), "rounds": 3 })),
        ),
        (
            "t : (h s : ℕ → ℕ) (a : ℕ) (e : (n k : ℕ) → h (n + k) ≡ h (s n + k)) → h (a + a) ≡ h (a + a)\nt h s a e = simp e refl",
            "simp e refl",
            of(json!({ "form": "fits-its-own-result", "entry": term("e"), "rounds": 8 })),
        ),
        (
            "t : (f : ℕ → ℕ) (a b : ℕ) (p : a ≡ b) (q : b ≡ a) → f a ≡ f a\nt f a b p q = simp (p, q) refl",
            "simp (p, q) refl",
            of(json!({ "form": "undo-one-another", "entries": [term("p"), term("q")] })),
        ),
        (
            "record R : Type 0 where\n  val : ℕ\n  k : ℕ\n\nt : (P : ℕ → Type 0) (X : R) (e : X ≡ record { val = X.val; k = zero }) (h : P zero) → P X.val\nt P X e h = simp e h",
            "simp e h",
            of(json!({ "form": "computes-back", "entry": term("e") })),
        ),
        // declared lemmas, which a set brought
        (
            "axiom pi : ℕ → ℕ\naxiom po : ℕ → ℕ\naxiom pi-po : (n : ℕ) → pi n ≡ po n\naxiom po-pi : (n : ℕ) → po n ≡ pi n\nruleset Ring = (pi-po, po-pi)\n\nt : (f : ℕ → ℕ) (a : ℕ) → f (pi a) ≡ f (pi a)\nt f a = simp Ring refl",
            "simp Ring refl",
            of(
                json!({ "form": "undo-one-another", "entries": [entry("pi-po", admitted("pi-po"), json!("Ring")), entry("po-pi", admitted("po-pi"), json!("Ring"))] }),
            ),
        ),
        // constructors
        (
            "data U : Type 0 where\n  ua : U\n  ub : U\n  ab : ua ≡ ub\n  ba : ub ≡ ua\n\nt : (Q : U → Type 0) → Q ua → Q ua\nt Q x = simp (ab, ba) x",
            "simp (ab, ba) x",
            of(
                json!({ "form": "undo-one-another", "entries": [entry("ab", admitted("ab"), Value::Null), entry("ba", admitted("ba"), Value::Null)] }),
            ),
        ),
    ];
    let texts: Vec<String> = (rows.iter())
        .map(|(text, ..)| format!("{SMALL}{text}\n"))
        .collect();
    let held: Vec<(&str, &str, Value)> = (texts.iter().zip(&rows))
        .map(|(text, (_, at, matter))| (&**text, *at, matter.clone()))
        .collect();
    hold(&held);
}

/// One text for each way in which `simp` says that it has rewritten nothing: each opening, each reason why an equation was not applied, and what can follow. With each: what was found, whole, `{TRIED}` and `{PLACES}` standing for the
/// two standing paragraphs; what is advised; how many places are related. (The clause on a numeral wants the native extension: `simp_names_an_equation_that_a_numeral_kept_out` in crates/antt/tests/cli_native_flag.rs.)
const NOTHING_REWRITTEN: [(&str, &str, Option<&str>, usize); 19] = [
    // no instance
    (
        "t : (f g : ℕ → ℕ) (e : (n : ℕ) → g n ≡ n) (a : ℕ) → f a ≡ f a\nt f g e a = simp e refl",
        "`simp` found no instance of an equation of the list in the goal `f a ≡ f a`. `simp` looks at what that computes to: a term that the print shows may have computed away",
        None,
        0,
    ),
    // no instance, of a declared lemma, in a hypothesis's type
    (
        "t : (f : ℕ → ℕ) (a : ℕ) (p : f a ≡ a) → f a ≡ a\nt f a p = simp +-zero at p",
        "`simp` found no instance of an equation of the list in the hypothesis's type `f a ≡ a`. `simp` looks at what that computes to: a term that the print shows may have computed away",
        None,
        0,
    ),
    // every equation ends in `↔`
    (
        "infix 1 ◌↔◌\nabbrev ◌↔◌ {ℓ ℓ'} : Type ℓ → Type ℓ' → Type (ℓ ⊔ ℓ')\nA ↔ B = (A → B) × (B → A)\n\nt : (P Q : ℕ → Type 0) (R : Type 0) (i : (n : ℕ) → P n ↔ Q n) → R → R\nt P Q R i r = simp i r",
        "`simp` found no instance of an equation of the list where it is tried in the goal `R`. {PLACES}",
        None,
        0,
    ),
    // one of two does
    (
        "infix 1 ◌↔◌\nabbrev ◌↔◌ {ℓ ℓ'} : Type ℓ → Type ℓ' → Type (ℓ ⊔ ℓ')\nA ↔ B = (A → B) × (B → A)\n\nt : (P Q : ℕ → Type 0) (R : Type 0) (g : ℕ → ℕ) (i : (n : ℕ) → P n ↔ Q n) (e : (n : ℕ) → g n ≡ n) → R → R\nt P Q R g i e r = simp (e, i) r",
        "`simp` found no instance of an equation of the list in the goal `R`. `simp` looks at what that computes to: a term that the print shows may have computed away. {PLACES}",
        None,
        0,
    ),
    // as it is written
    (
        "t : (f : ℕ → ℕ) (r : (n : ℕ) → f n ≡ f n) (a : ℕ) → f a ≡ f a\nt f r a = simp r refl",
        "`simp`: no equation of the list can be applied in the goal `f a ≡ f a`. Why each equation of the list was not applied: `r` fits only where it would leave the term as it is written",
        None,
        0,
    ),
    // not smaller
    (
        "t : (f : ℕ → ℕ) (c : (x y : ℕ) → x + y ≡ y + x) (a b : ℕ) → f (a + b) ≡ f (a + b)\nt f c a b = simp c refl",
        "`simp`: no equation of the list can be applied in the goal `f (a + b) ≡ f (a + b)`. Why each equation of the list was not applied: `c` permutes or repeats its variables, and is applied only where that makes the term smaller in `simp`'s order, which it does nowhere here (to apply it anyway, write its arguments or use `rw`)",
        None,
        0,
    ),
    // a level is not shown
    (
        "abbrev phantom {ℓ} : (n : ℕ) → n + zero ≡ n\nphantom n = +-zero n\n\nt : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k\nt f k = simp phantom refl",
        "`simp`: no equation of the list can be applied in the goal `f (k + 0) ≡ f k`. Why each equation of the list was not applied: a part looks like an instance of `phantom`, but neither that part nor a listed record shows one of its level parameters: write its level arguments",
        None,
        0,
    ),
    // ill typed as the list settled it
    (
        "record MagI (A : Type 0) : Type 0 where\n  op : A → A → A\n\nrecord Pt (F : ℕ → Type 0) (x : F zero) : Type 0 where\n  it : ℕ\n\nt : (LP : (A : Type 0) (M : MagI A) (x : A) (r : Pt (λ _. A) x) (a : A) → M.op a a ≡ a) (B : Type 0) (M : MagI B) (r₀ : Pt (λ _. ℕ) zero) (b : B) → M.op b b ≡ b\nt LP B M r₀ b = simp (LP, r₀) refl",
        "`simp`: no equation of the list can be applied in the goal `M.op b b ≡ b`. Why each equation of the list was not applied: a part looks like an instance of `LP`, but with the arguments that `r₀` settled for it the instance is ill typed there: write its arguments, or take that entry out of the list",
        None,
        0,
    ),
    // an argument is not confirmed to have its type
    (
        "record Idem (A : Type 0) (op : A → A) : Type 0 where\n  law : (a : A) → op a ≡ a\n\nt : (A : Type 0) (Q : A → Type 0) (lem : (M : record { op : A → A }) (i : Idem A M.op) (a : A) → M.op a ≡ a) (B : record { op : A → A ; extra : A }) (x : Idem A B.op) (a : A) → Q a → Q (B.op a)\nt A Q lem B x a h = simp (lem, x) h",
        "`simp`: no equation of the list can be applied in the goal `Q (B.op a)`. Why each equation of the list was not applied: a part looks like an instance of `lem`, but `simp` could not confirm that what stands there for one of its arguments has that argument's type: write its arguments",
        None,
        0,
    ),
    // a congruence does not take the result
    (
        "infix 1 ◌↔◌\nabbrev ◌↔◌ {ℓ ℓ'} : Type ℓ → Type ℓ' → Type (ℓ ⊔ ℓ')\nA ↔ B = (A → B) × (B → A)\n\naxiom Tr {ℓ} : Type ℓ → Type ℓ\naxiom one-level {ℓ} : {X Y : Type ℓ} → (X ↔ Y) → (Tr X ↔ Tr Y)\n\nt : (P : ℕ → Type 0) (Q : ℕ → Type 1) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) → Tr (Q a) → Tr (P a)\nt P Q e a h = simp (e, one-level) h",
        "`simp`: no equation of the list can be applied in the goal `Tr (P a)`. Why each equation of the list was not applied: the congruence `one-level` leads to a part that the list rewrites, but `one-level` applied to what that part becomes is ill typed: it may fix a universe level, or ask that two parts become the same type. List a congruence that is general enough. {PLACES}",
        None,
        0,
    ),
    // an argument of a congruence is not shown
    (
        "infix 1 ◌↔◌\nabbrev ◌↔◌ {ℓ ℓ'} : Type ℓ → Type ℓ' → Type (ℓ ⊔ ℓ')\nA ↔ B = (A → B) × (B → A)\n\naxiom Tr {ℓ} : Type ℓ → Type ℓ\naxiom D : Type 0 → Type 0\naxiom decided : {X Y : Type 0} → D X → (X ↔ Y) → (Tr X ↔ Tr Y)\n\nt : (P P' : ℕ → Type 0) (e : (n : ℕ) → P n ↔ P' n) (a : ℕ) (d : D (P a)) → Tr (P' a) → Tr (P a)\nt P P' e a d h = simp (e, decided, d) h",
        "`simp`: no equation of the list can be applied in the goal `Tr (P a)`. Why each equation of the list was not applied: a part looks like an instance of the congruence `decided`, but does not show one of its arguments, and `simp` proves no side condition for a congruence: write that argument. {PLACES}",
        None,
        0,
    ),
    // a side condition is not proved
    (
        "t : (f g h : ℕ → ℕ) (e : (n : ℕ) → h n ≡ zero → g n ≡ n) (a : ℕ) → f (g a) ≡ f a\nt f g h e a = simp e refl",
        "`simp`: no equation of the list can be applied in the goal `f (g a) ≡ f a`. Why each equation of the list was not applied: a part looks like an instance of `e`, but the match does not settle one of its arguments, and nothing supplies that argument, whose type is `h a ≡ 0`. {TRIED}",
        None,
        0,
    ),
    // its type mentions a variable that is bound inside the goal
    (
        "t : (g h : ℕ → ℕ) (e : (n : ℕ) → h n ≡ zero → g n ≡ n) (P : (ℕ → ℕ) → Type 0) (p : P (λ x. x)) → P (λ x. g x)\nt g h e P p = simp e p",
        "`simp`: no equation of the list can be applied in the goal `P (λ x. g x)`. Why each equation of the list was not applied: a part looks like an instance of `e`, but the match does not settle one of its arguments, and nothing supplies that argument. {TRIED}",
        None,
        0,
    ),
    // the search is cut short by depth, and a field has the type
    (
        "t : (Pos : ℕ → Type 0) (L : (n m : ℕ) → Pos n → n + m ≡ m) (step : (n : ℕ) → Pos (suc n) → Pos n) (k m : ℕ) (h : Pos k × ℕ) (f : ℕ → ℕ) → f (k + m) ≡ f m\nt Pos L step k m h f = simp L refl",
        "`simp`: no equation of the list can be applied in the goal `f (k + m) ≡ f m`. Why each equation of the list was not applied: a part looks like an instance of `L`, but the match does not settle one of its arguments, and nothing supplies that argument, whose type is `Pos k` (`simp`: the search for a side condition of `L` stopped 3 lemmas deep, with lemmas still to try). `h.0` has that type, but `simp` takes no hypothesis apart. {TRIED}",
        Some("list `h.0`"),
        0,
    ),
    // cut short by the count
    (
        "t : (Pos : ℕ → Type 0) (L : (n m : ℕ) → Pos n → n + m ≡ m) (s0 s1 s2 s3 s4 s5 : (n : ℕ) → Pos (suc n) → Pos n) (k m : ℕ) (f : ℕ → ℕ) → f (k + m) ≡ f m\nt Pos L s0 s1 s2 s3 s4 s5 k m f = simp L refl",
        "`simp`: no equation of the list can be applied in the goal `f (k + m) ≡ f m`. Why each equation of the list was not applied: a part looks like an instance of `L`, but the match does not settle one of its arguments, and nothing supplies that argument, whose type is `Pos k` (`simp`: the search for a side condition of `L` stopped after 200 lemmas had fitted). {TRIED}",
        None,
        0,
    ),
    // two fields to list
    (
        "t : (L : (n m : ℕ) → n ≡ zero → n + m ≡ m) (g : ℕ → ℕ) (M : (n : ℕ) → n ≡ suc zero → g n ≡ n) (k m : ℕ) (h : (k ≡ zero) × (m ≡ suc zero)) (f : ℕ → ℕ → ℕ) → f (k + m) (g m) ≡ f m m\nt L g M k m h f = simp (L, M) refl",
        "`simp`: no equation of the list can be applied in the goal `f (k + m) (g m) ≡ f m m`. Why each equation of the list was not applied: a part looks like an instance of `M`, but the match does not settle one of its arguments, and nothing supplies that argument, whose type is `m ≡ 1`. `h.1` has that type, but `simp` takes no hypothesis apart; a part looks like an instance of `L`, but the match does not settle one of its arguments, and nothing supplies that argument, whose type is `k ≡ 0`. `h.0` has that type, but `simp` takes no hypothesis apart. {TRIED}",
        Some("list `h.1`; list `h.0`"),
        0,
    ),
    // a listed definition cannot be opened either
    (
        "dbl : ℕ → ℕ\ndbl n = n + n\n\nt : (f g h : ℕ → ℕ) (e : (n : ℕ) → h n ≡ zero → g n ≡ n) (k : ℕ) → f (g (dbl k)) ≡ f (dbl k)\nt f g h e k = simp (e, dbl) refl",
        "`simp`: no equation of the list can be applied in the goal `f (g (dbl k)) ≡ f (dbl k)`. Why each equation of the list was not applied: a part looks like an instance of `e`, but the match does not settle one of its arguments, and nothing supplies that argument, whose type is `h (dbl k) ≡ 0`. {TRIED}. Besides, `dbl` does not unfold here, so its calls cannot be opened",
        Some(
            "name it on an `unfolding` line of its own under this declaration's signature, by whatever name this file has for it (in a `mutual` block: first inside the block). That is allowed in the module that declares `dbl` and in those below it, and everywhere if `dbl` is marked `unfoldable`; elsewhere, rewrite by the lemmas that its module proves of it",
        ),
        1,
    ),
    // the same with a field to list and an `↔` entry, in a hypothesis's type
    (
        "infix 1 ◌↔◌\nabbrev ◌↔◌ {ℓ ℓ'} : Type ℓ → Type ℓ' → Type (ℓ ⊔ ℓ')\nA ↔ B = (A → B) × (B → A)\n\ndbl : ℕ → ℕ\ndbl n = n + n\n\nt : (f g h : ℕ → ℕ) (P Q : ℕ → Type 0) (i : (n : ℕ) → P n ↔ Q n) (e : (n : ℕ) → h n ≡ zero → g n ≡ n) (k : ℕ) (w : (h k ≡ zero) × ℕ) (p : f (g k) ≡ f (dbl k)) → f k ≡ f (dbl k)\nt f g h P Q i e k w p = simp (e, i, dbl) at p",
        "`simp`: no equation of the list can be applied in the hypothesis's type `f (g k) ≡ f (dbl k)`. Why each equation of the list was not applied: a part looks like an instance of `e`, but the match does not settle one of its arguments, and nothing supplies that argument, whose type is `h k ≡ 0`. `w.0` has that type, but `simp` takes no hypothesis apart. {TRIED}. {PLACES}. Besides, `dbl` does not unfold here, so its calls cannot be opened",
        Some(
            "list `w.0`; name it on an `unfolding` line of its own under this declaration's signature, by whatever name this file has for it (in a `mutual` block: first inside the block). That is allowed in the module that declares `dbl` and in those below it, and everywhere if `dbl` is marked `unfoldable`; elsewhere, rewrite by the lemmas that its module proves of it",
        ),
        1,
    ),
    // lemmas that a set brought
    (
        "axiom g : ℕ → ℕ\naxiom h : ℕ → ℕ\naxiom if-h : (n : ℕ) → h n ≡ zero → g n ≡ n\naxiom same : (n : ℕ) → h n ≡ h n\nruleset Two = (if-h, same)\n\nt : (a : ℕ) → g (h a) ≡ h a\nt a = simp Two refl",
        "`simp`: no equation of the list can be applied in the goal `g (h a) ≡ h a`. Why each equation of the list was not applied: `same` fits only where it would leave the term as it is written; a part looks like an instance of `if-h`, but the match does not settle one of its arguments, and nothing supplies that argument, whose type is `h (h a) ≡ 0`. {TRIED}",
        None,
        0,
    ),
];

/// What `simp` says where it has rewritten nothing, WHOLE.
#[test]
fn that_nothing_was_rewritten_is_said_whole() {
    use super::matter_decl::first_error;
    const TRIED: &str = "Where an equation, other than a congruence, fits a part and leaves an argument open, this is tried for the argument: an entry of the list that has exactly its type; for a path, `refl`, then `simp` by the same list. If nothing later in the equation depends on the argument, these too: a hypothesis of its type; a hypothesis that is a function, or a lemma of the list or of its sets that ends in no path, if that proves an instance of it (the lemma's own premises are proved in the same way, at most 3 lemmas deep and 200 lemmas in all); and for a function type, the same again with its argument taken as a hypothesis. And last, the term that stands in its place inside a λ, a Π or a record type of that part, if the argument appears there by itself and that term does not mention the bound variable, or applied to bound variables, no two alike, and that term mentions no other bound variable. The hypotheses are the variables bound inside {whole} around that part, and those of the variables in scope that can be written where the call stands: not one bound as `_`, an implicit argument that the text does not bind, an `elim`'s scrutinee inside its cases, or an induction hypothesis that no pattern names, which in a clause is the result of a recursive call; and a `where`-bound definition is no variable";
    const PLACES: &str = "An entry whose type ends in `A ↔ B` is tried at {whole} itself, and at the parts that `→` and `×` build it from: a codomain, a domain that its codomain does not mention, a field's type that no later field's type mentions, and the last fields of a record type of three fields or more, read as a pair (`A × B × C` as `A × (B × C)`, and `B × C`). In an argument of anything else, such as `F A`, it is tried only if the list holds a congruence for that: a lemma of the form `(X ↔ Y) → (F X ↔ F Y)`";
    const TO_WRITE: &str = "write the argument that an equation leaves open, or list a term of its type or a lemma that proves it";
    let mut wrong = Vec::new();
    for (text, said, advised, related) in NOTHING_REWRITTEN {
        let whole = match text.ends_with(" at p") {
            true => "the hypothesis's type",
            false => "the goal",
        };
        let wants_an_argument = said.contains("{TRIED}");
        let said =
            (said.replace("{TRIED}", TRIED).replace("{PLACES}", PLACES)).replace("{whole}", whole);
        // (where that paragraph is said, its advice stands last)
        let advised = match (wants_an_argument, advised) {
            (true, Some(first)) => Some(format!("{first}; {TO_WRITE}")),
            (true, None) => Some(TO_WRITE.to_string()),
            (false, advised) => advised.map(str::to_string),
        };
        let e = first_error(&format!("{SMALL}{text}\n")).expect("refused");
        let advice = e.message.advice().map(crate::message::antt_syntax::parts);
        let found = (e.message.finding(), advice, e.related.len());
        if e.kind != EK::RewriteNoOccurrence || found != (said, advised, related) {
            wrong.push(format!("SAID {found:?}"));
        }
    }
    assert!(
        wrong.is_empty(),
        "these say something else:\n{}",
        wrong.join("\n")
    );
}

/// The same refusals as data, in the order of [`NOTHING_REWRITTEN`], each with its place.
#[test]
fn that_nothing_was_rewritten_as_data() {
    use super::matter_decl::{admitted, bare, hold};
    use serde_json::{Value, json};
    const GOAL: &str = "the-goal";
    const HYPOTHESIS: &str = "the-type-of-a-hypothesis";
    let of = |code: &str, found: Value| json!({ "code": code, "class": "nothing-found", "tactic": bare("simp"), "found": found });
    let looked = |rewrites: &str, whole: &str, of_iff: &str| json!({ "rewrites": { "form": rewrites }, "whole": whole, "of_iff": { "form": of_iff } });
    let no_instance = |rewrites: &str, whole: &str, of_iff: &str| {
        let found = json!({ "looked": looked(rewrites, whole, of_iff) });
        of("simp-no-instance", found)
    };
    let none_applied = |rewrites: &str,
                        whole: &str,
                        of_iff: &str,
                        not_applied: Vec<(Value, Value)>,
                        besides: Value| {
        let not_applied: Vec<Value> = (not_applied.into_iter())
            .map(|(entry, why)| json!({ "entry": entry, "why": why }))
            .collect();
        let none = json!({ "looked": looked(rewrites, whole, of_iff), "not_applied": not_applied, "besides": besides });
        of("simp-no-equation-applies", json!({ "none": none }))
    };
    let entry = |written: &str, item: Value, set: Value| json!({ "written": written, "item": item, "brought_by": set });
    let term = |written: &str| entry(written, Value::Null, Value::Null);
    let not_supplied = |of_type: Value, cut_short_by: Value, field: Value| json!({ "form": "argument-not-supplied", "of_type": of_type, "cut_short_by": cut_short_by, "at_a_numeral": false, "a_field_has_it": field });
    let shut = || json!({ "kind": "RewriteNoOccurrence", "matter": { "code": "definition-to-open-does-not-unfold-here", "definition": admitted("dbl"), "in_a_signature": false } });
    let data = [
        ("simp e refl", no_instance(GOAL, "f a ≡ f a", "no-equation")),
        (
            "simp +-zero at p",
            no_instance(HYPOTHESIS, "f a ≡ a", "no-equation"),
        ),
        ("simp i r", no_instance(GOAL, "R", "every-equation")),
        ("simp (e, i) r", no_instance(GOAL, "R", "some-equations")),
        (
            "simp r refl",
            none_applied(
                GOAL,
                "f a ≡ f a",
                "no-equation",
                vec![(term("r"), json!({ "form": "would-leave-it-as-written" }))],
                Value::Null,
            ),
        ),
        (
            "simp c refl",
            none_applied(
                GOAL,
                "f (a + b) ≡ f (a + b)",
                "no-equation",
                vec![(term("c"), json!({ "form": "would-not-make-it-smaller" }))],
                Value::Null,
            ),
        ),
        (
            "simp phantom refl",
            none_applied(
                GOAL,
                "f (k + 0) ≡ f k",
                "no-equation",
                vec![(
                    entry("phantom", admitted("phantom"), Value::Null),
                    json!({ "form": "level-not-shown" }),
                )],
                Value::Null,
            ),
        ),
        (
            "simp (LP, r₀) refl",
            none_applied(
                GOAL,
                "M.op b b ≡ b",
                "no-equation",
                vec![(
                    term("LP"),
                    json!({ "form": "ill-typed-as-settled", "by": ["r₀"] }),
                )],
                Value::Null,
            ),
        ),
        (
            "simp (lem, x) h",
            none_applied(
                GOAL,
                "Q (B.op a)",
                "no-equation",
                vec![(term("lem"), json!({ "form": "argument-not-of-its-type" }))],
                Value::Null,
            ),
        ),
        (
            "simp (e, one-level) h",
            none_applied(
                GOAL,
                "Tr (P a)",
                "every-equation",
                vec![(
                    entry("one-level", admitted("one-level"), Value::Null),
                    json!({ "form": "congruence-does-not-take-the-result" }),
                )],
                Value::Null,
            ),
        ),
        (
            "simp (e, decided, d) h",
            none_applied(
                GOAL,
                "Tr (P a)",
                "every-equation",
                vec![(
                    entry("decided", admitted("decided"), Value::Null),
                    json!({ "form": "argument-of-a-congruence-not-shown" }),
                )],
                Value::Null,
            ),
        ),
        (
            "simp e refl",
            none_applied(
                GOAL,
                "f (g a) ≡ f a",
                "no-equation",
                vec![(
                    term("e"),
                    not_supplied(json!("h a ≡ 0"), json!([]), json!(null)),
                )],
                Value::Null,
            ),
        ),
        (
            "simp e p",
            none_applied(
                GOAL,
                "P (λ x. g x)",
                "no-equation",
                vec![(term("e"), not_supplied(json!(null), json!([]), json!(null)))],
                Value::Null,
            ),
        ),
        (
            "simp L refl",
            none_applied(
                GOAL,
                "f (k + m) ≡ f m",
                "no-equation",
                vec![(
                    term("L"),
                    not_supplied(
                        json!("Pos k"),
                        json!([{ "form": "depth", "most": 3 }]),
                        json!({ "field": "h.0", "written": "h.0" }),
                    ),
                )],
                Value::Null,
            ),
        ),
        (
            "simp L refl",
            none_applied(
                GOAL,
                "f (k + m) ≡ f m",
                "no-equation",
                vec![(
                    term("L"),
                    not_supplied(
                        json!("Pos k"),
                        json!([{ "form": "count", "most": 200 }]),
                        json!(null),
                    ),
                )],
                Value::Null,
            ),
        ),
        (
            "simp (L, M) refl",
            none_applied(
                GOAL,
                "f (k + m) (g m) ≡ f m m",
                "no-equation",
                vec![
                    (
                        term("M"),
                        not_supplied(
                            json!("m ≡ 1"),
                            json!([]),
                            json!({ "field": "h.1", "written": "h.1" }),
                        ),
                    ),
                    (
                        term("L"),
                        not_supplied(
                            json!("k ≡ 0"),
                            json!([]),
                            json!({ "field": "h.0", "written": "h.0" }),
                        ),
                    ),
                ],
                Value::Null,
            ),
        ),
        (
            "simp (e, dbl) refl",
            none_applied(
                GOAL,
                "f (g (dbl k)) ≡ f (dbl k)",
                "no-equation",
                vec![(
                    term("e"),
                    not_supplied(json!("h (dbl k) ≡ 0"), json!([]), json!(null)),
                )],
                shut(),
            ),
        ),
        (
            "simp (e, i, dbl) at p",
            none_applied(
                HYPOTHESIS,
                "f (g k) ≡ f (dbl k)",
                "some-equations",
                vec![(
                    term("e"),
                    not_supplied(
                        json!("h k ≡ 0"),
                        json!([]),
                        json!({ "field": "w.0", "written": "w.0" }),
                    ),
                )],
                shut(),
            ),
        ),
        (
            "simp Two refl",
            none_applied(
                GOAL,
                "g (h a) ≡ h a",
                "no-equation",
                vec![
                    (
                        entry("same", admitted("same"), json!("Two")),
                        json!({ "form": "would-leave-it-as-written" }),
                    ),
                    (
                        entry("if-h", admitted("if-h"), json!("Two")),
                        not_supplied(json!("h (h a) ≡ 0"), json!([]), json!(null)),
                    ),
                ],
                Value::Null,
            ),
        ),
    ];
    let texts = NOTHING_REWRITTEN.map(|(text, ..)| format!("{SMALL}{text}\n"));
    let held: Vec<(&str, &str, Value)> = (texts.iter().zip(data))
        .map(|(text, (at, matter))| (&**text, at, matter))
        .collect();
    assert_eq!(held.len(), NOTHING_REWRITTEN.len());
    hold(&held);
}

/// The help on `unfolding` lines knows its run's refusal for the declaration's own where the two differ by "Besides, …" and what that advises alone.
#[test]
fn a_run_that_lacks_only_the_function_that_does_not_unfold_is_refused_alike() {
    let src = format!(
        "{SMALL}dbl : ℕ → ℕ\ndbl n = n + n\n\nt : (f g h : ℕ → ℕ) (e : (n : ℕ) → h n ≡ zero → g n ≡ n) (k : ℕ) → f (g (dbl k)) ≡ f (dbl k)\nt f g h e k = simp (e, dbl) refl\n"
    );
    with(&src, |c| {
        let t = c.decls.iter().find(|d| d.name == "t").expect("a report");
        let help = t.unfolding_help.as_ref().expect("the help has run");
        assert!(help.refused_alike, "{help:?}");
    });
}

/// `cost (a, b)` fits `cost (next a b)` by η, so such an equation fits its own result. It is applied where a pair is written, or once, and fits by η that come to rest are kept.
#[test]
fn an_equation_that_runs_on_by_eta_is_applied_where_its_pair_is_written() {
    let twelve = |f: &str, x: &str| (0..12).fold(x.to_string(), |x, _| format!("({f} {x})"));
    let (fuel, steps) = (twelve("suc", "zero"), twelve("s", "p"));
    let src = format!(
        "{SMALL}abbrev pick : ℕ → ℕ → ℕ → ℕ\npick zero x y = x\npick (suc n) x y = y

mod _ (next : ℕ → ℕ → ℕ × ℕ) (cost spent g : ℕ × ℕ → ℕ) (done : ℕ → ℕ) (P : ℕ → Type 0) (Q : ℕ → ℕ → Type 0) (a b : ℕ) (p : ℕ × ℕ) where
  mod _ (e : (x y : ℕ) → cost (x, y) ≡ done (cost (next x y))) (l : (x y : ℕ) → g (x, y) ≡ x) where
    goal : P (done (cost (next a b))) → P (cost (a, b))\n    goal t = simp e t
    closed : cost (a, b) ≡ done (cost (next a b))\n    closed = simp e
    at_a_term : P (cost (a, b)) → P (done (cost (next a b)))\n    at_a_term t = simp e at t
    searched : P (done (cost (next a b))) → P (cost (a, b))\n    searched t = search e
    beside : Q (done (cost (next a b))) p.0 → Q (cost (a, b)) (g p)\n    beside t = simp (e, l) t
    nested : P (next p.0 a).0 → P (g (next (g p) a))\n    nested t = simp l t
    a_condition : ((x y : ℕ) → cost (x, y) ≡ done (cost (next x y)) → done (x + y) ≡ x) → P a → P (done (a + b))\n    a_condition c t = simp (c, e) t
    once : P (done (cost (next p.0 p.1))) → P (cost p)\n    once t = simp e t
  ends : ((x y : ℕ) → cost (x, y) ≡ pick (done x) y (cost (next x y))) → done a ≡ suc b → done (next a b).0 ≡ zero → P (next a b).1 → P (cost (a, b))
  ends e e₁ e₂ t = simp (e, e₁, e₂) t
  in_turn : ((x y : ℕ) → cost (x, y) ≡ suc (spent (next x y))) → ((x y : ℕ) → spent (x, y) ≡ suc (cost (next x y))) → P (suc (spent (next a b))) → P (cost (a, b))
  in_turn e₁ e₂ t = simp (e₁, e₂) t
  fuel : (it : ℕ → ℕ × ℕ → ℕ) (s : ℕ × ℕ → ℕ × ℕ) → ((n x y : ℕ) → it (suc n) (x, y) ≡ it n (s (x, y))) → P (it zero {steps}) → P (it {fuel} p)
  fuel it s e t = simp e t
"
    );
    with(&src, |c| {
        for d in &c.decls {
            assert!(!d.status.is_rejected(), "{}: {:?}", d.name, d.errors);
        }
        let told = |d: &&crate::session::DeclReport| {
            (d.notes.iter()).any(|(_, m)| m.contains("kept rewriting"))
        };
        let told: Vec<&str> = c.decls.iter().filter(told).map(|d| &*d.name).collect();
        assert_eq!(told, ["goal", "at_a_term", "beside", "once", "in_turn"]);
        for d in c
            .decls
            .iter()
            .filter(|d| !["ends", "in_turn", "fuel"].contains(&&*d.name))
        {
            assert!(d.steps.elaboration < 100_000, "{}", d.name);
        }
    });
}

/// A refused last argument is told of the second call only if that call would rewrite something.
#[test]
fn a_second_call_is_named_where_it_goes_on() {
    let src = format!(
        "{SMALL}abbrev add : ℕ → ℕ → ℕ\nadd n zero = n\nadd n (suc m) = suc (add n m)

mod _ (P : ℕ → ℕ → Type 0) (a b m : ℕ) (e : a ≡ b) where
  stops : P (add b (suc m)) b → P (add a (suc m)) a\n  stops t = simp e t
  searched : P (add b (suc m)) b → P (add a (suc m)) a\n  searched t = simp e assumption
  twice : P (add b (suc m)) b → P (add a (suc m)) a\n  twice t = simp e (simp e t)
  in_vain : P (add m (suc m)) m → P (add m (suc m)) a\n  in_vain t = simp e t
  taken : P (add b (suc m)) m → P (add a (suc m)) a\n  taken t = simp e (simp e t)
"
    );
    with(&src, |c| {
        let told = |d: &&crate::session::DeclReport| {
            (d.notes.iter()).any(|(_, m)| m.contains("`simp L (simp L t)`"))
        };
        let names = |it: &mut dyn Iterator<Item = &crate::session::DeclReport>| {
            it.map(|d| d.name.clone()).collect::<Vec<_>>()
        };
        assert_eq!(
            names(&mut c.decls.iter().filter(told)),
            ["stops", "searched"]
        );
        let mut refused = c.decls.iter().filter(|d| d.status.is_rejected());
        assert_eq!(
            names(&mut refused),
            ["stops", "searched", "in_vain", "taken"]
        );
    });
}

/// The order for equations that permute their variables tells the types of a `mutual` block by their own names.
#[test]
fn a_type_of_a_block_is_ordered_by_its_own_name() {
    let src = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

mutual
  data Tree : Type 0 where
    leaf : Tree
    node : Forest → Tree

  data Forest : Type 0 where
    none : Forest
    more : Tree → Forest → Forest

mod _ (op : ℕ → ℕ → ℕ) (comm : (a b : ℕ) → op a b ≡ op b a) where
  abbrev mutual
    size : Tree → ℕ
    size leaf = zero
    size (node u) = suc (sizes u)

    sizes : Forest → ℕ
    sizes none = zero
    sizes (more t u) = op (size t) (sizes u)

  left : (P : ℕ → Type 0) (t : Tree) (u : Forest) → P (op (sizes u) (size t)) → P (sizes (more t u))
  left P t u h = simp comm h

mod _ (op : Type 0 → Type 0 → Type 0) (comm : (A B : Type 0) → op A B ≡ op B A) where
  types : (P : Type 0 → Type 0) → P (op Forest Tree) → P (op Tree Forest)
  types P h = simp comm h

mod _ (f : (A : Type 0) → A → ℕ) (op : ℕ → ℕ → ℕ) (comm : (a b : ℕ) → op a b ≡ op b a) where
  points : (P : ℕ → Type 0) → P (op (f Forest none) (f Tree leaf)) → P (op (f Tree leaf) (f Forest none))
  points P h = simp comm h
"#;
    with(src, |c| {
        for n in ["left", "types", "points"] {
            let (status, _, said) = verdict(c, n);
            assert_eq!(status, Status::Admitted, "{n}: {said}");
        }
    });
}

/// In that order the line of a `coe` counts as its body alone.
#[test]
fn the_binder_of_a_line_is_no_node_of_the_order() {
    let src = r#"data ℕ : Type 0 where
  zero : ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

mod _ (op : ℕ → ℕ → ℕ) (comm : (a b : ℕ) → op a b ≡ op b a) (P : ℕ → Type 0) where
  t : (L : (k : 𝕀) → Type 0) (size : L 1 → ℕ) (x : L 0) (g : ℕ → ℕ → ℕ → ℕ → ℕ) (a b c d : ℕ)
      → P (op (size (coe 0 1 (k. L k) x)) (g a b c d))
      → P (op (g a b c d) (size (coe 0 1 (k. L k) x)))
  t L size x g a b c d h = simp comm h
"#;
    with(src, |c| {
        let (status, _, said) = verdict(c, "t");
        assert_eq!(status, Status::Admitted, "{said}");
    });
}

/// Under what a clause has left, a part is tried by what the call beneath it is, also if that call was met before.
#[test]
fn a_call_that_was_met_before_tells_whether_it_is_stuck() {
    let src = r#"data Ls (A : Type 0) : Type 0 where
  nil : Ls A
  cons : A → Ls A → Ls A

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev map : {A B : Type 0} → (A → B) → Ls A → Ls B
map f nil = nil
map f (cons x l) = cons (f x) (map f l)

abbrev app : {A : Type 0} → Ls A → Ls A → Ls A
app nil m = m
app (cons x l) m = cons x (app l m)

map-app : {A B : Type 0} (f : A → B) (l m : Ls A) → map f (app l m) ≡ app (map f l) (map f m)
map-app f nil m = λ _. map f m
map-app f (cons x l) m = λ i. cons (f x) (map-app f l m i)

abbrev idf : {A : Type 0} → A → A
idf a = a

refl : {A : Type 0} {a : A} → a ≡ a
refl {a = a} = λ _. a

t : (A : Type 0) (m : A) (k : Ls A) (g : A → A)
    → map g (app (app (cons m (idf k)) k) k) ≡ app (map g (cons m (app (idf k) k))) (map g k)
t A m k g = simp map-app refl
"#;
    with(src, |c| {
        let (status, _, said) = verdict(c, "t");
        assert_eq!(status, Status::Admitted, "{said}");
    });
}

/// In that order the cases of the eliminator that a clause leaves count as they compute: a `let` in the clause is no node.
#[test]
fn the_cases_of_an_eliminator_are_ordered_as_they_compute() {
    let src = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

infixl 6 ◌+◌
◌+◌ : ℕ → ℕ → ℕ
a + zero = a
a + suc b = suc (a + b)

data List : Type 0 where
  nil : List
  cons : ℕ → List → List

abbrev len : List → ℕ
len nil = zero
len (cons x l) = let r = len l in zero + r

abbrev sum : List → ℕ
sum nil = zero
sum (cons x l) = x + sum l

axiom comm : (a b : ℕ) → a + b ≡ b + a
axiom assoc : (a b c : ℕ) → (a + b) + c ≡ a + (b + c)
axiom left_comm : (a b c : ℕ) → a + (b + c) ≡ b + (a + c)

mod _ (P : ℕ → Type 0) where
  a_let : (x : ℕ) (l : List) → P (zero + (x + (len l + sum l))) → P (len (cons x l) + sum (cons x l))
  a_let x l h = simp (assoc, comm, left_comm) h

  other_way : (x : ℕ) (l : List) → P (zero + (x + (sum l + len l))) → P (len (cons x l) + sum (cons x l))
  other_way x l h = simp (assoc, comm, left_comm) h
"#;
    with(src, |c| {
        let (status, _, said) = verdict(c, "a_let");
        assert_eq!(status, Status::Admitted, "{said}");
        assert_eq!(verdict(c, "other_way").1, Some(EK::TypeMismatch));
    });
}

/// `simp L at h` does not rewrite `h` by the fact that it is itself, whatever its binders are named.
#[test]
fn a_hypothesis_is_not_rewritten_by_itself_under_other_names() {
    let src = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

unit_r : {X : Type 0} → (X × Unit {0} → X) × (X → X × Unit {0})
unit_r = (λ p. p.0, λ x. (x, tt))

mod _ (P : ℕ → Type 0) (k : (f : ℕ → ℕ) (m : ℕ) → P (f m) × Unit {0}) where
  same : (m : ℕ) → P (suc m)
  same = simp (k (λ x. suc x), unit_r) at (k (λ x. suc x))

  other_name : (m : ℕ) → P (suc m)
  other_name = simp (k (λ x. suc x), unit_r) at (k (λ y. suc y))

  under_a_let : (m : ℕ) → P (suc m)
  under_a_let = simp (let a = k (λ x. suc x) in a, unit_r) at (let b = k (λ x. suc x) in b)

  typed : (m : ℕ) → P (suc m)
  typed = simp (λ (x : ℕ). k suc x, unit_r) at (λ (y : ℕ). k suc y)

  another_term : (m : ℕ) → P (suc m)
  another_term = simp (k suc, unit_r) at (k (λ y. suc y))

  a_variable : (f : ℕ → ℕ) (m : ℕ) → P (f m)
  a_variable = simp (k, unit_r) at k
"#;
    with(src, |c| {
        for n in ["same", "other_name", "under_a_let", "typed", "another_term"] {
            let (status, _, said) = verdict(c, n);
            assert_eq!(status, Status::Admitted, "{n}: {said}");
        }
    });
}

/// A round of `↔` steps takes a lemma at the recursive call that a clause has left, wherever the round by paths before it has ended.
#[test]
fn a_round_of_iff_steps_does_not_turn_on_where_the_walk_before_it_ended() {
    let src = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

data List : Type 0 where
  nil : List
  cons : ℕ → List → List

abbrev All : (ℕ → Type 0) → List → Type 0
All P nil = Unit
All P (cons x l) = P x × All P l

abbrev add : ℕ → ℕ → ℕ
add n zero = n
add n (suc m) = suc (add n m)

mod _ (P : ℕ → Type 0) (Good : List → Type 0) (good : (l : List) → (All P l → Good l) × (Good l → All P l))
    (comm : (n m : ℕ) → add n m ≡ add m n) (R : ℕ → ℕ → Type 0) (g : ℕ → ℕ) (t : ℕ → List) (x a b c : ℕ) (l : List) where
  quiet : x ≡ add a b → P (add a b) × Good (t c) → All P (cons x (t c))
  quiet d h = simp (good, comm, d) h

  beside : x ≡ b → (P b × Good l) × R (g c) (add a b) → All P (cons x l) × R (g c) (add a b)
  beside d h = simp (good, comm, d) h

  met_before : x ≡ b → (P b × Good l) × P (g c) × R (g c) (add a b) → All P (cons x l) × P (g c) × R (g c) (add a b)
  met_before d h = simp (good, comm, d) h

  after_a_stuck_call : x ≡ b → (P b × Good l) × R (add a b) (g c) → All P (cons x l) × R (add a b) (g c)
  after_a_stuck_call d h = simp (good, comm, d) h

  stuck_before : x ≡ b → (P b × Good l) × P (add a b) × R (add a b) (g c) → All P (cons x l) × P (add a b) × R (add a b) (g c)
  stuck_before d h = simp (good, comm, d) h

  frozen : (D : ℕ → Type 0) (v : D (add a zero)) (S : (n : ℕ) → D n → Type 0) → x ≡ b → add a b ≡ b
    → (P b × Good l) × S (add a zero) v → All P (cons x l) × S (add a zero) v
  frozen D v S d e h = simp (good, d, e) h
"#;
    with(src, |c| {
        for n in [
            "quiet",
            "beside",
            "met_before",
            "after_a_stuck_call",
            "stuck_before",
            "frozen",
        ] {
            let (status, _, said) = verdict(c, n);
            assert_eq!(status, Status::Admitted, "{n}: {said}");
        }
    });
}

/// The look for a term that is put back does not use up the steps of a call that makes many rounds over a deep goal.
#[test]
fn seven_hundred_rounds_over_a_deep_goal_pass() {
    let side = (0..700).fold("x".to_string(), |t, _| format!("(op {t} e)"));
    let src = format!(
        "long : (A : Type 0) (op : A → A → A) (e : A) (z : (n : A) → Path A (op n e) n) (x : A) → Path A {side} x\nlong A op e z x = simp z\n"
    );
    with(&src, |c| {
        let (status, _, said) = verdict(c, "long");
        assert_eq!(status, Status::Admitted, "{said}");
    });
}

/// `s n` shows only in what the call computes to. In the cases of the argument that it drops, `d` goes on for ever: that stage is undone, and the next comes all the same.
#[test]
fn a_stage_that_is_undone_does_not_bar_the_next() {
    let head = PROGRAMS.split("abbrev ap").next().expect("a head");
    let text = format!(
        "{head}data B : Type 0 where\n  yes : B\n  no : B\n
abbrev pick : (ℕ → B) → (ℕ → ℕ) → ℕ → ℕ → ℕ\npick f s n y = elim (f (s n)) [ yes ↦ zero | no ↦ n ]\n
mod _ (f : ℕ → B) (h s : ℕ → ℕ) (n m : ℕ) (c : B) (d : (x : ℕ) → h x ≡ h (suc x)) (e : s n ≡ n) where
  so : pick f s n (elim c [ yes ↦ h n | no ↦ n ]) ≡ pick f (λ x. x) n n\n  so = simp (d, e)\n
  not_so : pick f s n (elim c [ yes ↦ h n | no ↦ n ]) ≡ pick f (λ x. x) m n\n  not_so = simp (d, e)\n
  with_a_rest : pick f s n (elim c [ yes ↦ h n | no ↦ n ]) ≡ pick f (λ x. x) n n\n  with_a_rest = simp (d, e) refl\n
  of_types : (T : ℕ → Type 0) → T (pick f s n (elim c [ yes ↦ h n | no ↦ n ])) ≡ T (pick f (λ x. x) n n)\n  of_types T = simp (d, e)\n"
    );
    let names = ["so", "not_so", "with_a_rest", "of_types"];
    let [so, not_so, with_a_rest, of_types] = with(&text, move |c| names.map(|n| verdict(c, n)));
    assert_eq!(so.0, Status::Admitted, "{}", so.2);
    assert_eq!(not_so.0, Status::Rejected);
    // (what it left, or the value, would go by the count at which the cases were cut)
    assert_eq!([with_a_rest.0, of_types.0], [Status::Rejected; 2]);
}

/// The condition's rounds never come as far as the computed calls that they want, so that stage begins anew: a few times, not up to the ceiling.
#[test]
fn a_stage_that_is_cut_each_time_does_not_run_to_the_ceiling() {
    let head = PROGRAMS.split("abbrev ap").next().expect("a head");
    let deep = (0..900).fold("a".to_string(), |t, _| format!("(suc {t})"));
    let text = format!(
        "{head}mod _ (f : ℕ → ℕ) (k m o : ℕ → ℕ → ℕ) (comm : (x y : ℕ) → o x y ≡ o y x) (down : (n w : ℕ) → k (suc n) w ≡ k n (suc w))
    (cond : (x y : ℕ) → m (k x y) (o y (f y)) ≡ zero → f (m x y) ≡ x) (a b : ℕ) where
  t : f (m {deep} b) ≡ b\n  t = simp (down, cond, comm)\n"
    );
    let (_, kind, said) = with(&text, |c| verdict(c, "t"));
    assert_eq!(kind, Some(EK::RewriteNoOccurrence), "{said}");
}

/// It is made once a call, here in the cases, which are then undone.
#[test]
fn the_note_on_what_is_open_outlasts_a_stage_that_is_undone() {
    let head = PROGRAMS.split("abbrev ap").next().expect("a head");
    let text = format!(
        "{head}mod _ (f g : ℕ → ℕ) (m : ℕ → ℕ → ℕ) (P : ℕ → Type 0) (cond : (x : ℕ) → P x → g x ≡ x) (on : (x : ℕ) → f x ≡ m (f x) x)
    (a b : ℕ) (h : P a) where
  t : elim b as (λ _. ℕ) [ zero ↦ m (g a) (f a) | suc n ↦ a ] ≡ a\n  t = let q : P _ = ? in simp (cond, on)\n"
    );
    with(&text, |c| {
        let t = c.decls.iter().find(|d| d.name == "t").expect("a report");
        let notes = format!("{:?}", t.notes);
        assert!(notes.contains("went by what is known"), "{notes}");
    });
}

/// One proof stands in both tubes, and what it leads to differs by the face.
#[test]
fn each_tube_gets_the_other_side_as_it_is_under_its_face() {
    let head = PROGRAMS.split("abbrev ap").next().expect("a head");
    let text = format!(
        "{head}mod _ (P : ℕ → Type 0) (g : ℕ → ℕ) (o : ℕ → ℕ → ℕ) (u v w : ℕ) (p : u ≡ v) (i : 𝕀) (e : (x : ℕ) → g x ≡ o (p i) x) where
  t : P (hcom 0 1 (o (p i) w) [ i = 0 ↦ j. o u w | i = 1 ↦ j. o v w ]) → P (hcom 0 1 (g w) [ i = 0 ↦ j. g w | i = 1 ↦ j. g w ])
  t h = simp e h
  s : P (hcom 0 1 (g w) [ i = 0 ↦ j. g w | i = 1 ↦ j. g w ]) → ℕ
  s h = let left = simp e at h in zero\n"
    );
    for name in ["t", "s"] {
        let (status, _, said) = with(&text, move |c| verdict(c, name));
        assert_eq!(status, Status::Admitted, "{name}: {said}");
    }
}
