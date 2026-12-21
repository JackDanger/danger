-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- An implicit argument is determined where a definition's argument shows it only once a cubical form has computed:
-- hcom, vin, a coercion, a box, a subtype (docs/elaborator/s4-bidirectional-rules.md §4.11). Text under a face that
-- cannot hold neither shows it nor hides it. (In `f7`, `f11`, `f12` and `g1` a later argument shows it.)
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data E : ℕ → ℕ → Type 0 where
  c : (m : ℕ) → E m m

data Eq {A : Type 0} (x : A) : A → Type 0 where
  rf : Eq x x

abbrev Fib : (A C : Type 0) (f : A → C) (y : C) → Type 0
Fib A C f y = (a : A) × Path C (f a) y

abbrev Contr : (C : Type 0) → Type 0
Contr C = (y : C) × ((x : C) → Path C x y)

abbrev Eqv : (A C : Type 0) → Type 0
Eqv A C = (f : A → C) × ((y : C) → Contr (Fib A C f y))

abbrev At0 : (𝕀 → ℕ) → Type 0
At0 l = E (l 0) (l 0)

abbrev AtTop : (𝔽 → ℕ) → Type 0
AtTop l = E (l (0 = 0)) (l (0 = 0))

abbrev f1 : {n : ℕ} → At0 (λ s. hcom 0 s n [ ]) → ℕ
f1 {n} x = n

p1 : Eq (f1 (c (suc zero))) (suc zero)
p1 = rf

abbrev f2 : (φ : 𝔽) {n : ℕ} → At0 (λ s. hcom 0 s n [ φ ↦ k. n ]) → ℕ
f2 φ {n} x = n

p2 : (φ : 𝔽) → Eq (f2 φ (c (suc zero))) (suc zero)
p2 φ = rf

abbrev f3 : {n : ℕ} → At0 (λ s. hcom 0 s (suc n) [ s = 1 ↦ k. suc n ]) → ℕ
f3 {n} x = n

p3 : Eq (f3 (c (suc zero))) zero
p3 = rf

abbrev f4 : {n : ℕ} → AtTop (λ φ. hcom 0 1 n [ φ ↦ k. n ]) → ℕ
f4 {n} x = n

p4 : Eq (f4 (c (suc zero))) (suc zero)
p4 = rf

abbrev VAt0 : (e : Eqv ℕ ℕ) → ((s : 𝕀) → V s ℕ ℕ e) → Type 0
VAt0 e l = E (l 0) (l 0)

abbrev f6 : (e : Eqv ℕ ℕ) {n : ℕ} → VAt0 e (λ s. vin s n (e.0 n)) → ℕ
f6 e {n} x = n

p6 : (e : Eqv ℕ ℕ) → Eq (f6 e (c (suc zero))) (suc zero)
p6 e = rf

abbrev f7 : (g : ℕ → (φ : 𝔽) → ℕ [ φ ↦ zero ]) {n : ℕ} → At0 (λ s. g n (s = 1)) → E n n → ℕ
f7 g {n} x y = n

abbrev Out : (φ : 𝔽) (a : ℕ) → ℕ [ φ ↦ a ] → Type 0
Out φ a s = E s s

abbrev f8 : {n : ℕ} → Out (0 = 1) zero n → ℕ
f8 {n} x = n

p8 : Eq (f8 (c (suc zero))) (suc zero)
p8 = rf

abbrev FAt : (p : (i : 𝕀) → ℕ [ ]) → ((s : 𝕀) → E (p s) zero) → Type 0
FAt p l = Eq (l 0) (l 0)

abbrev f9 :
    (p : (i : 𝕀) → ℕ [ ]) {x : E (p 0) zero}
    → FAt p (λ s. coe 0 s (k. E (p k) zero) x)
    → E (p 0) zero
f9 p {x} y = x

p9 : (p : (i : 𝕀) → ℕ [ ]) (x : E (p 0) zero) (y : Eq x x) → Eq (f9 p y) x
p9 p x y = rf

abbrev CAt : ((φ : 𝔽) → hcom 0 1 ℕ [ φ ↦ z. ℕ ]) → Type 0
CAt l = E (l (0 = 0)) (l (0 = 0))

abbrev f10 : {n : ℕ} → CAt (λ φ. ([ φ ↦ n ], n)) → ℕ
f10 {n} x = n

p10 : Eq (f10 (c (suc zero))) (suc zero)
p10 = rf

abbrev f11 :
    (B : (z : 𝕀) → Type 0 [ z = 0 ↦ ℕ ]) (φ : 𝔽) (v : ℕ → hcom 0 1 ℕ [ φ ↦ z. B z ]) {n : ℕ}
    → At0 (λ s. cap (v n))
    → E n n
    → ℕ
f11 B φ v {n} x y = n

abbrev f12 :
    (e : Eqv ℕ ℕ) (i : 𝕀) (v : ℕ → V i ℕ ℕ e) {n : ℕ} → At0 (λ s. vproj i (v n) e) → E n n → ℕ
f12 e i v {n} x y = n

abbrev D1 : (𝕀 → ℕ) → Type 0
D1 l = E (l 0) (l 0)

abbrev g1 : (G : (φ : 𝔽) → ([ φ ] → ℕ) → ℕ) {n : ℕ} → D1 (λ s. G (s = 0 ∧ s = 1) n) → E n n → ℕ
g1 G {n} x y = n

abbrev L : (i : 𝕀) → ([ i = 0 ] → ℕ) → ℕ → Type 0
L i u m = E m m

abbrev M : ℕ → 𝕀 → ℕ → Type 0
M n i m = L i n m

abbrev g2 : {n : ℕ} → M n 1 n → ℕ
g2 {n} x = n

q2 : Eq (g2 (c (suc zero))) (suc zero)
q2 = rf

abbrev M2 : (ℕ → ℕ) → ℕ → 𝕀 → Type 0
M2 h n i = L i (hcom 0 1 (h n) [ i = 0 ↦ k. h n ]) (h n)

abbrev g3 : {n : ℕ} → M2 (λ x. x) n 1 → ℕ
g3 {n} x = n

q3 : Eq (g3 (c (suc zero))) (suc zero)
q3 = rf
