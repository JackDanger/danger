-- expect: accept
-- nf: probe
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- matches §15.2: what an entry's type MENTIONS is decided up to conversion where
-- it decides pinning (a matched type's parameters, the closure through pinned entries, rule 3's
-- index part, what matches §7's steps move) and by occurrence elsewhere. So a PHANTOM argument of a data
-- parameter — `K ℕ x` with `K A n = A`, or a record-valued definition projected, `cR.f x` —
-- pins nothing: `f`/`g` recurse varying `x` under a match on such a list (a pinned `x` would
-- make the hypothesis keep it). And a constructor FIELD whose type mentions an argument only
-- phantomly (`box : K ℕ i → Box i`) is re-bound with that argument at the split, so the
-- hypothesis takes it as a parameter (the occurrence reading's one visible consequence). By matches §5
-- (a')/matches §11.8's "members standing inside a pattern" the call `h' w (box y) n` supplies `y`
-- read off `box y`.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero  + n = n
suc m + n = suc (m + n)

data List (A : Type 0) : Type 0 where
  nil : List A
  cons : A → List A → List A

abbrev K : Type 0 → ℕ → Type 0
K A n = A

abbrev f : (x : ℕ) → List (K ℕ x) → ℕ
f x nil = x
f x (cons a xs) = a + f (suc x) xs

record R : Type 1 where
  fld : ℕ → Type 0

abbrev cR : R
cR = record { fld = λ m. ℕ }

abbrev g : (x : ℕ) → List (cR.fld x) → ℕ
g x nil = x
g x (cons a xs) = a + g (suc x) xs

data Box (i : ℕ) : Type 0 where
  box : K ℕ i → Box i

abbrev h' : (w : ℕ) → Box w → ℕ → ℕ
h' w (box y) zero = y
h' w (box y) (suc n) = suc (h' w (box y) n)

-- f 0 [1,2] = 1 + (2 + 2) = 5; g likewise 5; h' 0 (box 7) 2 = suc (suc 7) = 9; h' 0 (box 1) 1 = 2   →  21
abbrev probe : ℕ
probe = f zero (cons (suc zero) (cons (suc (suc zero)) nil))
      + g zero (cons (suc zero) (cons (suc (suc zero)) nil))
      + h' zero (box (suc (suc (suc (suc (suc (suc (suc zero)))))))) (suc (suc zero))
      + h' zero (box (suc zero)) (suc zero)
