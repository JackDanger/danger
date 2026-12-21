-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A data type whose first INDEX is hidden: 'data Same : ∀ {n} → Shape n → Shape n → Set'.
-- antt's data types have hidden parameters and no hidden indices ('NotYetSupported: an index of
-- a data type is an explicit binder (x : I) → or a plain I →'). Every index of a data type is written explicit, in the declaration and at
-- every use, which is printed from the same signature: 'data Same : (n : ℕ) → …', 'Same n s s'.
module HiddenIndex where

open import Base

data Shape : ℕ → Set where
  leaf : Shape zero
  node : {n : ℕ} → Shape n → Shape (suc n)

data Same : ∀ {n} → Shape n → Shape n → Set where
  same-leaf : Same leaf leaf
  same-node : ∀ {n} {s t : Shape n} → Same s t → Same (node s) (node t)

same-refl : ∀ {n} (s : Shape n) → Same s s
same-refl leaf = same-leaf
same-refl (node s) = same-node (same-refl s)

-- the index given by name at a use, and a match that refines it
depth : ∀ {n} {s t : Shape n} → Same {n} s t → ℕ
depth same-leaf = zero
depth (same-node p) = suc (depth p)

depth-it : depth (same-refl (node (node leaf))) ≡ suc (suc zero)
depth-it = refl
