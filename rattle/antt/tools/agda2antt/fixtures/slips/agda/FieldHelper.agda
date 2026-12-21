-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A where-helper that calls its parent back THROUGH a function-valued field of the clause's
-- pattern ('sumTo (f i) a' under 'sumTo (node f) a'): the clause names that field's hypothesis,
-- which takes the field's own arguments first, and the helper's call goes through it.
module FieldHelper where

open import Base

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

dbl : ℕ → ℕ
dbl n = plus n n

data T : Set where
  lf   : ℕ → T
  node : (ℕ → T) → T

-- 'sumTo (lf v) a' is 2v + a, not symmetric in the field's argument and 'a': exchanged they
-- give another value
sumTo : T → ℕ → ℕ
sumTo (lf v)   a = plus (dbl v) a
sumTo (node f) a = go (suc (suc zero))
  where
  go : ℕ → ℕ
  go i = sumTo (f i) (suc (suc (suc a)))

sumTo-it : sumTo (node lf) zero ≡ suc (suc (suc (suc (suc (suc (suc (zero)))))))
sumTo-it = refl

-- the same at a match by index equations ('dq' ends at 'plus m m', which cannot compute): the
-- hypothesis takes the field's argument, the index, the field applied, the rest, the equalities
data D : ℕ → Set where
  dl : ℕ → D zero
  dq : {m : ℕ} → (ℕ → D m) → D (plus m m)

cntD : {m : ℕ} → D m → ℕ → ℕ
cntD (dl v) a = plus (dbl v) a
cntD (dq f) a = go (suc (suc zero))
  where
  go : ℕ → ℕ
  go i = cntD (f i) (suc (suc (suc a)))

cntD-it : cntD (dq {zero} dl) zero ≡ suc (suc (suc (suc (suc (suc (suc (zero)))))))
cntD-it = refl

-- a clause with a plain field and a function-valued one, over an indexed family (at a type
-- without indices a function that itself recurses through such a field is printed another way):
-- one helper calls on both, and the clause's own body calls through the function-valued one too
data M : ℕ → Set where
  ml : ℕ → M zero
  mn : {k : ℕ} → M k → (ℕ → M k) → M (suc k)

mix : {k : ℕ} → M k → ℕ → ℕ
mix (ml v)   a = plus (dbl v) a
mix (mn p f) a = plus (mix (f (suc zero)) a) (go (suc (suc zero)))
  where
  go : ℕ → ℕ
  go i = plus (mix p (suc a)) (mix (f i) (suc (suc (suc a))))

mix-it : mix (mn (ml (suc (suc (suc zero)))) ml) zero ≡ suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (zero))))))))))))))))
mix-it = refl
