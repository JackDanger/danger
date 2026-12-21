-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module FieldInAType where
open import Pre

record Dp : Set where
  field
    ix : ℕ
    tg : Tag ix
    ls : L
open Dp public

-- the helper's type names the first field; its body calls a field whose type depends on nothing
c6b : ℕ → T → Dp
c6b a t .ix = suc a
c6b a t .tg = tag (suc a) (cons a nil)
c6b a (lf v) .ls = cons v nil
c6b a (node l r) .ls = go (c6b a l .tg)
  where
  go : Tag (c6b a l .ix) → L
  go (tag _ xs) = app xs (app (c6b (suc a) l .ls) (c6b a r .ls))

c6b-a : c6b n2 tC .ls ≡ (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) nil)))))))))
c6b-a = refl
