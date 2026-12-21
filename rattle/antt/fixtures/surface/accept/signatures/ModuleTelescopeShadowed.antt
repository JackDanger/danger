-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A `mod _ (Γ)` telescope is scoped ONCE, at the block's header, against the names visible there
-- (docs/elaborator/s3-scope-and-resolution.md (5); s4 §4.12 "As built"): a declaration inside the
-- block spelled like what the telescope used — here the block's own `IsContr`, covering Prim's,
-- which typed the parameter `c` — is what that NAME means from there on, and changes nothing about
-- the telescope: `c` keeps the type `Prim.IsContr A` the header gave it, for the declarations
-- before and after the shadowing one and for the members of a `mutual` block, while the NAME,
-- in a later signature, a constructor type or an inner block's telescope (read at ITS header),
-- is by then the block's own. (By
-- rule, the telescope has to write `Prim.IsContr`.)
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

mod _ (A : Type 0) (c : Prim.IsContr A) where
  abbrev before : A
  before = c.0

  -- the block's own IsContr: the name means this one below; the parameter c is untouched
  abbrev IsContr : ℕ → Type 0
  IsContr zero = ℕ
  IsContr (suc n) = A

  abbrev after : A
  after = c.0

  abbrev atOne : IsContr (suc zero)
  atOne = c.0

  mutual
    data T : Type 0 where
      leaf : IsContr (suc zero) → T
      node : F → T
    data F : Type 0 where
      nil : F
      cons : T → F → F

  abbrev ofCenter : T
  ofCenter = leaf c.0

  mod _ (d : IsContr (suc zero)) where
    abbrev inner : A
    inner = d
