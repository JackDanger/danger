-- expect: accept
-- nf: summary
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A `mutual` block inside `mod _ {ℓ̄} (Γ) where …` means what its two parts mean, composed
-- (docs/elaborator/s4 §4.12): Γ leads every declaration of the block. A block of data
-- declarations is one kernel signature whose sorts all take Γ as leading uniform parameters — so
-- the block's "one parameter telescope" (§4.12 `mutual`) starts with Γ in each of them by
-- construction; a block of definitions is matches §11.9's one eliminator family, every signature and body
-- elaborated under Γ and closed over it (`Π Γ. S`, `λ Γ. b`) as a single definition's are. Inside
-- the block a data type of the block is always AT the block's variables (`Tree` is `Tree A`),
-- so the functions' matched types take that parameter not as an argument of their own but as a
-- term of the block's context, the same one in every function: the shared motives and methods
-- mention it as it is (matches §11: a parameter of the signature is a
-- column of every member, or one term of the block's common context in all of them).
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero  + n = n
suc m + n = suc (m + n)

mod _ {ℓ} (A : Type ℓ) where
  mutual                               -- one signature; `A` leads both sorts' parameters
    data Tree : Type ℓ where
      node : A → Forest → Tree         -- targets and sibling fields: the block's `A` unwritten
    data Forest : Type ℓ where
      fnil  : Forest
      fcons : Tree → Forest → Forest

  abbrev mutual                               -- the matched types are `Tree A`, `Forest A`: `A` fixed
    sizeT : Tree → ℕ
    sizeT (node a f) = suc (sizeF f)
    sizeF : Forest → ℕ
    sizeF fnil        = zero
    sizeF (fcons t f) = sizeT t + sizeF f

  abbrev total : Forest → ℕ                   -- a later sibling of the block: `sizeF` at the block's `A`
  total f = sizeF f + sizeF fnil

  mod _ (g : A → A) where           -- a nested block: its parameter in the bodies only, the
    abbrev mutual                             -- outer one in the matched types; a `where` in a member
      mapT : Tree → Tree
      mapT (node a f) = node (g' a) (mapF f)
        where
          g' : A → A
          g' x = g (g x)
      mapF : Forest → Forest
      mapF fnil        = fnil
      mapF (fcons t f) = fcons (mapT t) (mapF f)

-- from outside: everything takes the blocks' parameters as arguments
abbrev grove : Forest ℕ
grove = fcons (node zero fnil) (fcons (node (suc zero) (fcons (node zero fnil) fnil)) fnil)

-- a signature declared OUTSIDE, with two parameters: a block fixing the first (`n`, the
-- block's) and taking the second as an argument of each function (`m`, a column, bound where
-- each likes) — one position mentioned, one abstracted, in every shared term
mutual
  data P (n m : ℕ) : Type 0 where
    pleaf : P n m
    pnode : Q n m → P n m
  data Q (n m : ℕ) : Type 0 where
    qleaf : Q n m
    qnode : P n m → Q n m

mod _ (n : ℕ) where
  abbrev mutual
    fp : (m : ℕ) → P n m → ℕ
    fp m pleaf     = n
    fp m (pnode q) = gq zero m q + m
    gq : ℕ → (m : ℕ) → Q n m → ℕ     -- an extra (generalized) argument before the parameter
    gq k m qleaf     = m + k
    gq k m (qnode p) = fp m p

-- an implicit block parameter: an implicit argument of both functions, determined by the
-- matched argument's type (§4.11, per declaration); `Tree B` is the first module block's
-- `Tree`, used from outside that block, applied to this block's `B`
mod _ {B : Type 0} where
  abbrev mutual
    leavesT : Tree B → ℕ
    leavesT (node b f) = leavesF f
    leavesF : Forest B → ℕ             -- (an empty forest counts as one leaf)
    leavesF fnil        = suc zero
    leavesF (fcons t f) = leavesT t + leavesF f

-- sizeF grove = 3; total grove = 3; sizeF (mapF suc grove) = 3; fp 2 5 (pnode (qnode pleaf)) =
-- gq 0 5 (qnode pleaf) + 5 = fp 5 pleaf + 5 = 2 + 5 = 7; leavesF grove = 1 + 1 + 1 + 1 = 4  →  20
abbrev summary : ℕ
summary = sizeF ℕ grove + total ℕ grove + sizeF ℕ (mapF ℕ suc grove) + fp (suc (suc zero)) (suc (suc (suc (suc (suc zero))))) (pnode (qnode pleaf)) + leavesF grove
