-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A 'with' in a function of a section whose parameter is typed through a one-clause NAME. Agda
-- 2.8.0 keeps the name in the type of the with-function it makes for this module; where it writes
-- such a type unfolded (fixtures/slips WithNormalized) the converter does not mind: 'pick' comes
-- out whole either way, and the unit test also edits this module's dump to that shape
-- (../README.md)
module WithNamedType where
open import Base

data T : Set where
  lf   : ℕ → T
  node : T → T → T

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

even? : ℕ → Bool
even? zero          = true
even? (suc zero)    = false
even? (suc (suc n)) = even? n

-- the name, a COPY made by the module application: 'Same k' is 'k ≡ k'
open import Par T using (Same)

module _ (k : ℕ) (s : Same k) where
  -- the with-function calls 'pick' back on a field of the clause's pattern
  pick : T → ℕ → ℕ
  pick (lf v)     a = plus v (plus k a)
  pick (node l r) a with even? a
  ... | true  = pick l (suc a)
  ... | false = pick r (suc (suc a))

one two three : ℕ
one   = suc zero
two   = suc one
three = suc two

-- a = 0 is even: pick l 1; l = node (lf 1) (lf 2), 1 is odd: pick (lf 2) 3 = 2 + (3 + 3) = 8
pick-it : pick three refl (node (node (lf one) (lf two)) (lf zero)) zero ≡ suc (suc (suc (suc (suc (suc (suc (suc zero)))))))
pick-it = refl

-- A 'with' whose branch matches 'refl' and so DETERMINES a variable of the parent's clause: in
-- the function Agda makes for it that clause has a dot where the parent's clause has the
-- variable. A where-helper cannot match on the clause's variables, so the function keeps that
-- variable (n) as an argument of its own (fixtures/slips WithDetermines has the shapes)
data Cmp (i n : ℕ) : Set where
  differ : Cmp i n
  same   : i ≡ n → Cmp i n

cmp : (i n : ℕ) → Cmp i n
cmp i n = differ

reach : T → ℕ → ℕ → ℕ
reach (lf v)     i n = plus v (plus i n)
reach (node l r) i n with cmp i n
... | differ    = reach l i n
... | same refl = reach r i i

-- A with-clause that matches on the RECURSIVE FIELD l of the parent's clause: the function Agda
-- makes for the 'with' must keep l as an argument of its own, and no induction hypothesis of
-- the clause stands for its calls of 'deep' on that copy or a part of it: the group stays holes
deep : T → ℕ → ℕ
deep (lf v)              a = plus v a
deep (node l r)          a with even? a
deep (node (lf v)     r) a | true  = plus v (deep r a)
deep (node (node x y) r) a | true  = deep x (suc a)
deep (node l r)          a | false = suc (deep l (suc a))

-- A 'with' nested in a with-clause of a function that must keep a variable as its own (the
-- outer match determines n): no helper of such a function is put back, the group stays holes
nestp : T → ℕ → ℕ → ℕ
nestp (lf v)     i n = plus v (plus i n)
nestp (node l r) i n with cmp i n
nestp (node l r) i n  | differ = nestp l i n
nestp (node l r) i .i | same refl with even? i
nestp (node l r) i .i | same refl | true  = nestp r i i
nestp (node l r) i .i | same refl | false = nestp l (suc i) i

-- The INNER with-clauses match on a variable of nestq's own clause (b), so the inner function would
-- need b as an argument of its own. The converter does not do that under a with-clause: holes
nestq : T → Bool → ℕ → ℕ
nestq (lf v)     b     a = plus v a
nestq (node l r) b     a with even? a
nestq (node l r) b     a | false = nestq l b (suc a)
nestq (node l r) b     a | true with even? (suc a)
nestq (node l r) true  a | true | w = nestq l false a
nestq (node l r) false a | true | w = nestq r true a
