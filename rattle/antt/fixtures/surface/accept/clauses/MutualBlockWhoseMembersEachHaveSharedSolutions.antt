-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Each member of the block has a chain of inferred solutions, `?Aₖ := Pair ?Aₖ₋₁ ?Aₖ₋₁`, long enough to be shared as auxiliary definitions
-- (docs/elaborator/s5 §5.9). A block's members are zonked one after the other, among the same metavariables, and each zonk decides
-- anew what is shared. The first member's zonk cuts links of BOTH chains to what they need of the context, `A`. The second member's must
-- spell such a link with what IT keeps: spelled as the first left it, the link names one that the second does not keep, and the
-- block is refused with `MetaInKernel`.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev Pair {ℓ} : Type ℓ → Type ℓ → Type (ℓ + 1)
Pair A B = (P : Type ℓ) → (A → B → P) → P

abbrev dup {ℓ} : {A : Type ℓ} → A → Pair A A
dup a = λ P p. p a a

abbrev k2 {ℓ} : {A : Type ℓ} → ℕ → A → ℕ
k2 n a = n

mutual
  data T : Type 0 where
    leaf : T
    node : F → T

  data F : Type 0 where
    fnil : F
    fcons : T → F → F

mod _ (p1 p2 p3 p4 p5 p6 p7 p8 : ℕ) where
  abbrev mutual
    sT : (A : Type 0) (a : A) → T → ℕ
    sT A a leaf = k2 zero (dup (dup (dup (dup (dup (dup (dup (dup (dup (dup (a)))))))))))
    sT A a (node f) = sF A a f

    sF : (A : Type 0) (a : A) → F → ℕ
    sF A a fnil = k2 zero (dup (dup (dup (dup (dup (dup (dup (dup (dup (a))))))))))
    sF A a (fcons t f) = sT A a t
