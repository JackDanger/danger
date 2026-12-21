-- expect: accept
-- nf: two
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Each sort of a `mutual` data block gets the derived `NoConfusion` family of docs/elaborator/s6
-- §6.7 (by its own eliminator, the other sorts at the constant `Unit` motive), referable as
-- `Even.no_confusion`, `Odd.ap_osuc`, …: injectivity and disjointness of a mutual pair's
-- constructors follow from the eliminators alone and compute on `refl`, so `two` below reduces —
-- the mutual twin of NoConfusion.antt.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

mutual
  data Even : Type 0 where
    ezero : Even
    esuc  : Odd → Even
  data Odd : Type 0 where
    osuc : Even → Odd

abbrev esuc-injective : (m n : Odd) → Id {0} Even (esuc m) (esuc n) → Id {0} Odd m n
esuc-injective m n e = Even.no_confusion {0} (Id {0} Odd m n) (esuc m) (esuc n) e (λ e₁ α. e₁)

abbrev ezero-not-esuc : (n : Odd) → Id {0} Even ezero (esuc n) → (R : Type 0) → R
ezero-not-esuc n e R = Even.no_confusion {0} R ezero (esuc n) e

abbrev osuc-cong : (m n : Even) → Id {0} Even m n → Id {0} Odd (osuc m) (osuc n)
osuc-cong = Odd.ap_osuc

abbrev one : Odd
one = osuc ezero

-- computation: on refl the injectivity proof is refl, so transporting along it is the identity
abbrev two : ℕ
two = tr {0, 0} Odd one (λ k. ℕ) one (esuc-injective one one refl) (suc (suc zero))
