-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The other order of GluedValueUnfoldedUnderAFaceThenReadOutsideIt: what a shared value remembers
-- of itself holds under the branch it was made in, and a reader under a STRONGER branch must look
-- again (see
-- docs/soundness-ledger.md, stability under restriction). The first argument compares the type t
-- with Sel's body written out, where i is generic: that looks through Sel to a stuck eliminator.
-- The second argument is typed under i = 0, where q @ i is true and t is Bool → Bool, so a λ
-- inhabits it.

data Bool : Type 0 where
  true : Bool
  false : Bool

Sel : Bool → Type 0
Sel = λ b. elim Bool {1} (λ c. Type 0) (Bool → Bool) Bool b

looksAgain : (x : Bool) (q : Path Bool true x) (W : Type 0 → Type 0) (i : 𝕀)
  (w : W (elim Bool {1} (λ c. Type 0) (Bool → Bool) Bool (q @ i))) → [ i = 0 ] → Bool → Bool
looksAgain = λ x q W (i : 𝕀) w.
  let t : Type 0 = Sel (q @ i)
  in (the (W t → ([ i = 0 ] → t) → [ i = 0 ] → t) (λ r s. s)) w (λ [ i = 0 ]. λ b. b)
