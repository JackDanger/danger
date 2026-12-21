-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- coe along a line of formal composite types x. H φ x j one of whose tubes is on a COFIBRATION
-- VARIABLE φ : 𝔽 (docs/kernel/cubical.md "The interval and the cofibration language") next to a
-- tube on the line variable, x = j. The hand-written rule (docs/kernel/universe.md "Formal
-- composite types", coercion: App. B p.164 transcribed as universe.rs coe_fcom) distinguishes tubes
-- ξ with ∀x.ξ from the others; φ does not mention x, so ∀x.φ = φ and it enters the rule's inner
-- compositions as a tube with clause φ, while x = j does not. Coherence, stated through Sub types on
-- a let-bound value, so that the generically computed value is restricted AFTER evaluation: under [φ] the type line
-- is its tube's far end x. ua not @ 1 = Bool throughout, so the coercion must be coe along that
-- (underPhi) — on the neutral m j; at j = 0 / j = 1 and at k = 0 / k = 1 it must be the same term
-- written at that face (atJ, atK; k = 0 by coe r r ≡ id, docs/kernel/cubical.md "The Kan
-- operations"). Likewise hcom in such a type is, under [φ], the hcom in Bool (hUnderPhi). No normal
-- form is pinned: the generic value is a large box whose shape is the rule's business, not the
-- fixture's.

data Bool : Type 0 where
  true  : Bool
  false : Bool

not : Bool → Bool
not = λ b. elim Bool {0} (λ _. Bool) false true b

IsEquivNot : Type 0
IsEquivNot = (b : Bool) → IsContr {0} (Fiber {0} Bool Bool not b)

notEquiv : IsEquivNot → Equiv {0} Bool Bool
notEquiv = λ c. record { 0 = not; 1 = c }

uaNot : IsEquivNot → Path (Type 0) Bool Bool
uaNot = λ c. ⟨x⟩ V x Bool Bool (notEquiv c)

H : IsEquivNot → 𝔽 → 𝕀 → 𝕀 → Type 0
H = λ c (φ : 𝔽) (x j : 𝕀). hcom 0 1 (Type 0) [φ ↦ z. uaNot c @ z | x = j ↦ z. uaNot c @ z] Bool

g : (c : IsEquivNot) (φ : 𝔽) (m : (j : 𝕀) → H c φ 0 j) (j k : 𝕀) → H c φ k j
g = λ c (φ : 𝔽) m (j k : 𝕀). coe 0 k (x. H c φ x j) (m j)

underPhi : (c : IsEquivNot) (φ : 𝔽) (m : (j : 𝕀) → H c φ 0 j) (j k : 𝕀)
         → Sub (H c φ k j) [φ ↦ coe 0 k (x. uaNot c @ 1) (m j)]
underPhi = λ c (φ : 𝔽) m (j k : 𝕀). let v : H c φ k j = g c φ m j k in in_s v

atJ : (c : IsEquivNot) (φ : 𝔽) (m : (j : 𝕀) → H c φ 0 j) (j k : 𝕀)
    → Sub (H c φ k j) [j = 0 ∨ j = 1 ↦ [j = 0 ↦ coe 0 k (x. H c φ x 0) (m 0) | j = 1 ↦ coe 0 k (x. H c φ x 1) (m 1)]]
atJ = λ c (φ : 𝔽) m (j k : 𝕀). let v : H c φ k j = g c φ m j k in in_s v

atK : (c : IsEquivNot) (φ : 𝔽) (m : (j : 𝕀) → H c φ 0 j) (j k : 𝕀)
    → Sub (H c φ k j) [k = 0 ∨ k = 1 ↦ [k = 0 ↦ m j | k = 1 ↦ coe 0 1 (x. H c φ x j) (m j)]]
atK = λ c (φ : 𝔽) m (j k : 𝕀). let v : H c φ k j = g c φ m j k in in_s v

-- and hcom in such a type: under φ it is hcom in Bool
hg : (c : IsEquivNot) (φ : 𝔽) (t : (y j : 𝕀) → H c φ 0 j) (j k : 𝕀) → H c φ 0 j
hg = λ c (φ : 𝔽) t (j k : 𝕀). hcom 0 1 (H c φ 0 j) [k = 0 ↦ y. t y j] (t 0 j)

hUnderPhi : (c : IsEquivNot) (φ : 𝔽) (t : (y j : 𝕀) → H c φ 0 j) (j k : 𝕀)
          → Sub (H c φ 0 j) [φ ↦ hcom 0 1 (uaNot c @ 1) [k = 0 ↦ y. t y j] (t 0 j)]
hUnderPhi = λ c (φ : 𝔽) t (j k : 𝕀). let v : H c φ 0 j = hg c φ t j k in in_s v
