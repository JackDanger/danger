-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The honest twin of reject/indexed-families/LoopToIdNotRefl.core.antt: the circle's loop taken to
-- Id S¹ base base by the Path→Id map and back to a path by J (docs/kernel/indexed-families.md:
-- "the types are equivalent — CH §7.6 give the maps and leave the round trips to the reader; we
-- make them a fixture"). Path→Id is coe in `Id A a –`, the value fcoe ∘ tcoe at the indexed sort
-- (docs/kernel/kan-data.md "Coercion"): pathToId loop is an fcoe of refl along `i. Id S¹ base
-- (loop i)`, not refl (the reject twin), and J computes on it by coe in the motive
-- (docs/kernel/eliminators.md, the third computation rule), so `around` is loop up to a path —
-- a composite whose x = 1 tube is loop, over a cap that is itself a constant composite at base
-- (refl · loop, in effect) — and not ⟨_⟩ base
-- (reject/indexed-families/LoopThroughIdNotConstant.core.antt).
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [i = 0 ↦ base | i = 1 ↦ base]
data Unit : Type 0 where
  tt : Unit
data Id (A : Type 0) (a : A) : A → Type 0 where
  refl : Id A a a

-- Path→Id is transport of refl in `Id A a –`; coe at the indexed sort is the value fcoe ∘ tcoe
-- (docs/kernel/kan-data.md "Coercion"). Written beneath a Π from when coe headed by Id was refused;
-- the detour is harmless and kept.
pathToId : (A : Type 0) (a b : A) → Path A a b → Id A a b
pathToId = λ A a b p. (coe 0 1 (i. Unit → Id A a (p @ i)) (λ _. refl)) tt

idToPath : (A : Type 0) (a b : A) → Id A a b → Path A a b
idToPath = λ A a b q. elim Id {0} A a (λ b _. Path A a b) (⟨_⟩ a) b q

loopId : Id S¹ base base
loopId = pathToId S¹ base base (⟨i⟩ loop i)

around : Path S¹ base base
around = idToPath S¹ base base loopId

-- on refl itself the composite does compute, by J's ι: the constant path
onRefl : Path (Path S¹ base base) (idToPath S¹ base base refl) (⟨_⟩ base)
onRefl = ⟨_⟩ ⟨_⟩ base
