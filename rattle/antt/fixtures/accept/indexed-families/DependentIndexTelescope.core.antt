-- expect: accept
-- nf: coeW
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A DEPENDENT index telescope whose first index lives in a type that VARIES along the line:
-- `W A : (a : A) → Sing A a → Type`. Moving the indices (mcoe, Cavallo–Harper Fig. 8 top)
-- coerces the second index along `Sing (A z) –` instantiated at the r⇝z FILLER `coe 0 z (z'.A z')
-- x` of the first, not at its endpoint — visible in the printed index lines, where the inner
-- coercions run to the bound stage (`coe z 1 … (coe 0 z … x)`) rather than to 1.

data Sing (A : Type 0) : A → Type 0 where
  sing : (a : A) → Sing A a

data W (A : Type 0) : (a : A) → Sing A a → Type 0 where
  w : (a : A) (s : Sing A a) → W A a s

coeW : (A : 𝕀 → Type 0) (x : A 0) → W (A 1) (coe 0 1 (z. A z) x) (coe 0 1 (z. Sing (A z) (coe 0 z (z'. A z') x)) (sing x))
coeW = λ A x. coe 0 1 (z. W (A z) (coe 0 z (z'. A z') x) (coe 0 z (z'. Sing (A z') (coe 0 z' (z''. A z'') x)) (sing x))) (w x (sing x))
