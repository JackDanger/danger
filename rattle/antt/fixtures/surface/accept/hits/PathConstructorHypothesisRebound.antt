-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A pattern three deep on a recursive path constructor of a plain higher inductive type: `w (dp (dp (dp y i3) i2) i1)`. Every case is `pt`, so every
-- face holds by computation (matches §14.2, §14.5). The text once drew "the eliminator's motive built here is not a type family the kernel accepts",
-- from a hypothesis left behind at a stale type.
data D : Type 0 where
  dz : D
  ds : D → D
  dp : (y : D) (i : 𝕀) → D [ i = 0 ↦ ds y | i = 1 ↦ ds y ]
data T2 : Type 0 where
  pt : T2
  lp : (i : 𝕀) → T2 [ i = 0 ↦ pt | i = 1 ↦ pt ]

abbrev w : D → T2
w dz = pt
w (ds y) = pt
w (dp dz i1) = pt
w (dp (ds y) i1) = pt
w (dp (dp dz i2) i1) = pt
w (dp (dp (ds y) i2) i1) = pt
w (dp (dp (dp y i3) i2) i1) = pt
