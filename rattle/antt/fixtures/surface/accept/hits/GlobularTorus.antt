-- expect: accept
-- nf: south
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Cavallo–Harper's "globular" torus (CHTT Part IV §7.2, second presentation; the core twin is
-- fixtures/accept/hits/GlobularTorus.core.antt): the square's x-faces are the point and its
-- y-faces are COMPOSITES of boundary terms — an `hcom` whose cap and tubes are earlier
-- constructors, written in a face exactly as in a term but with its type left to the face (the
-- sort instance `T`; docs/kernel/hits.md "Faces", CH Fig. 2's fhcom). The corners agree because
-- under x = ε the composite reduces to its true tube's end. `south` below is the y = 1 face BY
-- COMPUTATION — the square restricted to that side is the composite value, as pinned.
data T : Type 0 where
  b     : T
  loopa : (x : 𝕀) → T [ x = 0 ↦ b | x = 1 ↦ b ]
  loopb : (x : 𝕀) → T [ x = 0 ↦ b | x = 1 ↦ b ]
  surf  : (x y : 𝕀) → T
            [ x = 0 ↦ b
            | x = 1 ↦ b
            | y = 0 ↦ hcom 0 1 (loopa x) [ x = 0 ↦ z. b | x = 1 ↦ z. loopb z ]
            | y = 1 ↦ hcom 0 1 (loopb x) [ x = 0 ↦ z. b | x = 1 ↦ z. loopa z ] ]

abbrev south : (x : 𝕀) → T [ x = 0 ↦ b | x = 1 ↦ b ]
south x = surf x 1
