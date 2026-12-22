-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Twin of reject/cubical/HcomAtALine.antt: the same program with the type of lines, the extension type
-- with no faces `(i : 𝕀) → A [ ]`, where that one has the line `(i : 𝕀) → A`.
abbrev ok : (A : Type 0) (f : (i : 𝕀) → A [ ]) → (i : 𝕀) → A [ ]
ok A f = hcom 0 1 f [ ]
