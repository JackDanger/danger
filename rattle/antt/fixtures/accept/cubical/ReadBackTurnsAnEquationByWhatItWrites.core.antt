-- expect: accept
-- nf: shapes
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Read-back writes an equation between an endpoint and a variable with the variable first, and
-- leaves every other equation as it stands. It goes by what it WRITES, which
-- is each side's representative under the branch it reads beneath, not by the formula it was handed.
-- So `i = j` beneath `i = 0` is `j = 0`, whether the formula was made outside the branch (`X`) or
-- beneath it: two convertible values in one context read back as one tree. And `0 = k` beneath
-- `k = 1` has an endpoint on both sides and stays `0 = 1`.
shapes : (G : 𝔽 → Type 0) (i j k : 𝕀) → [i = 0] → [k = 1] → Type 0 × (Type 0 × Type 0)
shapes = λ G (i j k : 𝕀). let X : Type 0 = G (i = j) in let Y : Type 0 = G (0 = k) in λ [i = 0]. λ [k = 1]. record {0 = X; 1 = record {0 = G (i = j); 1 = Y}}
