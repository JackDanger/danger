-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- An index equation solves a component of a record, beside two names of a constructor.
-- FAULTS: m1t m1 m1p
-- WATCH: f
-- TRUE: ok

abbrev f : (r : ℕ × ℕ) → Id ℕ r.0 zero → P → ℕ
f r refl (mk a b) = a

ok : Id ℕ (f (zero, zero) refl (mk zero n1)) zero
ok = refl
