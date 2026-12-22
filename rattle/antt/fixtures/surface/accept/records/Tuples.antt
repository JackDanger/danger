-- expect: accept
-- nf: third
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- docs/surface-syntax.md §1.5 verbatim: `triple`, ONE flat three-field type (`p.2` exists,
-- `p.1.1` does not; ℕ × (ℕ × ℕ) would be the nested pair) (§2.2; .0, .1, .2 with no
-- additional .a so that there is alpha equivalence of sigmas; flat n-ary). `swap` of §1.5, by a tuple pattern, is held back.
--   The pinned normal form is the third component.
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

abbrev triple : ℕ × ℕ × ℕ                                -- ONE flat three-field type: p.2 exists, p.1.1 does not;
triple = (zero , zero , suc zero)                 --   ℕ × (ℕ × ℕ) is the nested pair — equivalent, different type

abbrev third : ℕ
third = triple.2
