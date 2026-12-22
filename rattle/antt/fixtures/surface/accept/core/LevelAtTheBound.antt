-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Twin of reject/core/LevelTooLargeInBody.antt: 2²⁴ = 16777216 is the largest level that may be
-- written (docs/kernel/interface.md, `LevelTooLarge`), in a declared type as in a body; its own
-- type, one higher, is a value and never written.
abbrev atMax : Type 16777216
atMax = Type 16777215

abbrev idMax : Type 16777216 → Type 16777216
idMax A = A
