-- expect: reject [ExpectedRecord] ε.@generated
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Module App.OpenQualifiedCtor: `open X.c use …` with X.c an imported CONSTRUCTOR is refused at the open with a
-- message (its type is no record type); guards against an elaborator panic. docs/surface-syntax.md §2.2 "record" (open).
use basic.Data.Nat
from basic.Data.Nat use ℕ

open Nat.zero use ε

abbrev z : ℕ
z = Nat.zero
