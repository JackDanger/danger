-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- source: docs/listing.md ("Names"): between double quotes a character that cannot stand for itself is
--         written \u{H}, and "" is the empty name. Every string is a name to the kernel.
"" : Type 1
"" = Type 0

"a\u{22}b" : Type 1
"a\u{22}b" = ""

"line\u{a}end" {"\u{5c}"} : Type ("\u{5c}" + 1)
"line\u{a}end" = Type "\u{5c}"

-- a binder, a label and a projection
id : (A : Type 0) → A → A
id = λ A "\u{0}". "\u{0}"

R : Type 1
R = {"\u{200b}" : Type 0; z : "\u{200b}"}

w : (r : R) → r."\u{200b}"
w = λ r. r.z

-- no binder that cannot be named answers to the empty name
two : Type 1
two = (x y : "") → ""

refl : (A : Type 0) ("" : A) → Path A "" ""
refl = λ A "". ⟨i⟩ ""
