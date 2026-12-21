-- expect: accept
-- nf: test
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- An implicit solved BEFORE its universe level is known, then reached from a later, kernel-checked
-- candidate (docs/elaborator/s5-metavariables.md §5.9 "Solved metavariables are glued", the
-- level-clean guard): in `app id tt`, unifying id's inserted type `?A₂ → ?A₂` with `?A₁ → ?B₁`
-- records ?A₂/?B₁ while their levels are open; `tt` then fixes the level and A₁ := Unit; k's
-- `?A₃ ≡ ?B₁` builds the candidate `?B₁` — folded — whose recorded copy in the kernel's store
-- carries the stale level. Asked about that copy the kernel would answer "expected Type ?ℓ, got
-- Type 0"; the guard asks it about the full zonk instead.
data Unit : Type 0 where
  tt : Unit

abbrev id {ℓ} : {A : Type ℓ} → A → A
id x = x

abbrev app {ℓ} : {A B : Type ℓ} → (A → B) → A → B
app f a = f a

abbrev k {ℓ} : {A : Type ℓ} → A → A
k x = x

abbrev test : Unit
test = k (app id tt)
