-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- fixture for tools/private-exposure's self-test: private names used only in bodies — nothing exposed
from std.Path use ◌≡◌, refl

twice : {A : Type 0} → (A → A) → A → A
twice f x = f (f x)

pub quad : {A : Type 0} → (A → A) → A → A
quad f = twice (twice f)

pub quad-id : {A : Type 0} (x : A) → quad (λ (a : A). a) x ≡ x
quad-id x = refl
