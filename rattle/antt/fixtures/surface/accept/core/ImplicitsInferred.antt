-- expect: accept
-- nf: three
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Omitted implicit arguments are metavariables determined by unification (s5 §5.3, §5.9): in
-- `id (suc zero)` the type argument {A} is solved from the explicit argument's type (?A := ℕ) and
-- the level {ℓ} from that type's universe (?ℓ := 0, the sort step of a type comparison); under
-- binders the metavariable is closed over the context and solved through its spine (`const x y`);
-- inside a `let` the let-bound entry is not part of that spine. Every declaration is zonked to a
-- metavariable-free term and admitted by the kernel.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev id {ℓ} : {A : Type ℓ} → A → A
id x = x

abbrev const : {A B : Type 0} → A → B → A
const a b = a

abbrev two : ℕ
two = id (suc (id zero))

abbrev k : ℕ → ℕ → ℕ
k x y = const x (suc y)

abbrev l : ℕ → ℕ
l x = let y : ℕ = suc x in const (id x) y

abbrev three : ℕ
three = suc (k two (l zero))
