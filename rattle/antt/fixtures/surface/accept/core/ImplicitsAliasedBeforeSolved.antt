-- expect: accept
-- nf: t1
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Two implicits aliased to one open metavariable, then met: `u v : ?A` while the λ is checked,
-- id's implicits solved ?D := ?A, ?E := ?A (glued), and same2's type compares the aliases — a
-- flex-flex pair that a glued ?D read as RIGID would turn into "?A occurs in its own solution"
-- (unify.rs `shape`; no cubical features involved).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev id {ℓ} : {A : Type ℓ} → A → A
id x = x

abbrev same2 {ℓ} : {A : Type ℓ} → A → A → A
same2 x y = x

abbrev app2 {ℓ} : {A B : Type ℓ} → (A → A → B) → A → B
app2 f a = f a a

abbrev t1 : ℕ
t1 = app2 (λ u v. same2 (id u) (id v)) zero

abbrev twice {ℓ} : {A : Type ℓ} → (A → A) → A → A
twice f x = f (f x)

abbrev t4 : ℕ
t4 = twice (λ w. same2 (id w) (id (id w))) zero
