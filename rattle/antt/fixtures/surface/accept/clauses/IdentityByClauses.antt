-- expect: accept
-- nf: sym-trans
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The identity family's eliminator recovered through clauses
-- (J computes on refl through a clause; matches §10.1 rule 2): a clause matching `refl`
-- on `p : Id A a b` splits an indexed family whose index b is a variable of the function, so the
-- motive binds it and the case instantiates it to a — `subst`, `sym`, `trans`, `cong` and J
-- itself need no equations and no K. Each computes on `refl` by the kernel's ι-rule, which
-- `j-refl` states inside the theory: `j P d refl` and `d` are convertible, so `refl` proves
-- their identity. (The prelude's Id/refl/J are in scope unqualified, docs/elaborator/s1 §1.4;
-- these definitions use them rather than redeclare the family; the kernel knows them as
-- `Prim.Id`, `Prim.refl`, which is how a normal form prints them.)
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev subst {ℓ ℓ'} : {A : Type ℓ} (P : A → Type ℓ') {a b : A} → Id A a b → P a → P b
subst P refl x = x

abbrev sym {ℓ} : {A : Type ℓ} {a b : A} → Id A a b → Id A b a
sym refl = refl

abbrev trans {ℓ} : {A : Type ℓ} {a b c : A} → Id A a b → Id A b c → Id A a c
trans refl q = q

abbrev cong {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {a b : A} → Id A a b → Id B (f a) (f b)
cong f refl = refl

abbrev j {ℓ ℓ'} : {A : Type ℓ} {a : A} (P : (b : A) → Id A a b → Type ℓ') → P a refl → {b : A} (p : Id A a b) → P b p
j P d refl = d

abbrev j-refl {ℓ ℓ'} : {A : Type ℓ} {a : A} (P : (b : A) → Id A a b → Type ℓ') (d : P a refl)
    → Id (P a refl) (j P d refl) d
j-refl P d = refl

abbrev one : ℕ
one = suc zero

abbrev pred : ℕ → ℕ
pred = elim [ zero ↦ zero | suc n ↦ n ]

-- closed: sym, cong and trans of refl compute to refl by three ι-steps (pred one is zero)
abbrev at-one : Id ℕ one one
at-one = refl

abbrev sym-trans : Id ℕ zero zero
sym-trans = trans (sym refl) (cong pred at-one)
