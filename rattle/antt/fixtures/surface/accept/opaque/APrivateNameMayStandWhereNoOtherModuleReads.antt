-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Abstract bodies, private declarations, what the line unfolds, a form over an `unfoldable pub` name and a private field's label pass (docs/elaborator/s3 §3.1).
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub data P : ℕ → Type 0 where
  p : (n : ℕ) → P n

lem : (n : ℕ) → P n
lem n = p n

ruleset rs = (lem)

pub in_an_abstract_body : P zero
in_an_abstract_body = search rs

abbrev in_a_private_one : P zero
in_a_private_one = search rs

unfoldable pub on_the_line : P zero
unfolding lem
on_the_line = search rs

unfoldable pub g : ℕ
g = zero

pub over_a_form : unfold g in (P g → ℕ)
over_a_form = unfold g in (λ x. zero)

unfoldable mutual
  pub first : ℕ → ℕ
  first zero = zero
  first (suc n) = n
  second : ℕ → ℕ
  second zero = zero
  second (suc n) = n

pub over_a_block : unfold first in (P (first zero) → ℕ)
over_a_block = unfold first in (λ x. zero)

data Q : Type 0 where
  q : Q

pub T : Type 0
T = Q

abbrev pub under_a_shut_line : T → ℕ
unfolding T
under_a_shut_line q = zero

pub record R : Type 0 where
  pub a : ℕ
  b : ℕ

pub record S : Type 0 where
  pub a : ℕ
  b : Q

abbrev pub by_a_pattern : S → ℕ
by_a_pattern record { a = x; .. } = x

pub data D : Type 0 where
  d : S → D

pub in_a_statement : (y : D) → P (elim y [ d record { a = x; .. } ↦ x ]) → ℕ
in_a_statement y x = zero

record H : Type 0 where
  pub h : ℕ

pub record O : Type 0 where
  it : H

abbrev pub by_a_projection : O → ℕ
by_a_projection o = H.h o.it

Inv : ℕ → Type 0
Inv n = P n

pub record Kept : Type 0 where
  pub n : ℕ
  ok : Inv n

abbrev pub by_clauses : Kept → ℕ
by_clauses record { n = zero; .. } = zero
by_clauses record { n = suc k; .. } = k

unfoldable pub Alias : Type 0
Alias = Kept

unfoldable pub behind_the_line : Alias → ℕ
unfolding Alias
behind_the_line record { n = zero; .. } = zero
behind_the_line record { n = suc k; .. } = k

pub Sub : Type 0
Sub = (n : ℕ) × Inv n

abbrev pub of_a_subtype : Sub → ℕ
unfolding Sub
of_a_subtype (zero, h) = zero
of_a_subtype (suc n, h) = n

bound : ℕ
bound = zero

pub data V : ℕ → Type 0 where
  vn : V zero
  vc : {n : ℕ} → ℕ → V n → V (suc n)

pub record Buffer : Type 0 where
  it : V (suc bound)

abbrev pub head : Buffer → ℕ
head record { it = vc x t } = x

data Below : Type 0 where
  below : (n : ℕ) → Id ℕ n bound → Below

pub Shut : Type 0
Shut = Below

abbrev pub of_a_shut_type : Shut → ℕ
unfolding Shut
of_a_shut_type (below zero e) = zero
of_a_shut_type (below (suc n) e) = n

go : ℕ → P bound → ℕ
go zero x = zero
go (suc n) x = n

unfoldable pub by_a_helper : ℕ → ℕ
unfolding go
by_a_helper n = go n (p _)

mod _ (n : ℕ) where
  abbrev in_a_block : P bound → ℕ
  in_a_block x = zero

  abbrev pub by_its_twin : ℕ
  by_its_twin = in_a_block (p _)

unfoldable abbrev pub at_bound : ℕ
unfolding bound
at_bound = bound

pub over_an_abbrev : (unfold at_bound in Id ℕ at_bound zero) → ℕ
over_an_abbrev e = zero

pub shut : ℕ
shut = zero

unfoldable abbrev pub key : ℕ
unfolding shut
key = zero

pub over_a_key : (unfold key in Id ℕ shut zero) → ℕ
over_a_key e = zero

pub of_a_field : (r : R) → P r.b → ℕ
of_a_field r x = zero
