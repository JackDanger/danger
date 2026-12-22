-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- The controls of tools/second-reading/run.py, which says what each run of this text must give.
data N : Type 0 where
  zero : N
  suc : N → N

infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

data At (n : N) : Type 0 where
  here : At n

one : N
one = suc zero

two : N
two = suc (suc zero)

-- `search` takes the first of its list that fits, so each of these moves when the list is reversed.
stated : At (search (one, two))
stated = here

at_one : At one
at_one = here

loses_its_proof : At (search (one, two))
loses_its_proof = at_one

has_a_hole : At (search (one, two))
has_a_hole = ?

mutual
  first : N → At (search (one, two))
  first zero = at_one
  first (suc n) = second n

  second : N → At one
  second zero = here
  second (suc n) = first n

data D : Type 0 where
  d : At (search (one, two)) → D

record R : Type 0 where
  r : At (search (one, two))

abbrev open_body : N
open_body = search (one, two)

unfoldable unfoldable_body : N
unfoldable_body = search (one, two)

shut_body : N
shut_body = search (one, two)

unfolded_body : N
unfolded_body = search (one, two)

reads_it : At unfolded_body → At one
unfolding unfolded_body
reads_it a = a

-- With `f` written out as `λ x. f x` in the recursive call, another recursion is compiled.
abbrev iterate : {f : N → N} → At (f zero) → (n : N) → ((x : N) → At (f x)) → N
iterate {f} a zero all = zero
iterate {f} a (suc n) all = suc (iterate a n all)

-- Texts on which the other flips act, and nothing moves.
abbrev both : {A : Type 0} → (A → N) → (A → N) → (N → A) → N × N
both f g a = (f (a zero), g (a zero))

two_wait : N × N → N × N
two_wait pair = both (λ p. p.1) (λ q. q.0) (λ n. pair)

both_ends : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → N
both_ends i = zero

size : {A : Type 0} → A → N
size a = zero

mod _ (add : N → N → N) (comm : (a b : N) → add a b ≡ add b a) (l m : N × N) where
  in_place : At (add (size {A = N × N} l) (size {A = N × N} m)) → N
  in_place h =
      let u : N = unfold one in zero in
      let y : At (add (size m) (size l)) = first_of (search (comm, h) depth 1, search here) in u
