-- expect: accept
-- nf: pathToId
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The Path→Id map of docs/kernel/indexed-families.md: transporting refl along a path is coe at
-- the INDEXED sort `Id A a –` — the formal coercion fcoe after total-space coercion tcoe
-- (docs/kernel/kan-data.md "Coercion"; Cavallo–Harper Fig. 8). The normal form pins what the
-- based identity family gives: tcoe along the (constant) parameter line rebuilds refl at the
-- target and wraps it BACKWARD in an fcoe whose index line is `coe z 1 (_.A) a` — constant only
-- up to regularity, so it stays — and the outer fcoe moves the right endpoint along the path,
-- its index line `coe i 1 (_.A) (p @ i)` likewise not judgmentally `p @ i`. Neither fcoe can
-- step (indexed-families.md, "Why fcoe along a judgmentally constant index line cannot
-- reduce"); this file was a reject fixture (NotYetSupported) until coe at indexed sorts landed.

data Id (A : Type 0) (a : A) : A → Type 0 where
  refl : Id A a a

pathToId : (A : Type 0) (a b : A) → Path A a b → Id A a b
pathToId = λ A a b p. coe 0 1 (i. Id A a (p @ i)) refl

-- (The eliminator consuming this fcoe-headed value at an index-dependent motive — Id→Path of
-- Path→Id — is fixtures/accept/indexed-families/ElimOnFcoe.core.antt; the round trips proper are
-- fixtures/accept/indexed-families/PathIdRoundTrips.core.antt.)
