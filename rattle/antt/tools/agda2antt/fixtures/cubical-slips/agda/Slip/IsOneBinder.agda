-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
-- A proof of IsOne is irrelevant in Agda and is never written in antt: '.(IsOne φ) → A' is
-- '[ φ ] → A', in a signature and inside a type. Every other irrelevant binder is a hole
-- (fixtures/left-out).
module Slip.IsOneBinder where

open import Cubical.Foundations.Prelude
open import Agda.Builtin.Nat using (zero) renaming (Nat to ℕ)

inASignature : (φ : I) → .(IsOne φ) → ℕ
inASignature φ o = zero

insideAType : (φ : I) → (.(IsOne φ) → ℕ) → ℕ
insideAType φ u = zero
