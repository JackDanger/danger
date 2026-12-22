-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
-- A module of this development's own that is called like the library's directory (the library
-- has no file Cubical.agda, and Agda accepts this one beside it). Its nested modules give a
-- definition the library's very qualified name, Cubical.Foundations.Equiv.Base.idEquiv.
module Cubical where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Data.Nat.Base

module Foundations where
  module Equiv where
    module Base where
      -- some equivalence of ℕ with itself, which nothing says is the identity
      postulate
        idEquiv : (A : Type) → ℕ ≃ ℕ
