-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module PartOwn where

open import Base
import PartOp

-- a data constructor of THIS module spelled like a name part of an operator used from another
-- module (qualified in the Agda source). antt would read a bare 'and' as the operator's part, so
-- the converter writes the OPERATOR qualified and leaves it out of the import's using list.
data Conn : Set where
  and : Conn
  nor : Conn

evalC : Conn → Bool → Bool → Bool
evalC and a b = PartOp._and_ a b
evalC nor a b = false

r : Bool
r = evalC and true true

r-it : r ≡ true
r-it = refl
