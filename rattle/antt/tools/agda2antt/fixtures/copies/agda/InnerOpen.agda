-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Inner modules that open, publicly, the fields of one parameter (the LAST, but for Twin): inside
-- each, a field is the record's field at that parameter, and Agda keeps it a projection whose
-- clause leaves out the parameters before it.
module InnerOpen (A : Set) where

open import Boxes

-- a is itself a box, of functions from b's type to b's field's type
module Inner (a : Box (Box A → A)) (b : Box A) where
  open Box b public

  got : A
  got = get

-- the parameter before the record argument is hidden, and the record's type determines it
module Sized {X : Set} (b : Box X) where
  open Box b public

-- c's type is Pack at exactly the parameters before c, so Agda treats 'same' like a field too
module Packed (a : Box (Box A → A)) (c : Pack A a) where
  open Pack c public

  same : A
  same = item

-- the parameter before the record argument has the type parameter A as its type: in a copy at
-- A := ℕ its type is a named type, in the original a variable
module Tagged (x : A) (t : Tag A x) where
  open Tag t public

  twin : A
  twin = lab

-- the record argument c has another name than the r of Cell's own 'get'
module Celled {x : A} (c : Cell A x) where
  open Cell c public

-- two parameters of the record's own type, the opened one first (Twin) or last (TwinL): under
-- UseInnerOpen's Re, Twin's copies name Twin's own 'get' and 'inner' as originals, TwinL's Cell's
module Twin {x : A} (c c′ : Cell A x) where
  open Cell c public

module TwinL {x : A} (c′ c : Cell A x) where
  open Cell c public
