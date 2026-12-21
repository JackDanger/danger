-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Records for InnerOpen: a box, and a record over the two parameters that InnerOpen's module
-- Packed has before its record argument.
module Boxes where

record Box (X : Set) : Set where
  constructor box
  field get : X

record Pack (A : Set) (a : Box (Box A → A)) : Set where
  constructor pack
  field item : A

-- a record over a parameter whose type is the type parameter itself
record Tag (A : Set) (x : A) : Set where
  constructor tag
  field lab : A

-- a record that opens its field's own record publicly inside itself: Cell's module has a 'get'
-- of its own, a copy of Box's, whose record argument Agda names r
record Cell (A : Set) (x : A) : Set where
  constructor cell
  field inner : Box A
  open Box inner public
