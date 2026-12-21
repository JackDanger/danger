-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A record named like the directory its module lives in (see Dir.User).
module Dir.Decl where

open import Base
import Dir.Inner

record Dir : Set where
  constructor mkDir
  field
    size : ℕ

-- its own 'pick', so that the user below must write Dir.Inner's qualified
pick : Dir → ℕ
pick d = Dir.size d

-- the file that DECLARES 'Dir' writes a name of Dir.Inner qualified (its own 'pick' is nearer)
twice : ℕ
twice = Dir.Inner.pick (suc (suc zero))

twice-is : twice ≡ suc (suc zero)
twice-is = refl
