-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A directory 'Dir' and a record called 'Dir'.
-- antt reads the first part of a qualified name 'Dir.Inner.pick' as the
-- nearer 'Dir' where a file declares or imports something of that spelling, and refuses an
-- import of 'Dir.Inner' beside an unqualified 'Dir' ("'Dir' already names something here … so
-- 'Dir.Inner.…' would be read two ways; choose another alias"); a VARIABLE called 'Dir' hides
-- the modules in its scope in the same way. Every module whose name begins with such a part is imported under
-- an alias, 'import Dir.Inner as Dir⋅Inner using (…)', and written 'Dir⋅Inner.pick' where it
-- is written qualified.
module Dir.User where

open import Base
open import Dir.Decl
import Dir.Inner
import Nest.Leaf
open import Own.Decl
import Own.Other

d : Dir
d = mkDir (suc (suc zero))

-- both 'pick's: Dir.Decl's bare, Dir.Inner's qualified
both : ℕ
both = Dir.Inner.pick (pick d)

both-is : both ≡ suc (suc zero)
both-is = refl

uses-one : ℕ
uses-one = Dir.Inner.one

uses-one-is : uses-one ≡ suc zero
uses-one-is = refl

-- a variable named like the directory, and a qualified name under it
under : (Dir : ℕ) → ℕ
under Dir = Dir.Inner.pick Dir

under-is : under (suc zero) ≡ suc zero
under-is = refl

-- a variable named like a directory that NO definition is named like: the rule for variables
-- alone
under₂ : (Nest : ℕ) → ℕ
under₂ Nest = Nest.Leaf.pick Nest

under₂-is : under₂ zero ≡ suc zero
under₂-is = refl

-- (so that Dir.Decl's 'twice', where the DECLARING file writes a qualified name, is in this
-- root's closure)
twice-again : twice ≡ suc (suc zero)
twice-again = twice-is

-- a record 'Own' in directory 'Own' with no variable of that name: the module that declares it
-- keeps its name ('import Own.Decl using (Own, …)': antt takes a module named like something it
-- declares itself), the other module of the directory gets the alias
own-both : ℕ
own-both = Own.Other.get (get (mkOwn zero))

own-both-is : own-both ≡ suc zero
own-both-is = refl
