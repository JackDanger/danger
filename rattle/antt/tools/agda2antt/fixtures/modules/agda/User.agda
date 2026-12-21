-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Another file, which names all of these.
module User where

open import Base
import Above
import Below
import Namesakes
import OnlyRecord
import Other
import Woven

grow : Above.Scale.Size → Above.Scale.Size
grow Above.Scale.small = Above.Scale.large
grow Above.Scale.large = Above.Scale.large

two-modules : plus Above.Scale.one Other.Scale.step ≡ plus two (plus three three)
two-modules = refl

open-purse : Other.Purse → ℕ
open-purse Other.P = Below.Purse.P

type-and-module : plus two (open-purse Other.P) ≡ Above.Scale.weight (grow Above.Scale.small)
type-and-module = refl

passed-on : Below.Purse.worth (Below.flip Below.penny) ≡ plus Below.unit (Below.Pair.sum (Below.pair zero one))
passed-on = refl

boxed : OnlyRecord.Box.thrice (OnlyRecord.box one) ≡ Woven.First.c
boxed = refl

namesakes : plus Namesakes.T Namesakes.T.x ≡ Namesakes.u
namesakes = refl

dashes : plus Woven.Second.b Above.Few.a ≡ Above.Above.own
dashes = refl
