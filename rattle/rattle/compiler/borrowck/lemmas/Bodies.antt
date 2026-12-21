-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- What the test of kinds found of a bound that a body has to meet.

from Rattle.known.specs.Witnesses use IsBound
from Rattle.types.specs.Checks.Kinds use IsBoundWithout, World
from Rattle.types.specs.Layout.Storage use Table
from Rattle.types.types use item-Generics as Generics, table-Ty as Ty

pub wanted_is_bound : (world : World) (table : Table) (generics : Generics) (ty : Ty)
    → IsBoundWithout world table generics 0 ty
    → IsBound world table generics 0 ty
unfolding IsBound
wanted_is_bound _ _ _ _ is = is
