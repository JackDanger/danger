// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! No operation reads the top bits of lanes of two bytes, but a pack keeps them.

ghost { from Rattle.flat.specs.Internal.Data use SameLists };
ghost { from Rattle.flat.specs.Internal.Existing use ValueExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Holding use IsBacked, StaysListedWith };
ghost { from Rattle.flat.specs.Internal.Operating.Long use TakesSigns };

use crate::data::Lowerer;
use crate::lanes;
use crate::lanes::{filled, on_lanes};
use flat_ir::*;

pub fn signs<level l>(l: &mut Lowerer, width: u8, mask: Value) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b mask }
    ensures meaning { TakesSigns l.old l.new width mask result }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if width != 2 {
        return lanes::signs(l, width, mask);
    }
    let zero = filled(l, 0);
    let bytes = on_lanes(l, LANE_PACK_WORDS_SIGNED, 2, mask, zero);
    lanes::signs(l, 1, bytes)
}
