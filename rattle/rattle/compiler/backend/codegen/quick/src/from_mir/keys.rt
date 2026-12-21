// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The keys of an arm.

ghost { from Rattle.flat.specs.Internal.Control use TestsKeys };
ghost { from Rattle.flat.specs.Internal.Existing use LabelExists };
ghost { from Rattle.flat.specs.Internal.Flow use JumpsTo };
ghost { from Rattle.flat.specs.Internal.Holding use DatumExists, IsBacked, StaysListed };

use crate::data::{Datum, Lowerer, parts};
use flat_ir::*;
use mir::List;

/// Goes to `next` unless the number is one of the keys.
pub fn test_keys<level l>(l: &mut Lowerer, tested: Datum, keys: List<'_, u128>, next: Label)
where
    l >= 1,
    logic l
    requires { IsBacked l.old × DatumExists l.old tested × LabelExists l.old.b next }
    ensures meaning { TestsKeys l.old l.new tested keys next }
    ensures exists { StaysListed l.old l.new }
    ensures flows { JumpsTo l.old.b l.new.b next }
{
    let mut left = keys.len();
    let taken = if left > 1 { l.b.label() } else { next };
    if left == 0 {
        l.b.jump(next);
    }
    for key in keys {
        left = left.wrapping_sub(1);
        parts::test_key(l, tested, key, left == 0, taken, next);
    }
    if taken != next {
        l.b.bind(taken);
    }
}
