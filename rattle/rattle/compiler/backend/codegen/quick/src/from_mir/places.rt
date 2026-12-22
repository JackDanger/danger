// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Places, and where their parts are.

ghost { from Rattle.flat.specs.Internal.Existing use AddressExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Locals use GoesOn, HoldsExisting };
ghost { from Rattle.flat.specs.Internal.Mir use FindsOffset, ReadsPlace };
ghost { from Rattle.layout.specs.Internal.Functions use IsCurrent };
ghost { from Rattle.mir.specs.Meaning use place_of };
ghost { from RattleLemmas.Options use IfSome };

use crate::data::parts::stride;
use crate::fold::{Address, address};
use crate::from_mir::Reader;
use layout::ShapeId;
use mir::{Place, Projection};

pub fn place<level l>(r: &mut Reader<'_, '_>, place: Place<'_>) -> (Address, Option<ShapeId>)
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning { ReadsPlace r.old r.new (place_of place) result.0 result.1 }
    ensures current { IfSome result.1 (IsCurrent r.new.layouts.now) }
    ensures exists { GoesOn r.old r.new × AddressExists r.new.l.b result.0 }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let Place {
        pointer,
        ty,
        projections,
    } = place;
    let (pointer, layouts) = (r.word(pointer), r.layouts);
    let (mut address, mut known) = (address::address(&r.l.b, pointer), layouts.shape(ty));
    r.l.is_supported &= known.is_some();

    for projection in projections {
        let Some(shape) = known else {
            r.l.decline();
            return (address, None);
        };
        match projection {
            Projection::Field(variant, index) => {
                let bytes = offset(r, shape, variant, index as u64);
                address = address::advance(&mut r.l.b, address, bytes);
                known = layouts.field(shape, variant, index as u64);
            }
            Projection::Element(index) => {
                let index = r.word(index);
                let size = stride(&mut r.l, layouts, shape);
                address = address::index(&mut r.l.b, address, index, size);
                known = layouts.element(shape);
            }
            Projection::Further(count) => {
                let count = r.word(count);
                let size = layouts.layout(shape).size();
                address = address::index(&mut r.l.b, address, count, size);
            }
            Projection::Unaligned => {}
        }
    }
    (address, known)
}

#[inline(always)]
pub fn offset(r: &mut Reader<'_, '_>, shape: ShapeId, variant: u32, index: u64) -> u64
    requires exist { HoldsExisting r.old }
    requires current { IsCurrent r.old.layouts.now shape }
    ensures meaning { FindsOffset r.old r.new shape variant index result }
    ensures exists { GoesOn r.old r.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let Some(own) = r.layouts.find_shape(shape) else {
        r.l.decline();
        return 0;
    };
    let found = own.offset(variant, index);
    r.l.is_supported &= found.is_some();
    found.unwrap_or(0)
}
