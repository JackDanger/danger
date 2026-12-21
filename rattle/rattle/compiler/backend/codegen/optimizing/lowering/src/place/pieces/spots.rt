// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a local can have the spot that the plan wants for it.

ghost { from Rattle.layout.specs.Internal.Functions use IsCurrent };
ghost { from Rattle.to_mid.specs.Internal.Calls use direct_at };
ghost { from Rattle.to_mid.specs.Internal.Locals use IsInside, may_share };
ghost { from Rattle.to_mid.specs.Internal.Places.Leaves use size_of };
ghost { from Rattle.x64_refinement.specs.Convention use by_address, padded };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use super::{Zone, fits, home_class};
use crate::call::parameters;
use crate::shared::spots::home_in;
use crate::value::{Source, Value};
use ids::Class;
use layout::{Kind, Layouts, ShapeId};
use mid::{Addr, Base, Index, Reg};
use o3_homes::Spot;

/// A parameter shares only the place of its argument.
pub(super) fn spot_for(spot: Spot, local: usize, zone: Zone) -> Spot
    ensures { may_share result ≡ true → zone.parameters ≤ local }
{
    match spot {
        Spot::Shared(_) | Spot::Result(_) if local < zone.parameters => Spot::Own,
        _ => spot,
    }
}

/// Its register points to its value, if it has one.
pub(super) fn needs_no_place(
    layouts: &Layouts<'_>,
    shape: ShapeId,
    spot: Spot,
    zone: Zone,
    own: Reg,
) -> bool
    requires { IsCurrent layouts.now shape }
    ensures {
        IsTrue result
        → (zone.parameters ≤ own.id) × (zone.lends ≡ true) × (16 < size_of layouts.now shape)
    }
{
    matches!(spot, Spot::Lent | Spot::Relay)
        && zone.lends
        && own.id as usize >= zone.parameters
        && layouts.layout(shape).size() > 16
        && matches!(home_class(layouts, shape), Class::Int)
}

/// Whether the code reads this parameter where its argument is.
pub(super) fn stays(layouts: &Layouts<'_>, shape: ShapeId, spot: Spot, zone: Zone, own: Reg) -> bool
    requires { IsCurrent layouts.now shape }
    ensures {
        IsTrue result
        → (own.id < zone.parameters)
          × (16 < size_of layouts.now shape)
          × (direct_at layouts.now shape ≡ by_address)
    }
{
    matches!(spot, Spot::Parameter)
        && (own.id as usize) < zone.parameters
        && layouts.layout(shape).size() > 16
        && !matches!(layouts.kind(shape), Kind::Scalar(_))
}

/// The home of a local that lies in the place of a parameter that stays.
pub(super) fn inside(spot: Spot, size: u64, zone: Zone, own: Reg, homes: &[Value]) -> Option<Value>
    ensures {
        IfSome result λ home.
          (inside : IsInside homes.now zone own.id home)
          × ((home.start ≡ 0) × (home.size ≡ size))
          × ((16 < size) × (inside.offset + padded size < 2 ^ 31))
    }
{
    let Spot::Inside(id, offset) = spot else {
        return None;
    };
    let whole = home_in(homes, id)?;
    if id as usize >= zone.parameters || (own.id as usize) < zone.parameters {
        return None;
    }
    if !parameters::stays(whole, id) || whole.size >= i32::MAX as u32 - 7 {
        return None;
    }
    if !fits(offset, size, (whole.size + 7) / 8 * 8) {
        return None;
    }
    let address = Addr {
        base: Base::Reg { reg: Reg { id } },
        index: Index::None,
        disp: offset as i32,
    };
    Some(Value::new(Source::Memory(address), size as u32))
}
