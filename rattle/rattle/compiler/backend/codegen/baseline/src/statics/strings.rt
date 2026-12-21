// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An array of bytes, which is written with no visit to each one's layout.

ghost { from Rattle.mir.specs.Constants use constant_of };
ghost { use Rattle.x64_backend.specs.Statics as spec };
ghost { from Rattle.x64_refinement.specs.Internal.Layouts use shapes_of };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfOk };

use crate::refusal::Refusal;
use crate::statics::writing::is_row;
use crate::statics::{aggregate_shape, shape_of, size_of};
use layout::Layouts;
use mir::{Constant, IntTy, Ty};
use object::RopeBuilder;

/// Gives `None` for any other constant.
pub(super) fn string_in(
    layouts: &Layouts<'_>,
    constant: &Constant<'_>,
    size: u64,
) -> Result<Option<RopeBuilder>, Refusal>
    ensures {
        IfOk result λ it. IfSome it λ bytes.
          (length bytes ≡ size)
          × spec.AreBytesFor (shapes_of layouts.now) (constant_of constant.now) bytes
    }
{
    let Constant::Aggregate(ty, variant, fields) = constant else {
        return Ok(None);
    };
    let Some(bytes) = fields.as_bytes() else {
        return Ok(None);
    };
    if *variant != 0 {
        return Ok(None);
    }

    let shape = aggregate_shape(*ty, layouts)?;
    let own = shape_of(Ty::Int(IntTy::U8), layouts)?;
    if bytes.len() as u64 != size
        || size_of(own, layouts)? != 1
        || !is_row(layouts, shape, 1, size)
    {
        return Ok(None);
    }
    Ok(Some(rope_of(bytes)))
}

fn rope_of(bytes: &[u8]) -> RopeBuilder
    ensures value { result ≡ bytes.now }
    ensures bytes { All (λ byte. byte < 256) bytes.now }
{
    let mut out = RopeBuilder::with_capacity(bytes.len());
    for &byte in bytes {
        out.push(byte);
    }
    out
}
