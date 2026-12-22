// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An array of one value with fields, which is written once and then copied.

ghost { from Rattle.mir.specs.Constants use constant_of };
ghost { from Rattle.x64_backend.specs.Rows use AreWritten, repeated };
ghost { use Rattle.x64_backend.specs.Statics as spec };
ghost { from Rattle.x64_refinement.specs.Internal.Layouts use shapes_of };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk };

use crate::refusal::Refusal;
use crate::statics::tables::Tables;
use crate::statics::writing::is_row;
use crate::statics::{aggregate_shape, shape_of, size_of, written};
use layout::Layouts;
use mir::Constant;
use object::RopeBuilder;

/// Gives `None` for any other constant, and if the value has a pointer or a long run of zeros.
pub(super) fn row_in(
    layouts: &Layouts<'_>,
    tables: &Tables,
    constant: &Constant<'_>,
    size: u64,
) -> Result<Option<RopeBuilder>, Refusal>
    ensures {
        IfOk result λ it. IfSome it λ bytes.
          (length bytes ≡ size)
          × AreWritten
              (shapes_of layouts.now)
              (spec.holder_of tables.now)
              (constant_of constant.now)
              bytes []
    }
{
    let Constant::Repeat(ty, count, repeated) = constant else {
        return Ok(None);
    };
    let element = repeated.get();
    let (Constant::Aggregate(own, ..) | Constant::Repeat(own, ..)) = &element else {
        return Ok(None);
    };

    let shape = aggregate_shape(*ty, layouts)?;
    let stride = size_of(shape_of(*own, layouts)?, layouts)?;
    if count.checked_mul(stride) != Some(size) || !is_row(layouts, shape, stride, *count) {
        return Ok(None);
    }

    let (bytes, pointers) = written(layouts, tables, &element, stride)?;
    if !pointers.is_empty() || bytes.is_all_zeros() {
        return Ok(None);
    }
    let bytes = bytes.finish();
    if bytes.has_holes() {
        return Ok(None);
    }
    Ok(Some(copies_of(&bytes.to_vec(), *count)))
}

fn copies_of(bytes: &[u8], count: u64) -> RopeBuilder
    requires { count * length bytes.now < 2 ^ 64 }
    ensures { result ≡ repeated count bytes.now }
{
    let mut out = RopeBuilder::with_capacity(count as usize * bytes.len());
    for _ in 0..count {
        push_all(&mut out, bytes);
    }
    out
}

#[inline]
fn push_all(out: &mut RopeBuilder, bytes: &[u8])
    requires { length out.old + length bytes.now < 2 ^ 64 }
    ensures { out.new ≡ out.old ++ bytes.now }
{
    for &byte in bytes {
        out.push(byte);
    }
}
