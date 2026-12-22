// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tags that don't count up take four operations for each variant, at each read.

use crate::builder::Builder;
use crate::data::counting::run_of;
use flat_ir::*;
use layout::Shape;
use limits::{MAX_OPERATIONS_WITH_TAG_CHAINS, SHORT_TAG_CHAIN};

pub fn is_too_long(b: &Builder, shape: &Shape) -> bool {
    let chain = 4 * shape.variant_count() as u64;
    b.position() as u64 + chain > MAX_OPERATIONS_WITH_TAG_CHAINS
        && chain > SHORT_TAG_CHAIN
        && run_of(shape, byte(low(shape.tag().size()))).is_none()
}
