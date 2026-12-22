// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How many operands each intrinsic reads.

use super::{Context, rvalues};
use mir::{Intrinsic, Local, Operand};

pub(super) fn closed(
    context: &Context<'_>,
    local: Local,
    intrinsic: &Intrinsic<'_>,
    count: usize,
) -> bool {
    match intrinsic {
        Intrinsic::Transmute(..) | Intrinsic::Repeat(_) | Intrinsic::BlackBox(_) => count == 1,
        Intrinsic::FunnelShl | Intrinsic::FunnelShr => count == 3,
        Intrinsic::Select(_) => count >= 3,
        Intrinsic::Wide(..) => {
            count >= 2 && rvalues::has_fields(context, Operand::Copy(local), 0, 2)
        }

        Intrinsic::Addr
        | Intrinsic::ExposeProvenance
        | Intrinsic::WithExposedProvenance
        | Intrinsic::Wake => count >= 1,
        Intrinsic::WithAddr
        | Intrinsic::Offset
        | Intrinsic::Distance
        | Intrinsic::Wait
        | Intrinsic::Fetch(..) => count >= 2,
        Intrinsic::SystemCall(call) => std::str::from_utf8(call.name()).is_ok(),
        _ => true,
    }
}

pub(super) fn open(intrinsic: &Intrinsic<'_>, count: usize) -> bool {
    match intrinsic {
        Intrinsic::Select(_) => count >= 3,
        _ => count >= 1,
    }
}
