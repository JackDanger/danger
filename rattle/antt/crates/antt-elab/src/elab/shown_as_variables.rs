// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The declared type of a head, for what is shown.

use super::seen::Seen;
use antt_terms::syntax::{LevelArgs, Tm, TmId};

/// The declared type of `head`, a definition or a type former, and its level arguments.
pub(crate) fn declared_type(seen: Seen<'_>, head: TmId) -> Option<(TmId, LevelArgs)> {
    let ts = seen.terms();
    let (ty, levels) = match ts.get(head) {
        Tm::Def(d, levels) => (seen.def_read(d)?.ty, levels),
        Tm::RecordTy(r, levels) => (seen.record_read(r)?.formation_ty, levels),
        Tm::DataTy(s, levels) => {
            let sort = seen.data_read(s.data)?.sorts.get(s.sort as usize)?;
            (sort.formation_ty, levels)
        }
        _ => return None,
    };
    // (a sealed constant's type stands under its seal)
    match ts.get(ty) {
        Tm::SubTy(base, ..) => Some((base, levels)),
        _ => Some((ty, levels)),
    }
}
