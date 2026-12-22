// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Computes one constant whose types have been checked.

use super::demands::{self, Task};
use super::statics::{is_inert, needs_value, static_of};
use crate::error::Failure;
use crate::evaluate::Loaded;
use crate::scope::Scope;
use crate::scratch::Scratch;
use base::ItemId;
use elaborate::Elaborated;
use lower::Lowered;
use types::{Items, Tested};

#[derive(Drop)]
pub struct Computed {
    pub(crate) value: Option<Lowered>,
    /// Unless computing failed. It changes them only if they hide a type.
    pub(crate) bodies: Option<Box<Elaborated>>,
    /// Whether it can't run before the real types are known, and has no static for its batch to compute.
    pub(crate) is_put_off: bool,
}

/// Lowers a constant with its value as the last static. If each use can run its body instead, this may
/// give no value: when the body can't fail, or needs a real type or a codegen interface that this step lacks.
pub fn compute_constant(
    scope: &Scope,
    scratch: &mut Scratch,
    tested: &mut Tested<'_>,
    loaded: &mut Loaded,
    id: ItemId,
    elaborated: Elaborated,
) -> Result<Computed, Failure> {
    if is_inert(scope.definitions.items(), &elaborated) {
        return Ok(Computed {
            value: None,
            bodies: Some(Box::new(elaborated)),
            is_put_off: false,
        });
    }
    run_constant(scope, scratch, tested, loaded, id, elaborated)
}

/// Whether each use of the constant runs its body.
pub fn is_built(items: &Items, elaborated: &Elaborated) -> bool {
    static_of(items, elaborated, false).is_none()
}

/// As [`compute_constant`], even if the body can't fail.
pub fn run_constant(
    scope: &Scope,
    scratch: &mut Scratch,
    tested: &mut Tested<'_>,
    loaded: &mut Loaded,
    id: ItemId,
    elaborated: Elaborated,
) -> Result<Computed, Failure> {
    let items = scope.definitions.items();
    let can_leave = scope.computing.can_leave(id) && !needs_value(items, &elaborated);
    let has_no_static = is_built(items, &elaborated);
    let task = Task::Constant(id, Box::new(elaborated));
    let mut out = demands::run(scope, scratch, tested, loaded, task);
    let (value, bodies, is_put_off) = match out.failures.pop() {
        None => {
            let mut bodies = out.valued.take();
            if let Some(it) = &mut bodies {
                it.set_checked_borrows(true);
            }
            (Some(out.into_lowered()), bodies, false)
        }
        Some(failure) if failure.needs_real_type() => (None, None, has_no_static),
        Some(failure) if failure.is_undeclared() && can_leave => (None, None, false),
        Some(failure) => return Err(failure),
    };
    Ok(Computed {
        value,
        bodies,
        is_put_off,
    })
}
