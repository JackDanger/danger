// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How a `Box<dyn FnOnce>` is called.

use crate::ops;

/// A `dyn` lists this in place of `ops::FnOnce`, since its caller doesn't know the closure's size.
/// No other crate can name it.
#[lang = "dyn_fn_once"]
pub trait FnOnce<level m, Arguments> {
    type Output;

    ghost pre: { Self → Arguments → Type m } = { λ _ _. Unit {m} };
    ghost post: { Self → Arguments → Self-Output → Type m } = { λ _ _ _. Unit {m} };

    /// It gets the closure's address in the box, which its caller then frees.
    fn call_once(self, arguments: Arguments) -> Self::Output
        requires { pre self arguments }
        ensures { post self arguments result };
}

impl<level m, Arguments, R, F: ops::FnOnce<m, Arguments, Output = R>> FnOnce<m, Arguments> for F {
    type Output = R;

    ghost pre = { F-FnOnce.pre };
    ghost post = { F-FnOnce.post };

    fn call_once(self, arguments: Arguments) -> R
        total_if { F-FnOnce.call_once-total_if this-call self arguments }
        panics_only_if { F-FnOnce.call_once-allows this-call self arguments panic }
    {
        ops::FnOnce::call_once(self, arguments)
    }
}
