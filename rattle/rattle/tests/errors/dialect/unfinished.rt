// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Only the dialect may leave out `finish`. A macro's impl goes by the module that calls it.

use core::future::Future;
use core::task::{Context, Poll};

mod ported {
    #![dialect(Rust)]

    macro_rules! always_ready {
        ($name:ty) => {
            impl core::future::Future for $name {
                type Output = ();

                fn poll(&pin mut self, _: &mut core::task::Context<'_>) -> core::task::Poll<()> {
                    core::task::Poll::Ready(())
                }
            }
        };
    }

    pub(crate) use always_ready;
}

#[derive(Drop)]
struct Written;

impl Future for Written {
    type Output = ();

    fn poll(&pin mut self, _: &mut Context<'_>) -> Poll<()> {
        Poll::Ready(())
    }
}

#[derive(Drop)]
struct ByMacro;

ported::always_ready!(ByMacro);
