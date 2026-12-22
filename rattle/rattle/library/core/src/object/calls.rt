// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A reference to a `dyn Fn` is a closure too.

use crate::marker::Unconditional;

macro_rules! calls {
    ($($marker:ident)*) => {
        impl<'a, 'b, A, R> Fn<A> for &'a (dyn Fn<A, Output = R> + Unconditional + Drop $(+ $marker)* + 'b) {
            type Output = R;

            #[partial]
            fn call(&self, arguments: A) -> R {
                (*self).call(arguments)
            }
        }

        impl<'a, 'b, A, R> FnMut<A> for &'a mut (dyn FnMut<A, Output = R> + Unconditional + Drop $(+ $marker)* + 'b) {
            type Output = R;

            #[partial]
            fn call_mut(&mut self, arguments: A) -> R {
                (*self).call_mut(arguments)
            }
        }
    };
}

calls!();
calls!(Send);
calls!(Sync);
calls!(Send Sync);
