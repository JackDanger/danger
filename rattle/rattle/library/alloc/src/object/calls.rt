// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A boxed `dyn Fn` is a closure too.

use core::marker::Unconditional;
use crate::boxed::Box;

macro_rules! calls {
    ($($marker:ident)*) => {
        impl<'a, A, R> Fn<A> for Box<dyn Fn<A, Output = R> + Unconditional + Drop $(+ $marker)* + 'a> {
            type Output = R;

            #[partial]
            fn call(&self, arguments: A) -> R {
                self.as_ref().call(arguments)
            }
        }

        impl<'a, A, R> FnMut<A> for Box<dyn FnMut<A, Output = R> + Unconditional + Drop $(+ $marker)* + 'a> {
            type Output = R;

            #[partial]
            fn call_mut(&mut self, arguments: A) -> R {
                self.as_mut().call_mut(arguments)
            }
        }

        impl<'a, A, R> FnOnce<A> for Box<dyn FnOnce<A, Output = R> + Unconditional + Drop $(+ $marker)* + 'a> {
            type Output = R;

            #[partial]
            fn call_once(self, arguments: A) -> R {
                self.call_once(arguments)
            }
        }
    };
}

calls!();
calls!(Send);
calls!(Sync);
calls!(Send Sync);
