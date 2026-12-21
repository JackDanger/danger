// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A reference to a `dyn` is no `&S`, so it needs its own impls. The dialect's always has `Drop`.

use super::{AsRef, AsSlice, AsStr};

macro_rules! dyn_views {
    ($($marker:ident)?) => {
        impl<T> AsRef<T> for &(dyn AsRef<T> $(+ $marker)? + '_) {
            #[partial]
            fn as_ref(&self) -> &T {
                (*self).as_ref()
            }
        }

        impl AsStr for &(dyn AsStr $(+ $marker)? + '_) {
            #[partial]
            fn as_ref(&self) -> &str {
                (*self).as_ref()
            }
        }

        impl<T> AsSlice<T> for &(dyn AsSlice<T> $(+ $marker)? + '_) {
            #[partial]
            fn as_ref(&self) -> &[T] {
                (*self).as_ref()
            }
        }
    };
}

dyn_views!();
dyn_views!(Drop);
