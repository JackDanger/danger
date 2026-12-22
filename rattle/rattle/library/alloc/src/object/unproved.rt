// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Taking the value out of a `Box` of a `dyn`. This isn't proved, and `core`'s `Any` can't name a box.

use core::any::Any;
use core::ptr::NonNull;

use super::BoxDyn;
use crate::boxed::Box;

/// The value's address and its table, which are what `free` takes.
#[inline]
pub unsafe fn into_parts<D>(boxed: BoxDyn<D>) -> (NonNull<u8>, NonNull<()>) {
    let parts = (boxed.data, boxed.table);
    crate::intrinsics::forget(boxed);
    parts
}

macro_rules! downcast {
    ($($bound:ident)*) => {
        impl<'b> Box<dyn Any $(+ $bound)* + 'b> {
            #[inline]
            pub fn downcast<T: Any>(self) -> Result<Box<T>, Self> {
                if !self.is::<T>() {
                    return Err(self);
                }
                let data = self.data;
                crate::intrinsics::forget(self);
                Ok(unsafe { Box::from_raw(data.as_ptr().cast()) })
            }
        }
    };
}

downcast!();
downcast!(Send);
downcast!(Send Sync);
downcast!(Drop);
downcast!(Drop Send);
downcast!(Drop Send Sync);
