// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Getting an error's own type back. Nothing tells a proof that the hidden type is the only one with its outline.

use core::any::NotGeneric;
use core::object::unproved::address_of_hidden;
use crate::boxed::Box;
use crate::intrinsics;
use super::{Error, Private};

pub trait DowncastRef<'a> {
    fn is<T: Error + NotGeneric + 'static>(self) -> bool;

    fn downcast_ref<T: Error + NotGeneric + 'static>(self) -> Option<&'a T>;
}

pub trait DowncastMut<'a> {
    fn downcast_mut<T: Error + NotGeneric + 'static>(self) -> Option<&'a mut T>;
}

pub trait Downcast {
    fn downcast<T: Error + NotGeneric + 'static>(self) -> Result<Box<T>, Self>;
}

macro_rules! downcasts {
    ($($bound:ident)*) => {
        impl<'a> DowncastRef<'a> for &'a (dyn Error $(+ $bound)* + 'static) {
            #[inline]
            #[partial]
            fn is<T: Error + NotGeneric + 'static>(self) -> bool {
                self.error_outline(Private).is::<T>()
            }

            #[inline]
            #[partial]
            fn downcast_ref<T: Error + NotGeneric + 'static>(self) -> Option<&'a T> {
                if self.is::<T>() { Some(unsafe { &*address_of_hidden(&*self).cast() }) } else { None }
            }
        }

        impl<'a> DowncastMut<'a> for &'a mut (dyn Error $(+ $bound)* + 'static) {
            #[inline]
            #[partial]
            fn downcast_mut<T: Error + NotGeneric + 'static>(self) -> Option<&'a mut T> {
                if self.is::<T>() { Some(unsafe { &mut *address_of_hidden(&*self).cast() }) } else { None }
            }
        }

        impl Downcast for Box<dyn Error $(+ $bound)*> {
            #[inline]
            #[partial]
            fn downcast<T: Error + NotGeneric + 'static>(self) -> Result<Box<T>, Self> {
                if !self.is::<T>() {
                    return Err(self);
                }
                let data = address_of_hidden(&*self);
                intrinsics::forget(self);
                Ok(unsafe { Box::from_raw(data.cast()) })
            }
        }
    };
}

downcasts!();
downcasts!(Drop);
downcasts!(Drop Send);
downcasts!(Drop Send Sync);
