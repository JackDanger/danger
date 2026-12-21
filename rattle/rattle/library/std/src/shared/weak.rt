// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Pointers to shared slices and text that don't keep them alive.

use super::{ArcSlice, ArcStr, RcSlice, RcStr};
use crate::boxed::{BoxSlice, BoxStr};
use crate::fmt::{self, Debug, Formatter};
use crate::rc::{self, Rc};
use crate::sync::{self, Arc};

macro_rules! weak_form {
    ($Weak:ident $Strong:ident $Pointer:ident $(, $T:ident)?) => {
        impl$(<$T>)? $Strong$(<$T>)? {
            pub fn downgrade(this: &Self) -> $Weak$(<$T>)? {
                $Weak($Pointer::downgrade(&this.0))
            }

            pub fn weak_count(this: &Self) -> usize {
                $Pointer::weak_count(&this.0)
            }
        }

        impl$(<$T>)? $Weak$(<$T>)? {
            pub fn strong_count(&self) -> usize {
                self.0.strong_count()
            }

            /// It is 0 once the last owner has gone.
            pub fn weak_count(&self) -> usize {
                self.0.weak_count()
            }

            pub fn ptr_eq(&self, other: &Self) -> bool {
                self.0.ptr_eq(&other.0)
            }
        }

        impl$(<$T>)? Clone for $Weak$(<$T>)? {
            fn clone(&self) -> Self {
                $Weak(self.0.clone())
            }
        }

        impl$(<$T>)? Debug for $Weak$(<$T>)? {
            fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
                Debug::fmt(&self.0, f)
            }
        }
    };
}

#[derive(Drop)]
pub struct ArcWeakSlice<T>(sync::Weak<BoxSlice<T>>);

#[derive(Drop)]
pub struct RcWeakSlice<T>(rc::Weak<BoxSlice<T>>);

#[derive(Drop)]
pub struct ArcWeakStr(sync::Weak<BoxStr>);

#[derive(Drop)]
pub struct RcWeakStr(rc::Weak<BoxStr>);

weak_form!(ArcWeakSlice ArcSlice Arc, T);
weak_form!(RcWeakSlice RcSlice Rc, T);
weak_form!(ArcWeakStr ArcStr Arc);
weak_form!(RcWeakStr RcStr Rc);

// ---- A new owner, unless the last has gone. An `Arc`'s may have to retry.

impl<T> ArcWeakSlice<T> {
    #[partial]
    #[never_panics]
    pub fn upgrade(&self) -> Option<ArcSlice<T>> {
        Some(ArcSlice(self.0.upgrade()?))
    }
}

impl<T> RcWeakSlice<T> {
    pub fn upgrade(&self) -> Option<RcSlice<T>> {
        Some(RcSlice(self.0.upgrade()?))
    }
}

impl ArcWeakStr {
    #[partial]
    #[never_panics]
    pub fn upgrade(&self) -> Option<ArcStr> {
        Some(ArcStr(self.0.upgrade()?))
    }
}

impl RcWeakStr {
    pub fn upgrade(&self) -> Option<RcStr> {
        Some(RcStr(self.0.upgrade()?))
    }
}
