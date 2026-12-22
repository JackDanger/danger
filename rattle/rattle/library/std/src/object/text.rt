// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Formatting through a pointer to a `dyn`.

use core::any::Any;
use crate::fmt::{Debug, Display, DynDebug, DynDisplay, DynWrite, Formatter, Result, Write};
use crate::boxed::Box;
use crate::rc::{Rc, RcDyn};
use crate::string::String;
use crate::sync::{Arc, ArcDyn};
use super::{BoxDyn, MutDyn, RefDyn};

macro_rules! show_through {
    ($name:ident, $twin:ident $(, $generic:ident)?) => {
        impl<D: $twin> $name for RefDyn<'_, D> {
            #[partial]
            fn fmt(&self, f: &mut Formatter<'_>) -> Result {
                D::fmt(*self, f)
            }

            $(
                #[partial]
                fn $generic<W: Write>(&self, f: &mut Formatter<'_, W>) -> Result {
                    f.call_fmt(self)
                }
            )?
        }

        impl<D: $twin> $name for MutDyn<'_, D> {
            #[partial]
            fn fmt(&self, f: &mut Formatter<'_>) -> Result {
                D::fmt(*self, f)
            }

            $(
                #[partial]
                fn $generic<W: Write>(&self, f: &mut Formatter<'_, W>) -> Result {
                    f.call_fmt(self)
                }
            )?
        }

        impl<D: $twin> $name for ArcDyn<D> {
            #[partial]
            fn fmt(&self, f: &mut Formatter<'_>) -> Result {
                D::fmt(self.as_ref(), f)
            }

            $(
                #[partial]
                fn $generic<W: Write>(&self, f: &mut Formatter<'_, W>) -> Result {
                    f.call_fmt(self)
                }
            )?
        }

        impl<D: $twin> $name for RcDyn<D> {
            #[partial]
            fn fmt(&self, f: &mut Formatter<'_>) -> Result {
                D::fmt(self.as_ref(), f)
            }

            $(
                #[partial]
                fn $generic<W: Write>(&self, f: &mut Formatter<'_, W>) -> Result {
                    f.call_fmt(self)
                }
            )?
        }

        impl<D: $twin> $name for BoxDyn<D> {
            #[partial]
            fn fmt(&self, f: &mut Formatter<'_>) -> Result {
                D::fmt(self.as_ref(), f)
            }

            $(
                #[partial]
                fn $generic<W: Write>(&self, f: &mut Formatter<'_, W>) -> Result {
                    f.call_fmt(self)
                }
            )?
        }
    };
}

show_through!(Debug, DynDebug);
show_through!(Display, DynDisplay, fmt_to);

macro_rules! any_is_opaque {
    ($($pointer:ty),*) => {$(
        impl Debug for $pointer {
            #[partial]
            fn fmt(&self, f: &mut Formatter<'_>) -> Result {
                f.write_str("Any { .. }")
            }
        }
    )*};
}

macro_rules! pointers_to_any {
    ($($bound:ident)*) => {
        any_is_opaque!(
            &(dyn Any $(+ $bound)* + '_),
            &mut (dyn Any $(+ $bound)* + '_),
            Box<dyn Any $(+ $bound)* + '_>,
            Rc<dyn Any $(+ $bound)* + '_>,
            Arc<dyn Any $(+ $bound)* + '_>
        );
    };
}

pointers_to_any!();
pointers_to_any!(Send);
pointers_to_any!(Send Sync);
pointers_to_any!(Drop);
pointers_to_any!(Drop Send);
pointers_to_any!(Drop Send Sync);

/// A box doesn't have this trait, whatever it holds.
impl<D: DynWrite> Write for MutDyn<'_, D> {
    #[partial]
    fn write_str(&mut self, text: &str) -> Result {
        D::write_str(*self, text)
    }

    #[partial]
    fn write_char(&mut self, character: char) -> Result {
        D::write_char(*self, character)
    }

    fn string_for_fmt(&mut self) -> Option<&mut String> {
        None
    }

    fn joins_pieces(&self) -> bool {
        false
    }
}
