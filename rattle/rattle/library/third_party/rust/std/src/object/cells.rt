// Modified by Anthropic, 2026-12-14

//! Formatting a cell of a `dyn`, the pointers to one, and its guards.

use core::cell::{CellRefDyn, CellRefMutDyn, RefCell, RefRefCell};
use crate::fmt::{self, Absent, Debug, Display, DynDebug, DynDisplay, Formatter};
use crate::sync::{Mutex, MutexGuardDyn, RefMutex, RefRwLock, RwLock, RwLockReadGuardDyn, RwLockWriteGuardDyn};

macro_rules! show_guards {
    ($($guard:ident),*) => {$(
        impl<D: DynDebug> Debug for $guard<'_, D> {
            #[partial]
            fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
                D::fmt(core::ops::DerefUnsized::deref(self), f)
            }
        }

        impl<D: DynDisplay> Display for $guard<'_, D> {
            #[partial]
            fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
                D::fmt(core::ops::DerefUnsized::deref(self), f)
            }

            #[partial]
            fn fmt_to<W: fmt::Write>(&self, f: &mut Formatter<'_, W>) -> fmt::Result {
                Display::fmt_to(&core::ops::DerefUnsized::deref(self), f)
            }
        }
    )*};
}

macro_rules! show_pointers {
    ($($cell:ident),*) => {$(
        impl<D: DynDebug, O> Debug for crate::sync::ArcTail<D, $cell<D>, O> {
            #[partial]
            fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
                Debug::fmt(&core::ops::DerefUnsized::deref(self), f)
            }
        }

        impl<D: DynDebug, O> Debug for crate::rc::RcTail<D, $cell<D>, O> {
            #[partial]
            fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
                Debug::fmt(&core::ops::DerefUnsized::deref(self), f)
            }
        }
    )*};
}

pub(crate) use {show_guards, show_pointers};

show_guards!(CellRefDyn, CellRefMutDyn, MutexGuardDyn, RwLockReadGuardDyn, RwLockWriteGuardDyn);
show_pointers!(Mutex, RefCell, RwLock);

impl<D: DynDebug> Debug for RefRefCell<'_, D> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self.try_borrow() {
            Ok(value) => f.debug_struct("RefCell").field("value", &value).finish(),
            Err(_) => f.debug_struct("RefCell").field("value", &Absent("<borrowed>")).finish(),
        }
    }
}

/// It leaves the value out, as a `Mutex` does.
impl<D> Debug for RefMutex<'_, D> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("Mutex { .. }")
    }
}

impl<D: DynDebug> Debug for RefRwLock<'_, D> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let mut fields = f.debug_struct("RwLock");
        match self.try_read() {
            Ok(value) => fields.field("data", &value),
            Err(_) => fields.field("data", &Absent("<locked>")),
        };
        fields.finish_non_exhaustive()
    }
}
