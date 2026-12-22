// Modified by Anthropic, 2026-12-14

use core::marker::{Owns, PhantomData};
use core::ptr::{self, NonNull};
use crate::fmt::{self, Debug, Formatter};
use crate::intrinsics;
use super::adding::{may_retry, owners_in};
use super::counts::{Counts, Observer};
use super::{Arc, ArcInner, WeakDyn};

/// A pointer to an `Arc`'s value that doesn't keep it alive.
#[str_form(crate::sync::ArcWeakStr)]
#[slice_form(crate::sync::ArcWeakSlice)]
#[dyn_form(WeakDyn)]
#[tail_form(super::WeakTail)]
pub struct Weak<T>(NonNull<ArcInner<T>>);

unsafe impl<T> Owns for Weak<T> {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost agrees = { true };
    ghost definition = { specs.arc.weak_definition Self-mir T-name };
}

unsafe impl<T: Send + Sync> Send for Weak<T> {}
unsafe impl<T: Send + Sync> Sync for Weak<T> {}

impl<T> Arc<T> {
    pub fn downgrade(this: &Arc<T>) -> Weak<T> {
        Weak::of(Counts::of_owner(this).observe())
    }

    pub fn strong_count(this: &Arc<T>) -> usize {
        Counts::of_owner(this).owners()
    }

    pub fn weak_count(this: &Arc<T>) -> usize {
        Counts::of_owner(this).observers().saturating_sub(1)
    }

    pub fn as_ptr(this: &Arc<T>) -> *const T {
        Counts::of_owner(this).as_ptr()
    }

    pub fn ptr_eq(this: &Arc<T>, other: &Arc<T>) -> bool
        ensures { result ≡ true → this.now ≡ other.now }
    {
        let left: *const ArcInner<T> = unsafe { intrinsics::retype(this.0) };
        let right: *const ArcInner<T> = unsafe { intrinsics::retype(other.0) };
        unsafe { intrinsics::addr(&raw const (*left).owners) == intrinsics::addr(&raw const (*right).owners) }
    }
}

impl<T> Weak<T> {
    /// One that points to nothing, and allocates nothing. Its address is the last, which leaves null for an `Option`.
    pub const fn new() -> Weak<T> {
        Weak(unsafe { intrinsics::retype(intrinsics::with_addr(0 as *const u8, !0)) })
    }

    fn of(observer: Observer<T>) -> Weak<T> {
        let inner = observer.0;
        intrinsics::forget(observer);
        Weak(inner)
    }

    pub(super) fn into_observer(self) -> Option<Observer<T>> {
        let inner = self.0;
        intrinsics::forget(self);
        if intrinsics::addr::<u8>(unsafe { intrinsics::retype(inner) }) == !0 {
            return None;
        }
        Some(Observer(inner))
    }

    fn counts(&self) -> Option<Counts<'_, T>> {
        let inner = self.0;
        if intrinsics::addr::<u8>(unsafe { intrinsics::retype(inner) }) == !0 {
            return None;
        }
        Some(Counts(inner, PhantomData))
    }

    /// A new owner, unless the last has gone.
    #[partial]
    pub fn upgrade(&self) -> Option<Arc<T>>
        panics_only_if { ⊥ }
    {
        loop {
            if let Some(owner) = self.counts()?.try_own() {
                return Some(owner);
            }
            if !may_retry(self.counts()?.owners()) {
                return None;
            }
        }
    }

    pub fn strong_count(&self) -> usize {
        let Some(counts) = self.counts() else {
            return 0;
        };
        owners_in(counts.owners())
    }

    /// It is 0 once the last owner has gone.
    pub fn weak_count(&self) -> usize {
        let Some(counts) = self.counts() else {
            return 0;
        };
        let observers = counts.observers();
        if self.strong_count() == 0 { 0 } else { observers.saturating_sub(1) }
    }

    pub fn ptr_eq(&self, other: &Weak<T>) -> bool {
        self.address() == other.address()
    }

    /// Where the value is, or was. It is the last address if there never was one.
    pub fn as_ptr(&self) -> *const T {
        match self.counts() {
            Some(counts) => counts.as_ptr(),
            None => ptr::null::<T>().with_addr(!0),
        }
    }

    fn address(&self) -> usize {
        match self.counts() {
            Some(counts) => counts.address(),
            None => !0,
        }
    }
}

impl<T> Clone for Weak<T> {
    ghost exact = { Some λ original _ _. λ _. original };

    fn clone(&self) -> Weak<T> {
        match self.counts() {
            Some(counts) => Weak::of(counts.observe()),
            None => Weak::new(),
        }
    }
}

unsafe impl<#[may_dangle] T> Drop for Weak<T> {
    fn drop(&mut self) {
        let inner = self.0;
        if intrinsics::addr::<u8>(unsafe { intrinsics::retype(inner) }) != !0 {
            Observer(inner).release();
        }
    }
}

impl<T> Default for Weak<T> {
    fn default() -> Weak<T> {
        Weak::new()
    }
}

impl<T> Debug for Weak<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("(Weak)")
    }
}
