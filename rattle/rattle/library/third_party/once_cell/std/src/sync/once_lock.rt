// Modified by Anthropic, 2026-12-14

use core::marker::Unconditional;
use core::mem;
use core::sync::SetOnce;
use core::sync::atomic::AtomicU32;
use core::sync::atomic::Ordering::{AcqRel, Acquire};
use crate::fmt::{self, Absent, Debug, Formatter};
use super::futex;

const EMPTY: u32 = 0;

/// It is empty, and a thread may be asleep until it isn't.
const AWAITED: u32 = 1;

const FULL: u32 = 2;

/// A value that is written at most once, by any thread. A contract sees nothing of it.
#[derive(Drop)]
pub struct OnceLock<T> {
    /// What a thread that waits for the value sleeps on.
    state: AtomicU32,
    value: SetOnce<T>,
}

impl<T> OnceLock<T> {
    pub const fn new() -> OnceLock<T> {
        OnceLock { state: futex::zero(), value: SetOnce::new() }
    }

    /// The value comes back if there is one already. It waits for a thread that is making one.
    #[partial]
    pub fn set(&self, value: T) -> Result<(), T>
        ensures { (it : T) → result ≡ Err it → it ≡ value }
        panics_only_if { ⊥ }
    {
        let result = self.value.set(value);
        if result.is_ok() {
            self.announce();
        } else {
            self.wait_until_full();
        }
        result
    }

    pub fn get_mut(&mut self) -> Option<&mut T> {
        self.value.get_mut()
    }

    pub fn into_inner(self) -> Option<T> {
        let OnceLock { state: _state, value } = self;
        value.into_inner()
    }

    pub fn take(&mut self) -> Option<T> {
        mem::replace(self, OnceLock::new()).into_inner()
    }

    /// For the thread that has written the value.
    fn announce(&self) {
        if self.state.swap(FULL, AcqRel) == AWAITED {
            futex::wake_all(&self.state);
        }
    }

    #[partial]
    fn wait_until_full(&self)
        panics_only_if { ⊥ }
    {
        while self.state.compare_exchange(EMPTY, AWAITED, AcqRel, Acquire) != Err(FULL) {
            futex::wait(&self.state, AWAITED);
        }
    }
}

impl<T> OnceLock<T> {
    #[inline]
    pub fn get(&self) -> Option<&T> {
        self.value.get()
    }

    /// Only one thread runs its `init`, and the others wait. It deadlocks if `init` fills this itself.
    #[partial]
    #[inline]
    pub fn get_or_init<F: FnOnce() -> T + Unconditional + Drop>(&self, init: F) -> &T
        panics_only_if {
            F-FnOnce.call_once-allows this-call init tt panic ⊎ F-Drop.drop-allows this-call init panic
        }
    {
        match self.get() {
            Some(value) => value,
            None => self.initialize(init),
        }
    }

    #[partial]
    fn initialize<F: FnOnce() -> T + Unconditional + Drop>(&self, init: F) -> &T
        panics_only_if {
            F-FnOnce.call_once-allows this-call init tt panic ⊎ F-Drop.drop-allows this-call init panic
        }
    {
        if self.value.set_with(init).is_ok() {
            self.announce();
        }
        self.wait()
    }

    /// Waits until some thread has written the value.
    #[partial]
    pub fn wait(&self) -> &T
        panics_only_if { ⊥ }
    {
        loop {
            if let Some(value) = self.get() {
                return value;
            }
            self.wait_until_full();
        }
    }
}

impl<T> Default for OnceLock<T> {
    fn default() -> OnceLock<T> {
        OnceLock::new()
    }
}

impl<T: Drop> From<T> for OnceLock<T> {
    #[partial]
    fn from(value: T) -> OnceLock<T>
        panics_only_if { T-Drop.drop-allows this-call value panic }
    {
        let it = OnceLock::new();
        let _ = it.set(value);
        it
    }
}

impl<T: Clone + Drop> Clone for OnceLock<T> {
    #[partial]
    #[never_panics]
    fn clone(&self) -> OnceLock<T> {
        match self.get() {
            Some(value) => OnceLock::from(T::clone(value)),
            None => OnceLock::new(),
        }
    }
}

impl<T: Debug> Debug for OnceLock<T> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self.get() {
            Some(value) => f.debug_tuple("OnceLock").field(value).finish(),
            None => f.debug_tuple("OnceLock").field(&Absent("<uninit>")).finish(),
        }
    }
}
