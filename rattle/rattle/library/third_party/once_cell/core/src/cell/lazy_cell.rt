// Modified by Anthropic, 2026-12-14

use crate::cell::{Cell, OnceCell};
use crate::marker::Unconditional;
use crate::ops::Deref;

/// A value that is made when it is first used.
///
/// A parameter's function pointer may have any contract. So a proved function that reads a `&LazyCell<T>` parameter
/// says `where fn() -> T: Unconditional`.
#[derive(Drop)]
pub struct LazyCell<T, F = fn() -> T> {
    value: OnceCell<T>,
    init: Cell<Option<F>>,
}

impl<T, F: FnOnce() -> T + Unconditional + Drop> LazyCell<T, F> {
    pub const fn new(init: F) -> LazyCell<T, F> {
        LazyCell { value: OnceCell::new(), init: Cell::new(Some(init)) }
    }

    /// It panics if the cell's own `init` uses it.
    #[partial]
    pub fn force(this: &LazyCell<T, F>) -> &T {
        match this.value.get() {
            Some(value) => value,
            None => {
                let init = this.init.replace(None).unwrap();
                this.value.fill(init())
            }
        }
    }
}

impl<T, F: FnOnce() -> T + Unconditional + Drop> Deref for LazyCell<T, F> {
    type Target = T;

    #[partial]
    fn deref(&self) -> &T {
        LazyCell::force(self)
    }
}
