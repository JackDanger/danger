// Modified by Anthropic, 2026-12-14

//! A cell is made and cloned as its value is.

use crate::cell::{Cell, OnceCell, RefCell, UnsafeCell};

// ---- `UnsafeCell`

impl<T: Default> Default for UnsafeCell<T> {
    ghost is_default = { T-Default.is_default };

    fn default() -> Self {
        UnsafeCell::new(T::default())
    }
}

impl<T> From<T> for UnsafeCell<T> {
    ghost from_gives = { λ value cell. cell ≡ value };

    fn from(value: T) -> Self {
        UnsafeCell::new(value)
    }
}

// ---- `Cell`

impl<T: Default> Default for Cell<T> {
    fn default() -> Self {
        Cell::new(T::default())
    }
}

impl<T> From<T> for Cell<T> {
    fn from(value: T) -> Self {
        Cell::new(value)
    }
}

impl<T: Copy> Clone for Cell<T> {
    ghost is_clone = { specs.clone.Equal };
    ghost exact = { specs.clone.always };

    fn clone(&self) -> Self {
        Cell::new(self.get())
    }
}

// ---- `RefCell`. Reading one panics while it has a writer.

impl<T: Default> Default for RefCell<T> {
    fn default() -> Self {
        RefCell::new(T::default())
    }
}

impl<T> From<T> for RefCell<T> {
    fn from(value: T) -> Self {
        RefCell::new(value)
    }
}

impl<T: Clone> Clone for RefCell<T> {
    ghost is_clone = { specs.clone.Equal };
    ghost exact = { specs.clone.always };

    #[partial]
    fn clone(&self) -> Self {
        RefCell::new(T::clone(&*self.borrow()))
    }
}

// ---- `OnceCell`

impl<T> Default for OnceCell<T> {
    fn default() -> Self {
        OnceCell::new()
    }
}

impl<T> From<T> for OnceCell<T> {
    fn from(value: T) -> Self {
        OnceCell::holding(Some(value))
    }
}

impl<T: Clone> Clone for OnceCell<T> {
    ghost is_clone = { specs.clone.Equal };
    ghost exact = { specs.clone.always };

    fn clone(&self) -> Self {
        match self.get() {
            Some(value) => Self::from(T::clone(value)),
            None => OnceCell::new(),
        }
    }
}
