// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

//! A growable array. A contract sees it as the list of its elements.

use core::marker::Owns;
use core::ptr::{self, NonNull};
use std::alloc::{allocate, deallocate};

pub struct Vec<T> {
    buffer: NonNull<T>,
    capacity: usize,
    len: usize,
}

unsafe impl<T> Owns for Vec<T> {
    ghost Value = { List T };
    ghost decode = { specs.decode_list T-decode };
    ghost agrees = { true };
    ghost definition = { specs.definition Self-mir T-name };
}

unsafe impl<T: Send> Send for Vec<T> {}

impl<T> Vec<T> {
    #[total]
    pub fn new() -> Vec<T>
        ensures { result ≡ [] }
    {
        Vec { buffer: allocate(0), capacity: 0, len: 0 }
    }

    #[total]
    pub fn len(&self) -> usize
        ensures { result ≡ length self.now }
    {
        self.len
    }

    #[total]
    pub fn push(&mut self, value: T)
        ensures { self.new ≡ self.old ++ [ value ] }
    {
        if self.len == self.capacity {
            let capacity = 2 * self.len + 1;
            let buffer = allocate::<T>(capacity);
            unsafe { ptr::copy_nonoverlapping(self.buffer.as_ptr(), buffer.as_ptr(), self.len) };
            unsafe { deallocate(self.buffer, self.capacity) };
            self.buffer = buffer;
            self.capacity = capacity;
        }
        unsafe { ptr::write(self.buffer.as_ptr().add(self.len), value) };
        self.len += 1;
    }

    #[total]
    pub fn pop(&mut self) -> Option<T>
        ensures if_empty { result ≡ None → (self.old ≡ []) × (self.new ≡ []) }
        ensures otherwise_last { (last : T) → result ≡ Some last → self.old ≡ self.new ++ [ last ] }
    {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        Some(unsafe { ptr::read(self.buffer.as_ptr().add(self.len)) })
    }

    #[total]
    pub fn at(&self, index: usize) -> &T
        requires { index < length self.now }
        ensures { specs.IsAt self.now index result.now }
    {
        unsafe { &*self.buffer.as_ptr().add(index) }
    }

    /// The vector gets back whatever the caller leaves behind the reference.
    #[total]
    pub fn at_mut(&mut self, index: usize) -> &mut T
        requires { index < length self.old }
        ensures is_element { specs.IsAt self.old index result.old }
        ensures writes_back { self.new ≡ specs.set self.old index result.new }
    {
        unsafe { &mut *self.buffer.as_ptr().add(index) }
    }
}

/// It terminates if cloning each element does.
impl<T: Clone> Clone for Vec<T> {
    ghost is_clone = { specs.AreClones T-Clone.is_clone };

    fn clone(&self) -> Vec<T>
        total_if { specs.All self.now λ x. T-Clone.clone-total_if this-call (record { now = x }) }
        panics_only_if { specs.Any self.now λ x. T-Clone.clone-allows this-call (record { now = x }) panic }
    {
        let len = self.len;
        let buffer = allocate::<T>(len);

        let mut index = 0;
        while index != len {
            let element = T::clone(self.at(index));
            unsafe { ptr::write(buffer.as_ptr().add(index), element) };
            index += 1;
        }
        Vec { buffer, capacity: len, len }
    }
}

/// It terminates if dropping each element does.
impl<T: Drop> Drop for Vec<T> {
    ghost dropped = { λ elements. specs.All elements T-Drop.dropped };

    fn drop(&mut self)
        total_if { specs.All self (T-Drop.drop-total_if this-call) }
        panics_only_if { specs.Any self (λ value. T-Drop.drop-allows this-call value panic) }
    {
        let Vec { buffer, capacity, len } = *self;

        let mut index = 0;
        while index != len {
            unsafe { ptr::drop_in_place(buffer.as_ptr().add(index)) };
            index += 1;
        }
        unsafe { deallocate(buffer, capacity) };
    }
}
