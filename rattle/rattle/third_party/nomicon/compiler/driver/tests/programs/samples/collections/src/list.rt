// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

use core::mem::replace;
use core::ptr::{self, NonNull};
use core::slice;
use std::alloc::{allocate, deallocate};

pub struct List<T> {
    buffer: NonNull<T>,
    capacity: usize,
    len: usize,
}

impl<T> List<T> {
    pub fn new() -> List<T> {
        List { buffer: allocate(0), capacity: 0, len: 0 }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn push(&mut self, value: T) {
        if self.len == self.capacity {
            self.grow();
        }
        unsafe { ptr::write(self.buffer.as_ptr().add(self.len), value) };
        self.len += 1;
    }

    fn grow(&mut self) {
        let capacity = 2 * self.capacity + 4;
        let buffer = allocate::<T>(capacity);
        unsafe { ptr::copy_nonoverlapping(self.buffer.as_ptr(), buffer.as_ptr(), self.len) };
        unsafe { deallocate(self.buffer, self.capacity) };
        self.buffer = buffer;
        self.capacity = capacity;
    }

    pub fn pop(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        Some(unsafe { ptr::read(self.buffer.as_ptr().add(self.len)) })
    }

    pub fn at(&self, index: usize) -> &T {
        if index >= self.len {
            abort();
        }
        unsafe { &*self.buffer.as_ptr().add(index) }
    }

    pub fn at_mut(&mut self, index: usize) -> &mut T {
        if index >= self.len {
            abort();
        }
        unsafe { &mut *self.buffer.as_ptr().add(index) }
    }

    pub fn last(&self) -> Option<&T> {
        if self.len == 0 { None } else { Some(self.at(self.len - 1)) }
    }

    pub fn swap(&mut self, first: usize, second: usize) {
        if first >= self.len || second >= self.len {
            abort();
        }
        let start = self.buffer.as_ptr();
        unsafe {
            let kept = ptr::read(start.add(first));
            let other = replace(&mut *start.add(second), kept);
            ptr::write(start.add(first), other);
        }
    }

    pub fn as_slice(&self) -> &[T] {
        unsafe { slice::from_raw_parts(self.buffer.as_ptr(), self.len) }
    }

    pub fn each<F: FnMut(&T) + Drop>(&self, mut visit: F) {
        let mut index = 0;
        while index < self.len {
            visit(self.at(index));
            index += 1;
        }
    }

    pub fn fold<A, F: Fn(A, &T) -> A + Drop>(&self, start: A, step: F) -> A {
        let mut result = start;
        let mut index = 0;
        while index < self.len {
            result = step(result, self.at(index));
            index += 1;
        }
        result
    }
}

impl<T: Copy> List<T> {
    pub fn filled(value: T, count: usize) -> List<T> {
        let mut list = List::new();
        while list.len() < count {
            list.push(value);
        }
        list
    }

    pub fn get(&self, index: usize) -> T {
        *self.at(index)
    }

    pub fn set(&mut self, index: usize, value: T) {
        *self.at_mut(index) = value;
    }
}

impl<T: Clone> Clone for List<T> {
    fn clone(&self) -> List<T> {
        let mut copy = List::new();
        let mut index = 0;
        while index < self.len {
            copy.push(T::clone(self.at(index)));
            index += 1;
        }
        copy
    }
}

impl<T: Drop> Drop for List<T> {
    fn drop(&mut self) {
        let List { buffer, capacity, len } = *self;
        let mut index = 0;
        while index < len {
            unsafe { ptr::drop_in_place(buffer.as_ptr().add(index)) };
            index += 1;
        }
        unsafe { deallocate(buffer, capacity) };
    }
}
