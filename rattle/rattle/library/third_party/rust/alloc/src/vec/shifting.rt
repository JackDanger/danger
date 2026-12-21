// Modified by Anthropic, 2026-12-14

//! Moving many elements at once.

use super::buffer::make_room;
use super::{Header, Vec, slot};
use core::alloc::Allocator;
use core::{ptr, slice};
use crate::intrinsics;

impl<T, A: Allocator> Vec<T, A> {
    #[inline]
    pub(super) fn insert_at(&mut self, index: usize, value: T)
        requires { index ≤ length self.old }
        ensures { self.new ≡ take index self.old ++ value ∷ drop index self.old }
    {
        let header = self as *mut Vec<T, A> as *mut Header<T>;
        unsafe {
            make_room(header, &raw mut self.alloc, 1);
            let len = (*header).len;
            let place = slot((*header).buffer, index);
            ptr::copy(place, slot((*header).buffer, index + 1), len - index);
            intrinsics::store(place, value);
            (*header).len = len + 1;
        }
    }

    #[inline]
    pub(super) fn remove_at(&mut self, index: usize) -> T
        requires { index < length self.old }
        ensures value { specs.vec.HasAt self.old index result }
        ensures rest { self.new ≡ take index self.old ++ drop (index + 1) self.old }
        total_if { ⊤ }
        panics_only_if { ⊥ }
        spec defaults { record { ends = λ _. tt; panics = λ cause. absurd cause } }
    {
        let header = self as *mut Vec<T, A> as *mut Header<T>;
        unsafe {
            let len = (*header).len - 1;
            let place = slot((*header).buffer, index);
            let value = intrinsics::load(place);
            ptr::copy(slot((*header).buffer, index + 1), place, len - index);
            (*header).len = len;
            value
        }
    }

    pub(super) fn move_tail_to(&mut self, start: usize, target: &mut Vec<T, A>)
        requires { start ≤ length self.old }
        ensures keeps { self.new ≡ take start self.old }
        ensures gives { target.new ≡ target.old ++ drop start self.old }
    {
        let from = self as *mut Vec<T, A> as *mut Header<T>;
        let to = target as *mut Vec<T, A> as *mut Header<T>;
        unsafe {
            let count = (*from).len - start;
            make_room(to, &raw mut target.alloc, count);
            let len = (*to).len;
            ptr::copy_nonoverlapping(slot((*from).buffer, start), slot((*to).buffer, len), count);
            (*from).len = start;
            (*to).len = len + count;
        }
    }

    #[inline]
    pub(super) fn copy_in(&mut self, values: &[T], count: usize)
    where
        T: Copy,
        requires { count ≡ length values.now }
        ensures { self.new ≡ self.old ++ values.now }
    {
        let header = self as *mut Vec<T, A> as *mut Header<T>;
        unsafe {
            make_room(header, &raw mut self.alloc, count);
            let len = (*header).len;
            let place = slot((*header).buffer, len);
            slice::copy_to_raw(values, place);
            (*header).len = len + count;
        }
    }
}
