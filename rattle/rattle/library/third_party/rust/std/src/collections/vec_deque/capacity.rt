// Modified by Anthropic, 2026-12-14

//! Moving a queue to a buffer of another size.

use super::{VecDeque, ring};
use crate::alloc::{AllocError, out_of_memory};
use crate::slot::Slots;
use core::mem;

impl<T> VecDeque<T> {
    #[inline]
    pub fn capacity(&self) -> usize
        ensures { length self.now ≤ result }
    {
        self.slots.capacity()
    }

    pub fn reserve(&mut self, additional: usize)
        ensures { self.new ≡ self.old }
    {
        make_room(&mut self.slots, &mut self.head, self.len, additional);
    }

    pub fn reserve_exact(&mut self, additional: usize)
        ensures { self.new ≡ self.old }
    {
        if self.try_reserve_exact(additional).is_err() {
            out_of_memory();
        }
    }

    pub fn try_reserve(&mut self, additional: usize) -> Result<(), AllocError>
        ensures { self.new ≡ self.old }
    {
        let (len, capacity) = (self.len(), self.capacity());
        if additional <= capacity - len {
            return Ok(());
        }
        let needed = len.checked_add(additional).ok_or(AllocError)?;
        self.set_capacity(next_capacity(capacity, needed, mem::size_of::<T>()))
    }

    pub fn try_reserve_exact(&mut self, additional: usize) -> Result<(), AllocError>
        ensures { self.new ≡ self.old }
    {
        let len = self.len();
        if additional <= self.capacity() - len {
            return Ok(());
        }
        self.set_capacity(len.checked_add(additional).ok_or(AllocError)?)
    }

    /// Keeps its capacity if the allocator refuses a smaller buffer.
    pub fn shrink_to(&mut self, capacity: usize)
        ensures { self.new ≡ self.old }
    {
        let len = self.len();
        let capacity = if capacity < len { len } else { capacity };
        if capacity < self.capacity() {
            let _ = self.set_capacity(capacity);
        }
    }

    pub fn shrink_to_fit(&mut self)
        ensures { self.new ≡ self.old }
    {
        self.shrink_to(0);
    }

    fn set_capacity(&mut self, capacity: usize) -> Result<(), AllocError>
        requires { length self.old ≤ capacity }
        ensures { self.new ≡ self.old }
    {
        let fresh = Slots::try_with_capacity(capacity)?;
        move_to(fresh, &mut self.slots, self.head, self.len);
        self.head = 0;
        Ok(())
    }
}

/// It takes a queue's fields, since a contract that sees the whole doesn't see its capacity.
#[inline]
pub(super) fn make_room<T>(slots: &mut Slots<T>, head: &mut usize, len: usize, additional: usize)
    requires fits { specs.ring.Fits slots.old head.old len }
    requires full { specs.ring.AreFull slots.old head.old 0 len }
    ensures fits { specs.ring.Fits slots.new head.new (len + additional) }
    ensures full { specs.ring.AreFull slots.new head.new 0 len }
    ensures same { specs.ring.elements slots.new head.new len ≡ specs.ring.elements slots.old head.old len }
{
    if additional > slots.capacity() - len {
        *slots = grown(mem::replace(slots, Slots::new()), *head, len, additional);
        *head = 0;
    }
}

/// It takes no reference, so that a queue can stay in registers.
#[inline(never)]
fn grown<T>(mut slots: Slots<T>, head: usize, len: usize, additional: usize) -> Slots<T>
    requires fits { specs.ring.Fits slots head len }
    requires full { specs.ring.AreFull slots head 0 len }
    ensures capacity { len + additional ≤ length result }
    ensures full { specs.ring.AreFull result 0 0 len }
    ensures same { specs.ring.elements result 0 len ≡ specs.ring.elements slots head len }
{
    let Some(needed) = len.checked_add(additional) else { out_of_memory() };
    let fresh = Slots::with_capacity(next_capacity(slots.capacity(), needed, mem::size_of::<T>()));
    move_to(fresh, &mut slots, head, len);
    slots
}

fn move_to<T>(mut fresh: Slots<T>, slots: &mut Slots<T>, head: usize, len: usize)
    requires fits { len ≤ length fresh × specs.ring.Fits slots.old head len }
    requires full { specs.ring.AreFull slots.old head 0 len }
    ensures capacity { length slots.new ≡ length fresh }
    ensures full { specs.ring.AreFull slots.new 0 0 len }
    ensures same { specs.ring.elements slots.new 0 len ≡ specs.ring.elements slots.old head len }
{
    ring::move_in(fresh.as_mut_slice(), 0, 0, slots.as_mut_slice(), head, len);
    *slots = fresh;
}

/// It at least doubles, and starts as a vector of elements of this size does.
fn next_capacity(capacity: usize, needed: usize, size: usize) -> usize
    ensures { needed ≤ result }
{
    let least = if size == 1 {
        8
    } else if size <= 1024 {
        4
    } else {
        1
    };
    needed.max(capacity.saturating_add(capacity)).max(least)
}
