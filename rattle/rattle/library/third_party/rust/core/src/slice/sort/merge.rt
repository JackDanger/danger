// Modified by Anthropic, 2026-12-14

//! Merging two sorted runs.

use super::Order;
use crate::intrinsics;
use crate::slot::{Slot, move_from, with_slots};

/// The run before `middle` goes to `spare`, and the gap that it leaves moves up as it is filled.
pub(super) fn merge<T, O: Order<T>>(items: &mut [T], middle: usize, spare: &mut [Slot<T>], order: &mut O)
    requires { middle ≤ length items.old × middle ≤ length spare.old }
    requires serves { specs.sorting.Serves O-Order.serving order.old items.old }
    ensures { specs.sorting.Under O-Order.goes_by order (specs.sorting.Merges items.old items.new middle) }
    ensures stays { specs.sorting.Stays O-Order.serving order }
{
    let work = move |slots: &mut [Slot<T>]|
        requires full { specs.sorting.IsFilled slots.old }
        requires fits { middle ≤ length slots.old × middle ≤ length spare.old }
        requires serves { specs.sorting.Serves O-Order.serving order.old (specs.slot.contents slots.old) }
        ensures full { specs.sorting.IsFilled slots.new }
        ensures merges {
            specs.sorting.Under O-Order.goes_by order
              (specs.sorting.Merges (specs.slot.contents slots.old) (specs.slot.contents slots.new) middle)
        }
        ensures stays { specs.sorting.Stays O-Order.serving order }
    {
        let (spare, order) = (spare, order);
        let len = slots.len();
        move_run(slots, 0, spare, 0, middle);

        let (mut left, mut right, mut merged) = (0, middle, 0);
        while (left < middle) & (right < len) {
            let is_right = order.is_less(slots[right].get(), spare[left].get());
            let item = either(is_right, &mut slots[right], &mut spare[left]).take();
            slots[merged].put(item);
            left += !is_right as usize;
            right += is_right as usize;
            merged += 1;
        }

        move_run(spare, left, slots, merged, middle - left);
    };
    with_slots(items, work);
}

/// It picks an address with no branch, whatever the size of what is then moved.
#[inline]
pub(super) fn either<'a, T>(is_first: bool, first: &'a mut T, second: &'a mut T) -> &'a mut T
    ensures picks { result.old ≡ specs.sorting.cond is_first first.old second.old }
    ensures first { first.new ≡ specs.sorting.cond is_first result.new first.old }
    ensures second { second.new ≡ specs.sorting.cond is_first second.old result.new }
{
    intrinsics::select(is_first, first, second)
}

#[inline]
pub(super) fn move_run<T>(source: &mut [Slot<T>], from: usize, target: &mut [Slot<T>], to: usize, count: usize)
    requires { from + count ≤ length source.old × to + count ≤ length target.old }
    ensures gains { specs.slot.Gains source.old target.new from to count }
    ensures source { specs.sorting.ChangesOnly source.old source.new from count }
    ensures target { specs.sorting.ChangesOnly target.old target.new to count }
{
    move_from(target.split_at_mut(to).1.split_at_mut(count).0, source.split_at_mut(from).1.split_at_mut(count).0);
}
