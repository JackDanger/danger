// Modified by Anthropic, 2026-12-14

//! Heapsort, for when the pivots keep falling badly. The parent of index `i` is `(i - 1) / 2`.

use super::Order;
use crate::mem;
use crate::slot::{Slot, with_slots};

pub(super) fn heap_sort<T, O: Order<T>>(items: &mut [T], order: &mut O)
    requires serves { specs.sorting.Serves O-Order.serving order.old items.old }
    ensures {
        specs.sorting.Under O-Order.goes_by order λ cmp.
          specs.sorting.Arranges specs.sorting.always_less cmp items.old items.new
    }
    ensures stays { specs.sorting.Stays O-Order.serving order }
{
    let mut place = items.len() / 2;
    while place > 0 {
        place -= 1;
        sift_down(items, place, order);
    }
    take_roots(items, order);
}

pub fn sort_heap<T, O: Order<T> + Drop>(items: &mut [T], mut order: O)
    requires serves { specs.sorting.Serves O-Order.serving order items.old }
    ensures {
        (cmp : T → T → specs.cmp.Ordering)
        → specs.cmp.IsTotalOrder cmp × O-Order.goes_by order cmp
        → specs.sorting.IsHeapFrom cmp items.old 0
        → specs.sort.Permutes items × specs.cmp.IsSorted cmp items.new
    }
{
    take_roots(items, &mut order);
}

fn take_roots<T, O: Order<T>>(items: &mut [T], order: &mut O)
    requires serves { specs.sorting.Serves O-Order.serving order.old items.old }
    ensures {
        specs.sorting.Under O-Order.goes_by order λ cmp.
          specs.sorting.IsHeapFrom cmp items.old 0
          → specs.sorting.Arranges specs.sorting.always_less cmp items.old items.new
    }
    ensures stays { specs.sorting.Stays O-Order.serving order }
{
    let mut heap = items;
    while heap.len() > 1 {
        let count = heap.len() - 1;
        let (rest, last) = heap.split_at_mut(count);
        mem::swap(&mut rest[0], &mut last[0]);
        sift_down(rest, 0, order);
        heap = rest;
    }
}

/// Moves an item down until neither of its children is greater.
pub fn sift_down<T, O: Order<T>>(items: &mut [T], place: usize, order: &mut O)
    requires { place < length items.old }
    requires serves { specs.sorting.Serves O-Order.serving order.old items.old }
    ensures { specs.sorting.Under O-Order.goes_by order (specs.sorting.Sifts items.old items.new place) }
    ensures stays { specs.sorting.Stays O-Order.serving order }
{
    let work = move |slots: &mut [Slot<T>]|
        requires full { specs.sorting.IsFilled slots.old }
        requires fits { place < length slots.old }
        requires serves { specs.sorting.Serves O-Order.serving order.old (specs.slot.contents slots.old) }
        ensures full { specs.sorting.IsFilled slots.new }
        ensures sifts {
            specs.sorting.Under O-Order.goes_by order
              (specs.sorting.Sifts (specs.slot.contents slots.old) (specs.slot.contents slots.new) place)
        }
        ensures stays { specs.sorting.Stays O-Order.serving order }
    {
        let order = order;
        let parents = slots.len() / 2;
        let mut hole = place;
        let item = slots[hole].take();
        while hole < parents {
            let child = greater_child(slots, 2 * hole + 1, order);
            if !order.is_less(&item, slots[child].get()) {
                break;
            }
            let greater = slots[child].take();
            slots[hole].put(greater);
            hole = child;
        }
        slots[hole].put(item);
    };
    with_slots(items, work);
}

/// Of two equal children, this is the right one.
#[inline]
pub fn greater_child<T, O: Order<T>>(slots: &[Slot<T>], left: usize, order: &mut O) -> usize
    requires fits { left < length slots.now }
    requires full { (i : ℕ) → left ≤ i → specs.slot.get_elem? slots.now i ≡ Some None → ⊥ }
    requires serves { specs.sorting.ServesFrom O-Order.serving order.old slots.now left }
    ensures fits { left ≤ result × result ≤ left + 1 × result < length slots.now }
    ensures greater { specs.sorting.Under O-Order.goes_by order (specs.sorting.IsGreaterChild slots.now left result) }
    ensures stays { specs.sorting.Stays O-Order.serving order }
{
    let (len, right) = (slots.len(), left + 1);
    if right == len {
        return left;
    }
    right - order.is_less(slots[right].get(), slots[left].get()) as usize
}
