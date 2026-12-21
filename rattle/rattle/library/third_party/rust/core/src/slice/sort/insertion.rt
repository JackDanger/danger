// Modified by Anthropic, 2026-12-14

//! Sorting a few items, and finding those that are in order already.

use super::Order;
use super::pivot::is_less_apart;
use crate::slot::{Slot, with_slots};

pub(super) const MAX_INSERTION_LEN: usize = 20;

pub(super) fn insertion_sort<T, O: Order<T>>(items: &mut [T], order: &mut O)
    requires serves { specs.sorting.Serves O-Order.serving order.old items.old }
    ensures { specs.sorting.Under O-Order.goes_by order λ cmp. specs.sorting.Arranges cmp cmp items.old items.new }
    ensures stays { specs.sorting.Stays O-Order.serving order }
{
    let len = items.len();
    let mut sorted = 1;
    while sorted < len {
        sorted += 1;
        insert_last(items.split_at_mut(sorted).0, order);
    }
}

#[inline]
fn insert_last<T, O: Order<T>>(items: &mut [T], order: &mut O)
    requires { 0 < length items.old }
    requires serves { specs.sorting.Serves O-Order.serving order.old items.old }
    ensures { specs.sorting.Under O-Order.goes_by order (specs.sorting.Inserts items.old items.new) }
    ensures stays { specs.sorting.Stays O-Order.serving order }
{
    let work = move |slots: &mut [Slot<T>]|
        requires full { specs.sorting.IsFilled slots.old }
        requires fits { 0 < length slots.old }
        requires serves { specs.sorting.Serves O-Order.serving order.old (specs.slot.contents slots.old) }
        ensures full { specs.sorting.IsFilled slots.new }
        ensures inserts {
            specs.sorting.Under O-Order.goes_by order
              (specs.sorting.Inserts (specs.slot.contents slots.old) (specs.slot.contents slots.new))
        }
        ensures stays { specs.sorting.Stays O-Order.serving order }
    {
        let order = order;
        let mut hole = slots.len() - 1;
        let item = slots[hole].take();
        while hole > 0 {
            let before = hole - 1;
            if !order.is_less(&item, slots[before].get()) {
                break;
            }
            let greater = slots[before].take();
            slots[hole].put(greater);
            hole = before;
        }
        slots[hole].put(item);
    };
    with_slots(items, work);
}

/// How many items at the start rise or strictly fall. Those that fall are turned around.
pub(super) fn leading_run<T, O: Order<T>>(items: &mut [T], order: &mut O) -> usize
    requires { 2 ≤ length items.old }
    requires serves { specs.sorting.Serves O-Order.serving order.old items.old }
    ensures fits { result ≤ length items.old }
    ensures rises {
        specs.sorting.Under O-Order.goes_by order λ cmp.
          specs.sorting.Reorders cmp items.old items.new × specs.sorting.Rises cmp (take result items.new)
    }
    ensures stays { specs.sorting.Stays O-Order.serving order }
{
    let len = items.len();
    let falls = is_less_apart(order, &items[1], &items[0]);
    let mut end = 2;
    while end < len {
        if order.is_less(&items[end], &items[end - 1]) != falls {
            break;
        }
        end += 1;
    }

    if falls {
        items.split_at_mut(end).0.reverse();
    }
    end
}
