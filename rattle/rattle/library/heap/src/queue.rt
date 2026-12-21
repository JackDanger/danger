// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A doubly linked list of pages or of segments, which both start with a link.

use core::operations;

pub struct Link {
    pub previous: *mut Link,
    pub next: *mut Link,
}

pub unsafe fn push(first: *mut *mut Link, link: *mut Link)
    ghost members: { List specs.Pointer }
    requires* { specs.queue first members }
    requires* { specs.unlinked link }
    ensures* { specs.queue first (link ∷ members) }
{
    unsafe {
        let next = *first;
        (*link).previous = 0 as *mut Link;
        (*link).next = next;
        if operations::addr(next) != 0 {
            (*next).previous = link;
        }
        *first = link;
    }
}

pub unsafe fn remove(first: *mut *mut Link, link: *mut Link)
    ghost front: { List specs.Pointer }
    ghost back: { List specs.Pointer }
    requires* { specs.queue first (front ++ link ∷ back) }
    ensures* { specs.queue first (front ++ back) }
    ensures* { specs.unlinked link }
{
    unsafe {
        let previous = (*link).previous;
        let next = (*link).next;
        if operations::addr(previous) == 0 {
            *first = next;
        } else {
            (*previous).next = next;
        }
        if operations::addr(next) != 0 {
            (*next).previous = previous;
        }
    }
}

pub unsafe fn is_alone(link: *mut Link) -> bool
    ghost first: { specs.Pointer }
    ghost front: { List specs.Pointer }
    ghost back: { List specs.Pointer }
    requires* { specs.queue first (front ++ link ∷ back) }
    ensures* { specs.queue first (front ++ link ∷ back) }
{
    unsafe { operations::addr((*link).previous) == 0 && operations::addr((*link).next) == 0 }
}
