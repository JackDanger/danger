// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure may write a captured value of an associated type.

fn twice<F: FnMut() + Unconditional + Drop>(mut f: F) {
    f();
    f();
}

pub fn cleared<A: Iterator>(mut slot: Option<A::Item>)
where
    A::Item: Drop,
{
    twice(|| slot = None);
}

pub fn both_cleared<'a, A: Iterator + 'a>(
    first: &'a mut Option<A::Item>,
    second: &mut Option<A::Item>,
)
where
    A::Item: Drop,
{
    twice(|| {
        *first = None;
        *second = None;
    });
}

pub fn first_two<A: Iterator + Drop>(mut items: A) -> Vec<A::Item>
where
    A::Item: Drop,
{
    let mut taken = Vec::new();
    twice(|| {
        if let Some(item) = items.next() {
            taken.push(item);
        }
    });
    taken
}
