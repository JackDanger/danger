// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

fn ends(items: &[u8; 3]) -> (u8, u8)
    requires { items.now ≡ [ 1, 2, 3 ] }
    ensures { result ≡ (1, 3) }
{
    let items: &[u8] = items;
    (*items.first().unwrap(), *items.last().unwrap())
}

fn has_ends(items: &[u8]) -> bool
    ensures { result ≡ true ↔ 0 < length items.now }
{
    match (items.first(), items.last()) {
        (Some(_), Some(_)) => true,
        _ => false,
    }
}

fn middle<T>(items: &[T]) -> Option<(&T, &[T], &T)>
    ensures { specs.Surrounds items.now result }
{
    let Some((first, rest)) = items.split_first() else { return None };
    let Some((last, inside)) = rest.split_last() else { return None };
    Some((first, inside, last))
}

fn front_or_all<T>(items: &[T], count: usize) -> &[T]
    ensures { result.now ≡ take count items.now }
{
    match items.split_at_checked(count) {
        Some((front, _)) => front,
        None => items,
    }
}

fn rest_or_none<T>(items: &[T], count: usize) -> &[T]
    ensures { result.now ≡ drop count items.now }
{
    match items.split_at_checked(count) {
        Some((_, rest)) => rest,
        None => &items[..0],
    }
}

fn clear_first(items: &mut [u8])
    ensures { items.new ≡ specs.set items.old 0 0 }
{
    if let Some(first) = items.first_mut() {
        *first = 0;
    }
}

fn clear_last(items: &mut [u8])
    ensures { items.new ≡ specs.set items.old (length items.old - 1) 0 }
{
    if let Some(last) = items.last_mut() {
        *last = 0;
    }
}

fn clear_at(items: &mut [u8], index: usize)
    ensures { items.new ≡ specs.set items.old index 0 }
{
    if let Some(item) = items.get_mut(index) {
        *item = 0;
    }
}

/// No range fits, so each look-up leaves the slice as it was.
fn look_past<T>(items: &mut [T], index: usize)
    requires { length items.old < index }
    ensures { items.new ≡ items.old }
{
    let None = items.get_mut(0..index) else { abort() };
    let None = items.get_mut(index..) else { abort() };
    let None = items.get_mut(..index) else { abort() };
    let None = items.get_mut(..=index) else { abort() };
    let None = items.get_mut(0..=index) else { abort() };
}

fn through<T>(items: &[T], last: usize) -> &[T]
    requires { last < length items.now }
    ensures { result.now ≡ take (last + 1) items.now }
{
    &items[0..=last]
}
