// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::list::List;

pub trait Order {
    fn is_before(&self, other: &Self) -> bool;
}

impl Order for u64 {
    fn is_before(&self, other: &u64) -> bool {
        *self < *other
    }
}

impl Order for i64 {
    fn is_before(&self, other: &i64) -> bool {
        *self < *other
    }
}

/// A stable merge sort.
pub fn sort_by<T: Copy>(list: &mut List<T>, is_before: fn(&T, &T) -> bool) {
    let len = list.len();
    let mut width = 1;
    while width < len {
        let mut merged = List::new();
        let mut start = 0;
        while start < len {
            let middle = least(start + width, len);
            let end = least(start + 2 * width, len);
            merge(list, start, middle, end, &mut merged, is_before);
            start = end;
        }
        *list = merged;
        width *= 2;
    }
}

fn least(first: usize, second: usize) -> usize {
    if first < second { first } else { second }
}

fn merge<T: Copy>(
    from: &List<T>,
    start: usize,
    middle: usize,
    end: usize,
    to: &mut List<T>,
    is_before: fn(&T, &T) -> bool,
) {
    let (mut left, mut right) = (start, middle);
    while left < middle || right < end {
        let takes_right = left == middle || (right < end && is_before(from.at(right), from.at(left)));
        if takes_right {
            to.push(from.get(right));
            right += 1;
        } else {
            to.push(from.get(left));
            left += 1;
        }
    }
}

/// Insertion into a sorted front, for items that can't be copied.
pub fn sort<T: Order>(list: &mut List<T>) {
    let mut done = 1;
    while done < list.len() {
        let mut index = done;
        while index > 0 && list.at(index).is_before(list.at(index - 1)) {
            list.swap(index, index - 1);
            index -= 1;
        }
        done += 1;
    }
}
