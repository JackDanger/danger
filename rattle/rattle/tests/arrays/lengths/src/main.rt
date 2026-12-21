// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Functions, impls and types that have const parameters.

fn len<T, const N: usize>(all: &[T; N]) -> usize
    ensures { result ≡ N }
{
    all.len()
}

fn len_of_either<const M: usize, const N: usize>(one: &[u8; M], other: &[u8; N], is_one: bool) -> usize {
    if is_one { len(one) } else { len(other) }
}

fn pick<T: Copy, const N: usize>(all: [T; N], index: usize) -> T
    requires { index < N }
{
    all[index]
}

fn counter<const N: usize>(all: &[u8; N]) -> usize {
    let count = || len(all);
    count()
}

#[derive(Clone, Copy)]
struct Stack<const N: usize, T> {
    items: [T; N],
    top: usize,
    ghost fits: { top ≤ N },
}

impl<const N: usize, T: Copy> Stack<N, T> {
    fn new(items: [T; N]) -> Self {
        Stack { items, top: 0 }
    }

    fn push(&mut self, item: T) {
        if self.top < len(&self.items) {
            self.items[self.top] = item;
            self.top += 1;
        }
    }

    fn pop(&mut self) -> Option<T> {
        if self.top == 0 {
            return None;
        }
        self.top -= 1;
        Some(self.items[self.top])
    }
}

#[derive(Drop)]
enum Rows<'a, const N: usize> {
    Last(&'a [u8; N]),
    More([&'a u8; N], Box<Rows<'a, N>>),
}

trait Width {
    fn width(&self) -> usize;
}

impl<T, const N: usize> Width for [T; N] {
    fn width(&self) -> usize {
        len(self)
    }
}

impl<const N: usize> Width for Rows<'_, N> {
    fn width(&self) -> usize {
        match self {
            Rows::Last(row) => row.width(),
            Rows::More(row, _) => width_of(row),
        }
    }
}

fn width_of<W: Width>(it: &W) -> usize {
    it.width()
}

fn main() -> u8 {
    let (row, one) = ([1, 2, 3], 1);
    let rows = Rows::More([&one; 3], Box::new(Rows::Last(&row)));
    if width_of(&rows) != 3 || len_of_either(&row, &[0; 5], false) != 5 || counter(&row) != 3 {
        return 0;
    }

    let mut stack = Stack::new([0; 2]);
    stack.push(7);
    stack.push(pick(row, 2));
    stack.push(9);
    stack.pop().unwrap_or(0)
}
