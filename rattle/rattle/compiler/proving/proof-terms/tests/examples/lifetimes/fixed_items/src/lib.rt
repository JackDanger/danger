// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A method's own bound that has no variable at one impl, or under one bound.

trait Size {
    fn size(&self) -> u8;
}

impl Size for u8 {
    fn size(&self) -> u8 {
        1
    }
}

trait Source {
    type Item;

    fn next(&self) -> Self::Item;

    fn measure(&self) -> u8
    where
        Self::Item: Size + Drop,
    {
        self.next().size()
    }
}

struct Zeros;

impl Source for Zeros {
    type Item = u8;

    fn next(&self) -> u8 {
        0
    }
}

struct Ones;

impl Source for Ones {
    type Item = u8;

    fn next(&self) -> u8 {
        1
    }

    fn measure(&self) -> u8
    where
        Self::Item: Size + Drop,
    {
        let size_of = |item: u8| item.size();
        size_of(self.next())
    }
}

fn of_any<S: Source>(source: &S) -> S::Item {
    source.next()
}

fn of_bytes<S: Source<Item = u8>>(source: &S) -> u8 {
    of_any(source) ^ source.measure()
}

fn of_both(zeros: &Zeros, ones: &Ones) -> u8 {
    of_any(zeros) ^ of_bytes(zeros) ^ of_any(ones) ^ of_bytes(ones)
}
