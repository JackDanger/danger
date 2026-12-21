// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A header meets a binding, though it keeps no witness of it.

trait Source {
    type Item;
}

struct Bytes;

impl Source for Bytes {
    type Item = u8;
}

struct Words;

impl Source for Words {
    type Item = u16;
}

struct Text<S>(S);

impl<S: Source<Item = u8>> Source for Text<S> {
    type Item = char;
}

type Byte<S: Source<Item = u8>> = S::Item;

fn met<S: Source<Item = u8>>(_a: <Text<Bytes> as Source>::Item, _b: <Text<S> as Source>::Item) {}

fn by_own_bound<I: IntoIterator<Item = u8>>(_a: Next<I::IntoIter>) {}

type Next<I: Iterator<Item = u8>> = I::Item;

fn other_type(_a: <Text<Words> as Source>::Item) {}

fn unknown_type<S: Source>(_a: <Text<S> as Source>::Item) {}

fn through_alias(_a: Byte<Words>) {}
