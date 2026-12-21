// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// The witnesses that a header's types keep have to meet their bindings.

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

struct Reader<S: Source<Item = u8>>(S);

struct Peeked<S: Source>(S);

struct Met(Reader<Bytes>, Peeked<Text<Bytes>>);

struct OtherType(Reader<Words>);

struct UnknownType<S: Source>(Reader<S>);

struct InCondition(Peeked<Text<Words>>);
