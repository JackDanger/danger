// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait's bound names the trait itself, and a type that two of its supertraits have.

trait Left {
    type Element;
}

trait Right {
    type Element;
}

trait Below: Right {}

trait Also: Left {}

trait Both: Left + Right {
    type Twin: Both<Element = u8>;
}

trait Deeper: Left + Below {
    type Twin: Deeper<Element = u8>;
}

/// Both routes lead to one trait.
trait Diamond: Left + Also {
    type Twin: Diamond<Element = u8>;
}

fn main() {}
