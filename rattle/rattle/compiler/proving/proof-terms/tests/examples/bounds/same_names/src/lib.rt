// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bounds and captures whose variables would have one name.

mod base {
    pub trait Shape {
        ghost size: { Self → ℕ } = { λ _. 1 };

        fn corners(&self) -> u8;
    }

    impl Shape for u8 {
        fn corners(&self) -> u8 {
            *self
        }
    }
}

pub trait Shape: base::Shape {
    ghost size: { Self → ℕ };

    fn measure(&self) -> u8
        ensures { result ≡ size self.now };
}

impl Shape for u8 {
    ghost size = { λ _. 2 };

    fn measure(&self) -> u8 {
        2
    }
}

/// `T-Shape` is the bound that is written, and its supertrait is `T-Shape-2`.
pub fn take<T: Shape>(it: &T) -> u8
    ensures { result ≡ T-Shape.size it.now }
{
    base::Shape::corners(it);
    it.measure()
}

pub fn take_byte() -> u8 {
    take(&1u8)
}

pub trait Item {
    type Item: Copy;

    fn item(&self) -> Self::Item;
}

pub fn item_of<T: Item>(it: &T) -> T::Item {
    it.item()
}

pub fn pass<Key>(key: Key) -> Key {
    let Key = key;
    (|| Key)()
}
