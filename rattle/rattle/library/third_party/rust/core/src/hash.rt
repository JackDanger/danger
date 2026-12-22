// Modified by Anthropic, 2026-12-14

//! Feeding a value to a hash function.

mod build;
pub(crate) mod fold;
mod hasher;
mod sip;

use crate::marker::PhantomData;

pub use build::{BuildHasher, BuildHasherDefault, FoldState, hash_with};
pub use fold::{FoldHasher, hash_one};
pub use hasher::Hasher;
pub use sip::DefaultHasher;

#[lang = "hash"]
pub trait Hash: Eq {
    ghost hash: { Self → specs.hash.State → specs.hash.State };
    ghost respects_eq: {
        (x y : Self) → Self-PartialEq.eq x y ≡ true → (state : specs.hash.State) → hash x state ≡ hash y state
    };
    ghost is_byte: { Bool } = { false };

    fn hash<H: Hasher>(&self, state: &mut H)
        ensures { H-Hasher.state state.new ≡ hash self.now (H-Hasher.state state.old) };

    /// The elements, with no length.
    fn hash_slice<H: Hasher>(items: &[Self], state: &mut H)
        ensures { H-Hasher.state state.new ≡ specs.hash.elements is_byte hash items.now (H-Hasher.state state.old) }
    {
        let len = items.len();
        let mut index = 0;
        while index < len {
            Self::hash(&items[index], state);
            index += 1;
        }
    }
}

impl Hash for u8 {
    ghost hash = { λ x. specs.hash.bytes [ x ] };
    ghost is_byte = { true };

    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u8(*self);
    }

    fn hash_slice<H: Hasher>(items: &[u8], state: &mut H) {
        state.write(items);
    }
}

impl Hash for u16 {
    ghost hash = { specs.hash.unsigned 2 };

    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u16(*self);
    }
}

impl Hash for u32 {
    ghost hash = { specs.hash.unsigned 4 };

    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u32(*self);
    }
}

impl Hash for u64 {
    ghost hash = { specs.hash.unsigned 8 };

    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(*self);
    }
}

impl Hash for u128 {
    ghost hash = { specs.hash.unsigned 16 };

    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u128(*self);
    }
}

impl Hash for usize {
    ghost hash = { specs.hash.unsigned 8 };

    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_usize(*self);
    }
}

impl Hash for i8 {
    ghost hash = { specs.hash.signed 1 };

    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_i8(*self);
    }
}

impl Hash for i16 {
    ghost hash = { specs.hash.signed 2 };

    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_i16(*self);
    }
}

impl Hash for i32 {
    ghost hash = { specs.hash.signed 4 };

    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_i32(*self);
    }
}

impl Hash for i64 {
    ghost hash = { specs.hash.signed 8 };

    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_i64(*self);
    }
}

impl Hash for i128 {
    ghost hash = { specs.hash.signed 16 };

    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_i128(*self);
    }
}

impl Hash for isize {
    ghost hash = { specs.hash.signed 8 };

    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_isize(*self);
    }
}

impl Hash for char {
    ghost hash = { specs.hash.unsigned 4 };

    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u32(*self as u32);
    }
}

impl Hash for bool {
    ghost hash = { λ x. specs.hash.unsigned 1 (cond x 1 0) };

    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u8(*self as u8);
    }
}

impl Hash for () {
    ghost hash = { λ _ state. state };

    fn hash<H: Hasher>(&self, _state: &mut H) {}
}

impl<T> Hash for PhantomData<T> {
    ghost hash = { λ _ state. state };

    fn hash<H: Hasher>(&self, _state: &mut H) {}
}

impl Hash for &str {
    ghost hash = { λ x. specs.hash.text x.now };

    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write(self.as_bytes());
        state.write_u8(0xff);
    }
}

impl<T: Hash> Hash for &T {
    ghost hash = { λ x. T-Hash.hash x.now };

    fn hash<H: Hasher>(&self, state: &mut H) {
        T::hash(*self, state);
    }
}

impl<T: Hash> Hash for &mut T {
    ghost hash = { λ x. T-Hash.hash x.old };

    fn hash<H: Hasher>(&self, state: &mut H) {
        T::hash(&**self, state);
    }
}

/// The length, and then each element.
impl<T: Hash> Hash for &[T] {
    ghost hash = { λ x. specs.hash.slice T-Hash.is_byte T-Hash.hash x.now };

    fn hash<H: Hasher>(&self, state: &mut H) {
        let items = *self;
        state.write_usize(items.len());
        T::hash_slice(items, state);
    }
}
