// Modified by Anthropic, 2026-12-14

//! `alloc`'s vector, with impls for this crate's types and traits.

mod reusing;

pub use ::alloc::vec::*;
pub use reusing::{ExtendZeroed, from_zero};

use crate::alloc::Allocator;
use crate::fmt::{self, Debug, Formatter};
use crate::string::String;

impl From<String> for Vec<u8> {
    ghost from_gives = { λ text bytes. bytes ≡ text };

    fn from(text: String) -> Vec<u8> {
        text.into_bytes()
    }
}

#[macro_export]
macro_rules! vec {
    () => { $crate::vec::Vec::new() };
    // Only its value shows whether a literal is a zero.
    ($value:literal; $len:expr) => { $crate::vec::from_zero($value, $len) };
    ($value:expr; $len:expr) => { $crate::vec::from_elem($value, $len) };
    ($($element:expr),+ $(,)?) => { $crate::vec::from_array([$($element),+]) };
}

impl<T: Debug> Debug for Drain<'_, T> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Drain").field(&self.as_slice()).finish()
    }
}

impl<T: Debug, A: Allocator> Debug for IntoIter<T, A> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_tuple("IntoIter").field(&self.as_slice()).finish()
    }
}
