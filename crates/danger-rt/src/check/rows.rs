//! A state as a row of words, kept packed for the whole search.
//!
//! A model whose state is made only of numbers, flags, arrays, vectors and options of them writes
//! each state as a row of `u64` words ([`Words`]) and reads it back. The explorer keeps every state
//! it admits as the tree of its row (see `tree.rs`), so a state that the search meets again is
//! compared with the one it kept by the roots of their trees, and a state to expand is read back from
//! its tree, where it would otherwise be stepped again from the initial state.
//!
//! Equality stays exact: two states are the same exactly when their rows are, since [`Words`] writes
//! every field, and `take(put(s)) == s`.

use std::collections::BTreeSet;

/// A value written as words and read back the same.
pub trait Words: Sized {
    fn put(&self, out: &mut Vec<u64>);
    fn take(input: &mut Take<'_>) -> Option<Self>;

    /// Many at once, which numbers do in one copy.
    #[inline]
    fn put_all(items: &[Self], out: &mut Vec<u64>) {
        for item in items {
            item.put(out);
        }
    }

    fn take_all(input: &mut Take<'_>, n: usize) -> Option<Vec<Self>> {
        let mut items = Vec::with_capacity(n.min(input.0.len()));
        for _ in 0..n {
            items.push(Self::take(input)?);
        }
        Some(items)
    }

    fn take_array<const N: usize>(input: &mut Take<'_>) -> Option<[Self; N]> {
        Self::take_all(input, N)?.try_into().ok()
    }
}

/// What is left of a row being read.
pub struct Take<'a>(&'a [u64]);

impl<'a> Take<'a> {
    pub fn new(words: &'a [u64]) -> Self {
        Take(words)
    }

    #[inline]
    pub fn word(&mut self) -> Option<u64> {
        let (&first, rest) = self.0.split_first()?;
        self.0 = rest;
        Some(first)
    }

    /// The next `n` words.
    #[inline]
    pub fn words(&mut self, n: usize) -> Option<&'a [u64]> {
        let (first, rest) = self.0.split_at_checked(n)?;
        self.0 = rest;
        Some(first)
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

macro_rules! unsigned {
    ($($t:ty),*) => {$(
        impl Words for $t {
            #[inline]
            fn put(&self, out: &mut Vec<u64>) { out.push(*self as u64); }
            #[inline]
            fn take(input: &mut Take<'_>) -> Option<Self> { <$t>::try_from(input.word()?).ok() }
            #[inline]
            fn put_all(items: &[Self], out: &mut Vec<u64>) { out.extend(items.iter().map(|&item| item as u64)); }
            #[inline]
            fn take_all(input: &mut Take<'_>, n: usize) -> Option<Vec<Self>> {
                let words = input.words(n)?;
                let mut items = Vec::with_capacity(n);
                for &word in words {
                    items.push(<$t>::try_from(word).ok()?);
                }
                Some(items)
            }
            #[inline]
            fn take_array<const N: usize>(input: &mut Take<'_>) -> Option<[Self; N]> {
                let words = input.words(N)?;
                let mut items = [0; N];
                let mut fits = true;
                for (item, &word) in items.iter_mut().zip(words) {
                    *item = word as $t;
                    fits &= *item as u64 == word;
                }
                fits.then_some(items)
            }
        }
    )*};
}

macro_rules! signed {
    ($($t:ty),*) => {$(
        impl Words for $t {
            #[inline]
            fn put(&self, out: &mut Vec<u64>) { out.push(*self as i64 as u64); }
            #[inline]
            fn take(input: &mut Take<'_>) -> Option<Self> { <$t>::try_from(input.word()? as i64).ok() }
        }
    )*};
}

unsigned!(u8, u16, u32, u64, usize);
signed!(i8, i16, i32, i64, isize);

impl Words for u128 {
    fn put(&self, out: &mut Vec<u64>) {
        out.push(*self as u64);
        out.push((*self >> 64) as u64);
    }
    fn take(input: &mut Take<'_>) -> Option<Self> {
        let low = input.word()? as u128;
        Some(low | (input.word()? as u128) << 64)
    }
}

impl Words for i128 {
    fn put(&self, out: &mut Vec<u64>) {
        (*self as u128).put(out)
    }
    fn take(input: &mut Take<'_>) -> Option<Self> {
        Some(u128::take(input)? as i128)
    }
}

impl Words for bool {
    #[inline]
    fn put(&self, out: &mut Vec<u64>) {
        out.push(*self as u64);
    }
    #[inline]
    fn take(input: &mut Take<'_>) -> Option<Self> {
        match input.word()? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }
}

impl Words for char {
    fn put(&self, out: &mut Vec<u64>) {
        out.push(*self as u64);
    }
    fn take(input: &mut Take<'_>) -> Option<Self> {
        char::from_u32(u32::try_from(input.word()?).ok()?)
    }
}

impl<T: Words, const N: usize> Words for [T; N] {
    #[inline]
    fn put(&self, out: &mut Vec<u64>) {
        T::put_all(self, out)
    }
    fn take(input: &mut Take<'_>) -> Option<Self> {
        T::take_array(input)
    }
}

impl<T: Words> Words for Vec<T> {
    fn put(&self, out: &mut Vec<u64>) {
        out.push(self.len() as u64);
        T::put_all(self, out)
    }
    fn take(input: &mut Take<'_>) -> Option<Self> {
        let n = usize::try_from(input.word()?).ok()?;
        T::take_all(input, n)
    }
}

impl<T: Words> Words for Option<T> {
    fn put(&self, out: &mut Vec<u64>) {
        match self {
            None => out.push(0),
            Some(item) => {
                out.push(1);
                item.put(out);
            }
        }
    }
    fn take(input: &mut Take<'_>) -> Option<Self> {
        match input.word()? {
            0 => Some(None),
            1 => Some(Some(T::take(input)?)),
            _ => None,
        }
    }
}

impl<T: Words> Words for Box<T> {
    fn put(&self, out: &mut Vec<u64>) {
        (**self).put(out)
    }
    fn take(input: &mut Take<'_>) -> Option<Self> {
        Some(Box::new(T::take(input)?))
    }
}

impl<T: Words + Ord> Words for BTreeSet<T> {
    fn put(&self, out: &mut Vec<u64>) {
        out.push(self.len() as u64);
        for item in self {
            item.put(out);
        }
    }
    fn take(input: &mut Take<'_>) -> Option<Self> {
        let n = usize::try_from(input.word()?).ok()?;
        let mut set = BTreeSet::new();
        for _ in 0..n {
            // Written in order, so a row that repeats an item is not one that `put` wrote.
            if !set.insert(T::take(input)?) {
                return None;
            }
        }
        (set.len() == n).then_some(set)
    }
}

impl Words for () {
    fn put(&self, _: &mut Vec<u64>) {}
    fn take(_: &mut Take<'_>) -> Option<Self> {
        Some(())
    }
}

macro_rules! tuple {
    ($($name:ident),*) => {
        impl<$($name: Words),*> Words for ($($name,)*) {
            #[allow(non_snake_case)]
            fn put(&self, out: &mut Vec<u64>) {
                let ($($name,)*) = self;
                $($name.put(out);)*
            }
            fn take(input: &mut Take<'_>) -> Option<Self> {
                Some(($($name::take(input)?,)*))
            }
        }
    };
}

tuple!(A);
tuple!(A, B);
tuple!(A, B, C);
tuple!(A, B, C, D);
tuple!(A, B, C, D, E);
tuple!(A, B, C, D, E, F);

/// Writes every field of the generated state types as words, in the order of the field lists. The
/// struct literals in `take` make a missing field a compile error, as in `model_snapshots`.
#[macro_export]
#[doc(hidden)]
macro_rules! model_rows {
    ($state:ident, $globals:ident { $($g:ident),* $(,)? }, { $($proc:ident: $locals:ident { $($l:ident),* $(,)? }),* $(,)? }) => {
        impl $crate::check::rows::Words for $globals {
            #[inline]
            fn put(&self, out: &mut Vec<u64>) {
                $($crate::check::rows::Words::put(&self.$g, out);)*
            }
            fn take(input: &mut $crate::check::rows::Take<'_>) -> Option<Self> {
                Some($globals { $($g: $crate::check::rows::Words::take(input)?,)* })
            }
        }
        $(
            impl $crate::check::rows::Words for $locals {
                #[inline]
                fn put(&self, out: &mut Vec<u64>) {
                    $($crate::check::rows::Words::put(&self.$l, out);)*
                }
                fn take(input: &mut $crate::check::rows::Take<'_>) -> Option<Self> {
                    Some($locals { $($l: $crate::check::rows::Words::take(input)?,)* })
                }
            }
        )*
        impl $crate::check::rows::Words for $state {
            fn put(&self, out: &mut Vec<u64>) {
                $crate::check::rows::Words::put(&self.g, out);
                $($crate::check::rows::Words::put(&self.$proc, out);)*
                $crate::check::rows::Words::put(&self.net, out);
            }
            fn take(input: &mut $crate::check::rows::Take<'_>) -> Option<Self> {
                Some($state {
                    g: $crate::check::rows::Words::take(input)?,
                    $($proc: $crate::check::rows::Words::take(input)?,)*
                    net: $crate::check::rows::Words::take(input)?,
                })
            }
        }
    };
}

/// How a model writes its state as a row and reads it back. Only a state that can move to another
/// thread has one, so the explorer may expand states on every core.
pub struct Rows<S> {
    encode: fn(&S, &mut Vec<u64>),
    decode: fn(&[u64]) -> Option<S>,
}

impl<S: Words + Send + 'static> Rows<S> {
    pub fn of() -> Self {
        Rows { encode: |state, out| state.put(out), decode: decode::<S> }
    }
}

impl<S> Rows<S> {
    #[inline]
    pub fn encode(&self, state: &S, out: &mut Vec<u64>) {
        (self.encode)(state, out)
    }

    #[inline]
    pub fn decode(&self, words: &[u64]) -> Option<S> {
        (self.decode)(words)
    }
}

pub fn decode<S: Words>(words: &[u64]) -> Option<S> {
    let mut input = Take::new(words);
    let state = S::take(&mut input)?;
    input.is_empty().then_some(state)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn words_read_back_what_they_wrote() {
        let value: (Vec<Option<u8>>, [i64; 3], bool, BTreeSet<u16>, u128) =
            (vec![None, Some(3)], [-1, 0, i64::MIN], true, [4, 9].into_iter().collect(), u128::MAX - 5);
        let mut out = Vec::new();
        value.put(&mut out);
        assert_eq!(decode::<(Vec<Option<u8>>, [i64; 3], bool, BTreeSet<u16>, u128)>(&out), Some(value));
        assert_eq!(decode::<(u8, u8)>(&[1, 2, 3]), None, "words left over");
        assert_eq!(decode::<bool>(&[2]), None);
    }
}
