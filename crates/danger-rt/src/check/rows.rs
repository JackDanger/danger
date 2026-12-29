//! A state as a row of words, kept packed for the whole search.
//!
//! A model whose state is made only of numbers, flags, arrays, vectors and options of them writes
//! each state as a row of `u64` words ([`Words`]) and reads it back. The explorer keeps every state
//! it admits as the tree of its row (see `tree.rs`), so a state that the search meets again is
//! compared with the one it kept by the roots of their trees, and a state to expand is read back from
//! its tree, where it would otherwise be stepped again from the initial state.
//!
//! Most words are small, so a row is kept with its words written as bytes ([`pack`]): a step that
//! makes a queue longer moves all that follows it, and a short row has little to move.
//!
//! Equality stays exact: two states are the same exactly when their rows are, since [`Words`] writes
//! every field, `take(put(s)) == s`, and [`unpack`] gives back the words.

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
    ($state:ident, no_net, $globals:ident { $($g:ident),* $(,)? }, { $($proc:ident: $locals:ident { $($l:ident),* $(,)? }),* $(,)? }) => {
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
            }
            fn take(input: &mut $crate::check::rows::Take<'_>) -> Option<Self> {
                Some($state {
                    g: $crate::check::rows::Words::take(input)?,
                    $($proc: $crate::check::rows::Words::take(input)?,)*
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

impl<S> Clone for Rows<S> {
    fn clone(&self) -> Self {
        Rows { encode: self.encode, decode: self.decode }
    }
}

thread_local! {
    /// Room to pack a row in, kept from one to the next.
    static PACKED: std::cell::RefCell<Vec<u64>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// The bytes that stand for no word below them: the end of a row, two common words, and the widths
/// of a word that follows.
const END: u8 = 255;
const ALL_ONES: u8 = 254;
const ALL_ONES_32: u8 = 253;
const EIGHT: u8 = 252;
const FOUR: u8 = 251;
const TWO: u8 = 250;

/// Bytes gathered into words, the first in the low bits.
struct Bytes<'a> {
    out: &'a mut Vec<u64>,
    word: u64,
    bits: u32,
}

impl Bytes<'_> {
    #[inline]
    fn push(&mut self, byte: u8) {
        self.word |= u64::from(byte) << self.bits;
        self.bits += 8;
        if self.bits == 64 {
            self.out.push(self.word);
            (self.word, self.bits) = (0, 0);
        }
    }

    #[inline(never)]
    fn wide(&mut self, word: u64) {
        let (code, n) = match word {
            u64::MAX => (ALL_ONES, 0),
            0xffff_ffff => (ALL_ONES_32, 0),
            0..=0xffff => (TWO, 2),
            0x1_0000..=0xffff_ffff => (FOUR, 4),
            _ => (EIGHT, 8),
        };
        self.push(code);
        word.to_le_bytes()[..n].iter().for_each(|&byte| self.push(byte));
    }
}

/// Writes `words` after what `out` holds, a byte for each small one. Each row of words has one form.
fn pack(words: &[u64], out: &mut Vec<u64>) {
    let mut bytes = Bytes { out, word: 0, bits: 0 };
    for &word in words {
        if word < u64::from(TWO) {
            bytes.push(word as u8);
        } else {
            bytes.wide(word);
        }
    }
    bytes.push(END);
    if bytes.bits > 0 {
        bytes.out.push(bytes.word);
    }
}

/// The words that [`pack`] wrote as `row`.
fn unpack(row: &[u64]) -> Option<Vec<u64>> {
    let mut words = Vec::with_capacity(row.len() * 8);
    let mut bytes = row.iter().flat_map(|word| word.to_le_bytes());
    loop {
        let n = match bytes.next()? {
            END => return Some(words),
            ALL_ONES => {
                words.push(u64::MAX);
                continue;
            }
            ALL_ONES_32 => {
                words.push(0xffff_ffff);
                continue;
            }
            EIGHT => 8,
            FOUR => 4,
            TWO => 2,
            small => {
                words.push(u64::from(small));
                continue;
            }
        };
        let mut word = [0; 8];
        for byte in &mut word[..n] {
            *byte = bytes.next()?;
        }
        words.push(u64::from_le_bytes(word));
    }
}

impl<S: Words + Send + 'static> Rows<S> {
    pub fn of() -> Self {
        Rows { encode: |state, out| state.put(out), decode: decode::<S> }
    }
}

impl<S> Rows<S> {
    /// Rows of a state that holds one which has rows, by its words.
    pub(super) fn through(encode: fn(&S, &mut Vec<u64>), decode: fn(&[u64]) -> Option<S>) -> Self {
        Rows { encode, decode }
    }

    pub(super) fn put(&self, state: &S, out: &mut Vec<u64>) {
        (self.encode)(state, out);
    }

    pub(super) fn take(&self, words: &[u64]) -> Option<S> {
        (self.decode)(words)
    }

    /// Writes the row of `state` over what `out` holds.
    pub fn encode(&self, state: &S, out: &mut Vec<u64>) {
        out.clear();
        (self.encode)(state, out);
        PACKED.with_borrow_mut(|packed| {
            packed.clear();
            pack(out, packed);
            std::mem::swap(out, packed);
        });
    }

    pub fn decode(&self, row: &[u64]) -> Option<S> {
        (self.decode)(&unpack(row)?)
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
    fn a_packed_row_gives_back_its_words() {
        let edges = [0, 1, 249, 250, 251, 254, 255, 256, 0xffff, 0x1_0000, 0xffff_fffe, 0xffff_ffff, 0x1_0000_0000, u64::MAX - 1, u64::MAX];
        let mut rows = std::collections::BTreeSet::new();
        for n in 0..=edges.len() {
            for skip in 0..=edges.len() - n {
                let words = &edges[skip..skip + n];
                let mut row = Vec::new();
                pack(words, &mut row);
                assert_eq!(unpack(&row).as_deref(), Some(words));
                rows.insert(row);
            }
        }
        for zeros in 1..20 {
            let mut row = Vec::new();
            pack(&vec![0; zeros], &mut row);
            assert_eq!(unpack(&row), Some(vec![0; zeros]));
            rows.insert(row);
        }
        assert_eq!(rows.len(), edges.len() * (edges.len() + 1) / 2 + 1 + 18, "each row of its own");
        assert_eq!(unpack(&[0]), None, "no end");
    }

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
