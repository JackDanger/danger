// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Showing `core`'s iterators.

use core::char::DecodeUtf16;
use core::iter_parts as parts;
use core::iter::{
    Chain, Cloned, Copied, Cycle, Enumerate, Filter, FilterMap, Flatten, Fuse, Inspect, Map, MapWhile, OnceWith,
    Peeking, Repeat, RepeatN, Rev, Scan, Skip, SkipWhile, StepBy, Successors, Take, TakeWhile, Zip,
};
use core::slice::{ArrayWindows, ChunkBy, Chunks, ChunksExact, RChunks, RChunksExact, Split, SplitInclusive, Windows};
use core::str::Bytes;
use core::{array, option};
use crate::fmt::{Debug, Formatter, Result};

/// The parameters after `where` are those of the fields that it shows.
macro_rules! by_fields {
    ($($Type:ident<$($parameter:ident),*> where $($shown:ident),*: $name:literal $parts:ident { $($field:ident),* })*) => {$(
        impl<$($parameter),*> Debug for $Type<$($parameter),*>
        where
            $($shown: Debug,)*
        {
            fn fmt(&self, f: &mut Formatter<'_>) -> Result {
                let ($($field,)*) = parts::$parts(self);
                f.debug_struct($name)$(.field(crate::asserted_text!($field), $field))*.finish()
            }
        }
    )*};
}

by_fields! {
    Chain<A, B> where A, B: "Chain" chain { a, b }
    Cloned<I> where I: "Cloned" cloned { it }
    Copied<I> where I: "Copied" copied { it }
    Cycle<I> where I: "Cycle" cycle { orig, iter }
    DecodeUtf16<I> where I: "DecodeUtf16" decode_utf16 { iter, buf }
    Enumerate<I> where I: "Enumerate" enumerate { iter, count }
    Filter<I, P> where I: "Filter" filter { iter }
    FilterMap<I, F> where I: "FilterMap" filter_map { iter }
    Fuse<I> where I: "Fuse" fuse { iter }
    Inspect<I, F> where I: "Inspect" inspect { iter }
    Map<I, F> where I: "Map" map { iter }
    MapWhile<I, F> where I: "MapWhile" map_while { iter }
    Peeking<I, T> where I, T: "Peekable" peeking { iter, peeked }
    Repeat<T> where T: "Repeat" repeat { element }
    RepeatN<T> where T: "RepeatN" repeat_n { count, element }
    Rev<I> where I: "Rev" rev { iter }
    Scan<I, S, F> where I, S: "Scan" scan { iter, state }
    Skip<I> where I: "Skip" skip { iter, n }
    SkipWhile<I, P> where I: "SkipWhile" skip_while { iter, flag }
    Successors<T, F> where T: "Successors" successors { next }
    Take<I> where I: "Take" take { iter, n }
    TakeWhile<I, P> where I: "TakeWhile" take_while { iter, flag }
    Zip<A, B> where A, B: "Zip" zip { a, b }
}

impl<I: Debug> Debug for StepBy<I> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        let (iter, gap, has_started) = parts::step_by(self);
        f.debug_struct("StepBy")
            .field("iter", iter)
            .field("step_minus_one", gap)
            .field("first_take", &!*has_started)
            .finish()
    }
}

impl<I: Debug, U: Debug> Debug for Flatten<I, U> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.debug_struct("Flatten").field("inner", &Flattening(self)).finish()
    }
}

#[derive_where(Drop)]
struct Flattening<'a, I, U>(&'a Flatten<I, U>);

impl<I: Debug, U: Debug> Debug for Flattening<'_, I, U> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        let (iter, front, back) = parts::flatten(self.0);
        f.debug_struct("FlattenCompat")
            .field("iter", &Wrapped { name: "Fuse", field: "iter", value: iter })
            .field("frontiter", front)
            .field("backiter", back)
            .finish()
    }
}

/// A struct of one field.
#[derive_where(Drop)]
struct Wrapped<'a, T> {
    name: &'static str,
    field: &'static str,
    value: &'a T,
}

impl<T: Debug> Debug for Wrapped<'_, T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.debug_struct(self.name).field(self.field, self.value).finish()
    }
}

impl<F> Debug for OnceWith<F> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.write_str(if parts::once_with(self).0.is_some() { "OnceWith(Some(_))" } else { "OnceWith(None)" })
    }
}

impl<T: Debug> Debug for option::IntoIter<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        let item = Wrapped { name: "Item", field: "opt", value: parts::option(self).0 };
        f.debug_struct("IntoIter").field("inner", &item).finish()
    }
}

impl<T: Debug, const N: usize> Debug for array::IntoIter<T, N> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.debug_tuple("IntoIter").field(&self.as_slice()).finish()
    }
}

impl Debug for Bytes<'_> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.debug_tuple("Bytes").field(&Wrapped { name: "Copied", field: "it", value: parts::bytes(self) }).finish()
    }
}

// ---- Pieces of a slice

impl<T: Debug, const N: usize> Debug for ArrayWindows<'_, T, N> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.debug_struct("ArrayWindows").field("v", &parts::array_windows(self)).finish()
    }
}

macro_rules! cutting {
    ($($Type:ident: $name:literal $parts:ident $size:literal $($remainder:ident)?,)*) => {$(
        impl<T: Debug> Debug for $Type<'_, T> {
            #[partial]
            fn fmt(&self, f: &mut Formatter<'_>) -> Result {
                let (rest, size) = parts::$parts(self);
                f.debug_struct($name)
                    .field("v", &rest)
                    $(.field("rem", &self.$remainder()))?
                    .field($size, &size)
                    .finish()
            }
        }
    )*};
}

cutting! {
    Chunks: "Chunks" chunks "chunk_size",
    ChunksExact: "ChunksExact" chunks_exact "chunk_size" remainder,
    RChunks: "RChunks" rchunks "chunk_size",
    RChunksExact: "RChunksExact" rchunks_exact "chunk_size" remainder,
    Windows: "Windows" windows "size",
}

macro_rules! splitting {
    ($($Type:ident: $name:literal $parts:ident,)*) => {$(
        impl<T: Debug, P> Debug for $Type<'_, T, P> {
            #[partial]
            fn fmt(&self, f: &mut Formatter<'_>) -> Result {
                let rest = parts::$parts(self);
                f.debug_struct($name).field("v", &rest.unwrap_or(&[])).field("finished", &rest.is_none()).finish()
            }
        }
    )*};
}

splitting! {
    Split: "Split" split,
    SplitInclusive: "SplitInclusive" split_inclusive,
}

impl<T: Debug, P> Debug for ChunkBy<'_, T, P> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.debug_struct("ChunkBy").field("slice", &parts::chunk_by(self).unwrap_or(&[])).finish()
    }
}
