// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lists inside statements and items.

ghost { from Rattle.core.specs.Traits.Iterator use YieldsFirst };
ghost { from Rattle.mir.specs.Internal.Lists use IsReadable, elements };
ghost { from std.List use List as prelude_List_ };

use crate::bytes::{Reader, Writer};
use crate::pack::{Pack, Parse};
use crate::pending::Pending;
use crate::raw::RawList;
use base::checked::to_u32;
use std::fmt;
use std::marker::Model;

/// What a `List` can hold.
pub trait Element<'a>: Pack<'a> + Drop {
    /// A type that holds a list can't be `Copy`, though it is as cheap.
    fn copy(&self) -> Self
        ensures { result ≡ self.now };
}

macro_rules! copy_elements {
    ($($ty:ty),+) => {
        $(impl<'a> $crate::list::Element<'a> for $ty {
            #[inline(always)]
            fn copy(&self) -> Self {
                *self
            }
        })+
    };
}

pub(crate) use copy_elements;

copy_elements!(u32, u128, i64);

/// A borrowed list, which iterates over its elements. A contract sees just those.
///
/// It has no indexing, so a pass that looks elements up collects them once.
#[keyed_by(Parse)]
pub struct List<'a, T: Parse> {
    source: Source<'a, T>,
    ghost invariant: {
        IsReadable T-Parse.shape source
    },
}

/// A derive would bound every parameter.
impl<'a, T: Parse> Drop for List<'a, T> {
    fn drop(&mut self);
}

/// A pass writes from a slice, and reads from packed bytes.
pub(crate) enum Source<'a, T> {
    Slice(&'a [T]),
    Packed(RawList<'a>),
}

/// A derive would bound every parameter.
impl<'a, T> Drop for Source<'a, T> {
    fn drop(&mut self);
}

impl<'a, T: Parse> Model for List<'a, T> {
    ghost Value = { prelude_List_ T };

    ghost { from Rattle.mir.specs.Internal.Parser use Parser };

    ghost given: { Parser T } = { T-Parse.parser };
    ghost List = {
        λ source parser. elements parser source
    };
}

impl<'a, T: Parse> List<'a, T> {
    ghost { from Rattle.mir.specs.Internal.Parser use items };
    ghost { from Rattle.mir.specs.Internal.Sound use AcceptsAll };

    #[inline]
    pub fn new(slice: &'a [T]) -> Self
        ensures { result ≡ slice.now }
    {
        List {
            source: Source::Slice(slice),
        }
    }

    #[inline]
    pub fn empty() -> Self
        ensures { result ≡ [] }
    {
        List::from_raw(RawList::empty())
    }

    #[inline]
    pub(crate) fn from_raw(raw: RawList<'a>) -> Self
        requires { AcceptsAll T-Parse.shape raw }
        ensures { result ≡ items T-Parse.parser raw }
    {
        List {
            source: Source::Packed(raw),
        }
    }

    #[inline]
    pub fn len(&self) -> usize
        ensures { result ≡ length self.now }
    {
        match &self.source {
            Source::Slice(slice) => slice.len(),
            Source::Packed(raw) => raw.len() as usize,
        }
    }
}

impl<'a, level l, T: Element<'a>> Iterator<l> for List<'a, T> {
    type Item = T;

    ghost next_gives = {
        λ before item after. Lift {0, l} (YieldsFirst before item after)
    };

    ghost { use Rattle.mir.specs.Bounds as bounds };

    ghost remaining = { record { at_most = λ it. length it; shrinks = λ _ _ _ step _. bounds.fewer_items step.lower } };

    #[inline(always)]
    fn next(&mut self) -> Option<T> {
        match &mut self.source {
            Source::Slice(slice) => {
                let (first, rest) = slice.split_first()?;
                *slice = rest;
                Some(first.copy())
            }
            Source::Packed(raw) => raw.next(),
        }
    }
}

impl<'a, T: Element<'a>> Element<'a> for List<'a, T> {
    #[inline]
    fn copy(&self) -> Self {
        match &self.source {
            Source::Slice(slice) => List::new(slice),
            Source::Packed(raw) => List::from_raw(raw.copy()),
        }
    }
}

impl<'a, T: Element<'a>> Clone for List<'a, T> {
    ghost { from Rattle.core.specs.Traits.Clone use always };

    ghost is_clone = { λ source clone. clone ≡ source };
    ghost exact = { always };

    fn clone(&self) -> Self {
        self.copy()
    }
}

impl<'a, T: Element<'a>> Pack<'a> for List<'a, T> {
    #[inline]
    fn write(&self, out: &mut Writer) {
        match &self.source {
            Source::Slice(slice) => write_slice(slice, out),
            Source::Packed(raw) => raw.write(out),
        }
    }

    #[inline(always)]
    fn read(input: &mut Reader<'a>) -> Self {
        List::from_raw(RawList::read(input))
    }

    #[inline(always)]
    fn check(input: &mut Reader<'a>, pending: &mut Pending<'a>) -> bool {
        match RawList::take(input) {
            Some(list) => list.check_all::<T>(pending),
            None => false,
        }
    }
}

ghost { from Rattle.mir.specs.Internal.Parser use Writes, list };
ghost { use Rattle.mir.specs.Internal.Shape as shapes };
ghost { from Rattle.mir.specs.Internal.Sound use Spells };

#[inline(always)]
fn write_slice<'a, T: Pack<'a>>(slice: &[T], out: &mut Writer)
    ensures value { Writes (list T-Parse.parser) slice.now out.old out.new }
    ensures shape { Spells (shapes.list T-Parse.shape) out.old out.new }
{
    let count = to_u32(slice.len());
    if count == 0 {
        return out.write_byte(0);
    }
    to_u32(count as usize + 1).write(out);

    let start = out.as_bytes().len();
    out.append(&[0, 0, 0, 0]);
    for element in slice {
        element.write(out);
    }
    out.patch_length(start);
}

impl<'a, T: Element<'a> + fmt::Debug> fmt::Debug for List<'a, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("[")?;
        let mut separator = "";
        for element in self.copy() {
            f.write_str(separator)?;
            element.fmt(f)?;
            separator = ", ";
        }
        f.write_str("]")
    }
}
