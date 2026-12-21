// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A packed list whose element type is left to its user: a count, and the elements' bytes.

ghost {
  from Rattle.mir.specs.Internal.Parser use
    Raw, Reads, ReadsNext, Writes, byte, empty_raw, parse, raw
};
ghost { from Rattle.mir.specs.Internal.Shape use accepts_all, has_raw, leaf };
ghost { from Rattle.mir.specs.Internal.Sound use AcceptsAll, Decides, Spells, is_sound };
ghost { from RattleLanguage.Options use is_some };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::bytes::{Reader, Writer};
use crate::pack::{Pack, take_u32};
use crate::pending::Pending;
use base::checked::to_u32;
use std::marker::Model;

#[derive(Drop)]
pub(crate) struct RawList<'a> {
    count: u32,
    input: Reader<'a>,
}

impl<'a> Model for RawList<'a> {
    ghost Value = { Raw };

    ghost RawList = {
        λ count input. record { count = count; bytes = input }
    };
}

impl<'a> RawList<'a> {
    #[inline]
    pub(crate) fn empty() -> Self
        ensures { result ≡ empty_raw }
    {
        RawList {
            count: 0,
            input: Reader::new(b""),
        }
    }

    /// Bytes that aren't counted as elements.
    #[inline]
    pub(crate) fn uncounted(bytes: &'a [u8]) -> Self
        ensures { (result.count ≡ 0) × (result.bytes ≡ bytes.now) }
    {
        RawList {
            count: 0,
            input: Reader::new(bytes),
        }
    }

    #[inline]
    pub(crate) fn len(&self) -> u32
        ensures { result ≡ self.now.count }
    {
        self.count
    }

    #[inline]
    pub(crate) fn byte_len(&self) -> usize {
        self.input.rest().len()
    }

    #[inline]
    pub(crate) fn bytes(&self) -> &'a [u8]
        ensures { result.now ≡ self.now.bytes }
    {
        self.input.rest()
    }

    #[inline]
    pub(crate) fn copy(&self) -> Self
        ensures { result ≡ self.now }
    {
        RawList {
            count: self.count,
            input: Reader::new(self.input.rest()),
        }
    }

    #[inline(always)]
    pub(crate) fn next<T: Pack<'a>>(&mut self) -> Option<T>
        requires { AcceptsAll T-Parse.shape self.old }
        ensures reads { ReadsNext T-Parse.parser self.old result self.new }
        ensures accepted { AcceptsAll T-Parse.shape self.new }
    {
        if self.count == 0 {
            return None;
        }
        self.count -= 1;
        Some(T::read(&mut self.input))
    }

    pub(crate) fn first<T: Pack<'a>>(&self) -> T
        requires { AcceptsAll T-Parse.shape self.now × (0 < self.now.count) }
        ensures { result ≡ parse T-Parse.parser self.now.bytes }
    {
        T::read(&mut Reader::new(self.input.rest()))
    }

    #[inline(always)]
    pub(crate) fn write(&self, out: &mut Writer)
        ensures value { Writes raw self.now out.old out.new }
        ensures shape { Spells (leaf raw has_raw) out.old out.new }
    {
        if self.count == 0 && self.input.rest().len() == 0 {
            return out.write_byte(0);
        }
        to_u32(self.count as usize + 1).write(out);
        out.write_counted(self.input.rest());
    }

    #[inline(always)]
    pub(crate) fn read(input: &mut Reader<'a>) -> Self
        requires { IsTrue (has_raw input.old) }
        ensures { Reads raw result input.old input.new }
    {
        let first = u32::read(input);
        if first == 0 {
            return RawList::empty();
        }
        RawList {
            count: first - 1,
            input: Reader::new(input.read_counted()),
        }
    }

    #[inline(always)]
    pub(crate) fn take(input: &mut Reader<'a>) -> Option<Self>
        ensures fits { is_some result ≡ has_raw input.old }
        ensures reads { IfSome result λ it. Reads raw it input.old input.new }
        ensures shrinks {
            IfSome result λ it. length it.bytes + length input.new < length input.old
        }
    {
        let first = take_u32(input)?;
        if first == 0 {
            return Some(RawList::empty());
        }
        Some(RawList {
            count: first - 1,
            input: Reader::new(input.take_counted()?),
        })
    }

    #[inline(always)]
    pub(crate) fn check_all<T: Pack<'a>>(self, pending: &mut Pending<'a>) -> bool
        ensures decides {
            Decides (accepts_all T-Parse.shape is_sound self) result pending.old pending.new
        }
        ensures size {
            IsTrue result → pending.new.size ≤ pending.old.size + length self.bytes
        }
    {
        let RawList {
            mut count,
            mut input,
        } = self;
        'elements: while count > 0 {
            if !T::check(&mut input, pending) {
                return false;
            }
            count -= 1;
        }
        true
    }
}

#[derive(Drop)]
pub(crate) struct RawBuf {
    count: u32,
    out: Writer,
}

impl Model for RawBuf {
    ghost Value = { Raw };

    ghost RawBuf = {
        λ count out. record { count = count; bytes = out }
    };
}

impl RawBuf {
    #[inline]
    pub(crate) fn new() -> Self
        ensures { result ≡ empty_raw }
    {
        RawBuf {
            count: 0,
            out: Writer::new(),
        }
    }

    #[inline]
    pub(crate) fn clear(&mut self)
        ensures { self.new ≡ empty_raw }
    {
        self.count = 0;
        self.out.clear();
    }

    #[inline(always)]
    pub(crate) fn push<'a, T: Pack<'a>>(&mut self, element: &T)
        ensures count { self.new.count ≡ self.old.count + 1 }
        ensures writes { Writes T-Parse.parser element.now self.old.bytes self.new.bytes }
        ensures spells { Spells T-Parse.shape self.old.bytes self.new.bytes }
    {
        self.count = to_u32(self.count as usize + 1);
        element.write(&mut self.out);
    }

    /// Counts an element, whose parts are written next.
    #[inline]
    pub(crate) fn start_element(&mut self)
        ensures { (self.new.count ≡ self.old.count + 1) × (self.new.bytes ≡ self.old.bytes) }
    {
        self.count = to_u32(self.count as usize + 1);
    }

    #[inline]
    pub(crate) fn start_variant(&mut self, tag: u8)
        ensures count { self.new.count ≡ self.old.count + 1 }
        ensures writes { Writes byte tag self.old.bytes self.new.bytes }
    {
        self.count = to_u32(self.count as usize + 1);
        self.out.write_byte(tag);
    }

    #[inline]
    pub(crate) fn write_part<'a, T: Pack<'a>>(&mut self, part: &T)
        ensures count { self.new.count ≡ self.old.count }
        ensures writes { Writes T-Parse.parser part.now self.old.bytes self.new.bytes }
        ensures spells { Spells T-Parse.shape self.old.bytes self.new.bytes }
    {
        part.write(&mut self.out);
    }

    /// Writes what `RawList::write` would.
    #[inline]
    pub(crate) fn move_part(&mut self, part: &mut RawBuf)
        ensures count { self.new.count ≡ self.old.count }
        ensures writes { Writes raw part.old self.old.bytes self.new.bytes }
        ensures spells { Spells (leaf raw has_raw) self.old.bytes self.new.bytes }
        ensures empties { part.new ≡ empty_raw }
    {
        if part.count == 0 && part.out.as_bytes().len() == 0 {
            return self.out.write_byte(0);
        }
        to_u32(part.count as usize + 1).write(&mut self.out);
        self.out.move_counted(&mut part.out);
        part.count = 0;
    }

    pub(crate) fn move_elements(&mut self, later: &mut RawBuf)
        ensures count { self.new.count ≡ self.old.count + later.old.count }
        ensures appends { self.new.bytes ≡ self.old.bytes ++ later.old.bytes }
        ensures empties { later.new ≡ empty_raw }
    {
        self.count = to_u32(self.count as usize + later.count as usize);
        self.out.move_in(&mut later.out);
        later.count = 0;
    }

    #[inline]
    pub(crate) fn as_list(&self) -> RawList<'_>
        ensures { result ≡ self.now }
    {
        RawList {
            count: self.count,
            input: Reader::new(self.out.as_bytes()),
        }
    }
}
