// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Helpers for `Debug`. With `{:#?}`, each gives every entry a line of its own.

use crate::fmt::{Debug, Formatter, Result};
use core::marker::Model;

impl<'b> Formatter<'b> {
    pub fn debug_struct<'a>(&'a mut self, name: &str) -> DebugStruct<'a, 'b>
        ensures { specs.debug.Opens name.now self result }
    {
        DebugStruct { entries: Entries::new(self, name) }
    }

    pub fn debug_tuple<'a>(&'a mut self, name: &str) -> DebugTuple<'a, 'b>
        ensures opens { specs.debug.Opens name.now self result.0 }
        ensures comma { result.1 ≡ eqb (length name.now) 0 }
    {
        DebugTuple { entries: Entries::new(self, name), needs_comma: name.len() == 0 }
    }

    /// For a tuple with no name, which may go on from one that was left `unfinished`.
    pub(super) fn debug_fields<'a>(&'a mut self, is_start: bool) -> DebugTuple<'a, 'b> {
        let entries = Entries { formatter: self, result: Ok(()), is_empty: is_start };
        DebugTuple { entries, needs_comma: is_start }
    }

    pub fn debug_list<'a>(&'a mut self) -> DebugList<'a, 'b>
        ensures opens { specs.debug.Opens [ 91 ] self result.0 }
        ensures closer { result.1 ≡ [ 93 ] }
    {
        DebugList { entries: Entries::new(self, "["), closer: "]" }
    }

    pub fn debug_set<'a>(&'a mut self) -> DebugSet<'a, 'b>
        ensures opens { specs.debug.Opens [ 123 ] self result.0 }
        ensures closer { result.1 ≡ [ 125 ] }
    {
        DebugList { entries: Entries::new(self, "{"), closer: "}" }
    }

    pub fn debug_map<'a>(&'a mut self) -> DebugMap<'a, 'b> {
        DebugMap { entries: Entries::new(self, "{") }
    }
}

/// `Name { a: 1, b: 2 }`
pub struct DebugStruct<'a, 'b> {
    entries: Entries<'a, 'b>,
}

impl<'a, 'b> Model for DebugStruct<'a, 'b> {
    ghost Value = { specs.debug.Entries };
    ghost DebugStruct = { λ entries. entries };
}

unsafe impl<#[may_dangle] 'a, #[may_dangle] 'b, level m> Drop<m> for DebugStruct<'a, 'b> {
    ghost dropped = { λ it. Lift {0, m} (it.formatter.new ≡ it.formatter.old) };

    #[inline]
    fn drop(&mut self);
}

impl DebugStruct<'_, '_> {
    pub fn field<T: Debug>(&mut self, name: &str, value: &T) -> &mut Self
        ensures same { result.new ≡ self.new }
        ensures adds {
            let start = specs.debug.lead self.old.is_empty [ 32, 123, 32 ] ++ (name.now ++ [ 58, 32 ]) in
            specs.debug.Adds (specs.fmt.join (specs.debug.just start) (T-Debug.shows.text value.now))
              self.old result.old
        }
        ensures filled { result.old.is_empty ≡ false }
    {
        let opener = if self.entries.is_pretty() { " {" } else { " { " };
        self.entries.start(opener);
        self.entries.push_str(name);
        self.entries.push_str(": ");
        self.entries.show(value);
        self.entries.end();
        self
    }

    pub fn finish(&mut self) -> Result
        ensures adds { specs.debug.Adds (specs.debug.just (cond self.old.is_empty [] [ 32, 125 ])) self.old self.new }
        ensures passes { specs.fmt.is_ok result ≡ self.new.is_ok }
    {
        if !self.entries.is_empty {
            let closer = if self.entries.is_pretty() { "}" } else { " }" };
            self.entries.push_str(closer);
        }
        self.entries.result
    }

    pub fn finish_non_exhaustive(&mut self) -> Result {
        let closer = if self.entries.is_pretty() & !self.entries.is_empty { "}" } else { " }" };
        self.entries.trail_off(" { ", closer)
    }
}

/// `Name(1, 2)`
pub struct DebugTuple<'a, 'b> {
    entries: Entries<'a, 'b>,
    /// Whether it is like `(1,)` so far.
    needs_comma: bool,
}

impl<'a, 'b> Model for DebugTuple<'a, 'b> {
    ghost Value = { specs.debug.Entries × Bool };
    ghost DebugTuple = { λ entries needs_comma. (entries, needs_comma) };
}

unsafe impl<#[may_dangle] 'a, #[may_dangle] 'b, level m> Drop<m> for DebugTuple<'a, 'b> {
    ghost dropped = { λ it. Lift {0, m} (it.0.formatter.new ≡ it.0.formatter.old) };

    #[inline]
    fn drop(&mut self);
}

impl DebugTuple<'_, '_> {
    pub fn field<T: Debug>(&mut self, value: &T) -> &mut Self
        ensures same { result.new ≡ self.new }
        ensures adds {
            let start = specs.debug.lead self.old.0.is_empty [ 40 ] in
            specs.debug.Adds (specs.fmt.join (specs.debug.just start) (T-Debug.shows.text value.now))
              self.old.0 result.old.0
        }
        ensures filled { (result.old.0.is_empty ≡ false) × (result.old.1 ≡ (self.old.1 && self.old.0.is_empty)) }
    {
        self.needs_comma &= self.entries.is_empty;
        self.entries.start("(");
        self.entries.show(value);
        self.entries.end();
        self
    }

    pub fn finish(&mut self) -> Result
        ensures adds {
            let closer : List ℕ = cond self.old.0.is_empty [] (cond self.old.1 [ 44, 41 ] [ 41 ]) in
            specs.debug.Adds (specs.debug.just closer) self.old.0 self.new.0
        }
        ensures passes { specs.fmt.is_ok result ≡ self.new.0.is_ok }
    {
        if !self.entries.is_empty {
            let closer = if self.needs_comma & !self.entries.is_pretty() { ",)" } else { ")" };
            self.entries.push_str(closer);
        }
        self.entries.result
    }

    pub fn finish_non_exhaustive(&mut self) -> Result {
        self.entries.trail_off("(", ")")
    }

    pub(super) fn unfinished(&self) -> Result {
        self.entries.result
    }
}

/// `[1, 2]`
pub struct DebugList<'a, 'b> {
    entries: Entries<'a, 'b>,
    closer: &'static str,
}

impl<'a, 'b> Model for DebugList<'a, 'b> {
    ghost Value = { specs.debug.Entries × List ℕ };
    ghost DebugList = { λ entries closer. (entries, closer.now) };
}

unsafe impl<#[may_dangle] 'a, #[may_dangle] 'b, level m> Drop<m> for DebugList<'a, 'b> {
    ghost dropped = { λ it. Lift {0, m} (it.0.formatter.new ≡ it.0.formatter.old) };

    #[inline]
    fn drop(&mut self);
}

/// `{1, 2}`
pub type DebugSet<'a, 'b> = DebugList<'a, 'b>;

impl DebugList<'_, '_> {
    pub fn entry<T: Debug>(&mut self, value: &T) -> &mut Self
        ensures same { result.new ≡ self.new }
        ensures adds {
            let start = specs.debug.lead self.old.0.is_empty [] in
            specs.debug.Adds (specs.fmt.join (specs.debug.just start) (T-Debug.shows.text value.now))
              self.old.0 result.old.0
        }
        ensures filled { (result.old.0.is_empty ≡ false) × (result.old.1 ≡ self.old.1) }
    {
        self.entries.start("");
        self.entries.show(value);
        self.entries.end();
        self
    }

    #[partial]
    #[never_panics]
    pub fn entries<T: Debug + Drop, I: IntoIterator<Item = T>>(&mut self, values: I) -> &mut Self
    where
        I::IntoIter: Drop,
        total_if {
            I-IntoIterator.into_iter-total_if this-call values
            × ((made : I-IntoIter) → I-IntoIterator.into_iter_gives values made
              → specs.running.RunsOut I-IntoIter-Iterator.remaining (I-IntoIter-Iterator.next-total_if this-call) made)
            × ((x : _) → I-IntoIter-Drop.drop-total_if this-call x)
            × ((x : _) (f : _) → T-Debug.fmt-total_if this-call x f)
            × ((x : _) → T-Drop.drop-total_if this-call x)
        }
    {
        for value in values {
            self.entry(&value);
        }
        self
    }

    pub fn finish(&mut self) -> Result
        ensures adds { specs.debug.Adds (specs.debug.just self.old.1) self.old.0 self.new.0 }
        ensures passes { specs.fmt.is_ok result ≡ self.new.0.is_ok }
    {
        self.entries.push_str(self.closer);
        self.entries.result
    }

    pub fn finish_non_exhaustive(&mut self) -> Result {
        self.entries.trail_off("", self.closer)
    }
}

/// `{1: "a", 2: "b"}`
#[derive(Drop)]
pub struct DebugMap<'a, 'b> {
    entries: Entries<'a, 'b>,
}

impl DebugMap<'_, '_> {
    pub fn entry<K: Debug, V: Debug>(&mut self, key: &K, value: &V) -> &mut Self {
        self.key(key).value(value)
    }

    /// The next call has to be `value`.
    pub fn key<K: Debug>(&mut self, key: &K) -> &mut Self {
        self.entries.start("");
        self.entries.show(key);
        self.entries.push_str(": ");
        self
    }

    pub fn value<V: Debug>(&mut self, value: &V) -> &mut Self {
        self.entries.show(value);
        self.entries.end();
        self
    }

    #[partial]
    #[never_panics]
    pub fn entries<K: Debug + Drop, V: Debug + Drop, I>(&mut self, pairs: I) -> &mut Self
    where
        I: IntoIterator<Item = (K, V)>,
        I::IntoIter: Drop,
        total_if {
            I-IntoIterator.into_iter-total_if this-call pairs
            × ((made : I-IntoIter) → I-IntoIterator.into_iter_gives pairs made
              → specs.running.RunsOut I-IntoIter-Iterator.remaining (I-IntoIter-Iterator.next-total_if this-call) made)
            × ((x : _) → I-IntoIter-Drop.drop-total_if this-call x)
            × ((x : _) (f : _) → K-Debug.fmt-total_if this-call x f)
            × ((x : _) → K-Drop.drop-total_if this-call x)
            × ((x : _) (f : _) → V-Debug.fmt-total_if this-call x f)
            × ((x : _) → V-Drop.drop-total_if this-call x)
        }
    {
        for (key, value) in pairs {
            self.entry(&key, &value);
        }
        self
    }

    pub fn finish(&mut self) -> Result {
        self.entries.push_str("}");
        self.entries.result
    }

    pub fn finish_non_exhaustive(&mut self) -> Result {
        self.entries.trail_off("", "}")
    }
}

/// What the helpers share. It writes nothing after an error.
struct Entries<'a, 'b> {
    formatter: &'a mut Formatter<'b>,
    result: Result,
    is_empty: bool,
}

impl<'a, 'b> Model for Entries<'a, 'b> {
    ghost Value = { specs.debug.Entries };
    ghost Entries = {
        λ formatter result is_empty.
          record { formatter = formatter; is_ok = specs.fmt.is_ok result; is_empty = is_empty }
    };
}

unsafe impl<#[may_dangle] 'a, #[may_dangle] 'b, level m> Drop<m> for Entries<'a, 'b> {
    ghost dropped = { λ it. Lift {0, m} (it.formatter.new ≡ it.formatter.old) };

    #[inline]
    fn drop(&mut self);
}

impl<'a, 'b> Entries<'a, 'b> {
    fn new(formatter: &'a mut Formatter<'b>, heading: &str) -> Self
        ensures { specs.debug.Opens heading.now formatter result }
    {
        formatter.push_str(heading);
        Entries { formatter, result: Ok(()), is_empty: true }
    }

    fn is_pretty(&self) -> bool
        ensures { self.now.formatter.old.is_plain ≡ true → result ≡ false }
    {
        self.formatter.alternate()
    }

    /// Only the first entry gets the opener.
    fn start(&mut self, opener: &str)
        ensures adds {
            specs.debug.Adds (specs.debug.just (specs.debug.lead self.old.is_empty opener.now)) self.old self.new
        }
        ensures filled { self.new.is_empty ≡ false }
    {
        if self.is_empty {
            self.push_str(opener);
        }
        let separator = match (self.is_pretty(), self.is_empty) {
            (true, true) => "\n",
            (false, false) => ", ",
            _ => "",
        };
        self.push_str(separator);

        self.is_empty = false;
        if self.is_pretty() {
            self.formatter.indent();
        }
    }

    fn end(&mut self)
        ensures adds { specs.debug.Adds (specs.debug.just []) self.old self.new }
        ensures keeps { self.new.is_empty ≡ self.old.is_empty }
    {
        if self.is_pretty() {
            self.push_str(",\n");
            self.formatter.outdent();
        }
    }

    /// Ends with `..`, which gets a line of its own only after an entry.
    fn trail_off(&mut self, opener: &str, closer: &str) -> Result {
        let (before, after) = match (self.is_empty, self.is_pretty()) {
            (true, _) => (opener, ""),
            (false, true) => ("    ", "\n"),
            (false, false) => (", ", ""),
        };
        self.push_str(before);
        self.push_str("..");
        self.push_str(after);
        self.push_str(closer);
        self.result
    }

    fn push_str(&mut self, text: &str)
        ensures adds { specs.debug.Adds (specs.debug.just text.now) self.old self.new }
        ensures keeps { self.new.is_empty ≡ self.old.is_empty }
    {
        if let Ok(()) = self.result {
            self.formatter.push_str(text);
        }
    }

    fn show<T: Debug>(&mut self, value: &T)
        ensures adds { specs.debug.Adds (T-Debug.shows.text value.now) self.old self.new }
        ensures keeps { self.new.is_empty ≡ self.old.is_empty }
    {
        if let Ok(()) = self.result {
            self.result = T::fmt(value, self.formatter);
        }
    }
}
