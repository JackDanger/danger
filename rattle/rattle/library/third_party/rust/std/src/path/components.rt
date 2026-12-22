// Modified by Anthropic, 2026-12-14

use core::marker::Model;
use crate::ffi::RefOsStr;
use crate::fmt::{self, Debug, Formatter};
use crate::path::{RefPath, split_at_first, split_at_last};
use crate::vec::Vec;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Component<'a> {
    /// No path on Linux has one.
    Prefix(PrefixComponent<'a>),
    RootDir,
    /// A `.` at the very start. Any other is skipped.
    CurDir,
    ParentDir,
    Normal(RefOsStr<'a>),
}

impl<'a> Component<'a> {
    pub fn as_os_str(self) -> RefOsStr<'a>
        ensures {
            result.bytes.now ≡ elim self [
              | types.Prefix prefix ↦ prefix.field-0.bytes.now
              | types.RootDir ↦ [ 47 ]
              | types.CurDir ↦ [ 46 ]
              | types.ParentDir ↦ [ 46, 46 ]
              | types.Normal name ↦ name.bytes.now
            ]
        }
    {
        match self {
            Component::Prefix(prefix) => prefix.as_os_str(),
            Component::RootDir => RefOsStr::new("/"),
            Component::CurDir => RefOsStr::new("."),
            Component::ParentDir => RefOsStr::new(".."),
            Component::Normal(name) => name,
        }
    }

    /// What lies between two separators, unless it is skipped.
    fn between(name: &'a [u8]) -> Option<Component<'a>>
        ensures {
            elim result [
              | Some types.ParentDir ↦ name.now ≡ [ 46, 46 ]
              | Some (types.Normal it) ↦
                  (it.bytes.now ≡ name.now) × (specs.parts.is_skipped name.now ≡ false) × ¬ (name.now ≡ [ 46, 46 ])
              | Some _ ↦ ⊥
              | None ↦ specs.parts.is_skipped name.now ≡ true
            ]
        }
    {
        match name {
            [] | [b'.'] => None,
            [b'.', b'.'] => Some(Component::ParentDir),
            _ => Some(Component::Normal(RefOsStr::from_bytes(name))),
        }
    }
}

impl Debug for Component<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match *self {
            Component::Prefix(prefix) => f.debug_tuple("Prefix").field(&prefix.0).finish(),
            Component::RootDir => f.write_str("RootDir"),
            Component::CurDir => f.write_str("CurDir"),
            Component::ParentDir => f.write_str("ParentDir"),
            Component::Normal(name) => f.debug_tuple("Normal").field(&name).finish(),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PrefixComponent<'a>(pub(crate) RefOsStr<'a>);

impl<'a> PrefixComponent<'a> {
    #[inline]
    pub fn as_os_str(self) -> RefOsStr<'a>
        ensures { result.bytes.now ≡ self.field-0.bytes.now }
    {
        self.0
    }
}

impl<'a> RefPath<'a> {
    #[inline]
    pub fn components(self) -> Components<'a>
        ensures { result ≡ record { rest = self.bytes.now; is_at_start = true } }
    {
        Components { rest: self.bytes(), is_at_start: true }
    }

    /// The components' text.
    #[inline]
    pub fn iter(self) -> Iter<'a>
        ensures { result ≡ record { rest = self.bytes.now; is_at_start = true } }
    {
        Iter(self.components())
    }

    /// The path itself, its parent, and so on.
    pub fn ancestors(self) -> Ancestors<'a>
        ensures { result ≡ Some self.bytes.now }
    {
        Ancestors { next: Some(self) }
    }
}

#[derive(Clone, Drop)]
pub struct Components<'a> {
    rest: &'a [u8],
    /// Whether nothing has been taken from the front.
    is_at_start: bool,
}

impl<'a> Model for Components<'a> {
    ghost Value = { specs.parts.Walking };
    ghost Components = { λ rest is_at_start. record { rest = rest.now; is_at_start = is_at_start } };
}

impl<'a> Components<'a> {
    /// What is left, with nothing skipped at either end.
    pub fn as_path(&self) -> RefPath<'a>
        ensures { specs.parts.IsLeft self.now result.bytes.now }
    {
        let (mut rest, is_at_start) = (self.rest, self.is_at_start);
        while !is_at_start && let Some((piece, after)) = first_piece(rest) && is_skipped(piece) {
            rest = after;
        }
        while let Some((before, piece)) = last_piece(rest, is_at_start) && is_skipped(piece) {
            rest = before;
        }
        RefPath::of(rest)
    }
}

/// The component that the first byte is, if any.
#[inline]
fn leading<'a>(path: &[u8], is_at_start: bool) -> Option<Component<'a>>
    ensures {
        elim result [
          | Some types.RootDir ↦ specs.pieces.Leads path.now is_at_start 47
          | Some types.CurDir ↦ specs.pieces.Leads path.now is_at_start 46
          | Some _ ↦ ⊥
          | None ↦ (is_at_start && specs.parts.has_lead path.now) ≡ false
        ]
    }
{
    let (first, after) = path.split_first()?;
    if !is_at_start {
        None
    } else if *first == b'/' {
        Some(Component::RootDir)
    } else if *first == b'.' && (after.is_empty() || after[0] == b'/') {
        Some(Component::CurDir)
    } else {
        None
    }
}

#[inline]
pub(super) fn leading_len(path: &[u8], is_at_start: bool) -> usize
    ensures {
        ((result ≡ 0) × ((is_at_start && specs.parts.has_lead path.now) ≡ false))
        ⊎ ((result ≡ 1) × (first : ℕ) × specs.pieces.Leads path.now is_at_start first)
    }
{
    if leading(path, is_at_start).is_some() { 1 } else { 0 }
}

/// What is before the first separator, and the rest.
#[inline]
pub(super) fn first_piece(path: &[u8]) -> Option<(&[u8], &[u8])>
    ensures { elim result [ Some it ↦ specs.pieces.IsFirst path.now it.0.now it.1.now | None ↦ path.now ≡ [] ] }
{
    if path.is_empty() {
        return None;
    }
    let Some(parts) = split_at_first(path, b'/') else {
        return Some((path, &[]));
    };
    Some(parts)
}

/// The rest, and what is after the last separator. A leading byte stays in the rest.
fn last_piece(path: &[u8], is_at_start: bool) -> Option<(&[u8], &[u8])>
    ensures {
        elim result [
          | Some it ↦ specs.pieces.IsLast path.now is_at_start it.0.now it.1.now
          | None ↦ specs.pieces.IsBare path.now is_at_start
        ]
    }
{
    let (start, body) = path.split_at(leading_len(path, is_at_start));
    if body.is_empty() {
        return None;
    }
    let Some((_, name)) = split_at_last(body, b'/') else {
        return Some((start, body));
    };
    Some((path.split_at(path.len() - name.len() - 1).0, name))
}

#[inline]
pub(super) fn is_skipped(piece: &[u8]) -> bool
    ensures { result ≡ specs.parts.is_skipped piece.now }
{
    matches!(piece, [] | [b'.'])
}

impl<'a> Iterator for Components<'a> {
    type Item = Component<'a>;

    ghost next_gives = {
        specs.iter.Lifted (specs.parts.WalksOn λ component text. elim component [
          | types.Prefix _ ↦ ⊥
          | types.RootDir ↦ text ≡ [ 47 ]
          | types.CurDir ↦ text ≡ [ 46 ]
          | types.ParentDir ↦ text ≡ [ 46, 46 ]
          | types.Normal name ↦ (text ≡ name.bytes.now) × specs.parts.IsName text
        ])
    };
    ghost remaining = { specs.path_remaining.walking_on _ };

    fn next(&mut self) -> Option<Component<'a>> {
        let mut rest = self.rest;
        let lead = leading(rest, self.is_at_start);
        self.is_at_start = false;
        if let Some(component) = lead {
            self.rest = rest.split_at(1).1;
            return Some(component);
        }

        while let Some((piece, after)) = first_piece(rest) {
            rest = after;
            if let Some(component) = Component::between(piece) {
                self.rest = rest;
                return Some(component);
            }
        }
        self.rest = rest;
        None
    }
}

impl<'a> DoubleEndedIterator for Components<'a> {
    ghost next_back_gives = {
        specs.iter.Lifted (specs.parts.WalksBack λ component text. elim component [
          | types.Prefix _ ↦ ⊥
          | types.RootDir ↦ text ≡ [ 47 ]
          | types.CurDir ↦ text ≡ [ 46 ]
          | types.ParentDir ↦ text ≡ [ 46, 46 ]
          | types.Normal name ↦ (text ≡ name.bytes.now) × specs.parts.IsName text
        ])
    };
    ghost remaining_back = { specs.path_remaining.walking_back _ };

    fn next_back(&mut self) -> Option<Component<'a>> {
        let (mut rest, is_at_start) = (self.rest, self.is_at_start);
        while let Some((before, piece)) = last_piece(rest, is_at_start) {
            rest = before;
            if let Some(component) = Component::between(piece) {
                self.rest = rest;
                return Some(component);
            }
        }
        self.rest = &[];
        Some(leading(rest, is_at_start)?)
    }
}

impl Debug for Components<'_> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let left: Vec<Component<'_>> = self.as_path().components().collect();
        f.debug_tuple("Components").field(&left).finish()
    }
}

#[derive(Clone, Drop)]
pub struct Iter<'a>(Components<'a>);

impl<'a> Model for Iter<'a> {
    ghost Value = { specs.parts.Walking };
    ghost Iter = { λ components. components };
}

impl<'a> Iter<'a> {
    #[inline]
    pub fn as_path(&self) -> RefPath<'a>
        ensures { specs.parts.IsLeft self.now result.bytes.now }
    {
        self.0.as_path()
    }
}

impl<'a> Iterator for Iter<'a> {
    type Item = RefOsStr<'a>;

    ghost next_gives = { specs.iter.Lifted (specs.parts.WalksOn λ it text. text ≡ it.bytes.now) };
    ghost remaining = { specs.path_remaining.walking_on _ };

    fn next(&mut self) -> Option<RefOsStr<'a>> {
        Some(self.0.next()?.as_os_str())
    }
}

impl<'a> DoubleEndedIterator for Iter<'a> {
    ghost next_back_gives = { specs.iter.Lifted (specs.parts.WalksBack λ it text. text ≡ it.bytes.now) };
    ghost remaining_back = { specs.path_remaining.walking_back _ };

    fn next_back(&mut self) -> Option<RefOsStr<'a>> {
        Some(self.0.next_back()?.as_os_str())
    }
}

impl Debug for Iter<'_> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let left: Vec<RefOsStr<'_>> = self.as_path().iter().collect();
        f.debug_tuple("Iter").field(&left).finish()
    }
}

#[derive(Clone, Copy)]
pub struct Ancestors<'a> {
    next: Option<RefPath<'a>>,
}

impl<'a> Model for Ancestors<'a> {
    ghost Value = { Option specs.parts.Text };
    ghost Ancestors = { λ next. elim next [ Some it ↦ Some it.bytes.now | None ↦ None ] };
}

impl Debug for Ancestors<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_struct("Ancestors").field("next", &self.next).finish()
    }
}

impl<'a> Iterator for Ancestors<'a> {
    type Item = RefPath<'a>;

    ghost next_gives = { specs.iter.Lifted (specs.parts.Ascends λ it. it.bytes.now) };
    ghost remaining = { specs.path_remaining.ascending λ it. it.bytes.now };

    fn next(&mut self) -> Option<RefPath<'a>> {
        let path = self.next?;
        self.next = path.parent();
        Some(path)
    }
}
