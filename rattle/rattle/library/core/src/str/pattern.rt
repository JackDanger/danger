// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a text can be searched for.

use crate::slice::comparing::are_same;
use crate::marker::Unconditional;

#[lang = "pattern"]
pub trait Pattern: Drop {
    /// `OneChar` or `AnyText`.
    type Match;

    ghost prefix_gives: { Self → specs.pattern.Matcher } = { λ _ _ _. ⊤ };
    ghost suffix_gives: { Self → specs.pattern.Matcher } = { λ _ _ _. ⊤ };

    /// The length of the match that the text starts with.
    fn prefix_len(&mut self, text: &str) -> Option<usize>
        ensures gives { prefix_gives self.old text.now result }
        ensures fits { specs.pattern.FitsFront text.now result }
        ensures keeps {
            specs.pattern.Implies (prefix_gives self.new) (prefix_gives self.old)
            × specs.pattern.Implies (suffix_gives self.new) (suffix_gives self.old)
        };

    /// The length of the match that it ends with.
    fn suffix_len(&mut self, text: &str) -> Option<usize>
        ensures gives { suffix_gives self.old text.now result }
        ensures fits { specs.pattern.FitsBack text.now result }
        ensures keeps {
            specs.pattern.Implies (prefix_gives self.new) (prefix_gives self.old)
            × specs.pattern.Implies (suffix_gives self.new) (suffix_gives self.old)
        };

    /// The one character that it matches, if it is that kind of pattern.
    fn as_char(&self) -> Option<char>
        ensures {
            (c : ℕ)
            → result ≡ Some c
            → specs.pattern.Implies (specs.pattern.StartsWith (specs.utf8.encode c)) (prefix_gives self.now)
              × specs.pattern.Implies (specs.pattern.EndsWith (specs.utf8.encode c)) (suffix_gives self.now)
        };

    /// The one text that it matches. Any other kind of pattern gives the empty text.
    fn as_text(&self) -> &str
        ensures {
            0 < length result.now
              → specs.pattern.Implies (specs.pattern.StartsWith result.now) (prefix_gives self.now)
                × specs.pattern.Implies (specs.pattern.EndsWith result.now) (suffix_gives self.now)
        };
}

/// Such matches can't overlap, so a search finds the same ones from either end.
pub struct OneChar;

pub struct AnyText;

/// A text that is shorter than this is compared a byte at a time.
const SHORT: usize = 8;

impl Pattern for &str {
    type Match = AnyText;

    ghost prefix_gives = { λ needle. specs.pattern.StartsWith needle.now };
    ghost suffix_gives = { λ needle. specs.pattern.EndsWith needle.now };

    #[inline]
    fn prefix_len(&mut self, text: &str) -> Option<usize> {
        let len = self.len();
        if len < SHORT {
            return if text.bytes.starts_with(self.bytes) { Some(len) } else { None };
        }
        if text.len() < len {
            return None;
        }
        let (front, _) = text.bytes.split_at(len);
        if are_same(front, self.bytes) { Some(len) } else { None }
    }

    #[inline]
    fn suffix_len(&mut self, text: &str) -> Option<usize> {
        let len = self.len();
        if len < SHORT {
            return if text.bytes.ends_with(self.bytes) { Some(len) } else { None };
        }
        if text.len() < len {
            return None;
        }
        let (_, back) = text.bytes.split_at(text.len() - len);
        if are_same(back, self.bytes) { Some(len) } else { None }
    }

    #[inline]
    fn as_char(&self) -> Option<char> {
        None
    }

    #[inline]
    fn as_text(&self) -> &str {
        *self
    }
}

impl Pattern for &&str {
    type Match = AnyText;

    ghost prefix_gives = { λ needle. specs.pattern.StartsWith needle.now.now };
    ghost suffix_gives = { λ needle. specs.pattern.EndsWith needle.now.now };

    #[inline]
    fn prefix_len(&mut self, text: &str) -> Option<usize> {
        let mut needle = **self;
        needle.prefix_len(text)
    }

    #[inline]
    fn suffix_len(&mut self, text: &str) -> Option<usize> {
        let mut needle = **self;
        needle.suffix_len(text)
    }

    #[inline]
    fn as_char(&self) -> Option<char> {
        None
    }

    #[inline]
    fn as_text(&self) -> &str {
        **self
    }
}

impl Pattern for char {
    type Match = OneChar;

    ghost prefix_gives = { λ c. specs.pattern.EndIs specs.utf8.IsFirst λ it. it ≡ c };
    ghost suffix_gives = { λ c. specs.pattern.EndIs specs.utf8.IsLast λ it. it ≡ c };

    #[inline]
    fn prefix_len(&mut self, text: &str) -> Option<usize> {
        let first = first_of(text)?;
        len_if(first == *self, first)
    }

    #[inline]
    fn suffix_len(&mut self, text: &str) -> Option<usize> {
        let last = last_of(text)?;
        len_if(last == *self, last)
    }

    #[inline]
    fn as_char(&self) -> Option<char> {
        Some(*self)
    }

    #[inline]
    fn as_text(&self) -> &str {
        ""
    }
}

// A list of characters matches any one of them.

impl<const N: usize> Pattern for [char; N] {
    type Match = OneChar;

    ghost prefix_gives = { λ it. specs.pattern.EndIs specs.utf8.IsFirst (specs.pattern.IsAmong it) };
    ghost suffix_gives = { λ it. specs.pattern.EndIs specs.utf8.IsLast (specs.pattern.IsAmong it) };

    #[inline]
    fn prefix_len(&mut self, text: &str) -> Option<usize> {
        let first = first_of(text)?;
        len_if(self.contains(&first), first)
    }

    #[inline]
    fn suffix_len(&mut self, text: &str) -> Option<usize> {
        let last = last_of(text)?;
        len_if(self.contains(&last), last)
    }

    #[inline]
    fn as_char(&self) -> Option<char> {
        None
    }

    #[inline]
    fn as_text(&self) -> &str {
        ""
    }
}

macro_rules! any_of {
    ([$($length:ident)?] $characters:ty) => {
        impl<$(const $length: usize)?> Pattern for $characters {
            type Match = OneChar;

            ghost prefix_gives = { λ it. specs.pattern.EndIs specs.utf8.IsFirst (specs.pattern.IsAmong it.now) };
            ghost suffix_gives = { λ it. specs.pattern.EndIs specs.utf8.IsLast (specs.pattern.IsAmong it.now) };

            #[inline]
            fn prefix_len(&mut self, text: &str) -> Option<usize> {
                let first = first_of(text)?;
                len_if(self.contains(&first), first)
            }

            #[inline]
            fn suffix_len(&mut self, text: &str) -> Option<usize> {
                let last = last_of(text)?;
                len_if(self.contains(&last), last)
            }

            #[inline]
            fn as_char(&self) -> Option<char> {
                None
            }

            #[inline]
            fn as_text(&self) -> &str {
                ""
            }
        }
    };
}

any_of!([] &[char]);
any_of!([N] &[char; N]);

/// This serves each type that has no impl of its own.
#[lang = "pattern_for_closure"]
impl<F: FnMut(char) -> bool + Unconditional + Drop> Pattern for F {
    type Match = OneChar;

    #[inline]
    fn prefix_len(&mut self, text: &str) -> Option<usize> {
        let first = first_of(text)?;
        len_if(self(first), first)
    }

    #[inline]
    fn suffix_len(&mut self, text: &str) -> Option<usize> {
        let last = last_of(text)?;
        len_if(self(last), last)
    }

    #[inline]
    fn as_char(&self) -> Option<char> {
        None
    }

    #[inline]
    fn as_text(&self) -> &str {
        ""
    }
}

#[inline]
fn first_of(text: &str) -> Option<char>
    ensures takes { specs.utf8.Takes specs.utf8.IsFirst text.now result (drop (specs.utf8.width result) text.now) }
    ensures only { (c : ℕ) (rest : List ℕ) → specs.utf8.IsFirst text.now c rest → result ≡ Some c }
    ensures fits { (c : ℕ) → result ≡ Some c → specs.pattern.FitsFront text.now (Some (length (specs.utf8.encode c))) }
{
    text.first_char()
}

#[inline]
fn last_of(text: &str) -> Option<char>
    ensures takes {
        specs.utf8.Takes specs.utf8.IsLast text.now result (specs.pattern.drop_last (specs.utf8.width result) text.now)
    }
    ensures only { (c : ℕ) (rest : List ℕ) → specs.utf8.IsLast text.now c rest → result ≡ Some c }
    ensures fits { (c : ℕ) → result ≡ Some c → specs.pattern.FitsBack text.now (Some (length (specs.utf8.encode c))) }
{
    text.last_char()
}

#[inline]
fn len_if(matches: bool, character: char) -> Option<usize>
    ensures { result ≡ cond matches (Some (length (specs.utf8.encode character))) None }
{
    if matches { Some(character.len_utf8()) } else { None }
}
