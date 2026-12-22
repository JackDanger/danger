// Modified by Anthropic, 2026-12-14

//! Iterating over a pattern's matches, and over what lies between them.

use crate::iter::FusedIterator;
use crate::marker::Model;
use super::RefStr;
use super::pattern::{OneChar, Pattern};
use super::search::Match;

/// The trait's loop, which is proved to end for each of these iterators.
macro_rules! count_parts {
    ($parts:ident) => {{
        let mut count = 0;
        while let Some(_part) = $parts.next() {
            count = crate::intrinsics::wrapping_add(count, 1);
        }
        count
    }};
}

pub(super) use count_parts;

impl<'a> RefStr<'a> {
    pub fn matches<P: Pattern>(self, pattern: P) -> Matches<'a, P>
        ensures { result ≡ specs.split.searching self.now pattern }
    {
        Matches { rest: self, pattern, skipped: 0 }
    }

    pub fn split<P: Pattern>(self, pattern: P) -> Split<'a, P>
        ensures { result ≡ Some (specs.split.searching self.now pattern) }
    {
        Split { matches: self.matches(pattern), is_finished: false }
    }

    #[inline]
    pub fn split_whitespace(self) -> SplitWhitespace<'a>
        ensures { result ≡ self.now }
    {
        SplitWhitespace { rest: self }
    }

    #[inline]
    pub fn lines(self) -> Lines<'a>
        ensures { result ≡ self.now }
    {
        Lines { rest: self }
    }
}

impl<'a> RefStr<'a> {
    /// The last match, or the last that ends before the last character.
    pub(super) fn last_match_skipping<P: Pattern>(self, pattern: &mut P, skips_last: bool) -> Option<Match<'a>>
        ensures {
            let before = specs.split.searching self.now pattern.old in
            let after = λ (rest : List ℕ). specs.split.searching rest pattern.new in
            let finds = specs.split.FindsLast P-Pattern.prefix_gives P-Pattern.suffix_gives (cond skips_last 1 0) in
            elim result [
              | Some it ↦ finds before (specs.split.found it.after.now it.text.now) (after it.before.now)
              | None ↦ finds before None (after self.now)
            ]
        }
    {
        if !skips_last {
            return Some(self.last_match(pattern)?);
        }
        let (last, searched) = self.split_last_char();
        last?;
        let found = searched.last_match(pattern)?;
        let after = self.cut(searched.len() - found.after.len()).1;
        Some(Match { before: found.before, text: found.text, after })
    }
}

#[derive(Clone, Drop)]
pub struct Matches<'a, P> {
    pub(super) rest: &'a str,
    pub(super) pattern: P,

    /// This is 1 after an empty match, so that the next search doesn't find it again.
    pub(super) skipped: usize,
}

impl<'a, P> Model for Matches<'a, P> {
    ghost Value = { specs.split.Searching P };
    ghost Matches = { λ rest pattern skipped. record { rest = rest.now; pattern = pattern; skipped = skipped } };
}

impl<'a, P: Pattern> Matches<'a, P> {
    #[inline]
    pub(super) fn take_first(&mut self) -> Option<Match<'a>>
        ensures takes {
            specs.split.Onward (specs.split.FindsFirst P-Pattern.prefix_gives P-Pattern.suffix_gives) self.old
                (elim result [ Some it ↦ specs.split.found it.before.now it.text.now | None ↦ None ]) self.new
        }
        ensures after {
            (it : _) → result ≡ Some it → (it.after.now ≡ self.new.rest) × (specs.str.is_utf8 it.after.now ≡ true)
        }
    {
        let found = self.rest.first_match(&mut self.pattern, self.skipped)?;
        self.rest = found.after;
        self.skipped = found.text.is_empty() as usize;
        Some(found)
    }

    #[inline]
    pub(super) fn take_last(&mut self) -> Option<Match<'a>>
        ensures {
            specs.split.Backward (specs.split.FindsLast P-Pattern.prefix_gives P-Pattern.suffix_gives) self.old
                (elim result [ Some it ↦ specs.split.found it.after.now it.text.now | None ↦ None ]) self.new
        }
    {
        let found = self.rest.last_match_skipping(&mut self.pattern, false)?;
        self.rest = found.before;
        Some(found)
    }
}

impl<'a, P: Pattern> Iterator for Matches<'a, P> {
    type Item = &'a str;

    ghost next_gives = {
        specs.iter.Lifted (specs.split.YieldsMatch
            (specs.split.Onward (specs.split.FindsFirst P-Pattern.prefix_gives P-Pattern.suffix_gives)))
    };
    ghost remaining = {
        specs.text_left.matching
            (specs.text_left.first_advances P-Pattern.prefix_gives P-Pattern.suffix_gives)
    };

    fn next(&mut self) -> Option<&'a str> {
        let Some(found) = self.take_first() else {
            self.rest = "";
            return None;
        };
        Some(found.text)
    }

    fn count(mut self) -> usize
    where
        Self: Drop,
    {
        count_parts!(self)
    }
}

impl<'a, P: Pattern> FusedIterator for Matches<'a, P> {}

impl<'a, P: Pattern<Match = OneChar>> DoubleEndedIterator for Matches<'a, P> {
    ghost next_back_gives = {
        specs.iter.Lifted (specs.split.YieldsMatch
            (specs.split.Backward (specs.split.FindsLast P-Pattern.prefix_gives P-Pattern.suffix_gives)))
    };

    fn next_back(&mut self) -> Option<&'a str> {
        let Some(found) = self.take_last() else {
            self.rest = "";
            return None;
        };
        Some(found.text)
    }
}

#[derive(Clone, Drop)]
pub struct Split<'a, P> {
    matches: Matches<'a, P>,
    is_finished: bool,
}

impl<'a, P> Model for Split<'a, P> {
    ghost Value = { specs.split.Splitting P };
    ghost Split = { λ matches is_finished. cond is_finished None (Some matches) };
}

impl<'a, P: Pattern> Split<'a, P> {
    /// The text that it has yet to split.
    pub(super) fn rest(&self) -> Option<&'a str>
        ensures { result ≡ None ↔ self.now ≡ None }
    {
        if self.is_finished { None } else { Some(self.matches.rest) }
    }

    pub(super) fn take_rest(&mut self) -> Option<&'a str>
        ensures { specs.split.YieldsRest self.old result self.new }
    {
        if self.is_finished {
            return None;
        }
        self.is_finished = true;
        Some(self.matches.rest)
    }
}

impl<'a, P: Pattern> Iterator for Split<'a, P> {
    type Item = &'a str;

    ghost next_gives = {
        specs.iter.Lifted (specs.split.YieldsPart
            (specs.split.Onward (specs.split.FindsFirst P-Pattern.prefix_gives P-Pattern.suffix_gives)))
    };
    ghost remaining = {
        specs.text_left.splitting
            (specs.text_left.first_advances P-Pattern.prefix_gives P-Pattern.suffix_gives)
    };

    fn next(&mut self) -> Option<&'a str> {
        if self.is_finished {
            return None;
        }
        match self.matches.take_first() {
            Some(found) => Some(found.before),
            None => self.take_rest(),
        }
    }

    fn count(mut self) -> usize
    where
        Self: Drop,
    {
        count_parts!(self)
    }
}

impl<'a, P: Pattern> FusedIterator for Split<'a, P> {}

impl<'a, P: Pattern<Match = OneChar>> DoubleEndedIterator for Split<'a, P> {
    ghost next_back_gives = {
        specs.iter.Lifted (specs.split.YieldsPart
            (specs.split.Backward (specs.split.FindsLast P-Pattern.prefix_gives P-Pattern.suffix_gives)))
    };

    fn next_back(&mut self) -> Option<&'a str> {
        if self.is_finished {
            return None;
        }
        match self.matches.take_last() {
            Some(found) => Some(found.after),
            None => self.take_rest(),
        }
    }
}

/// A contract sees the bytes that are left.
#[derive(Clone, Drop)]
pub struct SplitWhitespace<'a> {
    rest: &'a str,
}

impl<'a> Model for SplitWhitespace<'a> {
    ghost Value = { List ℕ };
    ghost SplitWhitespace = { λ rest. rest.now };
}

impl<'a> Iterator for SplitWhitespace<'a> {
    type Item = &'a str;

    ghost next_gives = { specs.iter.Lifted (specs.whitespace.YieldsFirstWord specs.char.is_whitespace) };
    ghost remaining = { specs.text_left.first_words specs.char.is_whitespace };

    #[inline]
    fn next(&mut self) -> Option<&'a str> {
        let (word, rest) = self.rest.split_first_word(false);
        self.rest = rest;
        word
    }

    fn count(mut self) -> usize {
        count_parts!(self)
    }
}

impl<'a> FusedIterator for SplitWhitespace<'a> {}

impl<'a> DoubleEndedIterator for SplitWhitespace<'a> {
    ghost next_back_gives = { specs.iter.Lifted (specs.whitespace.YieldsLastWord specs.char.is_whitespace) };
    ghost remaining_back = { specs.text_left.last_words specs.char.is_whitespace };

    #[inline]
    fn next_back(&mut self) -> Option<&'a str> {
        let (word, rest) = self.rest.split_last_word(false);
        self.rest = rest;
        word
    }
}

#[derive(Clone, Drop)]
pub struct Lines<'a> {
    rest: &'a str,
}

impl<'a> Model for Lines<'a> {
    ghost Value = { List ℕ };
    ghost Lines = { λ rest. rest.now };
}

impl<'a> Iterator for Lines<'a> {
    type Item = &'a str;

    ghost next_gives = { specs.iter.Lifted specs.lines.YieldsFirstLine };
    ghost remaining = { specs.text_left.first_lines };

    #[inline]
    fn next(&mut self) -> Option<&'a str> {
        if self.rest.is_empty() {
            return None;
        }
        let (line, rest) = self.rest.split_first_line();
        self.rest = rest;
        Some(line)
    }

    fn nth(&mut self, mut index: usize) -> Option<&'a str> {
        while index != 0 {
            self.next()?;
            index -= 1;
        }
        self.next()
    }

    fn count(mut self) -> usize {
        count_parts!(self)
    }
}

impl<'a> FusedIterator for Lines<'a> {}

impl<'a> DoubleEndedIterator for Lines<'a> {
    ghost next_back_gives = { specs.iter.Lifted specs.lines.YieldsLastLine };
    ghost remaining_back = { specs.text_left.last_lines };

    #[inline]
    fn next_back(&mut self) -> Option<&'a str> {
        if self.rest.is_empty() {
            return None;
        }
        let (line, rest) = self.rest.split_last_line();
        self.rest = rest;
        Some(line)
    }
}
