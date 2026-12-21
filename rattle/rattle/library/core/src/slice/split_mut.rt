// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The iterators of `split.rt`, for a `&mut [T]`.

use super::MutSlice;
use super::boundaries::{after_or, first_break, first_match, last_break, last_match};
use super::parts::split_at_most_mut;
use crate::iter::Rev;
use crate::iter::FusedIterator;
use crate::marker::Model;

impl<'a, T> MutSlice<'a, T> {
    pub fn split_mut<P: FnMut(&T) -> bool>(self, is_separator: P) -> SplitMut<'a, T, P>
        ensures { result ≡ record { rest = Some self; function = is_separator } }
    {
        SplitMut { rest: Some(self), is_separator }
    }

    pub fn rsplit_mut<P: FnMut(&T) -> bool + Unconditional>(self, is_separator: P) -> RSplitMut<'a, T, P>
        ensures { result ≡ record { rest = Some self; function = is_separator } }
    {
        self.split_mut(is_separator).rev()
    }

    pub fn splitn_mut<P: FnMut(&T) -> bool>(self, count: usize, is_separator: P) -> SplitNMut<'a, T, P>
        ensures {
            result ≡ record {
                parts = record { rest = Some self; function = is_separator };
                count = count;
                is_backward = false;
            }
        }
    {
        SplitNMut { parts: self.split_mut(is_separator), count, is_backward: false }
    }

    pub fn rsplitn_mut<P: FnMut(&T) -> bool>(self, count: usize, is_separator: P) -> RSplitNMut<'a, T, P>
        ensures {
            result ≡ record {
                parts = record { rest = Some self; function = is_separator };
                count = count;
                is_backward = true;
            }
        }
    {
        SplitNMut { parts: self.split_mut(is_separator), count, is_backward: true }
    }

    pub fn split_inclusive_mut<P: FnMut(&T) -> bool>(self, is_last: P) -> SplitInclusiveMut<'a, T, P>
        ensures { result ≡ record { rest = Some self; function = is_last } }
    {
        SplitInclusiveMut { rest: Some(self), is_last }
    }

    pub fn chunk_by_mut<P: FnMut(&T, &T) -> bool>(self, are_together: P) -> ChunkByMut<'a, T, P>
        ensures { result ≡ record { rest = Some self; function = are_together } }
    {
        ChunkByMut { rest: Some(self), are_together }
    }
}

pub struct SplitMut<'a, T, P> {
    rest: Option<&'a mut [T]>,
    is_separator: P,
}

impl<'a, T, P> Model for SplitMut<'a, T, P> {
    ghost Value = { specs.splitting.Splitting (specs.MutValue (List T)) P };
    ghost SplitMut = { λ rest is_separator. record { rest = rest; function = is_separator } };
}

unsafe impl<#[may_dangle] 'a, level m, #[may_dangle] T, #[may_dangle] P: Drop<m>> Drop<m> for SplitMut<'a, T, P> {
    ghost dropped = { λ it. specs.splitting.IsAllKept it.rest × P-Drop.dropped it.function };

    fn drop(&mut self);
}

pub type RSplitMut<'a, T, P> = Rev<SplitMut<'a, T, P>>;

impl<'a, T, P: FnMut(&T) -> bool + Unconditional> Iterator for SplitMut<'a, T, P> {
    type Item = &'a mut [T];

    ghost next_gives = {
        specs.splitting.Separates specs.splitting.lent true (specs.splitting.first_match P-FnMut.post)
    };
    ghost remaining = { specs.parts_left.between_matches specs.parts_left.of_lent P-FnMut.post };

    fn next(&mut self) -> Option<&'a mut [T]> {
        let all = self.rest.take()?;
        let Some(index) = first_match(all, &mut self.is_separator) else {
            return Some(all);
        };
        let (part, rest) = around(all, index);
        self.rest = Some(rest);
        Some(part)
    }
}

impl<'a, T, P: FnMut(&T) -> bool + Unconditional> FusedIterator for SplitMut<'a, T, P> {}

impl<'a, T, P: FnMut(&T) -> bool + Unconditional> DoubleEndedIterator for SplitMut<'a, T, P> {
    ghost next_back_gives = {
        specs.splitting.Separates specs.splitting.lent false (specs.splitting.last_match P-FnMut.post)
    };
    ghost remaining_back = { specs.parts_left.between_matches_back specs.parts_left.of_lent P-FnMut.post };

    fn next_back(&mut self) -> Option<&'a mut [T]> {
        let all = self.rest.take()?;
        let Some(index) = last_match(all, all.len(), &mut self.is_separator) else {
            return Some(all);
        };
        let (rest, part) = around(all, index);
        self.rest = Some(rest);
        Some(part)
    }
}

pub struct SplitNMut<'a, T, P> {
    parts: SplitMut<'a, T, P>,
    count: usize,
    is_backward: bool,
}

impl<'a, T, P> Model for SplitNMut<'a, T, P> {
    ghost Value = { specs.splitting.SplittingAtMost (specs.MutValue (List T)) P };
    ghost SplitNMut = {
        λ parts count is_backward. record { parts = parts; count = count; is_backward = is_backward }
    };
}

unsafe impl<#[may_dangle] 'a, level m, #[may_dangle] T, #[may_dangle] P: Drop<m>> Drop<m> for SplitNMut<'a, T, P> {
    ghost dropped = { λ it. specs.splitting.IsAllKept it.parts.rest × P-Drop.dropped it.parts.function };

    fn drop(&mut self);
}

pub type RSplitNMut<'a, T, P> = SplitNMut<'a, T, P>;

impl<'a, T, P: FnMut(&T) -> bool + Unconditional> Iterator for SplitNMut<'a, T, P> {
    type Item = &'a mut [T];

    ghost next_gives = {
        specs.splitting.AtMost specs.splitting.lent
            (specs.splitting.Separates specs.splitting.lent true (specs.splitting.first_match P-FnMut.post))
            (specs.splitting.Separates specs.splitting.lent false (specs.splitting.last_match P-FnMut.post))
    };
    ghost remaining = {
        specs.parts_left.counting_down specs.splitting.lent
            (specs.splitting.Separates specs.splitting.lent true (specs.splitting.first_match P-FnMut.post))
            (specs.splitting.Separates specs.splitting.lent false (specs.splitting.last_match P-FnMut.post))
    };

    fn next(&mut self) -> Option<&'a mut [T]> {
        self.count = self.count.checked_sub(1)?;
        if self.count == 0 {
            return self.parts.rest.take();
        }
        if self.is_backward {
            return self.parts.next_back();
        }
        self.parts.next()
    }
}

impl<'a, T, P: FnMut(&T) -> bool + Unconditional> FusedIterator for SplitNMut<'a, T, P> {}

pub struct SplitInclusiveMut<'a, T, P> {
    rest: Option<&'a mut [T]>,
    is_last: P,
}

impl<'a, T, P> Model for SplitInclusiveMut<'a, T, P> {
    ghost Value = { specs.splitting.Splitting (specs.MutValue (List T)) P };
    ghost SplitInclusiveMut = { λ rest is_last. record { rest = rest; function = is_last } };
}

unsafe impl<#[may_dangle] 'a, level m, #[may_dangle] T, #[may_dangle] P: Drop<m>> Drop<m> for SplitInclusiveMut<'a, T, P> {
    ghost dropped = { λ it. specs.splitting.IsAllKept it.rest × P-Drop.dropped it.function };

    fn drop(&mut self);
}

impl<'a, T, P: FnMut(&T) -> bool + Unconditional> Iterator for SplitInclusiveMut<'a, T, P> {
    type Item = &'a mut [T];

    ghost next_gives = {
        specs.splitting.Groups specs.splitting.lent true (specs.splitting.first_match P-FnMut.post)
    };
    ghost remaining = { specs.parts_left.through_matches specs.parts_left.of_lent P-FnMut.post };

    fn next(&mut self) -> Option<&'a mut [T]> {
        let all = self.rest.take()?;
        let len = all.len();
        if len == 0 {
            return None;
        }
        let end = after_or(len, first_match(all, &mut self.is_last), len);
        let (part, rest) = split_at_most_mut(all, end);
        self.rest = Some(rest);
        Some(part)
    }
}

impl<'a, T, P: FnMut(&T) -> bool + Unconditional> FusedIterator for SplitInclusiveMut<'a, T, P> {}

impl<'a, T, P: FnMut(&T) -> bool + Unconditional> DoubleEndedIterator for SplitInclusiveMut<'a, T, P> {
    ghost next_back_gives = {
        specs.splitting.Groups specs.splitting.lent false (specs.splitting.last_match_before_end P-FnMut.post)
    };
    ghost remaining_back = { specs.parts_left.through_matches_back specs.parts_left.of_lent P-FnMut.post };

    fn next_back(&mut self) -> Option<&'a mut [T]> {
        let all = self.rest.take()?;
        let len = all.len();
        if len == 0 {
            return None;
        }
        let start = after_or(0, last_match(all, len - 1, &mut self.is_last), len);
        let (rest, part) = split_at_most_mut(all, start);
        self.rest = Some(rest);
        Some(part)
    }
}

pub struct ChunkByMut<'a, T, P> {
    rest: Option<&'a mut [T]>,
    are_together: P,
}

impl<'a, T, P> Model for ChunkByMut<'a, T, P> {
    ghost Value = { specs.splitting.Splitting (specs.MutValue (List T)) P };
    ghost ChunkByMut = { λ rest are_together. record { rest = rest; function = are_together } };
}

unsafe impl<#[may_dangle] 'a, level m, #[may_dangle] T, #[may_dangle] P: Drop<m>> Drop<m> for ChunkByMut<'a, T, P> {
    ghost dropped = { λ it. specs.splitting.IsAllKept it.rest × P-Drop.dropped it.function };

    fn drop(&mut self);
}

impl<'a, T, P: FnMut(&T, &T) -> bool + Unconditional> Iterator for ChunkByMut<'a, T, P> {
    type Item = &'a mut [T];

    ghost next_gives = {
        specs.splitting.Groups specs.splitting.lent true (specs.splitting.first_break P-FnMut.post)
    };
    ghost remaining = { specs.parts_left.between_breaks specs.parts_left.of_lent P-FnMut.post };

    fn next(&mut self) -> Option<&'a mut [T]> {
        let all = self.rest.take()?;
        let len = all.len();
        if len == 0 {
            return None;
        }
        let end = after_or(len, first_break(all, &mut self.are_together), len);
        let (part, rest) = split_at_most_mut(all, end);
        self.rest = Some(rest);
        Some(part)
    }
}

impl<'a, T, P: FnMut(&T, &T) -> bool + Unconditional> FusedIterator for ChunkByMut<'a, T, P> {}

impl<'a, T, P: FnMut(&T, &T) -> bool + Unconditional> DoubleEndedIterator for ChunkByMut<'a, T, P> {
    ghost next_back_gives = {
        specs.splitting.Groups specs.splitting.lent false (specs.splitting.last_break P-FnMut.post)
    };
    ghost remaining_back = { specs.parts_left.between_breaks_back specs.parts_left.of_lent P-FnMut.post };

    fn next_back(&mut self) -> Option<&'a mut [T]> {
        let all = self.rest.take()?;
        let len = all.len();
        if len == 0 {
            return None;
        }
        let start = after_or(0, last_break(all, &mut self.are_together), len);
        let (rest, part) = split_at_most_mut(all, start);
        self.rest = Some(rest);
        Some(part)
    }
}

fn around<'a, T>(items: &'a mut [T], index: usize) -> (&'a mut [T], &'a mut [T])
    ensures { (specs.splitting.lent).AreAround items index result.0 result.1 }
{
    let (before, rest) = split_at_most_mut(items, index);
    (before, split_at_most_mut(rest, 1).1)
}
