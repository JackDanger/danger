// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Counts for a function that has changed since training. Its blocks take those of the old blocks with
//! the same marks, and the others get what flows to them. A look-up that misses loses a hint.

ghost { from Rattle.wide_low.specs.Grown use Sized };

use super::marks::MARKS;
use super::{bits_of, least_runs, rows};
use crate::tables::first;
use wide_x64_low::{Func, Term};

/// How far from its likely place a block's partner may be.
const REACH: usize = 8;

/// A way beside one whose count is known takes at least this part of the test's runs, as a shift.
const LEAST_PART: u32 = 4;

#[derive(Drop)]
struct Pairs<'a> {
    new: &'a [u16],
    old: &'a [u16],
    /// For each new block, its old one.
    partners: Vec<Option<usize>>,
    are_taken: Vec<bool>,
}

impl Pairs<'_> {
    fn partner(&self, new: usize) -> Option<usize> {
        *self.partners.get(new)?
    }

    /// Pairs them if both are free and have the same mark.
    fn pair(&mut self, new: usize, old: usize) -> Option<()> {
        let is_alike = self.new.get(new)? == self.old.get(old)?;
        let (partner, is_taken) = (self.partners.get_mut(new)?, self.are_taken.get_mut(old)?);
        if !is_alike || partner.is_some() || *is_taken {
            return None;
        }
        (*partner, *is_taken) = (Some(old), true);
        Some(())
    }

    /// Pairs the blocks whose mark no other free block has.
    fn pair_alone(&mut self) {
        let mut seen = vec![(0u8, 0u8, 0usize); MARKS];
        for (old, (&mark, &is_taken)) in self.old.iter().zip(&self.are_taken).enumerate() {
            if !is_taken
                && let Some(it) = seen.get_mut(mark as usize)
            {
                *it = (it.0.saturating_add(1), 0, old);
            }
        }
        for (&mark, partner) in self.new.iter().zip(&self.partners) {
            if partner.is_none()
                && let Some(it) = seen.get_mut(mark as usize)
            {
                it.1 = it.1.saturating_add(1);
            }
        }
        for new in 0..self.new.len() {
            if let Some(&mark) = self.new.get(new)
                && let Some(&(1, 1, old)) = seen.get(mark as usize)
            {
                self.pair(new, old);
            }
        }
    }

    /// Pairs the neighbors of pairs.
    fn pair_beside(&mut self) {
        for new in 0..self.new.len() {
            if let Some(old) = self.partner(new) {
                self.pair(new + 1, old.saturating_add(1));
            }
        }
        for new in (0..self.new.len()).rev() {
            if let Some(old) = self.partner(new) {
                self.pair(new.saturating_sub(1), old.saturating_sub(1));
            }
        }
    }

    /// Looks around the place that is as far from the last pair.
    fn pair_near(&mut self) {
        let mut likely = 0usize;
        for new in 0..self.new.len() {
            for by in 0..REACH {
                self.pair(new, likely.saturating_add(by));
                self.pair(new, likely.saturating_sub(by));
            }
            likely = self.partner(new).unwrap_or(likely).saturating_add(1);
        }
    }
}

/// The count of each new block's partner. There are none if less than half of the runs find a place.
fn found(new: &[u16], old: &[u16], counts: &[u8]) -> Option<Vec<Option<u8>>> {
    let mut pairs = Pairs {
        new,
        old,
        partners: vec![None; new.len()],
        are_taken: vec![false; old.len()],
    };
    *pairs.partners.get_mut(0)? = Some(0);
    *pairs.are_taken.get_mut(0)? = true;
    for _ in 0..2 {
        pairs.pair_alone();
        pairs.pair_beside();
    }
    pairs.pair_near();
    pairs.pair_beside();

    let (mut kept, mut lost) = (0u64, 0u64);
    for (&count, &is_taken) in counts.iter().zip(&pairs.are_taken) {
        let sum = if is_taken { &mut kept } else { &mut lost };
        *sum = sum.saturating_add(least_runs(count));
    }
    let count_at = |old: usize| counts.get(old).copied();
    (kept >= lost).then(|| pairs.partners.iter().map(|it| count_at((*it)?)).collect())
}

/// The blocks to which this end leads, each once if its cases are neighbors.
fn ways(f: &Func, term: Term, out: &mut Vec<usize>) {
    out.clear();
    match term {
        Term::Jmp { to } => out.push(to.id as usize),
        Term::Jcc { yes, no, .. } | Term::JccEither { yes, no, .. } => {
            out.push(yes.id as usize);
            out.push(no.id as usize);
        }
        Term::Table { cases, .. } => {
            for case in rows(&f.cases, cases).unwrap_or(&[]) {
                if out.last() != Some(&(case.to.id as usize)) {
                    out.push(case.to.id as usize);
                }
            }
        }
        Term::Ret | Term::Trap => {}
    }
}

/// A block never runs if it traps, or leads only to blocks that never ran.
fn find_dead_ends(f: &Func, known: &mut [Option<u8>])
    requires { Sized f.now }
{
    let mut next = Vec::new();
    for (b, block) in first(&f.blocks, f.nblocks).iter().enumerate().rev() {
        ways(f, block.term, &mut next);
        let never = |to: &usize| known.get(*to) == Some(&Some(0));
        let is_dead = !matches!(block.term, Term::Ret) && next.iter().all(never);
        if is_dead
            && let Some(own) = known.get_mut(b)
            && own.is_none()
        {
            *own = Some(0);
        }
    }
}

/// What each way with no count gets of a block's runs. A count stands for up to twice its least runs.
fn share(count: u8, next: &[usize], known: &[Option<u8>]) -> u64 {
    let runs = least_runs(count);
    let (mut left, mut open) = (runs.saturating_add(runs / 2), 0u64);
    for &to in next {
        match known.get(to) {
            Some(&Some(count)) => left = left.saturating_sub(least_runs(count)),
            _ => open = open.saturating_add(1),
        }
    }
    if open == next.len() as u64 {
        runs / open.max(1)
    } else {
        (left / open.max(1)).min(runs).max(runs >> LEAST_PART)
    }
}

/// The second round has what comes back around loops.
fn flow(f: &Func, known: &[Option<u8>]) -> Vec<u8>
    requires { Sized f.now }
{
    let (mut counts, mut next) = (Vec::new(), Vec::new());
    let mut returned = vec![0u64; known.len()];
    for _ in 0..2 {
        let mut brought = std::mem::replace(&mut returned, vec![0u64; known.len()]);
        counts.clear();
        for (b, block) in first(&f.blocks, f.nblocks).iter().enumerate() {
            let guess = bits_of(brought.get(b).copied().unwrap_or(0));
            let own = known.get(b).copied().flatten().unwrap_or(guess);
            counts.push(own);
            ways(f, block.term, &mut next);
            let each = share(own, &next, known);
            for &to in &next {
                let sums = if to > b { &mut brought } else { &mut returned };
                if let Some(sum) = sums.get_mut(to) {
                    *sum = sum.saturating_add(each);
                }
            }
        }
    }
    counts
}

/// A count for each block, or none.
pub(super) fn counts(f: &Func, new: &[u16], old: &[u16], counts: &[u8]) -> Vec<u8>
    requires { Sized f.now }
{
    let Some(mut known) = found(new, old, counts) else {
        return Vec::new();
    };
    find_dead_ends(f, &mut known);
    flow(f, &known)
}
