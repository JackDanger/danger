// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How a check ends short of yes: a refusal is a value, a limit unwinds to the item's door.

use std::borrow::Borrow;

/// A refusal, with its kind for people.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct No(pub &'static str);

pub type Res<T = ()> = Result<T, No>;

/// Yes if `ok`, else the refusal `kind`.
#[inline]
pub fn want(ok: bool, kind: &'static str) -> Res {
    if ok { Ok(()) } else { Err(No(kind)) }
}

/// What unwinds when a limit is met; in the order of the wire.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limit {
    Bytes = 0,
    Stack = 1,
    Steps = 2,
    Body = 4,
    Rows = 5,
    Ids = 6,
    Memory = 7,
    /// an array of the machine is full, and no room has a larger one: `Rows` on the wire
    Full,
}

#[cold]
#[inline(never)]
pub fn limit(kind: Limit) -> ! {
    std::panic::resume_unwind(Box::new(kind))
}

/// A list that grows with a task: where the allocator has no more, that is a limit. Its places fit into 32 bits.
#[derive(Clone)]
pub struct Grown<T>(pub Vec<T>);

impl<T> Default for Grown<T> {
    fn default() -> Self {
        Grown(Vec::new())
    }
}

impl<T> std::ops::Deref for Grown<T> {
    type Target = Vec<T>;
    #[inline(always)]
    fn deref(&self) -> &Vec<T> {
        &self.0
    }
}

impl<T> std::ops::DerefMut for Grown<T> {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut Vec<T> {
        &mut self.0
    }
}

impl<'a, T> IntoIterator for &'a Grown<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

impl<T> Grown<T> {
    #[cold]
    fn widen(&mut self, more: usize) {
        // (it doubles at most)
        if self.0.len() + more > 1 << 31 {
            limit(Limit::Full)
        }
        (self.0.try_reserve(more)).unwrap_or_else(|_| limit(Limit::Memory));
    }

    #[inline(always)]
    pub fn push(&mut self, it: T) {
        if self.0.len() == self.0.capacity() {
            self.widen(1);
        }
        self.0.push(it);
    }

    #[inline]
    pub fn extend<I: IntoIterator<Item: Borrow<T>>>(&mut self, all: I)
    where
        T: Copy,
    {
        all.into_iter().for_each(|it| self.push(*it.borrow()));
    }

    pub fn resize(&mut self, len: usize, it: T)
    where
        T: Clone,
    {
        if len > self.0.capacity() {
            self.widen(len - self.0.len());
        }
        self.0.resize(len, it);
    }
}

/// So many of it.
pub fn filled<T: Clone>(len: usize, it: T) -> Vec<T> {
    let mut all = Grown::default();
    all.resize(len, it);
    all.0
}

/// The stack that is left unused above the floor, for what runs between two probes.
const MARGIN: usize = 1 << 18;
/// So many units of work are one step of the wire.
const A_STEP: u64 = 7;

/// Counts an item's work and watches the thread's stack.
#[derive(Default)]
pub struct Meter {
    work: u64,
    left: u64,
    /// work that is not to be spent until the cap is lifted
    withheld: u64,
    /// the same, until a trial ends
    aside: u64,
    /// how many are under way; near the limit one may have nothing set aside
    trials: u32,
    /// what the innermost may spend past the limit
    short: u64,
    /// the limit has been met
    ended: bool,
    owed: u64,
    /// what the room has cost that is held past a mark: it counts against the limit, and is no work
    rent: u64,
    floor: usize,
}

/// What was set aside for a trial, what the one around it was short of, and whether its allowance is the nearest end.
pub struct Trial {
    aside: u64,
    short: u64,
    own: bool,
}

#[inline]
pub fn stack_address() -> usize {
    let x = 0u8;
    // (address: of the stack, for its floor)
    std::ptr::from_ref(&x).addr()
}

impl Meter {
    /// `floor`: the lowest address of the stack that may be used; 0 if there is none.
    pub fn begin(&mut self, steps: u64, floor: usize) {
        self.work = steps.saturating_mul(A_STEP);
        self.floor = if floor == 0 {
            0
        } else {
            floor.saturating_add(MARGIN)
        };
        self.reset();
    }

    /// One that watches the same stack, counts for no task, and ends after so much work.
    pub fn beside(&self, work: u64) -> Meter {
        Meter {
            work,
            left: work,
            floor: self.floor,
            ..Meter::default()
        }
    }

    pub fn reset(&mut self) {
        (self.left, self.withheld, self.aside, self.owed) = (self.work, 0, 0, 0);
        (self.rent, self.trials, self.short, self.ended) = (0, 0, 0, false);
    }

    /// The next task gets an eighth; what is held back.
    pub fn narrow(&mut self) -> u64 {
        let rest = self.work - self.work / 8;
        (self.work, self.left) = (self.work - rest, 0);
        rest
    }

    pub fn widen(&mut self, rest: u64) {
        (self.work, self.left) = (self.work + rest, self.left + rest);
    }

    pub fn spent(&self) -> u64 {
        self.work - self.left - self.withheld - self.aside
    }

    #[inline(always)]
    pub fn left(&self) -> u64 {
        self.left
    }

    /// The same with the rent, in the wire's unit.
    pub fn steps(&self) -> u64 {
        self.spent().saturating_add(self.rent).div_ceil(A_STEP)
    }

    /// So many more words are held.
    pub fn rent(&mut self, words: usize) {
        self.rent += words as u64 / 4 * 3;
        if self.overdrawn() {
            limit(Limit::Steps)
        }
    }

    /// The task's limit is passed, whatever is left to a trial.
    pub fn overdrawn(&self) -> bool {
        self.rent > self.work - self.spent()
    }

    /// No more than this much from now on, unless a cap is set already.
    pub fn cap(&mut self, work: u64) {
        if self.withheld == 0 {
            self.withheld = self.left.saturating_sub(work);
            self.left -= self.withheld;
        }
    }

    pub fn lift(&mut self) {
        self.left += std::mem::take(&mut self.withheld);
    }

    /// Begins a trial of so much work. It ends where it would under no limit.
    pub fn set_aside(&mut self, work: u64) -> Trial {
        let outer = (self.trials > 0).then_some(self.left.saturating_add(self.short));
        let (own, short) = (outer.is_none_or(|it| work < it), self.short);
        let work = outer.map_or(work, |it| work.min(it));
        let aside = self.left.saturating_sub(work);
        (self.short, self.trials) = (work.saturating_sub(self.left), self.trials + 1);
        (self.left, self.aside) = (self.left - aside, self.aside + aside);
        Trial { aside, short, own }
    }

    /// Whether it was this trial's allowance that has run out, if steps have.
    pub fn take_back(&mut self, trial: Trial) -> bool {
        (self.left, self.aside) = (self.left + trial.aside, self.aside - trial.aside);
        (self.short, self.trials) = (trial.short, self.trials - 1);
        self.owe(0);
        trial.own && !self.ended && !self.overdrawn()
    }

    /// Work that is charged when no trial is under way.
    pub fn owe(&mut self, work: u64) {
        self.owed += work;
        if self.trials == 0 {
            let all = std::mem::take(&mut self.owed);
            self.tick(all);
        }
    }

    #[inline(always)]
    pub fn tick(&mut self, n: u64) {
        match self.left.checked_sub(n) {
            Some(left) => self.left = left,
            None => self.run_out(n),
        }
    }

    /// What was left is spent; of a trial's allowance a little at least, so that none fails for nothing, and no more, so
    /// that what is refused at sight does not count as work.
    #[cold]
    fn run_out(&mut self, wanted: u64) -> ! {
        let allowed = self.left.saturating_add(self.short);
        let cut = (self.trials > 0 && wanted > allowed).then_some(allowed.min(1 << 12));
        let left = cut.and_then(|price| self.left.checked_sub(price));
        (self.left, self.ended) = (left.unwrap_or(0), left.is_none());
        limit(Limit::Steps)
    }

    /// A numeral or a text would be too wide to be held. A trial has failed.
    #[cold]
    pub fn too_wide(&mut self) -> ! {
        if self.trials > 0 {
            self.run_out(u64::MAX)
        }
        limit(Limit::Bytes)
    }

    /// For so many words that are read or moved.
    #[inline(always)]
    pub fn words(&mut self, n: usize) {
        self.tick(n as u64 / 64);
    }

    /// For so many things that are each made or looked up, of which a few come with the step that asks.
    #[inline(always)]
    pub fn many(&mut self, n: usize) {
        self.tick(n.saturating_sub(16) as u64);
    }

    /// So many in the wire's unit.
    pub fn tick_steps(&mut self, n: u64) {
        self.tick(n.saturating_mul(A_STEP));
    }

    /// Asked by every function that recurses.
    #[inline(always)]
    pub fn probe(&self) {
        if stack_address() < self.floor {
            limit(Limit::Stack)
        }
    }
}

#[cfg(all(test, target_pointer_width = "64"))]
mod tests {
    use super::*;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    #[test]
    fn no_list_passes_32_bits() {
        let full = |work: &mut dyn FnMut()| {
            let met = catch_unwind(AssertUnwindSafe(work));
            met.is_err_and(|it| it.downcast_ref() == Some(&Limit::Full))
        };
        // (zeros that are not touched take no memory)
        let mut list = Grown(vec![0u8; (1 << 31) - 1]);
        list.push(1);
        assert!(list.capacity() >> 32 == 0);
        list = Grown(vec![0; 1 << 31]);
        assert!(full(&mut || list.push(1)) && full(&mut || list.extend([1])));
        assert!(full(&mut || list.resize((1 << 31) + 1, 1)) && list.len() == 1 << 31);
    }
}
