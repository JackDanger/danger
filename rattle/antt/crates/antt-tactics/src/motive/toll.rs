// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The price of a search for tied occurrences, in checks: as many as it would take to mend each refused part by trial, though `tied` finds the cure directly.
//! So a large and tangled goal runs out of steps early, and `rw` goes on to read the calls as they are written, which leaves the shorter goal.

/// A part of the goal that the type check refused, and how it was mended. Occurrences go by their numbers.
pub(super) struct Mended {
    /// the free occurrences in it, and how many in it were tied already
    pub shows: Vec<u32>,
    pub tied_before: u64,
    /// each of the two values that were compared holds an occurrence
    pub on_both_sides: bool,
    /// the cure: pairs that have to move together, and those that have to be the term
    pub joined: Vec<[u32; 2]>,
    pub tied: Vec<u32>,
}

pub(super) struct Toll {
    /// each with a mark: its occurrences may no longer be joined on trust
    parts: Vec<(Mended, bool)>,
    /// for each occurrence, another of its group, or itself if it stands for the group; and for each group, the parts that joined it on trust
    with: Vec<u32>,
    trusted: Vec<Vec<usize>>,
}

impl Toll {
    pub fn new(n: u32) -> Toll {
        Toll {
            parts: Vec::new(),
            with: (0..n).collect(),
            trusted: vec![Vec::new(); n as usize],
        }
    }

    /// The checks for one more part. A part with occurrences on both sides first joins them all on trust. If such a group turns out to be tied, all parts
    /// are priced again from the first, and those that joined it try each way of grouping. Each new start marks a part, so this ends.
    /// `goes_on`: some occurrence is still free; else there is nothing to begin again for.
    pub fn of(&mut self, part: Mended, goes_on: bool) -> u64 {
        self.parts.push((part, false));
        let (mut all, mut from) = (0u64, self.parts.len() - 1);
        while from < self.parts.len() {
            let (checks, wrong) = self.trial(from);
            all = all.saturating_add(checks);
            from += 1;
            if goes_on && !wrong.is_empty() {
                wrong.into_iter().for_each(|k| self.parts[k].1 = true);
                (self.with.iter_mut().zip(0..)).for_each(|(it, k)| *it = k);
                self.trusted.iter_mut().for_each(Vec::clear);
                from = 0;
            }
        }
        all
    }

    fn group(&self, mut k: u32) -> u32 {
        while self.with[k as usize] != k {
            k = self.with[k as usize];
        }
        k
    }

    fn groups(&self, all: &[u32]) -> Vec<u32> {
        let mut all = Vec::from_iter(all.iter().map(|&k| self.group(k)));
        all.sort_unstable();
        all.dedup();
        all
    }

    /// Makes one group of the two; false if they were one already.
    fn joins(&mut self, [j, k]: [u32; 2]) -> bool {
        let [j, k] = [j, k].map(|it| self.group(it) as usize);
        self.with[j.max(k)] = j.min(k) as u32;
        if j != k {
            let more = std::mem::take(&mut self.trusted[j.max(k)]);
            self.trusted[j.min(k)].extend(more);
        }
        j != k
    }

    /// The checks for part number `at`, and the parts, perhaps itself, whose trust it shows to be wrong.
    fn trial(&mut self, at: usize) -> (u64, Vec<usize>) {
        let (part, by_ways) = &self.parts[at];
        let (shown, tied) = (self.groups(&part.shows), self.groups(&part.tied));
        let wrong = tied.iter().flat_map(|&k| &self.trusted[k as usize]);
        let wrong = Vec::from_iter(wrong.copied());
        if !part.on_both_sides {
            return (shown.len() as u64 + part.tied_before + 3, wrong);
        }
        let apart = |&[j, k]: &[u32; 2]| self.group(j) != self.group(k);
        if tied.is_empty() && !part.joined.iter().any(apart) {
            return (0, wrong);
        }
        if part.tied_before > 0 && !by_ways {
            // (joined to a tied occurrence, all of them would be tied)
            let all = shown.iter().flat_map(|&k| &self.trusted[k as usize]);
            return (2, all.copied().chain([at]).collect());
        }
        let (by_ways, joined) = (*by_ways || !tied.is_empty(), part.joined.clone());
        let joins = joined.into_iter().filter(|&it| self.joins(it)).count();
        if by_ways {
            return (ways(shown.len(), tied.len() + joins), wrong);
        }
        (shown.iter()).for_each(|&k| _ = self.joins([shown[0], k]));
        let group = self.group(shown[0]);
        self.trusted[group as usize].push(at);
        (2, wrong)
    }
}

/// The number of ways to divide `m` groups and the term into classes, with at most `steps` fewer classes than the `m + 1` things.
fn ways(m: usize, steps: usize) -> u64 {
    // (row[j]: the ways to divide n things into n - j classes)
    let mut row = vec![0u64; steps + 1];
    row[0] = 1;
    for n in 2..=m + 1 {
        for j in (1..=steps.min(n - 1)).rev() {
            row[j] = row[j].saturating_add(row[j - 1].saturating_mul((n - j) as u64));
        }
    }
    row.into_iter().fold(0, u64::saturating_add)
}
