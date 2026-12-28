//! Processes that run the same code and never look at which one they are can be relabeled: if a
//! state is reachable, so is every state that differs only in which of them did what. The explorer
//! then keeps one state of each such orbit.
//!
//! `Model::permute` is an automorphism of the steps by the front end's analysis, and the initial
//! state is a fixed point of it, which is checked here. Predicates need no analysis: one that can
//! tell the processes apart is asked about every member of the orbit. Fairness is per process and
//! has no meaning on orbits, so a run with liveness properties is not reduced.

use super::Model;
use std::ops::Range;

pub(super) struct Symmetry {
    pub groups: Vec<Range<usize>>,
    processes: usize,
}

impl Symmetry {
    pub fn none() -> Self {
        Symmetry {
            groups: Vec::new(),
            processes: 0,
        }
    }

    pub fn of<M: Model>() -> Self {
        let init = M::init();
        let processes = M::processes(&init);
        let groups = M::interchangeable(&init)
            .into_iter()
            .filter(|group| group.len() > 1 && group.end <= processes)
            .filter(|group| {
                (group.start + 1..group.end)
                    .all(|pid| M::permute(&init, &swap(processes, pid - 1, pid)) == init)
            })
            .collect();
        Symmetry { groups, processes }
    }

    pub fn is_none(&self) -> bool {
        self.groups.is_empty()
    }

    /// The orbit's representative, and where each process went. Two states of one orbit may keep
    /// different representatives when keys collide, which costs a state and loses nothing.
    pub fn canonical<M: Model>(&self, state: M::State) -> (M::State, Vec<usize>) {
        let mut to: Vec<usize> = (0..self.processes).collect();
        let mut moved = false;
        for group in &self.groups {
            let mut order: Vec<(u64, usize)> = group
                .clone()
                .map(|pid| (M::process_key(&state, pid), pid))
                .collect();
            order.sort();
            for (slot, (_, pid)) in group.clone().zip(order) {
                to[pid] = slot;
                moved |= pid != slot;
            }
        }
        if moved {
            (M::permute(&state, &to), to)
        } else {
            (state, to)
        }
    }

    /// Calls `visit` with a relabeling for each distinct way to relabel all of `states` at once,
    /// the identity first, until it answers.
    pub fn relabelings<M: Model, T>(
        &self,
        states: &[&M::State],
        mut visit: impl FnMut(&[usize]) -> Option<T>,
    ) -> Option<T> {
        let mut alike: Vec<usize> = (0..self.processes).collect();
        for group in &self.groups {
            for pid in group.clone() {
                let same = |other: usize| {
                    states
                        .iter()
                        .all(|s| M::process_key(s, pid) == M::process_key(s, other))
                        && states
                            .iter()
                            .all(|s| M::permute(s, &swap(self.processes, pid, other)) == **s)
                };
                if let Some(first) =
                    (group.start..pid).find(|&other| alike[other] == other && same(other))
                {
                    alike[pid] = first;
                }
            }
        }
        let slots: Vec<(usize, usize)> = self
            .groups
            .iter()
            .enumerate()
            .flat_map(|(g, group)| group.clone().map(move |slot| (g, slot)))
            .collect();
        let mut to: Vec<usize> = (0..self.processes).collect();
        let mut used = vec![false; self.processes];
        self.place(&slots, &alike, &mut to, &mut used, &mut visit)
    }

    fn place<T>(
        &self,
        slots: &[(usize, usize)],
        alike: &[usize],
        to: &mut [usize],
        used: &mut [bool],
        visit: &mut impl FnMut(&[usize]) -> Option<T>,
    ) -> Option<T> {
        let Some((&(group, slot), rest)) = slots.split_first() else {
            return visit(to);
        };
        let group = self.groups[group].clone();
        let mut tried = Vec::new();
        for pid in std::iter::once(slot).chain(group.filter(|&pid| pid != slot)) {
            if used[pid] || tried.contains(&alike[pid]) {
                continue;
            }
            tried.push(alike[pid]);
            used[pid] = true;
            to[pid] = slot;
            let answer = self.place(rest, alike, to, used, visit);
            used[pid] = false;
            if answer.is_some() {
                return answer;
            }
        }
        None
    }
}

fn swap(processes: usize, a: usize, b: usize) -> Vec<usize> {
    let mut to: Vec<usize> = (0..processes).collect();
    to.swap(a, b);
    to
}

pub(super) fn is_identity(to: &[usize]) -> bool {
    to.iter().enumerate().all(|(pid, &slot)| pid == slot)
}
