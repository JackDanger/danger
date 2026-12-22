// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Goals or operators that are stuck. Each sleeps until one of its unknowns changes, so that a long
//! body doesn't try all of them at every call. Those that wake are tried in their old order.

use crate::context::Context;
use base::SmallVec;
use std::collections::BTreeSet;
use types::UnknownKind;

/// What an unknown is to a sleeper.
#[derive(Clone, Copy)]
pub(crate) enum Role {
    /// It could be any type, so becoming a number is a change too.
    Open,
    Number,
    /// The associated type that a goal asks for. This wakes nobody.
    Sought,
}

impl Role {
    pub(crate) fn of(kind: Option<UnknownKind>) -> Role {
        match kind {
            Some(UnknownKind::Any) => Role::Open,
            _ => Role::Number,
        }
    }
}

/// They are numbered in the order in which they came.
#[derive(Drop)]
pub(crate) struct Sleepers {
    is_done: Vec<bool>,
    awake: BTreeSet<usize>,
    /// The latest link of each unknown in each role.
    latest: Vec<Option<usize>>,
    /// A sleeper, and the link before.
    links: Vec<(usize, Option<usize>)>,
    /// How many of the inference's changes have been heeded.
    heeded: usize,
}

impl Sleepers {
    #[inline]
    pub(crate) fn new() -> Self {
        Sleepers {
            is_done: Vec::new(),
            awake: BTreeSet::new(),
            latest: Vec::new(),
            links: Vec::new(),
            heeded: 0,
        }
    }

    /// Those that are done count too.
    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.is_done.len()
    }

    pub(crate) fn is_done(&self, id: usize) -> bool {
        matches!(self.is_done.get(id), Some(&true))
    }

    /// The caller then wakes it, or says what it waits for.
    pub(crate) fn add(&mut self) -> usize {
        let id = self.is_done.len();
        self.is_done.push(false);
        id
    }

    pub(crate) fn finish(&mut self, id: usize) {
        self.sleep(id);
        if id < self.is_done.len() {
            self.is_done[id] = true;
        }
    }

    fn sleep(&mut self, id: usize) {
        self.awake.remove(&id);
    }

    pub(crate) fn wake(&mut self, id: usize) {
        if !self.is_done(id) {
            self.awake.insert(id);
        }
    }

    pub(crate) fn wake_all(&mut self) {
        for id in 0..self.len() {
            self.wake(id);
        }
    }

    pub(crate) fn wait_for(&mut self, cx: &Context<'_>, id: usize, unknowns: &[(u32, Role)]) {
        if self.links.is_empty() {
            self.heeded = cx.change_count();
        }
        self.sleep(id);
        for &(unknown, role) in unknowns {
            self.link(id, key(unknown, role));
        }
    }

    fn link(&mut self, id: usize, key: usize) {
        if self.latest.len() <= key {
            self.latest.resize(key.saturating_add(1), None);
        }
        if key < self.latest.len() {
            let (before, own) = (self.latest[key], self.links.len());
            self.links.push((id, before));
            self.latest[key] = Some(own);
        }
    }

    /// The first from `start` on.
    #[inline]
    pub(crate) fn next_awake(&mut self, cx: &Context<'_>, start: usize) -> Option<usize> {
        if start >= self.len() {
            return None;
        }
        self.heed(cx);
        self.first_awake(start)
    }

    fn first_awake(&self, start: usize) -> Option<usize> {
        self.awake.range(start..).next().copied()
    }

    fn heed(&mut self, cx: &Context<'_>) {
        while let Some((set, narrowed)) = cx.change(self.heeded) {
            self.heeded = self.heeded.saturating_add(1);
            self.wake_on(key(set, Role::Open));
            self.wake_on(key(set, Role::Number));
            if let Some(other) = narrowed {
                self.wake_on(key(other, Role::Open));
            }
        }
    }

    fn wake_on(&mut self, key: usize) {
        if key >= self.latest.len() {
            return;
        }
        let mut link = self.latest[key];
        self.latest[key] = None;
        while let Some((id, before)) = self.follow(link) {
            self.wake(id);
            link = before;
        }
    }

    /// Those that wait for an unknown that could be any type.
    pub(crate) fn waiting_for(&self, unknown: u32) -> SmallVec<usize> {
        self.waiting_as(unknown, Role::Open)
    }

    pub(crate) fn waiting_as(&self, unknown: u32, role: Role) -> SmallVec<usize> {
        let (mut found, mut link) = (SmallVec::new(), self.latest_of(unknown, role));
        while let Some((id, before)) = self.follow(link) {
            if !self.is_done(id) {
                found.push(id);
            }
            link = before;
        }
        found
    }

    pub(crate) fn is_sought(&self, unknown: u32) -> bool {
        let mut link = self.latest_of(unknown, Role::Sought);
        while let Some((id, before)) = self.follow(link) {
            if !self.is_done(id) {
                return true;
            }
            link = before;
        }
        false
    }

    fn latest_of(&self, unknown: u32, role: Role) -> Option<usize> {
        *self.latest.get(key(unknown, role))?
    }

    fn follow(&self, link: Option<usize>) -> Option<(usize, Option<usize>)> {
        self.links.get(link?).copied()
    }
}

fn key(unknown: u32, role: Role) -> usize {
    let offset = match role {
        Role::Open => 0,
        Role::Number => 1,
        Role::Sought => 2,
    };
    (unknown as usize).saturating_mul(3).saturating_add(offset)
}
