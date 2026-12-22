// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Along a chain of calls, as of an iterator's adapters, each witness has those of the earlier calls inside.
//! So a call may reuse the evidence that an earlier one found, with its origins.
//!
//! Two uses then have one origin where each had its own, which only adds paths. So a body that passes would
//! have passed anyway, unless a rule looked at single flows. Any other body is walked again, keeping nothing.

use crate::ids::{EvidenceId, OriginId};
use crate::origins::Holder;
use base::Id;
use limits::MAX_UNSHARED_ORIGINS;
use types::Ty;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Reuse {
    Nothing,
    /// A closure often has to be walked again, to find the bounds that it passes on.
    Large,
    All,
}

#[derive(Drop)]
pub struct Kept {
    /// Each with its first origin.
    pub types: Vec<(Ty, OriginId)>,
    /// By type, how many origins it took to find what is kept.
    origins: Vec<u32>,
    pub reuse: Reuse,
    /// Whether the flows differ from those of a walk that keeps nothing, and whether that may matter.
    pub differs: bool,
    pub is_in_doubt: bool,

    /// The first evidence that was found for the call that is being related, if one is.
    call: Option<EvidenceId>,
    has_call_reused: bool,
    has_call_opened: bool,

    /// The next origin when a lifetime was last tied to the step's other types.
    tied_before: Option<OriginId>,
    /// The first evidence that was found for the outermost witness.
    outermost: EvidenceId,
    /// Since it began: the oldest inferred origin that was assumed to outlive a
    /// placeholder, and at least as many origins as reusing has saved.
    oldest_assumed: u32,
    saved: u32,
}

impl Kept {
    pub fn new() -> Self {
        Kept {
            types: Vec::new(),
            origins: Vec::new(),
            reuse: Reuse::Nothing,
            differs: false,
            is_in_doubt: false,
            call: None,
            has_call_reused: false,
            has_call_opened: false,
            tied_before: None,
            outermost: Id::new(0),
            oldest_assumed: u32::MAX,
            saved: 0,
        }
    }

    pub fn clear(&mut self) {
        self.types.clear();
        self.origins.clear();
        self.reuse = Reuse::Nothing;
        self.differs = false;
        self.is_in_doubt = false;
        self.call = None;
        self.tied_before = None;
        self.saved = 0;
    }

    #[inline]
    pub fn enter_call(&mut self, first: EvidenceId) {
        self.call = Some(first);
        self.has_call_reused = false;
        self.has_call_opened = false;
    }

    #[inline]
    pub fn leave_call(&mut self) {
        self.call = None;
    }

    #[inline]
    pub fn enter_outermost(&mut self, first: EvidenceId) {
        self.outermost = first;
        self.oldest_assumed = u32::MAX;
        self.saved = 0;
    }

    #[inline]
    pub fn is_from_before(&self, id: EvidenceId) -> bool {
        id < self.outermost
    }

    /// It is 0 for evidence that isn't kept for later calls.
    #[inline]
    pub fn origins_of(&self, ty: Ty) -> u32 {
        match self.origins.get(ty.index() as usize) {
            Some(origins) => *origins,
            None => 0,
        }
    }

    #[inline]
    pub fn set_origins(&mut self, ty: Ty, origins: u32) {
        let index = ty.index() as usize;
        if self.origins.len() <= index {
            self.origins.resize(index + 1, 0);
        }
        self.origins[index] = origins;
    }

    /// Whether to reuse evidence that took this many origins to find. Finding it again mustn't be
    /// what reads a promise.
    pub fn reuses(&mut self, known: EvidenceId, origins: u32, may_read_promises: bool) -> bool {
        let Some(first) = self.call else {
            return false;
        };
        let is_large = origins > MAX_UNSHARED_ORIGINS;
        if !is_large && (known >= first || self.reuse == Reuse::Large) {
            return false;
        } else if self.has_call_opened || self.is_in_doubt || may_read_promises {
            // An equal part of the same witness would have shared it.
            self.differs |= known >= first;
            self.is_in_doubt |= known >= first;
            return false;
        }
        self.differs = true;
        self.has_call_reused = true;
        self.saved = self.saved.saturating_add(origins);
        true
    }

    /// After reuse, origins may be the same only here, so another walk may have to read this again.
    #[inline]
    pub fn note_recent(&mut self, ty: Ty) {
        if self.call.is_some() && self.has_call_reused {
            let origins = self.origins_of(ty);
            self.saved = self.saved.saturating_add(origins);
            self.is_in_doubt |= origins == 0;
        }
    }

    /// At least as many origins as a witness takes, which added these.
    #[inline]
    pub fn with_saved(&self, added: u32) -> u32 {
        added.saturating_add(self.saved)
    }

    /// Whether reading a witness, from this origin on, would go the same way in a later call. Under a
    /// `for<..>`, one that equal parts share isn't kept, since the call can't reuse it.
    pub fn may_keep(&self, first: OriginId, is_shared: bool) -> bool {
        self.call.is_some()
            && self.reuse != Reuse::Nothing
            && !self.is_in_doubt
            && !(is_shared && self.has_call_opened)
            && self.oldest_assumed >= first.index()
            && !matches!(self.tied_before, Some(next) if next >= first)
    }

    /// The rules for placeholders look at the step's flows one by one.
    #[inline]
    pub fn note_binder(&mut self, count: u32, holder: Holder) {
        if count > 0 && matches!(holder, Holder::Placeholder) {
            self.is_in_doubt |= self.call.is_some() && self.has_call_reused;
            self.has_call_opened = true;
        }
    }

    pub fn note_assumed(&mut self, origin: OriginId) {
        self.oldest_assumed = self.oldest_assumed.min(origin.index());
    }

    pub fn note_tied(&mut self, next: OriginId) {
        self.tied_before = Some(next);
    }
}
