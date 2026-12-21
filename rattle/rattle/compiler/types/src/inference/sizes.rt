// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How large a type is, against the limits and against another type.

ghost { from Rattle.types.specs.Table use Has };

use crate::Ty;
use crate::inference::unknowns::unknown_at;
use crate::inference::{Inference, Survey};
use limits::EffortConfig;
use walk::Preorder;

impl Inference {
    /// It calls `give_up` if the type is too large.
    pub fn is_too_large(&self, ty: Ty, limits: &EffortConfig) -> bool
        requires { Has self.now.table ty }
    {
        self.survey(ty, limits) == Survey::TooLarge
    }

    /// It calls `give_up` if the type is too large.
    #[inline]
    pub fn survey(&self, ty: Ty, limits: &EffortConfig) -> Survey
        requires { Has self.now.table ty }
    {
        match self.survey_within(ty, limits.max_type_size()) {
            Survey::TooLarge => self.survey_large(ty, limits),
            found => found,
        }
    }

    /// Each witness that a type holds repeats the type's arguments, so a nest of such types is
    /// exponentially larger than it reads. Those witnesses get the larger limit.
    #[cold]
    fn survey_large(&self, ty: Ty, limits: &EffortConfig) -> Survey
        requires { Has self.now.table ty }
    {
        let found = if self.fits_without_witnesses(ty, limits.max_type_size()) {
            self.survey_within(ty, limits.max_inferred_size())
        } else {
            Survey::TooLarge
        };
        if found == Survey::TooLarge {
            self.give_up();
        }
        found
    }

    /// A witness counts as one node.
    fn fits_without_witnesses(&self, ty: Ty, most: u32) -> bool
        requires { Has self.now.table ty }
    {
        let (mut left, mut walk) = (most, Preorder::new(ty));
        while let Some(written) = walk.next() {
            if left == 0 {
                return false;
            }
            left -= 1;
            let part = self.resolve(written);
            if !self.table.head_at(part).is_impl_or_rule() {
                walk.enter(self.table.children_at(part));
            }
        }
        true
    }

    #[inline]
    fn survey_within(&self, ty: Ty, most: u32) -> Survey
        requires { Has self.now.table ty }
    {
        let mut found = Survey::Known;
        let mut left = most.saturating_sub(1) as usize;
        let mut walk = Preorder::new(ty);
        while let Some(written) = walk.next() {
            let part = self.resolve(written);
            let size = self.unknowns.settled_size(part) as usize;
            if size > 0 {
                if size - 1 > left {
                    return Survey::TooLarge;
                }
                left -= size - 1;
                continue;
            }

            let children = self.table.children_at(part);
            if children.len() > left {
                return Survey::TooLarge;
            }
            if children.is_empty() && unknown_at(&self.table, part).is_some() {
                found = Survey::HasUnknown;
            }
            left -= children.len();
            walk.enter(children);
        }
        found
    }

    /// Like `is_too_large`, with the limit for any type in a body. It may miss one that has unknowns.
    #[inline]
    pub fn is_too_large_to_infer(&mut self, ty: Ty, limits: &EffortConfig) -> bool
        requires { Has self.old.table ty }
        ensures { self.new ≡ self.old }
    {
        let resolved = self.resolve(ty);
        if self.table.children_at(resolved).is_empty() {
            return false;
        }
        self.unknowns.measure(&self.table, resolved);
        if self.unknowns.least_size(resolved) <= limits.max_inferred_size() {
            return false;
        }
        self.give_up();
        true
    }

    /// The same for each entry of the table, with or without the witnesses by an impl or a rule.
    pub fn any_is_too_large_to_infer(&mut self, limits: &EffortConfig, with_witnesses: bool) -> bool
        ensures { self.new ≡ self.old }
    {
        let limit = limits.max_inferred_size();
        let is_too_large = self
            .unknowns
            .any_is_larger(&self.table, limit, with_witnesses);
        if is_too_large {
            self.give_up();
        }
        is_too_large
    }

    /// A measured type has no unknown, but not every such type is measured.
    #[inline]
    pub fn is_measured(&self, ty: Ty) -> bool
        requires { Has self.now.table ty }
    {
        self.unknowns.settled_size(self.resolve(ty)) > 0
    }

    /// Whether a type is a child of another, or was measured to have fewer nodes.
    #[inline(always)]
    pub fn is_smaller(&self, ty: Ty, than: Ty) -> bool {
        if !self.table.has(ty) || !self.table.has(than) {
            return false;
        }
        let (found, larger) = (self.resolve(ty), self.resolve(than));
        let size = self.unknowns.settled_size(found);
        if size > 0 && size < self.unknowns.settled_size(larger) {
            return true;
        }
        for &child in self.table.children_at(larger) {
            if self.resolve(child) == found {
                return true;
            }
        }
        false
    }
}
