// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The batches in which the start code may have something to fill.

use super::seen::add_new;
use crate::fills;
use object::{Batch, Object};
use std::sync::Arc;

#[derive(Drop)]
pub struct Holders {
    of_each: Vec<(Arc<Object>, Vec<Batch>)>,
}

impl Holders {
    #[never_panics]
    pub fn new() -> Self {
        Holders {
            of_each: Vec::new(),
        }
    }

    /// Whether these objects may have others than the last call's had.
    #[never_panics]
    pub fn update(&mut self, objects: &[Arc<Object>]) -> bool {
        let mut has_changed = self.of_each.len() != objects.len();
        self.of_each.truncate(objects.len());
        for (position, object) in objects.iter().enumerate() {
            match self.of_each.get_mut(position) {
                Some(old) if Arc::ptr_eq(&old.0, object) => {}
                Some(old) => has_changed |= renew(old, object),
                None => self
                    .of_each
                    .push((Arc::clone(object), fills::holders_in(object))),
            }
        }
        has_changed
    }

    #[never_panics]
    pub fn to_object(&self) -> Object {
        let mut all = Vec::new();
        for it in &self.of_each {
            all.append(&mut it.1.clone());
        }
        Object::from_batches(all, Vec::new())
    }
}

#[never_panics]
fn renew(old: &mut (Arc<Object>, Vec<Batch>), object: &Arc<Object>) -> bool {
    let (mut added, before) = (Vec::new(), old.1.len());
    add_new(old.0.batches(), object.batches(), &mut added);
    for batch in added {
        if fills::may_be_in(&batch) {
            old.1.push(batch);
        }
    }

    let has_more = old.1.len() != before;
    *old = (Arc::clone(object), among(object.batches(), &old.1));
    has_more || old.1.len() != before
}

/// Those of `wanted` that `all` has, in its order.
#[never_panics]
fn among(all: &[Batch], wanted: &[Batch]) -> Vec<Batch> {
    let mut found = Vec::new();
    for batch in all {
        if is_among(batch, wanted) {
            found.push(batch.clone());
        }
    }
    found
}

#[inline(always)]
#[never_panics]
fn is_among(batch: &Batch, all: &[Batch]) -> bool {
    for it in all {
        if it.is_shared_with(batch) {
            return true;
        }
    }
    false
}
