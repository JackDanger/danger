// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Patches an executable after an edit, in time that depends on what changed.
//!
//! A whole link leaves spare room. After that, an item is rewritten where it is, or else moves to the
//! spare room. A change to the thread locals or to a very large static, an error, or running out of
//! room takes another whole link.
//!
//! A moved function leaves a 32-bit jump behind, so an executable that is too large for those always
//! takes a whole link.
//!
//! TODO(relink-proof): Nothing is proved of a patched executable. Its bytes also depend on the edits
//! that led to it, so a build that is cached or has a verdict has to use [`link`].

mod changes;
mod image;
mod imports;
mod spare;
mod uses;
mod write;

use crate::layout::Layout;
use crate::{Error, Rope, link, reach};
use changes::{Changes, Linked};
use image::Image;
use object::Object;
use pool::Pool;
use std::sync::Arc;

#[derive(Drop)]
pub enum Update {
    Whole(Rope),
    /// To be written, in order, over the file that the earlier updates made.
    Patches(Vec<Patch>),
}

#[derive(Drop)]
pub struct Patch {
    offset: u64,
    bytes: Vec<u8>,
}

impl Patch {
    pub fn offset(&self) -> u64 {
        self.offset
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
}

/// A linker that remembers its last executable.
#[derive(Drop)]
pub struct Relinker {
    last: Option<(Image, Vec<Linked>)>,
}

impl Relinker {
    pub fn new() -> Self {
        Relinker { last: None }
    }

    /// A batch counts as unchanged if the object in the same position shared it last time.
    #[partial]
    pub fn link(&mut self, objects: Vec<Object>, pool: &Pool) -> Result<Update, Error> {
        self.link_shared(&share(objects), pool)
    }

    /// The same, but it needn't look inside an object that is itself shared with the last link.
    #[partial]
    pub fn link_shared(&mut self, objects: &[Arc<Object>], pool: &Pool) -> Result<Update, Error> {
        if let Some((mut image, mut linked)) = self.last.take() {
            if let Some(patches) = patch(&mut image, &mut linked, objects, pool) {
                self.last = Some((image, linked));
                return Ok(Update::Patches(patches));
            }
        }

        let mut all = unshare(objects);
        all.push(spare::object());
        let layout = Layout::new_in(&all, pool)?;
        if !reach::is_small(&layout) {
            return Ok(Update::Whole(link(&all, pool)?));
        }

        let file = crate::write(&all, &layout, pool)?;
        if let Some(image) = Image::new(&all, &layout, &file) {
            self.last = Some((image, changes::all_linked(objects, pool)));
        }
        Ok(Update::Whole(file))
    }
}

pub fn share(objects: Vec<Object>) -> Vec<Arc<Object>> {
    let mut shared = Vec::with_capacity(objects.len());
    for object in objects {
        shared.push(Arc::new(object));
    }
    shared
}

/// The copies still share their batches.
pub fn unshare(objects: &[Arc<Object>]) -> Vec<Object> {
    let mut copies = Vec::with_capacity(objects.len());
    for object in objects {
        copies.push(Object::from_batches(object.batches().to_vec(), object.imports().to_vec()));
    }
    copies
}

/// After `None`, neither the image nor `linked` describes any file.
#[partial]
fn patch(
    image: &mut Image,
    linked: &mut Vec<Linked>,
    objects: &[Arc<Object>],
    pool: &Pool,
) -> Option<Vec<Patch>> {
    let changes = Changes::take(linked, objects)?;
    let unsettled = changes.apply(linked.as_slice(), image)?;

    uses::update(&unsettled, linked.as_slice(), image, pool)?;
    Some(image.take_patches())
}
