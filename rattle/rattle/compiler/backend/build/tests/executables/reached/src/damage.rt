// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Damages a declaration under a valid checksum.

use crate::{exports_of, stored, top};
use base::{ItemId, Name};
use mir_library::{Bodies, Declared, LoadError, StoredBodies, load_reached};
use whole_programs::Program;

const CHECKSUM: usize = 8;

const LENGTH: usize = 4;

const UNKNOWN_TAG: u8 = 9;

pub fn report(program: &Program) {
    let exports = exports_of(program);
    let reached = load_reached(&top(program), &stored(&exports)).expect("sound files");
    let is_reached = |it: &Declared| reached.declarations().iter().any(|one| one.id == it.id);

    let (mut refused, mut passed, mut wrong) = (0usize, 0usize, 0usize);
    for (position, export) in exports.iter().enumerate() {
        // Most aren't reached, so a few of those will do.
        let (mut read, mut unread) = (0usize, 0usize);
        for it in export.declarations() {
            let count = if is_reached(it) {
                &mut read
            } else {
                &mut unread
            };
            *count += 1;
            if *count > 2 {
                continue;
            }

            let mut files = stored(&exports);
            files[position] = damaged(export, it);
            match load_reached(&top(program), &files) {
                Err(LoadError::Damaged(name)) if is_reached(it) && name == it.name => refused += 1,
                Ok(_) if !is_reached(it) => passed += 1,
                _ => wrong += 1,
            }
        }
    }
    println!(
        "  damage is refused just where it is read: {}",
        refused > 0 && passed > 0 && wrong == 0
    );
}

fn damaged(export: &Bodies, it: &Declared) -> StoredBodies {
    let file = damage(encoding::to_bytes(export), it.id, &it.name);
    assert!(encoding::from_bytes::<Bodies>(&file).is_err());
    encoding::from_bytes(&file).expect("whole framing")
}

fn damage(file: Vec<u8>, id: ItemId, name: &Name) -> Vec<u8> {
    damage_after(file, encoding::to_bytes(&(id, name.clone())))
}

/// In a file whose rows start with their names.
pub fn damage_named(file: Vec<u8>, name: &Name) -> Vec<u8> {
    damage_after(file, encoding::to_bytes(name))
}

fn damage_after(file: Vec<u8>, start: Vec<u8>) -> Vec<u8> {
    let (mut file, start) = (payload(file), payload(start));
    let at = file
        .windows(start.len())
        .position(|bytes| bytes == start.as_slice())
        .expect("the item");
    file[at + start.len() + LENGTH] = UNKNOWN_TAG;
    encoding::with_checksum(file)
}

fn payload(mut file: Vec<u8>) -> Vec<u8> {
    file.truncate(file.len() - CHECKSUM);
    file
}
