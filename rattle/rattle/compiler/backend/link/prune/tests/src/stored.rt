// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Pruning by the listing of each object's file.

use crate::objects::id;
use link_prune::Choice;
use object::{Batch, Declaration, FOOTER_BYTES, Import, Linkable, Object, Place, StoredObject};
use pool::Pool;

/// Writes the objects, and loads what stays of them.
pub fn pruned(objects: &[Object]) -> Vec<Object> {
    let (pool, mut files, mut stored) = (Pool::new(1), Vec::new(), Vec::new());
    'files: for object in objects {
        let chunks = object.to_file(&base::ItemIndex::new(), &pool);
        let file: Vec<u8> = chunks.expect("it is small").concat();
        stored.push(open(&file).expect("it has a listing"));
        files.push(file);
    }

    let linkable: Vec<Linkable<'_>> = stored.iter().map(|it| Linkable::Stored(it)).collect();
    let mut choice = Choice::new(&linkable, vec![id("main")], &pool);
    'waves: loop {
        let wanted = choice.advance(&pool).expect("none is damaged");
        if wanted.is_empty() {
            break;
        }
        'runs: for run in wanted {
            let (start, room) = choice.catalog().room(run, u64::MAX).expect("they are few");
            let it = &stored[run.file];
            let at = it.front().wrapping_add(it.declared()).wrapping_add(start) as usize;
            room.copy_from_slice(&files[run.file][at..][..room.len()]);
            choice.catalog().add(run).expect("they are whole");
        }
    }

    let mut loaded = Vec::new();
    'loaded: for (at, kept) in choice.finish(&pool).into_iter().enumerate() {
        let (file, front) = (&files[at], stored[at].front() as usize);
        let (batches, imports) = (
            load(file, kept.blocks()),
            load_imports(&file[front..], kept.imports()),
        );
        loaded.push(kept.into_object(batches, imports));
    }
    loaded
}

fn open(file: &[u8]) -> Option<StoredObject> {
    let (rest, footer) = file.split_at_checked(file.len().checked_sub(FOOTER_BYTES)?)?;
    let (read, _) = StoredObject::lengths_in(footer)?;
    let (_, listing) = rest.split_at_checked(rest.len().checked_sub(read as usize)?)?;
    StoredObject::from_vec(listing.to_vec())
}

fn load(file: &[u8], blocks: &[Place]) -> Vec<Batch> {
    let mut batches = Vec::new();
    for block in blocks {
        batches.push(Batch::new(block.load(file, 0).expect("it is whole")));
    }
    batches
}

fn load_imports(file: &[u8], imports: &[Import]) -> Vec<Declaration> {
    let mut loaded = Vec::new();
    for import in imports {
        loaded.push(import.load(file, 0).expect("it is whole"));
    }
    loaded
}

/// The objects whose bit is set are stored.
pub fn mixed(objects: &[Object], mask: u64, threads: usize) -> Vec<Object> {
    let (pool, mut files, mut stored) = (Pool::new(threads), Vec::new(), Vec::new());
    for (at, object) in objects.iter().enumerate() {
        if mask >> at & 1 == 1 {
            let file: Vec<u8> = object
                .to_file(&base::ItemIndex::new(), &pool)
                .expect("it is small")
                .concat();
            stored.push(open(&file).expect("it has a listing"));
            files.push(file);
        }
    }
    let (mut linkable, mut next) = (Vec::new(), 0);
    for (at, object) in objects.iter().enumerate() {
        if mask >> at & 1 == 1 {
            linkable.push(Linkable::Stored(&stored[next]));
            next += 1;
        } else {
            linkable.push(Linkable::Loaded(object));
        }
    }
    let mut choice = Choice::new(&linkable, vec![id("main")], &pool);
    loop {
        let wanted = choice.advance(&pool).expect("none is damaged");
        if wanted.is_empty() {
            break;
        }
        for run in wanted {
            let (start, room) = choice.catalog().room(run, u64::MAX).expect("they are few");
            let it = &stored[run.file];
            let at = it.front().wrapping_add(it.declared()).wrapping_add(start) as usize;
            room.copy_from_slice(&files[run.file][at..][..room.len()]);
            choice.catalog().add(run).expect("they are whole");
        }
    }
    let (mut loaded, mut next) = (Vec::new(), 0);
    for (at, kept) in choice.finish(&pool).into_iter().enumerate() {
        if mask >> at & 1 == 1 {
            let (file, front) = (&files[next], stored[next].front() as usize);
            let (batches, imports) = (
                load(file, kept.blocks()),
                load_imports(&file[front..], kept.imports()),
            );
            loaded.push(kept.into_object(batches, imports));
            next += 1;
        } else {
            loaded.push(kept.into_object(Vec::new(), Vec::new()));
        }
    }
    loaded
}

#[test]
fn a_block_may_lie_and_reach_past_four_gibibytes() {
    let record = [1u64 << 33, (1 << 32) + 5, 7, 9].map(|it| it.to_le_bytes());
    let (place, targets) = Place::at_start(&record).expect("it is long enough");
    assert_eq!((place.start(), place.end()), (1 << 33, (3 << 32) + 5));
    assert_eq!(targets.len(), 1);
}
