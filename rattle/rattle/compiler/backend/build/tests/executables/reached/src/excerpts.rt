// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads the exports' files by their directories.

use crate::{exports_of, stored, top};
use mir_library::{
    Bodies, Directory, Excerpt, FOOTER_BYTES, Piece, StoredBodies, choose_wanted, load_reached,
    load_wanted, to_chunks, wanted_by, without_directory,
};
use whole_programs::Program;

pub fn report(program: &Program) {
    let (own, exports) = (top(program), exports_of(program));
    let files: Vec<Vec<u8>> = exports.iter().map(|it| file_of(it)).collect();
    let directories: Vec<Directory> = files.iter().map(|it| directory_of(it)).collect();
    let wanted = [wanted_by(&own[0])];
    let listed: Vec<&Directory> = directories.iter().collect();
    let mut choice = choose_wanted(&own, &wanted, &listed).expect("distinct ids");
    while let runs = choice.advance().expect("sound pages")
        && !runs.is_empty()
    {
        for run in runs {
            let (start, room) = choice.catalog().room(run, u64::MAX).expect("room");
            let at = (listed[run.file].distance() + start) as usize;
            room.copy_from_slice(&files[run.file][at..at + room.len()]);
            choice.catalog().add(run).expect("sound pages");
        }
    }
    let chosen = choice.finish();

    let mut parts = Vec::new();
    for (owner, file) in files.iter().enumerate() {
        parts.push(excerpt(file, &directories[owner], owner, &chosen).expect("a sound file"));
    }
    let some = load_wanted(&own, &wanted, &parts).expect("sound files");
    let all = load_reached(&own, &stored(&exports)).expect("sound files");
    let count = all.functions().len() + all.declarations().len();
    println!(
        "  a directory leads to just what is reached: {}",
        encoding::to_bytes(&some) == encoding::to_bytes(&all) && chosen.len() == count && count > 0
    );

    let first = chosen[0];
    let mut damaged = files[first.owner()].clone();
    damaged[first.start() as usize] ^= 1;
    let directory = &directories[first.owner()];
    let twice = [directory, directory];
    println!(
        "  it refuses damage and repeats: {}",
        excerpt(&damaged, directory, first.owner(), &chosen).is_none()
            && choose_wanted(&own, &wanted, &twice).is_none()
    );
}

fn file_of(export: &Bodies) -> Vec<u8> {
    to_chunks(export, true).concat()
}

fn directory_of(file: &[u8]) -> Directory {
    let start = without_directory(file).expect("a footer");
    let (rest, footer) = file.split_at(file.len() - FOOTER_BYTES);
    let (len, _) = Directory::lengths_in(footer).expect("a footer");
    let directory = Directory::from_vec(rest[rest.len() - len as usize..].to_vec());
    let directory = directory.expect("a directory");
    assert!(directory.distance() == start as u64);
    directory
}

fn excerpt(
    file: &[u8],
    directory: &Directory,
    owner: usize,
    chosen: &[Piece],
) -> Option<StoredBodies> {
    let own: Vec<Piece> = chosen
        .iter()
        .copied()
        .filter(|it| it.owner() == owner)
        .collect();
    let mut excerpt = Excerpt::new(&own)?;
    for piece in &own {
        excerpt.add(*piece, file, 0)?;
    }
    excerpt.finish(directory)
}
