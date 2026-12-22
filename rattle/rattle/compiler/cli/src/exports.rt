// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Files of bodies. An export ends with a directory, by which a build reads only what it reaches.

use crate::disk::{self, Opened};
use crate::header::{self, Kind};
use base::ItemId;
use limits::{CompilationConfig, MAX_SKIPPED_BYTES};
use link_versions::Versions;
use mir_library::{Bodies, Choice, Directory, Excerpt, FOOTER_BYTES, Piece, StoredBodies};

/// It takes what [`mir_library::to_parts`] makes of the bodies.
#[unconfined]
pub fn write(
    path: &str,
    versions: Versions,
    limits: CompilationConfig,
    (bodies, directory, footer): (Vec<u8>, Vec<u8>, Vec<u8>),
) -> Result<(), String> {
    let (header, limits) = (
        header::new(Kind::Bodies, versions),
        encoding::to_bytes(&limits),
    );
    disk::write_chunks(path, &[header, limits, bodies, directory, footer])
}

#[unconfined]
fn read_whole(path: &str, limits: CompilationConfig) -> Result<(Versions, StoredBodies), String> {
    disk::read_with_limits(path, Kind::Bodies, limits)
}

/// An export of which at most the directory has been read.
#[derive(Drop)]
pub struct Export {
    path: String,
    limits: CompilationConfig,
    /// What it recorded when it was opened.
    versions: Versions,
    listed: Option<Listed>,
}

#[derive(Drop)]
struct Listed {
    /// Where the bodies start.
    first: u64,
    /// Where the pages start and end.
    pages: (u64, u64),
    directory: Directory,
}

impl Export {
    /// If the directory can't be read, reading the whole file says why.
    #[unconfined]
    pub fn open(path: &str, limits: CompilationConfig) -> Result<(Versions, Self), String> {
        let (versions, listed) = match read_directory(path, limits) {
            Some((versions, listed)) => (versions, Some(listed)),
            None => (read_whole(path, limits)?.0, None),
        };
        let export = Export {
            path: String::from(path),
            limits,
            versions: versions.copy(),
            listed,
        };
        Ok((versions, export))
    }
}

impl Listed {
    #[unconfined]
    fn read_pieces(&self, path: &str, pieces: &[Piece]) -> Option<StoredBodies> {
        let mut files = Vec::new();
        let (mut excerpt, mut buffer, mut rest) = (Excerpt::new(pieces)?, Vec::new(), pieces);
        'reads: while let Some(next) = rest.first() {
            let (count, end) = neighbors(next, rest);
            let (close, after) = rest.split_at(count);
            buffer.resize(end.saturating_sub(next.start()) as usize, 0);
            let file = disk::open_again(&mut files, 0, path).ok()?;
            file.read_at(&mut buffer, self.first.saturating_add(next.start()))
                .ok()?;
            'pieces: for piece in close {
                excerpt.add(*piece, &buffer, next.start())?;
            }
            rest = after;
        }
        excerpt.finish(&self.directory)
    }
}

#[unconfined]
pub fn read_all(exports: &[Export]) -> Result<Vec<StoredBodies>, String> {
    let mut all = Vec::new();
    for it in exports {
        let (versions, bodies) = read_whole(&it.path, it.limits)?;
        disk::check_unchanged(&it.path, &it.versions, versions)?;
        all.push(bodies);
    }
    Ok(all)
}

/// All that the crates need of each export, if the directories tell.
#[unconfined]
pub fn read_chosen(
    exports: &[Export],
    own: &[Bodies],
    wanted: &[Vec<ItemId>],
) -> Option<Vec<StoredBodies>> {
    let mut directories = Vec::new();
    'directories: for it in exports {
        directories.push(&it.listed.as_ref()?.directory);
    }
    let choice = mir_library::choose_wanted(own, wanted, &directories)?;
    let chosen = finish(choice, exports)?;

    let (mut parts, mut rest) = (Vec::new(), chosen.as_slice());
    'pieces: for it in exports {
        let count = rest.partition_point(|piece| piece.owner() == parts.len());
        let (own, later) = rest.split_at(count);
        parts.push(it.listed.as_ref()?.read_pieces(&it.path, own)?);
        rest = later;
    }
    Some(parts)
}

#[unconfined]
fn finish(mut choice: Choice<'_>, exports: &[Export]) -> Option<Vec<Piece>> {
    let mut files = Vec::new();
    loop {
        let runs = choice.advance()?;
        if runs.is_empty() {
            return Some(choice.finish());
        }
        for run in runs {
            let export = exports.get(run.file)?;
            let file = disk::open_again(&mut files, run.file, &export.path).ok()?;
            let pages = export.listed.as_ref()?.pages;
            if !disk::read_run(file, pages, run, choice.catalog()).ok()? {
                return None;
            }
        }
    }
}

#[unconfined]
fn read_directory(path: &str, limits: CompilationConfig) -> Option<(Versions, Listed)> {
    let file = Opened::new(path).ok()?;
    let footer_at = file.len().ok()?.checked_sub(FOOTER_BYTES as u64)?;
    let (len, all) = Directory::lengths_in(&file.read_part(footer_at, FOOTER_BYTES)?)?;
    let end = footer_at.checked_sub(len as u64)?;
    let directory = Directory::from_vec(file.read_part(end, len as usize)?)?;

    let start = footer_at.checked_sub(all as u64)?;
    let first = start.checked_sub(directory.distance())?;
    let before = file.read_part(0, first as usize)?;
    let versions = disk::check_header(path, &before, Kind::Bodies, limits)?;
    Some((
        versions,
        Listed {
            first,
            pages: (start, end),
            directory,
        },
    ))
}

/// How many pieces from the first on are worth reading in one call, and where the last ends.
fn neighbors(first: &Piece, pieces: &[Piece]) -> (usize, u64)
    ensures { result.0 ≤ length pieces.now }
{
    let mut end = first.end();
    for index in 1..pieces.len() {
        if pieces[index].start() > end.saturating_add(MAX_SKIPPED_BYTES) {
            return (index, end);
        }
        end = pieces[index].end();
    }
    (pieces.len(), end)
}
