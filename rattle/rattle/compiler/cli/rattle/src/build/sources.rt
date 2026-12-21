// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Keeps a session up to date with its crate's files, and reads only those that may have changed.

use super::crates::Crate;
use super::jobs;
use super::stamp::Stamp;
use driver::{Change, Module, Session};
use files::Disk;
use limits::FILE_CLOCK_SECONDS;
use pool::Pool;
use std::collections::HashMap;
use std::fs;
use std::ops::Range;
use std::os::unix::fs::MetadataExt;
use std::time::UNIX_EPOCH;

#[derive(Drop)]
pub struct Sources {
    /// One for each module, in order. It is empty until a load succeeds.
    files: Vec<Watched>,
    /// Each comes with the modules that a new file in it could be a second file for.
    folders: Vec<(Watched, Vec<usize>)>,
    error: Option<String>,
    edited: Option<usize>,
}

#[derive(Drop)]
struct Watched {
    path: String,
    seen: Option<Seen>,
    /// Whether `seen` is old enough that a later write would change it. One through a mapping may not.
    is_settled: bool,
    /// Whether a look has found something other than `seen`.
    has_moved: bool,
    /// Whether the last look has read it, and found what the session has.
    is_confirmed: bool,
}

/// What a look finds of a file or a folder.
#[derive(Clone, Copy)]
pub enum Finding {
    Moved,
    /// It wasn't settled, and this says whether it is now.
    Confirmed(bool),
}

/// No program can set the time at which a file's metadata last changed, so this has that too.
#[derive(Clone, Copy, PartialEq)]
pub struct Seen {
    stamp: Stamp,
    seconds: i64,
    nanoseconds: i64,
}

impl Sources {
    #[never_panics]
    pub fn new() -> Self {
        Sources {
            files: Vec::new(),
            folders: Vec::new(),
            error: None,
            edited: None,
        }
    }

    /// How many files and folders a look covers.
    #[never_panics]
    pub fn count(&self) -> usize {
        self.files.len().saturating_add(self.folders.len())
    }

    /// Looks at those in this range. It reads a file whose times are the same, but too recent to trust.
    #[never_panics]
    #[unconfined]
    pub fn look_at(
        &self,
        range: Range<usize>,
        session: &Session,
        root: &str,
    ) -> Vec<(usize, Finding)> {
        let (long_ago, mut found) = (long_ago(), Vec::new());
        for position in range {
            let Some(it) = self.watched(position).filter(|it| !it.has_moved) else {
                continue;
            };
            if Seen::at(it.path.as_str()) != it.seen {
                found.push((position, Finding::Moved));
            } else if !it.is_settled && position < self.files.len() {
                found.push((position, confirm(it, session, root, position, long_ago)));
            }
        }
        found
    }

    #[never_panics]
    pub fn note(&mut self, position: usize, finding: Finding) {
        match (finding, self.files.get_mut(position)) {
            (Finding::Confirmed(is_settled), Some(file)) => {
                (file.is_settled, file.is_confirmed) = (is_settled, true);
            }
            _ => self.note_moved(position),
        }
    }

    /// A look at one file. Says whether it has other times.
    #[never_panics]
    #[unconfined]
    pub fn glance_at(&mut self, position: usize) -> bool {
        let has_moved =
            matches!(self.files.get(position), Some(it) if Seen::at(it.path.as_str()) != it.seen);
        if has_moved {
            self.note_moved(position);
        }
        has_moved
    }

    /// The file whose text changed last, since this was last asked.
    #[never_panics]
    pub fn take_edited(&mut self) -> Option<usize> {
        self.edited.take()
    }

    #[never_panics]
    fn note_moved(&mut self, position: usize) {
        match position.checked_sub(self.files.len()) {
            None => mark(self.files.get_mut(position)),
            Some(folder) => mark(self.folders.get_mut(folder).map(|it| &mut it.0)),
        }
    }

    #[never_panics]
    fn watched(&self, position: usize) -> Option<&Watched> {
        match position.checked_sub(self.files.len()) {
            None => self.files.get(position),
            Some(folder) => Some(&self.folders.get(folder)?.0),
        }
    }

    /// Whether a refresh would read anything.
    #[never_panics]
    pub fn has_suspects(&self) -> bool {
        self.files.is_empty()
            || self.files.iter().any(|it| it.is_suspect())
            || self.folders.iter().any(|it| it.0.is_suspect())
    }

    /// Says whether the session, or the error in loading it, has changed since the last look's findings
    /// were noted.
    #[never_panics]
    #[unconfined]
    pub fn refresh(&mut self, session: &mut Session, listed: &Crate<'_>, pool: &Pool) -> bool {
        let long_ago = long_ago();
        let has_other_error = self.read_changes(session, listed.path, long_ago) == Change::Structure
            && self.load(session, listed, long_ago, pool);
        session.take_news() || has_other_error
    }

    /// If the session has read other files by itself, the next refresh loads it again.
    #[never_panics]
    pub fn forget_if_moved(&mut self, session: &Session) {
        let modules = session.modules();
        if modules.len() != self.files.len()
            || modules
                .iter()
                .zip(self.files.iter())
                .any(|(module, file)| module.path() != file.path.as_str())
        {
            self.files.clear();
        }
    }

    /// Whether the last refresh could load the crate.
    #[never_panics]
    pub fn outcome(&self) -> Result<(), String> {
        match &self.error {
            Some(report) => Err(report.clone()),
            None => Ok(()),
        }
    }

    /// Says whether the error has changed.
    #[never_panics]
    #[unconfined]
    fn load(
        &mut self,
        session: &mut Session,
        listed: &Crate<'_>,
        long_ago: i64,
        pool: &Pool,
    ) -> bool {
        let (earlier, error) = (self.error.take(), jobs::load(session, listed, pool).err());
        if error.is_some() {
            self.files.clear();
            self.error = error;
            return self.error != earlier;
        }

        self.files = files_of(session.modules());
        self.folders = folders_of(session.modules(), long_ago);

        // A file's times count only if they were taken before it was read, so this reads each one again.
        if self.read_changes(session, listed.path, long_ago) == Change::Structure {
            self.files.clear();
        }
        earlier.is_some()
    }

    #[never_panics]
    #[unconfined]
    fn read_changes(&mut self, session: &mut Session, root: &str, long_ago: i64) -> Change {
        if self.files.is_empty()
            || !session.has_every_file()
            || !self.are_in_place(session, long_ago)
        {
            return Change::Structure;
        }

        let mut all = Change::Nothing;
        for position in 0..self.files.len() {
            match self.read_if_suspect(position, session, root, long_ago) {
                Change::Nothing => {}
                Change::Text => {
                    self.edited = Some(position);
                    all = Change::Text;
                }
                Change::Structure => return Change::Structure,
            }
        }
        all
    }

    #[never_panics]
    #[unconfined]
    fn read_if_suspect(
        &mut self,
        position: usize,
        session: &mut Session,
        root: &str,
        long_ago: i64,
    ) -> Change {
        let Some(file) = self.files.get_mut(position) else {
            return Change::Structure;
        };
        if !file.is_suspect() {
            return Change::Nothing;
        }

        let mut before = Watched::new(file.path.as_str(), long_ago);
        let change = session.read_again(&Disk, root, position);

        before.is_settled = before.is_settled && !may_include_files(session, position);
        *file = before;
        change
    }

    #[never_panics]
    #[unconfined]
    fn are_in_place(&mut self, session: &Session, long_ago: i64) -> bool {
        let suspects = self.in_suspect_folders();
        for position in &suspects {
            if !session.is_in_place(&Disk, *position) {
                return false;
            }
        }

        if !suspects.is_empty() {
            self.folders = folders_of(session.modules(), long_ago);
        }
        true
    }

    #[never_panics]
    fn in_suspect_folders(&self) -> Vec<usize> {
        let mut positions = Vec::new();
        for folder in &self.folders {
            if folder.0.is_suspect() {
                positions.extend_from_slice(folder.1.as_slice());
            }
        }
        positions
    }
}

impl Watched {
    #[never_panics]
    #[unconfined]
    fn new(path: &str, long_ago: i64) -> Self {
        let seen = Seen::at(path);
        Watched {
            path: String::from(path),
            seen,
            is_settled: matches!(seen, Some(it) if it.seconds < long_ago),
            has_moved: false,
            is_confirmed: false,
        }
    }

    #[never_panics]
    fn is_suspect(&self) -> bool {
        self.has_moved || !(self.is_settled || self.is_confirmed)
    }
}

/// Its times were taken just before this reads it.
#[never_panics]
#[unconfined]
fn confirm(
    file: &Watched,
    session: &Session,
    root: &str,
    position: usize,
    long_ago: i64,
) -> Finding {
    if !session.is_as_read(&Disk, root, position) {
        return Finding::Moved;
    }
    let is_old = matches!(file.seen, Some(it) if it.seconds < long_ago);
    Finding::Confirmed(is_old && !may_include_files(session, position))
}

#[never_panics]
fn mark(watched: Option<&mut Watched>) {
    if let Some(it) = watched {
        it.has_moved = true;
    }
}

impl Seen {
    #[never_panics]
    #[unconfined]
    pub fn at(path: &str) -> Option<Seen> {
        let file = fs::metadata(path).ok()?;
        let (seconds, nanoseconds) = (file.ctime(), file.ctime_nsec());
        Some(Seen {
            stamp: Stamp::of(Ok(file))?,
            seconds,
            nanoseconds,
        })
    }
}

/// Whatever is written from now on gets a later time than this.
#[never_panics]
#[unconfined]
fn long_ago() -> i64 {
    let Ok(now) = UNIX_EPOCH.try_elapsed() else {
        return i64::MIN;
    };
    i64::try_from(now.as_secs().saturating_sub(FILE_CLOCK_SECONDS)).unwrap_or(i64::MIN)
}

#[never_panics]
fn may_include_files(session: &Session, position: usize) -> bool {
    matches!(session.modules().get(position), Some(module) if module.may_include_files())
}

#[never_panics]
fn files_of(modules: &[Module]) -> Vec<Watched> {
    let mut files = Vec::with_capacity(modules.len());
    for module in modules {
        files.push(Watched {
            path: String::from(module.path()),
            seen: None,
            is_settled: false,
            has_moved: false,
            is_confirmed: false,
        });
    }
    files
}

/// A folder that isn't there is left out, since making it changes the one above, unless a link leads to it.
#[never_panics]
#[unconfined]
fn folders_of(modules: &[Module], long_ago: i64) -> Vec<(Watched, Vec<usize>)> {
    let (paths, mut members) = by_folder(modules);
    let mut folders = Vec::new();

    for path in &paths {
        let folder = Watched::new(path.as_str(), long_ago);
        if folder.seen.is_some() {
            folders.push((folder, members.remove(path).unwrap_or(Vec::new())));
        }
    }
    folders
}

/// A module's file may be in its own folder, or in the one above.
#[never_panics]
fn by_folder(modules: &[Module]) -> (Vec<String>, HashMap<String, Vec<usize>>) {
    let (mut paths, mut members) = (Vec::new(), HashMap::new());
    for position in 1..modules.len() {
        if let Some(module) = modules.get(position) {
            let own = module.folder();
            join(own, position, &mut paths, &mut members);
            join(
                own.rsplit_once('/').map_or(".", |parts| parts.0),
                position,
                &mut paths,
                &mut members,
            );
        }
    }
    (paths, members)
}

#[never_panics]
fn join(
    folder: &str,
    position: usize,
    paths: &mut Vec<String>,
    members: &mut HashMap<String, Vec<usize>>,
) {
    let path = String::from(folder);
    let mut all = members.remove(&path).unwrap_or(Vec::new());
    if all.is_empty() {
        paths.push(path.clone());
    }

    all.push(position);
    members.insert(path, all);
}
