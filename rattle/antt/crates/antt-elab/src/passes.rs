// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tables of what a library's modules pass on, for what antt prints.
//!
//! An item that a text cannot write by its own path is written through a module that passes it on. Where no module that the text reaches does, antt looks in these tables. A host
//! has one written when it builds a library, and names it to the checks of what depends on that library ([`crate::session::CheckOptions::passes`]). For libraries of files antt finds the rows that it
//! wants from the headers. No verdict goes by a table.
//!
//! A table is text: a line with [`FIRST`] and a checksum of the rest, then a line for each row, its six fields with a tab between two, sorted. (The fifth has `u` for [`Row::unfoldable`] and `l` for [`Row::gives_its_levels`]; the row's name is left out where it is the item's.) It is searched where it lies. The build of antt that reads a table is to be the one that wrote it.

use crate::plugin::Plugins;
use crate::project::{Indexed, Project};
use crate::session::tree::afar::OfFiles;
use crate::session::{Kept, passed_on_beside};
use antt_terms::StackBudget;
use antt_text::show::first_name;
use std::io::{BufRead, Read, Seek, SeekFrom};
use std::sync::{Mutex, OnceLock, PoisonError, mpsc};

const FIRST: &str = "antt passes 2 ";

/// A `pub` row of a module's table that denotes another module, or an item of one. Its name is to mean no other item in the module that has the row.
/// Modules go by their whole names, from a library's name on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Row {
    /// the module that it denotes; or that declares the item, or has a row for it in another table
    pub module: String,
    /// the item's name there; `None`: the row denotes the module
    pub item: Option<String>,
    /// the module that has the row
    pub holder: String,
    /// the lowest module above `holder` whose `mod` line on the way down to it is not `pub`
    pub private_to: Option<String>,
    /// the row passes on the right to unfold the item
    pub unfoldable: bool,
    /// `holder` takes the levels of the `module` line of the item's module, and the row gives the item just those, and no terms: under `use (holder {ℓ}).{x}`, `x` is the item at `ℓ`. The host
    /// answers for it; antt sets it on no row of its own. It counts only where `module` declares the item
    pub gives_its_levels: bool,
    /// the row's name
    pub spelling: String,
}

/// The table of `rows`. The same rows give the same bytes, in whatever order they come.
pub fn table(rows: impl IntoIterator<Item = Row>) -> Vec<u8> {
    let line = |row: Row| {
        let (item, private_to) = (row.item.unwrap_or_default(), row.private_to);
        let spelling = if row.spelling == item {
            ""
        } else {
            &row.spelling
        };
        let fields = [row.module, item, row.holder, private_to.unwrap_or_default()];
        let unfoldable = if row.unfoldable { "u" } else { "" };
        let levels = if row.gives_its_levels { "l" } else { "" };
        format!("{}\t{unfoldable}{levels}\t{spelling}\n", fields.join("\t"))
    };
    let lines: std::collections::BTreeSet<String> = rows.into_iter().map(line).collect();
    let lines: String = lines.into_iter().collect();
    let mut sum = crate::checksum::Xxh64::new();
    sum.update(lines.as_bytes());
    format!("{FIRST}{:016x}\n{lines}", sum.finish()).into_bytes()
}

/// Where the bytes of a [`table`] lie. One that cannot be read, or is of another form, has no rows.
#[derive(Clone, Debug)]
pub enum Table {
    /// these bytes of the file
    InAFile(std::path::PathBuf, std::ops::Range<u64>),
    Bytes(std::sync::Arc<[u8]>),
}

impl Table {
    /// Its first line, by which a table is told from another.
    pub(crate) fn mark(&self) -> String {
        let mut known = Known::default();
        _ = self.rows(None, &mut known);
        known.first.unwrap_or_default()
    }

    /// All its rows.
    pub fn all(&self) -> Vec<Row> {
        (self.rows(Some(""), &mut Known::default())).unwrap_or_default()
    }

    /// The rows whose lines begin with `key`.
    fn rows(&self, key: Option<&str>, known: &mut Known) -> std::io::Result<Vec<Row>> {
        if key.is_some_and(|key| known.lacks.contains(library_in(key))) {
            return Ok(Vec::new());
        }
        match self {
            Table::InAFile(file, at) => {
                let file = std::fs::File::open(file)?;
                let file = std::io::BufReader::with_capacity(AT_ONCE as usize, file);
                rows_in(file, at.clone(), key, known)
            }
            Table::Bytes(all) => {
                rows_in(std::io::Cursor::new(all), 0..all.len() as u64, key, known)
            }
        }
    }
}

/// How many bytes of a table are read in one piece. A search halves the table down to about half of that, and then reads on.
const AT_ONCE: u64 = 8192;

/// What earlier searches have read of a table: all searches halve it at the same places.
#[derive(Default)]
struct Known {
    first: Option<String>,
    /// by place: the first line that begins behind it
    behind: crate::hash::Map<u64, String>,
    /// beginnings ([`library_in`]) that no line has
    lacks: crate::hash::TextSet<String>,
}

/// `key` up to its first dot or tab, with that: the lines that begin so stand together.
fn library_in(key: &str) -> &str {
    key.split_inclusive(['.', '\t']).next().unwrap_or(key)
}

fn rows_in(
    mut text: impl BufRead + Seek,
    at: std::ops::Range<u64>,
    key: Option<&str>,
    known: &mut Known,
) -> std::io::Result<Vec<Row>> {
    if known.first.is_none() {
        let mut first = String::new();
        text.seek(SeekFrom::Start(at.start))?;
        text.by_ref().take(64).read_line(&mut first)?;
        known.first = Some(first);
    }
    let ours = (known.first.as_ref()).is_some_and(|first| first.starts_with(FIRST));
    let Some(key) = key.filter(|_| ours) else {
        return Ok(Vec::new());
    };
    // the first line that begins behind the byte `from`, and where it begins
    let mut behind = |from: u64| -> std::io::Result<(u64, String)> {
        text.seek(SeekFrom::Start(from))?;
        let (begins, mut line) = (from + text.skip_until(b'\n')? as u64, String::new());
        if begins < at.end {
            text.read_line(&mut line)?;
        }
        Ok((begins, line))
    };
    let (mut from, mut to) = (at.start, at.end);
    // whether the last line before the key's place begins as the key does
    let (library, mut near) = (library_in(key), false);
    while to.saturating_sub(from) > AT_ONCE / 2 {
        let middle = from + (to - from) / 2;
        if !known.behind.contains_key(&middle) {
            known.behind.insert(middle, behind(middle)?.1);
        }
        match &known.behind[&middle] {
            line if !line.is_empty() && **line < *key => {
                (from, near) = (middle + 1, line.starts_with(library));
            }
            _ => to = middle,
        }
    }
    let ((mut begins, mut line), mut rows) = (behind(from)?, Vec::new());
    while !line.is_empty() && *line < *key {
        near = line.starts_with(library);
        begins += line.len() as u64;
        line.clear();
        if begins < at.end {
            text.read_line(&mut line)?;
        }
    }
    if !near && !line.starts_with(library) {
        known.lacks.insert(library.to_string());
    }
    while line.starts_with(key)
        && let [module, item, holder, private_to, marks, spelling] =
            line.trim_end_matches('\n').split('\t').collect::<Vec<_>>()[..]
    {
        let some = |field: &str| (!field.is_empty()).then(|| field.to_string());
        rows.push(Row {
            module: module.to_string(),
            item: some(item),
            holder: holder.to_string(),
            private_to: some(private_to),
            unfoldable: marks.contains('u'),
            gives_its_levels: marks.contains('l'),
            spelling: some(spelling).unwrap_or(item.to_string()),
        });
        begins += line.len() as u64;
        line.clear();
        if begins < at.end {
            text.read_line(&mut line)?;
        }
    }
    Ok(rows)
}

/// Each row once. (A table that could not be read gave none, and is not asked again for that key.)
type RowsByKey = crate::hash::TextMap<String, Vec<Row>>;

/// The tables of a check.
#[derive(Default)]
pub(crate) struct Tables {
    named: Vec<Table>,
    /// of each of those what has been read; and the rows that they have
    seen: Mutex<(Vec<Known>, RowsByKey)>,
    files: Option<Files>,
}

/// Says something of each library of the project, by its place there.
type ByLibrary = Box<[bool]>;

/// The libraries through which a way may lead for one asker ([`Tables::reached_from`]).
#[derive(Default)]
pub(crate) struct Within {
    libraries: ByLibrary,
    /// Libraries for which nothing is left to read: each of `libraries` that reaches one has been read. With the number of the reader that did so ([`Files::read`]).
    read_for: Mutex<(u32, Vec<usize>)>,
}

/// A project, for what its libraries of files pass on.
struct Files {
    project: Indexed,
    /// the roots of the run's plug-ins
    hosts: Vec<String>,
    /// the texts that the check has read, for the first reader
    texts: Mutex<Kept>,
    /// the libraries of files
    of_files: Vec<usize>,
    /// by library: those that declare it
    declared_by: OnceLock<Vec<Vec<usize>>>,
    /// by library, once asked: [`Files::reach`]
    reach: Vec<OnceLock<ByLibrary>>,
    /// how many readers have been made, and the last
    read: Mutex<(u32, Option<Reader>)>,
}

/// Which libraries it has read, what they say, and its thread.
type Reader = (ByLibrary, OfFiles, Worker);

impl Files {
    /// The libraries `first`, and all to which `next` leads from them.
    fn onward<'s>(&self, first: Vec<usize>, next: impl Fn(usize) -> &'s [usize]) -> ByLibrary {
        let (mut met, mut todo) = (vec![false; self.project.libraries.len()], first);
        while let Some(k) = todo.pop() {
            if !std::mem::replace(&mut met[k], true) {
                todo.extend(next(k).iter().filter(|it| !met[**it]));
            }
        }
        met.into()
    }

    /// Which libraries reach the library `it` through what they declare. It counts itself.
    fn reach(&self, it: usize) -> &ByLibrary {
        let declared_by = self.declared_by.get_or_init(|| {
            let mut by = vec![Vec::new(); self.project.libraries.len()];
            for (k, library) in self.project.libraries.iter().enumerate() {
                library.deps.iter().for_each(|&dep| by[dep].push(k));
            }
            by
        });
        self.reach[it].get_or_init(|| self.onward(vec![it], |k| &declared_by[k]))
    }

    /// The rows that denote `module`, or its item `item`, in the libraries of files among `within`.
    fn rows_for(&self, module: &str, item: Option<&str>, within: &Within) -> Vec<Row> {
        let Some(its) = self.project.library(first_name(module)) else {
            return Vec::new();
        };
        let mut held = self.read.lock().unwrap_or_else(PoisonError::into_inner);
        let mut read_for = (within.read_for.lock()).unwrap_or_else(PoisonError::into_inner);
        let ((made, held), (by, read_for)) = (&mut *held, &mut *read_for);
        let within = &within.libraries;
        // (taken out meanwhile, so that a panic leaves nothing half read)
        let reader = held.take().or_else(|| {
            let (worker, none) = (Worker::new()?, vec![false; within.len()]);
            *made += 1;
            let mut texts = self.texts.lock().unwrap_or_else(PoisonError::into_inner);
            let texts = std::mem::take(&mut *texts);
            let files = passed_on_beside(&self.hosts, &self.project, texts);
            Some((none.into(), files, worker))
        });
        let Some((mut read, mut files, mut worker)) = reader else {
            return Vec::new();
        };
        if std::mem::replace(by, *made) != *made {
            read_for.clear();
        }
        if !read_for.iter().any(|&it| self.reach(it)[its]) {
            let reach = self.reach(its);
            // (Dependencies as a rule stand after the libraries that declare them. Read first, their headers are not read twice.)
            let new = (self.of_files.iter().rev()).filter(|&&k| within[k] && reach[k] && !read[k]);
            let new = Vec::from_iter(new);
            let names =
                Vec::from_iter(new.iter().map(|&&k| self.project.libraries[k].name.clone()));
            if !new.is_empty() {
                files = worker.does(
                    Box::new(move |it, stack| {
                        it.read(&names, stack, &mut |_| {});
                        it.take_the_lines();
                    }),
                    files,
                );
            }
            new.into_iter().for_each(|&k| read[k] = true);
            read_for.push(its);
        }
        let counts = |holder: &str| {
            let library = self.project.library(first_name(holder));
            library.is_some_and(|k| within[k])
        };
        let names = files.may_denote((module, item), counts);
        if !files.knows(&names) {
            let names = names.clone();
            files = worker.does(Box::new(move |it, stack| it.follow(&names, stack)), files);
        }
        let its = |row: &&Row| row.module == module && row.item.as_deref() == item;
        let rows = files.rows(&names).filter(its).cloned().collect();
        *held = Some((read, files, worker));
        rows
    }
}

type Work = Box<dyn FnOnce(&mut OfFiles, StackBudget) + Send>;

/// A thread that reads, so that what is found does not go by the stack that the asker has left. It ends when this is dropped.
struct Worker {
    asks: mpsc::Sender<(OfFiles, Work)>,
    gives: mpsc::Receiver<OfFiles>,
    thread: Option<std::thread::JoinHandle<()>>,
}

impl Worker {
    fn new() -> Option<Worker> {
        const STACK: usize = 64 << 20;
        let ((asks, asked), (give, gives)) = (mpsc::channel::<(OfFiles, Work)>(), mpsc::channel());
        let works = move || {
            let stack = StackBudget::at_thread_entry(STACK);
            for (mut files, work) in asked {
                work(&mut files, stack);
                _ = give.send(files);
            }
        };
        let thread = std::thread::Builder::new().stack_size(STACK);
        let thread = Some(thread.spawn(works).ok()?);
        Some(Worker {
            asks,
            gives,
            thread,
        })
    }

    /// A panic of the thread is raised again here.
    fn does(&mut self, work: Work, files: OfFiles) -> OfFiles {
        _ = self.asks.send((files, work));
        self.gives.recv().unwrap_or_else(|_| {
            let ended = self.thread.take().expect("it ends once").join();
            std::panic::resume_unwind(ended.expect_err("only a panic ends it here"))
        })
    }
}

// (Closing `asks` ends the thread's loop. It is joined and not detached, as `crate::session::Helpers` are.)
impl Drop for Worker {
    fn drop(&mut self) {
        self.asks = mpsc::channel().0;
        _ = self.thread.take().map(std::thread::JoinHandle::join);
    }
}

impl Tables {
    pub(crate) fn new(named: &[Table], project: Option<(&Project, Plugins)>) -> Tables {
        let files = |(it, plugins): (&Project, Plugins)| Files {
            project: Indexed::new(it.clone()),
            hosts: (plugins.iter().map(|plugin| plugin.root().to_string())).collect(),
            texts: Default::default(),
            of_files: (0..it.libraries.len())
                .filter(|&k| it.libraries[k].src().is_some())
                .collect(),
            declared_by: OnceLock::new(),
            reach: it.libraries.iter().map(|_| OnceLock::new()).collect(),
            read: Default::default(),
        };
        Tables {
            named: named.to_vec(),
            seen: Default::default(),
            files: project.map(files),
        }
    }

    /// With the texts that the check has read ([`Kept::lent`]).
    pub(crate) fn over(mut self, texts: Kept) -> Tables {
        if let Some(files) = &mut self.files {
            files.texts = texts.into();
        }
        self
    }

    /// Whether how `from` writes the item `whole` may go by the headers of files that it does not reach: a library of files other than its own reaches the item's.
    pub(crate) fn files_may_tell(&self, whole: &str, from: &str) -> bool {
        let Some(files) = &self.files else {
            return false;
        };
        let other = |k: usize| files.project.libraries[k].name != first_name(from);
        (files.project.library(first_name(whole))).is_some_and(|its| {
            files.project.libraries[its].src().is_some() && other(its)
                || (files.of_files.iter()).any(|&k| files.reach(its)[k] && other(k))
        })
    }

    /// For the module `from`, whose paths can begin in a library if `first` holds of its name. Those libraries count, and all that they reach, since a row of a file leads into no other. Its own
    /// library is no beginning. If a host named a table, every other library is one: a host need not list what a library depends on.
    pub(crate) fn reached_from(&self, from: &str, first: impl Fn(&str) -> bool) -> Within {
        self.files.as_ref().map_or_else(Default::default, |files| {
            let all = &files.project.libraries;
            let first = |it: &str| it != first_name(from) && (!self.named.is_empty() || first(it));
            let first = (0..all.len()).filter(|&k| first(&all[k].name));
            Within {
                libraries: files.onward(first.collect(), |k| &all[k].deps),
                read_for: Default::default(),
            }
        })
    }

    /// The holders of the rows in a host's tables that have [`Row::gives_its_levels`] for the item under its own name.
    pub(crate) fn give_its_levels(&self, module: &str, item: &str) -> Vec<String> {
        if self.named.is_empty() {
            return Vec::new();
        }
        let rows = self.named_rows(module, Some(item)).into_iter();
        let rows = rows.filter(|row| row.gives_its_levels && row.spelling == item);
        rows.map(|row| row.holder).collect()
    }

    /// The rows that denote the module `module`, or its item `item`, in other libraries than that of `from`. Of libraries of files, only those `within` count.
    pub(crate) fn rows_for(
        &self,
        (module, item): (&str, Option<&str>),
        from: &str,
        within: &Within,
    ) -> Vec<Row> {
        let made = (self.files.iter()).flat_map(|files| files.rows_for(module, item, within));
        let made: Vec<Row> = made.collect();
        let rows = self.named_rows(module, item).into_iter().chain(made);
        rows.filter(|row| first_name(&row.holder) != first_name(from))
            .collect()
    }

    /// The rows for the module, or for its item, in the tables that the host named.
    fn named_rows(&self, module: &str, item: Option<&str>) -> Vec<Row> {
        let key = format!("{module}\t{}\t", item.unwrap_or_default());
        let rows = |(table, known): (&Table, &mut Known)| {
            table.rows(Some(&key), known).unwrap_or_default()
        };
        let mut seen = self.seen.lock().unwrap_or_else(PoisonError::into_inner);
        let (known, found) = &mut *seen;
        known.resize_with(self.named.len(), Known::default);
        let named = found.entry(key.clone()).or_insert_with(|| {
            let mut all = Vec::new();
            for row in self.named.iter().zip(known).flat_map(rows) {
                all.extend((!all.contains(&row)).then_some(row));
            }
            all
        });
        named.clone()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A search finds the rows that a walk over the whole table finds, whatever was searched before it, in a file and in memory.
    #[test]
    fn a_search_finds_what_a_walk_finds() {
        let row = |module: String, item: Option<String>, holder: &str| Row {
            spelling: item.clone().unwrap_or("m".into()),
            module,
            item,
            holder: holder.to_string(),
            private_to: None,
            unfoldable: false,
            gives_its_levels: false,
        };
        let modules = |library: &'static str| {
            let below = (0..400).map(move |k| format!("{library}.M{k}"));
            below.chain([library.to_string()])
        };
        let of = |libraries: [&'static str; 2], holder: &'static str| {
            let modules = libraries.into_iter().flat_map(modules);
            table(modules.flat_map(|it| {
                let items = [None, Some("x".to_string()), Some("xy".to_string())];
                items.map(|item| row(it.clone(), item, holder))
            }))
        };
        let file = std::env::temp_dir().join(format!("antt-passes-{}", std::process::id()));
        let (one, other) = (of(["a", "a-b"], "f.A"), of(["a-b", "c"], "f.A"));
        std::fs::write(&file, [b"before", &one[..], b"a\t\tafter"].concat()).expect("written");
        let named = [
            Table::InAFile(file.clone(), 6..6 + one.len() as u64),
            Table::Bytes(other.into()),
        ];
        let all: Vec<Row> = named.iter().flat_map(Table::all).collect();
        let tables = Tables::new(&named, None);
        let asked = ["a", "a-b", "b", "c", "d", "0"]
            .into_iter()
            .flat_map(modules);
        for module in asked.chain(["a.M", "c.M4000"].map(String::from)) {
            for item in [None, Some("x"), Some("y")] {
                let its = |it: &&Row| it.module == module && it.item.as_deref() == item;
                let mut walked: Vec<Row> = all.iter().filter(its).cloned().collect();
                walked.dedup();
                assert_eq!(
                    tables.rows_for((&module, item), "z", &Within::default()),
                    walked,
                    "{module} {item:?}"
                );
            }
        }
        let _ = std::fs::remove_file(file);
    }
}
