// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! THE RECORD OF WHAT WAS JUDGED: by it a check that is asked for many roots visits only those that an edit can have moved.
//!
//! A module's check is a function of its text, of what it reaches, of the `mod` lines and given children on the way to that, of the project file, the options and
//! the build (docs/packaging.md §4.3a, "What stands above a change"). So a root that was judged once, and of which none of these is other than its judge saw it,
//! STANDS AS JUDGED: it need not be visited.
//!
//! The record is one file of the cache directory ([`FILE`]); the runs under `--allow-holes` have one of their own beside it ([`Of`]). It has a LINE for each module that some run took from a valid checked file, or made from source and wrote a file for, and for each root that was stopped before its first declaration. (One more line is no module's: `HELD_TOGETHER` in `session/standing.rs`.) EACH LINE STANDS BY ITSELF, under its
//! DEEP MARK ([`deep`]): a hash of the run's key, of the module's own mark and its file's content, of its ancestors' shapes, and of the deep marks of the modules that it imports, as the run that judged it
//! held them. A later run asks every mark anew, works the deep marks out from the bottom up over the lines' own edges, and lets a root stand only if its deep mark
//! comes out as its line has it (and neither [`Line::visited`] nor [`Line::under`] stands against it). So a line that is stale, lost, or written by a run over other roots costs a visit, and never a yes.
//! A text that is checked again may come out otherwise all the same, by a fault. So once a run believes a line, each module beneath it must come out with the content that its own line states, or the run starts over ([`Ids`]).
//! A root whose deep mark fails may still hold by its NEAR MARK ([`near`]; `session/standing/above.rs`).
//!
//! TRUST: the record is believed as a checked file is, a file that antt wrote into the cache directory.

use crate::records::{Reader, put_str, put_uint};
use crate::scope::Led;
use crate::span::Span;
use antt_text::hash::{Digest, Sha256};

/// The record's name in the cache directory. No module's file has it: those all end in `.oantt`.
pub(crate) const FILE: &str = "judged";

const MAGIC: &[u8] = b"antt-judged-41\n";

/// Which of a cache directory's two records. A run under `--allow-holes` says more of a module than a run without the flag, and its key is another. So it keeps
/// lines of its own, in a file of its own, and two runs over one directory, one with the flag and one without, do not write over one another's lines. Each file begins with words of its
/// own, so that a copy of the one is not read as the other.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum Of {
    /// [`FILE`]
    #[default]
    Plain,
    WithHoles,
}

impl Of {
    pub(crate) fn file(self) -> &'static str {
        match self {
            Of::Plain => FILE,
            Of::WithHoles => "judged-with-holes",
        }
    }

    fn magic(self) -> &'static [u8] {
        match self {
            Of::Plain => MAGIC,
            Of::WithHoles => b"antt-judged-with-holes-42\n",
        }
    }
}

/// The flags of a line that has [`Line::below`], [`Line::unread`], [`Line::by_its_head`], [`Line::sum`], [`Line::writes_names`] and [`Line::under`].
const BELOW: u64 = 16;
const UNREAD: u64 = 32;
const BY_ITS_HEAD: u64 = 64;
const SUM: u64 = 128;
const WRITES_NAMES: u64 = 256;
const UNDER: u64 = 512;

/// How many bytes a line's hashes take.
const HASHES: usize = 224;

/// No line.
const NONE: u32 = u32::MAX;

/// The names that a run's new lines name, each kept once. A line has some 36 edges, so the lines name their modules by these numbers, and what a name's number
/// in the file will be is worked out once a name, not once an edge ([`Record::write`]).
#[derive(Default)]
pub(crate) struct Named {
    names: Vec<String>,
    index: crate::hash::TextMap<String, u32>,
}

impl Named {
    /// The number of `name` here.
    pub(crate) fn number(&mut self, name: &str) -> u32 {
        if let Some(&known) = self.index.get(name) {
            return known;
        }
        let new = self.names.len() as u32;
        self.names.push(name.to_string());
        self.index.insert(name.to_string(), new);
        new
    }
}

/// A line, as a run makes it. Modules are named by their numbers in the [`Named`] that goes with the lines.
#[derive(Clone, Debug)]
pub(crate) struct Line {
    pub name: u32,
    /// what says that the module is what it was: a hash of its [`crate::session::Modules::mark`], or of the hash that stands for its source
    pub mark: Digest,
    /// [`shape`]
    pub shape: Digest,
    /// whether that is of children that were given for the module: then it does not stand under the module's mark, as a text's `mod` lines do
    pub given: bool,
    /// [`deep`]
    pub deep: Digest,
    /// [`near`]
    pub near: Digest,
    pub face: Face<Fixed>,
    /// its file states how names are written, which goes by all that the module reaches ([`crate::artifact::Header::written`])
    pub writes_names: bool,
    /// If what is said of it may go by the tables of what libraries pass on: a hash of the run's key and of those. It stands only under the same, though what imports it may.
    pub under: Option<Digest>,
    /// the modules that it imports or names by a path, in the order of its edges; then what else its check looked at; then the children that its `mod` lines declare, unless it was stopped
    pub edges: Vec<(u32, Edge)>,
    /// [`crate::session::ModuleReport::walked`], if the module has a text and was not stopped
    pub walked: Vec<(u32, Span, Led)>,
    pub library: Option<String>,
    pub declarations: usize,
    pub items: usize,
    /// how long its checked file is, in bytes, as it lay at the module's place in the cache's own directory when the line was made; 0: none lay there
    pub bytes: u64,
    /// What tells that file from any other (`session::below::mark_of`), if the run judged or wrote it there. A file that another run has put there can have the same length.
    pub sum: Option<String>,
    /// whether its file names a native extension: a run lists such modules ([`crate::session::LibraryChecked::cached_with_natives`])
    pub natives: bool,
    /// It does not stand itself, though what imports it may: its checked file states a declaration that was refused, and serves the module's readers alone
    /// ([`crate::artifact::Stated::refused`]), and the line does not say the refusals. Every run checks such a module anew. Or it only waits, over a refusal at the step limit, and every run visits it.
    /// Or its words may rest on files that it does not reach.
    pub visited: bool,
    /// [`crate::session::ModuleReport::over_a_file_in_part`]
    pub over_in_part: bool,
    /// Its checked file lay in a directory below the cache's own, and not in that one. The length is asked on the same side again: a file of another text can have
    /// the very length, and one may lie below where the module's own is gone. The string tells that file from any other (`session::below::mark_of`).
    pub below: Option<String>,
    /// That string is under its deep mark ([`with_its_file`]): the file is a lower step's, and no stated hash holds it. Such a file is forgiven some of what it read (`crate::carried`), so two
    /// files of one text can both be taken, with other items.
    pub by_its_head: bool,
    /// what a run says of the module while it leaves it unopened, or what stopped it
    pub says: Option<crate::artifact::Says>,
    /// what the graph needs of the module where it is not read, if it need not be (`session::standing::Unread`); of the line `HELD_TOGETHER`, its ids
    pub unread: Option<String>,
}

impl Line {
    /// A line that speaks of no checked file, with nothing but its name and its three hashes.
    pub(crate) fn of_no_file(name: u32, [mark, shape, deep]: [Digest; 3]) -> Line {
        Line {
            name,
            mark,
            shape,
            given: false,
            deep,
            near: NO_MARK,
            face: Face {
                content: Fixed(NO_MARK),
                graph: NO_MARK,
                holes: 0,
                stands: 0,
                shown: NO_MARK,
            },
            writes_names: false,
            under: None,
            edges: Vec::new(),
            walked: Vec::new(),
            library: None,
            declarations: 0,
            items: 0,
            bytes: 0,
            sum: None,
            natives: false,
            visited: false,
            over_in_part: false,
            below: None,
            by_its_head: false,
            says: None,
            unread: None,
        }
    }
}

/// A mark that never comes out. As a content hash: no file.
pub(crate) const NO_MARK: Digest = Digest([0; 32]);

/// A module's FACE: what the check of a module that imports it or looks at it can see of it, but for its place in the tree of modules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Face<Id = Digest> {
    /// of its checked file ([`crate::artifact::content_hash`]): as a line states it, or [`Fixed`]
    pub content: Id,
    /// [`graph_mark`]
    pub graph: Digest,
    /// under `--allow-holes`: a sum of the holes under each of its items
    pub holes: u128,
    /// its layer and height in the unfolding order, which follow from `graph`
    pub stands: u64,
    /// its own share of `graph`: what the display may ask of it ([`crate::elab::around::Node::hash`])
    pub shown: Digest,
}

impl<Id> Face<Id> {
    pub(crate) fn with<Other>(self, content: Other) -> Face<Other> {
        let Face {
            graph,
            holes,
            stands,
            shown,
            ..
        } = self;
        Face {
            content,
            graph,
            holes,
            stands,
            shown,
        }
    }
}

/// WHAT EACH MODULE IS IN ONE ATTEMPT OF A CHECK: the content hash of its checked file, or [`NO_MARK`] if it has none. A name gets its id once: from a line that the run believes
/// (`session/standing`), when it holds above an edit, or at the end of its turn. The table goes by a hash of the name.
pub(crate) struct Ids(crate::hash::Map<u128, Digest>);

/// An id that [`Ids`] holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Fixed(Digest);

impl Fixed {
    pub(crate) fn id(self) -> Digest {
        self.0
    }
}

impl Ids {
    pub(crate) fn with_room_for(names: usize) -> Ids {
        Ids(crate::hash::Map::with_capacity(names))
    }

    /// Gives `name` the id `id`. `None`: it has another.
    pub(crate) fn fix(&mut self, name: &str, id: Digest) -> Option<Fixed> {
        let is = *self.0.entry(half(name.as_bytes())).or_insert(id);
        (is == id).then_some(Fixed(id))
    }

    pub(crate) fn of(&self, name: &str) -> Option<Fixed> {
        self.0.get(&half(name.as_bytes())).copied().map(Fixed)
    }

    /// The face that a line states of `name`, if the module has the id that the line states.
    pub(crate) fn as_stated(&self, name: &str, face: Face) -> Option<Face<Fixed>> {
        Some(face.with(self.of(name).filter(|it| it.0 == face.content)?))
    }
}

/// A hash of the import graph from a module down: the names, which modules have kernel items, [`Face::shown`], and which imports count for the unfolding order (`imports`: each one's own mark,
/// and that).
pub(crate) fn graph_mark(
    (name, has_items, shown): (&str, bool, Digest),
    mut imports: Vec<(Digest, bool)>,
) -> Digest {
    imports.sort_unstable_by_key(|(mark, counts)| (mark.0, !counts));
    imports.dedup_by_key(|(mark, _)| *mark);
    let mut h = Sha256::new();
    h.bytes(b"antt-graph-1");
    h.bytes(name.as_bytes());
    h.u64(u64::from(has_items));
    h.bytes(&shown.0);
    for (mark, counts) in imports {
        h.bytes(&mark.0);
        h.u64(u64::from(counts));
    }
    h.finish()
}

/// A module's name and face, with its own shape and its ancestors' (`shapes`), in one hash.
pub(crate) fn seen(name: &str, shapes: &[Digest], face: &Face) -> Digest {
    let mut h = Sha256::new();
    h.bytes(name.as_bytes());
    h.bytes(&face.holes.to_le_bytes());
    for it in [&face.content, &face.graph].into_iter().chain(shapes) {
        h.bytes(&it.0);
    }
    h.finish()
}

/// A module's NEAR MARK: as [`deep`], but that `edges` has [`seen`] of each module, and not its deep mark. It moves only with what the module's check could see.
pub(crate) fn near<'a>(
    (key, name, mark): (&Digest, &str, &Digest),
    shapes: &[Digest],
    edges: impl Iterator<Item = Result<Digest, &'a str>>,
) -> Digest {
    deep(key, name, mark, &NO_MARK, shapes.iter().copied(), edges)
}

/// What a line's edge leads to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Edge {
    /// a module that the line's module imports or names by a path: all that it is bears on the check
    Import = 0,
    /// a module that a lower step's file brings into the graph, since its check looked at it: as an import, but that the module's table does not reach it
    Brought = 1,
    /// a child that a `mod` line of the module declares: only that it can be had bears on the check
    Child = 2,
    /// a module that its check looked at and that is on none of its edges (a `saw` line of its file): as an import, but that no answer lists it as one
    Saw = 3,
    /// an import by a `use` line that nothing uses: it counts for nothing in the unfolding order
    Idle = 4,
}

impl Edge {
    /// Whether the module at its end is in the graph for this module's sake.
    pub(crate) fn fetches(self) -> bool {
        matches!(self, Edge::Import | Edge::Idle | Edge::Brought)
    }
}

/// A module's SHAPE: the children that its `mod` lines declare or that are given for it, each with whether it is `pub`; and which of the two it is (`given`).
pub(crate) fn shape<'a>(given: bool, children: impl Iterator<Item = (&'a str, bool)>) -> Digest {
    let mut h = Sha256::new();
    h.bytes(b"antt-shape-1");
    h.u64(u64::from(given));
    for (name, public) in children {
        h.bytes(name.as_bytes());
        h.u64(u64::from(public));
    }
    h.finish()
}

/// The mark that goes into the deep mark: the module's own, with the content of its file ([`Face::content`]), and with `head`, the head of that file, if the line goes by it ([`Line::by_its_head`]).
pub(crate) fn with_its_file(mark: Digest, content: Digest, head: Option<&str>) -> Digest {
    let mut h = Sha256::new();
    h.bytes(&mark.0);
    h.bytes(&content.0);
    h.bytes(head.unwrap_or_default().as_bytes());
    h.finish()
}

/// A module's DEEP MARK. `shape`: its own. `ancestors`: theirs. `edges`: for each module that it imports the deep mark of that; or the name of a child that its `mod` lines declare, which
/// can be had.
pub(crate) fn deep<'a>(
    key: &Digest,
    name: &str,
    mark: &Digest,
    shape: &Digest,
    ancestors: impl Iterator<Item = Digest>,
    edges: impl Iterator<Item = Result<Digest, &'a str>>,
) -> Digest {
    let mut h = Sha256::new();
    h.bytes(b"antt-deep-1");
    h.bytes(&key.0);
    h.bytes(name.as_bytes());
    h.bytes(&mark.0);
    h.bytes(&shape.0);
    for shape in ancestors {
        h.bytes(&shape.0);
    }
    h.bytes(b"edges");
    for edge in edges {
        match edge {
            Ok(deep) => h.bytes(&deep.0),
            Err(child) => {
                h.bytes(b"child");
                h.bytes(child.as_bytes());
            }
        }
    }
    h.finish()
}

/// What a line holds beside its hashes and its edges, as it is read: the fields of those names of [`Line`].
#[derive(Debug)]
pub(crate) struct Rest<'r> {
    pub library: Option<&'r str>,
    pub declarations: usize,
    pub items: usize,
    pub bytes: u64,
    pub natives: bool,
    pub given: bool,
    pub visited: bool,
    pub over_in_part: bool,
    pub below: Option<&'r str>,
    pub by_its_head: bool,
    /// [`crate::artifact::Says`]
    pub says: Option<[&'r str; crate::artifact::SAID]>,
    pub unread: Option<&'r str>,
    pub sum: Option<&'r str>,
    pub face: Face,
    pub writes_names: bool,
    pub under: Option<Digest>,
}

/// Drops the line of the module `name` from the record `of` in the cache directory `dir`. A line that is marked to be visited stays ([`Line::visited`]): every run visits such a module, and
/// without the line nothing above it could stand.
pub(crate) fn forget(dir: &std::path::Path, of: Of, name: &str) {
    let record = Record::read_of(dir, of);
    let dropped = (record.number(name).filter(|&k| record.has_a_line(k)))
        .filter(|&k| !(record.rest(k)).is_some_and(|line| line.visited || line.keeps_refusals()));
    if let Some(dropped) = dropped {
        record.write(dir, &Named::default(), Vec::new(), &[dropped]);
    }
}

impl Rest<'_> {
    /// Whether it says the refusals of its module. Such a line stays too: they hold under its deep mark, whatever lies at the file's place.
    pub(crate) fn keeps_refusals(&self) -> bool {
        (self.says).is_some_and(|says| crate::session::KeptRefusals::is_said_by(says[6]))
    }
}

fn put_walked(
    out: &mut Vec<u8>,
    rows: impl ExactSizeIterator<Item = (u32, Span, Led)>,
    number: &[u32],
) {
    put_uint(out, rows.len() as u64);
    for (to, at, by) in rows {
        let by_name = u64::from(by == Led::ByName);
        put_uint(out, u64::from(number[to as usize]) * 2 + by_name);
        put_uint(out, u64::from(at.start));
        put_uint(out, u64::from(at.end.wrapping_sub(at.start)));
    }
}

fn walked_from(r: &mut Reader<'_>) -> Option<(u32, Span, Led)> {
    let mut number = || u32::try_from(r.uint().ok()?).ok();
    let (to, start, length) = (number()?, number()?, number()?);
    let end = start.wrapping_add(length);
    let by = [Led::ByAnItem, Led::ByName][to as usize % 2];
    Some((to / 2, Span { start, end }, by))
}

/// Where a line's parts lie in the record's bytes.
#[derive(Clone, Copy, Debug)]
struct At {
    name: u32,
    /// the mark, and behind it the shape, the deep mark, the near mark and the three hashes of the face
    hashes: u32,
    /// in [`Record::edges`]
    edges: (u32, u32),
    /// [`Line::walked`]
    walked: u32,
    /// the library, the counts, the flags, what it says
    rest: u32,
    end: u32,
}

/// The record as a run reads it. Nothing of a line is copied out until it is asked for.
#[derive(Default)]
pub(crate) struct Record {
    /// which of the directory's two it is, and so where [`Record::write`] puts it
    of: Of,
    bytes: Vec<u8>,
    /// every name that the record knows, a line's or an edge's, sorted
    names: Vec<(u32, u32)>,
    /// by name: its line
    line_of: Vec<u32>,
    lines: Vec<At>,
    /// eight times the number of the name, and the [`Edge`]
    edges: Vec<u32>,
    /// by a sum of the name: its number
    index: crate::hash::Map<u64, u32>,
}

/// Half of the SHA-256 of `bytes`, where a checksum would not do: an author can make two names or lists that have one checksum.
pub(crate) fn half(bytes: &[u8]) -> u128 {
    u128::from_le_bytes(*Sha256::digest(bytes).0.first_chunk().expect("it has 32"))
}

/// A checksum: against damage, and for an index whose hits are confirmed.
pub(crate) fn sum(bytes: &[u8]) -> u64 {
    let mut h = crate::checksum::Xxh64::new();
    h.update(bytes);
    h.finish()
}

impl Record {
    /// The plain record in the cache directory `dir` ([`Record::read_of`]).
    #[cfg(test)]
    pub(crate) fn read(dir: &std::path::Path) -> Record {
        Self::read_of(dir, Of::Plain)
    }

    /// The record `of` in the cache directory `dir`. Empty if there is none, if it is another build's, or if it is not whole.
    pub(crate) fn read_of(dir: &std::path::Path, of: Of) -> Record {
        let bytes = std::fs::read(dir.join(of.file())).unwrap_or_default();
        Self::parse(bytes, of).unwrap_or_else(|| Record::empty(of))
    }

    pub(crate) fn empty(of: Of) -> Record {
        Record {
            of,
            ..Record::default()
        }
    }

    fn parse(bytes: Vec<u8>, of: Of) -> Option<Record> {
        // (places in the file are kept in 32 bits)
        let body = (bytes.len().checked_sub(8)).filter(|_| u32::try_from(bytes.len()).is_ok())?;
        if sum(&bytes[..body]).to_le_bytes() != bytes[body..] || !bytes.starts_with(of.magic()) {
            return None;
        }
        let mut r = Reader {
            bytes: &bytes[..body],
            pos: of.magic().len(),
        };
        if r.str().ok()? != crate::artifact::kernel_id() {
            return None;
        }
        // (each name and each line takes a byte at the least: so a forged count asks for no more room than a small multiple of the file's length)
        let n = Some(r.uint().ok()? as usize).filter(|&n| n <= body)?;
        let (mut names, mut index) = (Vec::with_capacity(n), crate::hash::Map::default());
        let mut last: Option<&str> = None;
        for k in 0..n {
            let name = r.str().ok()?;
            // (in order, each once: [`Record::write`] goes by that)
            if last.replace(name).is_some_and(|last| last >= name) {
                return None;
            }
            names.push(((r.pos - name.len()) as u32, name.len() as u32));
            index.insert(sum(name.as_bytes()), k as u32);
        }
        let m = Some(r.uint().ok()? as usize).filter(|&m| m <= n)?;
        let (mut lines, mut edges) = (Vec::with_capacity(m), Vec::new());
        let mut line_of = vec![NONE; n];
        for k in 0..m {
            let name = r.uint().ok()? as u32;
            // (at most one line for a name: a second makes the record unreadable)
            if std::mem::replace(line_of.get_mut(name as usize)?, k as u32) != NONE {
                return None;
            }
            let hashes = r.pos as u32;
            r.take(HASHES).ok()?;
            let from = edges.len() as u32;
            for _ in 0..r.uint().ok()? {
                let edge = r.uint().ok()? as u32;
                if (edge / 8) as usize >= n {
                    return None;
                }
                edges.push(edge);
            }
            let walked = r.pos as u32;
            for _ in 0..r.uint().ok()? {
                walked_from(&mut r).filter(|it| (it.0 as usize) < n)?;
            }
            let rest = r.pos as u32;
            r.str().ok()?;
            for _ in 0..6 {
                r.uint().ok()?;
            }
            let flags = r.uint().ok()?;
            r.take(if flags & UNDER == 0 { 0 } else { 32 }).ok()?;
            let texts = u64::from((flags & (BELOW | UNREAD | SUM)).count_ones());
            for _ in 0..r.uint().ok()? + texts {
                r.str().ok()?;
            }
            lines.push(At {
                name,
                hashes,
                edges: (from, edges.len() as u32),
                walked,
                rest,
                end: r.pos as u32,
            });
        }
        (r.pos == body).then_some(())?;
        Some(Record {
            of,
            bytes,
            names,
            line_of,
            lines,
            edges,
            index,
        })
    }

    pub(crate) fn names(&self) -> usize {
        self.names.len()
    }

    fn text(&self, (at, len): (u32, u32)) -> &str {
        // (held to be UTF-8 when the record was parsed)
        std::str::from_utf8(&self.bytes[at as usize..(at + len) as usize]).unwrap_or_default()
    }

    pub(crate) fn name(&self, k: u32) -> &str {
        self.text(self.names[k as usize])
    }

    /// The number of the name `name`, if the record knows it.
    pub(crate) fn number(&self, name: &str) -> Option<u32> {
        let k = *self.index.get(&sum(name.as_bytes()))?;
        (self.name(k) == name).then_some(k)
    }

    fn at(&self, k: u32) -> Option<&At> {
        self.lines.get(self.line_of[k as usize] as usize)
    }

    pub(crate) fn has_a_line(&self, k: u32) -> bool {
        self.line_of[k as usize] != NONE
    }

    pub(crate) fn mark(&self, k: u32) -> Option<Digest> {
        Some(self.hash_at(self.at(k)?.hashes))
    }

    fn hash_at(&self, at: u32) -> Digest {
        let mut h = [0u8; 32];
        h.copy_from_slice(&self.bytes[at as usize..at as usize + 32]);
        Digest(h)
    }

    pub(crate) fn shape(&self, k: u32) -> Option<Digest> {
        Some(self.hash_at(self.at(k)?.hashes + 32))
    }

    pub(crate) fn deep(&self, k: u32) -> Option<Digest> {
        Some(self.hash_at(self.at(k)?.hashes + 64))
    }

    pub(crate) fn near(&self, k: u32) -> Option<Digest> {
        Some(self.hash_at(self.at(k)?.hashes + 96))
    }

    /// [`Face::content`], with nothing else read.
    pub(crate) fn content(&self, k: u32) -> Option<Digest> {
        Some(self.hash_at(self.at(k)?.hashes + 128))
    }

    /// [`Rest::face`], with less read.
    pub(crate) fn face(&self, k: u32) -> Option<Face> {
        self.face_and_rest(k).map(|it| it.1)
    }

    fn unpacked(e: u32) -> (u32, Edge) {
        let kind = match e % 8 {
            0 => Edge::Import,
            1 => Edge::Brought,
            2 => Edge::Child,
            3 => Edge::Saw,
            _ => Edge::Idle,
        };
        (e / 8, kind)
    }

    /// The edges of the line of `k`: each the number of a name, and what it is.
    pub(crate) fn edges(&self, k: u32) -> impl Iterator<Item = (u32, Edge)> + '_ {
        let (from, to) = self.at(k).map_or((0, 0), |at| at.edges);
        (self.edges[from as usize..to as usize].iter()).map(|&e| Self::unpacked(e))
    }

    /// The edge at place `i` of the line of `k`.
    pub(crate) fn edge(&self, k: u32, i: u32) -> Option<(u32, Edge)> {
        let (from, to) = self.at(k)?.edges;
        (self.edges[from as usize..to as usize].get(i as usize)).map(|&e| Self::unpacked(e))
    }

    /// [`Line::walked`] of the line of `k`.
    pub(crate) fn walked(&self, k: u32) -> impl ExactSizeIterator<Item = (u32, Span, Led)> + '_ {
        let at = self.at(k).map_or(0..0, |at| at.walked..at.rest);
        let bytes = &self.bytes[at.start as usize..at.end as usize];
        let mut r = Reader { bytes, pos: 0 };
        let rows = r.uint().unwrap_or(0);
        (0..rows as usize).map(move |_| walked_from(&mut r).expect("read when it was parsed"))
    }

    /// Of the line of `k`: the library and the counts, the face, and a reader of what follows.
    #[allow(clippy::type_complexity)]
    fn face_and_rest(&self, k: u32) -> Option<((Option<&str>, usize, usize), Face, Reader<'_>)> {
        let at = self.at(k)?;
        let mut r = Reader {
            bytes: &self.bytes,
            pos: at.rest as usize,
        };
        let library = Some(r.str().ok()?).filter(|l| !l.is_empty());
        let (declarations, items) = (r.uint().ok()? as usize, r.uint().ok()? as usize);
        let face = Face {
            content: self.hash_at(at.hashes + 128),
            graph: self.hash_at(at.hashes + 160),
            holes: u128::from(r.uint().ok()?) << 64 | u128::from(r.uint().ok()?),
            stands: r.uint().ok()?,
            shown: self.hash_at(at.hashes + 192),
        };
        Some(((library, declarations, items), face, r))
    }

    /// The rest of the line of `k`.
    pub(crate) fn rest(&self, k: u32) -> Option<Rest<'_>> {
        let ((library, declarations, items), face, mut r) = self.face_and_rest(k)?;
        let (bytes, flags) = (
            r.uint().ok()?,
            Some(r.uint().ok()?).filter(|&flags| flags < 2 * UNDER)?,
        );
        let under = match flags & UNDER {
            0 => None,
            _ => Some(Digest(r.hash().ok()?)),
        };
        let says = match r.uint().ok()? {
            0 => None,
            n if n == crate::artifact::SAID as u64 => {
                let mut says = [""; crate::artifact::SAID];
                for said in &mut says {
                    *said = r.str().ok()?;
                }
                Some(says)
            }
            _ => return None,
        };
        Some(Rest {
            library,
            declarations,
            items,
            bytes,
            natives: flags & 1 != 0,
            given: flags & 2 != 0,
            visited: flags & 4 != 0,
            over_in_part: flags & 8 != 0,
            by_its_head: flags & BY_ITS_HEAD != 0,
            writes_names: flags & WRITES_NAMES != 0,
            under,
            face,
            says,
            below: match flags & BELOW {
                0 => None,
                _ => Some(r.str().ok()?),
            },
            unread: match flags & UNREAD {
                0 => None,
                _ => Some(r.str().ok()?),
            },
            sum: match flags & SUM {
                0 => None,
                _ => Some(r.str().ok()?),
            },
        })
    }

    /// The record that lies in `dir`, if another run has written it since this one was read.
    fn written_since(&self, dir: &std::path::Path) -> Option<Record> {
        use std::io::{Read, Seek};
        let (mut file, mut sum) = (std::fs::File::open(dir.join(self.of.file())).ok()?, [0; 8]);
        file.seek(std::io::SeekFrom::End(-8)).ok()?;
        file.read_exact(&mut sum).ok()?;
        let other = (!self.bytes.ends_with(&sum)).then(|| Record::read_of(dir, self.of));
        other.filter(|it| !it.bytes.is_empty())
    }

    /// Writes into `dir`, whole or not at all, this record with the lines `made` in place of those that it had for their modules, and without the lines of `dropped`. If another run has
    /// written the record meanwhile, the change is made to that record, so its lines stay. A record that cannot be written costs the next run time.
    pub(crate) fn write(
        &self,
        dir: &std::path::Path,
        named: &Named,
        made: Vec<Line>,
        dropped: &[u32],
    ) {
        let Some(now) = self.written_since(dir) else {
            return self.put(dir, named, made, dropped);
        };
        let dropped = dropped.iter().filter_map(|&k| now.number(self.name(k)));
        now.put(dir, named, made, &dropped.collect::<Vec<_>>());
    }

    /// [`Record::write`], over whatever lies there.
    fn put(&self, dir: &std::path::Path, named: &Named, mut made: Vec<Line>, dropped: &[u32]) {
        // the names: the old ones, and what the new lines name; and for each of the latter its number in the file
        let known: Vec<Option<u32>> = named.names.iter().map(|name| self.number(name)).collect();
        // (a name that no line names after all is not written: the file is a function of its lines)
        let mut used = vec![false; named.names.len()];
        for line in &made {
            used[line.name as usize] = true;
            let walked = line.walked.iter().map(|it| it.0);
            (line.edges.iter().map(|it| it.0).chain(walked))
                .for_each(|to| used[to as usize] = true);
        }
        let mut new: Vec<u32> = (0..named.names.len() as u32)
            .filter(|&id| used[id as usize] && known[id as usize].is_none())
            .collect();
        new.sort_unstable_by(|&a, &b| named.names[a as usize].cmp(&named.names[b as usize]));
        let mut names: Vec<&str> = Vec::with_capacity(self.names.len() + new.len());
        let mut number = vec![0u32; named.names.len()];
        // (by old number: the new one)
        let mut moved = Vec::with_capacity(self.names.len());
        let mut coming = new.iter().copied().peekable();

        for k in 0..self.names.len() as u32 {
            let old = self.name(k);
            while let Some(id) = coming.next_if(|&id| named.names[id as usize].as_str() < old) {
                number[id as usize] = names.len() as u32;
                names.push(&named.names[id as usize]);
            }
            moved.push(names.len() as u32);
            names.push(old);
        }
        for id in coming {
            number[id as usize] = names.len() as u32;
            names.push(&named.names[id as usize]);
        }
        for (id, known) in known.iter().enumerate() {
            if let Some(k) = known {
                number[id] = moved[*k as usize];
            }
        }
        // (the numbers go by the order of the names)
        made.sort_by_key(|line| number[line.name as usize]);
        // (room for all at once: a record of 80,000 lines has 30 MB)
        let room = self.bytes.len()
            + names.iter().map(|name| name.len() + 2).sum::<usize>()
            + made
                .iter()
                .map(|line| HASHES + 32 + 3 * line.edges.len())
                .sum::<usize>();
        let mut out = Vec::with_capacity(room);
        out.extend_from_slice(self.of.magic());
        put_str(&mut out, &crate::artifact::kernel_id());
        put_uint(&mut out, names.len() as u64);
        for name in &names {
            put_str(&mut out, name);
        }
        let mut gone = vec![false; self.names.len()];
        for &k in dropped {
            gone[k as usize] = true;
        }
        for line in &made {
            if let Some(k) = known[line.name as usize] {
                gone[k as usize] = true;
            }
        }
        let kept: Vec<&At> = (self.lines.iter())
            .filter(|at| !gone[at.name as usize])
            .collect();
        put_uint(&mut out, (kept.len() + made.len()) as u64);
        // (in the order of the names, as both lists are)
        let (mut kept, mut made) = (kept.into_iter().peekable(), made.iter().peekable());
        loop {
            let old_first = match (kept.peek(), made.peek()) {
                (None, None) => break,
                (Some(at), Some(line)) => moved[at.name as usize] < number[line.name as usize],
                (old, _) => old.is_some(),
            };
            if old_first {
                let at = kept.next().expect("peeked");
                put_uint(&mut out, u64::from(moved[at.name as usize]));
                out.extend_from_slice(&self.bytes[at.hashes as usize..][..HASHES]);
                let edges = &self.edges[at.edges.0 as usize..at.edges.1 as usize];
                put_uint(&mut out, edges.len() as u64);
                for &e in edges {
                    put_uint(&mut out, u64::from(moved[(e / 8) as usize] * 8 + e % 8));
                }
                put_walked(&mut out, self.walked(at.name), &moved);
                out.extend_from_slice(&self.bytes[at.rest as usize..at.end as usize]);
            } else {
                let line = made.next().expect("peeked");
                put_uint(&mut out, u64::from(number[line.name as usize]));
                let (marks, face) = ([line.mark, line.shape, line.deep, line.near], &line.face);
                let of_the_face = [&face.content.0, &face.graph, &face.shown];
                for it in marks.iter().chain(of_the_face) {
                    out.extend_from_slice(&it.0);
                }
                put_uint(&mut out, line.edges.len() as u64);
                for &(to, edge) in &line.edges {
                    put_uint(&mut out, u64::from(number[to as usize] * 8 + edge as u32));
                }
                put_walked(&mut out, line.walked.iter().copied(), &number);
                put_str(&mut out, line.library.as_deref().unwrap_or_default());
                put_uint(&mut out, line.declarations as u64);
                put_uint(&mut out, line.items as u64);
                put_uint(&mut out, (face.holes >> 64) as u64);
                put_uint(&mut out, face.holes as u64);
                put_uint(&mut out, face.stands);
                put_uint(&mut out, line.bytes);
                let flags = [
                    line.natives,
                    line.given,
                    line.visited,
                    line.over_in_part,
                    line.below.is_some(),
                    line.unread.is_some(),
                    line.by_its_head,
                    line.sum.is_some(),
                    line.writes_names,
                    line.under.is_some(),
                ];
                put_uint(&mut out, (0..10).map(|k| u64::from(flags[k]) << k).sum());
                out.extend(line.under.iter().flat_map(|it| it.0));
                put_uint(&mut out, line.says.as_ref().map_or(0, |s| s.len()) as u64);
                let texts = line.below.iter().chain(&line.unread).chain(&line.sum);
                for said in line.says.iter().flatten().chain(texts) {
                    put_str(&mut out, said);
                }
            }
        }
        let sum = sum(&out);
        out.extend_from_slice(&sum.to_le_bytes());
        // (A run under `--allow-holes` that took every file from a directory below has written nothing yet, and its own directory may not be there: it is made, since roots can stand by these
        // lines. Without the flag a root that has a file stands only over one of the cache's own directory: where that is not there, nothing is written, as ever.)
        let made = match self.of {
            Of::WithHoles => std::fs::create_dir_all(dir),
            Of::Plain => Ok(()),
        };
        let _ =
            made.and_then(|()| crate::atomic_write::write_atomic(&dir.join(self.of.file()), &out));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn digest(of: u8) -> Digest {
        Digest([of; 32])
    }

    fn line(named: &mut Named, name: &str, of: u8, edges: &[(&str, Edge)]) -> Line {
        Line {
            name: named.number(name),
            mark: digest(of),
            shape: digest(of + 1),
            given: of.is_multiple_of(7),
            deep: digest(of + 2),
            near: digest(of + 3),
            face: Face {
                content: Fixed(digest(of + 4)),
                graph: digest(of + 5),
                holes: u128::from(of) << 70 | 1,
                stands: u64::from(of) + 6,
                shown: digest(of + 7),
            },
            writes_names: of.is_multiple_of(3),
            under: of.is_multiple_of(3).then(|| digest(of + 6)),
            edges: edges.iter().map(|(n, e)| (named.number(n), *e)).collect(),
            walked: (edges.iter())
                .map(|(n, e)| {
                    let (start, end) = (u32::from(of), u32::MAX - u32::from(of));
                    let by = [Led::ByAnItem, Led::ByName][usize::from(e.fetches())];
                    (named.number(&format!("{n}.W")), Span { start, end }, by)
                })
                .collect(),
            library: of.is_multiple_of(2).then(|| "lib".to_string()),
            declarations: usize::from(of),
            items: usize::from(of) * 3,
            bytes: u64::from(of) * 100,
            sum: of.is_multiple_of(3).then(|| "s".to_string()),
            natives: of.is_multiple_of(3),
            visited: of.is_multiple_of(5),
            unread: of.is_multiple_of(3).then(|| "u".to_string()),
            over_in_part: of.is_multiple_of(11),
            below: of.is_multiple_of(13).then(|| "b".to_string()),
            by_its_head: of.is_multiple_of(3),
            says: (!of.is_multiple_of(2)).then(|| {
                [
                    "[1]", "2 3", "[]", "7", "[8]", "[9]", "[10]", "[11]", "[12]", "[13]",
                ]
                .map(str::to_string)
            }),
        }
    }

    fn folder(label: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("antt-judged-{label}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("a folder");
        dir
    }

    /// All of a line, as it is read back.
    fn read_back(r: &Record, name: &str) -> Option<String> {
        let k = r.number(name).filter(|&k| r.has_a_line(k))?;
        let edges: Vec<_> = r
            .edges(k)
            .map(|(to, e)| (r.name(to).to_string(), e))
            .collect();
        let walked: Vec<_> = (r.walked(k).map(|(to, at, by)| (r.name(to), at, by))).collect();
        Some(format!(
            "{:?} {:?} {:?} {edges:?} {walked:?} {:?}",
            r.mark(k),
            r.shape(k),
            r.deep(k),
            r.rest(k)
        ))
    }

    /// What is written is read back, field for field; a name that only an edge has is known and has no line.
    #[test]
    fn a_record_is_read_back_as_it_was_written() {
        let mut named = Named::default();
        let dir = folder("back");
        let lines = vec![
            line(
                &mut named,
                "p.B",
                3,
                &[("p.A", Edge::Import), ("p.B.C", Edge::Child)],
            ),
            line(&mut named, "p.A", 10, &[]),
            // (7: its shape is of given children)
            line(&mut named, "p.G", 7, &[]),
        ];
        Record::default().write(&dir, &named, lines, &[]);
        let r = Record::read(&dir);
        assert_eq!(r.names(), 6);
        let g = read_back(&r, "p.G").expect("a line");
        assert!(
            g.contains(
                "natives: false, given: true, visited: false, over_in_part: false, below: None"
            ),
            "{g}"
        );
        let b = read_back(&r, "p.B").expect("a line");
        assert!(b.contains(r#"[("p.A", Import), ("p.B.C", Child)]"#), "{b}");
        assert!(b.contains(r#"[("p.A.W", Span { start: 3, end: 4294967292 }, ByName), ("p.B.C.W", Span { start: 3, end: 4294967292 }, ByAnItem)]"#), "{b}");
        assert!(
            b.contains(r#"Rest { library: None, declarations: 3, items: 9, bytes: 300, natives: true, given: false, visited: false, over_in_part: false, below: None, by_its_head: true, says: Some(["[1]", "2 3", "[]", "7", "[8]", "[9]", "[10]", "[11]", "[12]", "[13]"]), unread: Some("u"), sum: Some("s"), face: Face { content: 0707"#),
            "{b}"
        );
        assert!(b.contains("08, holes: 3541774862152233910273, stands: 9, shown: 0a0a"));
        assert!(b.contains("0a }, writes_names: true, under: Some(0909"));
        let a = read_back(&r, "p.A").expect("a line");
        assert!(
            a.contains(r#"Rest { library: Some("lib"), declarations: 10, items: 30, bytes: 1000, natives: false, given: false, visited: true, over_in_part: false, below: None, by_its_head: false, says: None, unread: None, sum: None, face: Face { content: 0e0e"#),
            "{a}"
        );
        assert!(r.number("p.B.C").is_some() && read_back(&r, "p.B.C").is_none());
        assert!(r.number("p.Z").is_none());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A later write keeps the lines that it does not touch, whatever new names come to stand between the old ones; it replaces a line that is made anew, and drops one that it is told to drop.
    #[test]
    fn a_later_write_keeps_what_it_does_not_touch() {
        let mut named = Named::default();
        let dir = folder("later");
        let first = vec![
            line(
                &mut named,
                "p.B",
                3,
                &[("p.A", Edge::Import), ("p.D", Edge::Saw)],
            ),
            line(&mut named, "p.A", 10, &[]),
            line(&mut named, "p.D", 7, &[("p.A", Edge::Import)]),
        ];
        Record::default().write(&dir, &named, first, &[]);
        let r = Record::read(&dir);
        let (b, dropped) = (read_back(&r, "p.B"), r.number("p.D").expect("known"));
        // (with names of its own, as a later run has)
        let mut named = Named::default();
        let second = vec![
            line(&mut named, "p.A", 11, &[("a.First", Edge::Import)]),
            line(&mut named, "p.C", 4, &[("p.B", Edge::Import)]),
        ];
        r.write(&dir, &named, second, &[dropped]);
        let r = Record::read(&dir);
        assert_eq!(read_back(&r, "p.B"), b, "an untouched line moved");
        assert!(
            read_back(&r, "p.A")
                .expect("a line")
                .contains(r#"[("a.First", Import)]"#)
        );
        assert!(
            read_back(&r, "p.C")
                .expect("a line")
                .contains(r#"[("p.B", Import)]"#)
        );
        assert!(read_back(&r, "p.D").is_none(), "a dropped line is there");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Of two runs that have read one record, the one that writes later keeps the lines of the other, and what either has dropped stays away.
    #[test]
    fn two_runs_at_one_time_keep_one_anothers_lines() {
        let (mut named, dir) = (Named::default(), folder("runs"));
        let first = ["p.B", "p.D", "p.F"].map(|name| line(&mut named, name, 3, &[]));
        Record::default().write(&dir, &named, first.into(), &[]);
        let (one, other) = (Record::read(&dir), Record::read(&dir));
        for (r, of, [new, both, dropped]) in [
            (one, 4, ["p.A", "p.B", "p.D"]),
            (other, 5, ["p.C", "p.B", "p.F"]),
        ] {
            let mut named = Named::default();
            let made = [new, both].map(|name| line(&mut named, name, of, &[]));
            let dropped = r.number(dropped).expect("known");
            r.write(&dir, &named, made.into(), &[dropped]);
        }
        let r = Record::read(&dir);
        let marks = ["p.A", "p.B", "p.C", "p.D", "p.F"].map(|it| r.mark(r.number(it)?));
        let [four, five] = [4, 5].map(|of| Some(digest(of)));
        assert_eq!(marks, [four, five, five, None, None]);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A record that is not whole, or is another build's, is as good as none.
    #[test]
    fn a_record_that_is_not_whole_is_none() {
        let mut named = Named::default();
        let dir = folder("whole");
        let lines = vec![
            line(&mut named, "p.A", 10, &[]),
            line(&mut named, "p.B", 3, &[("p.A", Edge::Import)]),
        ];
        Record::default().write(&dir, &named, lines, &[]);
        let whole = std::fs::read(dir.join(FILE)).expect("written");
        assert_eq!(Record::read(&dir).names(), 3);
        let mut flipped = whole.clone();
        flipped[whole.len() / 2] ^= 1;
        let of_another_build = {
            let mut bytes = whole[..whole.len() - 8].to_vec();
            // (a byte of the build's id, and the sum made anew over it)
            bytes[MAGIC.len() + 3] ^= 1;
            let sum = sum(&bytes);
            bytes.extend_from_slice(&sum.to_le_bytes());
            bytes
        };
        for bytes in [
            &whole[..whole.len() - 1],
            &whole[..7],
            &[],
            &flipped[..],
            &of_another_build[..],
        ] {
            std::fs::write(dir.join(FILE), bytes).expect("written");
            assert_eq!(Record::read(&dir).names(), 0);
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A directory's two records: each is written to its own file and read from there, and a copy of the one under the name of the other is as good as none, since each
    /// begins with words of its own.
    #[test]
    fn a_copy_of_the_one_record_is_not_read_as_the_other() {
        let dir = folder("two");
        for (of, name, edge) in [(Of::Plain, "p.A", "p.X"), (Of::WithHoles, "p.B", "p.Y")] {
            let mut named = Named::default();
            let lines = vec![line(&mut named, name, 3, &[(edge, Edge::Import)])];
            Record::read_of(&dir, of).write(&dir, &named, lines, &[]);
        }
        let (plain, with_holes) = (
            Record::read_of(&dir, Of::Plain),
            Record::read_of(&dir, Of::WithHoles),
        );
        assert!(read_back(&plain, "p.A").is_some() && plain.number("p.B").is_none());
        assert!(read_back(&with_holes, "p.B").is_some() && with_holes.number("p.A").is_none());
        let [a, b] = [Of::Plain, Of::WithHoles].map(|of| dir.join(of.file()));
        let (was_a, was_b) = (
            std::fs::read(&a).expect("written"),
            std::fs::read(&b).expect("written"),
        );
        std::fs::write(&a, was_b).expect("written");
        std::fs::write(&b, was_a).expect("written");
        for of in [Of::Plain, Of::WithHoles] {
            assert_eq!(Record::read_of(&dir, of).names(), 0, "{of:?}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// [`forget`] drops lines in the record that it is given, and leaves the directory's other record alone. A line that is marked to be visited stays.
    #[test]
    fn lines_are_forgotten_in_the_record_that_is_named_alone() {
        let dir = folder("forget");
        for of in [Of::Plain, Of::WithHoles] {
            let mut named = Named::default();
            // (5: marked to be visited)
            let lines = vec![
                line(&mut named, "p.A", 3, &[]),
                line(&mut named, "p.B", 4, &[]),
                line(&mut named, "p.V", 5, &[]),
            ];
            Record::read_of(&dir, of).write(&dir, &named, lines, &[]);
        }
        let lines = |of: Of| {
            let r = Record::read_of(&dir, of);
            ["p.A", "p.B", "p.V"].map(|name| read_back(&r, name).is_some())
        };
        let other = std::fs::read(dir.join(Of::Plain.file())).expect("written");
        for name in ["p.A", "p.V", "p.Unknown"] {
            forget(&dir, Of::WithHoles, name);
        }
        assert_eq!(lines(Of::WithHoles), [false, true, true]);
        assert_eq!(lines(Of::Plain), [true, true, true]);
        assert!(std::fs::read(dir.join(Of::Plain.file())).expect("there") == other);
        forget(&dir, Of::Plain, "p.B");
        assert_eq!(lines(Of::Plain), [true, false, true]);
        assert_eq!(lines(Of::WithHoles), [false, true, true]);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Two lines for one name: no writer makes such a record, and it is read as none.
    #[test]
    fn a_record_with_two_lines_for_a_name_is_none() {
        let mut named = Named::default();
        let dir = folder("twice");
        let lines = vec![
            line(&mut named, "p.A", 10, &[]),
            line(&mut named, "p.B", 3, &[]),
        ];
        Record::default().write(&dir, &named, lines, &[]);
        let r = Record::read(&dir);
        // (a line begins with its name's number, here one byte, and the hashes follow)
        let at = r.lines[1].hashes as usize - 1;
        let mut bytes = r.bytes[..r.bytes.len() - 8].to_vec();
        assert_eq!((bytes[at], r.lines[0].name), (1, 0));
        bytes[at] = 0;
        let sum = sum(&bytes);
        bytes.extend_from_slice(&sum.to_le_bytes());
        std::fs::write(dir.join(FILE), bytes).expect("written");
        assert_eq!(Record::read(&dir).names(), 0);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A walked module that the record does not name, or a number of over 32 bits: such a record is read as none.
    #[test]
    fn a_record_with_an_ill_made_row_is_none() {
        let mut named = Named::default();
        let dir = folder("rows");
        let lines = vec![line(&mut named, "p.A", 3, &[("p.B", Edge::Import)])];
        Record::default().write(&dir, &named, lines, &[]);
        let r = Record::read(&dir);
        let (at, n, over) = (r.lines[0], r.names() as u64, 1 << 32);
        for (row, holds) in [
            ([2 * n - 1, 0, 0], true),
            ([2 * n, 0, 0], false),
            ([over, 0, 0], false),
            ([0, over, 0], false),
            ([0, 0, over], false),
        ] {
            let mut bytes = r.bytes[..at.walked as usize].to_vec();
            [1].iter()
                .chain(&row)
                .for_each(|&it| put_uint(&mut bytes, it));
            bytes.extend_from_slice(&r.bytes[at.rest as usize..r.bytes.len() - 8]);
            bytes.extend_from_slice(&sum(&bytes).to_le_bytes());
            assert_eq!(Record::parse(bytes, Of::Plain).is_some(), holds, "{row:?}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// The deep mark goes by each thing that it is said to go by, and by the order of the edges.
    #[test]
    fn the_deep_mark_goes_by_all_that_stands_under_it() {
        let of =
            |key: u8, name: &str, mark: u8, shape: u8, above: &[u8], edges: &[Result<u8, &str>]| {
                deep(
                    &digest(key),
                    name,
                    &digest(mark),
                    &digest(shape),
                    above.iter().map(|&a| digest(a)),
                    edges.iter().map(|e| e.map(digest)),
                )
            };
        let base = of(1, "p.M", 2, 3, &[4, 5], &[Ok(6), Ok(7), Err("p.M.C")]);
        let others = [
            of(9, "p.M", 2, 3, &[4, 5], &[Ok(6), Ok(7), Err("p.M.C")]),
            of(1, "p.N", 2, 3, &[4, 5], &[Ok(6), Ok(7), Err("p.M.C")]),
            of(1, "p.M", 9, 3, &[4, 5], &[Ok(6), Ok(7), Err("p.M.C")]),
            of(1, "p.M", 2, 9, &[4, 5], &[Ok(6), Ok(7), Err("p.M.C")]),
            of(1, "p.M", 2, 3, &[4, 9], &[Ok(6), Ok(7), Err("p.M.C")]),
            of(1, "p.M", 2, 3, &[4], &[Ok(5), Ok(6), Ok(7), Err("p.M.C")]),
            of(1, "p.M", 2, 3, &[4, 5], &[Ok(7), Ok(6), Err("p.M.C")]),
            of(1, "p.M", 2, 3, &[4, 5], &[Ok(6), Ok(9), Err("p.M.C")]),
            of(1, "p.M", 2, 3, &[4, 5], &[Ok(6), Ok(7), Err("p.M.D")]),
            of(1, "p.M", 2, 3, &[4, 5], &[Ok(6), Ok(7)]),
        ];
        for (k, other) in others.iter().enumerate() {
            assert_ne!(base, *other, "case {k}");
        }
    }
}
