// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The table of globals, the resolution table and the scope checker's errors.

use super::*;
use crate::carried::shelf::Shelf;

/// A source file known to the session.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
pub struct FileId(pub u32);

/// Where a name is bound.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
pub struct Site {
    pub file: FileId,
    pub span: Span,
}

/// What a global name denotes, as far as scope checking cares.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum GlobalKind {
    Def,
    Sort,
    /// a constructor of the given sort
    Con {
        sort: GlobalId,
    },
    Record,
    /// the projection function `R.f` of a record's field, with the fixity the record's body
    /// declared for it, if any (an `open` gives it to the name it brings in)
    Field {
        record: GlobalId,
        index: u32,
        fixity: Option<Fixity>,
        /// marked `pub`. A field that is not can be named, and a value of its record made, only in the record's
        /// module and the modules below it
        public: bool,
        /// If an `open` line stands under it: whether that is marked `pub`. Where the record has no field `x`, `r.x` means `r.f.x` for this field `f`:
        /// in the record's module and the modules below it, and everywhere if the line is `pub`.
        opened: Option<bool>,
    },
    /// a `where`-bound definition lifted to top level
    Lifted,
    /// a `ruleset`: a name for a list of lemmas, which the kernel never hears of
    Set,
    /// `unfolding K = (f, g)`: a name for a symbol of the kernel's, which is no term
    Bundle,
    /// a tactic: a name for Rust code of the elaborator, which the kernel never hears of. At the head of an application the name
    /// takes the items after it by the tactic's shapes, which are these, and then its options ([`crate::tactic`]); it is no term.
    Tactic(&'static [crate::tactic::Shape], crate::tactic::Besides),
}

impl GlobalKind {
    /// Whether its name may stand on an `unfolding` line.
    pub(crate) fn may_be_unfolded(self) -> bool {
        matches!(self, GlobalKind::Def | GlobalKind::Bundle)
    }
}

/// One admitted global, as far as scope checking needs to know it (the session keeps the rest:
/// its kernel identity, type, level and implicit parameters, the modules it was declared in).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct GlobalEntry {
    pub name: String,
    pub kind: GlobalKind,
    pub site: Site,
}

/// The session's table of globals; [`GlobalId`] indexes `entries`. The session enters rows in it. Whoever reads it for a scope check, or for a
/// plug-in, reads it through [`Looks`], which records each look: its fields and its reading functions are on the lists of
/// `crates/antt-elab/clippy.toml`.
#[allow(
    clippy::disallowed_fields,
    reason = "the type's own declaration: what is derived for it reads its fields. (An `expect` is not handed on to what is derived)"
)]
#[derive(Clone, Debug, Default)]
pub struct GlobalTable {
    /// the id of the first of `entries`
    first: u32,
    /// the rows that were set aside for all threads ([`GlobalTable::set_aside`])
    below: Option<Arc<crate::sparse::Parts<GlobalTable>>>,
    shelves: Arc<crate::sparse::Parts<Shelf>>,
    pub entries: Vec<GlobalEntry>,
    /// by data type, the definitions that antt has derived for it (`Y.diag`, `Y.ap_c`, …: s6 §6.7), which are rows of no table. A type has
    /// not all of them, and which it has goes by its declaration. Filled by the session when the type is admitted, and from a loaded
    /// module's artifact. A type that has none, or is not admitted yet, has no entry
    pub derived_for: std::collections::BTreeMap<GlobalId, Vec<crate::ast::Derived>>,
    /// the definitions that are marked `pattern`. Filled where they are declared, and from a loaded module's artifact
    pub patterns: std::collections::BTreeSet<GlobalId>,
    /// likewise those that are marked `instance`
    pub instances: std::collections::BTreeSet<GlobalId>,
    /// the constructors and fields among `entries`, kept by `push` and `cut_back`: nothing else may write `entries`
    members: std::collections::BTreeSet<Member>,
}

/// Whose it is, a hash of its name, and its row.
type Member = (GlobalId, u64, GlobalId);

fn hash_of(name: &str) -> u64 {
    std::hash::BuildHasher::hash_one(&antt_terms::store::FixedState::default(), name)
}

impl GlobalEntry {
    fn as_a_member(&self, row: GlobalId) -> Option<Member> {
        match self.kind {
            GlobalKind::Con { sort: of } | GlobalKind::Field { record: of, .. } => {
                Some((of, hash_of(antt_text::names::bare(&self.name)), row))
            }
            _ => None,
        }
    }
}

#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "the table's own code"
)]
impl GlobalTable {
    /// Of `globals`, those with members written after a dot (`R.f`, `Y.diag`): records and data sorts.
    pub fn namespaces(&self, globals: impl Iterator<Item = GlobalId>) -> Set<GlobalId> {
        globals
            .filter(|g| match self.shelf(*g) {
                Some(shelf) => shelf.is_a_record(*g),
                None => (self.entry(*g))
                    .is_some_and(|e| matches!(e.kind, GlobalKind::Record | GlobalKind::Sort)),
            })
            .collect()
    }

    #[inline]
    fn shelf(&self, g: GlobalId) -> Option<&Shelf> {
        crate::elab::parts::shelf_with(&self.shelves, g)
    }

    pub(crate) fn shelves(&mut self, shelf: &Arc<Shelf>) {
        self.shelves.add(shelf.ids(), shelf);
    }

    /// The file that declares `g`.
    pub(crate) fn file_of(&self, g: GlobalId) -> FileId {
        (self.shelf(g)).map_or_else(|| self.get(g).site.file, Shelf::file)
    }

    /// The rows of the cluster of `g`, if that is on a shelf.
    fn shelved_with(&self, g: GlobalId) -> Option<impl Iterator<Item = (GlobalId, &GlobalEntry)>> {
        let shelf = self.shelf(g)?;
        Some(shelf.with(g).map(|it| (it, &shelf.row(it).entry)))
    }

    pub fn push(&mut self, e: GlobalEntry) -> GlobalId {
        let row = GlobalId(self.len() as u32);
        assert!(
            row.0 < crate::elab::parts::end_of_ids(self.first),
            "a fault in antt, not in your text: too many names came in at once for several threads. Try -j 1, and please report this"
        );
        self.members.extend(e.as_a_member(row));
        self.entries.push(e);
        row
    }

    /// The constructors or fields of `owner` in its part, in the table's order. `named`: those whose name may be this, so compare the names.
    fn members(&self, owner: GlobalId, named: Option<&str>) -> Vec<(GlobalId, &GlobalEntry)> {
        if let Some(rows) = self.shelved_with(owner) {
            let its =
                |(g, e): &(_, &GlobalEntry)| e.as_a_member(*g).is_some_and(|it| it.0 == owner);
            return rows.filter(its).collect();
        }
        let (part, hash) = (self.with(owner), named.map(hash_of));
        let from = (owner, hash.unwrap_or(0), GlobalId(0));
        let to = (owner, hash.unwrap_or(u64::MAX), GlobalId(u32::MAX));
        let row = |it: &Member| (it.2, &part.entries[(it.2.0 - part.first) as usize]);
        let mut found: Vec<_> = part.members.range(from..=to).map(row).collect();
        found.sort_unstable_by_key(|it| it.0);
        found
    }

    /// The part that holds the row `g`, with what is kept by that row.
    #[inline]
    pub(crate) fn with(&self, g: GlobalId) -> &GlobalTable {
        match &self.below {
            Some(below) if g.0.wrapping_sub(self.first) as usize >= self.entries.len() => {
                below.with(g.0).unwrap_or(self)
            }
            _ => self,
        }
    }

    #[inline]
    pub fn entry(&self, g: GlobalId) -> Option<&GlobalEntry> {
        let part = self.with(g);
        (part.entries.get(g.0.wrapping_sub(part.first) as usize))
            .or_else(|| Some(&self.shelf(g)?.row(g).entry))
    }

    /// The rows from `g` to the end of its part; of a row on a shelf, those of its cluster.
    pub(crate) fn from(&self, g: GlobalId) -> impl Iterator<Item = (GlobalId, &GlobalEntry)> {
        let part = self.with(g);
        let here = part.entries.get(g.0.wrapping_sub(part.first) as usize..);
        let shelved = self.shelved_with(g);
        let here = (g.0..).map(GlobalId).zip(here.unwrap_or_default());
        here.chain(shelved.into_iter().flatten())
    }

    /// The rows of this part.
    fn here(&self) -> impl Iterator<Item = (GlobalId, &GlobalEntry)> {
        (self.first..).map(GlobalId).zip(&self.entries)
    }

    /// Every row that is on no shelf.
    pub(crate) fn all(&self) -> impl Iterator<Item = (GlobalId, &GlobalEntry)> {
        let parts = (self.below.iter().flat_map(|below| below.from(0))).chain([self]);
        parts.flat_map(GlobalTable::here)
    }

    pub(crate) fn is_a_pattern(&self, g: GlobalId) -> bool {
        match self.shelf(g) {
            Some(shelf) => shelf.is_a_pattern(g),
            None => self.with(g).patterns.contains(&g),
        }
    }

    pub(crate) fn is_an_instance(&self, g: GlobalId) -> bool {
        match self.shelf(g) {
            Some(shelf) => shelf.is_an_instance(g),
            None => self.with(g).instances.contains(&g),
        }
    }

    /// An empty part over the same rows, whose first id is `first`.
    pub(crate) fn beside(&mut self, first: u32) -> GlobalTable {
        GlobalTable {
            first,
            below: Some(Arc::clone(self.below.get_or_insert_default())),
            shelves: Arc::clone(&self.shelves),
            ..GlobalTable::default()
        }
    }

    /// The rows so far are for all threads to read from now on, and the table goes on at `next`.
    pub(crate) fn set_aside(&mut self, next: u32) {
        let fresh = self.beside(next);
        let mut part = std::mem::replace(self, fresh);
        let below = part.below.take().expect("just made");
        if !part.entries.is_empty() {
            crate::hash::fit(&mut part.entries);
            below.add(part.first..part.len() as u32, &Arc::new(part));
        } else {
            assert!(part.derived_for.is_empty() && part.patterns.is_empty());
            assert!(part.instances.is_empty());
        }
    }

    /// Takes out the rows from number `len` on, and their marks.
    pub(crate) fn cut_back(&mut self, len: usize) {
        let gone = self.entries.drain(len - self.first as usize..);
        for (row, e) in (len as u32..).zip(gone) {
            _ = (e.as_a_member(GlobalId(row))).map(|it| self.members.remove(&it));
        }
        self.patterns.split_off(&GlobalId(len as u32));
        self.instances.split_off(&GlobalId(len as u32));
    }

    /// How many rows there are: what [`GlobalTable::rewind`] goes back to.
    pub fn len(&self) -> usize {
        self.first as usize + self.entries.len()
    }

    /// Takes out every row from number `len` on: those that a scope check with [`NamesOnly`] entered.
    pub fn rewind(&mut self, len: usize) {
        self.cut_back(len);
        assert!(
            (self.derived_for.keys()).all(|owner| (owner.0 as usize) < len),
            "internal error: a row that has members was taken out of the table of globals; this is a bug in antt, not in the file being checked: please report this"
        );
    }

    /// `g` is marked `instance`.
    pub(crate) fn mark_instance(&mut self, g: GlobalId) {
        self.instances.insert(g);
    }

    /// `g` is marked `pattern`.
    pub(crate) fn mark_pattern(&mut self, g: GlobalId) {
        self.patterns.insert(g);
    }

    /// The marks `pattern` and `instance` of the definitions or the set `names` of a refused group, under the ids that [`enter_unscoped`] is about to give them. (Ahead, since the session copies the mark as it enters the rows.)
    pub(crate) fn mark_ahead(
        &mut self,
        names: &[(TokIx, GlobalKind, Option<Span>)],
        (pattern, instance): (bool, bool),
    ) {
        if (names.iter()).all(|it| matches!(it.1, GlobalKind::Def | GlobalKind::Set)) {
            let next = self.len() as u32;
            let ids = (0..names.len() as u32).map(|k| GlobalId(next + k));
            self.patterns.extend(ids.clone().filter(|_| pattern));
            self.instances.extend(ids.filter(|_| instance));
        }
    }

    pub fn get(&self, g: GlobalId) -> &GlobalEntry {
        self.entry(g).expect("a row of the table of globals")
    }
}

/// What a look at a row through [`Looks`] hands out: all of the row that a scope check, or what a plug-in builds, may go by.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Row<'g> {
    pub name: &'g str,
    pub kind: GlobalKind,
}

/// What was looked at through a [`Looks`]. A module's checked file holds a read for each mark that is of another
/// module's item, so the file is taken again only while all that was looked at stands. (A mark that was made for printing counts only if something is printed.)
#[derive(Debug, Default)]
pub(crate) struct LookedAt {
    /// the rows that were looked at. (There is one of these for each group that a plug-in submits, so it must not grow with the session's table.)
    rows: std::cell::RefCell<Set<GlobalId>>,
    /// the items whose members [`Looks::again`] has put among `rows`
    with_members: std::cell::RefCell<Set<GlobalId>>,
    /// the rows that were looked at under [`LookedAt::for_what_is_printed`]
    for_prints: std::cell::RefCell<Set<GlobalId>>,
}

impl LookedAt {
    pub(crate) fn row(&self, g: GlobalId) {
        self.rows.borrow_mut().insert(g);
    }

    /// The rows that were looked at, in the order of their ids.
    pub(crate) fn rows(&self) -> Vec<GlobalId> {
        self.rows.borrow().sorted().copied().collect()
    }

    /// Runs `work`, whose result is used only for printing. Its looks are kept apart until [`LookedAt::something_is_printed`].
    pub(crate) fn for_what_is_printed<R>(&self, work: impl FnOnce() -> R) -> R {
        let before = (self.rows.take(), self.with_members.take());
        let made = work();
        self.with_members.replace(before.1);
        let looked = self.rows.replace(before.0);
        self.for_prints.borrow_mut().absorb_copies(&looked);
        made
    }

    /// The looks that were kept apart count like the others.
    pub(crate) fn something_is_printed(&self) {
        (self.rows.borrow_mut()).absorb_copies(&self.for_prints.borrow());
    }

    /// Add what `other` holds.
    pub(crate) fn absorb(&self, other: &LookedAt) {
        self.rows.borrow_mut().absorb_copies(&other.rows.borrow());
        (self.for_prints.borrow_mut()).absorb_copies(&other.for_prints.borrow());
    }
}

/// The session's table of globals as the scope checker and a plug-in read it: EVERY LOOK LEAVES A MARK ([`LookedAt`]), found or not. A question
/// that would take a walk of the table is a method here. Three doors leave no mark: [`Looks::file_of`]; [`Looks::as_its_table_says`];
/// and [`Looks::for_words_and_the_editor`], which is the only way from here to the table's fields. The table's fields and the second door
/// are on `clippy.toml`'s lists.
#[derive(Clone, Copy)]
pub(crate) struct Looks<'g> {
    table: &'g GlobalTable,
    marks: &'g LookedAt,
}

#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "this is where a look at the table is made and marked"
)]
impl<'g> Looks<'g> {
    pub(crate) fn new(table: &'g GlobalTable, marks: &'g LookedAt) -> Looks<'g> {
        Looks { table, marks }
    }

    /// The row `g`. Panics if it is none.
    pub(crate) fn get(self, g: GlobalId) -> Row<'g> {
        self.row(g).expect("a row of the session's table")
    }

    /// The row `g`, if it is one.
    pub(crate) fn row(self, g: GlobalId) -> Option<Row<'g>> {
        self.whole_row(g).map(|e| Row {
            name: &e.name,
            kind: e.kind,
        })
    }

    /// The row `g` with its `site`, for a plug-in ([`crate::plugin::Scope::global`]). The mark does not hold the site.
    pub(crate) fn whole_row(self, g: GlobalId) -> Option<&'g GlobalEntry> {
        let e = self.table.entry(g)?;
        self.marks.row(g);
        Some(e)
    }

    /// The first member `name` of `owner`, in the table's order, whose kind `wanted` takes. What it finds
    /// is marked: that row's hash says whose it is. Where it finds nothing, `owner` is marked, whose hash says what there is inside it.
    /// An `owner` that is no row has nothing inside it, and leaves no mark: there is nothing that a read could be of.
    fn inside(
        self,
        owner: GlobalId,
        name: &str,
        wanted: fn(&GlobalKind) -> bool,
    ) -> Option<GlobalId> {
        self.table.entry(owner)?;
        let mut members = self.table.members(owner, Some(name)).into_iter();
        let is_it = |e: &GlobalEntry| wanted(&e.kind) && antt_text::names::bare(&e.name) == name;
        let found = members.find(|(_, e)| is_it(e)).map(|(g, _)| g);
        self.marks.row(found.unwrap_or(owner));
        found
    }

    /// Whether `g` is marked `pattern`. Its row's hash holds the answer.
    pub(crate) fn is_a_pattern(self, g: GlobalId) -> bool {
        self.marks.row(g);
        self.table.is_a_pattern(g)
    }

    /// The projection function of `record`'s field `name`, if it has one.
    pub(crate) fn field_of(self, record: GlobalId, name: &str) -> Option<GlobalId> {
        self.inside(record, name, |it| matches!(it, GlobalKind::Field { .. }))
    }

    /// The fields of `record`, in their order.
    pub(crate) fn fields_of(self, record: GlobalId) -> Vec<GlobalId> {
        if self.whole_row(record).is_none() {
            return Vec::new();
        }
        (self.table.members(record, None).into_iter())
            .filter(|(_, e)| matches!(e.kind, GlobalKind::Field { .. }))
            .map(|(g, _)| g)
            .inspect(|g| self.marks.row(*g))
            .collect()
    }

    /// The constructor `name` of the data type `sort`, if it has one.
    pub(crate) fn con_of(self, sort: GlobalId, name: &str) -> Option<GlobalId> {
        self.inside(sort, name, |it| matches!(it, GlobalKind::Con { .. }))
    }

    /// Whether antt has derived the definition `which` for the data type `sort` ([`GlobalTable::derived_for`]). To be asked of another module's type:
    /// one of the file's own may not be admitted yet. The type's row is marked, whose hash covers what is derived for it (`crate::incr::row`).
    pub(crate) fn has_derived(self, sort: GlobalId, which: crate::ast::Derived) -> bool {
        self.row(sort).is_some()
            && (self.table.with(sort).derived_for.get(&sort))
                .is_some_and(|all| all.contains(&which))
    }

    /// The definitions that antt has derived for the data type `sort`, asked and marked as [`Looks::has_derived`] does.
    pub(crate) fn all_derived(self, sort: GlobalId) -> &'g [crate::ast::Derived] {
        match self.row(sort) {
            Some(_) => (self.table.with(sort).derived_for.get(&sort)).map_or(&[], Vec::as_slice),
            None => &[],
        }
    }

    /// The constructors of the data type `sort`, in the table's order.
    pub(crate) fn cons_of(self, sort: GlobalId) -> Vec<GlobalId> {
        if self.whole_row(sort).is_none() {
            return Vec::new();
        }
        (self.table.members(sort, None).into_iter())
            .filter(|(_, e)| matches!(e.kind, GlobalKind::Con { .. }))
            .map(|(g, _)| g)
            .inspect(|g| self.marks.row(*g))
            .collect()
    }

    /// Marks `of` and `members`, as the look did that found them inside it.
    pub(crate) fn again(self, of: GlobalId, members: &[GlobalId]) {
        if self.marks.with_members.borrow_mut().insert(of) {
            (members.iter().chain([&of])).for_each(|g| self.marks.row(*g));
        }
    }

    /// Whether `g` has members written after a dot ([`GlobalTable::namespaces`]). The mark holds the answer.
    pub(crate) fn is_namespace(self, g: GlobalId) -> bool {
        self.row(g).is_some() && !self.table.namespaces(std::iter::once(g)).is_empty()
    }

    /// The file that declares `g`. It leaves no mark: a row's stable name says its module, so whoever holds the id by a recorded look holds
    /// this too.
    pub(crate) fn file_of(self, g: GlobalId) -> FileId {
        self.table.file_of(g)
    }

    /// For a global whose id came out of a row of a module's table ([`Said`]), with NO MARK.
    pub(crate) fn as_its_table_says(self) -> Said<'g> {
        Said(self.table)
    }

    /// The table itself, with NO MARK: for the words of a refusal, for what an editor is shown (where a name was declared), and for the
    /// lists of the unfolding help. Nothing that is learned through it may reach a verdict, a built term, or a byte of a saved file.
    pub(crate) fn for_words_and_the_editor(self) -> &'g GlobalTable {
        self.table
    }
}

/// What may be asked of a global with NO MARK. The id came out of a
/// row of a module's table, through [`Asked`], which wrote down a read of what the table says of that spelling
/// (`crate::records::ReadKind::Named`); or the table is the build's own, `Prim`'s, say, which moves only with the build. That read holds
/// each answer given here (`crate::artifact::NameRow`). A mark would hold the file to the row's whole hash as well, which covers the
/// item's type: a file would be read again for an edit to the type of a name that it brings and never uses.
///
/// A field is a row of no table of the module that declares it, so there no such read holds
/// it. Whoever brings one by a line, `use M.{R.f}`, looks at it with marks where the row is made ([`Scoper::member_row`]), and marks stay.
#[derive(Clone, Copy)]
pub(crate) struct Said<'g>(&'g GlobalTable);

#[expect(
    clippy::disallowed_methods,
    reason = "a door that leaves no mark: the type's comment says what holds each answer"
)]
impl<'g> Said<'g> {
    /// The item's own name: what `NameRow::denotes` ends in. Also of a constructor's data type, whose name `NameRow::kind` holds.
    pub(crate) fn name(self, g: GlobalId) -> &'g str {
        (self.0.shelf(g)).map_or_else(|| &*self.0.get(g).name, |shelf| shelf.name(g))
    }

    /// Whether `g` is a definition, a bundle, a data type or a record that was declared under `name`. On a shelf, also what antt has lifted, whose name no text can write.
    pub(crate) fn is_declared_as(self, g: GlobalId, name: &str) -> bool {
        let plain = |it: GlobalKind| {
            it.may_be_unfolded() || matches!(it, GlobalKind::Sort | GlobalKind::Record)
        };
        self.name(g) == name
            && match self.0.shelf(g) {
                Some(shelf) => !shelf.is_a_field(g),
                None => plain(self.0.get(g).kind),
            }
    }

    pub(crate) fn file_of(self, g: GlobalId) -> FileId {
        self.0.file_of(g)
    }

    /// If `g` is a constructor, its own data type: `NameRow::kind`.
    pub(crate) fn data_type_of(self, g: GlobalId) -> Option<GlobalId> {
        match self.0.get(g).kind {
            GlobalKind::Con { sort } => Some(sort),
            _ => None,
        }
    }

    /// Whether `g` is a record's field: `NameRow::kind`.
    pub(crate) fn is_a_field(self, g: GlobalId) -> bool {
        match self.0.shelf(g) {
            Some(shelf) => shelf.is_a_field(g),
            None => matches!(self.0.get(g).kind, GlobalKind::Field { .. }),
        }
    }

    /// Whether `g` is marked `pattern`: `NameRow::kind`.
    #[expect(clippy::disallowed_methods, reason = "as for the other answers")]
    pub(crate) fn is_a_pattern(self, g: GlobalId) -> bool {
        self.0.is_a_pattern(g)
    }

    /// Whether `g` is marked `instance`: `NameRow::kind`.
    #[expect(clippy::disallowed_methods, reason = "as for the other answers")]
    pub(crate) fn is_an_instance(self, g: GlobalId) -> bool {
        self.0.is_an_instance(g)
    }

    /// Whether `g` has members written after a dot: `NameRow::namespace`.
    pub(crate) fn has_members(self, g: GlobalId) -> bool {
        !self.0.namespaces(std::iter::once(g)).is_empty()
    }
}

/// [`Looks`] for whoever also has the session enter rows: the scope checker.
pub(crate) struct Looked<'g> {
    table: &'g mut GlobalTable,
    pub(super) marks: LookedAt,
}

impl<'g> Looked<'g> {
    pub(crate) fn new(table: &'g mut GlobalTable) -> Looked<'g> {
        Looked {
            table,
            marks: LookedAt::default(),
        }
    }

    pub(crate) fn looks(&self) -> Looks<'_> {
        Looks::new(self.table, &self.marks)
    }

    /// [`Looks::get`].
    pub(crate) fn get(&self, g: GlobalId) -> Row<'_> {
        self.looks().get(g)
    }

    /// [`Looks::file_of`].
    pub(crate) fn file_of(&self, g: GlobalId) -> FileId {
        self.looks().file_of(g)
    }

    /// Where `g` was declared, through [`Looks::for_words_and_the_editor`].
    #[expect(
        clippy::disallowed_methods,
        reason = "through the door that leaves no mark: the name says what it is for"
    )]
    pub(crate) fn site_for_words_and_the_editor(&self, g: GlobalId) -> Site {
        self.table.get(g).site
    }

    /// What a row of the resolution table holds for a name of `g`.
    pub(crate) fn for_the_editor(&self, g: GlobalId) -> LeadsTo {
        LeadsTo {
            site: self.site_for_words_and_the_editor(g),
            item: Some(g),
        }
    }

    pub(crate) fn marks(&self) -> &LookedAt {
        &self.marks
    }

    /// The table, for the session to enter rows in ([`Admit`]).
    pub(crate) fn for_the_session(&mut self) -> &mut GlobalTable {
        self.table
    }
}

/// What an occurrence is (spec §3.3), for go-to-definition and semantic coloring. Binding
/// occurrences are rows too, with the site equal to the occurrence.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum ResKind {
    /// a bound variable, with the sort its binder fixes when it does (`(i : 𝕀)`, a line, tube
    /// or `∀` binder: interval; `(φ : 𝔽)`: cofibration); a λ- or pattern-bound name is a term
    /// variable until elaboration says otherwise
    Local(LocalKind),
    Def,
    Con,
    Sort,
    Record,
    Field,
    LevelParam,
    Lifted,
    Hole,
    /// a name part of an operator application or of an operator-form left-hand side (site =
    /// the operator's declaration)
    OperatorPart,
    /// a module's name in an `import` (site = the start of that module's file)
    Module,
    /// a tactic's name at the head of a call, or a word of the call's shape (site = the tactic's)
    Tactic,
    /// the name of a set of lemmas, where `ruleset` declares it and wherever it is named
    Ruleset,
}

/// One row of the resolution table: an occurrence and its binding site. An overloaded
/// constructor name has one row per candidate (same occurrence, each candidate's site) until
/// the elaborator picks one. Projections `.f` and the labels of record terms get their rows from the
/// elaborator, which knows the record.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct Resolution {
    pub occurrence: Span,
    pub site: Site,
    pub kind: ResKind,
    /// the item that is named, if the name is an item's. In a module that a host built, several items may be declared at one site, and
    /// only this tells them apart. (It is a number of this run.)
    pub item: Option<GlobalId>,
}

/// What a row of the resolution table leads to: a site, and the item that was declared there, if it is one.
#[derive(Copy, Clone)]
pub(crate) struct LeadsTo {
    pub site: Site,
    pub item: Option<GlobalId>,
}

impl From<Site> for LeadsTo {
    fn from(site: Site) -> LeadsTo {
        LeadsTo { site, item: None }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScopeError {
    pub span: Span,
    pub message: crate::message::Message,
    pub kind: ScopeErrorKind,
}

/// A scope error proper, or the scope checker's refusal of text nested deeper than the reading
/// thread's stack can follow (its descent probes the stack budget, `antt_terms::stack`; the
/// report names that `ResourceLimit`, like the parser's and the kernel's refusals).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum ScopeErrorKind {
    #[default]
    Scope,
    ResourceLimit,
    /// not an error of the group it is reported on, which was never checked. Its block was refused
    /// elsewhere (a `module _` header, another member of its `mutual` block); or what it names or writes
    /// hangs on a refusal elsewhere (a definition declared twice, an operator that a refused `open` would
    /// have brought). Admitters report it as a rejected declaration with this as a NOTE and no error of
    /// its own
    NotChecked,
    /// a bug of antt's own, which the report names `Internal` ([`crate::elab::error::ElabError::internal`])
    Internal,
}
