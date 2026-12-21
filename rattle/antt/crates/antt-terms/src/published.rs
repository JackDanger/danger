// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a checking task sees of the session's admitted items (`docs/parallelism.md`, stage two).
//!
//! A task — one front-door check, or one item of a whole-file load — reads other items only
//! through [`Items`]: the session's tables of write-once rows, each marked with who may read it. A two-phase load's
//! items are written there as they are checked, on whatever thread checks them, under the mark of the load's [`Board`],
//! and installed afterward, in file order (`Globals::finish_checking`). A walk over a data
//! declaration additionally sees that declaration, derived but unpublished, at its own id.
//! Which of a load's items exist for a task is fixed when its item is prepared ([`Bound`]: everything
//! prepared before it), so a verdict never depends on what else has been checked by then.
//!
//! Nothing here spawns a thread or waits: the rows are `OnceLock`s, a reader of a load's
//! unwritten row is a scheduler bug (the driver's readiness rule guarantees every item a task
//! can reach is published before the task starts — `Globals::trace_within_mentions` is that
//! rule's premise, checked on every admission in debug builds), and it panics rather than block.

use crate::data::{ConSig, DataDecl};
use crate::globals::{Def, Held, ItemRef, Named, Tables};
use crate::record::RecordDecl;
use crate::syntax::{ConRef, DataId, DefId, RecordId};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};

/// Which unsettled items exist for a task: the ids of definitions, data declarations and records
/// issued before its item (outside a load: the
/// session's table lengths). The existence tests and the "(N admitted)" messages read these.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub(crate) struct Bound {
    pub(crate) defs: u32,
    pub(crate) datas: u32,
    pub(crate) records: u32,
}

impl Bound {
    /// Whether `item` is before this bound: prepared earlier in file order than the item whose
    /// bound this is (or, for the session's table lengths, already in the tables).
    pub(crate) fn includes(self, item: ItemRef) -> bool {
        match item {
            ItemRef::Def(d) => d.0 < self.defs,
            ItemRef::Data(x) => x.0 < self.datas,
            ItemRef::Record(r) => r.0 < self.records,
        }
    }
}

/// What one two-phase load is to check. Its workers write each item's row under [`Board::mark`].
#[derive(Debug)]
pub struct Board {
    /// on the rows of this load's items, until they are installed
    pub(crate) mark: u64,
    /// The items this load was begun with, by item and serial, sorted: the only ones its workers
    /// take (an item of this session that is not of this load was left out of the list, prepared
    /// since, or kept after its id was spent).
    pub(crate) expected: Vec<(ItemRef, u64)>,
    /// The board's items in file order (what `Globals::finish_checking` follows).
    order: Vec<ItemRef>,
    /// Every definition, sort and record name an item of the board declares → the FIRST item in
    /// file order declaring it: with `con_declarers`, the authority on duplicates among the
    /// load's own items, whatever order they are checked in (the rule of
    /// `docs/kernel/signatures.md` "Names", as `PreparedItem::names_free` applies it).
    first_declarer: BTreeMap<String, ItemRef>,
    /// Every constructor name an item of the board declares → the data items declaring a
    /// constructor so named, in file order. Constructors of different declarations may share a
    /// name, so this is a list, read for two questions: is the name taken for a later DEFINITION,
    /// sort or record (any entry before it is), and must the printer write a constructor by its
    /// sort, `X.c` (another declaration before the reader's bound has one so named:
    /// [`Items::con_name_shared`]).
    con_declarers: BTreeMap<String, Vec<DataId>>,
    /// Each data item's first sort name, for saying "a constructor of `X`" in a duplicate error.
    data_names: BTreeMap<DataId, String>,
}

/// The names one item of a board declares, as [`Board::new`] takes them: the item, its
/// definition / sort / record names, and its constructor names.
pub(crate) type DeclaredNames<'a> = (ItemRef, Vec<&'a str>, Vec<&'a str>);

impl Board {
    /// A board for `items` (file order), each with the names it declares.
    pub(crate) fn new(
        items: &[DeclaredNames<'_>],
        mark: u64,
        expected: Vec<(ItemRef, u64)>,
    ) -> Board {
        let mut first_declarer: BTreeMap<String, ItemRef> = BTreeMap::new();
        let mut con_declarers: BTreeMap<String, Vec<DataId>> = BTreeMap::new();
        let mut data_names: BTreeMap<DataId, String> = BTreeMap::new();
        let mut order = Vec::with_capacity(items.len());
        for (item, names, cons) in items {
            for n in names {
                first_declarer.entry((*n).to_owned()).or_insert(*item);
            }
            if let ItemRef::Data(data) = *item {
                for &n in cons {
                    con_declarers.entry(n.to_owned()).or_default().push(data);
                }
                if let Some(first) = names.first() {
                    data_names.insert(data, (*first).to_owned());
                }
            }
            order.push(*item);
        }
        Board {
            mark,
            expected,
            order,
            first_declarer,
            con_declarers,
            data_names,
        }
    }

    /// What item of this board before `bound` bears `name`, in the words of a duplicate error
    /// (`Globals::duplicate`'s): `None` if none does.
    #[cold]
    pub(crate) fn describe_holder(&self, name: &str, bound: Bound) -> Option<String> {
        match self.first_declarer(name).filter(|&by| bound.includes(by)) {
            Some(ItemRef::Def(_)) => return Some("a definition".into()),
            Some(ItemRef::Data(_)) => return Some("a data type".into()),
            Some(ItemRef::Record(_)) => return Some("a record".into()),
            None => {}
        }
        let d = self
            .con_declarers
            .get(name)?
            .iter()
            .find(|d| d.0 < bound.datas)?;
        Some(format!(
            "a constructor of `{}`",
            self.data_names.get(d).map_or("?", String::as_str)
        ))
    }

    pub fn order(&self) -> &[ItemRef] {
        &self.order
    }

    /// The first item of this board, in file order, that declares `name` as a definition, a sort
    /// or a record (if any does).
    pub(crate) fn first_declarer(&self, name: &str) -> Option<ItemRef> {
        self.first_declarer.get(name).copied()
    }

    /// Whether a data item of this board before `bound`, other than declaration `except` (if
    /// given), declares a constructor named `name`.
    pub(crate) fn con_declared_before(
        &self,
        name: &str,
        bound: Bound,
        except: Option<DataId>,
    ) -> bool {
        self.con_declarers
            .get(name)
            .is_some_and(|ds| ds.iter().any(|&d| d.0 < bound.datas && Some(d) != except))
    }
}

/// On a row that every reader sees. A settled item mentions settled items alone.
pub(crate) const SETTLED: u64 = 0;
/// On a row of a promise ([`crate::Globals::promise`]), until it is installed.
pub(crate) const PROMISED: u64 = 1;
/// On a row that no reader sees. Every greater mark is that of one holder: a hand's [`Held`] or a load's [`Board`].
pub(crate) const NOBODY: u64 = 2;

/// An item that has passed its check.
#[derive(Debug)]
pub(crate) struct Row<T> {
    pub(crate) item: T,
    pub(crate) mark: AtomicU64,
    /// The item with its body, once that has come, and the end of the body's block.
    then: OnceLock<Box<(T, u32)>>,
}

impl Row<Def> {
    pub(crate) fn give(&self, def: Def) {
        let end = def.block.end;
        let first = self.then.set(Box::new((def, end))).is_ok();
        assert!(first, "`{}` was given its body twice", self.item.name);
    }
}

const CHUNK: usize = 256;
const SHELF: usize = 2048;
const SHELVES: usize = IDS_END as usize / CHUNK / SHELF;
type Cells<T, const N: usize> = Box<[OnceLock<T>; N]>;

fn cells<T, const N: usize>() -> Cells<T, N> {
    let all: Box<[_]> = (0..N).map(|_| OnceLock::new()).collect();
    all.try_into().ok().expect("as many")
}

/// The checked items of one kind, by id. Each row is written once, by any thread, while others read.
#[derive(Debug)]
pub(crate) struct Rows<T> {
    shelves: Cells<Cells<Cells<Row<T>, CHUNK>, SHELF>, SHELVES>,
    /// one more than the greatest id that has been written or spent
    len: Box<AtomicU32>,
}

impl<T> Rows<T> {
    pub(crate) fn new() -> Rows<T> {
        let (shelves, len) = (cells(), Box::default());
        Rows { shelves, len }
    }

    #[inline(always)]
    pub(crate) fn get(&self, id: u32) -> Option<&Row<T>> {
        let id = id as usize;
        self.shelves.get(id / CHUNK / SHELF)?.get()?[id / CHUNK % SHELF].get()?[id % CHUNK].get()
    }

    pub(crate) fn set(&self, id: u32, item: T, mark: u64) {
        let at = id as usize;
        let shelf = self.shelves[at / CHUNK / SHELF].get_or_init(cells);
        let chunk = shelf[at / CHUNK % SHELF].get_or_init(cells);
        let (mark, then) = (mark.into(), OnceLock::new());
        let first = chunk[at % CHUNK].set(Row { item, mark, then }).is_ok();
        assert!(first, "#{id} published twice");
        self.reach(id + 1);
    }

    pub(crate) fn len(&self) -> u32 {
        self.len.load(Ordering::Acquire)
    }

    pub(crate) fn reach(&self, len: u32) {
        if self.len() < len {
            self.len.fetch_max(len, Ordering::AcqRel);
        }
    }
}

/// What a reader sees besides the settled rows: those under the mark `own`, and those under `also` within its bound. A body
/// that ends past `nodes` has not come yet.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Sees {
    pub(crate) own: u64,
    pub(crate) also: u64,
    pub(crate) nodes: u32,
}

/// The items of one kind as a reader sees them, by id ([`crate::Globals::defs`]): the rows, the promised items with the bodies that the reader has
/// kept, the marks that it sees, and its bound.
#[derive(Debug)]
pub struct Table<'g, T>(
    pub(crate) &'g Rows<T>,
    pub(crate) &'g [(u32, T)],
    pub(crate) Sees,
    pub(crate) u32,
);

impl<T> Clone for Table<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T> Copy for Table<'_, T> {}

impl<'g, T> Table<'g, T> {
    /// One more than the greatest id that has been written or spent, by any hand or load.
    pub fn len(self) -> usize {
        self.0.len() as usize
    }

    pub fn is_empty(self) -> bool {
        self.len() == 0
    }

    #[inline(always)]
    pub fn get(self, id: usize) -> Option<&'g T> {
        let (Table(rows, kept, sees, bound), id) = (self, u32::try_from(id).ok()?);
        let row = rows.get(id)?;
        let mark = row.mark.load(Ordering::Acquire);
        if mark != SETTLED && mark != sees.own {
            if mark != sees.also || id >= bound {
                return None;
            }
            if let Some((_, kept)) = kept.iter().find(|it| it.0 == id) {
                return Some(kept);
            }
        }
        match row.then.get().map(|then| &**then) {
            Some((item, end)) if *end <= sees.nodes => Some(item),
            _ => Some(&row.item),
        }
    }

    /// The rows from `id` on; `None` where an id holds nothing.
    pub fn from(
        self,
        id: usize,
    ) -> impl DoubleEndedIterator<Item = Option<&'g T>> + ExactSizeIterator + Clone {
        (id..self.len()).map(move |id| self.get(id))
    }

    pub fn iter(
        self,
    ) -> impl DoubleEndedIterator<Item = Option<&'g T>> + ExactSizeIterator + Clone {
        self.from(0)
    }
}

/// The tables' ids end below it (`Globals::draw`).
pub(crate) const IDS_END: u32 = 1 << 31;

/// How a printer writes a name into the format that it prints for (`Globals::writing_names`). The kernel only keeps it
/// for the session's printers.
pub type NameWriter = for<'s> fn(&'s str) -> std::borrow::Cow<'s, str>;

/// What a session carries for its front end ([`crate::Globals::carrying`]).
pub type Carried = dyn std::any::Any + Send + Sync;

/// The items a task can read: the session's tables, the load's board if any, the task's own
/// data declaration if it is one, within the task's [`Bound`]. `Copy`; lives as long as the
/// borrow of the tables.
#[derive(Clone, Copy, Debug)]
pub struct Items<'g> {
    pub(crate) tables: &'g Tables,
    own: &'g Held,
    sees: Sees,
    board: Option<&'g Board>,
    own_data: Option<&'g DataDecl>,
    /// For a printer of a refusal ([`Showing::of`]): the constructor names of the data declaration whose check was refused, with
    /// its id, also where its derived declaration was not in view yet. Read only by [`Items::con_name_shared`], so that the
    /// refusal writes another declaration's `zero` as `X.zero` if this one declares a `zero` too, as the text at that point must.
    own_con_names: Option<(DataId, &'g [ConSig])>,
    bound: Bound,
    /// what is promised and hidden: the definition whose body is to be checked next, and those promised after it
    owing: &'g [ItemRef],
    /// lent to a printer ([`Showing`]), for which an item of the board that is not published yet is not in view
    lent: bool,
}

impl<'g> Items<'g> {
    /// The session's tables alone, with no load's board.
    pub(crate) fn of_tables(
        own: &'g Held,
        sees: Sees,
        bound: Bound,
        owing: &'g [ItemRef],
    ) -> Items<'g> {
        Items {
            tables: &own.tables,
            own,
            sees,
            board: None,
            own_con_names: None,
            own_data: None,
            bound,
            owing,
            lent: false,
        }
    }

    /// [`crate::Globals::carrying`].
    pub fn carried(&self) -> Option<&'g Carried> {
        self.tables.carried.as_deref()
    }

    /// [`crate::Globals::writing_names`].
    pub fn name_writer(&self) -> Option<NameWriter> {
        self.tables.names
    }

    /// The session's definitions by id: those that are settled or this hand's own, and nothing of a promise or a load under way.
    pub fn defs(&self) -> Table<'g, Def> {
        Table(&self.tables.defs, &[], self.sees, 0)
    }

    /// The session's native extensions and their bound sorts.
    pub fn natives(&self) -> &'g crate::native::NativeBindings {
        &self.tables.natives
    }

    /// The same tables with a load's items, within the bound.
    pub(crate) fn on_board(mut self, board: &'g Board) -> Items<'g> {
        self.board = Some(board);
        self
    }

    /// These items as the check that ended in `refused` saw them: with the data declaration that it was checking,
    /// if it was checking one.
    fn as_seen_by(mut self, refused: &'g crate::Error) -> Items<'g> {
        if let Some(own) = refused.said.own.as_deref() {
            self.own_con_names = Some((own.id, &own.cons));
            self.own_data = own.decl.as_ref();
            // (the id comes into bound with the declaration, as it did for the check. After a door it lies in bound
            // already, spent, over an empty row)
            if own.decl.is_some() {
                self.bound.datas = self.bound.datas.max(own.id.0 + 1);
            }
        }
        self
    }

    /// The same items for a printer ([`Showing`]).
    pub(crate) fn lent(self) -> Items<'g> {
        Items { lent: true, ..self }
    }

    pub(crate) fn bound(&self) -> Bound {
        self.bound
    }

    /// Definition `d`. `None` for an id from `IDS_END` on, for what is owed (`owing`), for
    /// an item of the load past the bound, and for an id whose row this task does not see (its item was refused, abandoned or
    /// withdrawn, or is another hand's). ([`Items::data`] and [`Items::record`] go the same way.)
    ///
    /// # Panics
    /// In a task, if `d` is in bound but on the board and not yet published: the task reached an item before
    /// it was checked, which the driver's readiness rule exists to prevent. Lent to a printer ([`Showing`]), the
    /// items answer `None` there.
    pub fn def(&self, d: DefId) -> Option<&'g Def> {
        if d.0 >= IDS_END {
            return None;
        }
        if self.owing.contains(&ItemRef::Def(d)) {
            return None;
        }
        let defs = Table(
            &self.tables.defs,
            &self.own.kept,
            self.sees,
            self.bound.defs,
        );
        (defs.get(d.0 as usize)).or_else(|| self.none(ItemRef::Def(d)))
    }

    pub fn data(&self, x: DataId) -> Option<&'g DataDecl> {
        if let Some(own) = self.own_data
            && own.id == x
        {
            return Some(own);
        }
        let datas = Table(&self.tables.datas, &[], self.sees, self.bound.datas);
        (datas.get(x.0 as usize)).or_else(|| self.none(ItemRef::Data(x)))
    }

    pub fn record(&self, r: RecordId) -> Option<&'g RecordDecl> {
        let records = Table(&self.tables.records, &[], self.sees, self.bound.records);
        (records.get(r.0 as usize)).or_else(|| self.none(ItemRef::Record(r)))
    }

    #[cold]
    fn none<T>(&self, item: ItemRef) -> Option<T> {
        let listed = |b: &Board| b.expected.binary_search_by_key(&item, |it| it.0).is_ok();
        assert!(
            self.lent || !self.bound.includes(item) || !self.board.is_some_and(listed),
            "{item:?} read before it is published (scheduler readiness bug)"
        );
        None
    }

    /// The name of `item`; of a data declaration, its first sort's.
    pub fn name_of(&self, item: ItemRef) -> Option<&'g Arc<str>> {
        match item {
            ItemRef::Def(d) => Some(&self.def(d)?.name),
            ItemRef::Data(x) => Some(&self.data(x)?.sorts.first()?.name),
            ItemRef::Record(r) => Some(&self.record(r)?.name),
        }
    }
}

impl Items<'_> {
    /// Whether a declaration in bound OTHER than `c`'s own has a constructor named like `c`:
    /// exactly when the printer must write `c` by its sort, `X.c`, for the text to denote `c`
    /// again (`docs/kernel/signatures.md`, "Names"). Counts the session's installed declarations,
    /// the declaration whose check a refusal ended ([`Showing::of`]), and — during a two-phase load — the
    /// board's data items before the bound by the names they DECLARED, published yet or not:
    /// those were fixed when the load began, so the answer is the same whatever order items are
    /// checked in, and no unpublished cell is read. `false` for a constructor whose declaration
    /// is not in bound.
    pub fn con_name_shared(&self, c: ConRef) -> bool {
        let Some(decl) = self.data(c.data) else {
            return false;
        };
        let Some(con) = decl.cons.get(c.con as usize) else {
            return false;
        };
        let name = &con.name;
        self.own_con_names
            .is_some_and(|(id, cons)| id != c.data && cons.iter().any(|k| k.name == **name))
            || matches!(self.own.named(name), Some(Named::Cons(all))
                if all.iter().any(|k| k.data != c.data && self.data(k.data).is_some()))
            || self
                .board
                .is_some_and(|b| b.con_declared_before(name, self.bound, Some(c.data)))
    }
}

/// What it takes to print the terms that a refusal shows ([`crate::Error::parts`]): the arena that the check wrote to,
/// the items that it had in view, and the stack budget of the thread that checked. It lends them for reading: nothing
/// is checked or evaluated through it. It is the `Showing` of whatever refused: [`crate::Globals::showing`] after one
/// of a session's admitting calls, [`crate::globals::Worker::last_check`] after a worker's check.
#[derive(Clone, Copy)]
pub struct Showing<'g> {
    pub(crate) terms: &'g crate::syntax::Terms,
    pub(crate) items: Items<'g>,
    pub(crate) stack: crate::StackBudget,
    pub(crate) session: crate::value::SessionId,
}

impl<'g> Showing<'g> {
    pub fn terms(&self) -> &'g crate::syntax::Terms {
        self.terms
    }

    pub fn items(&self) -> Items<'g> {
        self.items
    }

    pub fn stack(&self) -> crate::StackBudget {
        self.stack
    }

    /// The same with the data declaration that the check which ended in `refused` was checking, if it was checking
    /// one: the refusal's terms may name its sorts and constructors, and nothing else holds them any more.
    ///
    /// # Panics
    /// If `refused` is another session's: its handles would name whatever this arena holds at their places.
    pub fn of(self, refused: &'g crate::Error) -> Showing<'g> {
        let foreign = |part: &crate::error::Part| match part {
            crate::error::Part::Term(shown) => shown.session.id() != self.session,
            crate::error::Part::Words(_) | crate::error::Part::Limit(_) => false,
        };
        assert!(
            !refused.parts().iter().any(foreign),
            "Showing::of: this refusal came from ANOTHER SESSION, whose terms this arena does not hold. Print it with \
             the Showing of the session, worker or context that refused it: {refused}"
        );
        Showing {
            items: self.items.as_seen_by(refused),
            ..self
        }
    }
}

/// Everything a task reads: the term arena it works in (the session's, or a task's scratch over
/// the shared arena), the items with the tables that they lie in, and the session's identity.
/// The checks of `data.rs` and `record.rs` and the doors are written against this, so that they
/// run unchanged inside `Globals` (one item after another) and on a worker thread of a
/// two-phase load (`Checking::worker`).
#[derive(Clone, Copy)]
pub(crate) struct View<'g> {
    pub(crate) terms: &'g crate::syntax::Terms,
    pub(crate) items: Items<'g>,
    /// the session's token, of which a refusal that shows a term takes a share
    pub(crate) token: &'g crate::value::SessionToken,
}

impl<'g> View<'g> {
    /// The same view within `bound`.
    pub(crate) fn within(mut self, bound: Bound) -> View<'g> {
        self.items.bound = bound;
        self
    }

    /// The same view with a data task's own declaration visible at its id — and that id in bound.
    pub(crate) fn with_own_data(mut self, decl: &'g DataDecl) -> View<'g> {
        assert_eq!(
            decl.id.0, self.items.bound.datas,
            "the own declaration is the next data id"
        );
        self.items.own_data = Some(decl);
        self.items.bound.datas += 1;
        self
    }

    /// What it takes to print a refusal of a check over this view, on the thread whose budget is `stack`.
    pub(crate) fn showing(&self, stack: crate::StackBudget) -> Showing<'g> {
        Showing {
            terms: self.terms,
            items: self.items.lent(),
            stack,
            session: self.token.id(),
        }
    }

    /// What the task of `st` may read of these items. It panics if `st` was opened for another session.
    pub(crate) fn ev_in<'e, 'v>(&'e self, st: &crate::value::Store<'v>) -> crate::eval::Ev<'e, 'v> {
        crate::eval::Ev::over(self, st)
    }
}
