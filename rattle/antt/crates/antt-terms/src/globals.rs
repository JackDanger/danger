// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Globals` — a session's state and its doors (`docs/kernel/interface.md`).
//!
//! The tables of admitted items, the term arena they are built in, and `add_definition`, which puts
//! a candidate to the kernel behind the session and publishes it immutably or not at all
//! (`docs/soundness-ledger.md` I1: one front door, atomic admission), with the doors like it.

use crate::behind::{Asked, Behind, Said};
use crate::data::{DataDecl, DataSig, NotDerived};
use crate::error::{Error, ErrorKind};
use crate::eval::Ev;
use crate::published::{Board, Bound, IDS_END, Items, Rows, Sees, Showing, Table, View};
use crate::published::{NOBODY, PROMISED, SETTLED};
use crate::record::{RecordDecl, RecordSig};
use crate::scope::{Place, Vars};
use crate::stack::StackBudget;
use crate::store::Tables as _;
use crate::store::{FixedState, Limits, ResourceLimitExceeded};
use crate::syntax::{Block, ConRef, DataId, DefId, RecordId, SortRef, Terms, TmId};
use crate::trace::{TaskState, Trace};
use crate::trust::{Admission, TrustedAdmission};
use crate::value::Store;
use crate::value::{SessionId, SessionToken};
use std::cell::Cell;
use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::hash::BuildHasher;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, RwLock, RwLockReadGuard, RwLockWriteGuard};

/// An admitted definition `name {α₁ … αₙ} : ty = body` — or, admitted through
/// [`Globals::add_assumed_definition`] or [`Globals::add_sealed_definition`],
/// `name {α₁ … αₙ} : ty` with no body. Immutable once published, but for [`Globals::give_body`].
#[derive(Debug)]
pub struct Def {
    pub name: Arc<str>,
    /// Number of prenex level parameters `n`; references supply exactly `n` level arguments.
    pub level_params: u32,
    /// Their names as declared — for printing only; positions are what count.
    pub level_names: Arc<[Arc<str>]>,
    pub ty: TmId,
    pub body: DefBody,
    /// The final range of the term arena that was open when this definition was prepared, or was given its body. `ty`,
    /// `body` and all they reach lie below its end, in it or in an older block (`syntax::Block`).
    pub block: Block,
    /// What checking this definition read of other admitted items (`docs/parallelism.md`): the
    /// interfaces it mentioned and the bodies it looked through.
    /// A verdict cache is keyed on this.
    pub trace: Trace,
    /// Every other item this definition's terms mention ([`ItemRef`]): its static dependencies,
    /// fixed when it was prepared or given its body. What its check actually read (`trace`) stays within these,
    /// the items THEY mention, transitively, and the built-in prelude
    /// ([`Globals::trace_within_mentions`]).
    pub mentions: Vec<ItemRef>,
    /// How it entered the session: checked, assumed by its type alone, or taken on trust
    /// (`crate::trust::Admission`).
    pub admission: Admission,
    /// Where conversion meets two different definitions, it unfolds first the one with the greater number here, and of
    /// two with one number the one that was prepared later. The number is the caller's ([`Globals::set_unfold_rank`]).
    /// Either choice only unfolds a definition. For terms with nothing open in them the number decides only what a
    /// comparison costs, and so what meets a limit. With a metavariable open it
    /// can also decide which of several convertible solutions is found.
    pub unfold_rank: u128,
    /// [`Globals::set_home`]
    pub home: u32,
}

/// What stands behind a definition's name when it is unfolded.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DefBody {
    /// The body the kernel checked against the type (`Globals::add_definition`).
    Checked(TmId),
    /// No body: the definition was admitted by its TYPE alone (`Globals::add_assumed_definition`;
    /// the type checked, unless the definition was installed on trust) and is a rigid head wherever it is met — nothing
    /// unfolds it, conversion compares it by the variable rule. The one
    /// entry of this kind the kernel has. A front end makes one for a declared axiom (`axiom f : T`, in
    /// the surface language and in core text), and the elaborator also for a declaration with holes
    /// under `antt check --allow-holes` (`docs/kernel/interface.md`).
    Assumed,
    /// No body either, and the same rigid head: a SEALED constant
    /// (`Globals::add_sealed_definition`). Its type is `A [ψ ↦ u]` with `ψ` a conjunction of
    /// proposition symbols, so `out_s` of it is `u` where they are assumed and stuck elsewhere. A
    /// REFERENCE to it is read as that `out_s`, and has the type `A`. It
    /// is no assumption: its type shows an element of itself, `in_s u`, once every symbol is read as ⊤
    /// (`docs/kernel/sealed.md`).
    Sealed,
    /// No body: a PROPOSITION SYMBOL (`Globals::add_symbol`), an element of `𝔽` that is written
    /// `Υ` and its name. What it holds is its BOUND, a conjunction of symbols declared before it:
    /// whatever entails the symbol entails the bound (`docs/kernel/sealed.md`, "The symbol").
    Symbol(TmId),
    /// A body that is NOT HERE YET. Either the definition came in on trust by its type alone
    /// ([`Globals::prepare_withheld_definition`]), and [`Globals::give_body`] makes it `Checked`, once; or it OWES its body ([`Globals::add_owing`]). No rule sees this
    /// kind: what asks for the body stops as at a limit ([`DefBody::term`]), with no answer.
    Withheld,
}

impl DefBody {
    /// The checked body, if there is one. Where it is withheld, this unwinds as at a limit ([`crate::store::Resource::Body`]).
    pub fn term(self) -> Option<TmId> {
        match self {
            DefBody::Checked(t) => Some(t),
            DefBody::Assumed | DefBody::Sealed | DefBody::Symbol(_) => None,
            DefBody::Withheld => crate::store::raise_loudly(crate::store::Resource::Body, 0, 0),
        }
    }
    /// The term that the entry holds beside its type: a checked body, or a symbol's bound.
    pub fn held(self) -> Option<TmId> {
        match self {
            DefBody::Checked(t) | DefBody::Symbol(t) => Some(t),
            DefBody::Assumed | DefBody::Sealed | DefBody::Withheld => None,
        }
    }
    pub fn is_assumed(self) -> bool {
        matches!(self, DefBody::Assumed)
    }
}

/// What a session admitted other than by its kernel's check of a body against a type
/// ([`Globals::trust_report`]): names, by door.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TrustReport {
    /// Definitions with NO body, admitted by their type alone: assumptions. (One installed on trust,
    /// its type unchecked, is in `on_trust` too.) Also those in view that owe their bodies.
    pub assumed: Vec<Arc<str>>,
    /// Definitions, data declarations (by their first sort) and records installed WITHOUT a check
    /// ([`Worker::admit_trusted`]).
    pub on_trust: Vec<Arc<str>>,
    /// Definitions whose body has not come ([`DefBody::Withheld`]). Of one that is in `on_trust`, what the body rests on is in `assumed` by the word of whoever withheld it.
    pub withheld: Vec<Arc<str>>,
    /// The native extensions enabled in the session.
    pub native_extensions: Vec<&'static str>,
    /// The definitions that take an extension's answer on literal arguments
    /// ([`Globals::bind_native_op`]), in binding order.
    pub native_operations: Vec<Arc<str>>,
    /// The admitted items in whose OWN check an extension's code answered
    /// (`trace::ReadKind::Answer`): definitions, then data declarations (by their first sort), then
    /// records, each in admission order. Not listed: an item that only mentions one of these, and
    /// an item installed on trust, which had no check here (see `on_trust`).
    pub native_answers: Vec<NativeAnswers>,
    /// The type of the kernel behind the session ([`Globals::before`]), with the compiler's name for it.
    pub decided_by: Option<(std::any::TypeId, &'static str)>,
}

/// What an extension's code answered in one item's check ([`TrustReport::native_answers`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NativeAnswers {
    pub item: Arc<str>,
    /// the bound operations for which `reduce`'s answer was taken in place of the body
    pub operations: Vec<Arc<str>>,
    /// the data declarations (by their first sort) of which the check met a literal: one written
    /// in the item's terms, evaluated, opened by `peel` or closed by `construct`
    pub literals: Vec<Arc<str>>,
}

impl TrustReport {
    /// [`TrustReport::is_clean_under`] no kernel at all: true only of a session that holds nothing but what is built in.
    pub fn is_clean(&self) -> bool {
        self.is_clean_under::<Globals>()
    }

    /// For a caller who takes the word of a `K`: nothing was assumed or taken on trust, and no native code runs.
    pub fn is_clean_under<K: 'static>(&self) -> bool {
        (self.decided_by).is_none_or(|it| it.0 == std::any::TypeId::of::<K>())
            && self.assumed.is_empty()
            && self.on_trust.is_empty()
            && self.native_extensions.is_empty()
    }
}

/// A closed judgment: what [`Globals::judge`] is asked, and what a [`Judged`] says. Its terms are
/// handles into one session's arena. They may mention that session's admitted items and the
/// question's level parameters, and no variable.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Statement {
    /// `tm : ty`, and `ty` is a type or a pretype.
    Holds { ty: TmId, tm: TmId },
    /// `a ≡ b : ty`, and both are of the type `ty`.
    Equal { ty: TmId, a: TmId, b: TmId },
    /// `a ≡ b`, and both are types or pretypes.
    EqualTypes { a: TmId, b: TmId },
}

/// The kernel's yes to a [`Statement`], worth what an admission into the same session is worth.
///
/// Only [`Globals::judge`] and [`Globals::judge_with`] make one: the fields are private. So code that must have
/// the kernel's word asks for a `Judged` in its signatures. To write one by hand does not compile:
/// ```compile_fail,E0451
/// # fn f(j: antt_terms::globals::Judged, s: antt_terms::globals::Statement) {
/// let _ = antt_terms::globals::Judged { statement: s, ..j };
/// # }
/// ```
///
/// It rests on what an admission rests on: the kernel behind the session; the session's assumed definitions, items
/// installed on trust and native extensions ([`Globals::trust_report`]); no `unsafe` in the caller.
/// One made inside a group that is then withdrawn ([`Globals::end_group`]), or promised and never installed, is a yes about the
/// session as it stood. If its statement names a withdrawn item, it names nothing any more. If it
/// names none, it holds of what is left, which is all that its check could read.
///
/// It also lists what its task read of admitted items ([`Judged::reads`]), for a front end's cache.
///
/// The statement is handles, and nothing printed from it is the kernel's word. A handle names its
/// term in the session that judged ([`Judged::is_of`]); there it names the same term for as long as
/// the session lives. How that term is printed is up to the session's name writer, which the caller
/// sets ([`Globals::writing_names`]). Compare handles, or print with names of your own keeping.
#[derive(Clone, Debug)]
pub struct Judged {
    session: SessionToken,
    level_params: Arc<[Arc<str>]>,
    statement: Statement,
    reads: Trace,
    /// on a hand that had taken a promise up: a body that it read may yet give way to another
    provisional: bool,
}

impl Judged {
    pub fn statement(&self) -> Statement {
        self.statement
    }
    /// The level parameters that the statement stands under. A term refers to one by its position:
    /// the names are the question's own, for printing.
    pub fn level_params(&self) -> &[Arc<str>] {
        &self.level_params
    }
    /// What the task that judged it read of admitted items, as an admitted item's own trace says what its check read.
    pub fn reads(&self) -> &Trace {
        &self.reads
    }
    /// Whether `g` is the session or hand that judged it, and did so under no promise.
    pub fn is_of(&self, g: &Globals) -> bool {
        !self.provisional && self.session.id() == g.session()
    }
}

/// A session's state: every admitted definition, by `DefId` and by name, and the arena
/// holding their terms (and any candidate terms a client is building).
#[derive(Debug)]
pub struct Globals {
    /// This session's identity token: a heap byte kept for at least the session's whole life,
    /// whose address is the [`SessionId`] — distinct among live sessions by construction, with
    /// no process-wide counter and nothing for the host to supply. Every prepared item, every
    /// load's [`Checking`] and every [`Judged`] holds a share of it ([`SessionToken`]), so the
    /// address is not reissued while one of them lives.
    token: SessionToken,
    terms: Terms,
    /// The session's tables, and what this hand holds in them. A two-phase load's [`Checking`] has a second handle while it is in
    /// flight ([`Globals::load_in_flight`]), and installing an item takes `Arc::get_mut` ([`Globals::own_mut`]),
    /// which is how "a hand installs nothing while a load of its own is being checked" is enforced rather than
    /// promised. (The term arena needs no such discipline: checking tasks only read it, through
    /// snapshots of what was published when the load began.)
    own: Arc<Held>,
    /// Whether this is a [`Globals::hand`].
    is_a_hand: bool,
    /// the promise that this hand has taken up ([`Globals::begin`])
    promise: Option<Promise>,
    /// the id that a hand has set aside for its next data declaration ([`Globals::next_data_id`])
    foretold: Cell<Option<u32>>,
    /// by kind, what [`Globals::reserve`] has given this handle and [`Globals::next_is`] has not taken
    reserved: std::cell::RefCell<[Vec<u32>; 3]>,
    /// [`Globals::next_is`], of a definition and of a record
    chosen: Cell<[Option<u32>; 3]>,
    /// the last list of level names that a definition was prepared with: the next mostly has the same, and shares it
    named_last: std::cell::RefCell<Arc<[Arc<str>]>>,
    /// What the definitions prepared from now on get for their [`Def::unfold_rank`].
    unfold_rank: u128,
    home: u32,
    /// How many items this session has prepared so far: each prepared item carries the count at
    /// its making as its SERIAL, which tells it from every other item this session ever prepared,
    /// whatever their ids. A load's [`Checking`]
    /// keeps the serials of the items it was begun with, and its workers take no other.
    prepared: u64,
    /// `prepared` as of the last time every outstanding id was spent
    /// ([`Globals::abandon_prepared`]): an item with a serial up to this is dead, whatever its id
    /// and bound say. `begin_checking` refuses it. (It does not move while a
    /// load is being checked: `abandon_prepared` refuses then.)
    abandoned: u64,
    /// the serial of the last item that was installed or abandoned
    settled: u64,
    /// How much this hand held when each open group began ([`Globals::begin_group`]), the innermost last.
    groups: Vec<usize>,
    /// The limits of each task ([`Globals::with_limits`]; the default,
    /// [`Globals::on`]'s, is [`Limits::on`]'s).
    task_limits: Limits,
}

/// The session's tables: every admitted definition, data declaration and record, by id and by
/// name, with the built-in prelude's handles: everything a task reads of the session besides the term arena. `Send + Sync` (asserted in `lib.rs`).
#[derive(Debug)]
pub(crate) struct Tables {
    /// `DefId(i)` is row `i`. In this table and the next two a row whose id went to an
    /// item that was refused, abandoned or withdrawn ([`Globals::end_group`]) never settles: an id is issued
    /// once, so a term that was built for such an item never comes to name another.
    pub(crate) defs: Rows<Def>,
    pub(crate) datas: Rows<DataDecl>,
    pub(crate) records: Rows<RecordDecl>,
    /// [`Globals::before`]
    behind: Option<Arc<dyn Behind>>,
    decided_by: Option<(std::any::TypeId, &'static str)>,
    /// (What is written often lies in boxes, off the cache lines that every task reads.)
    named: Box<Shelves>,
    /// the mark that the next holder of rows gets
    marks: Box<AtomicU64>,
    /// The ids that the next PREPARED definition (0), data declaration (1) and record (2) get: drawn before anything is checked, so that a front end can build item i+1's
    /// references while item i waits for its check (`docs/parallelism.md`, stage two, Phase A).
    ids: Box<[AtomicU32; 3]>,
    /// The built-in prelude's handles (`prelude.rs`); `None` only inside [`Globals::try_with_limits`] while
    /// the prelude is being installed.
    pub(crate) prelude: Option<crate::prelude::Prelude>,
    /// The native extensions this session has enabled ([`Globals::with_natives`])
    /// — part of the session's identity: the report
    /// names it and a cache of verdicts must key on it — and the admitted sorts
    /// their scalar literals have been bound to ([`Globals::bind_native_literals`]).
    /// Read by every task on every thread like the
    /// rest of these tables. With no flag the set is empty and nothing is ever bound, and then
    /// no admitted term of the session can hold a literal.
    pub(crate) natives: crate::native::NativeBindings,
    /// [`Globals::writing_names`]
    pub(crate) names: Option<crate::published::NameWriter>,
    /// [`Globals::carrying`]
    pub(crate) carried: Option<Box<crate::published::Carried>>,
}

/// What bears a name (`docs/kernel/signatures.md`, "Names"). Constructors of different declarations may share one
/// (`zero` of ℕ and of Bin): a term addresses a constructor by declaration and index, never
/// by name, and the printer writes `X.c` where the bare name would be ambiguous. All other names are unique.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Named {
    Def(DefId),
    Type(DataName),
    /// in installation order
    Cons(Vec<ConRef>),
}

type Names = BTreeMap<Arc<str>, Named>;

/// Items that lead to no withheld definition. They never will: only a withheld one's mentions change.
type Closed = BTreeSet<ItemRef>;

/// (A power of two, and no more than a `u64` has bits.)
const SHELVES: usize = 16;

/// The session's names, divided by their hashes, so that hands seldom wait for each other.
#[derive(Debug)]
struct Shelves {
    all: [Shelf; SHELVES],
    /// held by whoever gives a body or withdraws
    giving: Mutex<Closed>,
    /// whether something unwound out of a [`Naming`]
    poisoned: AtomicBool,
}

#[derive(Debug, Default)]
#[repr(align(128))]
struct Shelf(RwLock<Names>);

impl Shelves {
    fn of(name: &str) -> usize {
        (FixedState::default().hash_one(name) >> (u64::BITS - SHELVES.ilog2())) as usize
    }

    fn is_poisoned(&self) -> bool {
        self.poisoned.load(Ordering::Relaxed)
    }

    fn read(&self, at: usize) -> RwLockReadGuard<'_, Names> {
        assert!(!self.is_poisoned(), "{POISONED}");
        self.all[at].0.read().expect(POISONED)
    }

    /// The right to give bodies if `gives`, and then the shelves whose bits are set, the lower first. `None`: poisoned.
    fn write(&self, which: u64, gives: bool) -> Option<Naming<'_>> {
        let giving = gives.then(|| self.giving.lock()).transpose().ok()?;
        let these = (0..SHELVES).filter(|at| which >> at & 1 == 1);
        let held: Option<_> = these.map(|at| self.all[at].0.write().ok()).collect();
        let held = (which, held?, giving);
        (!self.is_poisoned()).then(|| Naming(self, held, std::thread::panicking()))
    }
}

/// What [`Shelves::write`] holds, and whether the thread was unwinding by then.
struct Naming<'t>(
    &'t Shelves,
    (
        u64,
        Vec<RwLockWriteGuard<'t, Names>>,
        Option<MutexGuard<'t, Closed>>,
    ),
    bool,
);

impl Naming<'_> {
    /// The shelf of `name`, which is held.
    fn shelf(&mut self, name: &str) -> &mut Names {
        let (which, at) = (self.1.0, Shelves::of(name));
        assert!(which >> at & 1 == 1, "the shelf is held");
        &mut self.1.1[(which & ((1 << at) - 1)).count_ones() as usize]
    }
}

impl Drop for Naming<'_> {
    fn drop(&mut self) {
        if !self.2 && std::thread::panicking() {
            self.0.poisoned.store(true, Ordering::Relaxed);
        }
    }
}

/// Frees `name`, if `item` has it in `names`.
fn forget(names: &mut Names, (name, its): (&str, Named), item: ItemRef) {
    match names.get_mut(name) {
        Some(it) if *it == its => _ = names.remove(name),
        Some(Named::Cons(all)) => all.retain(|c| ItemRef::Data(c.data) != item),
        _ => {}
    }
}

/// What one hand has admitted and not yet published, or what a [`Promise`] has published. What it holds when it is dropped nobody sees again.
#[derive(Debug)]
pub(crate) struct Held {
    pub(crate) tables: Arc<Tables>,
    /// the mark on the rows that are its own
    mark: u64,
    /// in the order in which they were admitted
    order: Vec<ItemRef>,
    /// The names of the definitions that its doors checked. They are claimed as they are published, so two hands may hold one
    /// in passing. All other names are claimed as their items are admitted.
    passing: Names,
    /// promised definitions, with the bodies that it has checked ([`Globals::keep`])
    pub(crate) kept: Vec<(u32, Def)>,
    /// Of a promise: how many bodies have been kept for it, and whether one has had a second. Then it is not installed, so an id names one body.
    bodies: (usize, bool),
    /// [`Globals::hand_apart`]: then all names stay in `passing`
    apart: bool,
}

impl Held {
    fn nothing(tables: &Arc<Tables>) -> Held {
        Held {
            tables: Arc::clone(tables),
            mark: tables.new_mark(),
            order: Vec::new(),
            passing: Names::new(),
            kept: Vec::new(),
            bodies: (0, false),
            apart: false,
        }
    }

    pub(crate) fn named(&self, name: &str) -> Option<Named> {
        let claimed = || self.tables.named(name).get(name).cloned();
        match self.passing.get(name) {
            None => claimed(),
            Some(Named::Cons(own)) if let Some(Named::Cons(all)) = claimed() => {
                Some(Named::Cons([&all[..], own].concat()))
            }
            own => own.cloned(),
        }
    }

    fn withdraw_from(&mut self, since: usize) {
        let t = &self.tables;
        // (`Drop` comes here: on a poisoned lock nothing is withdrawn and nothing panics)
        let all = || t.named.write(t.shelves_of(&self.order[since..]), true);
        let Some(Some(mut named)) = (since < self.order.len()).then(all) else {
            return;
        };
        for item in self.order.drain(since..).rev() {
            if (self.kept.pop_if(|it| ItemRef::Def(DefId(it.0)) == item)).is_some() {
                continue;
            }
            // (the rows of a promise stay for the hands that have read them)
            let (mark, order) = (t.mark(item).expect("written"), Ordering::Relaxed);
            _ = mark.compare_exchange(self.mark, NOBODY, order, order);
            t.names_of(item, |x, its| forget(&mut self.passing, (x, its), item));
            t.forget(&mut named, item);
        }
    }

    /// Puts what is held under the mark `to`, each item after what it mentions, and with it the rows of the promise that it keeps. A body
    /// that was kept goes to the definition that owes it. Refused if another hand has taken one of the names.
    fn publish(&mut self, to: u64, promised: &[ItemRef]) -> Result<(), Error> {
        let t = &self.tables;
        // (all its names, so that whoever has found one finds the others)
        let shelves = t.shelves_of(&self.order) | t.shelves_of(promised);
        let mut named = t.naming(shelves, !promised.is_empty());
        if let Some(taken) = (self.passing.keys()).find(|x| named.shelf(x).contains_key(*x)) {
            return Err(duplicate_error(taken, "what another hand has admitted"));
        }
        for (x, it) in std::mem::take(&mut self.passing) {
            named.shelf(&x).insert(x, it);
        }
        let mark = |it: &ItemRef| t.mark(*it).expect("written").store(to, Ordering::Release);
        let (mut promised, mut kept) = (promised.iter().peekable(), self.kept.drain(..));
        for item in &self.order {
            std::iter::from_fn(|| promised.next_if(|it| !t.owed(it))).for_each(mark);
            if promised.next_if_eq(&item).is_some() {
                let (id, def) = kept.next().expect("kept");
                t.defs.get(id).expect("promised").give(def);
            }
            mark(item);
        }
        promised.for_each(mark);
        Ok(())
    }
}

impl Drop for Held {
    fn drop(&mut self) {
        self.withdraw_from(0);
    }
}

/// Definitions that are published, some of them with their bodies owing ([`Globals::promise`]). Dropped, it is withdrawn: its names come free, and its rows never settle.
#[derive(Debug)]
pub struct Promise(Held);

/// What a hand has made of a promise ([`Globals::done`]).
#[derive(Debug)]
pub struct Kept(Promise, Held);

impl Kept {
    /// Drops what the hand made.
    pub fn into_promise(self) -> Promise {
        self.0
    }

    /// What was promised, and what was admitted for it, stand from now on like anything that a door admits; unless some of it mentions or has read what has
    /// not settled, a body was kept twice, or another hand has taken one of its names: then the promise comes back. It gives what was admitted, in order.
    pub fn install(self) -> Result<Vec<ItemRef>, Promise> {
        let Kept(mut promise, mut made) = self;
        let sees = Sees {
            own: made.mark,
            also: PROMISED,
            nodes: u32::MAX,
        };
        let defs = Table(&made.tables.defs, &made.kept, sees, u32::MAX);
        let stands = |it: &ItemRef| {
            let mark = (made.tables.mark(*it)).map(|it| it.load(Ordering::Acquire));
            mark == Some(SETTLED) || mark == Some(made.mark) || promise.0.order.contains(it)
        };
        let may = made.order.iter().all(|it| match *it {
            ItemRef::Def(d) => {
                let def = held(defs, d.0);
                def.mentions.iter().all(stands) && def.trace.reads.iter().all(|r| stands(&r.item()))
            }
            _ => false,
        });
        if !may || promise.0.bodies.1 || made.publish(SETTLED, &promise.0.order).is_err() {
            return Err(promise);
        }
        promise.0.order.clear();
        Ok(std::mem::take(&mut made.order))
    }
}

/// What a data-declared TYPE name denotes: a sort of a data declaration, or a record. (A
/// constructor name may denote several constructors: [`Globals::cons_named`].)
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DataName {
    Sort(SortRef),
    Record(RecordId),
}

impl Named {
    /// In words, for the duplicate error.
    #[cold]
    fn describe(self, items: Items<'_>) -> Option<String> {
        Some(match self {
            Named::Def(_) => "a definition".into(),
            Named::Type(DataName::Sort(_)) => "a data type".into(),
            Named::Type(DataName::Record(_)) => "a record".into(),
            // by the declaration's first sort, as the board (which knows no more) says it too
            Named::Cons(all) => {
                let of = items.name_of(ItemRef::Data(all.first()?.data))?;
                format!("a constructor of `{of}`")
            }
        })
    }
}

/// Whether `def` came in by its checked type, and its body is still to come.
fn owes(def: &Def) -> bool {
    def.body == DefBody::Withheld && !def.admission.is_trusted()
}

const POISONED: &str = "a panic left this session's tables half changed, so it admits nothing more: report the first panic";

impl Tables {
    /// The names among which `name` would be.
    pub(crate) fn named(&self, name: &str) -> RwLockReadGuard<'_, Names> {
        self.named.read(Shelves::of(name))
    }

    fn naming(&self, shelves: u64, gives: bool) -> Naming<'_> {
        self.named.write(shelves, gives).expect(POISONED)
    }

    /// A bit for each shelf on which a name of `items` lies.
    fn shelves_of(&self, items: &[ItemRef]) -> u64 {
        let mut all = 0;
        for item in items {
            self.names_of(*item, |x, _| all |= 1 << Shelves::of(x));
        }
        all
    }

    fn new_mark(&self) -> u64 {
        self.marks.fetch_add(1, Ordering::Relaxed)
    }

    /// Of `item`'s row, if that is written.
    fn mark(&self, item: ItemRef) -> Option<&AtomicU64> {
        Some(match item {
            ItemRef::Def(d) => &self.defs.get(d.0)?.mark,
            ItemRef::Data(x) => &self.datas.get(x.0)?.mark,
            ItemRef::Record(r) => &self.records.get(r.0)?.mark,
        })
    }

    /// Whether `item` was admitted with its body owing.
    fn owed(&self, item: &ItemRef) -> bool {
        matches!(item, ItemRef::Def(d) if self.defs.get(d.0).is_some_and(|row| owes(&row.item)))
    }

    /// The names of `item`, whose row is written.
    fn names_of(&self, item: ItemRef, mut each: impl FnMut(&Arc<str>, Named)) {
        match item {
            ItemRef::Def(d) => {
                let def = &self.defs.get(d.0).expect("written").item;
                each(&def.name, Named::Def(d));
            }
            ItemRef::Record(r) => {
                let decl = &self.records.get(r.0).expect("written").item;
                each(&decl.name, Named::Type(DataName::Record(r)));
            }
            ItemRef::Data(data) => {
                let decl = &self.datas.get(data.0).expect("written").item;
                for (it, sort) in decl.sorts.iter().zip(0..) {
                    let sort = DataName::Sort(SortRef { data, sort });
                    each(&it.name, Named::Type(sort));
                }
                for (it, con) in decl.cons.iter().zip(0..) {
                    each(&it.name, Named::Cons(vec![ConRef { data, con }]));
                }
            }
        }
    }

    /// All of `item`'s names, or none if another hand has come first.
    fn claim(&self, item: ItemRef) -> Result<(), Error> {
        let (mut named, mut taken) = (self.naming(self.shelves_of(&[item]), false), None);
        self.names_of(item, |x, new| match named.shelf(x).entry(x.clone()) {
            Entry::Vacant(free) => _ = free.insert(new),
            Entry::Occupied(old) => match (old.into_mut(), new) {
                (Named::Cons(all), Named::Cons(new)) => all.extend(new),
                _ => taken = Some(duplicate_error(x, "what another hand has admitted")),
            },
        });
        taken
            .inspect(|_| self.forget(&mut named, item))
            .map_or(Ok(()), Err)
    }

    /// Frees the names that `item` has in `named`.
    fn forget(&self, named: &mut Naming<'_>, item: ItemRef) {
        self.names_of(item, |x, its| forget(named.shelf(x), (x, its), item));
    }
}

/// Row `id`, which the caller knows to hold an item: it has the id from a name table, a native
/// binding or a published item.
fn held<T>(rows: Table<'_, T>, id: u32) -> &T {
    rows.get(id as usize).unwrap_or_else(|| {
        panic!("no item is held under id #{id}: its item was refused, abandoned or withdrawn")
    })
}

/// What a prepared item of any kind carries ([`Globals::header`]).
#[derive(Debug)]
struct Header {
    /// A share of the preparing session's token: the item's terms are indices into THAT session's
    /// arena, and a load of any other session refuses it.
    session: SessionToken,
    /// Which of its session's prepared items this is ([`Globals::prepared`]'s count at its making).
    serial: u64,
    /// The items before this one in file order: what its check may refer to (`published.rs`).
    bound: Bound,
    mentions: Vec<ItemRef>,
}

/// A definition whose terms are built, whose block is closed and whose id is fixed,
/// not yet checked: the first half of [`Globals::add_definition`] (`docs/parallelism.md`, stage
/// two, Phase A). Only [`Globals::prepare_definition`] and the four calls like it
/// hand one out, so its id and block are the session's own; a load ([`Globals::begin_checking`]) checks
/// and installs it.
#[derive(Debug)]
pub struct PreparedDef {
    header: Header,
    id: DefId,
    /// True for a definition that a one-shot door made without a body. A check may find a withheld body only then.
    owing: bool,
    name: Arc<str>,
    level_names: Arc<[Arc<str>]>,
    ty: TmId,
    body: DefBody,
    block: Block,
    unfold_rank: u128,
    home: u32,
}

/// A data declaration whose signature terms are built, whose shape has been looked at and — if
/// the shape and the session's limits allow it — whose sorts, constructors and eliminators are
/// already DERIVED and frozen into its block, not yet checked (Phase A). One that met a limit
/// carries the refusal, which submitting it reports. Only [`Globals::prepare_data`] makes one.
#[derive(Debug)]
pub struct PreparedData {
    header: Header,
    id: DataId,
    sig: DataSig,
    /// The derived declaration, or why there is none.
    derived: Result<DataDecl, NotDerived>,
}

/// A record declaration derived and frozen into its block, not yet checked (Phase A). Only
/// [`Globals::prepare_record`] makes one.
#[derive(Debug)]
pub struct PreparedRecord {
    header: Header,
    decl: RecordDecl,
}

/// An admitted (or prepared) item by its position in this session's tables: what a prepared
/// item's terms MENTION — its static dependencies, a superset of the items its check can read
/// (`docs/parallelism.md`, stage two: an item is ready to check when everything it mentions is
/// published).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ItemRef {
    Def(DefId),
    Data(DataId),
    Record(RecordId),
}

/// One prepared item of any kind: what a two-phase driver holds between preparing a file and
/// having it checked ([`Worker::check`]).
#[derive(Debug)]
pub enum PreparedItem {
    Def(PreparedDef),
    Data(PreparedData),
    Record(PreparedRecord),
}

impl PreparedItem {
    /// The item's id.
    pub fn item(&self) -> ItemRef {
        match self {
            PreparedItem::Def(p) => ItemRef::Def(p.id),
            PreparedItem::Data(p) => ItemRef::Data(p.id),
            PreparedItem::Record(p) => ItemRef::Record(p.decl.id),
        }
    }

    fn header(&self) -> &Header {
        match self {
            PreparedItem::Def(p) => &p.header,
            PreparedItem::Data(p) => &p.header,
            PreparedItem::Record(p) => &p.header,
        }
    }

    /// Every other item its terms mention — what must be published before it can be checked.
    pub fn mentions(&self) -> &[ItemRef] {
        &self.header().mentions
    }

    /// The definition, sort and record names it declares — those that must be unique among all
    /// names —, in the order the front doors consider them.
    pub fn names(&self) -> Vec<&str> {
        match self {
            PreparedItem::Def(p) => vec![&p.name],
            PreparedItem::Data(p) => p.sig.sorts.iter().map(|x| x.name.as_str()).collect(),
            PreparedItem::Record(p) => vec![&p.decl.name],
        }
    }

    /// The constructor names it declares (none but for a data declaration).
    pub(crate) fn con_names(&self) -> Vec<&str> {
        match self {
            PreparedItem::Data(p) => p.sig.cons.iter().map(|c| c.name.as_str()).collect(),
            PreparedItem::Def(_) | PreparedItem::Record(_) => Vec::new(),
        }
    }

    /// The item's names are free (`docs/kernel/signatures.md`, "Names"; `DataSig::first_unavailable_name` states the rule for a data
    /// declaration): none is taken in what `own` sees named, and, in a load, none is declared by an EARLIER item of `board`, which knows
    /// what every item declares, whatever order they are checked in. `items` is read for the refusal's words alone.
    fn names_free(&self, own: &Held, board: Option<&Board>, items: Items<'_>) -> Result<(), Error> {
        let bound = self.header().bound;
        let earlier_type_or_def = |n: &str| {
            (board.and_then(|b| b.first_declarer(n))).is_some_and(|by| bound.includes(by))
        };
        let taken_for_con = |n: &str| {
            matches!(own.named(n), Some(Named::Def(_) | Named::Type(_))) || earlier_type_or_def(n)
        };
        let taken = |n: &str| {
            own.named(n).is_some()
                || earlier_type_or_def(n)
                || board.is_some_and(|b| b.con_declared_before(n, bound, None))
        };
        // the same words whether the holder is installed or an earlier item of the load
        let describe = |n: &str| {
            let held = (own.named(n).and_then(|it| it.describe(items.lent())))
                .or_else(|| board?.describe_holder(n, bound));
            duplicate_error(n, held.as_deref().unwrap_or("an earlier declaration"))
        };
        let refused = match self {
            PreparedItem::Def(p) => taken(&p.name).then(|| describe(&p.name)),
            PreparedItem::Record(p) => taken(&p.decl.name).then(|| describe(&p.decl.name)),
            PreparedItem::Data(p) => p
                .sig
                .first_unavailable_name(taken, taken_for_con)
                .map(|clash| DataSig::name_error(clash, describe)),
        };
        refused.map_or(Ok(()), Err)
    }

    /// Puts the item, over `view`, to the kernel behind, and writes its row under `mark` if it passes. A one-shot door and a
    /// load's [`Worker::check`] both come here: no other code makes a row for a checked item. ([`Globals::keep`] adds a body to a row that is already there.)
    fn check_into(
        self,
        view: View<'_>,
        limits: Limits,
        mark: u64,
        cost: &mut TaskCost,
    ) -> Result<(), Error> {
        let t = view.items.tables;
        match self {
            PreparedItem::Def(p) => {
                t.defs
                    .set(p.id.0, p.admitted(view, limits, cost, false)?, mark)
            }
            PreparedItem::Data(p) => {
                let fault = |decl| {
                    let of = (p.id, &p.sig, decl);
                    walked(view, limits, |st| {
                        crate::data::in_shape(view, st, of, &limits)
                    })
                };
                // (the kernel is not to hold what cannot be kept here)
                let mut decl = p
                    .derived
                    .map_err(|no| fault(None).map_or_else(|| no.into_error(), Error::for_now))?;
                #[cfg(debug_assertions)]
                if let Some(bug) = walked(view, limits, |st| {
                    let own = view.with_own_data(&decl);
                    crate::data::as_stated::check_transcription(own, st, p.id, &p.sig)
                }) {
                    return Err(bug);
                }
                let said = behind(view, limits, cost, Asked::Data(p.id, &p.sig));
                let reads = said.map_err(|no| no.or_for_now(|| fault(Some(&decl))))?;
                (decl.trace, decl.mentions) = (reads.expect("no judgment"), p.header.mentions);
                t.datas.set(decl.id.0, decl, mark);
            }
            PreparedItem::Record(p) => {
                let fault = || {
                    walked(view, limits, |st| {
                        crate::record::in_shape(view, st, &p.decl)
                    })
                };
                let said = behind(view, limits, cost, Asked::Record(&p.decl));
                let reads = said.map_err(|no| no.or_for_now(fault))?;
                let mut decl = p.decl;
                (decl.trace, decl.mentions) = (reads.expect("no judgment"), p.header.mentions);
                t.records.set(decl.id.0, decl, mark);
            }
        }
        Ok(())
    }
}

/// The reads on which the kernel's yes to `asked` rests, or as `Err` those on which it rests that two sides differ.
fn behind(
    view: View<'_>,
    limits: Limits,
    cost: &mut TaskCost,
    asked: Asked<'_>,
) -> Result<Result<Trace, Trace>, Error> {
    let Some(kernel) = &view.items.tables.behind else {
        let why = "this session has no kernel, so it can check nothing: open it by `antt_elab::session::kernel::core_session`, or put a kernel behind it by `Globals::before`";
        return Err(Error::new(ErrorKind::NotYetSupported, why));
    };
    limits.stack.check_thread();
    let answer = kernel.ask(view.showing(limits.stack), limits, asked);
    let reads = (answer.reads.iter()).map(|&(item, kind)| crate::trace::Read::of(item, kind));
    let reads = Trace {
        reads: reads.collect(),
    };
    *cost = answer.cost;
    match answer.said {
        Said::Yes => Ok(Ok(reads)),
        Said::Differ => Ok(Err(reads)),
        Said::Limit(limit) => Err(limit_error(limit).having_read(reads)),
        Said::No(kind) => {
            let named = ErrorKind::named(&kind).unwrap_or(ErrorKind::Internal);
            let found = out_of_scope(view, limits, asked);
            let plain = || match named {
                ErrorKind::Internal => {
                    let why = format!("bug in antt: the kernel says {kind:?}; please report it");
                    Error::new(named, why).for_now()
                }
                _ => Error::new(named, format!("the kernel refuses this ({kind})")).for_now(),
            };
            Err(found.unwrap_or_else(plain).having_read(reads))
        }
    }
}

/// What a walk for the words of a refusal finds.
fn walked(
    view: View<'_>,
    limits: Limits,
    walk: impl for<'v> FnOnce(&mut Store<'v>) -> Result<(), Error>,
) -> Option<Error> {
    let ended = Store::run(for_a_walk(limits), |st| {
        st.task = TaskState::new(view.token.id());
        st.task.keep_no_trace();
        st.met.begin(Block { start: 0, end: 0 });
        walk(st)
    });
    ended.ok()?.err().filter(|it| it.limit.is_none())
}

/// Of a definition or a judgment.
fn out_of_scope(view: View<'_>, limits: Limits, asked: Asked<'_>) -> Option<Error> {
    let held = |tm: Option<TmId>| tm.map_or(DefBody::Assumed, DefBody::Checked);
    let (name, levels, all) = match asked {
        Asked::Def {
            name,
            levels,
            ty,
            body,
            ..
        } => (name, levels, vec![(ty, body)]),
        Asked::Keep(d, levels, ty, tm) => {
            // (it is hidden from its own body)
            let name = &view.items.tables.defs.get(d.0)?.item.name;
            (&**name, levels, vec![(ty, held(tm))])
        }
        Asked::Pay(d, levels, ty, tm) => {
            let name = view.items.name_of(ItemRef::Def(d))?;
            (&**name, levels, vec![(ty, DefBody::Checked(tm))])
        }
        Asked::Judge(_, levels, statement) => {
            let all = match statement {
                Statement::Holds { ty, tm } => vec![(ty, Some(tm))],
                Statement::Equal { ty, a, b } => vec![(ty, Some(a)), (ty, Some(b))],
                Statement::EqualTypes { a, b } => vec![(a, None), (b, None)],
            };
            let all = all.into_iter().map(|(ty, tm)| (ty, held(tm)));
            ("a judgment", levels, all.collect())
        }
        Asked::Data(..) | Asked::Record(_) | Asked::Written(_) => return None,
    };
    let levels = levels.len() as u32;
    walked(view, limits, |st| {
        (all.into_iter()).try_for_each(|(ty, body)| in_scope(view, st, name, levels, ty, body))
    })
}

/// The walk of a definition's type and of what it holds.
fn in_scope<'v>(
    view: View<'_>,
    st: &mut Store<'v>,
    name: &str,
    levels: u32,
    ty: TmId,
    body: DefBody,
) -> Result<(), Error> {
    let ev = view.ev_in(st);
    let (of_type, of_held) = places(body);
    let closed = Vars { all: 0, dims: 0 };
    crate::scope::scope_ok_at(&ev, st, ty, of_type, closed, levels)
        .map_err(|e| in_def(name, "type", e))?;
    if let Some(held) = body.held() {
        crate::scope::scope_ok_at(&ev, st, held, of_held, closed, levels)
            .map_err(|e| in_def(name, "body", e))?;
    }
    seal_ok(view.terms, ty, body).map_err(|e| in_def(name, "type", e))
}

/// Phase B of a two-phase load, begun by [`Globals::begin_checking`]: a second handle on the
/// session's tables, a handle on its shared term arena (everything prepared is published in it),
/// and a board that lists the prepared items — everything a [`Worker`] reads,
/// OWNED, so that it is `Send + Sync + 'static` and a driver may hand it (in an `Arc`) to threads
/// that outlive the load, taking it back when they are done with it. While it exists the
/// handle that began it installs nothing; its arena can be written (the checking tasks' snapshots cover what was prepared);
/// [`Globals::finish_checking`] consumes it and installs what was checked.
#[derive(Debug)]
pub struct Checking {
    /// what the session's [`Globals::load_in_flight`] counts
    own: Arc<Held>,
    shared: Arc<crate::syntax::SharedTerms>,
    board: Board,
    /// A share of the session's token, so that its id stays this session's alone while the
    /// load is in flight (a `Checking` is owned: it can outlive its `Globals`).
    token: SessionToken,
    limits: Limits,
}

impl Checking {
    pub fn board(&self) -> &Board {
        &self.board
    }

    /// A [`Worker`] for this load on the CURRENT thread, whose stack budget is `stack`
    /// ([`StackBudget::at_thread_entry`], taken by the thread itself; [`StackBudget::UNLIMITED`] for no probe).
    /// Making one takes the shared tables' reader handles once; checking with it then writes one shared
    /// reference count per item and no other — the item's own share of the session's token, given
    /// back when the check consumes it. Must
    /// not panic (the pool's threads make theirs outside the `catch_unwind` that turns a check's panic into the item's fate, with
    /// an item already in hand) — and cannot, for any arena whose ids fit `u32`, which is all of them.
    pub fn worker(&self, stack: StackBudget) -> Worker<'_> {
        let sees = Sees {
            own: self.own.mark,
            also: self.board.mark,
            nodes: self.shared.len() as u32,
        };
        Worker {
            load: self,
            sees,
            limits: self.limits.with_stack(stack),
            terms: Terms::over(&self.shared),
            last: None,
        }
    }
}

/// One thread's means of checking the items of a load. It never waits for an item or for another task's work. Each
/// [`Worker::check`] is one task; on success the item's row is written under the
/// board's mark, where later tasks read it. The caller (the driver's scheduler) promises that everything an item mentions is
/// published before its check starts.
///
/// Its task arena is emptied before each item ([`Terms::reset`]) rather than built and dropped per item.
/// The point is not the allocation: an arena per item clones and drops the shared tables'
/// `Arc`s — reference counts that every thread's readers also point at — so each such write
/// invalidates a cache line other threads are reading (`docs/parallelism.md`, stage two, landed,
/// has the measurement).
pub struct Worker<'g> {
    load: &'g Checking,
    /// the nodes are counted before `terms` takes its first snapshot
    sees: Sees,
    limits: Limits,
    terms: Terms,
    /// what the item checked last might see ([`Worker::last_check`])
    last: Option<Bound>,
}

/// What checking one item came to ([`Worker::check`]).
#[derive(Debug)]
pub struct CheckOutcome {
    /// Admitted (and published into the board), or why not. `Ok` speaks of this item given the
    /// load's earlier ones, assumptions among them, and installs nothing:
    /// [`Globals::finish_checking`] installs the items up to the first not admitted, and only what
    /// is installed is the session's and in its [`Globals::trust_report`].
    pub verdict: Result<(), Error>,
    /// What the check's task took.
    pub cost: TaskCost,
}

/// What one task took. Of a check, the kernel behind reports it ([`crate::behind::Answer::cost`]). The parallel checker
/// gives it per item ([`CheckOutcome`]); the one-shot doors and [`Globals::in_task`] through their `_with_cost` forms.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TaskCost {
    /// Steps taken: all of them if the task finished, the count at the refusal if it was refused past a limit.
    pub steps: u64,
    /// Rows of toil taken: the work that steps do not count ([`crate::store::Resource::Toil`]). `None` where it is not
    /// known: a refusal past another limit carries its steps and not its toil.
    pub toil: Option<u64>,
    /// The most bytes that the task's values took.
    pub peak_store_bytes: u64,
    /// The most that the task's memory limit was held against.
    pub peak_charged_bytes: u64,
    /// Where the task's bytes went, by table, if that was reported.
    pub store_census: Vec<crate::store::TableCensus>,
}

impl Worker<'_> {
    /// Check one prepared item and, if it is admitted, publish it into the board. The verdict
    /// is the one the one-shot door gives. The terms that a refusal names or shows ([`Error::parts`]) may be handles of this
    /// worker's arena, which it lends until its next call ([`Worker::last_check`]).
    ///
    /// # Panics
    /// If `item` was prepared by a session other than this load's, or is this session's but not
    /// one of the items the load was begun with.
    pub fn check(&mut self, item: PreparedItem) -> CheckOutcome {
        // (a scratch handle is never issued twice, so one that crossed items or tasks names nothing
        // and is refused in words, in every build)
        self.terms.reset();
        self.last = Some(item.header().bound);
        self.refuse_foreign("Worker::check", &item);
        let (mut cost, board) = (TaskCost::default(), &self.load.board);
        let view = self.view(item.header().bound);
        let verdict = (item.names_free(&self.load.own, Some(board), view.items))
            .and_then(|()| item.check_into(view, self.limits, board.mark, &mut cost));
        CheckOutcome { verdict, cost }
    }

    /// What it takes to print what a refusal of this worker's last [`Worker::check`] shows. `None` before the first
    /// check, and once the worker has gone on to [`Worker::admit_trusted`], which empties the arena too.
    pub fn last_check(&self) -> Option<Showing<'_>> {
        Some(self.view(self.last?).showing(self.limits.stack))
    }

    /// Refuses another session's item (the load's [`Checking`] keeps the session's identity its alone), and an item of this
    /// session that the load was not begun with; both in every build.
    fn refuse_foreign(&self, door: &str, item: &PreparedItem) {
        assert!(
            item.header().session.id() == self.load.token.id(),
            "{door}: the prepared item `{}` was prepared by ANOTHER SESSION (another `Globals`) \
             — a prepared item's terms are indices into the arena of the session that prepared it \
             and mean nothing in this one; check it with a `Worker` of the session \
             whose `prepare_…` made it",
            item.names().first().copied().unwrap_or("?")
        );
        assert!(
            (self.load.board.expected)
                .binary_search(&(item.item(), item.header().serial))
                .is_ok(),
            "{door}: the prepared item `{}` is this session's but NOT ONE OF THE ITEMS THIS LOAD WAS \
             BEGUN WITH (it was left out of the list given to `begin_checking`, prepared after it, or \
             kept after its id was spent) — a load checks exactly the items handed to `begin_checking`; prepare it \
             again and hand it to the load it belongs to",
            item.names().first().copied().unwrap_or("?")
        );
    }

    /// Admit one prepared item WITHOUT CHECKING IT and publish it into the board, where later
    /// items read it exactly as if [`Worker::check`] had admitted it (`crate::trust` says what
    /// this is for and why it asks for a grant). What this door guarantees of it: the item was
    /// prepared by this session, so its terms are final and a data
    /// declaration's are derived from its signature's shape (one whose shape allows no derivation
    /// is refused); its names are free (refused otherwise, with the words `check` uses); its
    /// own terms pass the scope pass (bound indices, known items at their level arity,
    /// levels in scope, no metavariable — refused otherwise, in a check's words);
    /// it records [`Admission::Trusted`] and an
    /// empty trace. What the CALLER answers for, as for `check`: everything it mentions is
    /// published; and — for this door only — that something else has TYPED the terms, because
    /// nothing here does: not the type's sort, not the body against it, not the signature or
    /// boundary checks ([`Admission::Trusted`] says what then rests on it).
    ///
    /// # Panics
    /// If `item` was prepared by a session other than this load's, or is this session's but not
    /// one of the items the load was begun with.
    pub fn admit_trusted(&mut self, _: TrustedAdmission, item: PreparedItem) -> Result<(), Error> {
        self.terms.reset();
        self.last = None;
        self.refuse_foreign("Worker::admit_trusted", &item);
        let (view, board) = (self.view(item.header().bound), &self.load.board);
        item.names_free(&self.load.own, Some(board), view.items)?;
        let t = view.items.tables;
        // the scope pass runs in a task of its own (it reads other items' interfaces and counts a
        // step per node); what that task took is not reported, and what it read is not recorded
        match item {
            PreparedItem::Def(p) => {
                let (id, name) = (p.id, p.name.clone());
                let def = self
                    .run_scope_task(|st| p.admit_trusted(view, st))
                    .unwrap_or_else(|limit| {
                        Err(in_def(&name, "scope check", limit_error(limit)))
                    })?;
                t.defs.set(id.0, def, board.mark);
            }
            PreparedItem::Data(p) => {
                (t.behind.iter()).for_each(|it| it.trusts(p.id, &p.sig));
                let decl = self.run_scope_task(|st| p.admit_trusted(view, st));
                let decl = decl.map_err(limit_error)??;
                t.datas.set(decl.id.0, decl, board.mark);
            }
            PreparedItem::Record(p) => {
                let decl = self.run_scope_task(|st| p.admit_trusted(view, st));
                let decl = decl.map_err(limit_error)??;
                t.records.set(decl.id.0, decl, board.mark);
            }
        }
        Ok(())
    }

    /// What an item prepared against `bound` may see: the session's tables and the board's
    /// earlier items, through this worker's arena.
    fn view(&self, bound: Bound) -> View<'_> {
        let Checking { own, board, .. } = self.load;
        View {
            terms: &self.terms,
            items: Items::of_tables(own, self.sees, bound, &[]).on_board(board),
            token: &self.load.token,
        }
    }

    /// A task for the scope pass of an item that is taken on trust ([`for_a_walk`]). It records no
    /// reads, so its trace must not be taken, and it reports no cost.
    fn run_scope_task<R>(
        &self,
        f: impl for<'v> FnOnce(&mut Store<'v>) -> R,
    ) -> Result<R, ResourceLimitExceeded> {
        let mut task = TaskState::new(self.load.token.id());
        task.keep_no_trace();
        Store::run(for_a_walk(self.limits), |st| {
            st.task = task;
            f(st)
        })
    }
}

/// For the scope pass on trust, which takes a step a node: what passed a check under a low step limit is not refused for its size.
fn for_a_walk(limits: Limits) -> Limits {
    limits.with_max_steps(limits.max_steps.max(Limits::DEFAULT_MAX_STEPS))
}

/// A task under `limits`, for the duration of `f`. `Err`: it was refused past a limit, and its reads are in the error. Either way what it
/// took is in `cost`.
fn run_task_in<R>(
    limits: Limits,
    task: TaskState,
    cost: &mut TaskCost,
    f: impl for<'v> FnOnce(&mut Store<'v>) -> R,
) -> Result<R, Error> {
    let mut reads = Trace::default();
    let r = Store::run(limits, |st| {
        st.task = task;
        // (only the trace is touched after a limit, which is then raised again)
        let r = crate::store::catch_resource_limit(|| f(st)).unwrap_or_else(|limit| {
            reads = st.task.what_was_read();
            resume_unwind(Box::new(limit))
        });
        (r, st.steps(), st.held())
    });
    match r {
        Ok((r, steps, peak_charged_bytes)) => {
            *cost = TaskCost {
                steps,
                toil: Some(0),
                peak_charged_bytes,
                ..TaskCost::default()
            };
            Ok(r)
        }
        Err(limit) => {
            *cost = TaskCost {
                steps: limit.steps,
                toil: (limit.resource == crate::store::Resource::Toil).then_some(limit.limit),
                peak_store_bytes: limit.bytes,
                peak_charged_bytes: limit.bytes,
                store_census: Vec::new(),
            };
            Err(limit_error(limit).having_read(reads))
        }
    }
}

impl PreparedDef {
    pub fn id(&self) -> DefId {
        self.id
    }
    pub fn block(&self) -> Block {
        self.block
    }
    /// Every other item this definition's terms mention, each once, in id order.
    pub fn mentions(&self) -> &[ItemRef] {
        &self.header.mentions
    }
}

impl PreparedData {
    pub fn id(&self) -> DataId {
        self.id
    }
    /// The signature this declaration was prepared from.
    pub fn sig(&self) -> &DataSig {
        &self.sig
    }
    /// Whether the signature's shape and the session's limits allowed deriving (see
    /// [`PreparedData`]).
    pub fn derived(&self) -> bool {
        self.derived.is_ok()
    }
}

impl PreparedRecord {
    pub fn id(&self) -> RecordId {
        self.decl.id
    }
}

impl PreparedDef {
    /// The record to publish, if the kernel takes it. `keeps`: it is the body that its id owes.
    fn admitted(
        self,
        view: View<'_>,
        limits: Limits,
        cost: &mut TaskCost,
        keeps: bool,
    ) -> Result<Def, Error> {
        assert!(
            self.body != DefBody::Withheld || self.owing,
            "`{}` has its body withheld: it comes in on trust alone (Worker::admit_trusted)",
            self.name
        );
        // (the type of a definition that owes its body names only what stands)
        let mut named = (self.header.mentions.iter()).filter(|_| self.body == DefBody::Withheld);
        if let Some(it) = named.find(|it| view.items.name_of(**it).is_none()) {
            let why = Error::new(
                ErrorKind::UnknownDefinition,
                format!("{it:?} does not exist"),
            );
            return Err(in_def(&self.name, "type or body", why));
        }
        let asked = match keeps {
            true => Asked::Keep(self.id, &self.level_names, self.ty, self.body.held()),
            false => Asked::Def {
                id: self.id,
                name: &self.name,
                levels: &self.level_names,
                ty: self.ty,
                body: self.body,
                rank: self.unfold_rank,
                mentions: &self.header.mentions,
            },
        };
        let stopped = |e: Error| match e.parts() {
            &[crate::error::Part::Limit(met)] => {
                let kernel = view.items.tables.behind.as_ref();
                let more = kernel.and_then(|it| it.of_its_limit(met));
                in_def(&self.name, "check", e.and(more))
            }
            _ if e.is_unworded() => in_def(&self.name, "check", e),
            _ => e,
        };
        let reads = behind(view, limits, cost, asked).map_err(stopped)?;
        Ok(self.finish(reads.expect("no judgment")))
    }

    /// The record of this definition as admitted with `trace`.
    fn finish(self, trace: Trace) -> Def {
        let level_params =
            u32::try_from(self.level_names.len()).expect("level parameter count fits u32");
        Def {
            name: self.name,
            level_params,
            level_names: self.level_names,
            ty: self.ty,
            body: self.body,
            block: self.block,
            trace,
            mentions: self.header.mentions,
            admission: match self.body {
                DefBody::Checked(_) | DefBody::Sealed | DefBody::Symbol(_) => Admission::Checked,
                DefBody::Assumed | DefBody::Withheld => Admission::Assumed,
            },
            unfold_rank: self.unfold_rank,
            home: self.home,
        }
    }

    /// This definition's record as admitted ON TRUST (`crate::trust`): the SCOPE pass on its type and
    /// body (bound indices, known items at their level arity, levels in scope and small, no
    /// metavariable), and no other check; then an EMPTY trace (what the scope pass read is not a check's evidence,
    /// and a trusted verdict is not this session's to re-validate), and [`Admission::Trusted`].
    fn admit_trusted<'v>(self, view: View<'_>, st: &mut Store<'v>) -> Result<Def, Error> {
        let nlevels =
            u32::try_from(self.level_names.len()).expect("level parameter count fits u32");
        st.met.begin(self.block);
        in_scope(view, st, &self.name, nlevels, self.ty, self.body)?;
        Ok(Def {
            admission: Admission::Trusted,
            ..self.finish(Trace::default())
        })
    }
}

impl PreparedData {
    /// This declaration's record as admitted ON TRUST (`crate::trust`): the scope pass
    /// on every term of the signature at its context's depth (as for a definition; indices in
    /// scope are already a condition of its shape) and on its universe, with the declaration's own
    /// sorts visible throughout — more than the signature check allows in external positions, whose
    /// invisibility there is how positivity is enforced: positivity is that check's, not claimed
    /// here —, the derived declaration as prepared,
    /// an empty trace, [`Admission::Trusted`] — and no
    /// check of the signature's typing, the boundaries or the derived terms. A signature whose
    /// shape did not allow deriving is refused (the check would have rejected it: nothing can
    /// stand in for the declaration), as is one whose preparation stopped at a limit (as the
    /// check refuses it).
    fn admit_trusted<'v>(self, view: View<'_>, st: &mut Store<'v>) -> Result<DataDecl, Error> {
        let name = self.sig.sorts.first().map_or("?", |s| s.name.as_str());
        let mut decl = match self.derived {
            Ok(decl) => decl,
            Err(NotDerived::Shape(why)) => {
                return Err(Error::new(
                    ErrorKind::InvalidSignature,
                    format!(
                        "the data declaration `{name}` cannot be admitted on trust: its signature has a shape no eliminator can be derived for ({why}), which the check would have rejected too"
                    ),
                ));
            }
            Err(NotDerived::Limit(refusal)) => return Err(refusal),
        };
        let own = view.with_own_data(&decl);
        let nlevels =
            u32::try_from(self.sig.level_names.len()).expect("level parameter count fits u32");
        let ev = own.ev_in(st);
        // (the declared universe is a level, not a term of the signature: it is wrapped as `Type ℓ`)
        let universe = view.terms.level(self.sig.level.clone());
        let mut terms = crate::data::sig_terms(&self.sig);
        let universe = view.terms.add(crate::syntax::Tm::Type(universe));
        terms.push((universe, Place::Term, Vars { all: 0, dims: 0 }));
        st.met.begin(decl.block);
        for (t, place, vars) in terms {
            crate::scope::scope_ok_at(&ev, st, t, place, vars, nlevels)
                .map_err(|e| e.after(format!("in the signature of `{name}`: ")))?;
        }
        decl.mentions = self.header.mentions;
        decl.admission = Admission::Trusted;
        Ok(decl)
    }
}

impl PreparedRecord {
    /// This record's declaration as admitted ON TRUST (`crate::trust`): the scope pass
    /// on each parameter and field type in its context and on its universe,
    /// empty trace, [`Admission::Trusted`], and no other check.
    fn admit_trusted<'v>(self, view: View<'_>, st: &mut Store<'v>) -> Result<RecordDecl, Error> {
        let mut decl = self.decl;
        let ts = view.terms;
        let ev = view.ev_in(st);
        let np = u32::try_from(decl.params.len()).expect("parameter count fits u32");
        let universe = ts.add(crate::syntax::Tm::Type(ts.level(decl.level.clone())));
        let scoped = (0..decl.params.len())
            .map(|k| (ts.field(decl.params, k).1, k as u32))
            .chain((0..decl.fields.len()).map(|i| (ts.field(decl.fields, i).1, np + i as u32)))
            .chain([(universe, 0)]);
        st.met.begin(decl.block);
        for (t, depth) in scoped {
            let vars = Vars {
                all: depth,
                dims: 0,
            };
            crate::scope::scope_ok_at(&ev, st, t, Place::Term, vars, decl.level_params)
                .map_err(|e| e.after(format!("in the declaration of `{}`: ", decl.name)))?;
        }
        decl.mentions = self.header.mentions;
        decl.admission = Admission::Trusted;
        Ok(decl)
    }
}

/// The items mentioned by the terms reachable from `roots` —
/// exactly what the item's terms reach, never the unreachable scratch its block may also hold
/// (which can name items that do not exist). `own` is left out. A native literal mentions the
/// data declaration its extension's literals are bound to (`natives`): typing it, peeling it and
/// comparing it read that declaration's interface; a literal whose
/// extension is unbound mentions nothing and is refused by the scope pass anyway. `low`: where the item's own block
/// begins ([`Terms::for_each_reachable_mostly_from`]); `u32::MAX` keeps every mark in the hash set.
fn mentions_in(
    terms: &Terms,
    natives: &crate::native::NativeBindings,
    low: u32,
    roots: &[TmId],
    own: Option<ItemRef>,
) -> Vec<ItemRef> {
    use crate::syntax::Tm;
    let mut out: Vec<ItemRef> = Vec::new();
    terms.for_each_reachable_mostly_from(low, roots, |_, node| {
        let r = match node {
            Tm::Def(d, _) | Tm::CofSym(d) => ItemRef::Def(d),
            Tm::DataTy(s, _) | Tm::Elim(s, _) => ItemRef::Data(s.data),
            Tm::Con(c, _) | Tm::PathCon(c, _) => ItemRef::Data(c.data),
            Tm::RecordTy(r, _) => ItemRef::Record(r),
            Tm::Lit(l) => match natives.sort_of(terms.get_lit(l).ext) {
                Some(sort) => ItemRef::Data(sort.data),
                None => return,
            },
            _ => return,
        };
        if Some(r) != own {
            out.push(r);
        }
    });
    out.sort_unstable();
    out.dedup();
    // (a copy: under mimalloc `shrink_to_fit` may keep the block, and the list lives as long as the item)
    out.as_slice().to_vec()
}

/// [`Globals::begin_checking`]'s refusal of a list that is not its items in the order prepared.
#[cold]
#[inline(never)]
fn listed_out_of_place(p: &PreparedItem, before: Bound) -> ! {
    let kind = match p.item() {
        ItemRef::Def(_) => "definition",
        ItemRef::Data(_) => "data declaration",
        ItemRef::Record(_) => "record",
    };
    let was = p.header().bound;
    panic!(
        "begin_checking: the {kind} `{}` is LISTED OUT OF ITS PLACE: when it was prepared {} \
         definition(s), {} data declaration(s) and {} record(s) stood before it, and the list \
         puts {}, {} and {} before it (the session's installed items and the items listed \
         earlier) — a load's list holds its prepared items once each, in the order the \
         `prepare_…` calls made them, starting after the session's installed items (an earlier \
         item was left out, or this one was listed twice or in another order, or a call before it \
         panicked and kept its id: then call `abandon_prepared` and prepare again); list the items \
         in the order prepared",
        p.names().first().copied().unwrap_or("?"),
        was.defs,
        was.datas,
        was.records,
        before.defs,
        before.datas,
        before.records
    )
}

impl Globals {
    /// A table holding only the built-in prelude (`prelude.rs`: `Fiber`, `IsContr`, `Equiv`),
    /// taken unchecked and occupying the first [`DefId`]s and names. (Installed up front rather than on first
    /// use, so that what a front door admits never depends on what was admitted before it.) It has no kernel
    /// behind it until [`Globals::before`]. Each `Globals` has an identity of its own.
    /// Its term arena is sized for this process (`ArenaCapacity::for_this_process`); a
    /// process that keeps several sessions open under an address-space
    /// limit sizes them itself ([`Globals::with_limits`], `Limits::with_arena`). Its tasks run under
    /// [`Limits::on`]'s limits: `stack` is the budget of the thread that the session is used on.
    ///
    /// # Panics
    /// If the session's arena cannot be reserved, or has no room for the prelude
    /// ([`Globals::try_with_limits`] reports those instead).
    ///
    /// It admits nothing but on trust until a kernel stands behind it ([`Globals::before`]).
    pub fn on(stack: StackBudget) -> Globals {
        Globals::with_limits(Limits::on(stack))
    }

    /// As [`Globals::on`], with each task under `limits` — a smaller
    /// memory budget, or the stack budget of
    /// the thread this session's front doors will run on (`Limits::with_stack`; a session is
    /// used on the thread whose budget it carries — checked when a task opens and when a data
    /// declaration is prepared).
    ///
    /// # Panics
    /// If the session's term arena cannot be reserved (`limits.arena_capacity()`; an address-space limit
    /// below it is the usual cause) — with the operating system's reason — or has no room for the
    /// prelude; a driver that wants to report that and exit uses [`Globals::try_with_limits`].
    pub fn with_limits(limits: Limits) -> Globals {
        Globals::try_with_limits(limits).unwrap_or_else(|e| panic!("cannot open a session: {e}"))
    }

    /// As [`Globals::with_limits`], reporting an arena that cannot be reserved instead of panicking,
    /// and likewise an arena with no room for the prelude. (Wherever the arena fills, the process's
    /// panic hook is called before the `Err` comes back.)
    pub fn try_with_limits(limits: Limits) -> Result<Globals, antt_appendvec::ReserveError> {
        use antt_appendvec::ReserveError::NoRoom;
        let made = || Terms::with_capacity(limits.arena_capacity());
        let terms = crate::store::catch_resource_limit(made).map_err(|_| NoRoom)??;
        // the built-in prelude is fixed text, not the user's: the step limit and the byte budget apply
        // from the caller's first item on
        let mut g = Globals {
            token: SessionToken::new(),
            terms,
            own: Arc::new(Held::nothing(&Arc::new(Tables {
                defs: Rows::new(),
                datas: Rows::new(),
                records: Rows::new(),
                behind: None,
                decided_by: None,
                named: Box::new(Shelves {
                    all: std::array::from_fn(|_| Shelf::default()),
                    giving: Mutex::default(),
                    poisoned: AtomicBool::default(),
                }),
                marks: Box::new(AtomicU64::new(NOBODY + 1)),
                ids: Default::default(),
                prelude: None,
                natives: crate::native::NativeBindings::unbound(Default::default()),
                names: None,
                carried: None,
            }))),
            is_a_hand: false,
            promise: None,
            foretold: Cell::new(None),
            reserved: Default::default(),
            chosen: Cell::default(),
            named_last: Default::default(),
            unfold_rank: 0,
            home: 0,
            prepared: 0,
            abandoned: 0,
            settled: 0,
            groups: Vec::new(),
            task_limits: limits.with_no_step_limit().with_max_bytes(u64::MAX),
        };
        crate::store::catch_resource_limit(|| crate::prelude::install(&mut g)).or(Err(NoRoom))?;
        g.task_limits = limits;
        Ok(g)
    }

    /// This session with `natives` as its enabled native extensions
    /// ([`crate::native`]) — what
    /// `--allow-native-ext` selected, or the empty set it starts with. The set is part of
    /// the session's identity, so it is fixed before anything but the built-in prelude is
    /// admitted.
    ///
    /// # Panics
    /// If a client's item has already been admitted (or prepared) into this session.
    pub fn with_natives(mut self, natives: crate::native::NativeSet) -> Globals {
        assert!(
            self.holds_only_prelude() && self.behind().is_none(),
            "Globals::with_natives: the enabled native extensions are fixed before any item is admitted or a kernel is put behind"
        );
        self.tables_mut().natives = crate::native::NativeBindings::unbound(natives);
        self
    }

    /// This session with `kernel` behind it ([`crate::behind`]). Its yes is taken unchecked, so this asks for the grant, and the trust report names its type.
    pub fn before<K: Behind + 'static>(mut self, _: TrustedAdmission, kernel: K) -> Globals {
        assert!(self.holds_only_prelude(), "Globals::before: items are in");
        let t = self.tables_mut();
        assert!(
            t.behind.is_none(),
            "Globals::before: it has a kernel behind"
        );
        t.behind = Some(Arc::new(kernel));
        t.decided_by = Some((std::any::TypeId::of::<K>(), std::any::type_name::<K>()));
        self
    }

    /// [`Behind::seconded`] of the kernel behind.
    pub fn seconded(&self) -> Option<[u64; 2]> {
        self.own.tables.behind.as_ref()?.seconded()
    }

    /// Of the kernel behind this session, if it has one, the calls that tell it nothing.
    pub fn behind(&self) -> Option<&dyn crate::behind::Copies> {
        Some(&**self.own.tables.behind.as_ref()?)
    }

    /// This session with `write` as the way names are written in whatever is printed over its items:
    /// the terms that the kernel's refusals show (a name that a message states directly is put
    /// in as it is), and whatever else a printer over [`Globals::items`] prints, unless it is told otherwise
    /// (`antt_text::print::Printer::writing_names`). The kernel takes any string for a name;
    /// a front end whose language cannot spell every string bare says here how it spells the rest,
    /// so that what is printed for its users reads back. It bears on printed text and nothing else.
    ///
    /// # Panics
    /// If a [`Checking`], a hand, a [`Promise`] or a [`Kept`] is alive on this session.
    pub fn writing_names(mut self, write: crate::published::NameWriter) -> Globals {
        self.tables_mut().names = Some(write);
        self
    }

    /// This session with `it` carried for its front end, which finds it by [`Items::carried`]. This crate never looks into it.
    ///
    /// # Panics
    /// If a [`Checking`], a hand, a [`Promise`] or a [`Kept`] is alive on this session.
    pub fn carrying(mut self, it: Box<crate::published::Carried>) -> Globals {
        self.tables_mut().carried = Some(it);
        self
    }

    /// The native extensions this session has enabled (empty unless [`Globals::with_natives`]
    /// gave some).
    pub fn natives(&self) -> crate::native::NativeSet {
        self.own.tables.natives.set()
    }

    /// The enabled set together with the sorts bound to it so far.
    pub fn native_bindings(&self) -> &crate::native::NativeBindings {
        &self.own.tables.natives
    }

    /// Bind the enabled extension `ext`'s scalar literals to the data type they inhabit:
    /// the admitted sort `sort`, which must bear the
    /// name the extension gives ([`crate::native::ScalarLiterals::sort`]). From then on a literal of `ext` is a closed
    /// canonical form of that sort — it infers the sort as its type, and every rule that matches
    /// on the sort's constructors peels literals. The declaration must have the shape that makes a
    /// peeled layer a well-typed constructor term, with nothing else to check but its proof fields' types: ONE sort, no level
    /// parameters, no parameters, no indices, no constructor with dimensions, every field of
    /// every constructor a plain recursive field (the sort itself), of a sort bound earlier, or a
    /// proof field ([`crate::native::Field::Proof`]) whose type reaches no definition that may be
    /// stuck at closed arguments, the
    /// constructors' fields exactly the extension's declared shape
    /// ([`crate::native::ScalarLiterals::shape`]), and the extension's witness a literal that opens
    /// all the way down to constructors. Called by whoever admitted the extension's module (the
    /// elaborator, after `Prim/Native/<Name>.antt`), once.
    ///
    /// # Panics
    /// While a prepared item is outstanding or a load is being checked, as a one-shot door does: an
    /// item's mentions are computed from the bindings when it is prepared, so one prepared before
    /// this call would lack the mention of its literals' data type. If the extension's code panics over
    /// its witness, the sort is left unbound.
    ///
    /// Errors: `ext` not enabled or without scalar literals, or already bound, or the sort bound
    /// to another extension or a bound operation's result (`Internal`); `sort` not a sort bearing
    /// the name the extension gives for its literals' sort (`UnknownData`); the declaration not of
    /// that shape, or a witness that does not open (`InvalidSignature`, saying which rule).
    pub fn bind_native_literals(
        &mut self,
        ext: crate::native::ExtIx,
        sort: crate::syntax::SortRef,
    ) -> Result<(), Error> {
        self.refuse_while_prepared("Globals::bind_native_literals", None);
        self.refuse_in_a_group("Globals::bind_native_literals");
        let internal = |m: String| Error::new(ErrorKind::Internal, m);
        let nb = &self.own.tables.natives;
        let name = nb.name(ext).ok_or_else(|| {
            internal(format!(
                "bind_native_literals: extension #{} is not enabled",
                ext.index()
            ))
        })?;
        let scalar = nb.scalar(ext).ok_or_else(|| {
            internal(format!(
                "bind_native_literals: extension {name:?} has no scalar literals"
            ))
        })?;
        if nb.sort_of(ext).is_some() {
            return Err(internal(format!(
                "bind_native_literals: extension {name:?} is already bound"
            )));
        }
        // the caller hands over the sort it admitted; the extension names the sort its literals
        // are FOR — the two must agree, so that a binding is never to "whatever got that name"
        let sort_name = scalar.sort();
        let named_so = (self.data(sort.data))
            .and_then(|d| d.sorts.get(sort.sort as usize))
            .is_some_and(|s| *s.name == *sort_name);
        if !named_so {
            return Err(Error::new(
                ErrorKind::UnknownData,
                format!(
                    "native extension {name:?}: sort #{}.{} is not an admitted data type named `{sort_name}`, the sort its literals inhabit",
                    sort.data.0, sort.sort
                ),
            ));
        }
        if let Some(other) = nb.ext_of(sort) {
            return Err(internal(format!(
                "bind_native_literals: `{sort_name}` is already bound to extension {:?}",
                nb.name(other).unwrap_or("?")
            )));
        }
        if nb.ops().iter().any(|o| o.result == sort) {
            return Err(internal(format!(
                "bind_native_literals: `{sort_name}` is already the result type of a bound native operation, so it cannot be given literals"
            )));
        }
        let decl = held(self.datas(), sort.data.0);
        let refuse = |why: &str| {
            Err(Error::new(
                ErrorKind::InvalidSignature,
                format!(
                    "native extension {name:?}: `{sort_name}` cannot carry scalar literals: {why} (a literal's sort must be a single, inhabited sort with no level parameters, parameters, indices or higher constructors, whose constructors' fields are each the sort itself, a sort that already carries literals or a proof field, as in the extension's declared shape)"
                ),
            ))
        };
        if decl.nsorts() != 1 {
            return refuse("it is one of several mutually defined sorts");
        }
        if decl.level_params != 0 {
            return refuse("it has level parameters");
        }
        if decl.nparams() != 0 {
            return refuse("it has parameters");
        }
        if !decl.is_plain() {
            return refuse("it has indices or a constructor with dimensions");
        }
        // the declaration's constructors are exactly the shape the extension's `peel` speaks in
        // (so every peel within that shape is a constructor OF THIS DECLARATION applied to literals
        // of its fields' sorts and the elements of its proof fields)
        use crate::{data::FieldKind, native::Field, syntax::Tm};
        let shape = scalar.shape();
        let declared: Vec<usize> = decl.cons.iter().map(|c| c.fields.len()).collect();
        if !declared.iter().copied().eq(shape.iter().map(|c| c.len())) {
            return refuse(&format!(
                "its constructors' arities {declared:?} are not the shape the extension peels into, {shape:?}"
            ));
        }
        let mut fields = Vec::with_capacity(shape.len());
        for (con, wanted) in decl.cons.iter().zip(shape) {
            let mut exts = Vec::with_capacity(wanted.len());
            for (k, want) in wanted.iter().enumerate() {
                let ty = self.terms.field(con.fields, k).1;
                let of = match (con.kinds[k], self.terms.get(ty)) {
                    (FieldKind::Rec { arity: 0, .. }, _) => Some((Some(ext), Field::Own)),
                    (FieldKind::Ext, Tm::DataTy(s, _)) if nb.ext_of(s).is_some() => {
                        (nb.ext_of(s)).and_then(|e| Some((Some(e), Field::Of(nb.name(e)?))))
                    }
                    (FieldKind::Ext, _) => Some((None, Field::Proof)),
                    _ => None,
                };
                match of {
                    // whether a proof field's type computes must not turn on which file asks
                    Some((None, is)) if is == *want => match self.reaches_what_may_be_stuck(ty) {
                        None => exts.push(None),
                        Some(stuck) => {
                            return refuse(&format!(
                                "the type of field {} of constructor `{}` reaches `{stuck}`, which has no body to compute by and is no native operation",
                                k + 1,
                                con.name
                            ));
                        }
                    },
                    Some((e, is)) if is == *want => exts.push(e),
                    _ => {
                        return refuse(&format!(
                            "field {} of constructor `{}` is not what the extension peels into, {want:?}",
                            k + 1,
                            con.name
                        ));
                    }
                }
            }
            fields.push(exts);
        }
        // (before binding: no catch_unwind covers these calls, so a panic here could not undo a binding)
        if !scalar.is_canonical(&scalar.witness()) {
            return refuse("the payload that the extension names as a witness is not canonical");
        }
        // an empty sort has no literal that opens all the way down, and one of it would be a new inhabitant (soundness-ledger I12)
        if !self.binds(ext, None, ItemRef::Data(sort.data)) {
            return refuse(
                "the kernel does not bind it: its shape or its proof field is not the extension's",
            );
        }
        let bound = crate::native::NativeSort { ext, sort, fields };
        self.tables_mut().natives.bind(bound);
        Ok(())
    }

    /// The name of a definition that `t` reaches, through the bodies and types of the definitions that
    /// it mentions, and that may be stuck at closed arguments: one that has no checked body and is no
    /// bound native operation.
    fn reaches_what_may_be_stuck(&self, t: TmId) -> Option<Arc<str>> {
        let nb = &self.own.tables.natives;
        let mut todo = mentions_in(&self.terms, nb, u32::MAX, &[t], None);
        let mut seen = std::collections::BTreeSet::new();
        while let Some(r) = todo.pop() {
            let ItemRef::Def(d) = r else { continue };
            if nb.op_of(d).is_some() || !seen.insert(d) {
                continue;
            }
            match self.def(d).filter(|x| x.body.term().is_some()) {
                Some(x) => todo.extend_from_slice(&x.mentions),
                None => return Some(self.def(d).map_or_else(|| "?".into(), |x| x.name.clone())),
            }
        }
        None
    }

    /// Bind operation `op` of the enabled extension `ext` (an index into
    /// [`crate::native::ScalarLiterals::ops`]) to the admitted definition `def`, which must bear
    /// the name the extension gives it. From then on
    /// `def` applied to literals unfolds to the extension's answer, and to its checked body on
    /// anything else. A SEALED `def` applied to anything else is stuck where its face does not hold
    /// (`docs/kernel/sealed.md`, "A sealed native operation"). `def` must have a body or be sealed,
    /// have no level parameters, and have a type (for a sealed `def`, the type `A` of a reference to it)
    /// written `S₁ → … → Sₖ → R`: at least one argument, each of a bound sort, and `R` either a bound sort or
    /// an enumeration (one plain sort without parameters or level parameters whose constructors have
    /// no fields).
    ///
    /// NOT tested, and on trust, as the extension's Rust is: that `def` is the definition that the
    /// extension answers for ([`crate::native::ScalarLiterals`], "AGREES WITH THE DECLARATIONS"), and that
    /// an enumeration's constructors stand in the order in which the extension counts them.
    ///
    /// # Panics
    /// While a prepared item is outstanding or a load is being checked, as
    /// [`Globals::bind_native_literals`] does. No preparation reads an operation's binding, but a
    /// check does: what is held is to be checked in the session it was prepared in.
    ///
    /// Errors: `ext` not enabled or not bound to a sort, no such operation, or the operation or
    /// the definition already bound (`Internal`: the caller's bug); `def` not an admitted
    /// definition of that name (`UnknownDefinition`); its body or type not as above
    /// (`InvalidSignature`, saying which rule).
    pub fn bind_native_op(
        &mut self,
        ext: crate::native::ExtIx,
        op: usize,
        def: DefId,
    ) -> Result<(), Error> {
        use crate::syntax::Tm;
        self.refuse_while_prepared("Globals::bind_native_op", None);
        self.refuse_in_a_group("Globals::bind_native_op");
        let internal = |m: String| Error::new(ErrorKind::Internal, m);
        let nb = &self.own.tables.natives;
        let (Some(name), Some(scalar), Some(_)) = (nb.name(ext), nb.scalar(ext), nb.sort_of(ext))
        else {
            return Err(internal(format!(
                "bind_native_op: extension #{} must first be enabled and bound to a sort (bind_native_literals)",
                ext.index()
            )));
        };
        let Some(&op_name) = scalar.ops().get(op) else {
            return Err(internal(format!(
                "bind_native_op: extension {name:?} has no operation #{op}"
            )));
        };
        if nb
            .ops()
            .iter()
            .any(|o| o.def == def || (o.ext, o.op) == (ext, op))
        {
            return Err(internal(format!(
                "bind_native_op: `{op_name}` or its definition is already bound"
            )));
        }
        let Some(d) = self.def(def).filter(|d| *d.name == *op_name) else {
            return Err(Error::new(
                ErrorKind::UnknownDefinition,
                format!(
                    "native extension {name:?}: definition #{} is not an admitted definition named `{op_name}`",
                    def.0
                ),
            ));
        };
        let refuse = |why: &str| {
            Err(Error::new(
                ErrorKind::InvalidSignature,
                format!("native extension {name:?}: `{op_name}` cannot compute natively: {why}"),
            ))
        };
        if d.body.is_assumed() {
            return refuse("it is assumed, and a native answer must stand in for a checked term");
        }
        if d.level_params != 0 {
            return refuse("it has level parameters");
        }
        let mut arity = 0;
        // (of a sealed `A [ψ ↦ u]`: the type `A` of a reference; the answer stands in for `u`)
        let mut ty = match (d.body, self.terms.get(d.ty)) {
            (DefBody::Sealed, Tm::SubTy(a, _, _)) => a,
            _ => d.ty,
        };
        while let Tm::Pi(_, dom, cod) = self.terms.get(ty) {
            arity += 1;
            if !matches!(self.terms.get(dom), Tm::DataTy(s, _) if nb.ext_of(s).is_some()) {
                return refuse(&format!(
                    "the type of argument {arity} is not a data type that carries literals"
                ));
            }
            ty = cod;
        }
        let Tm::DataTy(result, _) = self.terms.get(ty) else {
            return refuse("its result type is not a data type");
        };
        if arity == 0 {
            return refuse("it takes no argument");
        }
        let rd = held(self.datas(), result.data.0);
        let enumeration = rd.nsorts() == 1
            && rd.level_params == 0
            && rd.nparams() == 0
            && rd.is_plain()
            && rd.cons.iter().all(|c| c.fields.is_empty());
        if nb.ext_of(result).is_none() && !enumeration {
            return refuse(
                "its result type must carry literals or be an enumeration: a data type declared alone, with no parameters, indices or path constructors, whose constructors have no fields",
            );
        }
        if !self.binds(ext, Some(op), ItemRef::Def(def)) {
            return refuse("its type is not the one that the extension gives it");
        }
        self.tables_mut().natives.bind_op(crate::native::NativeOp {
            def,
            ext,
            op,
            arity,
            result,
        });
        Ok(())
    }

    /// Whether nothing but the kernel's built-in prelude has been admitted or prepared.
    pub fn holds_only_prelude(&self) -> bool {
        (self.datas().iter().flatten().count() + self.records().iter().flatten().count() == 0)
            && self.prepared == self.settled
            && (self.defs().iter().zip(0..))
                .all(|(row, i)| row.is_none() || self.is_prelude(DefId(i)))
    }

    /// For [`crate::prelude::install`].
    pub(crate) fn set_prelude(&mut self, p: crate::prelude::Prelude) {
        self.tables_mut().prelude = Some(p);
    }

    /// [`Behind::binds`]
    fn binds(&mut self, ext: crate::native::ExtIx, op: Option<usize>, to: ItemRef) -> bool {
        // (no door is in use while a binding is sent)
        self.tables_mut();
        let (t, over) = (
            &self.own.tables,
            self.view().showing(self.task_limits.stack),
        );
        let name = t.natives.name(ext).expect("it is enabled");
        (t.behind.as_ref()).is_some_and(|it| it.binds(over, name, op, to))
    }

    /// The tables, for what wants the session alone.
    ///
    /// # Panics
    /// If a load is being checked, or a hand or a promise of this session is alive.
    fn tables_mut(&mut self) -> &mut Tables {
        Arc::get_mut(&mut self.own_mut().tables).expect(
            "this call needs the session alone: drop every hand, `Promise` and `Kept` first",
        )
    }

    /// The prelude's handles.
    pub fn prelude(&self) -> &crate::prelude::Prelude {
        (self.own.tables.prelude.as_ref())
            .expect("the built-in prelude is installed by Globals::try_with_limits")
    }

    /// Whether `d` is one of the built-in prelude's definitions rather than one a client
    /// admitted.
    pub fn is_prelude(&self, d: DefId) -> bool {
        d.0 < crate::prelude::BUILT_IN
    }

    /// The error every front door gives a name that is taken — exposed so that a driver which
    /// refuses duplicates before submitting anything (`docs/parallelism.md`, stage two, Phase A)
    /// says it in the kernel's words.
    #[cold]
    pub fn duplicate(&self, name: &str) -> Error {
        match (self.own.named(name)).and_then(|it| it.describe(self.items())) {
            Some(held) => duplicate_error(name, &held),
            // an earlier item of the load in flight, which only the driver can describe
            // (`Globals::duplicate_held_by`), or a constructor that another hand has not published
            None => duplicate_error(name, "an earlier declaration"),
        }
    }

    /// [`Globals::duplicate`] for a name held by something only the caller can describe — an
    /// item of a load not yet installed —, in the words the kernel uses for installed holders:
    /// "a definition", "a data type", "a record", "a constructor of `X`" (`X` the declaration's
    /// first sort).
    #[cold]
    pub fn duplicate_held_by(&self, name: &str, held_by: &str) -> Error {
        duplicate_error(name, held_by)
    }

    /// A fresh task context for one check against this table (`trace.rs`), with its own trace.
    pub(crate) fn new_task(&self) -> TaskState {
        TaskState::new(self.session())
    }

    /// Change the limits later tasks open with and later data and record declarations are prepared under: a
    /// front end that elaborates a prelude of its own before the user's file does so without the
    /// user's step limit and byte budget and sets them afterward; a test lowers a budget mid-session.
    pub fn set_limits(&mut self, limits: Limits) {
        self.close_a_leaked_region();
        self.task_limits = limits;
    }

    /// The limits each task of this session opens with.
    pub fn limits(&self) -> Limits {
        self.task_limits
    }

    pub(crate) fn session(&self) -> SessionId {
        self.token.id()
    }

    /// The term arena, for building candidate terms to submit and for reading admitted ones.
    pub fn terms(&self) -> &Terms {
        &self.terms
    }

    /// The definitions that this handle sees, by id. Here and in
    /// [`Globals::datas`] and [`Globals::records`] a row is `None` if its id went to an item that was
    /// refused, abandoned or withdrawn (an id is issued once), or that another hand has not published.
    pub fn defs(&self) -> Table<'_, Def> {
        Table(&self.own.tables.defs, &self.own.kept, self.sees(), u32::MAX)
    }

    pub fn def(&self, d: DefId) -> Option<&Def> {
        self.defs().get(d.0 as usize)
    }

    /// How many of this session's installed items were admitted on trust rather than checked
    /// (`crate::trust`; each item's own [`Admission`] says which). Zero unless a driver holding a
    /// [`TrustedAdmission`] loaded something. (The kernel's own count; `antt check`'s printed totals
    /// are summed from the modules it reports as loaded on trust.)
    pub fn admitted_on_trust(&self) -> usize {
        self.trust_report().on_trust.len()
    }

    /// What this session has INSTALLED through the three doors that do not have its kernel check
    /// a body against a type, by name: definitions admitted by their type alone
    /// ([`Globals::add_assumed_definition`]), items installed without a check
    /// ([`Worker::admit_trusted`]), and the native extensions enabled ([`Globals::with_natives`]).
    /// It speaks of what this handle sees: items that a load, another hand or a promise has not installed yet are not in it. Call it when the work is done.
    pub fn trust_report(&self) -> TrustReport {
        let t = &self.own.tables;
        let (defs, datas, records) = (
            || self.defs().iter().flatten(),
            || self.datas().iter().flatten(),
            || self.records().iter().flatten(),
        );
        let assumed = defs()
            .filter(|d| d.body.is_assumed() || owes(d))
            .map(|d| d.name.clone())
            .collect();
        let mut on_trust: Vec<Arc<str>> = Vec::new();
        on_trust.extend(
            defs()
                .filter(|d| d.admission.is_trusted())
                .map(|d| d.name.clone()),
        );
        on_trust.extend(
            datas()
                .filter(|d| d.admission.is_trusted())
                .filter_map(|d| d.sorts.first().map(|s| s.name.clone())),
        );
        on_trust.extend(
            records()
                .filter(|r| r.admission.is_trusted())
                .map(|r| r.name.clone()),
        );
        TrustReport {
            assumed,
            on_trust,
            withheld: (defs().filter(|d| d.body == DefBody::Withheld))
                .map(|d| d.name.clone())
                .collect(),
            decided_by: t.decided_by,
            native_extensions: t.natives.set().names(),
            native_operations: (t.natives.ops().iter())
                .map(|o| held(self.defs(), o.def.0).name.clone())
                .collect(),
            native_answers: {
                let items = self.items();
                let named = |name: &Arc<str>, trace: &Trace| {
                    let of = |definitions: bool| {
                        let all = (trace.answers())
                            .filter(|it| matches!(it, ItemRef::Def(_)) == definitions)
                            .map(|it| items.name_of(it).expect("what was read is held").clone());
                        Vec::from_iter(BTreeSet::from_iter(all))
                    };
                    let a = NativeAnswers {
                        item: name.clone(),
                        operations: of(true),
                        literals: of(false),
                    };
                    (!a.operations.is_empty() || !a.literals.is_empty()).then_some(a)
                };
                let defs = defs().filter_map(|d| named(&d.name, &d.trace));
                let datas = datas().filter_map(|d| named(&d.sorts.first()?.name, &d.trace));
                let records = records().filter_map(|r| named(&r.name, &r.trace));
                defs.chain(datas).chain(records).collect()
            },
        }
    }

    pub fn lookup(&self, name: &str) -> Option<DefId> {
        match self.own.named(name)? {
            Named::Def(d) => self.def(d).and(Some(d)),
            _ => None,
        }
    }

    /// The data declarations that this handle sees, by id.
    pub fn datas(&self) -> Table<'_, DataDecl> {
        Table(&self.own.tables.datas, &[], self.sees(), u32::MAX)
    }

    pub fn data(&self, d: DataId) -> Option<&DataDecl> {
        self.datas().get(d.0 as usize)
    }

    /// The record declarations that this handle sees, by id.
    pub fn records(&self) -> Table<'_, RecordDecl> {
        Table(&self.own.tables.records, &[], self.sees(), u32::MAX)
    }

    pub fn record(&self, r: RecordId) -> Option<&RecordDecl> {
        self.records().get(r.0 as usize)
    }

    /// The sort or record a name denotes, if a data or record declaration introduced it.
    pub fn lookup_data(&self, name: &str) -> Option<DataName> {
        match self.own.named(name)? {
            Named::Type(it @ DataName::Sort(s)) => self.data(s.data).and(Some(it)),
            Named::Type(it @ DataName::Record(r)) => self.record(r).and(Some(it)),
            _ => None,
        }
    }

    /// Every installed constructor named `name`, in installation order: one, usually; several
    /// when constructors of different declarations share the name (`docs/kernel/signatures.md`, "Names")
    /// — a front end reading the bare name then has an ambiguity to report, and the sort's name
    /// picks one ([`Globals::con_of_sort`], the text format's `X.c`).
    pub fn cons_named(&self, name: &str) -> Vec<ConRef> {
        let Some(Named::Cons(mut all)) = self.own.named(name) else {
            return Vec::new();
        };
        all.retain(|c| self.data(c.data).is_some());
        all
    }

    /// The constructor of sort `sort` named `name` — the one `X.c` denotes for `X` the sort's
    /// name; `None` if the sort is not installed or has no such constructor.
    pub fn con_of_sort(&self, sort: SortRef, name: &str) -> Option<ConRef> {
        let decl = self.data(sort.data)?;
        let con = decl
            .sorts
            .get(sort.sort as usize)?
            .cons
            .iter()
            .copied()
            .find(|&c| &*decl.cons[c as usize].name == name)?;
        Some(ConRef {
            data: sort.data,
            con,
        })
    }

    /// A name a definition, sort or record may not take: one anything published bears — a
    /// definition (the built-in prelude's among them), a sort, a record or a constructor.
    pub fn name_taken(&self, name: &str) -> bool {
        self.own.named(name).is_some()
    }

    /// Whether `name` is the first segment of some published item's dotted name — a module's
    /// name as its items carry it (`Nat` for `Nat.add`).
    /// The display's question, with [`Self::name_taken`]: a binder so named is told apart, or
    /// its context line would read `Nat : Nat.ℕ`.
    pub fn name_heads_an_item(&self, name: &str) -> bool {
        let head = format!("{name}.");
        let from = (
            std::ops::Bound::Included(&*head),
            std::ops::Bound::Unbounded,
        );
        let some_under = |names: &Names| {
            (names.range::<str, _>(from).next()).is_some_and(|(n, _)| n.starts_with(&head))
        };
        let shelves = &self.own.tables.named;
        !(name.is_empty() || name.contains('.'))
            && (some_under(&self.own.passing)
                || (0..SHELVES).any(|at| some_under(&shelves.read(at))))
    }

    /// A name a CONSTRUCTOR may not take: a definition's, a sort's or a record's. (Another
    /// declaration's constructor may bear it; its own declaration's names it may not repeat, which
    /// is the signature's to say — [`DataSig::first_unavailable_name`].)
    pub fn name_taken_for_con(&self, name: &str) -> bool {
        matches!(self.own.named(name), Some(Named::Def(_) | Named::Type(_)))
    }

    /// Runs `f` in a task that counts its steps and records what it reads. `Err`: it ran past one of the session's limits.
    pub fn in_task<R>(
        &self,
        f: impl for<'v> FnOnce(&Ev<'_, 'v>, &mut Store<'v>) -> R,
    ) -> Result<R, Error> {
        self.in_task_with_cost(&mut TaskCost::default(), f)
    }

    /// [`Globals::in_task`] under `limits` instead of the session's.
    pub fn in_small_task<R>(
        &self,
        limits: Limits,
        f: impl for<'v> FnOnce(&Ev<'_, 'v>, &mut Store<'v>) -> R,
    ) -> Result<R, Error> {
        self.task_over(limits, &mut TaskCost::default(), f)
    }

    /// [`Globals::in_task`], reporting what the task took into `cost`, on either outcome.
    pub fn in_task_with_cost<R>(
        &self,
        cost: &mut TaskCost,
        f: impl for<'v> FnOnce(&Ev<'_, 'v>, &mut Store<'v>) -> R,
    ) -> Result<R, Error> {
        self.task_over(self.task_limits, cost, f)
    }

    fn task_over<R>(
        &self,
        limits: Limits,
        cost: &mut TaskCost,
        f: impl for<'v> FnOnce(&Ev<'_, 'v>, &mut Store<'v>) -> R,
    ) -> Result<R, Error> {
        let view = self.view();
        run_task_in(limits, self.new_task(), cost, |st| f(&view.ev_in(st), st))
    }

    /// Does `statement` hold, under the level parameters `level_params`? The word of the kernel behind the
    /// session, and nothing is installed. The terms are trusted no more than a candidate definition's:
    /// they are checked in the empty context, and of an equality each side is checked first.
    ///
    /// - `Ok(Some(_))`: it holds.
    /// - `Ok(None)`, of an equality only: both sides are well typed, and conversion does not find
    ///   them equal. That is no judgment: the kernel does not say that they are unequal.
    /// - `Err(_)`: a term is ill scoped or ill typed, the check ran past one of the session's limits,
    ///   or the session has no kernel.
    ///
    /// # Handles
    /// The terms must be this session's own ([`Globals::add_definition`], "Handles"). Another
    /// session's handle that is in range here names this session's node at that index, in silence.
    /// That node is then judged, and the `Judged` is true of it: it is not what the caller meant.
    ///
    /// # Panics
    /// If a term of the statement is a scratch handle ([`TmId::is_scratch`]), or names nothing in
    /// this session's arena ([`Terms::get`]).
    pub fn judge(
        &self,
        level_params: &[&str],
        statement: Statement,
    ) -> Result<Option<Judged>, Error> {
        self.judge_with(&mut TaskCost::default(), &[], level_params, statement)
    }

    /// [`Globals::judge`], reporting what the task took into `cost`, on either outcome. Where conversion meets two different
    /// definitions it unfolds one of `first` before one that is not. That is advice on cost. It can move an answer to or from a
    /// limit, and otherwise not: which of two definitions is unfolded first does not change what is decided
    /// by a comparison. An id on the
    /// list that names nothing, or an item that was withdrawn, is met by no comparison.
    pub fn judge_with(
        &self,
        cost: &mut TaskCost,
        first: &[DefId],
        level_params: &[&str],
        statement: Statement,
    ) -> Result<Option<Judged>, Error> {
        assert!(!self.own.tables.named.is_poisoned(), "{POISONED}");
        let level_params: Arc<[Arc<str>]> = level_params.iter().map(|&s| Arc::from(s)).collect();
        let view = self.view();
        let terms = match statement {
            Statement::Holds { ty, tm } => [ty, tm, tm],
            Statement::Equal { ty, a, b } => [ty, a, b],
            Statement::EqualTypes { a, b } => [a, a, b],
        };
        assert!(
            !terms.into_iter().any(TmId::is_scratch),
            "Globals::judge: a term of the statement is a SCRATCH handle. A statement is \
             of final terms only, because a `Judged` can outlive the scratch region, and \
             then the handle names nothing: add the term with no region open"
        );
        let asked = Asked::Judge(first, &level_params, statement);
        let yes = behind(view, self.task_limits, cost, asked)?;
        Ok(yes.ok().map(|reads| Judged {
            session: self.token.clone(),
            level_params,
            statement,
            reads,
            provisional: self.promise.is_some(),
        }))
    }

    /// The answer of [`Globals::judge_with`] alone. It outlives nothing, so the terms may be scratch.
    pub fn holds(
        &self,
        first: &[DefId],
        level_params: &[&str],
        statement: Statement,
    ) -> Result<bool, Error> {
        assert!(!self.own.tables.named.is_poisoned(), "{POISONED}");
        let levels = Vec::from_iter(level_params.iter().map(|&it| Arc::from(it)));
        let asked = Asked::Judge(first, &levels, statement);
        let said = behind(
            self.view(),
            self.task_limits,
            &mut TaskCost::default(),
            asked,
        );
        said.map(|it| it.is_ok())
    }

    /// Everything this session has published, all of it in bound (`published.rs`).
    pub fn items(&self) -> Items<'_> {
        let t = &self.own.tables;
        let (defs, datas, records) = (t.defs.len(), t.datas.len(), t.records.len());
        let all = Bound {
            defs,
            datas,
            records,
        };
        Items::of_tables(&self.own, self.sees(), all, self.owing())
    }

    /// What it takes to print what a refusal of one of this session's admitting calls shows.
    pub fn showing(&self) -> Showing<'_> {
        self.view().showing(self.limits().stack)
    }

    /// What a door or a task of this session sees: its arena and its tables (`published.rs`).
    pub(crate) fn view(&self) -> View<'_> {
        View {
            terms: &self.terms,
            items: self.items(),
            token: &self.token,
        }
    }

    /// The front door: put `name {α₁ … αₙ} : ty = body` to the kernel behind the session and, only if it
    /// says yes, publish it (`docs/kernel/interface.md` `add_definition`; `soundness-ledger.md` I1).
    ///
    /// ```text
    /// name ∉ Globals    · ⊢ ty type    · ⊢ body ⇐ ⟦ty⟧        (under parameters α₁ … αₙ, rigid)
    /// ─────────────────────────────────────────────────────
    /// Globals ↦ Globals, name {ᾱ} : ty = body
    /// ```
    /// `name` is not in scope in `ty` or `body` — there is no `DefId` for it yet — so recursion is
    /// impossible to express; data types and their eliminators are the only recursion
    /// (`docs/kernel/lowering-contract.md`). Nothing is published on error, and the arena nodes
    /// the candidate used simply stay unused.
    ///
    /// # Handles
    /// `ty` and `body` must be handles that THIS session's arena issued. A handle names no session.
    /// Given another session's handle, this call panics if the handle is out of range here. In
    /// range it names whatever this arena holds at that index, in silence: that node is then checked
    /// and published under `name`. What is admitted is true, but it is not what the caller meant.
    pub fn add_definition(
        &mut self,
        name: &str,
        level_params: &[&str],
        ty: TmId,
        body: TmId,
    ) -> Result<DefId, Error> {
        self.add_definition_with_cost(&mut TaskCost::default(), name, level_params, ty, body)
    }

    /// [`Globals::add_definition`], reporting what the check's task took into `cost` (zero if
    /// the name is taken: that is refused before the check runs).
    pub fn add_definition_with_cost(
        &mut self,
        cost: &mut TaskCost,
        name: &str,
        level_params: &[&str],
        ty: TmId,
        body: TmId,
    ) -> Result<DefId, Error> {
        self.one_shot(cost, "Globals::add_definition", 0, |g| {
            let p = g.prepare_definition(name, level_params, ty, body);
            (p.id, PreparedItem::Def(p))
        })
    }

    /// The front door for a definition WITHOUT a body: ask the kernel behind whether `ty` is a type (or pretype)
    /// under the level parameters and, only then, publish `name {ᾱ} : ty` as an ASSUMED
    /// definition ([`DefBody::Assumed`]) — a rigid head wherever it is met, typed by `ty`,
    /// unfolding to nothing, compared by the variable rule (itself at the same levels, spine
    /// against spine; η at its type applies as to any neutral).
    ///
    /// ```text
    /// name ∉ Globals    · ⊢ ty type        (under parameters α₁ … αₙ, rigid)
    /// ──────────────────────────────────
    /// Globals ↦ Globals, name {ᾱ} : ty   (assumed)
    /// ```
    /// This is the kernel's one axiom-shaped entry (`docs/kernel/interface.md`). Both languages write
    /// it, `axiom f : T`. Under `antt check --allow-holes` the elaborator also
    /// admits by it a declaration whose signature checked but whose body has holes, so that
    /// what depends on it is still checked. What is admitted AGAINST such a definition is a
    /// derivation in the theory extended by the constant `name : ty`; since nothing unfolds it,
    /// every such derivation (the admitted TERM) stays one for ANY later body of that type — but
    /// nothing vouches for `ty` being inhabited, so consistency is the caller's lookout, not the
    /// kernel's (`soundness-ledger.md`, I11). [`Globals::trust_report`] names every such entry.
    ///
    /// `ty` must be this session's own ([`Globals::add_definition`], "Handles").
    pub fn add_assumed_definition(
        &mut self,
        name: &str,
        level_params: &[&str],
        ty: TmId,
    ) -> Result<DefId, Error> {
        self.add_assumed_definition_with_cost(&mut TaskCost::default(), name, level_params, ty)
    }

    /// [`Globals::add_assumed_definition`], reporting what the type's check took into `cost`.
    pub fn add_assumed_definition_with_cost(
        &mut self,
        cost: &mut TaskCost,
        name: &str,
        level_params: &[&str],
        ty: TmId,
    ) -> Result<DefId, Error> {
        self.add_without_a_body(cost, name, level_params, Some(ty), DefBody::Assumed)
    }

    /// Admits a SEALED constant ([`DefBody::Sealed`]; `docs/kernel/sealed.md`).
    ///
    /// ```text
    /// name ∉ Globals    · ⊢ A [ψ ↦ u] pretype    ψ ::= Υ d | ⊤ | ψ ∧ ψ  (as written)
    /// ─────────────────────────────────────────────────────────────────────────
    /// Globals ↦ Globals, name {ᾱ} : A [ψ ↦ u]   (sealed)
    /// ```
    /// `InvalidSeal` unless `ty` is so written. Nothing unfolds the constant. A reference `name {ℓ̄}` is
    /// read as `out_s` of it, `ψ` and `u` taken from `ty`: it has the type `A`, is `u` where `ψ` is
    /// assumed, and is stuck elsewhere. It is not an assumption, so [`Globals::trust_report`] does
    /// not list it.
    ///
    /// `ty` must be this session's own ([`Globals::add_definition`], "Handles").
    pub fn add_sealed_definition(
        &mut self,
        cost: &mut TaskCost,
        name: &str,
        level_params: &[&str],
        ty: TmId,
    ) -> Result<DefId, Error> {
        self.add_without_a_body(cost, name, level_params, Some(ty), DefBody::Sealed)
    }

    /// Declares a PROPOSITION SYMBOL ([`DefBody::Symbol`]; `docs/kernel/sealed.md`, "The symbol").
    ///
    /// ```text
    /// name ∉ Globals    ψ ::= Υ d | ⊤ | ψ ∧ ψ  (as written), each d a symbol of Globals
    /// ─────────────────────────────────────────────────────────────────────────────
    /// Globals ↦ Globals, symbol name ≤ ψ          · ⊢ Υ name : 𝔽      Υ name ≤ ψ
    /// ```
    /// `InvalidSeal` unless `bound` is so written. It has no level parameters, no proof and no
    /// equation. It is not an assumption, so [`Globals::trust_report`] does not list it.
    ///
    /// `bound` must be this session's own ([`Globals::add_definition`], "Handles").
    pub fn add_symbol(
        &mut self,
        cost: &mut TaskCost,
        name: &str,
        bound: TmId,
    ) -> Result<DefId, Error> {
        self.add_without_a_body(cost, name, &[], None, DefBody::Symbol(bound))
    }

    /// [`Globals::add_assumed_definition_with_cost`], [`Globals::add_sealed_definition`] and
    /// [`Globals::add_symbol`].
    fn add_without_a_body(
        &mut self,
        cost: &mut TaskCost,
        name: &str,
        level_params: &[&str],
        ty: Option<TmId>,
        body: DefBody,
    ) -> Result<DefId, Error> {
        let door = "Globals::add_assumed_definition, add_sealed_definition or add_symbol";
        self.one_shot(cost, door, 0, |g| {
            let mut p = g.prepare_def(name, level_params, ty, body);
            p.owing = true;
            (p.id, PreparedItem::Def(p))
        })
    }

    /// Refuse a one-shot front door, or a door that binds a native extension, while a prepared item
    /// of any kind holds an id, or a call that panicked has kept one, or a load is being checked (one begun with an empty
    /// list holds no id). In every build, before the door reads or writes a term. So a one-shot door's item is the next in
    /// order, and the ids that it spends when it ends in an error ([`Globals::one_shot`]) are its own.
    /// Why the binding doors: their own docs. A
    /// panic, as the other contract violations at these doors are: a bug in the caller, not a
    /// property of the input. `id`: the kind ([`Tables::ids`]) of the id that a one-shot door's candidate was to get; `None` for a door
    /// with no candidate (the binding doors, the groups' two calls). The refused call takes that id all the same, unless the ids
    /// have ended, and leaves it to nobody ([`Globals::next_data_id`]).
    fn refuse_while_prepared(&mut self, door: &str, id: Option<usize>) {
        self.close_a_leaked_region();
        let outstanding = self.prepared != self.settled;
        if let Some(kind) = id.filter(|_| outstanding || self.load_in_flight()) {
            self.prepared += u64::from(self.draw(kind).is_some());
        }
        assert!(
            !outstanding,
            "{door}: called while a prepared item is outstanding (a `prepare_…` whose item was not \
             admitted; a refused one keeps its id, and so does a `prepare_…` that panicked, and an \
             `add_…` call that was refused with these words, this one included if it is one) — what \
             you hold was prepared against the session as it stood, and this call would change that; \
             submit what you hold if you want it, then call `abandon_prepared` and drop the rest \
             (nothing else frees an id that was refused or that a panic has kept)"
        );
        assert!(
            !self.load_in_flight(),
            "{door}: called while a load of this session is being checked — nothing can be \
             installed until it ends; call `finish_checking` first (or, if you drop the load, \
             `abandon_prepared`)"
        );
    }

    /// A one-shot door: refused while anything is outstanding; then the item is prepared (`prepare`, which takes an id of
    /// the kind `kind`), its names are found free, and it is checked and installed.
    ///
    /// On rejection, or a panic out of the preparation or the check, which is raised again afterward, the candidate's id is spent. The door
    /// handed the id to nobody, but a caller can foretell it ([`Globals::next_data_id`]), and a term written on it must not come to
    /// name the next item. (A preparation takes its id before it reads or writes a term, unless the ids have ended: then no item
    /// will ever get it.) What the door wrote in the arena stays, as dead nodes that no item names.
    fn one_shot<Id>(
        &mut self,
        cost: &mut TaskCost,
        door: &str,
        kind: usize,
        prepare: impl FnOnce(&mut Globals) -> (Id, PreparedItem),
    ) -> Result<Id, Error> {
        *cost = TaskCost::default();
        self.refuse_while_prepared(door, Some(kind));
        let verdict = catch_unwind(AssertUnwindSafe(|| {
            let (id, p) = prepare(self);
            let (item, view) = (p.item(), self.view().within(p.header().bound));
            p.names_free(&self.own, None, view.items)?;
            p.check_into(view, self.task_limits, NOBODY, cost)?;
            self.install(item, false).and(Ok(id))
        }));
        if !matches!(verdict, Ok(Ok(_))) {
            self.abandon_prepared();
        }
        verdict.unwrap_or_else(|panic| resume_unwind(panic))
    }

    /// For [`crate::prelude::install`]: a definition that goes with the build, and that tests check.
    pub(crate) fn add_built_in(
        &mut self,
        name: &str,
        levels: &[&str],
        ty: TmId,
        body: TmId,
    ) -> DefId {
        let p = self.prepare_definition(name, levels, ty, body);
        let id = p.id;
        (self.own.tables.defs).set(id.0, p.finish(Trace::default()), NOBODY);
        self.install(ItemRef::Def(id), false).expect("a new name");
        id
    }

    /// The first half of [`Globals::add_definition`], for a driver that builds a whole file before
    /// checking any of it (`docs/parallelism.md`, stage two, Phase A): close the candidate's terms
    /// off as its block, final from here on, and fix its [`DefId`], the next in file order. Nothing is
    /// checked and nothing published; `name` is not yet taken.
    ///
    /// `ty` and `body` must be this session's own ([`Globals::add_definition`], "Handles").
    pub fn prepare_definition(
        &mut self,
        name: &str,
        level_params: &[&str],
        ty: TmId,
        body: TmId,
    ) -> PreparedDef {
        self.prepare_def(name, level_params, Some(ty), DefBody::Checked(body))
    }

    /// The first half of [`Globals::add_assumed_definition`], as [`Globals::prepare_definition`] is
    /// of [`Globals::add_definition`]: `name {ᾱ} : ty` with NO body, its block the type alone.
    /// Every door that takes a prepared definition takes it, and each installs an assumption. A
    /// check establishes that `ty` is a type or pretype, and there is no body to check
    /// ([`Admission::Assumed`]). An admission on trust does not check the type either
    /// ([`Admission::Trusted`]). Either way the definition is a rigid head wherever it is met, and
    /// [`Globals::trust_report`] lists it under `assumed`, as it lists what
    /// `add_assumed_definition` installs; one admitted on trust is under `on_trust` too.
    ///
    /// `ty` must be this session's own ([`Globals::add_definition`], "Handles").
    pub fn prepare_assumed_definition(
        &mut self,
        name: &str,
        level_params: &[&str],
        ty: TmId,
    ) -> PreparedDef {
        self.prepare_def(name, level_params, Some(ty), DefBody::Assumed)
    }

    /// The first half of [`Globals::add_sealed_definition`], as [`Globals::prepare_definition`] is of
    /// [`Globals::add_definition`]. Every door that takes a prepared definition takes it. An admission
    /// on trust holds the type to the scope pass and to the shape, and does not type it
    /// ([`Admission::Trusted`]).
    ///
    /// `ty` must be this session's own ([`Globals::add_definition`], "Handles").
    pub fn prepare_sealed_definition(
        &mut self,
        name: &str,
        level_params: &[&str],
        ty: TmId,
    ) -> PreparedDef {
        self.prepare_def(name, level_params, Some(ty), DefBody::Sealed)
    }

    /// The first half of [`Globals::add_symbol`], as [`Globals::prepare_definition`] is of
    /// [`Globals::add_definition`]. Every door that takes a prepared definition takes it. An admission
    /// on trust holds the bound to the scope pass and to the shape, which is all that a check does.
    ///
    /// `bound` must be this session's own ([`Globals::add_definition`], "Handles").
    pub fn prepare_symbol(&mut self, name: &str, bound: TmId) -> PreparedDef {
        self.prepare_def(name, &[], None, DefBody::Symbol(bound))
    }

    /// A call that takes `&mut self` holds the session exclusively, so no guard of the arena's scratch
    /// region can be alive when one is entered: a region found OPEN belongs to a guard that was leaked
    /// (`std::mem::forget`, which is safe Rust). It is dropped here, as the guard's own end would have
    /// dropped it, so that a leak costs the caller its scratch handles and not the session.
    fn close_a_leaked_region(&mut self) {
        self.terms.close_region();
    }

    /// The next id of the kind `k`, unless they have ended: first the one that was set aside.
    fn draw(&self, k: usize) -> Option<u32> {
        let mut chosen = self.chosen.get();
        let set_aside = if k == 1 {
            self.foretold.take()
        } else {
            chosen[k].take()
        };
        self.chosen.set(chosen);
        set_aside.or_else(|| self.fresh(k))
    }

    /// An id of the kind `k` that nobody has had ([`Tables::ids`]).
    fn fresh(&self, k: usize) -> Option<u32> {
        let after =
            |id: u32| crate::store::table::id_of(id as usize + 1).filter(|id| *id <= IDS_END);
        let (ids, order) = (&self.own.tables.ids[k], Ordering::Relaxed);
        ids.try_update(order, order, after).ok()
    }

    fn ids_have_ended(&self, k: usize) -> ! {
        crate::store::table::next_id(self.own.tables.ids[k].load(Ordering::Relaxed) as usize + 1);
        crate::store::table::out_of_ids(IDS_END)
    }

    /// A new id of the kind `k` (0 definition, 1 data, 2 record) for an item to come ([`Globals::next_is`]). No other item gets it, whatever comes of it.
    /// Where the ids have ended it unwinds with that limit.
    pub fn reserve(&self, k: usize) -> u32 {
        let id = self.fresh(k).unwrap_or_else(|| self.ids_have_ended(k));
        self.reserved.borrow_mut()[k].push(id);
        id
    }

    /// Puts a judgment that is written as a part to the kernel behind, and gives the reads of a yes, or as the inner `Err` those on which it rests that the sides differ. It is no [`Judged`]: it does not say of what it is a yes, or
    /// whether it rests on a promise.
    pub fn judge_written(
        &self,
        cost: &mut TaskCost,
        part: &[u8],
    ) -> Result<Result<Trace, Trace>, Error> {
        assert!(!self.own.tables.named.is_poisoned(), "{POISONED}");
        behind(self.view(), self.task_limits, cost, Asked::Written(part))
    }

    /// The next item of the kind `k` gets `id`. It has to go in by a one-shot door: [`Globals::begin_checking`] refuses an item that it or an earlier one could name.
    ///
    /// # Panics
    /// Unless this handle's [`Globals::reserve`] gave `id` and no call has taken it since.
    pub fn next_is(&self, k: usize, id: u32) {
        let reserved = &mut self.reserved.borrow_mut()[k];
        let at = reserved.iter().rposition(|it| *it == id);
        reserved.remove(
            at.expect("Globals::next_is: this handle has not reserved this id, or has used it"),
        );
        if k == 1 {
            return self.foretold.set(Some(id));
        }
        let mut chosen = self.chosen.get();
        chosen[k] = Some(id);
        self.chosen.set(chosen);
    }

    /// The serial of the item being prepared (one more than the last), what was issued before it, and its id, of the kind `k`. They are taken before anything
    /// reads or writes a term: a panic after this leaves the id to nobody ([`Globals::next_data_id`]).
    fn next_item(&mut self, k: usize) -> (u64, Bound, u32) {
        self.close_a_leaked_region();
        let bound = self.prepared_bound();
        let id = self.draw(k).unwrap_or_else(|| self.ids_have_ended(k));
        self.prepared += 1;
        (self.prepared, bound, id)
    }

    /// `name {ᾱ} : ty` with its body withheld ([`DefBody::Withheld`]). Only [`Worker::admit_trusted`] admits it. `rests_on`: the definitions with no
    /// body to which the body leads, by the caller's word. Until the body comes they count among what the definition mentions.
    ///
    /// # Panics
    /// If one of `rests_on` was not prepared before.
    pub fn prepare_withheld_definition(
        &mut self,
        name: &str,
        level_params: &[&str],
        ty: TmId,
        rests_on: &[DefId],
    ) -> PreparedDef {
        let earlier = rests_on.iter().all(|d| d.0 < self.prepared_bound().defs);
        assert!(earlier, "`{name}` is said to rest on what is not there");
        let mut p = self.prepare_def(name, level_params, Some(ty), DefBody::Withheld);
        (p.header.mentions).extend(rests_on.iter().map(|d| ItemRef::Def(*d)));
        p.header.mentions.sort_unstable();
        p.header.mentions.dedup();
        p
    }

    /// Gives the withheld definition `d` its body, on trust: the scope pass of [`Worker::admit_trusted`], and no check against the type. The body names items
    /// that came in after `d`, so it is refused if what it mentions leads back to `d`.
    ///
    /// # Panics
    /// If `d` is not held or not withheld, another hand gives its body meanwhile, a group is open, a promise is taken up, or something is prepared and not admitted.
    /// After a second gift, or if `d` rests on an id that was spent, the session admits nothing more.
    pub fn give_body(&mut self, _: TrustedAdmission, d: DefId, body: TmId) -> Result<(), Error> {
        self.refuse_while_prepared("Globals::give_body", None);
        self.refuse_under_a_promise("Globals::give_body");
        self.refuse_apart("Globals::give_body");
        let def = held(self.defs(), d.0);
        let (name, ty, levels) = (def.name.clone(), def.ty, def.level_params);
        let withheld = def.body == DefBody::Withheld && !owes(def);
        assert!(withheld, "`{name}` is not withheld");
        assert!(
            self.groups.is_empty(),
            "Globals::give_body: a group is open"
        );
        let block = self.terms.close_block(&[body]);
        let closed = Vars { all: 0, dims: 0 };
        (self.in_small_task(for_a_walk(self.task_limits), |ev, st| {
            st.met.begin(block);
            crate::scope::scope_ok_at(ev, st, body, Place::Term, closed, levels)
        }))
        .unwrap_or_else(Err)
        .map_err(|e| in_def(&name, "body", e))?;
        let mentions = mentions_in(
            &self.terms,
            &self.own.tables.natives,
            block.start,
            &[ty, body],
            None,
        );
        // (two bodies that are given at once could close a circle that neither walk sees)
        let mut alone = self.own.tables.naming(0, true);
        let closed = alone.1.2.as_mut().expect("it gives");
        // (each: an item, those of its mentions that are left, and whether it may yet be closed)
        let (mut todo, mut met) = (vec![(None, &mentions[..], false)], BTreeSet::new());
        while let Some((of, left, may)) = todo.last_mut() {
            let Some((&item, rest)) = left.split_first() else {
                let shut = of.filter(|_| *may);
                todo.pop();
                match (shut, todo.last_mut()) {
                    (Some(it), _) => _ = closed.insert(it),
                    (None, Some(above)) => above.2 = false,
                    (None, None) => {}
                }
                continue;
            };
            *left = rest;
            if item == ItemRef::Def(d) {
                let why = Error::new(
                    ErrorKind::UnknownDefinition,
                    "it leads back to the definition",
                );
                return Err(in_def(&name, "body", why));
            }
            if closed.contains(&item) {
                continue;
            }
            if !met.insert(item) {
                *may = false;
                continue;
            }
            todo.push(match item {
                ItemRef::Def(it) => {
                    let def = held(self.defs(), it.0);
                    (Some(item), &def.mentions, def.body != DefBody::Withheld)
                }
                _ => (Some(item), self.mentions_of(item), true),
            });
        }
        self.terms.settle();
        let row = self.own.tables.defs.get(d.0).expect("held");
        let def = Def {
            name,
            level_names: row.item.level_names.clone(),
            body: DefBody::Checked(body),
            block,
            trace: Trace::default(),
            mentions,
            ..row.item
        };
        row.give(def);
        drop(alone);
        let over = self.view().showing(self.task_limits.stack);
        (self.own.tables.behind.iter()).for_each(|it| it.given(over, d));
        Ok(())
    }

    /// [`Globals::prepare_definition`] for a definition with or WITHOUT a body (the block then
    /// holds the type alone and the mentions are the type's). With no `ty`, the type is a symbol's sort `𝔽`.
    fn prepare_def(
        &mut self,
        name: &str,
        level_params: &[&str],
        ty: Option<TmId>,
        body: DefBody,
    ) -> PreparedDef {
        let place = self.next_item(0);
        self.prepare_def_at(place, name, level_params, ty, body)
    }

    fn prepare_def_at(
        &self,
        (serial, bound, id): (u64, Bound, u32),
        name: &str,
        level_params: &[&str],
        ty: Option<TmId>,
        body: DefBody,
    ) -> PreparedDef {
        let level_names: Arc<[Arc<str>]> = match level_params {
            [] => Arc::default(),
            _ => {
                let mut last = self.named_last.borrow_mut();
                if !(last.iter().map(|it| &**it)).eq(level_params.iter().copied()) {
                    *last = level_params.iter().map(|&s| Arc::from(s)).collect();
                }
                Arc::clone(&last)
            }
        };
        let ty = ty.unwrap_or_else(|| self.terms.add(crate::syntax::Tm::CofType));
        let roots: Vec<TmId> = std::iter::once(ty).chain(body.held()).collect();
        let block = self.terms.close_block(&roots);
        PreparedDef {
            header: self.header(serial, bound, block, &roots, None),
            id: DefId(id),
            owing: false,
            name: name.into(),
            level_names,
            ty,
            body,
            block,
            unfold_rank: self.unfold_rank,
            home: self.home,
        }
    }

    /// The header of an item whose block has been closed and whose terms are reached from `roots`. `own` is left out of its mentions.
    fn header(
        &self,
        serial: u64,
        bound: Bound,
        block: Block,
        roots: &[TmId],
        own: Option<ItemRef>,
    ) -> Header {
        let natives = &self.own.tables.natives;
        Header {
            session: self.token.clone(),
            serial,
            bound,
            mentions: mentions_in(&self.terms, natives, block.start, roots, own),
        }
    }

    /// The definitions prepared from now on get `rank` for their [`Def::unfold_rank`]; until the first call they get 0. A
    /// front end that gives every module a number that does not depend on what else the session holds, nor on the order
    /// in which that came in, makes what a comparison costs independent of both.
    pub fn set_unfold_rank(&mut self, rank: u128) {
        self.unfold_rank = rank;
    }

    /// The names of the items prepared from now on begin with `prefix`, their module's name and a dot. Each keeps its length, for whoever must tell `x.y` of `m` from `y` of `m.x`; no
    /// check reads it. It gives the length that held until now.
    pub fn set_home(&mut self, prefix: usize) -> usize {
        std::mem::replace(&mut self.home, prefix as u32) as usize
    }

    /// The rank that the definitions prepared from now on get.
    pub fn unfold_rank(&self) -> u128 {
        self.unfold_rank
    }

    /// Everything prepared or published so far: the bound of the item prepared next.
    fn prepared_bound(&self) -> Bound {
        Bound {
            defs: self.own.tables.ids[0].load(Ordering::Relaxed),
            datas: (self.foretold.get()).unwrap_or(self.own.tables.ids[1].load(Ordering::Relaxed)),
            records: self.own.tables.ids[2].load(Ordering::Relaxed),
        }
    }

    /// Whether a load that this handle began is being checked (its [`Checking`] is alive): then
    /// [`Globals::abandon_prepared`], the one-shot doors and the doors that bind a native extension
    /// refuse.
    pub fn load_in_flight(&self) -> bool {
        Arc::strong_count(&self.own) != 1
    }

    /// Forget every prepared item that was never submitted (a driver stopped at an error). Their ids
    /// are spent: the tables' lengths count them, and no later
    /// item is named by a term that was built for one of these. Their blocks stay in the arena as
    /// dead nodes.
    ///
    /// # Panics
    /// If a load of this session is being checked (its items hold the ids this would hand out
    /// again, and its end would install them all the same): finish it first.
    pub fn abandon_prepared(&mut self) {
        self.close_a_leaked_region();
        assert!(
            !self.load_in_flight(),
            "abandon_prepared: a load of this session is being checked — its items hold the ids \
             this would spend; call `finish_checking` first (it installs what was admitted and \
             spends the rest)"
        );
        let issued = self.prepared_bound();
        self.own.tables.defs.reach(issued.defs);
        self.own.tables.datas.reach(issued.datas);
        self.own.tables.records.reach(issued.records);
        (self.abandoned, self.settled) = (self.prepared, self.prepared);
    }

    /// Open a group: what is admitted from here to the [`Globals::end_group`] that closes it goes in
    /// whole or not at all. Inside it every door works as outside, and what it admits is in view
    /// at once, for the checks of the group's later items and for every query. A group may be
    /// opened inside a group.
    ///
    /// # Panics
    /// If a prepared item is outstanding or a load is being checked.
    pub fn begin_group(&mut self) {
        self.refuse_while_prepared("Globals::begin_group", None);
        self.groups.push(self.own.order.len());
    }

    /// Close the group that was opened last. With `keep`, what it admitted stands as if that group had
    /// not been opened: for good (on a [`Globals::hand_apart`], for that hand), or, inside another group, until that one is closed. Without, all
    /// of it is WITHDRAWN: nobody sees its rows, its names are free again, and its ids are spent,
    /// so a term that names one of them is refused as one that names an id never issued. What
    /// is left is what the session held when the group was opened, which was checked without
    /// it: an item mentions only items admitted before it (`soundness-ledger.md`, I1).
    /// It says whether the group was kept. The outermost one is withdrawn in spite of `keep` if another hand has taken one of its names.
    ///
    /// # Panics
    /// If no group is open, a prepared item is outstanding, a load is being checked, or what owes its body would settle.
    pub fn end_group(&mut self, keep: bool) -> bool {
        self.refuse_while_prepared("Globals::end_group", None);
        let since = (self.groups.pop()).expect("Globals::end_group: no group is open");
        if keep {
            return self.show_what_stands().is_ok();
        }
        self.own_mut().withdraw_from(since);
        false
    }

    /// What this hand holds settles, unless a group is open or a promise is taken up.
    fn show_what_stands(&mut self) -> Result<(), Error> {
        if self.publishes_at_once() && self.own.apart {
            self.own_mut().order.clear();
        } else if self.publishes_at_once() {
            let mut own = self.take_own();
            assert!(
                !own.order.iter().any(|it| own.tables.owed(it)),
                "Globals::end_group: the group holds a definition that owes its body; close it with `promise`"
            );
            own.publish(SETTLED, &[])?;
            own.order.clear();
        }
        Ok(())
    }

    fn take_own(&mut self) -> Held {
        let nothing = Held::nothing(&self.own.tables);
        std::mem::replace(self.own_mut(), nothing)
    }

    fn own_mut(&mut self) -> &mut Held {
        Arc::get_mut(&mut self.own).expect(
            "nothing can be installed while a load of this session is being checked (a Checking of \
             it is alive): finish it first, with Globals::finish_checking",
        )
    }

    /// A second hand on this session, for another thread: it sees what is published, and has every door. What wants the session alone (binding a native
    /// extension) is refused while it lives.
    pub fn hand(&mut self) -> Globals {
        self.refuse_while_prepared("Globals::hand", None);
        Globals {
            token: SessionToken::new(),
            terms: self.terms.hand(),
            own: Arc::new(Held::nothing(&self.own.tables)),
            is_a_hand: true,
            promise: None,
            foretold: Cell::new(None),
            reserved: Default::default(),
            chosen: Cell::default(),
            named_last: Default::default(),
            prepared: 0,
            abandoned: 0,
            settled: 0,
            groups: Vec::new(),
            ..*self
        }
    }

    /// A hand whose items never settle: it alone sees them and knows their names. If another hand takes such a name later, this one goes on finding its own item.
    /// What would settle on another hand leaves [`Globals::tail`] all the same. It makes no promise, takes none up, gives no body and binds no native extension.
    pub fn hand_apart(&mut self) -> Globals {
        let mut hand = self.hand();
        hand.own_mut().apart = true;
        hand
    }

    /// In a group that [`Globals::promise`] closes: `name {ᾱ} : ty`, its type checked and its body owing ([`DefBody::Withheld`]). What asks for the body stops, with no answer.
    pub fn add_owing(
        &mut self,
        cost: &mut TaskCost,
        name: &str,
        level_params: &[&str],
        ty: TmId,
    ) -> Result<DefId, Error> {
        self.refuse_under_a_promise("Globals::add_owing");
        self.refuse_apart("Globals::add_owing");
        let open = !self.groups.is_empty();
        assert!(open, "Globals::add_owing: call `begin_group` first");
        self.add_without_a_body(cost, name, level_params, Some(ty), DefBody::Withheld)
    }

    /// Closes the one open group, of definitions alone, and publishes them as PROVISIONAL: only a hand that has taken a promise up sees them, until they are installed.
    /// Refused, and the group withdrawn, if another hand has taken one of its names.
    pub fn promise(&mut self) -> Result<Promise, Error> {
        self.refuse_while_prepared("Globals::promise", None);
        self.refuse_under_a_promise("Globals::promise");
        self.refuse_apart("Globals::promise");
        let defs = (self.own.order.iter()).all(|it| matches!(it, ItemRef::Def(_)));
        assert!(
            defs && self.groups.len() == 1,
            "Globals::promise: it closes the one open group, which holds definitions alone"
        );
        self.groups.clear();
        let mut own = self.take_own();
        own.publish(PROMISED, &[])?;
        Ok(Promise(own))
    }

    /// This hand takes `promise` up, and publishes nothing until it is [`Globals::done`].
    pub fn begin(&mut self, promise: Promise) {
        self.refuse_while_prepared("Globals::begin", None);
        self.refuse_under_a_promise("Globals::begin");
        self.refuse_in_a_group("Globals::begin");
        assert!(
            self.is_a_hand && Arc::ptr_eq(&promise.0.tables, &self.own.tables),
            "Globals::begin: only a `hand` of the session that made a promise takes it up"
        );
        self.promise = Some(promise);
    }

    /// Of this hand's promise: the first definition that still owes its body, and all after it.
    fn owing(&self) -> &[ItemRef] {
        let all = self.promise.as_ref().map_or(&[][..], |it| &it.0.order);
        let mut owed = (0..all.len()).filter(|&k| self.own.tables.owed(&all[k]));
        &all[owed.nth(self.own.kept.len()).unwrap_or(all.len())..]
    }

    /// [`Globals::add_definition`], or with no body [`Globals::add_assumed_definition`], in the place of the first definition that owes its body. `ty` must be the promised type as it was
    /// written, but for the names of variables, since the kernel and all who have used the promise go by that. Neither it nor `body`, nor anything that this hand has admitted so far, can name that definition or a later one of the promise.
    pub fn keep(
        &mut self,
        cost: &mut TaskCost,
        ty: TmId,
        body: Option<TmId>,
    ) -> Result<DefId, Error> {
        self.refuse_while_prepared("Globals::keep", None);
        let Some(&ItemRef::Def(id)) = self.owing().first() else {
            panic!("Globals::keep: nothing is owing");
        };
        let promised = held(self.defs(), id.0);
        let (name, a) = (&promised.name, promised.ty);
        let levels: Vec<&str> = promised.level_names.iter().map(|l| &**l).collect();
        if !self.terms.alike(a, ty) {
            let why = Error::new(ErrorKind::TypeMismatch, "it is not the promised one");
            return Err(in_def(name, "type", why));
        }
        let place = (0, self.items().bound(), id.0);
        let body = body.map_or(DefBody::Assumed, DefBody::Checked);
        let mut p = self.prepare_def_at(place, name, &levels, Some(ty), body);
        (p.unfold_rank, p.home) = (promised.unfold_rank, promised.home);
        let view = self.view().within(p.header.bound);
        let def = p.admitted(view, self.task_limits, cost, true)?;
        let hidden = |it: ItemRef| self.owing().contains(&it);
        let mut named =
            (def.mentions.iter().copied()).chain(def.trace.reads.iter().map(|r| r.item()));
        assert!(
            !named.any(hidden),
            "Globals::keep: a body names what is hidden"
        );
        let own = self.own_mut();
        own.order.push(ItemRef::Def(id));
        own.kept.push((id.0, def));
        let (kept, bodies) = (
            own.kept.len(),
            &mut self.promise.as_mut().expect("owing").0.bodies,
        );
        *bodies = (bodies.0.max(kept), bodies.1 || kept <= bodies.0);
        self.debug_check_mentions(ItemRef::Def(id));
        Ok(id)
    }

    /// This hand lays its promise down. If a body is still owing, the promise comes back, and what the hand has admitted for it is withdrawn.
    pub fn done(&mut self) -> Result<Kept, Promise> {
        self.refuse_while_prepared("Globals::done", None);
        self.refuse_in_a_group("Globals::done");
        let (kept, made) = (self.owing().is_empty(), self.take_own());
        let promise = (self.promise.take()).expect("Globals::done: nothing is begun");
        if kept {
            Ok(Kept(promise, made))
        } else {
            Err(promise)
        }
    }

    fn sees(&self) -> Sees {
        let (own, nodes) = (self.own.mark, u32::MAX);
        let also = self.promise.as_ref().map_or(own, |_| PROMISED);
        Sees { own, also, nodes }
    }

    /// Whether no group is open and no promise taken up.
    pub fn publishes_at_once(&self) -> bool {
        self.groups.is_empty() && self.promise.is_none()
    }

    /// What this hand has admitted and not yet published, in order.
    pub fn tail(&self) -> &[ItemRef] {
        &self.own.order
    }

    fn refuse_apart(&self, door: &str) {
        assert!(
            !self.own.apart,
            "{door}: called on a hand from `hand_apart`"
        );
    }

    fn refuse_under_a_promise(&self, door: &str) {
        assert!(
            self.promise.is_none(),
            "{door}: called on a hand that has taken a promise up; call `done` first"
        );
    }

    /// A native extension is bound for good, so not to what may yet be withdrawn, or never settles.
    fn refuse_in_a_group(&self, door: &str) {
        self.refuse_apart(door);
        assert!(
            self.groups.is_empty(),
            "{door}: called inside an open group; call `end_group` first"
        );
    }

    /// Close off whatever a driver left half-built in the arena's open segment (a text loader
    /// that stopped inside an item and will not reach [`Globals::begin_checking`], which does the
    /// same): the nodes become dead scratch and the next builder starts from a clean tail. A
    /// no-op when nothing is open.
    pub fn discard_open_terms(&mut self) {
        self.close_a_leaked_region();
        self.terms.close_block(&[]);
    }

    /// Begin Phase B of a two-phase load (`docs/parallelism.md`, stage two) for `items`, the
    /// prepared items in file order: close whatever is left open in the arena and PUBLISH it
    /// (every checking task reads the shared arena through a snapshot taken after this), and
    /// make the board under whose mark the checked items are written. Check them with [`Checking::worker`].
    ///
    /// # Panics
    /// If a load of this session is already being checked; if an item of `items` was prepared by
    /// another session, before ids were last spent, or under an id that lies within its own bound or an earlier item's ([`Globals::next_is`]); or if `items` is not a run of prepared items in the order the
    /// `prepare_…` calls made them, each once, starting after the session's installed items
    /// (`finish_checking` installs by position in this list, and an item's names and check are
    /// judged against what was before it when it was prepared). Nothing has been written when
    /// any of these fires.
    pub fn begin_checking(&mut self, items: &[&PreparedItem]) -> Checking {
        self.refuse_under_a_promise("Globals::begin_checking");
        self.close_a_leaked_region();
        assert!(
            !self.load_in_flight(),
            "begin_checking: a load of this session is already being checked (finish it first)"
        );
        // an item's terms are indices into the arena of the session that prepared it: here they would name whatever this one holds there
        for p in items {
            assert!(
                p.header().session.id() == self.session(),
                "Globals::begin_checking: the prepared item `{}` was prepared by ANOTHER SESSION (another `Globals`) — a prepared item's terms \
                 are indices into the arena of the session that prepared it and mean nothing in this \
                 one; submit it to the session whose `prepare_…` made it",
                p.names().first().copied().unwrap_or("?")
            );
        }
        let base = self.items().bound();
        // the list is the items in the order they were prepared, each once, starting after the
        // session's installed items: each item's BOUND (what was before it when it was prepared,
        // which its names and its check are judged against) is what the list puts before it.
        // `finish_checking` installs by position in this list.
        let (mut before, mut seen) = (base, Bound::default());
        for (p, serial) in items.iter().zip(self.settled + 1..) {
            assert!(
                p.header().serial > self.abandoned,
                "Globals::begin_checking: the prepared item `{}` was prepared before its id was \
                 spent (by `abandon_prepared` or by the end of a load) — drop it and prepare it \
                 again",
                p.names().first().copied().unwrap_or("?")
            );
            if p.header().serial != serial {
                listed_out_of_place(p, before);
            }
            let its = p.header().bound;
            seen = Bound {
                defs: seen.defs.max(its.defs),
                datas: seen.datas.max(its.datas),
                records: seen.records.max(its.records),
            };
            assert!(
                !seen.includes(p.item()),
                "Globals::begin_checking: the prepared item `{}` has an id that was reserved, so it or an earlier item of the list could name it — admit it by a one-shot door",
                p.names().first().copied().unwrap_or("?")
            );
            match p.item() {
                ItemRef::Def(_) => before.defs += 1,
                ItemRef::Data(_) => before.datas += 1,
                ItemRef::Record(_) => before.records += 1,
            }
        }
        let layout: Vec<crate::published::DeclaredNames<'_>> = items
            .iter()
            .map(|p| (p.item(), p.names(), p.con_names()))
            .collect();
        let mut expected: Vec<_> = items
            .iter()
            .map(|p| (p.item(), p.header().serial))
            .collect();
        expected.sort_unstable();
        let board = Board::new(&layout, self.own.tables.new_mark(), expected);
        // (every refusal of this door lies above this line: nothing has been written yet)
        // a candidate's terms left unprepared (the driver stopped at it): closed off, so that what is published ends at a block boundary
        self.discard_open_terms();
        // everything prepared is published, so the checking tasks' snapshots see it. The driver KEEPS its writers: checking
        // tasks publish nothing, so it may build the next item meanwhile (unpublished, invisible
        // to them).
        self.terms.settle();
        Checking {
            own: Arc::clone(&self.own),
            shared: Arc::clone(self.terms.shared()),
            board,
            token: self.token.clone(),
            limits: self.task_limits,
        }
    }

    /// End Phase B: INSTALL the board's items into
    /// the session's tables in file order, up to the first one that was not admitted — exactly
    /// the table a sequential load stopping at its first error leaves — or, but on a [`Globals::hand_apart`], whose name another hand has taken since. Returns how many were
    /// installed; every other prepared id is spent ([`Globals::abandon_prepared`]).
    ///
    /// Whatever the session built in its own arena while the load ran is KEPT, every handle
    /// valid, and a candidate begun there is still open: a driver may build the next item's terms
    /// while this load's are being checked (unpublished — the checking tasks never see them) and
    /// prepare it after this returns. (No [`Worker`] is left by then: each borrows
    /// the `Checking` that this call consumes.)
    ///
    /// # Panics
    /// If `checking` was begun on another session.
    pub fn finish_checking(&mut self, checking: Checking) -> usize {
        assert!(
            Arc::ptr_eq(&checking.own, &self.own),
            "finish_checking: this Checking was begun on another session"
        );
        let Checking { own, board, .. } = checking;
        drop(own); // the load is over: installing below, and abandon_prepared, ask that
        let checked = |t: &Tables, it| {
            (t.mark(it)).is_some_and(|it| it.load(Ordering::Acquire) == board.mark)
        };
        let installed = (board.order().iter())
            .take_while(|&&it| checked(&self.own.tables, it) && self.install(it, true).is_ok())
            .count();
        self.abandon_prepared();
        installed
    }

    /// The id, set aside from now on, that this handle's next prepared data declaration will get — what a front end building that
    /// declaration's own boundary terms (which apply its earlier constructors) must bake in. If a
    /// one-shot call refuses that declaration the id is spent, and terms written on it name nothing
    /// from then on. A call that panics leaves the id to nobody too: a `prepare_…` takes its id before it reads or
    /// writes a term, and a one-shot call that is refused at its entry takes the id that its candidate was to get. Such an id is
    /// outstanding with no item: the one-shot calls, the groups' two calls and the binding calls refuse in words, and what is
    /// prepared after it is refused where it is submitted, until [`Globals::abandon_prepared`] or the end of a load spends it.
    /// (Only where the ids of a kind have ended does a call take none: then no later item gets one either.)
    pub fn next_data_id(&self) -> DataId {
        let id = self.draw(1);
        self.foretold.set(id);
        DataId(id.unwrap_or(IDS_END))
    }

    /// The second front door: derive the formation types, constructor telescopes and eliminators of a data
    /// signature (`docs/kernel/eliminators.md`), put the signature to the kernel behind the session (R1–R6 of
    /// `docs/kernel/signatures.md`) and, only if it says yes, publish the declaration atomically — sorts,
    /// constructors and eliminators together, or nothing (`soundness-ledger.md` I4: no context ever holds
    /// a half-declared sort). That what is installed says what `sig` says is trusted of `data::derive`.
    ///
    /// Every handle in `sig` must be this session's own ([`Globals::add_definition`], "Handles").
    pub fn add_data(&mut self, sig: &DataSig) -> Result<DataId, Error> {
        self.add_data_with_cost(&mut TaskCost::default(), sig)
    }

    /// [`Globals::add_data`], reporting what the check's task took into `cost`.
    pub fn add_data_with_cost(
        &mut self,
        cost: &mut TaskCost,
        sig: &DataSig,
    ) -> Result<DataId, Error> {
        self.one_shot(cost, "Globals::add_data", 1, |g| {
            let p = g.prepare_data(sig.clone());
            (p.id, PreparedItem::Data(p))
        })
    }

    /// The first half of [`Globals::add_data`] (Phase A, see [`Globals::prepare_definition`]):
    /// fix the declaration's [`DataId`] — the one [`Globals::next_data_id`] announced, which the
    /// signature's own boundary terms already use — and, if the signature has the SHAPE derivation
    /// needs ([`crate::data::check_shape`]: pure syntax, nothing is typed or evaluated), derive
    /// its sorts, constructors and eliminators and close everything off as the declaration's
    /// block. A signature without that shape is closed off as it is and derives nothing; it is not an
    /// error here — the signature check reports it, in its own words and order, when the prepared
    /// declaration is submitted. Likewise one whose boundaries are too large or too deeply nested
    /// to read or derive from within this session's step limit and stack ([`Globals::limits`]), or
    /// whose derived terms pass the step limit: submitting it is refused as a resource limit.
    ///
    /// Call it on the thread whose stack budget the session carries (`Limits::with_stack`), like
    /// every front door. On another thread it panics if the session has a stack budget.
    ///
    /// Every handle in `sig` must be this session's own ([`Globals::add_definition`], "Handles").
    pub fn prepare_data(&mut self, sig: DataSig) -> PreparedData {
        self.refuse_under_a_promise("Globals::prepare_data");
        let (serial, bound, id) = self.next_item(1);
        let (bound, id) = (Bound { datas: id, ..bound }, DataId(id));
        // the shape check and the derivation read the caller's own terms before any block is closed over
        // them, and the signature check reads them again: so first refuse any that names a term not older than itself
        (self.terms).for_each_reachable(&crate::data::sig_roots(&sig), |_, _| {});
        // check_shape and derive read the faces by recursion, probing the stack of the thread this
        // session runs on
        let limits = self.task_limits;
        limits.stack.check_thread();
        // (what a derivation that runs out of budget has built stays in the block, dead: about a gigabyte at the default limit)
        let derived = crate::data::check_shape(&self.terms, id, &sig, &limits).and_then(|()| {
            let _turn = self.terms.one_turn();
            crate::data::derive(&self.terms, id, &sig, &limits).map_err(NotDerived::Limit)
        });
        let roots = match &derived {
            Ok(decl) => crate::data::decl_roots(&self.terms, decl),
            Err(_) => crate::data::sig_roots(&sig),
        };
        let (block, home) = (self.terms.close_block(&roots), self.home);
        PreparedData {
            header: self.header(serial, bound, block, &roots, Some(ItemRef::Data(id))),
            id,
            sig,
            derived: derived.map(|decl| DataDecl {
                block,
                home,
                ..decl
            }),
        }
    }

    /// The third front door: put a record signature to the kernel behind the session (`docs/kernel/signatures.md`, "record
    /// declarations as negative signatures") — parameters, one universe, its fields (possibly none:
    /// a zero-field record is a unit type with η), each field an ambient type over the parameters and the earlier fields (so never recursive) —
    /// and publish the nominal type former atomically, or nothing. Literals and projections at
    /// the new type are the core's `record {…}` and `.f`, typed through the declared telescope.
    ///
    /// Every handle in `sig` must be this session's own ([`Globals::add_definition`], "Handles").
    pub fn add_record(&mut self, sig: &RecordSig) -> Result<RecordId, Error> {
        self.add_record_with_cost(&mut TaskCost::default(), sig)
    }

    /// [`Globals::add_record`], reporting what the check's task took into `cost`.
    pub fn add_record_with_cost(
        &mut self,
        cost: &mut TaskCost,
        sig: &RecordSig,
    ) -> Result<RecordId, Error> {
        self.one_shot(cost, "Globals::add_record", 2, |g| {
            let p = g.prepare_record(sig);
            (p.id(), PreparedItem::Record(p))
        })
    }

    /// The first half of [`Globals::add_record`] (Phase A): derive the record's telescope and
    /// formation type and close them off as its block, fixing its [`RecordId`]. Nothing
    /// is checked or published.
    ///
    /// Every handle in `sig` must be this session's own ([`Globals::add_definition`], "Handles").
    pub fn prepare_record(&mut self, sig: &RecordSig) -> PreparedRecord {
        self.refuse_under_a_promise("Globals::prepare_record");
        let (serial, bound, id) = self.next_item(2);
        let id = RecordId(id);
        // (derive closes the block)
        let turn = self.terms.one_turn();
        let mut decl = crate::record::derive(&self.terms, id, sig);
        decl.home = self.home;
        drop(turn);
        let roots = crate::record::decl_roots(&self.terms, &decl);
        let header = self.header(serial, bound, decl.block, &roots, Some(ItemRef::Record(id)));
        PreparedRecord { header, decl }
    }

    // ---- installation: a checked item enters the session's tables and name maps, and its
    // block is PUBLISHED in the arena (it is final: docs/parallelism.md "the session arena") ----

    /// `item`'s row is written, by a load or by a door of this hand.
    fn install(&mut self, item: ItemRef, loaded: bool) -> Result<(), Error> {
        let own = self.own_mut();
        let t = &own.tables;
        match item {
            _ if own.apart || matches!(item, ItemRef::Def(_)) && !loaded => {
                t.names_of(item, |x, it| match (own.passing.get_mut(x), it) {
                    (Some(Named::Cons(all)), Named::Cons(new)) => all.extend(new),
                    (_, it) => _ = own.passing.insert(x.clone(), it),
                });
            }
            _ => t.claim(item)?,
        }
        own.order.push(item);
        (t.mark(item).expect("written")).store(own.mark, Ordering::Relaxed);
        self.settled += 1;
        self.terms.settle();
        self.show_what_stands()?;
        self.debug_check_mentions(item);
        Ok(())
    }

    /// What a published item's terms mention ([`ItemRef`]).
    pub fn mentions_of(&self, item: ItemRef) -> &[ItemRef] {
        match item {
            ItemRef::Def(d) => &held(self.defs(), d.0).mentions,
            ItemRef::Data(x) => &held(self.datas(), x.0).mentions,
            ItemRef::Record(r) => &held(self.records(), r.0).mentions,
        }
    }

    fn trace_of(&self, item: ItemRef) -> &Trace {
        match item {
            ItemRef::Def(d) => &held(self.defs(), d.0).trace,
            ItemRef::Data(x) => &held(self.datas(), x.0).trace,
            ItemRef::Record(r) => &held(self.records(), r.0).trace,
        }
    }

    /// Verifies an item already published: each item that was read while checking it (its trace)
    /// must be one it mentions, directly or through what it mentions, or a built-in prelude
    /// definition (always published first). The parallel checker's readiness rule rests on this
    /// (`docs/parallelism.md`, stage two). `Err` names one read that is none of these.
    pub fn trace_within_mentions(&self, item: ItemRef) -> Result<(), String> {
        let mut left = std::collections::BTreeMap::new();
        for read in &self.trace_of(item).reads {
            let Some(name) = self.items().name_of(read.item()) else {
                return Err(format!(
                    "{item:?} read {:?}, which names no published item",
                    read.item()
                ));
            };
            if !matches!(read.item(), ItemRef::Def(d) if self.is_prelude(d)) {
                left.entry(read.item()).or_insert((name, read.kind));
            }
        }
        // Breadth first, stopping once every read is found: most reads are of items only a few
        // mentions away from `item`.
        let mut seen = std::collections::BTreeSet::new();
        let mut queue = std::collections::VecDeque::from([item]);
        while let Some(m) = queue.pop_front().filter(|_| !left.is_empty()) {
            for &n in self.mentions_of(m) {
                if seen.insert(n) {
                    left.remove(&n);
                    queue.push_back(n);
                }
            }
        }
        match left.into_values().next() {
            None => Ok(()),
            Some((name, kind)) => Err(format!(
                "{item:?} read {name:?} ({kind:?}), which is neither built in nor mentioned by it, \
                 directly or through what it mentions"
            )),
        }
    }

    /// Every published item: the definitions in the order of their ids, then the data declarations,
    /// then the records. (Not every id below a table's length is one: [`Globals::defs`].)
    pub fn item_refs(&self) -> impl Iterator<Item = ItemRef> + '_ {
        fn ids<T>(rows: Table<'_, T>) -> impl Iterator<Item = u32> + '_ {
            (rows.iter().zip(0..)).filter_map(|(row, i)| row.map(|_| i))
        }
        let defs = ids(self.defs()).map(|i| ItemRef::Def(DefId(i)));
        let datas = ids(self.datas()).map(|i| ItemRef::Data(DataId(i)));
        let records = ids(self.records()).map(|i| ItemRef::Record(RecordId(i)));
        defs.chain(datas).chain(records)
    }

    /// [`Globals::trace_within_mentions`] for every published item.
    pub fn mentions_cover_traces(&self) -> Result<usize, String> {
        let mut n = 0;
        for item in self.item_refs() {
            self.trace_within_mentions(item)?;
            n += 1;
        }
        Ok(n)
    }

    /// Debug builds hold every admission to [`Globals::trace_within_mentions`].
    fn debug_check_mentions(&self, item: ItemRef) {
        if cfg!(debug_assertions)
            && let Err(why) = self.trace_within_mentions(item)
        {
            panic!("kernel invariant violated (mentions ⊇ trace): {why}");
        }
    }
}

/// What the walk asks of an entry's type and of the term that it holds beside it: a type or a
/// pretype and a term; for a proposition symbol the sort `𝔽`, which the door writes, and a cofibration.
fn places(body: DefBody) -> (Place, Place) {
    match body {
        DefBody::Symbol(_) => (Place::Domain, Place::Cof),
        _ => (Place::Classifier, Place::Term),
    }
}

/// The shape rule for a sealed constant ([`Globals::add_sealed_definition`]): its type is, as
/// written, `A [ψ ↦ u]` with `ψ` built from proposition symbols, `⊤` and `∧` alone. So `ψ` becomes
/// true when every symbol is read as ⊤, and `u` is then a total element of `A`. The bound of a
/// proposition symbol ([`Globals::add_symbol`]) is held to the same grammar. Any other definition
/// passes.
fn seal_ok(ts: &Terms, ty: TmId, body: DefBody) -> Result<(), Error> {
    use crate::syntax::Tm;
    match (body, ts.get(ty)) {
        (DefBody::Checked(_) | DefBody::Assumed | DefBody::Withheld, _) => Ok(()),
        (DefBody::Sealed, Tm::SubTy(_, psi, _)) if ts.symbols_alone(psi).is_some() => Ok(()),
        (DefBody::Sealed, _) => Err(Error::new(
            ErrorKind::InvalidSeal,
            "a sealed constant's type must be written as `A [ψ ↦ u]` itself (not as a term that computes to one), with ψ built from proposition symbols, `⊤` and `∧` only",
        )
        .at(ty)),
        (DefBody::Symbol(psi), _) if ts.symbols_alone(psi).is_some() => Ok(()),
        (DefBody::Symbol(psi), _) => Err(Error::new(
            ErrorKind::InvalidSeal,
            "a proposition symbol's bound must be built from proposition symbols, `⊤` and `∧` only",
        )
        .at(psi)),
    }
}

/// The error every front door gives a name that is taken, `held_by` saying by what ("a
/// definition", "a constructor of `ℕ`", …: [`Named::describe`]).
#[cold]
fn duplicate_error(name: &str, held_by: &str) -> Error {
    let why = if crate::prelude::NAMES.contains(&name) {
        format!(
            "`{name}` is the name of a built-in definition (the kernel's prelude: Prim.Fiber, \
             Prim.IsContr, Prim.Equiv); choose another name"
        )
    } else {
        format!("the name `{name}` is already taken, by {held_by}")
    };
    Error::new(ErrorKind::DuplicateDefinition, why)
}

/// A task ran past one of its limits — memory, stack, steps, toil, a table's row capacity — or the
/// term arena past its capacity.
pub fn limit_error(limit: ResourceLimitExceeded) -> Error {
    Error {
        limit: Some(limit.resource),
        ..Error::saying(ErrorKind::ResourceLimit, crate::error::Part::Limit(limit))
    }
}

fn in_def(name: &str, part: &str, e: Error) -> Error {
    e.after(format!("in the {part} of `{name}`: "))
}

#[cfg(test)]
mod tests;
