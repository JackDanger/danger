// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Per-declaration incrementality (docs/parallelism.md, the "Incrementality: content-addressed verifying traces" paragraph): the READ RECORDER — what one declaration group's scoping, elaboration and kernel
//! checks read of other declarations, with the hash of what was read — and, in
//! [`key`], the group KEY. The reuse rule that consumes them is `reuse` and [`crate::session`]'s `Elaborating::admit`.
//!
//! A group's read list is the union of eight sources, all funneled here:
//! 1. the names its SCOPING resolved (globals of this file or an import), each with that
//!    global's interface-record hash ([`ReadKind::Scope`]) — a constructor spelling's candidate
//!    set needs no read of its own: the candidates' stable names are in the group's KEY; for how
//!    the group's own text is READ an operator's fixity needs no read of its own: a
//!    changed fixity re-associates the group's uses, which changes its scoped tree and so its key.
//!    (What the group's report PRINTS hangs on the fixities too, also of an operator that the group does
//!    not write: those are kept in the [`ReadKind::Brought`] read's hash and, for a name that an `open`
//!    line brought, in the key.);
//! 2. what the core's evaluator read (`Looks::has_read`), and the tasks that word what it found:
//!    which admitted items' interfaces and bodies they went through ([`ReadKind::Iface`], [`ReadKind::Body`]; [`ReadKind::Entails`] for many symbols at once);
//! 3. the kernel traces of its items' ADMISSION tasks (each admitted item's `Trace`), and of each
//!    question that the kernel is asked beside them (`session/refining.rs`, `ask`);
//! 4. the elaborator's reads that bypass both of those: every table row that it looks at
//!    ([`crate::elab::seen::Seen::row`]: also one reached from a kernel id in a value or a term, or
//!    from another row), and kernel items read through `Globals::def/data/record` rather than the
//!    evaluator's recorded accessors ([`crate::elab::seen::Seen::data_read`] and its siblings, and
//!    `derived_read` for a sort's derived-definition table, whose sort may come from an inferred
//!    type rather than a name the group wrote). What can still read a row or an item with no read
//!    listed: the head of `elab/seen.rs`.
//!
//! 5. the constructors a term PRINTED into the group's report mentions ([`Recorder::printed`],
//!    [`ReadKind::ConShared`]): the printer writes a constructor by its sort, `X.c`, exactly
//!    when another data declaration in view has a constructor of the same kernel name, so the
//!    report's text depends on that set of other declarations. It depends on the constructor's own
//!    declaration too ([`ReadKind::Iface`]): a closed term is shown as a numeral exactly when that
//!    declaration is shaped like the natural numbers (`antt_text::copy::unary_shape`);
//! 6. each question "is there a kernel item named exactly N" ([`Recorder::name_taken`],
//!    [`ReadKind::NameTaken`]), asked by the display rule that no binder prints as a global's
//!    exact name and by the search for a free auxiliary name, with its answer — in a named module
//!    (only those have records) every kernel name carries a dotted prefix, so for a binder with a bare name
//!    the answer is "no" and stays "no"; recorded so that the rule does not lean on that. (About a name that a print
//!    spells with a dot the display asks only if a binder in view has that very name: `LiveScope::concerns_a_binder`);
//! 7. (no group has one now: the display's question whether a module is named `N`, [`ReadKind::ModuleNamed`]. A
//!    module's checked file still has reads of that kind, of its header's qualifiers: `session/admit.rs`, `qualifier_like_a_module`);
//! 8. each question "does a `use` line of the file's header bring `N`, or a declaration at or above the group declare it, admitted or not"
//!    ([`Recorder::header_says_to_show`],
//!    [`ReadKind::HeaderBrings`]), asked by the display rule that a binder which cannot be written where it is shown goes under no spelling that the
//!    header brings, printed beside it or not, with its answer: a `use` line can come or go above a group
//!    that writes nothing of what the line brings, so that its key stays. So can a declaration that is not admitted, of which the kernel
//!    has no name. The display's other questions to the header ([`OfTheHeader`]) are recorded in the same way;
//! 9. each question "does the project let a path begin with `N`" ([`Recorder::begins_a_path`], [`ReadKind::BeginsAPath`]), with its answer.
//!
//! Reads of the group's OWN items are filtered out when the list is sealed (its later tasks read
//! what it just admitted or lifted). Directories the elaborator builds over EVERY derived family record no
//! read when built: the clause simplifier's rules fire only on definitions the group's own terms
//! mention (the kernel's trace covers what a firing goes through); the rules that tidy a shown
//! value record a read where they fire, except those for `ap_c` (a known gap, below).
//!
//! What is NOT a read: which declaration a written name denotes, a constructor spelling's
//! candidate set, whether a clause pattern is a variable or a constructor, how an operator
//! sequence associates, what an `open`ed name projects from — the scope checker decides these
//! afresh for every group before its record is consulted, and they are part of the scoped group
//! the KEY hashes, so a declaration inserted, removed or renamed above a group either changes its
//! key, or shows in one of its reads, or changes nothing its elaboration sees. One input is in
//! neither as a hash: the ORDER of the definitions a group compares (of two, conversion unfolds first the one whose module
//! has the greater number, and of two of one module the newer; a solved implicit's term can depend on which).
//! The group has a read of the order of the definitions that conversion chose between ([`ReadKind::Standing`]),
//! whichever modules they are of. Its own definitions stand above all that it can read.
//! The hashes of the items read are the cache's own, which cover the names of bound variables: a group's items and report hold names
//! that they took from what the group read (`antt_text::digest::Digests::with_bound_names`).
//! A known gap: a derived `ap_c` is tidied out of a shown value with no read. The recorder only collects; `reuse` and the
//! session decide, and crates/antt/tests/incremental_oracle.rs holds cached = fresh.

#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "the cache's own code: this is where reads are recorded, hashed and judged"
)]

pub mod key;
pub mod reuse;
pub mod row;

use crate::elab::OfTheHeader;
use crate::elab::error::Limit;
use antt_terms::globals::ItemRef;
use antt_terms::syntax::DefId;
use antt_terms::trace::{ReadKind as KernelReadKind, Trace};
use antt_text::digest::{DigestsOf, Entailed};
use antt_text::hash::Digest;
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::sync::Arc;

/// The persisted vocabulary of reads is the record store's ([`crate::records`]).
pub use crate::records::{Read, ReadKind};

/// What one elaborated group leaves for the reuse rule: its name (for reports), its key, whether
/// it was admitted, its reads.
#[derive(Clone, Debug)]
pub struct GroupRecord {
    pub name: String,
    /// `None`: the module has no record pack, so nothing is looked up by key
    pub key: Option<Digest>,
    /// whether the kernel admitted everything the group declared, or (`--allow-holes`) holds it by its
    /// signature ([`reuse::stands_by_its_signature`]). Of the other groups only one that
    /// a tactic refused may become a record
    pub admitted: bool,
    /// whether what it elaborated to depended on how much was left before a limit
    /// ([`Recorder::felt_the_limit`]): such a group becomes no record either
    pub felt_the_limit: bool,
    /// whether the session did not elaborate the group but INSTALLED it from a record, wholly or
    /// (the install failing after some items were in) in part. Set by the session where it
    /// installs, so it can be relied on to say what came from the cache. A declaration report's
    /// `reused` cannot: it is decoded from the record, and an `open` has no report.
    pub installed: bool,
    /// (the same list as the group's [`crate::records::Record`] has, if it has one. Without a key: in no order, until [`GroupRecord::in_order`])
    pub reads: Arc<[Read]>,
}

impl GroupRecord {
    /// With its reads in order and each once, for whoever is handed the record ([`Recorder::seal_so`]).
    pub(crate) fn in_order(mut self) -> GroupRecord {
        if self.key.is_none() {
            let mut reads = self.reads.to_vec();
            put_in_order(&mut reads);
            reads.dedup();
            self.reads = reads.into();
        }
        self
    }
}

fn put_in_order(reads: &mut [Read]) {
    reads.sort_unstable_by(|a, b| (&a.name, a.kind, a.hash.0).cmp(&(&b.name, b.kind, b.hash.0)));
}

/// What a panic says if a trace names an item that the hashes handed in with it cannot see ([`Recorder::kernel`]).
const SEEN: &str = "internal error: a kernel read was listed for the cache after what it read had gone; this is a bug in antt, not in the file being checked: please report it";

/// The reads of ONE group, accumulated from every source above while it is elaborated; sealed into
/// a deduplicated list when the group is done. The session makes one as each recorded group
/// begins ([`Recorder::enabled`]) and takes it out whole at the group's end ([`Recorder::seal`]).
#[derive(Default, Debug)]
pub struct Recorder {
    /// whether this session records at all (it does when a cache directory is in use); when not, the recording
    /// methods return at once and no group is keyed
    enabled: bool,
    /// the module gets a file in name only, so of an enabled recorder only the limits count
    limits_alone: bool,
    /// the limit, if something in the current group's elaboration depended on HOW MUCH was left before
    /// one, with nothing refused ([`Recorder::limit_felt`])
    limit_felt: Felt,
    /// [`Recorder::a_run_stopped_at`]
    a_run_stopped_at: Felt,
    reads: RefCell<Vec<Read>>,
    /// (name pointer, kind) of what is in `reads`: a cheap first deduplication — the elaborator
    /// reports the same read thousands of times per group from its inner loops, nearly always
    /// through the same `Arc` — before `seal` deduplicates by value
    seen: RefCell<crate::hash::Set<(usize, ReadKind)>>,
    symbols: RefCell<SymbolsRead>,
    /// per constructor a printed term mentioned ("<first sort> <constructor>"), the first-sort
    /// names of the OTHER data declarations with a constructor of that kernel name when it was
    /// printed ([`Recorder::printed`]); become [`ReadKind::ConShared`] reads at `seal`
    cons: RefCell<std::collections::BTreeMap<Arc<str>, std::collections::BTreeSet<Arc<str>>>>,
    /// the exact-name probes of this group so far ([`Recorder::name_taken`]) with their answers
    name_probes: RefCell<std::collections::BTreeMap<Arc<str>, bool>>,
    /// the display's questions of this group so far how the file's header lets an item be written ([`Recorder::written`]), with
    /// their answers
    brought_probes: RefCell<std::collections::BTreeMap<Arc<str>, Digest>>,
    /// of those items, the ones of which the display went on to ask whether a path leads to their modules ([`Recorder::out_of_reach`]), with
    /// the answers
    reach_probes: RefCell<std::collections::BTreeMap<Arc<str>, Option<antt_text::show::Spelling>>>,
    /// the display's questions of this group so far to the header ([`Recorder::header_says_to_show`]), with their answers
    header_probes: RefCell<BTreeMap<OfTheHeader, BTreeMap<Arc<str>, bool>>>,
    /// likewise, [`Recorder::begins_a_path`]
    project_probes: RefCell<std::collections::BTreeMap<Arc<str>, bool>>,
    /// the table rows that this group's elaboration has looked at so far ([`Recorder::looked_at`])
    rows: RefCell<crate::hash::Set<crate::ast::GlobalId>>,
    /// per rank that conversion has looked at so far, the definitions of which it read it; become the group's
    /// [`ReadKind::Standing`] read at `seal`
    ranks: RefCell<std::collections::BTreeMap<u128, std::collections::BTreeSet<Arc<str>>>>,
    /// [`Recorder::lifts`]
    lifted: RefCell<Vec<Arc<str>>>,
    /// whether a refusal of the group may be kept, so that [`Recorder::for_words`] records
    may_keep_a_refusal: Cell<bool>,
    for_words: std::cell::OnceCell<Box<Recorder>>,
    is_for_words: bool,
    /// [`Recorder::a_print_broke`]
    broke: RefCell<Vec<String>>,
}

/// The symbols with long bounds whose interfaces were read. The reads of what they entail are only marked, until it is known whether all of it was read ([`ReadKind::Entails`]).
#[derive(Default, Debug)]
struct SymbolsRead {
    long: Vec<Arc<Entailed>>,
    entailed: Marks,
    read: Marks,
    /// the symbols whose bounds were gone through
    assumed: crate::hash::Set<DefId>,
    /// those that need not be, since a long bound that entails them was
    whole: Marks,
}

/// A set of published definitions.
#[derive(Default, Debug)]
pub(crate) struct Marks(Vec<u64>);

impl Marks {
    pub(crate) fn has(&self, d: DefId) -> bool {
        (self.0.get(d.0 as usize / 64)).is_some_and(|word| word >> (d.0 % 64) & 1 == 1)
    }

    /// Says whether `d` is new.
    pub(crate) fn mark(&mut self, d: DefId) -> bool {
        let (at, new) = (d.0 as usize / 64, !self.has(d));
        if self.0.len() <= at {
            self.0.resize(at + 1, 0);
        }
        self.0[at] |= 1 << (d.0 % 64);
        new
    }
}

impl SymbolsRead {
    /// Whether a read of `d`'s interface is marked here, and not listed.
    fn marks(&mut self, d: DefId) -> bool {
        let entailed = self.entailed.has(d);
        if entailed {
            self.read.mark(d);
        }
        entailed
    }

    fn has_met(&mut self, long: Arc<Entailed>) {
        long.symbols.iter().for_each(|d| _ = self.entailed.mark(*d));
        self.read.mark(long.symbols[0]);
        self.long.push(long);
    }

    /// Into `reads`, which holds none of `own`, goes what was marked. A symbol with a long bound that was read with all that it entails gives one read in place of those.
    /// What comes out does not go by the order of the reads.
    fn listed(
        mut self,
        reads: &mut Vec<Read>,
        own: &Few<'_>,
        (table, globals): (&crate::elab::Table, &antt_terms::Globals),
    ) {
        if self.long.is_empty() {
            return;
        }
        let hashes = table.hashes(globals);
        let of = |r: &Read| {
            let d = (r.kind == ReadKind::Iface).then(|| globals.lookup(&r.name))??;
            (hashes.iface_hash(d) == Some(r.hash)).then_some(d)
        };
        // (the newest first, so that what another entails is mostly passed over)
        let mut todo = std::collections::BinaryHeap::from_iter(reads.iter().filter_map(of));
        todo.iter().for_each(|d| _ = self.read.mark(*d));
        todo.extend(self.long.iter().map(|it| it.symbols[0]));
        let (mut met, mut below, mut whole) = (Marks::default(), Marks::default(), Vec::new());
        let mut singly = Vec::new();
        let mut known: crate::hash::Map<_, _> = self
            .long
            .into_iter()
            .map(|it| (it.symbols[0], it))
            .collect();
        while let Some(d) = todo.pop() {
            if below.has(d) || !met.mark(d) {
                continue;
            }
            let name = hashes.name_of(ItemRef::Def(d)).expect(SEEN);
            let name = Some(name).filter(|name| !own.contains(name));
            let long = known.remove(&d).or_else(|| hashes.entailed(d));
            match (name, long) {
                (Some(name), Some(long)) if long.symbols.iter().all(|d| self.read.has(*d)) => {
                    long.symbols[1..].iter().for_each(|d| _ = below.mark(*d));
                    whole.push((name, long));
                }
                (name, long) => {
                    singly.extend(name.map(|name| (name, d)));
                    let all = long.iter().flat_map(|it| &it.symbols);
                    todo.extend(all.filter(|d| self.read.has(**d)).copied());
                }
            }
        }
        reads.retain(|r| of(r).is_none());
        let singly = singly.into_iter().filter(|(_, d)| !below.has(*d));
        reads.extend(singly.map(|(name, d)| Read {
            name: Arc::clone(name),
            kind: ReadKind::Iface,
            hash: hashes.iface_hash(d).expect(SEEN),
        }));
        let whole = (whole.into_iter()).filter(|(_, long)| !below.has(long.symbols[0]));
        reads.extend(whole.map(|(name, long)| Read {
            name: Arc::clone(name),
            kind: ReadKind::Entails,
            hash: hashes.entailed_hash(&long),
        }));
    }
}

/// The reads of items that are not `own` (those may be withdrawn). To assume an own symbol is to assume those of its bound.
pub(crate) fn of_others<'t>(
    hashes: DigestsOf<'_>,
    all: impl Iterator<Item = &'t antt_terms::trace::Read>,
    own: impl Fn(ItemRef) -> bool,
) -> Trace {
    let (mut reads, mut todo, mut met) = (Vec::new(), Vec::new(), crate::hash::Set::new());
    for it in all {
        todo.push(*it);
        while let Some(it) = todo.pop() {
            match (it.kind, it.item()) {
                (_, item) if !own(item) => reads.push(it),
                (kind @ KernelReadKind::Body, ItemRef::Def(d)) if met.insert(d) => {
                    let bound = hashes.bound(d).into_iter().flatten().map(ItemRef::Def);
                    todo.extend(bound.map(|it| antt_terms::trace::Read::of(it, kind)));
                }
                _ => {}
            }
        }
    }
    Trace { reads }
}

/// The reads for which the [`ReadKind::Entails`] reads among `reads` stand. Each must still hold, or it panics.
pub(crate) fn one_by_one<'r>(
    reads: impl Iterator<Item = &'r Read>,
    table: &crate::elab::Table,
    globals: &antt_terms::Globals,
) -> Vec<Read> {
    let (hashes, mut met, mut all) = (table.hashes(globals), Marks::default(), Vec::new());
    for r in reads.filter(|r| r.kind == ReadKind::Entails) {
        let long = (globals.lookup(&r.name).and_then(|d| hashes.entailed(d)))
            .filter(|long| hashes.entailed_hash(long) == r.hash)
            .expect(SEEN);
        if met.has(long.symbols[0]) {
            continue;
        }
        all.extend(long.symbols.iter().filter(|d| met.mark(**d)).map(|d| Read {
            name: Arc::clone(hashes.name_of(ItemRef::Def(*d)).expect(SEEN)),
            kind: ReadKind::Iface,
            hash: hashes.iface_hash(*d).expect(SEEN),
        }));
    }
    all
}

/// Two limits: one that no checked file states, and one that a file states ([`Limit::is_stated_in_a_file`]). Of several, each is the one that a verdict goes by ([`Limit::rank`]).
#[derive(Default, Debug)]
struct Felt([Cell<Option<Limit>>; 2]);

impl Felt {
    fn note(&self, which: Limit) {
        let kept = &self.0[usize::from(which.is_stated_in_a_file())];
        if kept.get().is_none_or(|before| which.rank() < before.rank()) {
            kept.set(Some(which));
        }
    }

    /// The one that no file states comes first; it never ranks after the other.
    fn all(&self) -> impl Iterator<Item = Limit> {
        self.0.iter().filter_map(Cell::get)
    }
}

impl Recorder {
    /// A recorder that records ([`Recorder::default`] does not).
    pub fn enabled() -> Recorder {
        Recorder {
            enabled: true,
            ..Recorder::default()
        }
    }

    /// This one, keeping no reads if `limits_alone`.
    pub(crate) fn of_limits_alone(self, limits_alone: bool) -> Recorder {
        Recorder {
            limits_alone,
            ..self
        }
    }

    pub(crate) fn keeps_limits_alone(&self) -> bool {
        self.limits_alone
    }

    fn keeps_reads(&self) -> bool {
        self.enabled && !self.limits_alone
    }

    /// [`Recorder::enabled`], for a group whose refusal may be kept if `may`.
    pub(crate) fn keeping_a_refusal(may: bool) -> Recorder {
        Recorder {
            may_keep_a_refusal: Cell::new(may),
            ..Recorder::enabled()
        }
    }

    /// The recorder for what is looked at after a task, to word its refusal. Those are reads of a refusal that is kept, and of nothing else.
    pub(crate) fn for_words(&self) -> &Recorder {
        if self.is_for_words {
            return self;
        }
        self.for_words.get_or_init(|| {
            Box::new(Recorder {
                is_for_words: true,
                enabled: self.may_keep_a_refusal.get(),
                ..Recorder::default()
            })
        })
    }

    /// No refusal of the group is kept from here on: for one, the kernel answered "different", which lists no reads, or stopped at a limit that no file states.
    pub(crate) fn keep_no_refusal(&self) {
        self.may_keep_a_refusal.set(false);
    }

    /// A panic was caught where a print computes, and the print went on without that.
    pub(crate) fn a_print_broke(&self, what: String) {
        self.broke.borrow_mut().push(what);
    }

    pub(crate) fn take_what_broke(&self) -> Vec<String> {
        let for_words = self.for_words.get().map(|it| it.broke.take());
        [self.broke.take(), for_words.unwrap_or_default()].concat()
    }

    /// [`Recorder::for_words`], if a refusal may be kept.
    pub(crate) fn take_for_words(&mut self) -> Option<Recorder> {
        let for_words = self
            .for_words
            .take()
            .map_or_else(Recorder::default, |it| *it);
        self.may_keep_a_refusal.get().then_some(for_words)
    }

    /// Whether this recorder records, be it limits alone.
    pub fn is_enabled(&self) -> bool {
        self.enabled
    }

    /// The elaboration did something that depends on a limit's VALUE (steps, memory, or the stack that
    /// was left) and did not cost the group its admission. For instance, display tidying cut its budget
    /// to a share of the steps left. What such a group elaborates
    /// to is known for this run's limits alone. So it gets no record, and its module a file that serves this value of the limit alone, or none if no file states that limit
    /// (`crate::artifact`, VALIDITY). A group that is admitted and has felt no limit elaborates the
    /// same under a larger byte budget or arena. `which`: the limit, so that a module above can be told which limit left this one without a
    /// file.
    pub fn limit_felt(&self, which: Limit) {
        self.limit_felt.note(which);
    }

    /// A limit stopped one run of the group, or the kernel's check of it. If a later run ends with nothing refused, the group has felt that limit: with more room the first run would have ended, and a tactic that goes by a count of steps
    /// may have given it another term.
    pub fn a_run_stopped_at(&self, which: Limit) {
        self.a_run_stopped_at.note(which);
    }

    pub(crate) fn was_stopped_at(&self) -> Option<Limit> {
        self.a_run_stopped_at.all().next()
    }

    /// The group has ended with nothing refused: it has felt the limits that stopped a run of it, if any did ([`Self::a_run_stopped_at`]).
    pub fn nothing_is_refused(&self) {
        (self.a_run_stopped_at.all()).for_each(|which| self.limit_felt(which));
    }

    /// Notes that the group's elaboration learned something of the table row of `g`. Only the id is kept:
    /// the row may be the group's own and half made, and a hash taken now would stick
    /// ([`crate::elab::Table::rhash`]). The session hashes the rows noted when the group ends
    /// ([`Recorder::rows_looked_at`]).
    pub fn looked_at(&self, g: crate::ast::GlobalId) {
        if self.keeps_reads() {
            self.rows.borrow_mut().insert(g);
        }
    }

    /// The rows noted by [`Recorder::looked_at`] since the group began, by id.
    pub fn rows_looked_at(&self) -> Vec<crate::ast::GlobalId> {
        self.rows.borrow().sorted().copied().collect()
    }

    /// The limit that the group has felt since it began, if any.
    pub fn felt_the_limit(&self) -> Option<Limit> {
        self.limit_felt.all().next()
    }

    /// `Globals::name_taken(name)` — whether a kernel item of exactly that name exists —, the
    /// question recorded with its answer ([`ReadKind::NameTaken`]).
    pub fn name_taken(
        &self,
        (table, globals): (&crate::elab::Table, &antt_terms::Globals),
        name: &str,
    ) -> bool {
        let taken = table.name_taken(globals, name);
        if self.keeps_reads() && !self.name_probes.borrow().contains_key(name) {
            self.name_probes.borrow_mut().insert(Arc::from(name), taken);
        }
        taken
    }

    /// Whether another installed data declaration has a constructor of `c`'s kernel name. What a message writes for `c` goes by the answer, which is
    /// recorded as [`Recorder::printed`] records it for a constructor in a printed term.
    pub fn shares_its_name(
        &self,
        globals: &antt_terms::Globals,
        c: antt_terms::syntax::ConRef,
    ) -> bool {
        let Some((name, others)) = con_shared_fact(globals, c) else {
            return false;
        };
        let shared = !others.is_empty();
        (self.cons.borrow_mut().entry(name).or_default()).extend(others);
        shared
    }

    /// A kernel term is being PRINTED into text that can reach the group's record (a note, a
    /// goal): for every constructor it mentions, and every constructor of an eliminator's declaration, record which other data
    /// declarations share the constructor's kernel name now — the fact the printer's `c` versus
    /// `X.c` choice rests on (antt-terms print.rs `con_name`, `Items::con_name_shared`). And record a
    /// read of the constructor's own declaration: the copier shows successors on a zero as a
    /// numeral if that declaration has the shape for it (`antt_text::copy::unary_shape`), and a
    /// term's hash has the constructor's name alone, which stays when the declaration gains a constructor.
    /// And for every item of another module that it mentions, and every constructor of the file's own, record how the header of the file that the text is about, `home`, lets it
    /// be written: by its own name, behind a qualifier, or whole ([`Recorder::written`]).
    /// A term shared as a graph is walked once per node. `hashes`: `globals`' ([`crate::elab::Table::hashes`]).
    pub fn printed(
        &self,
        hashes: DigestsOf<'_>,
        globals: &antt_terms::Globals,
        home: &antt_text::show::Home,
        t: antt_terms::syntax::TmId,
    ) {
        self.printed_all(hashes, globals, home, [t]);
    }

    /// [`Recorder::printed`] of each of `all`, in one walk: what they share is gone through once.
    pub(crate) fn printed_all(
        &self,
        hashes: DigestsOf<'_>,
        globals: &antt_terms::Globals,
        home: &antt_text::show::Home,
        all: impl IntoIterator<Item = antt_terms::syntax::TmId>,
    ) {
        use antt_terms::syntax::Tm;
        if !self.keeps_reads() {
            return;
        }
        let ts = globals.terms();
        let mut seen: crate::hash::Set<antt_terms::syntax::TmId> = crate::hash::Set::default();
        let mut stack = Vec::from_iter(all);
        let mut cons = self.cons.borrow_mut();
        let (mut met, mut eliminated) = (crate::hash::Set::new(), crate::hash::Set::new());
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            ts.each_child(t, &mut |child| stack.push(child));
            // (a datum names a few constructors many times, and compiled cases a few types)
            match ts.get(t) {
                Tm::Con(c, _) if !met.insert(c) => continue,
                Tm::Elim(s, _) if !eliminated.insert(s) => continue,
                _ => {}
            }
            // (an eliminator is printed with a case for each constructor of its declaration)
            let named: Vec<antt_terms::syntax::ConRef> = match ts.get(t) {
                Tm::Con(c, _) | Tm::PathCon(c, _) => vec![c],
                Tm::Elim(s, _) => {
                    let cons = globals.data(s.data).map_or(0, |d| d.cons.len() as u32);
                    let data = s.data;
                    (0..cons)
                        .map(|con| antt_terms::syntax::ConRef { data, con })
                        .collect()
                }
                _ => Vec::new(),
            };
            for c in named {
                let Some((name, others)) = con_shared_fact(globals, c) else {
                    continue;
                };
                cons.entry(name).or_default().extend(others);
                // (A belt beside braces. The kernel's trace of a group that types such a term can list the
                // declaration too: the test of a whole check in crates/antt/tests/incr_rule_parts.rs,
                // `a_number_that_a_report_shows_goes_by_the_shape_of_its_declaration`, passes without this
                // line, and the unit test `a_printed_constructor_is_a_read_of_its_declaration` does not. It
                // is listed here because the text hangs on the declaration's shape, whoever else reads it.)
                if let Some(d) = globals.data(c.data) {
                    let hash = || hashes.data_hash(c.data).expect(SEEN);
                    self.item(&d.sorts[0].name, ReadKind::Iface, hash);
                }
            }
            // (every node that holds an item; a constructor whose name others share is written behind its sort's)
            match ts.get(t) {
                Tm::Def(d, _) => {
                    if let Some(d) = globals.def(d) {
                        self.written(home, &d.name);
                    }
                }
                // (A symbol is written by the definitions that unfold under it, so the question is put of each of them and not of the symbol, whose own
                // name no header brings. One whose name is not so made is written by that name.)
                Tm::CofSym(d) => {
                    if let Some(d) = globals.def(d) {
                        let members = antt_text::names::symbol_members(&d.name);
                        if members.is_empty() {
                            self.written(home, &d.name);
                        }
                        for member in &members {
                            self.written(home, member);
                        }
                    }
                }
                Tm::DataTy(s, _) | Tm::Elim(s, _) => {
                    if let Some(d) = globals.data(s.data)
                        && let Some(sort) = d.sorts.get(s.sort as usize)
                    {
                        self.written(home, &sort.name);
                        // (Over a `mutual` block the cases of every type are printed, and a constructor whose name others share is written behind its OWN
                        // type's name.)
                        if let Tm::Elim(..) = ts.get(t) {
                            for con in &d.cons {
                                self.constructor_written(home, &con.name);
                                self.written(home, &d.sorts[con.sort as usize].name);
                            }
                        }
                    }
                }
                Tm::RecordTy(r, _) => {
                    if let Some(r) = globals.record(r) {
                        self.written(home, &r.name);
                    }
                }
                Tm::Con(c, _) | Tm::PathCon(c, _) => {
                    if let Some(d) = globals.data(c.data)
                        && let Some(con) = d.cons.get(c.con as usize)
                    {
                        self.constructor_written(home, &con.name);
                        self.written(home, &d.sorts[con.sort as usize].name);
                    }
                }
                _ => {}
            }
        }
    }

    /// `name` as [`antt_text::show::Home::written`] gives it for a reader of `home`. Of an item of another module the question
    /// how the file's header lets it be written is recorded with its answer ([`ReadKind::Brought`]). The same is recorded for an
    /// operator of the module's own, whose operator form hangs on the file's fixity lines, and for any own item in a host's term or in a text with named blocks.
    pub fn written<'n>(&self, home: &'n antt_text::show::Home, name: &'n str) -> &'n str {
        let written = home.written(name);
        if home.short(name).len() == name.len()
            || written.contains(antt_text::atoms::HOLE)
            || home.ways.bear_on_own_items()
            || home.ways.has_blocks()
        {
            self.constructor_written(home, name);
        }
        written
    }

    /// Records how the header lets `name` be written, also for an own constructor: an edit of the header can make it share its name.
    pub fn constructor_written(&self, home: &antt_text::show::Home, name: &str) {
        if !home.prefix.is_empty()
            && self.keeps_reads()
            && !self.brought_probes.borrow().contains_key(name)
        {
            let hash = brought_hash(name, home);
            (self.brought_probes.borrow_mut()).insert(Arc::from(name), hash);
        }
    }

    /// The display would write the item `name` of another module by its whole name, or down from a qualifier for a module above the item's,
    /// and asked whether a path leads from the module to the item's
    /// ([`crate::elab::around::Around::way_to`]): `way` is the answer. It is kept in the item's [`ReadKind::Brought`] read, which [`Recorder::written`]
    /// begins.
    pub fn out_of_reach(&self, name: &str, way: Option<&antt_text::show::Spelling>) {
        if self.keeps_reads() && !self.reach_probes.borrow().contains_key(name) {
            (self.reach_probes.borrow_mut()).insert(Arc::from(name), way.cloned());
        }
    }

    /// [`crate::elab::Table::header_says`], asked by the display, for example so that a binder which cannot be written where it is shown goes under no spelling that
    /// the header brings or a declaration above declares, whether or not the text that is printed mentions the item, and so
    /// that a path which such a spelling hides is written behind `package.`. Recorded with its answer
    /// ([`ReadKind::HeaderBrings`]).
    pub fn header_says_to_show(
        &self,
        table: &crate::elab::Table,
        of: OfTheHeader,
        word: &str,
    ) -> bool {
        #[expect(
            clippy::disallowed_methods,
            reason = "the raw question, which is recorded here with its answer"
        )]
        let says = table.header_says(of, word);
        if self.keeps_reads() && !table.home.prefix.is_empty() {
            let mut probes = self.header_probes.borrow_mut();
            let asked = probes.entry(of).or_default();
            if !asked.contains_key(word) {
                asked.insert(Arc::from(word), says);
            }
        }
        says
    }

    /// [`crate::elab::Table::begins_a_path`], recorded with its answer ([`ReadKind::BeginsAPath`]).
    pub fn begins_a_path(&self, table: &crate::elab::Table, word: &str) -> bool {
        #[expect(
            clippy::disallowed_methods,
            reason = "the raw question, which is recorded here with its answer"
        )]
        let begins = table.begins_a_path(word);
        if self.keeps_reads() {
            (self.project_probes.borrow_mut()).insert(Arc::from(word), begins);
        }
        begins
    }

    /// A look-up goes through the instances in scope ([`ReadKind::Instances`]).
    pub(crate) fn instances(&self, read: Read) {
        self.push(read);
    }

    /// A scope-level read of `name` whose interface record hashes to `rhash`.
    pub fn scope(&self, name: Arc<str>, rhash: Digest) {
        self.push(Read {
            name,
            kind: ReadKind::Scope,
            hash: rhash,
        });
    }

    /// The kernel reads of one task (a task's `Store::reads()`, an admitted
    /// item's `Trace`, or a refused check's). The kernel says which items were read. `hashes` gives the hash of each, and has to see
    /// them all: call this while the task runs ([`antt_text::digest::Digests::in_task`]), or before anything that the
    /// trace names is withdrawn. A published symbol is to stand until the reads are sealed.
    /// `Err`: hashing stopped, as at a body that is not loaded. That is felt, as a limit that no file states, since reads are missing.
    pub fn kernel(
        &self,
        hashes: DigestsOf<'_>,
        trace: &Trace,
    ) -> Result<(), antt_terms::store::ResourceLimitExceeded> {
        antt_terms::store::catch_resource_limit(|| self.lists(hashes, trace)).inspect_err(|met| {
            let met = Some(Limit::of(met.resource)).filter(|it| !it.is_stated_in_a_file());
            self.limit_felt(met.unwrap_or(Limit::Stack))
        })
    }

    fn lists(&self, hashes: DigestsOf<'_>, trace: &Trace) {
        if !self.keeps_reads() {
            return;
        }
        let mut symbols = self.symbols.borrow_mut();
        for read in &trace.reads {
            let name = hashes.name_of(read.item()).expect(SEEN);
            let of_a_definition = "the kernel reads a body or a rank of definitions alone";
            match (read.kind, read.item()) {
                (KernelReadKind::Interface, ItemRef::Def(d)) => {
                    self.interface(hashes, &mut symbols, d)
                }
                (KernelReadKind::Body, ItemRef::Def(d)) if hashes.is_a_symbol(d) => {
                    self.bound(hashes, &mut symbols, d)
                }
                (KernelReadKind::Interface, ItemRef::Data(x)) => {
                    self.item(name, ReadKind::Iface, || hashes.data_hash(x).expect(SEEN));
                }
                (KernelReadKind::Interface, ItemRef::Record(r)) => {
                    self.item(name, ReadKind::Iface, || hashes.record_hash(r).expect(SEEN));
                }
                (KernelReadKind::Body, ItemRef::Def(d)) => {
                    self.item(name, ReadKind::Body, || hashes.body_hash(d).expect(SEEN));
                }
                // (the ordinary read of the same item is recorded beside it)
                (KernelReadKind::Answer, _) => {}
                (KernelReadKind::Rank, ItemRef::Def(d)) => {
                    let rank = hashes.rank(d).expect(SEEN);
                    let mut ranks = self.ranks.borrow_mut();
                    ranks.entry(rank).or_default().insert(Arc::clone(name));
                }
                (KernelReadKind::Body | KernelReadKind::Rank, _) => {
                    unreachable!("{of_a_definition}")
                }
            }
        }
    }

    fn interface(&self, hashes: DigestsOf<'_>, symbols: &mut SymbolsRead, d: DefId) {
        if symbols.marks(d) {
            return;
        }
        match hashes.entailed(d) {
            Some(long) => symbols.has_met(long),
            None => {
                let name = hashes.name_of(ItemRef::Def(d)).expect(SEEN);
                self.item(name, ReadKind::Iface, || hashes.iface_hash(d).expect(SEEN));
            }
        }
    }

    /// The symbol was assumed, so its interface and those of all that it entails were read.
    fn bound(&self, hashes: DigestsOf<'_>, symbols: &mut SymbolsRead, d: DefId) {
        let mut todo = vec![d];
        while let Some(d) = todo.pop() {
            if symbols.whole.has(d) || !symbols.assumed.insert(d) {
                continue;
            }
            self.interface(hashes, symbols, d);
            let Some(long) = hashes.entailed(d) else {
                todo.extend(hashes.bound(d).expect(SEEN));
                continue;
            };
            for below in &long.symbols {
                symbols.read.mark(*below);
                symbols.whole.mark(*below);
            }
        }
    }

    /// The kernel has refused a check of the group, or stopped it at a limit, and another run of the group may yet be admitted: what the check had read counts as read, and so does `before`, the traces
    /// of what was admitted for it. Not reads of `own` items, which may be withdrawn. After a stop at a limit that no file states, no refusal is kept.
    pub(crate) fn refused<'t>(
        &self,
        hashes: DigestsOf<'_>,
        refused: &'t antt_terms::Error,
        before: impl Iterator<Item = &'t Trace>,
        own: impl Fn(ItemRef) -> bool,
    ) {
        if (refused.limit).is_some_and(|it| !Limit::of(it).is_stated_in_a_file()) {
            self.keep_no_refusal();
        }
        let all = before.chain([refused.reads()]).flat_map(|it| &it.reads);
        // (a refused data declaration reads itself, and has no name by now)
        let standing = all.filter(|it| hashes.name_of(it.item()).is_some());
        _ = self.kernel(hashes, &of_others(hashes, standing, own));
    }

    /// The group has put `name` into its task's layer. It is the group's own, admitted or not.
    pub(crate) fn lifts(&self, name: &Arc<str>) {
        if self.keeps_reads() {
            self.lifted.borrow_mut().push(Arc::clone(name));
        }
    }

    pub(crate) fn take_lifted(&self) -> Vec<Arc<str>> {
        self.lifted.take()
    }

    /// One kernel item read outside a kernel task (the elaborator reading `Globals::def`/
    /// `data`/`record` directly): `name` the item's kernel name, `hash` its interface or
    /// body hash as `kind` says. `hash` is called only if this recorder records and does not have the read yet.
    pub fn item(&self, name: &Arc<str>, kind: ReadKind, hash: impl FnOnce() -> Digest) {
        if !self.keeps_reads() {
            return;
        }
        let tag = (Arc::as_ptr(name) as *const u8 as usize, kind);
        if !self.seen.borrow().contains(&tag) {
            // (marked once it is hashed: hashing can stop at a body that is not loaded, and a later call must still list the read)
            let hash = hash();
            self.seen.borrow_mut().insert(tag);
            self.reads.borrow_mut().push(Read {
                name: Arc::clone(name),
                kind,
                hash,
            });
        }
    }

    fn push(&self, r: Read) {
        if !self.keeps_reads() {
            return;
        }
        let tag = (
            std::sync::Arc::as_ptr(&r.name) as *const u8 as usize,
            r.kind,
        );
        if self.seen.borrow_mut().insert(tag) {
            self.reads.borrow_mut().push(r);
        }
    }

    /// The group's reads, minus those of its OWN items (`own`: their kernel names — its
    /// definitions', sorts', records', and its constructors' as "<first sort> <constructor>"),
    /// deduplicated and in a canonical order (by name, kind, hash). The constructor-sharing facts
    /// become reads here, the group's own sorts taken out of each "other declarations" set (what
    /// the group itself declares is pinned by its key); so do the exact-name and module-name
    /// probes of names that are not the group's own, and the ranks that conversion looked at (`globals`: for the order in
    /// which two definitions of one rank were admitted).
    pub fn seal(
        self,
        own: &[Arc<str>],
        table: &crate::elab::Table,
        globals: &antt_terms::Globals,
    ) -> Arc<[Read]> {
        self.seal_so(own, (table, globals), true)
    }

    /// [`Recorder::seal`], which sorts all. Without `in_order` the reads of rows, items and instances are left unsorted and may repeat, since the module's list sorts them.
    /// The probes behind them are always sorted: `what_it_read` goes through those of the header in that order.
    pub(crate) fn seal_so(
        self,
        own: &[Arc<str>],
        (table, globals): (&crate::elab::Table, &antt_terms::Globals),
        in_order: bool,
    ) -> Arc<[Read]> {
        let own = Few::of(own.iter().map(|o| &**o));
        let admitted_as = |d: &str| globals.lookup(d).map(|id| id.0);
        let mut out: Vec<Read> = self.reads.into_inner();
        out.retain(|r| !own.contains(&r.name));
        (self.symbols.into_inner()).listed(&mut out, &own, (table, globals));
        let as_they_came = if in_order { 0 } else { out.len() };
        for (con, others) in self.cons.borrow().iter() {
            let others: Vec<&str> = others
                .iter()
                .map(|s| &**s)
                .filter(|s| !own.contains(s))
                .collect();
            out.push(Read {
                name: Arc::clone(con),
                kind: ReadKind::ConShared,
                hash: con_shared_hash(&others),
            });
        }
        let reach_probes = self.reach_probes.borrow();
        for (name, hash) in self.brought_probes.borrow().iter() {
            if !own.contains(name) {
                out.push(Read {
                    name: Arc::clone(name),
                    kind: ReadKind::Brought,
                    hash: match reach_probes.get(name) {
                        Some(way) => with_what_lies_out_of_reach(*hash, name, way.as_ref()),
                        None => *hash,
                    },
                });
            }
        }
        let of_the_header = (self.header_probes.take().into_iter()).flat_map(|(of, asked)| {
            (asked.into_iter()).map(move |(word, says)| (of.read_of(&word).into(), says))
        });
        for (probes, kind) in [
            (self.name_probes.take(), ReadKind::NameTaken),
            (of_the_header.collect(), ReadKind::HeaderBrings),
            (self.project_probes.take(), ReadKind::BeginsAPath),
        ] {
            for (name, yes) in &probes {
                if !own.contains(name) {
                    out.push(Read {
                        name: Arc::clone(name),
                        kind,
                        hash: taken_or_free(*yes),
                    });
                }
            }
        }
        // the definitions whose ranks were looked at, but for the group's own: least rank first, and of one rank in the
        // order in which they were admitted
        let ranks = self.ranks.into_inner();
        let mut standing: Vec<&str> = Vec::new();
        for of_one_rank in ranks.values() {
            let mut of_one_rank: Vec<&str> = (of_one_rank.iter().map(|d| &**d))
                .filter(|d| !own.contains(d))
                .collect();
            of_one_rank.sort_by_key(|d| admitted_as(d));
            standing.extend(of_one_rank);
        }
        if standing.len() > 1 {
            out.push(Read {
                name: standing.join(" ").into(),
                kind: ReadKind::Standing,
                hash: crate::records::NAME_TAKEN,
            });
        }
        put_in_order(&mut out[as_they_came..]);
        out.dedup();
        out.into()
    }
}

/// A set of names, ordered by length first: a look-up compares text only with names of the same length.
pub(crate) struct Few<'n>(Vec<(usize, &'n str)>);

impl<'n> Few<'n> {
    pub(crate) fn of(names: impl Iterator<Item = &'n str>) -> Few<'n> {
        let mut all = Vec::from_iter(names.map(|name| (name.len(), name)));
        all.sort_unstable();
        Few(all)
    }

    pub(crate) fn contains(&self, name: &str) -> bool {
        self.0.binary_search(&(name.len(), name)).is_ok()
    }
}

/// The constructor-sharing fact for constructor `c` NOW: its stable name ("<first sort>
/// <constructor>", as [`stable_name`] names constructors) and the first-sort names of every
/// OTHER installed data declaration that declares a constructor of the same kernel name (a
/// `BTreeSet`, so it iterates sorted, which [`con_shared_hash`] relies on). `None` for a
/// constructor whose declaration is not installed (nothing printable then).
fn con_shared_fact(
    globals: &antt_terms::Globals,
    c: antt_terms::syntax::ConRef,
) -> Option<(Arc<str>, std::collections::BTreeSet<Arc<str>>)> {
    let decl = globals.data(c.data)?;
    let con = decl.cons.get(c.con as usize)?;
    let name: Arc<str> = format!("{} {}", decl.sorts[0].name, con.name).into();
    let others = globals
        .cons_named(&con.name)
        .iter()
        .filter(|k| k.data != c.data)
        .filter_map(|k| globals.data(k.data).map(|d| Arc::clone(&d.sorts[0].name)))
        .collect();
    Some((name, others))
}

/// What a [`ReadKind::Brought`] read of the item `name` keeps where the display went on to ask whether a path leads to the item's module
/// ([`Recorder::out_of_reach`]): `brought` ([`brought_hash`]), and the answer `way`; `None`: one does, and the item is written as it would be.
fn with_what_lies_out_of_reach(
    brought: Digest,
    name: &str,
    way: Option<&antt_text::show::Spelling>,
) -> Digest {
    use antt_text::show::Spelling::Through;
    let mut h = antt_text::hash::Sha256::new();
    h.update(b"antt brought, and out of reach 1");
    h.update(&brought.0);
    h.update(&[match way {
        None => 0,
        Some(Through(_)) => 1,
        Some(_) => 2,
    }]);
    h.update(way.map_or(name.into(), |way| way.text(name)).as_bytes());
    h.str(&crate::artifact::how_it_is_written(way));
    h.finish()
}

/// Whether `r` is a [`ReadKind::Brought`] read that holds more than `home`'s header says now: the answer to the second question
/// ([`with_what_lies_out_of_reach`]), or what the header said while a group bound one of its names anew.
pub(crate) fn asked_what_lies_out_of_reach(r: &Read, home: &antt_text::show::Home) -> bool {
    r.kind == ReadKind::Brought && brought_hash(&r.name, home) != r.hash
}

/// The hash of a read that holds the answer to a yes-or-no question.
fn taken_or_free(yes: bool) -> Digest {
    match yes {
        true => crate::records::NAME_TAKEN,
        false => crate::records::NAME_FREE,
    }
}

/// What a [`ReadKind::Brought`] read of the item `name` keeps of the ways in which `home`'s header lets it be written, all of them in their order,
/// since a text may hold a later one where a variable hides the best. And of whether `home` lets it be used in operator
/// form everywhere in the file, and with which fixity if it has one: the parentheses around an operand hang on the levels. And of which of the ways are the
/// item's own. And of the path for its whole name, if its library is mounted at one.
fn brought_hash(name: &str, home: &antt_text::show::Home) -> Digest {
    let operator = home.in_operator_form(name);
    let mounted = home.mounts.in_a_mark(name);
    let shared = home.shares_with_the_header(name);
    let applied = Vec::from_iter(home.ways.at_levels_to(name));
    let plain = !operator && !shared && mounted == name && applied.is_empty();
    // (This read does not know where the item's module ends, so it counts every start at or above the item. That may be more ways than a print
    // can use, and never fewer.)
    let ways = home.ways_to(name, Some(name.len() as u32));
    let written = ways.first().map_or(name.into(), |way| way.text(name));
    // (the two short answers say all only where there is no further way)
    let one_way = ways.len() < 2;
    if written == name && plain {
        return crate::records::NAME_FREE;
    }
    if name
        .strip_suffix(&*written)
        .is_some_and(|before| before.ends_with('.'))
        && !written.contains('.')
        && plain
        && one_way
    {
        return crate::records::NAME_TAKEN;
    }
    let mut h = antt_text::hash::Sha256::new();
    h.update(match operator {
        true => b"antt brought 3",
        false => b"antt brought 1",
    });
    h.update(written.as_bytes());
    for way in ways.iter().skip(1) {
        h.update(&[1]);
        h.update(way.text(name).as_bytes());
    }
    // (Which of the ways the header gives for the item itself. Whoever asks with the name alone goes by those, [`antt_text::show::Home::texts`]: whether a term can be written at a
    // place, say. A way behind a qualifier is there with or without the item's own: `Q.c`, where `c` means two constructors of `Q`'s module, or one.)
    for text in home.texts(name) {
        h.update(&[2]);
        h.update(text.as_bytes());
    }
    if let Some(fixity) = home.fixity(name) {
        h.update(&[0, fixity.assoc as u8]);
        h.update(&fixity.level.to_le_bytes());
    }
    if shared {
        h.update(&[4]);
    }
    if mounted != name {
        h.update(&[3]);
        h.update(mounted.as_bytes());
    }
    for (start, passes) in applied {
        h.update(&[4]);
        h.update(format!("{} {}", start.text, passes.text(&|_| String::new())).as_bytes());
    }
    h.finish()
}

/// The [`ReadKind::Instances`] read, in the parameters of `block` or elsewhere, of the instances that have these stable names and hashes of rows.
pub(crate) fn instances_read(
    block: Option<crate::scope::ModuleId>,
    names: impl Iterator<Item = (Arc<str>, Digest)>,
) -> Read {
    let mut h = antt_text::hash::Sha256::new();
    h.update(b"antt instances 1");
    for (name, row) in names {
        h.update(&(name.len() as u64).to_le_bytes());
        h.update(name.as_bytes());
        h.update(&row.0);
    }
    Read {
        name: block.map_or(String::new(), |it| it.0.to_string()).into(),
        kind: ReadKind::Instances,
        hash: h.finish(),
    }
}

/// The hash a [`ReadKind::ConShared`] read carries for this (sorted) set of other declarations.
fn con_shared_hash(others: &[&str]) -> Digest {
    let mut h = antt_text::hash::Sha256::new();
    h.update(b"antt con-shared 1");
    h.update(&(others.len() as u64).to_le_bytes());
    for o in others {
        h.update(&(o.len() as u64).to_le_bytes());
        h.update(o.as_bytes());
    }
    h.finish()
}

/// Whether a [`ReadKind::ConShared`] read of the constructor with stable name `name` ("<first
/// sort> <constructor>") still holds: the data declarations sharing its kernel name now, except
/// the constructor's own (which need not be installed: it may be the very group being judged),
/// hash to `hash`.
fn con_shared_holds(globals: &antt_terms::Globals, name: &str, hash: Digest) -> bool {
    let Some((sort, con)) = name.split_once(' ') else {
        return false;
    };
    con_shared_now(globals, sort, con) == hash
}

/// The hash that a [`ReadKind::ConShared`] read of the constructor `con` of the declaration whose first sort is `sort`
/// carries now.
pub(crate) fn con_shared_now(globals: &antt_terms::Globals, sort: &str, con: &str) -> Digest {
    let mut others: Vec<Arc<str>> = globals
        .cons_named(con)
        .iter()
        .filter_map(|k| globals.data(k.data).map(|d| Arc::clone(&d.sorts[0].name)))
        .filter(|s| **s != *sort)
        .collect();
    others.sort();
    others.dedup();
    let others: Vec<&str> = others.iter().map(|s| &**s).collect();
    con_shared_hash(&others)
}

/// A global's name that stays the same from run to run (ids do not): the kernel's,
/// module-qualified (a constructor's with its declaration's first sort); for one the kernel did not
/// admit, the table's own, BARE. Cache keys and recorded reads go by [`row_name`], which
/// differs for such a row. This one is for the export hash, where the bare name is meant: qualified,
/// a rejected `x` would hash there as the admitted `M.x` does.
pub fn stable_name(
    table: &crate::elab::Table,
    globals: &antt_terms::Globals,
    g: crate::ast::GlobalId,
) -> String {
    use crate::elab::KernelRef;
    let gl = table.whether_it_waits_or_not(g);
    match gl.kernel {
        KernelRef::Waiting(n) => table.waiting(n).name.to_string(),
        KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => globals
            .def(d)
            .map(|x| x.name.to_string())
            .unwrap_or_else(|| gl.name.clone()),
        KernelRef::Sort(sr) => globals
            .data(sr.data)
            .map(|d| d.sorts[sr.sort as usize].name.to_string())
            .unwrap_or_else(|| gl.name.clone()),
        // a constructor's kernel name is not qualified by its sort, and two sorts of one module
        // may share a constructor spelling: qualify it here so the name identifies the row (a
        // space cannot occur in a name, so the pair is unambiguous)
        KernelRef::Con(c) => globals
            .data(c.data)
            .map(|d| format!("{} {}", d.sorts[0].name, d.cons[c.con as usize].name))
            .unwrap_or_else(|| gl.name.clone()),
        KernelRef::Record(r) => globals
            .record(r)
            .map(|x| x.name.to_string())
            .unwrap_or_else(|| gl.name.clone()),
        // (a set or a tactic has no kernel name: its own under its module's prefix, as the kernel would have named it)
        KernelRef::Set | KernelRef::Tactic(_) => {
            format!("{}{}", gl.home.as_deref().unwrap_or(""), gl.name)
        }
        KernelRef::Unadmitted => gl.name.clone(),
    }
}

/// The name by which cache keys and recorded reads refer to a row: [`stable_name`], except for a row
/// the kernel did not admit, whose name is made here. A function of the table's rows and the
/// kernel's item.
/// ([`crate::elab::Table::stable_name`] keeps the answer.)
pub(crate) fn row_name(
    table: &crate::elab::Table,
    globals: &antt_terms::Globals,
    g: crate::ast::GlobalId,
) -> Arc<str> {
    use crate::elab::KernelRef;
    let gl = table.whether_it_waits_or_not(g);
    match gl.kernel {
        // a global the kernel did not admit: its name under the module that declared it, a
        // constructor's and a field's told apart by their sort and record: `M.x`, `M.D c`, `M.R .f` (not `M.R.f`: a record that is refused may be spelled like a child, which has items so named)
        // (docs/parallelism.md, "The third step", says what that keeps apart). It is made here and
        // not when the row is filled: under an admitted record, a field whose projection the
        // kernel refused is such a row, and it is renamed `R.f` after its fill.
        KernelRef::Unadmitted => {
            let prefix = gl.home.as_deref().unwrap_or("");
            match gl.kind {
                crate::scope::GlobalKind::Con { sort } => {
                    format!("{prefix}{} {}", table.get(sort).name, gl.name).into()
                }
                crate::scope::GlobalKind::Field { record, .. } => {
                    // (no declared name holds a `.`: what follows the last is the field's own)
                    let field = gl.name.rsplit('.').next().unwrap_or(&gl.name);
                    format!("{prefix}{} .{field}", table.get(record).name).into()
                }
                _ => format!("{prefix}{}", gl.name).into(),
            }
        }
        // (the kernel's own copy of the name)
        KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d)
            if let Some(def) = globals.def(d) =>
        {
            Arc::clone(&def.name)
        }
        _ => stable_name(table, globals, g).into(),
    }
}

/// Stable name → row, over the whole table: the reuse rule's validity check looks recorded reads up
/// by name. The session's: carried across the modules of an import graph with the table (the checked
/// file and an entry begin an empty one, and take every row in again). Brought up to date when a
/// look-up is about to be made ([`NameIndex::catch_up`]), never from inside a task.
#[derive(Debug, Default)]
pub struct NameIndex {
    by_name: crate::hash::Map<Arc<str>, crate::ast::GlobalId>,
    /// the table's cells below this have been looked at
    upto: usize,
    /// those of them that were declared and not yet filled: looked at again once the table lists them as filled
    unfilled: std::collections::BTreeSet<crate::ast::GlobalId>,
    /// how much of that list has been read ([`crate::elab::Table::fills`])
    fills: (usize, u64),
    /// those that the list has and that were not filled where the table stood
    hidden: Vec<crate::ast::GlobalId>,
    /// the rows that were set aside for all threads, and the first id of the table's own part
    below: Option<(Arc<crate::elab::Common>, u32)>,
    /// for the rows on the shelves
    all: Option<Arc<crate::elab::Common>>,
}

impl NameIndex {
    /// Take in the rows filled since the last time. Of two rows with one name the one with the
    /// higher id is found, whichever was filled first.
    pub fn catch_up(&mut self, table: &crate::elab::Table, globals: &antt_terms::Globals) {
        if let Some(first) = table.names_below_are_indexed(globals)
            && self.below.as_ref().is_none_or(|it| it.1 != first)
        {
            *self = NameIndex {
                upto: first as usize,
                below: Some((Arc::clone(&table.common), first)),
                ..NameIndex::default()
            };
        }
        (self.all).get_or_insert_with(|| Arc::clone(&table.common));
        let new = (self.upto..table.len()).map(|i| crate::ast::GlobalId(i as u32));
        self.unfilled.extend(new);
        let (fills, list) = table.fills();
        let (read, hidden) = match list == self.fills.1 {
            true => (self.fills.0, std::mem::take(&mut self.hidden)),
            false => Default::default(),
        };
        self.hidden.clear();
        // (nobody learns anything of a row here)
        let looks = table.promised_looks();
        for &g in hidden.iter().chain(&fills[read..]) {
            if !self.unfilled.contains(&g) {
                continue;
            }
            if table.filled(g).is_none() {
                self.hidden.push(g);
                continue;
            }
            self.unfilled.remove(&g);
            let found = (self.by_name)
                .entry(table.stable_name(globals, g))
                .or_insert(g);
            *found = (*found).max(g);
        }
        table.promised_looks_are(looks);
        (self.upto, self.fills) = (table.len(), (fills.len(), list));
    }

    /// The row with this stable name, among those taken in.
    pub fn get(&self, name: &str) -> Option<crate::ast::GlobalId> {
        (self.by_name.get(name).copied())
            .or_else(|| self.below.as_ref()?.0.named(name))
            .or_else(|| self.all.as_ref()?.shelved(name))
    }

    /// Forget the rows from `first` on: for a caller that cuts the table back to `first` (a failed
    /// install's rollback), so that an id given out again is not found under a dropped row's name.
    pub fn truncate(&mut self, first: usize) {
        self.by_name.retain(|_, g| (g.0 as usize) < first);
        self.unfilled.split_off(&crate::ast::GlobalId(first as u32));
        self.upto = self.upto.min(first);
    }
}

#[cfg(test)]
thread_local! {
    /// A fault for a test to plant: no read is found stale, so a record or a checked file is used whatever has become of what it read. That is
    /// so of a group's record ([`first_stale_read`]) and, in `session.rs`, of a checked file on both roads on which its reads are judged: in
    /// the session and apart from it. What else a file is held to, such as the hashes of the tables that it took whole, is still asked. A test that holds a cached check to a fresh one must fail under it
    /// (`tests/edits.rs`, `tests/filled.rs`).
    pub(crate) static NO_READ_IS_ASKED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Whether every recorded read still reads the same in THIS session — the validity half of the
/// reuse rule: a `Scope` read holds when a global of that stable name
/// is visible with the same interface-record hash; an `Iface`/`Body` read when the kernel has an
/// item of that name with the same interface/body hash; a `ConShared` read when the same other
/// declarations share the constructor's name; a `NameTaken` read when a kernel item of that
/// exact name exists, or not, as recorded; a `ModuleNamed` read when some item's name begins
/// with that name and a dot, or not, as recorded. `lookup` finds a global by stable name
/// ([`NameIndex::get`], after [`NameIndex::catch_up`]). Returns the
/// first read that fails, for the cache-debug line, or `None` when all hold.
///
/// A [`ReadKind::Standing`] read holds while the definitions that it names still stand in its order: by rank, and within one
/// rank in the order of admission ([`out_of_order`]).
///
/// (A test can switch it off, to see whether it would notice: [`NO_READ_IS_ASKED`].)
///
/// WHEN IT MAY BE CALLED. It asks [`crate::elab::Table::rhash`] of every row that `lookup` finds, and
/// that answer is kept, for the recorder too. So no row that `lookup` can find may be one whose
/// interface record is still to change: call it once the prelude is done, between top-level
/// groups or between modules, not while a group is being admitted.
pub fn first_stale_read<'r>(
    reads: &'r [Read],
    lookup: &dyn Fn(&str) -> Option<crate::ast::GlobalId>,
    table: &crate::elab::Table,
    globals: &antt_terms::Globals,
) -> Option<&'r Read> {
    use antt_terms::globals::{DataName, DefBody};
    #[cfg(test)]
    if NO_READ_IS_ASKED.get() {
        return None;
    }
    // an item's current interface hash by kernel name: a definition's, else a data declaration's
    // (named by any of its sorts, as the kernel's trace names it by its first) or a record's
    let hashes = table.hashes(globals);
    let iface_now = |name: &str| -> Option<Digest> {
        if let Some(d) = globals.lookup(name) {
            return hashes.iface_hash(d);
        }
        match globals.lookup_data(name)? {
            DataName::Sort(s) => hashes.data_hash(s.data),
            DataName::Record(r) => hashes.record_hash(r),
        }
    };
    reads.iter().find(|r| {
        let holds = match r.kind {
            // (the row's own memo: see WHEN IT MAY BE CALLED. Both callers look names up among
            // FILLED rows. One runs before a module is loaded. The other runs before a group is admitted)
            ReadKind::Scope => lookup(&r.name).is_some_and(|g| table.rhash(globals, g) == r.hash),
            ReadKind::Iface => iface_now(&r.name) == Some(r.hash),
            ReadKind::Body => globals
                .lookup(&r.name)
                // (a body that a part left out reads as nothing)
                .filter(|d| globals.def(*d).is_some_and(|d| d.body != DefBody::Withheld))
                .and_then(|d| hashes.body_hash(d))
                .is_some_and(|now| now == r.hash),
            ReadKind::ConShared => con_shared_holds(globals, &r.name, r.hash),
            ReadKind::NameTaken => {
                table.name_taken(globals, &r.name) == (r.hash == crate::records::NAME_TAKEN)
            }
            ReadKind::ModuleNamed => {
                table.module_named(globals, &r.name) == (r.hash == crate::records::NAME_TAKEN)
            }
            ReadKind::Standing => out_of_order(&r.name, standing_in(globals)).is_none(),
            // (The second question is put only if it was put when the read was made. Whether it is put goes by the ways that the first hash holds,
            // and by the names in view at the place, which are the text's.)
            ReadKind::Brought => {
                let brought = brought_hash(&r.name, &table.home);
                let asked_so = || table.as_asked(globals, r.name.trim_end_matches('.')) == *r.name;
                brought == r.hash
                    || with_what_lies_out_of_reach(
                        brought,
                        &r.name,
                        table.out_of_reach_again(&r.name).as_ref(),
                    ) == r.hash
                        && asked_so()
            }
            #[expect(
                clippy::disallowed_methods,
                reason = "the cache's own code: it puts a recorded question again"
            )]
            ReadKind::HeaderBrings => {
                let (of, word) = OfTheHeader::asked_by(&r.name);
                taken_or_free(table.header_says(of, word)) == r.hash
            }
            #[expect(
                clippy::disallowed_methods,
                reason = "the cache's own code: it puts a recorded question again"
            )]
            ReadKind::BeginsAPath => taken_or_free(table.begins_a_path(&r.name)) == r.hash,
            // (Of another module's table, which is not to be had here: whoever holds the tables judges such a read, and hands none
            // in. One that came this far is taken for stale, which costs time and no verdict.)
            ReadKind::Named => false,
            // (likewise: the checking loop judges it, which keeps what each item rests on)
            ReadKind::RestsOn => false,
            ReadKind::Instances => table.instances_in_scope.contains(r),
            ReadKind::Entails => (globals.lookup(&r.name).and_then(|d| hashes.entailed(d)))
                .is_some_and(|long| hashes.entailed_hash(&long) == r.hash),
        };
        !holds
    })
}

/// Of the definitions `names` (with a space between: a [`ReadKind::Standing`] read's), the first two neighbors that do not
/// stand in that order by `place`, or of which one has no place. `None`: the read holds. (Such a read names two or more:
/// of one name nothing is asked.)
pub fn out_of_order<K: PartialOrd>(
    names: &str,
    place: impl Fn(&str) -> Option<K>,
) -> Option<(&str, &str)> {
    // (each name's place is asked for once)
    let mut names = names.split(' ');
    let mut before = names.next().map(|a| (a, place(a)))?;
    for b in names {
        let at = place(b);
        if !matches!((&before.1, &at), (Some(a), Some(b)) if a < b) {
            return Some((before.0, b));
        }
        before = (b, at);
    }
    None
}

/// Where a definition stands in the session, for [`out_of_order`]: conversion unfolds first, of two, the one that stands
/// higher by this.
pub fn standing_in(globals: &antt_terms::Globals) -> impl Fn(&str) -> Option<(u128, u32)> + '_ {
    |d| {
        let id = globals.lookup(d)?;
        Some((globals.def(id)?.unfold_rank, id.0))
    }
}

#[cfg(test)]
mod probe_tests {
    use super::{Recorder, first_stale_read};
    use crate::elab::OfTheHeader::{Brings, InAPattern};
    use crate::elab::{HeaderSays, OfTheHeader};
    use crate::records::ReadKind;

    /// The display's probe is recorded with its answer. And a read "is there a module `Nat`" that says NO, as a checked file has of a
    /// qualifier of its header, goes stale the moment an item `Nat.x` exists.
    #[test]
    fn a_read_that_no_module_has_the_name_goes_stale_when_a_module_arrives() {
        antt_terms::with_large_stack(|_| {
            let mut globals = crate::session::kernel::judged(antt_terms::Globals::on(
                antt_terms::StackBudget::UNLIMITED,
            ));
            let rec = Recorder::enabled();
            let table = crate::elab::Table::default();
            assert!(!rec.name_taken((&table, &globals), "Nat"));
            let mut reads = rec.seal(&[], &table, &globals).to_vec();
            let kinds: Vec<(String, ReadKind)> =
                reads.iter().map(|r| (r.name.to_string(), r.kind)).collect();
            assert_eq!(kinds, [("Nat".to_string(), ReadKind::NameTaken)]);
            reads.push(crate::records::Read {
                kind: ReadKind::ModuleNamed,
                name: "Nat".into(),
                hash: crate::records::NAME_FREE,
            });
            let lookup = |_: &str| None;
            assert!(first_stale_read(&reads, &lookup, &table, &globals).is_none());
            // a module `Nat` arrives: an item `Nat.x`
            let (ty, body) = {
                let ts = globals.terms();
                let ty_of = |n: u32| {
                    let l = ts.level(antt_terms::level::Level::constant(n));
                    ts.add(antt_terms::syntax::Tm::Type(l))
                };
                (ty_of(1), ty_of(0))
            };
            globals
                .add_definition("Nat.x", &[], ty, body)
                .expect("Nat.x : Type 1 admitted");
            let stale = first_stale_read(&reads, &lookup, &table, &globals).expect("stale now");
            assert_eq!((&*stale.name, stale.kind), ("Nat", ReadKind::ModuleNamed));
        });
    }

    /// After the kernel has stopped at a limit, a later refusal of the group is kept only if a file states that limit.
    #[test]
    fn a_stop_of_the_kernel_at_the_stack_keeps_no_refusal() {
        use antt_terms::store::Resource::{Stack, StoreBytes};
        antt_terms::with_large_stack(|_| {
            let globals = antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED);
            let digests = antt_text::digest::Digests::default();
            let keeps = [Stack, StoreBytes].map(|limit| {
                let mut stop = antt_terms::Error::new(antt_terms::ErrorKind::ResourceLimit, "");
                stop.limit = Some(limit);
                let mut rec = Recorder::keeping_a_refusal(true);
                rec.refused(digests.of(&globals), &stop, std::iter::empty(), |_| false);
                rec.take_for_words().is_some()
            });
            assert_eq!(keeps, [false, true]);
        });
    }

    /// A constructor that is printed is a read of its declaration, besides the fact of who shares its name.
    #[test]
    fn a_printed_constructor_is_a_read_of_its_declaration() {
        antt_terms::with_large_stack(|_| {
            use antt_terms::syntax::{ConRef, Tm};
            let mut session =
                crate::session::kernel::core_session(antt_terms::StackBudget::UNLIMITED);
            (session.load("data N : Type 0 where\n  z : N\n  s : N → N\n")).expect("a data type");
            let [antt_text::Item::Data(data)] = *session.items() else {
                panic!("one data type")
            };
            let (globals, rec) = (session.globals(), Recorder::enabled());
            let ts = globals.terms();
            rec.printed(
                antt_text::digest::Digests::default().of(globals),
                globals,
                &antt_text::show::Home::default(),
                ts.add(Tm::Con(ConRef { data, con: 0 }, ts.args(&[]))),
            );
            let kinds: Vec<(String, ReadKind)> =
                (rec.seal(&[], &Default::default(), globals).iter())
                    .map(|r| (r.name.to_string(), r.kind))
                    .collect();
            assert!(kinds.contains(&("N".into(), ReadKind::Iface)), "{kinds:?}");
            assert!(
                kinds.contains(&("N z".into(), ReadKind::ConShared)),
                "{kinds:?}"
            );
            // (with no module set nothing can be brought, and nothing is asked)
            assert!(kinds.iter().all(|k| k.1 != ReadKind::Brought), "{kinds:?}");
        });
    }

    /// Each kind of node that holds an item of another module is a question how the file's header lets that item be written,
    /// with its answer. An item of the reader's own module is none.
    #[test]
    fn a_printed_item_of_another_module_is_a_question_to_the_header() {
        antt_terms::with_large_stack(|_| {
            use antt_terms::syntax::{ConRef, SortRef, Tm};
            let mut session =
                crate::session::kernel::core_session(antt_terms::StackBudget::UNLIMITED);
            (session.load(
                "data N : Type 0 where\n  z : N\n\nrecord R : Type 0 where\n  f : N\n\n\"L.d\" : N\n\"L.d\" = z\n\n\"M.own\" : N\n\"M.own\" = z\n",
            ))
            .expect("four items");
            let [
                antt_text::Item::Data(data),
                antt_text::Item::Record(record),
                antt_text::Item::Def(def),
                antt_text::Item::Def(own),
            ] = *session.items()
            else {
                panic!("a data type, a record, two definitions")
            };
            let globals = session.globals();
            let ts = globals.terms();
            let none = ts.level_args(&[]);
            let sort = SortRef { data, sort: 0 };
            let home = antt_text::show::Home {
                prefix: "M.".into(),
                ways: antt_text::show::Ways::new(vec![antt_text::show::Start {
                    node: "L.d".into(),
                    text: "d".into(),
                    module: false,
                }]),
                ..Default::default()
            };
            let asked = |t| {
                let rec = Recorder::enabled();
                let kept = antt_text::digest::Digests::default();
                rec.printed(kept.of(globals), globals, &home, ts.add(t));
                (rec.seal(&[], &Default::default(), globals).iter())
                    .filter(|r| r.kind == ReadKind::Brought)
                    .map(|r| (r.name.to_string(), r.hash == crate::records::NAME_TAKEN))
                    .collect::<Vec<_>>()
            };
            let (yes, no) = (
                |n: &str| (n.to_string(), true),
                |n: &str| (n.to_string(), false),
            );
            assert_eq!(asked(Tm::Def(def, none)), [yes("L.d")]);
            assert_eq!(asked(Tm::CofSym(def)), [yes("L.d")]);
            assert_eq!(asked(Tm::DataTy(sort, none)), [no("N")]);
            // (an eliminator is printed with a case for each constructor)
            assert_eq!(asked(Tm::Elim(sort, none)), [no("N"), no("z")]);
            assert_eq!(asked(Tm::RecordTy(record, none)), [no("R")]);
            // (a constructor's own name, and its sort's, behind which it is written if others share its name)
            let con = ConRef { data, con: 0 };
            assert_eq!(asked(Tm::Con(con, ts.args(&[]))), [no("N"), no("z")]);
            assert_eq!(asked(Tm::PathCon(con, none)), [no("N"), no("z")]);
            assert!(asked(Tm::Def(own, none)).is_empty());
        });
    }

    /// An eliminator over a `mutual` block is printed with the cases of every type of the block, and a constructor whose name others share
    /// is written behind its own type's name, `F.nil`. So the header is asked about each constructor's type, and not about the eliminated type alone: or a
    /// saved print would go stale when `F` leaves the `use` line.
    #[test]
    fn a_printed_eliminator_over_a_block_asks_how_each_constructors_own_type_is_written() {
        antt_terms::with_large_stack(|_| {
            use antt_terms::syntax::{SortRef, Tm};
            let mut session =
                crate::session::kernel::core_session(antt_terms::StackBudget::UNLIMITED);
            (session.load("data T : Type 0 | F : Type 0 where\n  leaf : T\n  nil : F\n"))
                .expect("a block of two types");
            let [antt_text::Item::Data(data)] = *session.items() else {
                panic!("one declaration")
            };
            let globals = session.globals();
            let ts = globals.terms();
            let home = antt_text::show::Home {
                prefix: "M.".into(),
                ..Default::default()
            };
            let rec = Recorder::enabled();
            let kept = antt_text::digest::Digests::default();
            let over_t = Tm::Elim(SortRef { data, sort: 0 }, ts.level_args(&[]));
            rec.printed(kept.of(globals), globals, &home, ts.add(over_t));
            let mut asked: Vec<String> = (rec.seal(&[], &Default::default(), globals).iter())
                .filter(|r| r.kind == ReadKind::Brought)
                .map(|r| r.name.to_string())
                .collect();
            asked.sort();
            assert_eq!(asked, ["F", "T", "leaf", "nil"]);
        });
    }

    /// A `Brought` read keeps every way in which the header lets the item be written, in their order: a saved text may hold a later one, where a
    /// variable hides the best.
    #[test]
    fn a_read_of_how_an_item_is_written_keeps_every_way() {
        let home = |texts: &[&str]| antt_text::show::Home {
            prefix: "M.".into(),
            ways: antt_text::show::Ways::new(
                (texts.iter())
                    .map(|text| antt_text::show::Start {
                        node: "L.d".into(),
                        text: (*text).into(),
                        module: false,
                    })
                    .collect(),
            ),
            ..Default::default()
        };
        let hash = |texts: &[&str]| super::brought_hash("L.d", &home(texts));
        assert_eq!(hash(&[]), crate::records::NAME_FREE);
        assert_eq!(hash(&["d"]), crate::records::NAME_TAKEN);
        let distinct = [
            hash(&[]),
            hash(&["d"]),
            hash(&["L.d", "d"]),
            hash(&["d", "Q.d"]),
            hash(&["Q.d"]),
            hash(&["d", "Q.d", "R.d"]),
        ];
        for (i, a) in distinct.iter().enumerate() {
            assert!(distinct[i + 1..].iter().all(|b| a != b), "{i}");
        }
        assert_eq!(hash(&["Q.d", "d"]), hash(&["d", "Q.d"]));
    }

    /// Whether the header brings a spelling is a question with its answer, and the read holds while the answer stands.
    #[test]
    fn whether_the_header_brings_a_spelling_is_a_read_that_holds_while_the_answer_stands() {
        let session = antt_text::Session::on_stack(antt_terms::StackBudget::UNLIMITED);
        let globals = session.globals();
        let under = |prefix: &str, spellings: &[&str]| {
            let mut table = crate::elab::Table::default();
            table.home.prefix = "M.".into();
            table.header_read(HeaderSays {
                spellings: spellings.iter().map(|s| s.to_string()).collect(),
                ..HeaderSays::default()
            });
            table.home.prefix = prefix.into();
            table
        };
        let table = under("M.", &["Q", "h"]);
        let rec = Recorder::enabled();
        let answers = ["h", "Q", "x", "k"].map(|s| rec.header_says_to_show(&table, Brings, s));
        assert_eq!(answers, [true, true, false, false]);
        let reads = rec.seal(&[], &Default::default(), globals);
        let listed: Vec<(&str, bool)> = (reads.iter())
            .map(|r| {
                assert_eq!(r.kind, ReadKind::HeaderBrings);
                (&*r.name, r.hash == crate::records::NAME_TAKEN)
            })
            .collect();
        assert_eq!(
            listed,
            [("Q", true), ("h", true), ("k", false), ("x", false)]
        );
        let stale = |table: &crate::elab::Table| {
            first_stale_read(&reads, &|_| None, table, globals).map(|r| r.name.to_string())
        };
        assert_eq!(stale(&table), None);
        // the line that brought `h` is gone; a line that brings `k` has come
        assert_eq!(stale(&under("M.", &["Q"])).as_deref(), Some("h"));
        assert_eq!(stale(&under("M.", &["Q", "h", "k"])).as_deref(), Some("k"));
        // (what one module's header was read to bring says nothing of the next module)
        assert_eq!(stale(&under("N.", &["Q", "h"])).as_deref(), Some("Q"));
    }

    /// Asked as a pattern reads a spelling, the header counts also where the group in hand binds it, but for a word that is only the first segment of a qualifier.
    /// The question is a read of its own, under its own name, and holds while its answer stands.
    #[test]
    fn as_a_pattern_reads_it_the_header_brings_what_the_group_binds_too() {
        let session = antt_text::Session::on_stack(antt_terms::StackBudget::UNLIMITED);
        let globals = session.globals();
        let under = |spellings: &[&str], qualifiers: &[&str], bound: &[&str]| {
            let owned = |all: &[&str]| all.iter().map(|s| s.to_string()).collect::<Vec<_>>();
            let mut table = crate::elab::Table::default();
            table.home.prefix = "M.".into();
            let (names, plain): (Vec<_>, Vec<_>) = (spellings.iter())
                .map(|it| OfTheHeader::asked_by(it))
                .partition(|it| it.0 != Brings);
            table.header_read(HeaderSays {
                spellings: plain.iter().map(|it| it.1.to_string()).collect(),
                words: names.iter().map(|it| (it.0, it.1.to_string())).collect(),
                ..HeaderSays::default()
            });
            table.header_qualifiers_read(&owned(qualifiers));
            let all = crate::elab::Binds {
                names: owned(bound).into_iter().collect(),
                ..Default::default()
            };
            table.group_binds(&owned(bound), &all);
            table
        };
        let table = under(&["Q", "c", "h"], &["Q"], &["Q", "c"]);
        let rec = Recorder::enabled();
        let in_a_pattern = |s: &str| InAPattern.read_of(s);
        // (bound by the group: an item, a qualifier's first segment; not bound; not brought)
        for (spelling, plainly, as_a_pattern) in [
            ("c", false, true),
            ("Q", false, false),
            ("h", true, true),
            ("x", false, false),
        ] {
            let plain = rec.header_says_to_show(&table, Brings, spelling);
            let pattern = rec.header_says_to_show(&table, InAPattern, spelling);
            assert_eq!((plain, pattern), (plainly, as_a_pattern), "{spelling}");
        }
        let reads = rec.seal(&[], &Default::default(), globals);
        let stale = |table: &crate::elab::Table| {
            first_stale_read(&reads, &|_| None, table, globals).map(|r| r.name.to_string())
        };
        assert_eq!(stale(&table), None);
        // the line that brought `c` is gone: only the question that a pattern asks has another answer
        let gone = under(&["Q", "h"], &["Q"], &["Q", "c"]);
        assert_eq!(stale(&gone), Some(in_a_pattern("c")));
        // `c` is now what a qualifier begins with
        let qualifier = under(&["Q", "c", "h"], &["Q", "c"], &["Q", "c"]);
        assert_eq!(stale(&qualifier), Some(in_a_pattern("c")));
        // `Prim` is always what a qualifier begins with, and the one word under which a line can bring an item as well: then it counts
        let prim = crate::session::PRIM_MODULE_NAME;
        let qualifier_alone = under(&[prim], &[prim], &[prim]);
        let an_item_too = under(&[prim, "Q", "a name: Prim"], &[prim, "Q"], &[prim, "Q"]);
        let rec = Recorder::enabled();
        assert!(!rec.header_says_to_show(&qualifier_alone, Brings, prim));
        assert!(!rec.header_says_to_show(&qualifier_alone, InAPattern, prim));
        let reads = rec.seal(&[], &Default::default(), globals);
        let stale = |table: &crate::elab::Table| {
            first_stale_read(&reads, &|_| None, table, globals).map(|r| r.name.to_string())
        };
        assert_eq!(stale(&qualifier_alone), None);
        assert_eq!(stale(&an_item_too), Some(in_a_pattern(prim)));
        // (another qualifier's first segment is still spared under this header)
        assert!(!Recorder::enabled().header_says_to_show(&an_item_too, InAPattern, "Q"));
    }
}
