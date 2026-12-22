// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The instances that have been met, and which of them each one calls.

ghost {
  from Rattle.specializer.specs.Internal.Ids use
    AreBelow, EndBelow, JoinBelow, LeadToOwn, VisitBelow
};
ghost { from native.List use get_elem? as slice_get, set };

mod constants;
mod exploring;
pub(crate) mod reads;

use crate::code::Code;
use crate::finish::Visit;
use crate::library::Hint;
use crate::policy::Policy;
use crate::policy::survey::Survey;
use crate::table::{EMPTY, NONE, Span, Table};
use crate::terms::TermId;
use base::{ItemId, Name};
pub(crate) use exploring::{
    add_record, explore, find_calls, instance_of, is_leaf, is_too_deep, item_of, name_of,
    origin_of, read_template, record_of, template_for, template_of,
};
use mir::{PackedDeclaration, PackedFunction};
use mir_library::Reader;

pub type RecordId = u32;

/// How many records there is room for at first.
const ROOM: usize = 256;

/// What all of a function's instances have in common.
#[derive(Clone, Copy)]
pub struct Template {
    pub is_read: bool,
    /// An index into `codes`, or `NONE`.
    pub code: u32,
    /// Its calls, in `sites`.
    pub sites: Span,
    pub price: u32,
    pub parameter_count: u32,
    pub hint: Hint,
    pub is_small: bool,
    pub has_loop: bool,
    /// Whether any of its leaves may be an `Other`.
    pub has_others: bool,
    /// A call with no operands may decide which others are made.
    pub has_guard: bool,
    pub takes_nothing: bool,
    /// Whether each crate makes its own copies of it. Otherwise it has fuel of its own.
    pub is_copied: bool,
    /// It is plain, and a crate below has compiled it.
    pub is_below: bool,
    /// It only reads a trait's constant. Its code then has the terms, and no body.
    pub reader: Option<Reader>,
}

pub const UNREAD: Template = Template {
    is_read: false,
    code: NONE,
    sites: EMPTY,
    price: 0,
    parameter_count: 0,
    hint: Hint::Unmarked,
    is_small: false,
    has_loop: false,
    has_others: true,
    has_guard: false,
    takes_nothing: false,
    is_copied: false,
    is_below: false,
    reader: None,
};

/// What the code so far relies on.
#[derive(Clone, Copy)]
pub enum Read<'a> {
    Function(&'a PackedFunction),
    /// Its first value.
    Static(&'a PackedDeclaration),
}

/// The library's function that a record comes from.
#[derive(Clone, Copy)]
pub struct Origin<'a> {
    pub id: ItemId,
    pub name: &'a Name,
}

#[derive(Clone, Copy)]
pub struct Edge {
    pub callee: RecordId,
    /// What the call runs: the callee, a private copy of it, or its shared code.
    pub target: RecordId,
    /// How many loops are around the call.
    pub loops: u32,
}

#[derive(Clone, Copy)]
pub struct Record {
    pub term: TermId,
    /// The function at its arguments, or the witness, that the term stands for.
    pub instance: TermId,
    pub is_copied: bool,
    pub is_explored: bool,
    /// Its function has been decoded, and each of its terms has a value, in `evaluated`.
    pub is_usable: bool,
    pub values: Span,
    /// A small function's finished code.
    pub code: u32,
    pub is_queued: bool,
    /// It reads a constant, and its code returns the value.
    pub is_fixed: bool,
}

pub const BLANK: Record = Record {
    term: NONE,
    instance: NONE,
    is_copied: false,
    is_explored: false,
    is_usable: false,
    values: EMPTY,
    code: NONE,
    is_queued: false,
    is_fixed: false,
};

/// What has been chosen for a record. None of it can make code wrong.
#[derive(Clone, Copy)]
pub struct Plan {
    /// It is 0 unless this crate can make a copy.
    pub price: u32,
    pub is_small: bool,
    pub has_guard: bool,
    pub is_tried: bool,
    pub takes_nothing: bool,
    /// A bit for each of its first edges, if walking it drops those calls.
    pub dropped: u64,
    /// Each guard that it reaches has been tried.
    pub is_combed: bool,
    pub edges: Span,
    /// Its size with its frame, or `NONE` if it is never inlined.
    pub cost: u32,
    /// The same with all its callees inlined, or `NONE` if a call that returns would be left.
    pub whole_cost: u32,
    /// While its cycle of calls isn't finished, the least position in `open` that it reaches.
    pub reaches: u32,
    /// The first member that was taken out of its cycle of small functions, or `NONE`.
    pub cycle: RecordId,
    /// How many members have been taken out of cycles that it was in.
    pub breaks: u32,
    /// Whether it is such a member.
    pub is_breaker: bool,
}

impl Plan {
    #[total]
    pub fn awaits_trial(self) -> bool {
        self.has_guard & !self.is_tried
    }

    /// `edge` is the position of one of its edges.
    #[total]
    pub fn drops(self, edge: u32) -> bool {
        let place = edge.wrapping_sub(self.edges.start);
        place < 64 && self.dropped >> place & 1 != 0
    }
}

pub const UNPLANNED: Plan = Plan {
    price: 0,
    is_small: false,
    has_guard: false,
    is_tried: false,
    takes_nothing: false,
    dropped: 0,
    is_combed: false,
    edges: EMPTY,
    cost: NONE,
    whole_cost: NONE,
    reaches: NONE,
    cycle: NONE,
    breaks: 0,
    is_breaker: false,
};

#[derive(Drop)]
pub struct Plans {
    /// One for each record.
    pub all: Table<Plan>,
}

impl Plans {
    #[inline(always)]
    #[total]
    pub fn get(&self, id: RecordId) -> Plan
        requires { id < length self.now.all }
        ensures { slice_get self.now.all id ≡ Some result }
    {
        self.all.item(id)
    }

    #[inline(always)]
    #[total]
    pub fn set(&mut self, id: RecordId, plan: Plan)
        requires { id < length self.old.all }
        ensures count { length self.new.all ≡ length self.old.all }
        ensures items { self.new.all ≡ set self.old.all id plan }
    {
        self.all.put(id, plan);
    }
}

#[derive(Drop)]
pub struct Graph<'a> {
    pub crate_id: ItemId,
    pub policy: Policy,
    pub read: Vec<(ItemId, Read<'a>)>,
    pub templates: Table<Template>,
    pub codes: Table<Code>,
    /// For each code, the name of its function.
    pub names: Table<&'a Name>,
    pub records: Table<Record>,
    pub evaluated: Table<TermId>,
    pub plans: Plans,
    pub edges: Table<Edge>,
    /// For each record, the latest edge to it that exploring has added, or `NONE`.
    pub links: Table<u32>,
    /// For each record, what a call of it runs in the function that is walked.
    pub targets: Table<RecordId>,
    /// While targets are chosen, the same for each instance that is bought, and `NONE` for others.
    pub bought: Table<RecordId>,
    /// The small functions whose callees are being finished.
    pub visits: Table<Visit>,
    /// The small functions whose cycles of calls aren't finished.
    pub open: Table<RecordId>,
    /// The instances that have been named, and not yet handed out.
    pub queue: Table<RecordId>,
    /// The functions that have yet to shop for exposed callees.
    pub buyers: Table<RecordId>,
    /// For each record, the function that it belongs to, if it is a private copy.
    pub owners: Table<Option<Origin<'a>>>,
    pub survey: Survey,
    ghost planned: { length plans.all ≡ length records },
    ghost has_targets: { length targets ≡ length records },
    ghost targeted: { AreBelow targets (length records) },
    ghost joined: { JoinBelow edges (length records) },
    ghost visited: { VisitBelow visits (length records) },
    ghost queued: { AreBelow queue (length records) },
    ghost opened: { AreBelow «open» (length records) },
    ghost buying: { AreBelow buyers (length records) },
    ghost has_bought: { length bought ≡ length records },
    ghost spanned: { EndBelow plans.all (length edges) },
    ghost has_names: { length names ≡ length codes },
    ghost has_owners: { length owners ≡ length records },
    ghost has_links: { length links ≡ length records },
    ghost linked: { LeadToOwn links edges },
    ghost surveyed: { length survey.marks ≤ length records },
}

impl<'a> Graph<'a> {
    ghost { from Rattle.specializer.specs.Internal.Results use IsNewGraph };

    #[never_panics]
    pub fn new(crate_id: ItemId, policy: Policy) -> Self
        ensures { IsNewGraph result }
    {
        Graph {
            crate_id,
            policy,
            read: Vec::new(),
            templates: Table::with_capacity(2 * ROOM),
            codes: Table::with_capacity(ROOM),
            names: Table::with_capacity(ROOM),
            records: Table::with_capacity(ROOM),
            evaluated: Table::new(),
            plans: Plans { all: Table::new() },
            edges: Table::new(),
            links: Table::new(),
            targets: Table::new(),
            bought: Table::new(),
            visits: Table::new(),
            open: Table::new(),
            queue: Table::new(),
            buyers: Table::new(),
            owners: Table::with_capacity(ROOM),
            survey: Survey::new(),
        }
    }

    #[inline(always)]
    #[total]
    pub fn plan(&self, id: RecordId) -> Plan
        requires { id < length self.now.records }
        ensures { result.edges.start + result.edges.len ≤ length self.now.edges }
    {
        self.plans.get(id)
    }

    /// A plan's edges are found by their positions.
    #[inline(always)]
    #[total]
    pub fn edge(&self, index: u32) -> Edge
        requires { index < length self.now.edges }
        ensures found { slice_get self.now.edges index ≡ Some result }
        ensures ends {
            (result.callee < length self.now.records) × (result.target < length self.now.records)
        }
    {
        self.edges.item(index)
    }
}
