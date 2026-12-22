// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the compiler has to know of another item's contract, besides its definitions' names.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };
ghost { from Rattle.statements.specs.Formats.Summary use format as format_of_Summary };
ghost { from Rattle.statements.specs.Formats.SummaryGhost use format as format_of_Ghost };
ghost { from Rattle.statements.specs.Formats.SummaryWording use format as format_of_Wording };
ghost { use Rattle.statements.specs.Summary as spec };

use crate::{Library, Located};
use base::{IdVec, ItemId, Name};
use encoding::{DecodeError, Decoder, Encode, Encoder};
use std::collections::BTreeMap;
use std::marker::Model;
use types::FullName;

/// What a function inherits from its crate, or a closure from its function.
#[derive(Clone, Copy)]
pub struct Marks {
    pub is_total: bool,
    /// The same, for all but the functions whose bodies are written.
    pub derives_are_total: bool,
    pub never_panics: bool,
    pub is_unconfined: bool,
}

impl Marks {
    /// It calls nothing.
    pub const OF_UPCAST: Marks = Marks {
        is_total: true,
        derives_are_total: true,
        never_panics: true,
        is_unconfined: false,
    };

    /// Those that apply to an item. A method that an impl inherits promises no more than the default does,
    /// and one that calls through a `dyn` promises nothing. A macro writes a derived `Debug`, so its
    /// syntax lacks its type's `#[partial]`.
    pub fn of(self, located: &Located<'_>, derived_debugs: &BTreeMap<ItemId, bool>) -> Marks {
        let item = located.item;
        let (items, id) = (item.items().get(), item.id());
        let is_own = items.inherited_default(id).is_none() && items.forwarded_method(id).is_none();
        let is_written = located.has_written_body() && !derived_debugs.contains_key(&id);
        let is_partial = matches!(derived_debugs.get(&id), Some(true));
        Marks {
            is_total: (self.is_total || self.derives_are_total && !is_written)
                && is_own
                && !is_partial,
            derives_are_total: self.derives_are_total,
            never_panics: self.never_panics && is_own,
            is_unconfined: self.is_unconfined
                || located.names_unconfined && located.is_unwritten_method(),
        }
    }
}

impl Marks {
    /// A foreign function's contract is assumed, so it claims only what is written on the function.
    pub(crate) fn inherited_by(self, item: &types::Item) -> Marks {
        if item.is_foreign_function() {
            self.without_promises()
        } else {
            self
        }
    }

    pub(crate) fn without_promises(self) -> Marks {
        Marks {
            is_total: false,
            derives_are_total: false,
            never_panics: false,
            is_unconfined: self.is_unconfined,
        }
    }
}

#[derive(Clone, Drop)]
pub struct Summary {
    /// Whether other crates can reach it.
    pub is_exported: bool,
    /// Whether it claims to end at any arguments.
    pub may_be_total: bool,
    /// Whether it or its crate is marked `total`, which gives both guarantees their defaults.
    pub is_marked_total: bool,
    /// Whether either is marked `total` or `never_panics`, which gives `panics_only_if` its default.
    pub never_panics: bool,
    pub has_requires: bool,
    pub has_ensures: bool,
    /// Whether it is an `async fn`, or a method of its future, and has a written `ensures` or `canceled`.
    pub has_promise: bool,
    pub has_canceled: bool,
    /// Whether `total_if` or `panics_only_if` is written.
    pub has_guarantees: bool,
    /// Whether `f-defaults` exists.
    pub keeps_defaults: bool,
    pub has_starred: bool,
    /// No statement depends on this.
    pub has_starred_requires: bool,
    /// These three say whether `f-rows`, `f-locking` and `f-io-contract` exist.
    pub has_rows: bool,
    pub is_locking: bool,
    pub has_io: bool,
    /// Whether its spec is `acquiring`, so that `f-debt` is of its result and not of its parameters.
    pub acquires: bool,
    /// Whether `f-contract` is claimed as it stands. It isn't for a locking function, or for an unsafe
    /// one that has only rows.
    pub is_plain: bool,
    /// Whether it is marked `unconfined`, or its crate is and it has no clause about IO.
    pub is_unconfined: bool,
    /// Whether a triple of its spec, or of its trait's, gives `f-allows`. Otherwise only panics are limited.
    pub has_limit: bool,
    /// The fields of `f-requires` and `f-ensures`, if they are records. Each has a definition, like `f-ensures-sorted`.
    pub requires_fields: Vec<Name>,
    pub ensures_fields: Vec<Name>,
    /// A trait's ghost members, those whose defaults an impl keeps, or a function's ghost parameters.
    pub ghosts: Vec<Ghost>,
    pub parameters: Vec<Name>,
    /// A function's clauses, or a trait's defaults. Statements read which parts a `spec` gave.
    /// A trait also lists the members that its default bodies rely on.
    pub wordings: Vec<Wording>,
    /// What a thread local or a type `uses`, or the thread locals that a function reaches. See `uses.rt`.
    pub uses: Vec<FullName>,
    /// The clauses that have an author's text, which `is_raised` reads, and the words that `names_bounds` and
    /// `names_a_pointers_flag` ask about. A type may have `reads_ends`.
    pub written: Vec<Name>,
}

pub(crate) const POINTER_FLAG: &str = "is_total";

pub(crate) fn bounds_word(keyword: &str) -> &'static str {
    if keyword == "total_if" {
        "bounds-end"
    } else {
        "bounds-panic"
    }
}

/// What the author wrote for one of a function's definitions, like `ensures` or `ensures-sorted`.
#[derive(Clone, Drop)]
pub struct Wording {
    pub part: Name,
    pub text: Name,
    /// Its parse, if it is one term. A proof reads this, so that no goal depends on spelling.
    pub nodes: IdVec<(), antt::Node>,
}

impl Wording {
    pub(crate) fn of_term(part: &str, text: &str) -> Wording
        panics_only_if { AnttMayPanic }
    {
        Wording {
            part: Name::new(part),
            text: Name::new(&crate::clauses::on_one_line(text)),
            nodes: IdVec::from_vec(antt::parse(text)),
        }
    }

    pub(crate) fn unparsed(part: &str, text: &str) -> Wording {
        Wording {
            part: Name::new(part),
            text: Name::new(text),
            nodes: IdVec::new(),
        }
    }

    pub fn term(&self) -> antt::Part<'_> {
        antt::Part::whole(self.nodes.as_slice())
    }
}

#[derive(Clone, Drop)]
pub struct Ghost {
    pub name: Name,
    pub has_default: bool,
}

impl Model for Summary {
    ghost Value = { spec.Summary };

    ghost Summary = {
        λ is_exported may_be_total is_marked_total never_panics has_requires has_ensures has_promise has_canceled has_guarantees keeps_defaults has_starred has_starred_requires has_rows is_locking has_io acquires is_plain is_unconfined has_limit requires_fields ensures_fields ghosts parameters wordings uses written. record {
          is_exported = is_exported;
          may_be_total = may_be_total;
          is_marked_total = is_marked_total;
          never_panics = never_panics;
          has_requires = has_requires;
          has_ensures = has_ensures;
          has_promise = has_promise;
          has_canceled = has_canceled;
          has_guarantees = has_guarantees;
          keeps_defaults = keeps_defaults;
          has_starred = has_starred;
          has_starred_requires = has_starred_requires;
          has_rows = has_rows;
          is_locking = is_locking;
          has_io = has_io;
          acquires = acquires;
          is_plain = is_plain;
          is_unconfined = is_unconfined;
          has_limit = has_limit;
          requires_fields = requires_fields;
          ensures_fields = ensures_fields;
          ghosts = ghosts;
          parameters = parameters;
          wordings = wordings;
          uses = uses;
          written = written;
        }
    };
}

impl Summary {
    /// Whether a function has marks at most.
    pub(crate) fn has_no_clause(&self) -> bool {
        self.wordings.is_empty()
            && self.written.is_empty()
            && self.ghosts.is_empty()
            && !(self.has_requires || self.has_ensures || self.has_guarantees || self.has_starred)
            && !(self.has_io || self.has_rows || self.is_locking)
    }

    /// Whether its spec is `acquiring` or `releasing`, which have no precondition.
    pub fn has_guard(&self) -> bool {
        self.is_locking && !self.has_requires
    }

    /// Whether it has just one plain `ensures`, with no name.
    pub fn has_lone_ensures(&self) -> bool {
        let has = |start: &str| {
            self.wordings
                .iter()
                .any(|it| it.part.as_str().starts_with(start))
        };
        has("ensures") && !has("ensures-")
    }

    /// Whether it has a `total_if` beside `#[never_panics]`, so that the mark still says when it may panic.
    pub fn says_only_when_it_ends(&self) -> bool {
        let mut has_total_if = false;
        for wording in &self.wordings {
            let part = wording.part.as_str();
            if part.starts_with("total_if") {
                has_total_if = true;
            } else if part.starts_with("panics_only_if")
                || wording.text.as_str().contains("-total_if")
            {
                return false;
            }
        }

        let says_more = self.has_limit || self.keeps_defaults || self.has_rows || self.is_locking;
        has_total_if && self.never_panics && !self.is_marked_total && !says_more
    }

    /// Whether it has a `panics_only_if` beside `#[total]`, so that the mark still says when it ends.
    pub fn says_only_when_it_panics(&self) -> bool {
        let mut has_panics_only_if = false;
        for wording in &self.wordings {
            let part = wording.part.as_str();
            if part.starts_with("panics_only_if") {
                has_panics_only_if = true;
            } else if part.starts_with("total_if") {
                return false;
            }
        }

        let says_more = self.has_limit || self.keeps_defaults || self.has_rows || self.is_locking;
        has_panics_only_if && self.is_marked_total && !says_more
    }

    /// Whether its `total_if` or its `panics_only_if` names what a mark would say.
    pub fn names_bounds(&self, keyword: &str) -> bool {
        self.written.contains(&Name::new(bounds_word(keyword)))
    }

    /// Whether a clause names the `is_total` of a pointer in its header.
    pub fn names_a_pointers_flag(&self) -> bool {
        self.written.contains(&Name::new(POINTER_FLAG))
    }

    pub fn releases(&self) -> bool {
        self.has_guard() && !self.acquires
    }

    /// Whether it is a `drop` that is `releasing`. It keeps its plain contract, which a bound needs.
    pub fn is_releasing_drop(&self) -> bool {
        self.is_locking && self.is_plain
    }

    /// Whether its spec has `partial_triple` or `total_triple`.
    pub fn binds_account(&self) -> bool {
        self.is_locking && self.has_requires
    }

    pub fn of_trait(ghosts: Vec<Ghost>) -> Self {
        Summary {
            is_exported: true,
            may_be_total: false,
            is_marked_total: false,
            never_panics: false,
            has_requires: false,
            has_ensures: false,
            has_promise: false,
            has_canceled: false,
            has_guarantees: false,
            keeps_defaults: false,
            has_starred: false,
            has_starred_requires: false,
            has_rows: false,
            is_locking: false,
            acquires: false,
            requires_fields: Vec::new(),
            ensures_fields: Vec::new(),
            has_io: false,
            is_plain: false,
            is_unconfined: false,
            has_limit: false,
            ghosts,
            parameters: Vec::new(),
            wordings: Vec::new(),
            uses: Vec::new(),
            written: Vec::new(),
        }
    }

    /// Whether a destructor may be able to call it.
    pub(crate) fn has_total_calls(&self) -> bool {
        self.may_be_total || self.has_rows || self.is_locking
    }

    /// Whether its `total_if` says which thread locals have to be alive.
    pub fn states_alive(&self) -> bool {
        self.ends_if("AreAlive")
    }

    /// Whether its `total_if` asks for a level at which destructors may take a lock.
    pub fn locks_at_exit(&self) -> bool {
        self.ends_if("MayLockAtExit")
    }

    pub fn reads_alive(&self) -> bool {
        self.states_alive() || self.locks_at_exit()
    }

    pub(crate) fn ends_if(&self, word: &str) -> bool {
        self.wordings.iter().any(|it| {
            it.part.as_str() == "total_if"
                && syntax::antt_mentions(it.text.as_str().as_bytes(), word.as_bytes())
        })
    }

    pub fn library(&self) -> Library {
        if self.is_exported {
            Library::Contracts
        } else {
            Library::PrivateContracts
        }
    }
}

/// The flags are one value, so that a proof has few steps to follow.
type Flags = (
    ((FourFlags, FourFlags), (FourFlags, FourFlags)),
    ((bool, bool), bool),
);

type FourFlags = ((bool, bool), (bool, bool));

impl Encode for Summary {
    ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };

    ghost format = { format_of_Summary };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        let first = (
            (self.is_exported, self.may_be_total),
            (self.is_marked_total, self.never_panics),
        );
        let second = (
            (self.has_requires, self.has_ensures),
            (self.has_promise, self.has_canceled),
        );
        let third = (
            (self.has_guarantees, self.keeps_defaults),
            (self.has_starred, self.has_starred_requires),
        );
        let fourth = (
            (self.has_rows, self.is_locking),
            (self.acquires, self.has_io),
        );
        let flags: Flags = (
            ((first, second), (third, fourth)),
            ((self.is_plain, self.is_unconfined), self.has_limit),
        );

        flags.encode(out);
        out.write_list(&self.requires_fields);
        out.write_list(&self.ensures_fields);
        out.write_list(&self.ghosts);
        out.write_list(&self.parameters);
        out.write_list(&self.wordings);
        out.write_list(&self.uses);
        out.write_list(&self.written);
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        let (((first, second), (third, fourth)), last) = Flags::decode(input)?;
        let ((is_plain, is_unconfined), has_limit) = last;
        let ((is_exported, may_be_total), (is_marked_total, never_panics)) = first;
        let ((has_requires, has_ensures), (has_promise, has_canceled)) = second;
        let ((has_guarantees, keeps_defaults), (has_starred, has_starred_requires)) = third;
        let ((has_rows, is_locking), (acquires, has_io)) = fourth;

        Ok(Summary {
            is_exported,
            may_be_total,
            is_marked_total,
            never_panics,
            has_requires,
            has_ensures,
            has_promise,
            has_canceled,
            has_guarantees,
            keeps_defaults,
            has_starred,
            has_starred_requires,
            has_rows,
            is_locking,
            acquires,
            has_io,
            is_plain,
            is_unconfined,
            has_limit,
            requires_fields: input.read_list()?,
            ensures_fields: input.read_list()?,
            ghosts: input.read_list()?,
            parameters: input.read_list()?,
            wordings: input.read_list()?,
            uses: input.read_list()?,
            written: input.read_list()?,
        })
    }
}

impl Encode for Ghost {
    ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };

    ghost format = { format_of_Ghost };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        self.name.encode(out);
        self.has_default.encode(out);
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        Ok(Ghost {
            name: Name::decode(input)?,
            has_default: bool::decode(input)?,
        })
    }
}

impl Encode for Wording {
    ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };

    ghost format = { format_of_Wording };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        self.part.encode(out);
        self.text.encode(out);
        self.nodes.encode(out);
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        Ok(Wording {
            part: Name::decode(input)?,
            text: Name::decode(input)?,
            nodes: IdVec::decode(input)?,
        })
    }
}
