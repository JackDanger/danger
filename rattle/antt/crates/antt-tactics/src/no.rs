// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A tactic's refusals and notes, as data. The codes and the names of their fields are those of docs/elaborator/codes.

use antt_tree::finding::Kind;
use antt_tree::syntax::TmId;
use antt_tree::{Item, Place};
use antt_values::{BlankId, Cx, Name, Tm, Val};

pub type Res<T = ()> = Result<T, Box<No>>;

/// What sort of failure it is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    NothingFound,
    BoundMet,
    EntryUnusable,
    CallIllFormed,
    NotDeterminedYet,
    KernelRefusedWhatWasBuilt,
    NotYetSupported,
    NotSaid,
    /// the tactic gives no answer: the code is the reason
    Declined,
    /// the core has the refusal ([`crate::Tc::settle`])
    Kept,
}

/// What a refusal or a note shows. Nothing is read back until the call has ended.
#[derive(Clone, Debug)]
pub enum Part {
    /// in the call's context, or one that extends it
    Val(Cx, Val),
    Tm(Cx, Tm),
    /// the same, with the names of the innermost variables
    Under(Cx, Val, std::rc::Rc<[Name]>),
    TmUnder(Cx, Tm, std::rc::Rc<[Name]>),
    Item(Item),
    /// an item of the values: definition, data type or record
    Ref(u32),
    Entry(u32),
    Text(TmId),
    Place(Place),
    /// an open level
    Level(u32),
    Name(Name),
    Word(&'static str),
    Number(i128),
    Flag(bool),
    List(Vec<Part>),
    Row(Fields),
    Absent,
    /// a variant that has fields, by its name
    Form(&'static str, Fields),
    /// a term or a text, of which so many bytes are shown
    Clipped(Box<Part>, u32),
    /// another refusal, held
    No(Box<No>),
    /// the refusal that this term is not determined yet, and what it is called: "the goal"
    Open(Box<Part>, &'static str),
    /// the kernel's refusal of a term at a type, or as a type (`NONE`)
    Kernel(Cx, Tm, Val),
    /// an item of the values, as the call's author could write it
    Writable(u32),
}

impl Part {
    /// A type, shown for what it says; a term, shown and then computed; shown with no mark; a field's label.
    pub fn says(cx: Cx, v: Val) -> Part {
        Part::Form("@says", vec![("", Part::Val(cx, v))])
    }

    pub fn computed(cx: Cx, t: Tm) -> Part {
        Part::Form("@computed", vec![("", Part::Tm(cx, t))])
    }

    pub fn plain(it: Part) -> Part {
        Part::Form("@plain", vec![("", it)])
    }

    pub fn label(it: Name) -> Part {
        Part::Form("@label", vec![("", Part::Name(it))])
    }
}

pub type Fields = Vec<(&'static str, Part)>;

#[derive(Clone, Debug)]
pub struct No {
    pub kind: Kind,
    pub class: Class,
    pub code: &'static str,
    pub at: Place,
    pub fields: Fields,
    /// it has values, checked, at which the goal fails
    pub goal_fails: bool,
    /// for `first_of`, where the class does not tell: 2, it names a definition to unfold; 4, the tactic does not read such a goal
    pub says_little: Option<u8>,
    /// what it names as not determined: a blank, or a level's number
    pub open: Option<Result<BlankId, u32>>,
}

impl No {
    #[cold]
    pub fn new(kind: Kind, class: Class, code: &'static str, at: Place) -> Box<No> {
        Box::new(No {
            kind,
            class,
            code,
            at,
            fields: Vec::new(),
            goal_fails: false,
            says_little: None,
            open: None,
        })
    }

    /// The tactic gives no answer; `why` is fixed and short.
    #[cold]
    pub fn declined(why: &'static str) -> Box<No> {
        No::new(
            Kind::NotYetSupported,
            Class::Declined,
            why,
            Place::default(),
        )
    }

    /// For a tactic that has only words.
    #[cold]
    pub fn in_words(at: Place, said: &'static str) -> Box<No> {
        No::new(
            Kind::TacticRefused,
            Class::NotSaid,
            "tactic-said-in-words-alone",
            at,
        )
        .with("said", Part::Word(said))
    }

    /// The elaborator's own refusal of a term or value in which something is open; `what` is what the message calls it.
    #[cold]
    pub fn not_determined(at: Place, shown: Part, what: &'static str) -> Box<No> {
        let code = "term-for-the-kernel-mentions-something-open";
        let mut no = No::new(Kind::CannotInfer, Class::NotDeterminedYet, code, at);
        no.says_little = Some(antt_tree::call::No::STANDS);
        no.with("@is", Part::Open(shown.into(), what))
    }

    pub fn with(mut self: Box<No>, field: &'static str, part: Part) -> Box<No> {
        self.fields.push((field, part));
        self
    }

    pub fn about(mut self: Box<No>, open: Result<BlankId, u32>) -> Box<No> {
        self.open = Some(open);
        self
    }

    /// It looked for a proof, within its bounds or up to one.
    pub fn looked(&self) -> bool {
        matches!(self.class, Class::NothingFound | Class::BoundMet)
    }
}
