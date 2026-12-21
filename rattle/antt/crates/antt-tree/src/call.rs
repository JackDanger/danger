// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A tactic's call as a closed task (s4 §4.13): terms go in, a term comes back. The core elaborates the text of a call; a tactic looks at
//! its forms at most.
//!
//! TERMS are the wire's nodes (docs/kernel/wire.md) with lists of names and levels of their own, and a [`Root`] is a node's number.
//! Every term of a task stands under ALL its `n` entries (so one value is written once), and under the binders that its field names.
//! Level parameters: the declaration's, then the open ones from outside the call, then an entry's own. A blank from outside is a node of
//! tag 51, which the wire to the kernel does not have, with its number in [`Task::open`]; it is applied to what stands for its variables.

use crate::bytes::{bytes_enum, bytes_struct};
use crate::finding::{Kind, Limit};
use crate::syntax::{CallId, DeclId, Item, Origin, Place, TmId, Tree, Var};
use std::collections::HashSet;

pub type Root = u32;

/// How a tactic's calls are read: the part of its row that the core goes by.
#[derive(Clone, Debug, PartialEq)]
pub struct Tactic {
    /// as its module exports it
    pub name: String,
    pub shapes: Vec<Shape>,
    pub form: Form,
    /// how the core elaborates the entries of a list
    pub reads: Reads,
    /// It uses the hypotheses in reach, so a call waits until their types are known.
    pub by_hypotheses: bool,
    /// It solves the blanks of an entry by matching. If not, the entry is taken as a function of its blanks, and refused if anything else
    /// in it is open.
    pub matches: bool,
    /// It refuses an open goal in its own words, also where other declarations read the term and the core would refuse for it.
    pub asks_for_its_goal: bool,
    /// A constructor's bare name in its list is a name; else it is read as a term.
    pub takes_constructors: bool,
    /// An argument for which it has not asked is not elaborated. Else its type is inferred, and it is put to the kernel.
    pub leaves_unread: bool,
    /// Its text determines its term, as a rule of typing does, so it need not wait for its context where other declarations read the term.
    pub chooses_nothing: bool,
    /// At its last word it may go by what is known, where its goal is no data.
    pub passes_over: bool,
    /// It may look at variables that are not in reach, so it is handed all.
    pub sees_all: bool,
}

impl Tactic {
    /// A listed term is one more hypothesis, of which it reads the type alone: the term may hold a hole.
    pub fn goes_by_types(&self) -> bool {
        self.reads == Reads::Applied && self.by_hypotheses && !self.matches
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Shape {
    /// one for each argument of the call
    pub takes: Vec<Takes>,
    /// it begins with `only`: no variable around the call is in reach
    pub only: bool,
    /// it states its type; else it is checked against its goal
    pub states: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Takes {
    List,
    /// a term that states its type, read before the task is made
    Subject,
    /// a term that is read if the task asks for it ([`Term::rests`], [`Around::check`])
    Rest,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    Task,
    /// `cap`: a rule of the core's
    Cap,
    /// `first_of`: the core makes the calls of its list in turn, and reads the lists of those that it does not make
    FirstOf,
    /// for a plug-in's tactic of two terms: the core tries the first, and elaborates the second only if a call in the first finds nothing
    OrElse,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reads {
    /// as any term that states its type: the omitted implicit arguments at its end become blanks
    Applied,
    /// those at its end stay: it is a function of them
    OfTheRest,
    /// Not before the task: each is handed as a name, and is read as a [`Takes::Rest`] is.
    OnDemand,
}

#[derive(Clone, Debug, PartialEq, Default)]
pub struct Task {
    pub nodes: Vec<u8>,
    /// how many level parameters the declaration has, and how many levels in sight are open
    pub levels: (u32, u32),
    /// the holes in sight, and the blanks for which the call does not wait, each after those that its type names
    pub open: Vec<Open>,
    /// what the declaration has defined and the kernel does not hold yet, each after those that it names
    pub locals: Vec<Local>,
    /// the symbols that hold here, in the order in which they were assumed
    pub symbols: Vec<u32>,
    /// the context, outermost first
    pub entries: Vec<Entry>,
    /// what else is assumed: one equation or one variable each, with the number of entries under which it holds
    pub faces: Vec<(u32, Root)>,
    /// the written variables in scope, by slot, each with its entry; `None`: it has none here
    pub written: Vec<(Var, Option<u32>)>,
    /// Entries that the text cannot name though it binds them: the subject of an `elim` in its cases.
    pub barred: Vec<u32>,
    /// entries that a recursion has bound out of their order, each with the entry by which it is sorted
    pub placed: Vec<(u32, u32)>,
    /// `None`: the shape states its type
    pub goal: Option<Root>,
    /// one for each argument, then the tactic's own set if the call has one
    pub args: Vec<Arg>,
    pub stands: Stands,
    /// what the declaration's limits leave: steps, bytes of values, the lowest address of the stack
    pub room: (u64, u64, usize),
}

impl Task {
    pub fn each_root(&mut self, f: &mut dyn FnMut(&mut Root)) {
        self.open.iter_mut().for_each(|it| f(&mut it.ty));
        for it in &mut self.locals {
            [&mut it.ty]
                .into_iter()
                .chain(&mut it.body)
                .for_each(&mut *f);
        }
        for it in &mut self.entries {
            it.ty.iter_mut().chain(&mut it.value).for_each(&mut *f);
        }
        self.faces.iter_mut().for_each(|it| f(&mut it.1));
        self.goal.iter_mut().for_each(&mut *f);
        let read = |it: &mut Read, f: &mut dyn FnMut(&mut Root)| {
            it.blanks.iter_mut().for_each(|blank| f(&mut blank.ty));
            [&mut it.term, &mut it.ty].into_iter().for_each(f);
        };
        for arg in &mut self.args {
            match arg {
                Arg::Rest => {}
                Arg::Subject(it) => read(it, f),
                Arg::List(all) => all.iter_mut().for_each(|it| match &mut it.is {
                    Is::Name(heads) => (heads.iter_mut())
                        .flat_map(|it| it.levels.iter_mut().chain(&mut it.args))
                        .for_each(&mut *f),
                    Is::Where(it, term) => [it].into_iter().chain(term).for_each(|it| read(it, f)),
                    Is::Term(it) => read(it, f),
                }),
            }
        }
    }

    /// The entries in reach, in their order (s4 §4.13).
    pub fn in_reach(&self, tree: &Tree) -> Vec<u32> {
        let mut written = self.written.clone();
        written.sort_by_key(|it| tree[it.0].slot);
        let last = written.iter().filter_map(|it| it.1).max();
        let count = self.entries.len().max(last.map_or(0, |l| l as usize + 1));
        let (mut taken, mut named) = (vec![false; count], vec![false; count]);
        (self.barred.iter()).for_each(|&l| taken[l as usize] = true);
        let (mut names, mut found) = (HashSet::new(), Vec::new());
        for &(var, entry) in written.iter().rev() {
            let seen = match tree[var].origin {
                Origin::Blank => false,
                Origin::Generated | Origin::Inserted => true,
                Origin::Written | Origin::Given => names.insert(tree[var].name),
            };
            let Some(entry) = entry else {
                continue;
            };
            named[entry as usize] = true;
            if seen && !std::mem::replace(&mut taken[entry as usize], true) {
                found.push(entry);
            }
        }
        // An instance variable that no text binds stands behind all that was bound before it. (The list is still the innermost first.)
        let unwritten = |l: &u32| self.entries[*l as usize].instance && !named[*l as usize];
        let mut instances = (0..self.entries.len() as u32)
            .rev()
            .filter(unwritten)
            .peekable();
        let mut all = Vec::with_capacity(found.len());
        for entry in found {
            all.extend(std::iter::from_fn(|| instances.next_if(|l| *l > entry)));
            all.push(entry);
        }
        all.extend(instances);
        all.reverse();
        all
    }
}

impl Term {
    pub fn each_root(&mut self, f: &mut dyn FnMut(&mut Root)) {
        [&mut self.term]
            .into_iter()
            .chain(&mut self.ty)
            .for_each(&mut *f);
        self.rests
            .iter_mut()
            .flat_map(|it| &mut it.1)
            .for_each(&mut *f);
        for (_, term, ty) in &mut self.dropped {
            [term, ty].into_iter().for_each(&mut *f);
        }
    }
}

/// A closed definition. A term names it as `Def id` at the declaration's own levels.
#[derive(Clone, Debug, PartialEq)]
pub struct Local {
    pub id: u32,
    /// its whole name
    pub name: String,
    /// the `where`-bound function that it is
    pub of: Option<DeclId>,
    pub ty: Root,
    /// `None`: a constant, as that of an `unfold … in` is from outside
    pub body: Option<Root>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Open {
    /// closed: a function type over the `arity` variables of its context
    pub ty: Root,
    pub arity: u32,
    pub at: Place,
    pub stands: For,
    /// its number in the core, for a refusal that names it
    pub number: u32,
}

/// Its terms name earlier entries alone.
#[derive(Clone, Debug, PartialEq)]
pub struct Entry {
    pub name: String,
    /// `𝕀`, `𝔽`, `[φ]` or a type; `None`: it is out of sight, and nothing in the task names it
    pub ty: Option<Root>,
    /// of a `let`, or of a variable that a match has defined; `None` also where the value is a hole
    pub value: Option<Root>,
    /// a candidate for look-ups
    pub instance: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Arg {
    List(Vec<Listed>),
    Subject(Read),
    Rest,
}

/// An entry of a list; a set's members stand in its place.
#[derive(Clone, Debug, PartialEq)]
pub struct Listed {
    /// what stands after the mark `←`, and the entry with its mark
    pub text: TmId,
    pub whole: TmId,
    pub back: bool,
    /// the name of the set that brought it
    pub by: Option<TmId>,
    pub is: Is,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Is {
    /// The bare name of a definition, or of constructors, which is not elaborated. One head for each item that it names, with what that is
    /// applied to silently; empty if none is applied to anything.
    Name(Vec<Head>),
    /// the bare name of a `where`-bound function: the function here, with no argument of its own; and the entry read as a term, if it
    /// could be
    Where(Read, Option<Read>),
    Term(Read),
}

/// An item with what its name is given here: the levels (each as a `Type`) and parameters of the blocks that it shares, or what its `use`
/// line passes. Of a constructor: those of its data type.
#[derive(Clone, Debug, PartialEq)]
pub struct Head {
    pub item: Item,
    pub levels: Vec<Root>,
    pub args: Vec<Root>,
}

/// A term over what its reading has left open.
#[derive(Clone, Debug, PartialEq)]
pub struct Read {
    /// in the order of need; each type stands under those before it, `term` and `ty` under all
    pub blanks: Vec<Blank>,
    /// how many levels are left open
    pub levels: u32,
    pub term: Root,
    pub ty: Root,
    /// of each argument that it still takes, as far as its head tells: whether `⦃ ⦄` binds it
    pub in_brackets: Vec<bool>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Blank {
    pub ty: Root,
    pub at: Place,
    pub stands: For,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum For {
    /// `_`, or an omitted implicit argument
    Argument,
    /// the same under binders of the entry's text, as a function of their variables; or a part of what a comparison has found
    Inner,
    /// one under a λ that was read at a type with nothing open: no match seeks it
    Beneath,
    /// an omitted `⦃x⦄`
    Instance,
    /// a term whose check waits for other blanks of the entry ([`Around::settle`])
    Check,
    /// a recursive call that waits so
    Recursion,
    Hole,
    /// a term that is built, of which a comparison waits so
    Guard,
    /// a term that waits for a hole outside the entry too: it counts as a hole, and the blanks that its type names may stay open
    BesideAHole,
    /// of [`Task::open`]: an `Argument`, an `Instance` or a `Hole` that the call's own text has made
    OwnArgument,
    OwnInstance,
    OwnHole,
}

impl For {
    pub fn is_a_hole(self) -> bool {
        matches!(self, For::Hole | For::OwnHole | For::BesideAHole)
    }
}

/// Where the call stands, as far as a tactic may go by it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Stands {
    /// in a signature, a `data` or `record` declaration, a block's parameters or an `open` line
    pub signature: bool,
    /// in the body of an `abbrev`; of an `unfoldable` definition
    pub abbrev: bool,
    pub unfoldable: bool,
    /// in the value of a `let`, or in the body of a `where`-bound function
    pub named: bool,
    /// a call of a row, or in a term that has another in reserve
    pub tried: bool,
    pub follows: Follows,
    /// in the text of a call that is tried
    pub in_a_try: bool,
    /// Nothing but the kernel reads its term, so the tactic need not check it.
    pub unread: bool,
    /// in a type, also inside a body
    pub in_a_type: bool,
    /// advice is sought
    pub seeks: bool,
    /// in a probe; `true`: in the run for its notes
    pub probe: Option<bool>,
}

/// What may follow if the call is refused: a set of these. If it is empty, the refusal stands.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Follows(pub u8);

impl Follows {
    /// what its writer has in mind, who has asked for fewer steps than the default; or nothing, since its term goes nowhere
    pub const A_WORD: u8 = 1;
    /// a solution of what is open, for which the call may yet wait
    pub const A_SOLUTION: u8 = 2;
    /// another reading of the text around: the run of a recursion has turned to the blanks of its calls
    pub const A_READING: u8 = 4;
    /// the call once more, with the steps that it asks for
    pub const MORE_STEPS: u8 = 8;
    /// the task once more, with other values handed where they hold a hole
    pub const AN_ASK: u8 = 16;
    /// the run for the whole text, after the one up to an `open` line
    pub const THE_WHOLE: u8 = 32;
    /// more of the tactic's own code, which has called another's, unless it says that there is none
    pub const THE_HOST: u8 = 64;

    pub fn any(self, of: u8) -> bool {
        self.0 & of != 0
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Answer {
    pub said: Said,
    pub notes: Vec<Note>,
    /// of the whole task, in the unit of the run's limit
    pub steps: u64,
}

impl Answer {
    /// The first answer to a task stands, but for a term that was not checked; [`Limit::Body`] replaces any. A later refusal is taken if
    /// the first has no parts, or at its place, with its code or with neither having looked.
    pub fn with_the_words_of(mut self, again: Answer) -> Answer {
        match (&mut self.said, again.said) {
            (Said::No(no), Said::No(told))
                if told.at == no.at && (told.code == no.code || !(told.looked || no.looked))
                    || no.parts.fields.is_empty() =>
            {
                (no.kind, no.code, no.at) = (told.kind, told.code, told.at);
                (no.parts, self.notes) = (told.parts, again.notes)
            }
            (
                Said::Term(Term {
                    unchecked: true, ..
                }),
                said,
            )
            | (_, said @ Said::Limit(Limit::Body)) => (self.said, self.notes) = (said, again.notes),
            (Said::Term(_), Said::Term(_)) => self.notes = again.notes,
            _ => {}
        }
        self
    }
}

/// A remark of the tactic's, which changes no verdict.
#[derive(Clone, Debug, PartialEq)]
pub struct Note {
    pub at: Place,
    pub code: String,
    pub parts: Parts,
    pub is: Remark,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Remark {
    Note,
    /// what an editor shows at the tactic's name ([`Around::hovers`])
    Hover,
    /// what the call was deciding when a limit of the run stopped it
    Doing,
    /// a note, and an addition to the refusal, if a rest is refused
    Later,
    Advice,
}

/// In parts, the level parameters from this one on are those that the field `@levels` lists: left out at a name that a tactic has read.
pub const NAMED_LEVELS: u32 = 60_000;

/// What a refusal or a note shows, by the names of the fields on its code's page.
///
/// Names that begin with `@` are no fields of a page. From the tactic: `@blanks`, the task's own blanks that the terms show, numbered after
/// [`Task::open`]; `@wanting`, the axioms whose bodies it has asked for; and three marks: `@unadvised`, another run would add advice;
/// `@cut`, a step was broken off at a bound; `@untold`, writing the parts out met a limit. And `@gave-up`, if the call stopped at a bound;
/// `@named`, the definitions in what it was handed, and `@met`, those that it came to.
/// From the core, which also turns each root into a `Shown` and each entry into a term: `@call`, the call's node;
/// `@here`, a term of its context; `@goal`; `@read`, whether it stands in a signature, and in a body that unfolds; `@making`, its number
/// in `Made::calls`; `@beside`, the `@gave-up` of another call of its row. (A tactic may add a line by that name too.)
#[derive(Clone, Debug, PartialEq, Default)]
pub struct Parts {
    pub nodes: Vec<u8>,
    pub fields: Vec<(String, Datum)>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Datum {
    /// a value, under the entries and then under binders of the tactic's own, with their names and types
    Term(Root, Vec<(String, Root)>),
    /// the same, to be shown as it is written
    Written(Root, Vec<(String, Root)>),
    Item(Item),
    /// a kernel item: table and id
    Ref(u8, u32),
    Entry(u32),
    Text(TmId),
    /// one of a few things, a label or a binder's name
    Word(String),
    /// whether it is below zero, and its size
    Number(bool, u64),
    /// a number that is wider than that
    Wide(i128),
    Flag(bool),
    List(Vec<Datum>),
    Row(Vec<(String, Datum)>),
    Absent,
    /// one of a few forms, with its fields
    Form(String, Vec<(String, Datum)>),
    /// a term or a text, of which so many bytes are shown
    Clipped(Box<Datum>, u32),
    /// another refusal: its code, place and fields
    No(String, Place, Vec<(String, Datum)>),
    /// the refusal that this term is not determined yet, and what it is called
    Open(Box<Datum>, String),
    /// the kernel's refusal of this term at this type, or as a type
    Kernel(Box<Datum>, Option<Root>),
    /// a kernel item, as the call's author could write it
    Writable(u8, u32),
    Place(Place),
    /// an open level from outside, by its number among those of [`Task::levels`]; from the core, the number of the group's level blank
    Level(u32),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Said {
    Term(Term),
    No(No),
    /// a limit of the run
    Limit(Limit),
    /// no answer, and why
    Declined(String),
}

#[derive(Clone, Debug, PartialEq, Default)]
pub struct Term {
    pub nodes: Vec<u8>,
    /// Under the entries and then one variable for each of `rests`. It may name a blank or level of an argument that is left open, at the
    /// call's own variables: these are numbered after those of [`Task::open`], through all [`Read`]s in the order of the arguments.
    pub term: Root,
    /// of a shape that states its type
    pub ty: Option<Root>,
    /// The texts to be checked where the call stands, each against its type; `None`: against the goal. A text that is not here is not read.
    pub rests: Vec<(TmId, Option<Root>)>,
    /// What was read and does not stand in `term`: the text, its term and its type. Each goes to the kernel as a question.
    pub dropped: Vec<(TmId, Root, Root)>,
    /// The levels that were left out at a name of the list and that nothing has told: the item, the name's place, and which of its
    /// parameters. The terms name them from [`NAMED_LEVELS`] on.
    pub levels: Vec<(Item, Place, u32)>,
    /// The tactic has not checked it: on a refusal of the kernel's, the run for words makes the call with `unread` off.
    pub unchecked: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct No {
    /// the name of its kind, and its code
    pub kind: String,
    pub code: String,
    pub at: Place,
    pub parts: Parts,
    /// The tactic looked for a proof, within its bounds or up to one. If not, it could not use its list or goal.
    pub looked: bool,
    /// it has values, checked by the kernel, at which the goal fails
    pub goal_fails: bool,
    /// How little it helps, for the choice among the refusals of a `first_of`: the least is told, of equals the first. [`No::STANDS`]: no
    /// try goes past it.
    pub says_little: u8,
    /// the blank of [`Task::open`] that it names as not determined, or the open level
    pub open: Option<(bool, u32)>,
}

impl No {
    pub const STANDS: u8 = u8::MAX;
    /// Up to this rank the call could not use its list or its goal.
    pub const AT_FAULT: u8 = 1;

    /// A run that seeks advice may say more.
    pub fn wants_advice(&self) -> bool {
        self.parts.fields.is_empty() || self.is_marked("@unadvised")
    }

    /// A step of the call was broken off, which over more that is computed may get further.
    pub fn met_a_bound(&self) -> bool {
        self.is_marked("@cut")
    }

    pub fn gave_up(&self) -> Option<&Datum> {
        Some(&self.parts.fields.iter().find(|it| it.0 == "@gave-up")?.1)
    }

    fn is_marked(&self, mark: &str) -> bool {
        self.parts.fields.iter().any(|it| it.0 == mark)
    }

    /// The call's work has met its ceiling, so nothing is known of its goal.
    pub fn broke_off(&self) -> bool {
        ["tactic-broke-off-at-its-ceiling", "tactic-nested-too-deep"].contains(&&*self.code)
    }

    /// It is for what is not known yet, and so no refusal for good: the codes of all such end alike.
    pub fn is_for_now(&self) -> bool {
        self.code.ends_with("not-determined")
    }

    pub fn kind(&self) -> Kind {
        Kind::named(&self.kind).unwrap_or(Kind::Internal)
    }
}

/// Terms that go to and fro while a task runs, each under the task's entries.
#[derive(Clone, Debug, PartialEq, Default)]
pub struct Terms {
    pub nodes: Vec<u8>,
    pub roots: Vec<Option<Root>>,
}

/// What a running task asks of the core where the call stands.
pub trait Around {
    /// The task has looked through these definitions, so what is shown may name them.
    fn unfolded(&mut self, _bodies: &mut dyn Iterator<Item = u32>) {}
    /// The number of the `first_of` whose call this is. Its calls share what they compute, until [`Tactics::row_ends`].
    fn row(&self) -> Option<u32> {
        None
    }
    /// Whether the entry is a `let` that was handed with no value, since its term waits.
    fn withholds(&self, _entry: u32) -> bool {
        false
    }
    /// Whether the types of all the entries in reach were handed. If not, a task that wants them ends at [`Limit::Body`], and is made again
    /// with them.
    fn hands_the_hypotheses(&self) -> bool {
        true
    }
    /// Whether they are kept back since something in them is open. To ask this is not to want them.
    fn bars_the_hypotheses(&self) -> bool {
        false
    }
    /// What was found names an entry that has no type: the task is to end, and is made again with that type. `spent`: its steps, which then count.
    fn begins_anew(&self, _spent: u64) -> bool {
        false
    }
    /// Whether the entry is a `let` that was handed with no value, since that is, or holds, a hole or a term that waits.
    fn has_a_value_to_come(&self, _entry: u32) -> bool {
        false
    }
    /// Another run of the task, before the answer's or for advice, took these steps beside those of the answer.
    fn advice_took(&mut self, _steps: u64) {}
    /// [`Stands::follows`] as things stand now: what the task has asked for may have moved them.
    fn follows(&self) -> Follows {
        Follows::default()
    }
    /// Whether an editor listens.
    fn hovers(&self) -> bool {
        false
    }
    /// Whether the text of the group has a hole.
    fn has_a_hole(&self) -> bool {
        false
    }
    /// For an editor: the term for a bare name of the list, whose last so many arguments the text leaves out, and its type.
    fn was_read_as(&mut self, _name: TmId, _left_out: u32, _both: &Terms) {}
    /// Whether a refusal is to come with advice that takes more tries.
    fn advises(&self) -> bool {
        true
    }
    /// What fills an omitted `⦃x⦄` of the one type given. Nothing is solved. `None`: nothing fits; no root: it is refused, or not decided.
    fn look_up(&mut self, ty: &Terms) -> Option<Terms>;
    /// `found`: a term for each blank of `entry`, then a `Type` for each level. The core solves them and runs the checks that waited; if
    /// `last`, one that still waits is refused. Returns what is known of them now, in the same form. `None`: a refusal, which the core
    /// gives as the call's.
    fn settle(&mut self, entry: TmId, found: &Terms, last: bool) -> Option<Terms>;
    /// Whether a bare name of the list can be elaborated as a term. If not, the core keeps the refusal, as of `settle`.
    fn is_a_term(&mut self, _name: TmId) -> bool {
        true
    }
    /// Whether the kernel takes the one term given for a proof of the goal. `None`: it cannot be asked, since something in the question is open.
    fn holds(&mut self, _proof: &Terms) -> Option<bool> {
        None
    }
    /// The text, checked now and by itself against the one type given. `None`: a refusal, as of `settle`; so too if something in the term
    /// stays open.
    fn check(&mut self, _text: TmId, _ty: &Terms) -> Option<Terms> {
        None
    }
}

/// The host's tactics. It records what a task reads.
pub trait Tactics {
    fn tactic(&self, of: Item) -> Option<&Tactic>;
    fn run(&self, tree: &Tree, call: CallId, task: &Task, around: &mut dyn Around) -> Answer;
    fn row_ends(&self, _row: u32) {}
}

bytes_struct!(Tactic {
    name,
    shapes,
    form,
    reads,
    by_hypotheses,
    matches,
    asks_for_its_goal,
    takes_constructors,
    leaves_unread,
    chooses_nothing,
    passes_over,
    sees_all
});
bytes_struct!(Shape {
    takes,
    only,
    states
});
bytes_enum!(Takes { 0 List, 1 Subject, 2 Rest });
bytes_enum!(Form { 0 Task, 1 Cap, 2 FirstOf, 3 OrElse });
bytes_enum!(Reads { 0 Applied, 1 OfTheRest, 2 OnDemand });
bytes_struct!(Task {
    nodes,
    levels,
    open,
    locals,
    symbols,
    entries,
    faces,
    written,
    barred,
    placed,
    goal,
    args,
    stands,
    room
});
bytes_struct!(Local {
    id,
    name,
    of,
    ty,
    body
});
bytes_struct!(Open {
    ty,
    arity,
    at,
    stands,
    number
});
bytes_struct!(Entry {
    name,
    ty,
    value,
    instance
});
bytes_enum!(Arg { 0 List(a), 1 Subject(a), 2 Rest });
bytes_struct!(Listed {
    text,
    whole,
    back,
    by,
    is
});
bytes_enum!(Is { 0 Name(a), 1 Where(a, b), 2 Term(a) });
bytes_struct!(Head { item, levels, args });
bytes_struct!(Read {
    blanks,
    levels,
    term,
    ty,
    in_brackets
});
bytes_struct!(Blank { ty, at, stands });
bytes_enum!(For { 0 Argument, 1 Inner, 2 Instance, 3 Check, 4 Recursion, 5 Hole, 6 Guard, 7 OwnArgument, 8 OwnHole, 9 OwnInstance, 10 Beneath, 11 BesideAHole });
bytes_struct!(Follows(set));
bytes_struct!(Stands {
    signature,
    abbrev,
    unfoldable,
    named,
    tried,
    follows,
    in_a_try,
    unread,
    in_a_type,
    seeks,
    probe
});
