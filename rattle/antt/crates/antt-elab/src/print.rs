// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The print of a module that a host built: the groups that it submitted through the surface builder ([`crate::build`]), written
//! as a text of antt's surface language, with places. docs/printing-what-was-built.md has the design, what is promised of the bytes,
//! and where the print reads back, as it is meant to, and where not yet.
//!
//! It is made when a person asks ([`crate::session::print_modules`]), and nothing in antt goes by it. The entry that fills the module
//! then keeps each group that has passed the session's check, whatever its verdict ([`Kept`]). That check is what makes a group safe to
//! walk here. When the module has been filled the entry prints what it kept: the header ([`Printing::header`]), then each group
//! ([`Printing::group`]). It does so again where the module cites what its header brings no name for. The first time tells which items those
//! are, and every name of the module's own ([`Noted`]); `use` lines are chosen for them ([`lines`]). And again where a name that one group wrote stands
//! in the way of a later group's ([`Printing::again`]). The last time is the print.
//!
//! Every name is held against what a reader of the print finds where it stands ([`Layer`], [`Pen::unhide`], [`Pen::a_row_hides`]).
//!
//! The walk makes no text. It makes what `antt fmt`'s printer takes: tokens, and the side table that says which brackets are groups
//! of what. That printer lays them out ([`crate::fmt::laid_out`]). It breaks the lines as it does a file's.

use crate::ast::{
    Arg, ArgPat, Ast, Binder, BinderId, BinderKind, Cof, Dim, Face, Fixity, GlobalId, Head, Labels,
    LamBinder, LetPat, Level, Passes, Pat, PatHead, Tm, TmRef, Tube, TuplePat,
};
use crate::cst::Assoc;
use crate::elab::{About, parts_of};
use crate::fmt::{Ann, DeclSort, GroupAnn, Sep, TokAnn};
use crate::hash::{Map, Set, TextMap, TextSet};
use crate::names::Name;
use crate::scope::{
    Clause, ClauseLhs, FieldOpened, FieldsOpened, GlobalKind, ModuleId, OpenedName, Scoped,
    ScopedKind, Toks,
};
use crate::session::PRIM_PREFIX;
use crate::session::entry::LeafForm;
use crate::span::Span;
use crate::token::{ESCAPE_CLOSE, ESCAPE_OPEN, Rw, TokIx, TokKind, Token, Tokens};
use antt_text::atoms::{self, Piece};
use antt_text::show::{Home, Operator, Place as Side, Spelling, Step, first_name};
use std::ops::Range;
use std::sync::Arc;

mod net;
mod types;
#[cfg(test)]
pub(crate) use net::comparable;
pub(crate) use net::{AsBuilt, Kind, Listed, Net, REFUSES_IT, THE_MODULE, tables_differ};
pub(crate) use types::{Items, color_of};
pub use types::{Shown, Typed};

/// A built module as a text, and what the names in that text stand for.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Printed {
    pub text: String,
    /// by where they begin; none lies within another
    pub places: Vec<Place>,
    /// A `--` line of the text says that a group is left out of it, that one does not read back as it stands there, or that the module stopped before its end.
    pub incomplete: bool,
    /// The types at the places that have any, by place, if the types were recorded ([`crate::session::CheckOptions::record_info`]); else
    /// none. They come from the check of the groups themselves, and not from the text.
    pub types: Vec<Typed>,
    /// what `types` point into, each distinct one once: many places have one type. (Two with one text may name other items.)
    pub shown: Vec<Shown>,
    /// The groups of the text that antt's own scope checker still reads otherwise than they were built, each by what the session calls it, with how; `(module)`
    /// where the whole text is meant. The text has been written with that in view: for a group that was read as something else a
    /// line stands. So what is listed is what the reader refuses or could not read, and a `--` line says so of each, above it
    /// or at the end (but in a print that is a refused header alone). A group that is not listed may yet read back wrong: the scope checker elaborates nothing.
    pub read_otherwise: Vec<(String, String)>,
}

/// One name of a [`Printed::text`]. A dotted name is one place, and each part of an operator is one.
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct Place {
    /// the bytes of the print
    pub at: Range<u32>,
    /// The place that the built tree holds for the name, or for the nearest node around it.
    /// [`crate::session::ModuleReport::placed`] of the module's report says what it is a place of, in the host's own terms.
    pub from: Span,
    pub stands: Stands,
    /// how an editor colors the name, as it colors such a name in a text; `None` for an author's bytes ([`Stands::Written`])
    pub kind: Option<antt_ide::TokenKind>,
    /// The declared field that a projection's or a record term's label names, by its whole name, `lib.M.R.f`, if the types were recorded ([`Printed::types`])
    /// and it was read as one field throughout.
    pub field: Option<Arc<str>>,
    /// Where the name's item is declared: the item that a use names ([`Stands::Global`]), or `field`. None if no text or host declares it.
    pub declared_at: Option<DeclaredAt>,
    /// Which node or name of the tree it is, as a recorded type says it ([`crate::elab::Info::about`]). It is no part of what two places are
    /// compared by: it is how the types come to the place.
    pub(crate) about: Option<About>,
    /// the label's token, by which `field` comes to the place
    pub(crate) label: Option<TokIx>,
}

/// Where an item is declared.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclaredAt {
    /// the module, by its whole name; the prelude's is `Prim`
    pub module: Arc<str>,
    /// a place of that module, as [`Place::from`] is of the printed one
    pub at: Span,
}

impl PartialEq for Place {
    fn eq(&self, other: &Place) -> bool {
        let Place {
            at,
            from,
            stands,
            kind,
            field,
            declared_at,
            about: _,
            label: _,
        } = self;
        (at, from, stands, kind) == (&other.at, &other.from, &other.stands, &other.kind)
            && (field, declared_at) == (&other.field, &other.declared_at)
    }
}

impl Eq for Place {}

/// A place of a print: its number in [`Printed::places`].
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PlaceId(pub u32);

/// What a name in a print stands for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stands {
    /// it is declared here, and this is its whole name, `lib.M.x`; a constructor's stands behind its data type's, `lib.M.List.[]`. A
    /// `where`-bound function has none
    Declared(Option<Arc<str>>),
    /// a variable or a level parameter is bound here
    Bound,
    /// a use of what that place declares or binds
    Local(PlaceId),
    /// a use of an item, by its whole name
    Global(Arc<str>),
    /// a constructor's bare name that these share, in the order of their names: elaboration picks one
    OneOf(Box<[Arc<str>]>),
    /// a module, by its whole name
    Module(Arc<str>),
    /// a name that the print does not resolve, such as a field's in a projection or a named argument's
    Label,
    /// Text that its author wrote, byte for byte as the module's source has it at [`Place::from`]: what was refused as it was read, of which the tree has no more than that. (All
    /// else that an author wrote is written from the tree.)
    Written,
}

/// What the printer asks of the session about a row.
pub(crate) struct Row {
    /// its whole name, `lib.M.x`
    pub whole: Arc<str>,
    /// at which byte of that the name begins under which it was declared
    pub own: Option<u32>,
    pub kind: GlobalKind,
    /// it is marked `pattern`
    pub pattern: bool,
}

/// How a place names the item `g`: by its whole name. A constructor's is written behind its data type's, `lib.M.List.[]`, since two data
/// types of a module may share a constructor's name.
pub(crate) fn name_in_a_place(row: &dyn Fn(GlobalId) -> Row, g: GlobalId) -> Arc<str> {
    let of = row(g);
    match of.kind {
        GlobalKind::Con { sort } => {
            let own = &of.whole[of.own.unwrap_or(0) as usize..];
            format!("{}.{own}", row(sort).whole).into()
        }
        _ => of.whole,
    }
}

/// The constructors `candidates`, which share a bare name, in the order of the names that places give them. (A tree has them in the order
/// in which its maker found them, which may be that in which the session loaded their modules.)
fn in_order(row: &dyn Fn(GlobalId) -> Row, candidates: &[GlobalId]) -> Vec<(Arc<str>, GlobalId)> {
    let named = candidates.iter().map(|c| (name_in_a_place(row, *c), *c));
    let mut named: Vec<_> = named.collect();
    named.sort_by(|a, b| a.0.cmp(&b.0));
    named
}

/// What a bare name stands for that the constructors `candidates` share.
pub(crate) fn one_of(row: &dyn Fn(GlobalId) -> Row, candidates: &[GlobalId]) -> Stands {
    let named = in_order(row, candidates).into_iter();
    Stands::OneOf(named.map(|(name, _)| name).collect())
}

/// What comes with each group: the table that its names are in, the session's rows, and the stack of the thread.
pub(crate) struct Rows<'a> {
    pub tk: Toks<'a>,
    pub row: &'a dyn Fn(GlobalId) -> Row,
    /// which modules a path of the module's text leads to; `None`: that is not known, and every path is taken to lead
    pub around: Option<&'a crate::elab::around::Around>,
    /// whether a path can go down from the one module to the other: no private `mod` line bars it, and the print is read back with the lower module at hand
    pub leads_down: &'a dyn Fn(&str, &str) -> bool,
    /// the fixity that a record's body declares for the field of that row
    pub fixity_of_a_field: &'a dyn Fn(GlobalId) -> Option<Fixity>,
    /// whether the data type of that row has a constructor of that name
    pub has_constructor: &'a dyn Fn(GlobalId, &str) -> bool,
    /// whether that row is a constructor's, whose whole name a constructor of another data type has too
    pub shares_its_name: &'a dyn Fn(GlobalId) -> bool,
    /// the row of a name that `Prim` exports
    pub of_prim: &'a dyn Fn(&str) -> GlobalId,
    pub stack: antt_terms::StackBudget,
}

/// Why a group is left out that nests deeper than [`MOST_DEEP`], or whose lines would be indented further than `antt fmt` goes.
const TOO_DEEP: &str = "it nests too deeply to print";

/// Why a group is left out that has more than [`MOST_WORDS`].
const TOO_LONG: &str = "it is too long to print";

/// Why a group is left out for which the stack ran out before the print's own bounds were met. Alone of the reasons it hangs on the run,
/// and not on what was built: on the stack that the session was given, on how much of it the host had used, and on the build of antt.
pub(crate) const OUT_OF_STACK: &str = "the stack ran out on this run, which is no fault of the group; a run with more stack may print it";

/// How deep a group's print may nest: terms, patterns, levels, cofibrations and `where` blocks in one another. It is counted, so that
/// whether a group is too deep hangs on the group alone. It lies above what antt can admit on its own stack of 1 GiB
/// (`tools/nesting-floor`: under 70,000 calls in one another). By what four nested forms took a level in the dev profile,
/// a walk that deep takes under 80 MiB of stack.
const MOST_DEEP: u32 = 100_000;

/// How many words a group's print may have. (A tree may share a term between places, and a text writes it out at each.)
const MOST_WORDS: usize = 1 << 24;

/// How many walks over a module may follow the first ([`Printing::again`]).
pub(crate) const MOST_FURTHER_WALKS: usize = 4;

/// What a whole name is written behind where its first name is hidden.
pub(crate) const BEHIND_PACKAGE: &str = "package.";

/// The built-in `×` as an operator.
fn times() -> Operator {
    let fixity = Fixity {
        assoc: Assoc::Right,
        level: crate::fixity::TIMES_LEVEL,
    };
    Operator::named("◌×◌", Some(fixity.for_the_printer()))
}

/// Whether a text can use `name` in operator form: it is an operator's name, and has a fixity or needs none.
pub(crate) fn in_force(name: &str, fixity: Option<Fixity>) -> bool {
    let closed =
        !name.starts_with(antt_text::atoms::HOLE) && !name.ends_with(antt_text::atoms::HOLE);
    crate::fixity::is_operator_name(name) && (closed || fixity.is_some())
}

/// Whether the operator's name `name` has a form for an application of which these places are `filled`: it has as many places; and if one is open, so that the form is a section, one at
/// least is filled, and what is filled stands at the open ends of the name alone ([`Pen::op_shape`]).
pub(crate) fn has_a_form_for(name: &str, filled: &[bool]) -> bool {
    let at_an_end = |open: bool, place: Option<&bool>| usize::from(open && place == Some(&true));
    let at_the_ends = at_an_end(name.starts_with(antt_text::atoms::HOLE), filled.first())
        + at_an_end(name.ends_with(antt_text::atoms::HOLE), filled.last());
    let all = filled.iter().filter(|f| **f).count();
    atoms::holes(name) == filled.len() && (all == filled.len() || (all > 0 && all == at_the_ends))
}

// ------------------------------------------------------------------------------- what is kept until the module is filled

/// What an entry keeps of a module that is to be printed, while the module is filled.
#[derive(Default)]
pub(crate) struct Kept {
    /// the module's source, which the groups' spans point into: an entry's text, or the buffer of a built module's stretches
    src: String,
    /// a copy of the table that the groups' names are in: its owner, the plug-in, has let it go by the time the module is printed
    toks: Tokens,
    pub children: Vec<crate::session::Child>,
    pub uses: Vec<crate::session::entry::UseLine>,
    pub parts: Vec<Part>,
    /// the lines that the host has said since the last part ([`Kept::says`]): they stand above the next one
    said: Vec<String>,
    /// what the scope checker that read the module's `use` lines was told, for the one that reads the print ([`Net`])
    pub told: Option<Told>,
    pub applied: Applied,
}

/// How the print writes names that pass levels or terms.
#[derive(Clone, Default)]
pub(crate) struct Applied {
    /// How many level parameters the `module` line has, if it is written as a line of the header: every group stands under it, and if it binds terms a group takes them ([`Self::parameters`]).
    pub as_a_line: Option<u32>,
    /// the definition that [`crate::build::Group::parameters`] made; the `module` line is written in its place
    pub parameters: Option<GlobalId>,
    pub giving: Vec<Giving>,
    /// by item, the best first
    pub ways: Vec<Way>,
    /// the lines of the print's own that give some of those ways
    pub lines: Vec<Line>,
    /// the names for modules that are brought by stated lines which are written without their levels
    pub written_plain: Vec<String>,
    /// the stated leaves that are written as two lines: the leaf's number, the second line's path (`N.K`), and the applied module's path
    pub through: Vec<(usize, String, String)>,
}

/// An item, what its name passes, the text that means it so, and its fixity as an operator.
pub(crate) type Way = (GlobalId, Passes, String, Option<Fixity>);

/// The line that stands for a definition which lists terms for a module ([`crate::build::Group::arguments`]): `from M t̄ use f, g as g'`, or `use M t̄ as N`.
#[derive(Clone)]
pub(crate) struct Giving {
    pub by: GlobalId,
    /// the module's whole name, and the path by which the line names it
    pub module: (Arc<str>, String),
    pub gives: Gives,
}

/// What such a line brings.
#[derive(Clone)]
pub(crate) enum Gives {
    /// each with its path behind the module and its name here
    Items(Vec<(GlobalId, String, String)>),
    /// the module, under this name
    Module(String),
}

/// The first spelling of `name` that is free, with each of its parts; an operator's name is primed part by part.
pub(crate) fn first_free(name: &str, taken: &dyn Fn(&str) -> bool) -> String {
    let free = |it: &String| !taken(it) && !parts_of(it).any(taken);
    let mut spellings = (0..).map(|k| each_part_primed(name, k));
    spellings.find(free).expect("they have no end")
}

impl Applied {
    fn way(&self, g: GlobalId, passes: &Passes) -> Option<(&str, Option<Fixity>)> {
        (!passes.is_empty()).then_some(())?;
        let from = self.ways.partition_point(|it| it.0 < g);
        // (a shortcut other than the line's own is nothing that a text can say)
        let same = |it: &&Way| {
            it.1 == *passes && [passes.steps(), it.1.fewest()].contains(&passes.fewest())
        };
        let its = (self.ways[from..].iter().take_while(|it| it.0 == g)).find(same)?;
        Some((&its.2, its.3))
    }
}

/// What the loader tells a scope checker of a module's surroundings, as far as it bears on a built module's header.
pub(crate) struct Told {
    /// [`crate::scope::Scoper::with_loaded`]
    pub available: std::sync::Arc<crate::scope::LoadedModules>,
    /// [`crate::scope::Scoper::with_private_links`]
    pub private_links: Vec<String>,
    /// [`crate::scope::Scoper::with_homes`]
    pub homes: std::sync::Arc<Map<crate::scope::FileId, String>>,
    /// [`crate::scope::Scoper::read_once_with`]
    pub mod_lines: Option<std::sync::Arc<crate::session::tree::ModLines>>,
}

/// What the print does with a group. Each is written at first; what antt's own scope checker then makes of the text decides ([`Net`]).
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum How {
    /// it is written, from its tree
    Written,
    /// It is written again, under the next names of the supply: it did not read back as it was built, and what it spelled is struck ([`Printing::strikes`]).
    /// If that mends it, it stays so.
    Again,
    /// Other names did not mend it, so it is written once more, under its first names, with each operator that has all its arguments in prefix form, `◌+◌ a b`. What a reader makes of
    /// `a + b` hangs on every name in scope that begins like `◌+◌` (`fixity.rs`, `led_fixity`), and on whether other constructors share the name. If that mends it, it stays so.
    Prefix,
    /// it is written, under a line that says with what words antt's own scope checker refuses it
    Refused(String),
    /// a line stands for it: antt's own scope checker would read it as something other than what was built
    LeftOut,
}

/// What a line at the end of a print says of the text as a whole.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum OfTheWhole {
    /// antt's own scope checker refuses something in it that is no group's, with these words
    Refused(String),
    /// it could not read the text, or some of it, on this run
    NotRead,
    /// it still reads this group otherwise, in this way, after the last round ([`MOST_ROUNDS`])
    Still(String, String),
}

/// What came of writing a group.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Held {
    /// the print does not hold it: a line stands for it
    No,
    /// The print holds it, as the text that scopes to its tree. (The shapes that a host can build and no text gives, and that mean the same as one which a text does give, are evened
    /// out on both sides before the trees are compared: `print/net.rs`.)
    AsBuilt,
}

/// What stands at one place of a print.
pub(crate) enum Part {
    /// a group that has passed the session's check
    Group {
        group: Box<Scoped>,
        /// the ids that the session gave its names
        minted: Vec<(TokIx, GlobalId)>,
        /// of an `open` line, the fields that the session found for its names
        fields: Option<FieldsOpened>,
        /// what the session calls it
        name: String,
        /// those of its declarations that antt refused as they were built, by their names in the module's report: each was rejected, or was skipped for the sake of
        /// another that was not admitted
        refused: Vec<String>,
        /// the host's comment on it, line by line ([`Kept::says`])
        said: Vec<String>,
    },
    /// a line that says that this is left out, and why ([`Printing::left_out_under`]); the `module _` blocks that it stands in, outermost first, if they are known; and the
    /// host's comment on it
    LeftOut(String, &'static str, Option<Vec<ModuleId>>, Vec<String>),
    /// a comment of the host's that no group follows ([`Printing::says_after_all`])
    Said(Vec<String>),
    /// the line that says that the module stopped ([`Printing::ends_early`])
    EndsEarly,
}

impl Kept {
    /// The module's header, as its plug-in gave it.
    pub(crate) fn headed(
        &mut self,
        children: &[crate::session::Child],
        uses: &[crate::session::entry::UseLine],
    ) {
        (self.children, self.uses) = (children.to_vec(), uses.to_vec());
    }

    pub(crate) fn group(
        &mut self,
        tk: Toks<'_>,
        group: &Scoped,
        (minted, fields): (&[(TokIx, GlobalId)], Option<FieldsOpened>),
        name: String,
        refused: Vec<String>,
    ) {
        // (one table, over one text, for every group of an entry)
        if self.src.len() != tk.src().len() {
            self.src = tk.src().to_string();
        }
        self.toks.catch_up(tk.tokens());
        self.parts.push(Part::Group {
            group: Box::new(group.clone()),
            minted: minted.to_vec(),
            fields,
            name,
            refused,
            said: std::mem::take(&mut self.said),
        });
    }

    fn groups(&self) -> impl Iterator<Item = &Scoped> {
        self.parts.iter().filter_map(|part| match part {
            Part::Group { group, .. } => Some(&**group),
            _ => None,
        })
    }

    /// How many level parameters the `module` line has and whether it binds terms, if a group stands under it; and whether all do.
    pub(crate) fn under_the_line(&self) -> (Option<(u32, bool)>, bool) {
        let line = |g: &Scoped| {
            let member = g.below().next().filter(|_| g.modules.is_empty());
            let first = member.unwrap_or(g).modules.first();
            let first = first.filter(|it| it.0 == ModuleId::OF_THE_LINE)?;
            Some((first.2, !first.1.is_empty()))
        };
        let all = self.groups().all(|g| line(g).is_some());
        (self.groups().find_map(line), all)
    }

    /// The groups that `Group::parameters` or `Group::arguments` made, each with its index among the parts, its definition and its value.
    fn lists(&self) -> impl Iterator<Item = (usize, &Scoped, GlobalId, TmRef)> {
        let parts = self.parts.iter().enumerate();
        parts.filter_map(|(k, part)| match part {
            Part::Group { group, minted, .. } => match &group.kind {
                ScopedKind::Open { names, openee, .. } if names.is_empty() => {
                    Some((k, &**group, minted.first()?.1, *openee))
                }
                _ => None,
            },
            _ => None,
        })
    }

    /// Puts first the group that takes the parameters of the `module` line as a text's line does, if there is one, and gives its definition. `so_named`: whether a definition is named [`crate::scope::PARAMETERS`].
    pub(crate) fn parameters_first(
        &mut self,
        so_named: &dyn Fn(GlobalId) -> bool,
    ) -> Option<GlobalId> {
        let (at, _, takes, _) = self.lists().find(|(_, g, def, value)| {
            matches!(g.ast.get(*value), Tm::RecordLit(fields) if fields.is_empty())
                && so_named(*def)
                && !g.private
                && g.modules.len() == 1
        })?;
        self.parts[..=at].rotate_right(1);
        Some(takes)
    }

    /// The `Group::arguments` definitions whose value applies a global, each with its blocks and that global.
    pub(crate) fn terms_given(&self) -> Vec<(GlobalId, Vec<ModuleId>, GlobalId)> {
        let given = self.lists().filter_map(|(_, g, def, mut value)| {
            while let Tm::App(f, _) = g.ast.get(value) {
                value = *f;
            }
            match g.ast.get(value) {
                Tm::Head(Head::Global(to, passes)) if passes.is_empty() => {
                    Some((def, g.blocks(), *to))
                }
                _ => None,
            }
        });
        given.collect()
    }

    /// The names that are written best, or only, as names that pass their arguments: operators, what stands bare among a tactic's arguments or in a set, what passes terms, and what is
    /// `far`: no import has a name for it that passes nothing. Each once, in the order met; for a derived name, its data type.
    pub(crate) fn want_a_name(&self, far: &dyn Fn(GlobalId) -> bool) -> Vec<(GlobalId, Passes)> {
        let (mut wanted, mut todo) = (Vec::new(), Vec::from_iter(self.groups()));
        todo.reverse();
        while let Some(g) = todo.pop() {
            let (entries, a_set) = (
                g.ast.among_the_arguments_of_tactics(),
                matches!(g.kind, ScopedKind::Ruleset { .. }),
            );
            for (at, t) in (0..).map(TmRef).zip(g.ast.terms()) {
                let (head, wants) = match t {
                    Tm::OpApp { op, .. } => (op, true),
                    Tm::Head(head) => (head, a_set || entries.contains(&at)),
                    _ => continue,
                };
                let (item, passes) = match head {
                    Head::Global(item, passes) => (*item, passes),
                    Head::Derived(it) => (it.sort, &it.passes),
                    _ => continue,
                };
                let terms = passes.rows().next().is_some();
                if (terms || !passes.levels().is_empty())
                    && passes.binder().is_none()
                    && !wanted.contains(&(item, passes.clone()))
                    && (wants || terms || far(item))
                {
                    wanted.push((item, passes.clone()));
                }
            }
            todo.extend(g.below());
        }
        wanted
    }

    /// [`crate::ast::over_bounds`] of what each name passes, by the bounds of its group.
    pub(crate) fn join_with_the_bounds(&mut self) {
        let groups = self.parts.iter_mut().filter_map(|part| match part {
            Part::Group { group, .. } => Some((&mut **group, Default::default())),
            _ => None,
        });
        let mut todo = Vec::from_iter(groups);
        while let Some((g, around)) = todo.pop() {
            let its = g.ast.levels_at_least(usize::MAX).ok();
            let bounds = its.filter(|it| !it.is_empty()).unwrap_or(around);
            for t in g.ast.terms_mut().filter(|_| !bounds.is_empty()) {
                if let Tm::Head(head) | Tm::OpApp { op: head, .. } = t {
                    match head {
                        Head::Global(_, it) => *it = crate::ast::over_bounds(it, &bounds),
                        Head::Derived(it) => {
                            it.passes = crate::ast::over_bounds(&it.passes, &bounds)
                        }
                        _ => {}
                    }
                }
            }
            todo.extend(g.below_mut().map(|below| (below, bounds.clone())));
        }
    }

    /// Whether a name in some group passes something.
    pub(crate) fn a_name_passes(&self) -> bool {
        let mut todo = Vec::from_iter(self.groups());
        std::iter::from_fn(|| todo.pop().inspect(|g| todo.extend(g.below())))
            .any(|g| g.ast.a_name_passes())
    }

    /// The spellings that the groups bind or declare, anywhere.
    pub(crate) fn names_bound(&self, stack: antt_terms::StackBudget) -> TextSet<String> {
        let (tk, no_name) = (self.toks(), |_| Arc::from(""));
        let of = |g: &Scoped| {
            let key = crate::incr::key::GroupKey::scoping_fault_and_binders(tk, &no_name, g, stack);
            let binders = key.1.into_iter().map(|it| it.0).collect();
            // (the value of a line has no name in the print)
            let a_line = matches!(g.kind, ScopedKind::Open { .. });
            let members = if a_line { Vec::new() } else { g.members() };
            [binders, members, g.names_opened()].concat()
        };
        (self
            .groups()
            .flat_map(of)
            .map(|tok| tk.text(tok).to_string()))
        .collect()
    }

    /// [`Ast::write_out_what_names_pass`], in each group, but for what has a way, and for what is marked `pattern`, whose calls are read by their text.
    pub(crate) fn write_out_what_names_pass(
        &mut self,
        own: &dyn Fn(GlobalId, &Passes) -> Option<usize>,
        pattern: &dyn Fn(GlobalId) -> bool,
    ) {
        let applied = &self.applied;
        for part in &mut self.parts {
            let mut todo = match part {
                Part::Group { group, .. } => vec![&mut **group],
                _ => continue,
            };
            let under = todo[0].blocks().first() == Some(&ModuleId::OF_THE_LINE);
            while let Some(g) = todo.pop() {
                // (in a block's own header the lines of the block are not yet in force)
                let line = g.modules.first().filter(|_| applied.as_a_line.is_none());
                let types = line.iter().flat_map(|it| &it.1).map(|b| b.ty);
                let above = g.ast.reached_from(types.collect());
                let stay = |at: TmRef, g, passes: &Passes| {
                    let closed = passes.levels().iter().flatten().all(|l| l.params_below(0));
                    let in_force = closed || (under && !above[at.0 as usize]);
                    pattern(g) || (in_force && applied.way(g, passes).is_some())
                };
                // (the entries of a set are no terms)
                if !matches!(g.kind, ScopedKind::Ruleset { .. }) {
                    g.ast.write_out_what_names_pass(own, &stay);
                }
                todo.extend(g.below_mut());
            }
        }
    }

    /// The host's comment on the group that it submits next: `words`, line by line.
    pub(crate) fn says(&mut self, words: &str) {
        self.said.extend(words.lines().map(str::to_string));
    }

    /// No group follows: what the host has said since the last one stands by itself.
    pub(crate) fn ends(&mut self) {
        if !self.said.is_empty() {
            self.parts.push(Part::Said(std::mem::take(&mut self.said)));
        }
    }

    pub(crate) fn left_out(
        &mut self,
        what: String,
        why: &'static str,
        under: Option<Vec<ModuleId>>,
    ) {
        let said = std::mem::take(&mut self.said);
        self.parts.push(Part::LeftOut(what, why, under, said));
    }

    pub(crate) fn ends_early(&mut self) {
        self.ends();
        self.parts.push(Part::EndsEarly);
    }

    /// The table that the kept groups' names are in.
    pub(crate) fn toks(&self) -> Toks<'_> {
        Toks::new(&self.src, &self.toks)
    }
}

/// What a walk over a module tells whoever chooses `use` lines for its print ([`lines`]).
#[derive(Default)]
pub(crate) struct Noted {
    /// the items of other modules that the header gives no way to write, so that they were written by their whole names
    pub whole: Set<GlobalId>,
    /// those of them that stand elsewhere than among names to unfold or before a constructor
    pub whole_in_a_term: Set<GlobalId>,
    /// those of them whose whole names would not read back, and of such a constructor its data type
    pub shut: Set<GlobalId>,
    /// The items that the tree applies as operators, and that the module's text cannot: those of other modules that no line brings, and any whose section stands where its name stays hidden
    /// ([`Pen::makes_way_for_a_section`]). (A line can bring those of other modules.)
    pub operators: Set<GlobalId>,
    /// those of them that the tree applies with a place left open: a section has no other form than the operator's, so such a one is brought under another name if its own is taken
    pub in_sections: Set<GlobalId>,
    /// The items of which the tree has a section that is theirs alone, each with which places of that section are filled. One whose name cannot write the section, or is shared by constructors,
    /// for all of which a reader takes it, is brought under a name of its own besides, unless it has one that can.
    pub alone_in_sections: Set<(GlobalId, Vec<bool>)>,
    /// Every spelling of the module's own: what it declares, binds and opens, by the names in the tree and by those in the print, with the
    /// parts of those that are shaped like an operator's name. (Not a label, which is looked up in a type and not in the scope.)
    pub own: TextSet<String>,
    /// the items that an author's `do` blocks looked up under the items' own names, and that a block in the print would not find. (A line can bring those of other modules.)
    pub looked_up: Set<GlobalId>,
    /// where the tree has several constructors under one name, of which the type decides: that name, and the constructors, in the tree's order.
    /// The one name may be brought for them all.
    pub shared: Set<(String, Vec<GlobalId>)>,
    /// those of them whose every text is hidden at some place: a row that denotes just these gives another
    pub shared_and_hidden: Set<Vec<GlobalId>>,
    /// Every spelling that the walk met: the names in the tree, with the parts of those that are shaped like an operator's, and the first name of every
    /// name that it wrote. (Not what it respelled a name to: a further walk may choose that again.)
    pub written: TextSet<String>,
    /// the names that stood in the way of a later group's, when they were written already: a further walk respells them ([`Printing::again`])
    pub in_the_way: Set<Early>,
    /// The first walk met a section that it could not write ([`Pen::op_app`]). A line that is chosen after that walk may bring the operator, so the walk does not count it against
    /// the group yet, and a further walk is owed.
    pub a_section_waits: bool,
}

/// A name that one group's walk writes and that is in view in later groups' walks. Those cannot respell it: only a further walk over the module can.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Early {
    /// a variable of a `module _` block's header; or of a pun, `{x}` or a field's label, which its own group's walk cannot respell either ([`Pen::pun`], [`Pen::bound_apart`])
    Parameter(BinderId),
    /// the name that an `open` line gives a field, by that name's token
    Opened(TokIx),
}

// ------------------------------------------------------------------------------- the module's state

/// A name that an `open` line in force brings.
struct Opened {
    /// the opened value: its head, and the labels of the projections from it
    head: Head,
    labels: Vec<String>,
    field: String,
    /// what the name stands for: the field, if the record has it
    stands: Stands,
    /// the name as the print's line spells it
    name: Arc<str>,
    /// the name's token in the tree
    tok: TokIx,
    fixity: Option<Fixity>,
    /// how many blocks stood open where the line stands: it leaves with the innermost
    depth: usize,
}

/// A `module _` block that stands open, with what its header bound.
struct Block {
    id: ModuleId,
    levels: Vec<(Arc<str>, PlaceId)>,
    /// each with whether text finds it by its spelling, so that no walk can respell it
    binders: Vec<(BinderId, Arc<str>, PlaceId, bool)>,
    /// those of them that the header spells otherwise than they were built: as built, as written
    respelled: Vec<(Arc<str>, Arc<str>)>,
    /// its first group's place in `spelled_by_group`
    begins: usize,
}

/// Where a bare name of the module's comes from. Of two of one spelling a reader finds the one that comes later in this order; constructors from one place share the spelling.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Source {
    Prelude,
    /// a `use` line, the module's or the print's own
    Line,
    /// a declaration of the module's
    Module,
}

/// The variables that a `module _` block's header binds ([`Pen::block_header`]): each one's id, its entry of [`Pen::bound`], whether text finds it by its spelling, and its
/// name as it was built.
type Parameters = Vec<(BinderId, u32, bool, Arc<str>)>;

/// [`Printing::stands_at`]
type StandsAt = ((usize, usize), usize, Option<DeclSort>, Vec<Waiting>);

/// A line on a group that is left out ([`Printing::left_out_under`]): the group's blocks, the host's comment on the group, the line.
type Waiting = (Vec<ModuleId>, Vec<String>, String);

/// The print of one module in the making.
#[derive(Default)]
pub(crate) struct Printing {
    out: Printed,
    home: Home,
    /// the texts `Q.x` that mean a member of the item `Q`, and not the `x` of the module that the header brings as `Q` too
    covered: TextSet<String>,
    /// the operators that the module's text can write in operator form where the print stands: each one's bare name and fixity
    operators: Map<GlobalId, (Arc<str>, Option<Fixity>)>,
    /// The parts of every name of the module so far that is shaped like an operator's, with a fixity or without. (Those of `open` lines' names are
    /// counted with the names in view: [`Pen::parts`].) A reader takes a bare name so spelled for the part: so no binder is spelled so, and a name that is stands in parentheses.
    parts: TextSet<String>,
    /// the spellings that the module has: what its header brings, items' names and modules', what it has declared so far, and what its `open` lines have brought
    taken: TextSet<String>,
    /// what a reader finds, behind every name in view, for each of them that is an item's: the items, which are several where constructors share the spelling, and where they come from
    brought: TextMap<String, (Source, Vec<GlobalId>)>,
    /// [`Kept::applied`]
    applied: Applied,
    /// the leaves that are written under the `module` line, since they name its level parameters, each with whether its path stands behind `package.`: those that the module states, and the print's own
    under_the_line: [Vec<(Leaf, bool)>; 2],
    /// the group in hand stands under that line
    is_under_the_line: bool,
    /// how long the text and the list of places were where that line begins
    line_begins: (usize, usize),
    /// only `use` lines stand below that line so far, so the next one needs no blank line
    header_goes_on: bool,
    /// the lines in force that give terms ([`Giving::by`]), each with how many blocks stood open where it stands
    given: Vec<(GlobalId, usize)>,
    /// those of them that name a module before a dot
    modules: TextSet<String>,
    /// those of them that the module has declared so far: no `open` line may bring such a name
    declared: TextSet<String>,
    /// what an earlier walk over the module found in the way ([`Noted::in_the_way`]): each is respelled where it is written
    respelled: Set<Early>,
    /// every spelling that an earlier walk met anywhere in the module: nothing is respelled to one of them
    met: TextSet<String>,
    /// [`Printing::will_declare`]
    declared_by_some_group: TextSet<String>,
    /// In the group in hand a closed operator that is an argument stands bare. A reader may take it otherwise: another operator may go on at its first part (`◌⟪◌⟫` beside
    /// `⟪◌⟫`), or begin with it (`⟪◌`). So not where the group is tried again.
    spares_parentheses: bool,
    /// the spellings that are struck ([`Printing::strikes`])
    struck: TextSet<String>,
    /// the group in hand is tried again ([`How::Again`]): its binders keep clear of what is struck too
    again_under_other_names: bool,
    /// the group in hand is tried with no operator form but a section's ([`How::Prefix`])
    prefix_alone: bool,
    /// for each group so far, in their order: every spelling that its walk met, with those of the headers that were opened for it ([`Printing::spelled_by_group`])
    spelled_by_group: Vec<Vec<String>>,
    /// those of them that are constructors', or marked `pattern`, which a pattern's variable cannot be spelled like
    constructors: TextSet<String>,
    /// what stands in the print for each declaration under a generated name, and for each item that a line of the print's own is for
    renamed: Map<GlobalId, Arc<str>>,
    /// constructors that share a row, and the text that means that row behind a name for its module, if the module has one
    together: Vec<(Together, Option<String>)>,
    blocks: Vec<Block>,
    /// of what was declared in blocks with parameters, the outermost of these
    declared_in: Map<GlobalId, ModuleId>,
    opened: Vec<Opened>,
    /// what the last line written is, for the blank line before the next; `None` at the head of the text or of a block
    last: Option<DeclSort>,
    noted: Noted,
    /// the fixity lines that the print has so far, those of `where` blocks apart: the name, the fixity
    fixity_lines: Vec<(String, Fixity)>,
    /// those of the group in hand, which join the others if the group is printed
    fixity_lines_of_this_group: Vec<(String, Fixity)>,
    /// Lines on groups that are left out, which wait until it is known what comes next ([`Printing::left_out_under`]), in their order.
    waiting: Vec<Waiting>,
    /// the host's comment on the part in hand, until it is written: above the group, or above the line that stands for it
    said: Vec<String>,
    /// the walk is a further one over the module ([`Printing::again`]): the print's own `use` lines have been chosen
    further: bool,
}

/// Why a group is left out in which `name` is hidden by a nearer name of that spelling which cannot be respelled ([`Pen::uses_as`], [`Pen::written`]).
fn hidden(name: &str) -> String {
    let name = crate::names::shown(name);
    format!(
        "`{name}` is hidden in it by a nearer `{name}` that cannot be respelled, and the surface language has no way yet to say which is meant"
    )
}

/// Why a group is left out that binds `name` where a `module _` block around it has an implicit parameter of that name too ([`Pen::joins_the_blocks`]).
fn twice_in_one_telescope(name: &str) -> String {
    let name = crate::names::shown(name);
    format!(
        "both it and a `mod _` block around it have an implicit parameter `{name}`: rename one where it is built. (Text finds an implicit parameter by its name, so the print can rename neither, and no text has both.)"
    )
}

/// The words of the line above the record `name`, some of whose parameters the print spells otherwise than they were built ([`Pen::finish`]): each as built, and as written.
fn another_record(name: &str, respelled: &[(Arc<str>, Arc<str>)]) -> String {
    let shown = |(built, written): &(Arc<str>, Arc<str>)| {
        let (built, written) = (crate::names::shown(built), crate::names::shown(written));
        format!("`{built}` as `{written}`")
    };
    let respelled: Vec<String> = respelled.iter().map(shown).collect();
    format!(
        "`{}` reads back as another kernel item than was built (no verdict changes): this print writes {}, and a record's item holds its parameters' names, those of the `mod _` blocks around it too. To keep the item, rename them where they are built.",
        crate::names::shown(name),
        respelled.join(", ")
    )
}

/// Why a group is left out for the sake of constructors that share a name ([`Pen::constructor`]).
const NO_SHARED_NAME: &str = "no name here means each of the constructors that share a name in it, and that name means something else here";

/// Why a group is left out that holds a section which the print cannot write as one where it stands ([`Pen::op_app`]).
const A_SECTION_THAT_IS_NOT_WRITTEN: &str = "it holds an operator with a place left open, a section, which this print cannot write here: the operator has no fixity, or cannot be written by its bare name here; or every place is open, or a place that is filled is not at an end of the name";

/// Why a group is left out in which a level is raised by more than one numeral of a text says ([`Pen::level`]).
const A_LEVEL_PAST_THE_GRAMMAR: &str =
    "a level in it is raised by more than a numeral of a text can say";

/// Why an `open` line is left out in whose value a hole stands ([`Pen::open_line`]).
const A_HOLE_IN_AN_OPEN: &str =
    "a hole stands in the value that it opens, which a front end can build and no text can write";

/// Why a group is left out that [`Pen::applied_line`] cannot write.
const NO_MODULE_LINE: &str = "it takes the parameters of the file's `mod … where` line, and this print has no such line for it";
const NO_USE_LINE: &str =
    "it gives arguments to a module, and this print cannot write them as a `use` line";
const A_HOLE_IN_A_USE: &str =
    "a hole stands among the arguments that it gives to a module, and no text can write that";

/// The words of the line that says that `what` does not read back as it stands in the print, with the reader's own words, cut short.
fn does_not_read_back(what: &str, refusal: &str) -> String {
    // (what stands in parentheses there are numbers for whoever looks into it, which hang on the session's ids)
    let refusal = refusal
        .split(" (written out as bytes")
        .next()
        .unwrap_or(refusal);
    let one_line = refusal.split_whitespace().collect::<Vec<_>>().join(" ");
    let said = match one_line.char_indices().nth(MOST_OF_A_REFUSAL) {
        Some((at, _)) => format!("{}…", &one_line[..at]),
        None => one_line,
    };
    format!("{what} does not read back as it stands here (no verdict changes): {said}")
}

/// How many characters of a reader's refusal a line of the print shows ([`Printing::does_not_read_back`]).
const MOST_OF_A_REFUSAL: usize = 160;

/// How often a module's print is written, read by antt's own scope checker, and written again otherwise ([`How`]). What is still read otherwise after the last time
/// gets a line at the print's end.
pub(crate) const MOST_ROUNDS: usize = 8;

#[cfg(test)]
thread_local! {
    /// a test's own number in the place of [`MOST_ROUNDS`]
    pub(crate) static ROUNDS_IN_THIS_TEST: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
    /// a test has the header's `use` lines written without their `pub`, to see that whoever reads the print back tells ([`tables_differ`])
    pub(crate) static NO_LINE_IS_PUB_IN_THIS_TEST: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// [`MOST_ROUNDS`], or a test's own number.
pub(crate) fn most_rounds() -> usize {
    #[cfg(test)]
    if let Some(rounds) = ROUNDS_IN_THIS_TEST.get() {
        return rounds;
    }
    MOST_ROUNDS
}

/// The line above the `use` lines that a print has and its module does not state.
const THE_PRINTS_OWN: &str =
    "-- the `use` lines below are this print's own: the module states none of them";

impl Printing {
    /// The print begins: of a module whose items are written as `home` says. `covered`: [`Printing::covered`].
    pub(crate) fn begins(&mut self, home: Home, covered: &[String]) {
        *self = Printing {
            home,
            covered: covered.iter().cloned().collect(),
            ..Printing::default()
        };
    }

    /// The walk that begins is a further one over the module: it respells what the walks before it found in the way, `early`, and nothing to a spelling that
    /// the last of them met anywhere in the module.
    pub(crate) fn again(&mut self, early: &Set<Early>, last: &Noted) {
        self.further = true;
        self.respelled.absorb_copies(early);
        self.met.extend(last.written.sorted().cloned());
    }

    /// Under these spellings a group did not read back as it was built, so the next names of the supply are tried. What has a generated name, and so none
    /// of its own, is not to be spelled like one of them: a declaration or a `module _` block's parameter anywhere in the module, since those are in view of other groups;
    /// a binder in the group that is tried again ([`How::Again`]).
    pub(crate) fn strikes(&mut self, struck: &TextSet<String>) {
        self.struck.extend(struck.sorted().cloned());
    }

    /// The groups of the module declare or open these names, which are given or written: a later group's among them. A declaration with a generated name is not spelled like one of
    /// them, and nothing is respelled to one.
    pub(crate) fn will_declare(&mut self, names: impl Iterator<Item = String>) {
        self.declared_by_some_group.extend(names);
    }

    /// For each group, in their order: every spelling that its walk met.
    pub(crate) fn spelled_by_group(&mut self) -> Vec<Vec<String>> {
        std::mem::take(&mut self.spelled_by_group)
    }

    /// From here on `name` can be written bare, denotes `g`, which is of this kind, and has this fixity. But a name of the prelude's that the module will declare or open denotes nothing
    /// until then.
    pub(crate) fn brings(
        &mut self,
        from: Source,
        name: &str,
        g: GlobalId,
        kind: GlobalKind,
        fixity: Option<Fixity>,
    ) {
        self.taken.insert(name.to_string());
        let covered = from == Source::Prelude && self.declared_by_some_group.contains(name);
        match self.brought.get_mut(name) {
            _ if covered => _ = self.brought.insert(name.to_string(), (from, Vec::new())),
            Some((before, items)) if *before == from => items.push(g),
            // (what the name meant until now is hidden)
            hidden => {
                if hidden.is_some() {
                    self.constructors.remove(name);
                    self.operators.retain(|_, (bare, _)| **bare != *name);
                }
                self.brought.insert(name.to_string(), (from, vec![g]));
            }
        }
        if matches!(kind, GlobalKind::Con { .. }) {
            self.constructors.insert(name.to_string());
        }
        self.parts.extend(parts_of(name).map(str::to_string));
        if in_force(name, fixity) && !covered {
            self.operators.insert(g, (name.into(), fixity));
        }
    }

    /// [`Self::brings`], of a name that passes levels: it is the operator's name at those alone ([`Applied::ways`]).
    pub(crate) fn brings_applied(&mut self, name: &str, g: GlobalId, kind: GlobalKind) {
        let plain = self.operators.remove(&g);
        self.brings(Source::Line, name, g, kind, None);
        self.operators.remove(&g);
        (self.operators).extend(plain.filter(|it| *it.0 != *name).map(|it| (g, it)));
    }

    /// After [`Self::brings`]: a pattern reads `name` as it reads a constructor's, if it is `marked` `pattern`.
    pub(crate) fn matches(&mut self, name: &str, marked: bool) {
        if marked {
            self.constructors.insert(name.to_string());
        }
    }

    /// The module's header: a `mod` line for each child that is given for it, by name, and the `use` lines, on which each leaf stands with what it
    /// brought. `in_scope`: whether the path of the leaf of that number begins with another line's name. `own`: the leaves that the print has beside those that the module states ([`lines`]).
    pub(crate) fn header(
        &mut self,
        rows: &Rows<'_>,
        children: &[crate::session::Child],
        uses: &[(&crate::session::entry::UseLine, Stands)],
        in_scope: &dyn Fn(usize) -> bool,
        own: &[(&crate::session::entry::UseLine, Stands)],
    ) {
        // A line that is given as data begins at the libraries. A reader of the text looks for its first name in the module's own scope first: so the path
        // stands behind `package.` where a child, a name that another line gives or a declaration of the module is spelled like that name.
        let given_by = |leaf: &crate::session::entry::UseLine| {
            let last = leaf.path.rsplit('.').next().unwrap_or(&leaf.path);
            let gives = (leaf.rename.as_ref()).map_or(last, |rename| rename.canonical());
            antt_text::atoms::canonical(gives).into_owned()
        };
        let hidden: Set<*const crate::session::entry::UseLine> = (uses.iter().chain(own))
            .enumerate()
            .filter_map(|(k, (leaf, _))| (!in_scope(k)).then_some(*leaf))
            .filter(|leaf| {
                let first = first_name(&leaf.path);
                children.iter().any(|child| child.name == first)
                    || self.declared_by_some_group.contains(first)
                    || (uses.iter().chain(own))
                        .any(|(other, _)| !std::ptr::eq(*other, *leaf) && given_by(other) == first)
            })
            .map(std::ptr::from_ref)
            .collect();
        let a_module = |(leaf, brought): &&(&crate::session::entry::UseLine, Stands)| {
            matches!(brought, Stands::Module(_)) || leaf.form == Some(LeafForm::Module)
        };
        let brought = uses.iter().chain(own).filter(a_module);
        (self.modules).extend(brought.map(|(leaf, _)| given_by(leaf)));
        (self.modules).extend(children.iter().map(|child| child.name.clone()));
        let as_a_line = self.applied.as_a_line.is_some();
        let mut here = |all: &[(&crate::session::entry::UseLine, Stands)], whose: usize| {
            let mut here = Vec::new();
            for (leaf, stands) in all {
                let rooted = hidden.contains(&std::ptr::from_ref(*leaf));
                let mut leaf = (*leaf).clone();
                let levels = leaf.applied.iter().flat_map(|it| it.1.levels());
                let closed = levels.flatten().all(|l| l.params_below(0));
                // (no line in a block takes a mark)
                if !closed && !as_a_line && (leaf.public || leaf.unfoldable) {
                    leaf.applied = None;
                }
                match closed || leaf.applied.is_none() {
                    true => here.push(((leaf, stands.clone()), rooted)),
                    false => self.under_the_line[whose].push(((leaf, stands.clone()), rooted)),
                }
            }
            here
        };
        let (uses, own) = (here(uses, 0), here(own, 1));
        let mut pen = Pen::new(self, rows, &[]);
        // (a host gives them in whatever order it has them)
        let mut children: Vec<_> = children.iter().collect();
        children.sort_by(|a, b| a.name.cmp(&b.name));
        for child in children {
            pen.line(DeclSort::Import);
            if child.public {
                pen.rw(Rw::Pub);
            }
            pen.rw(Rw::Mod);
            let whole = format!("{}{}", pen.p.home.prefix, child.name);
            pen.written(
                &child.name,
                Mark::Is(Stands::Module(whole.into())),
                Span::default(),
            );
        }
        pen.leaves(&uses);
        if let Err(why) = pen.finish() {
            self.left_out("the header", &why);
        }
        if own.is_empty() {
            return;
        }
        self.out.text += THE_PRINTS_OWN;
        self.out.text.push('\n');
        let mut pen = Pen::new(self, rows, &[]);
        pen.leaves(&own);
        if let Err(why) = pen.finish() {
            self.left_out("the header", &why);
        }
    }

    /// From here on the item `g` is written as `text`, which a line makes mean it. A name that the print chose for a module is hidden by nothing in the module; a stated
    /// module's name may be.
    pub(crate) fn writes(&mut self, g: GlobalId, text: &str) {
        self.renamed.insert(g, text.into());
    }

    /// From here on each set of constructors is written by its text, where the tree has them under one name.
    pub(crate) fn writes_together(&mut self, rows: &[(Together, Option<String>)]) {
        self.together = rows.to_vec();
    }

    /// What the walk so far tells whoever chooses the print's own lines.
    pub(crate) fn noted(&self) -> &Noted {
        &self.noted
    }

    /// Whether a reader of the module takes the bare name `name` for something: a name that the header brings or the module has declared, or a
    /// part of an operator's name among those.
    pub(crate) fn has(&self, name: &str) -> bool {
        self.taken.contains(name) || self.parts.contains(name)
    }

    /// Whether a line of the header brings the bare name `name`, or the module has declared it.
    fn names(&self, name: &str) -> bool {
        (self.brought.get(name)).is_some_and(|(from, _)| *from != Source::Prelude)
    }

    /// Whether a group above the one in hand, in the innermost block, may have written `name` for what the header brings.
    fn written_above(&self, name: &str) -> bool {
        let begins = self.blocks.last().map_or(0, |block| block.begins);
        let above = &self.spelled_by_group[begins..self.spelled_by_group.len() - 1];
        self.names(name)
            && (above.iter().flatten()).any(|it| it == name || parts_of(name).any(|p| it == p))
    }

    /// Whether the name by which a text of the module applies `g` as an operator means other items too: constructors that share it, for all of which a reader takes it.
    pub(crate) fn shares_its_operator(&self, g: GlobalId) -> bool {
        let several = |(_, items): &(Source, Vec<GlobalId>)| items.len() > 1;
        let shared = |(name, _): &(Arc<str>, _)| self.brought.get(&**name).is_some_and(several);
        self.operators.get(&g).is_some_and(shared)
    }

    /// Whether the name by which a text of the module applies `g` as an operator has no form for an application of which these places are `filled` ([`has_a_form_for`]): a stated line may
    /// give an operator a name of any shape.
    pub(crate) fn is_known_by_a_name_with_no_form_for(&self, g: GlobalId, filled: &[bool]) -> bool {
        let formless = |(known, _): &(Arc<str>, _)| !has_a_form_for(known, filled);
        self.operators.get(&g).is_some_and(formless)
    }

    /// An operator's name that means `g` and nothing else, if the header brings one or the module has declared one: the first in the order of spellings that has a form for an application of
    /// which these places are `filled` ([`has_a_form_for`]). Whether something hides it at a place is the caller's to ask.
    pub(crate) fn operator_of_its_own(&self, g: GlobalId, filled: &[bool]) -> Option<&str> {
        let (_, fixity) = self.operators.get(&g)?;
        let fits = |name: &str| in_force(name, *fixity) && has_a_form_for(name, filled);
        (self.brought.sorted())
            .find(|(name, (_, items))| items[..] == [g] && fits(name))
            .map(|(name, _)| name.as_str())
    }

    pub(crate) fn applies(&mut self, applied: &Applied) {
        self.applied = applied.clone();
        for line in &applied.giving {
            if let Gives::Module(name) = &line.gives {
                self.taken.insert(name.clone());
            }
        }
        let modules = applied.lines.iter().filter(|it| it.brings.is_none());
        self.taken.extend(modules.map(|it| it.name().to_string()));
    }

    /// [`Applied::ways`], where the line that gives it is in force.
    fn way(&self, g: GlobalId, passes: &Passes) -> Option<(&str, Option<Fixity>)> {
        // (no block is open while the line's own header is written, if it is written as a block)
        let below_it = self.is_under_the_line && !self.blocks.is_empty();
        let in_force = match passes.steps().first() {
            Some(Step::Terms(by)) => self.given.iter().any(|it| it.0.0 == *by),
            _ => below_it || self.applied.as_a_line.is_some() || passes.begins_below(0),
        };
        (self.applied.way(g, passes)).filter(|_| in_force)
    }

    /// [`Self::way`], at any levels.
    fn some_way(&self, g: GlobalId) -> Option<&str> {
        let from = self.applied.ways.partition_point(|it| it.0 < g);
        let mut its = self.applied.ways[from..].iter().take_while(|it| it.0 == g);
        its.find_map(|it| Some(self.way(g, &it.1)?.0))
    }

    /// How far what is written now is indented.
    fn margin(&self) -> usize {
        let the_line = self.applied.as_a_line.is_some() && !self.blocks.is_empty();
        2 * (self.blocks.len() - usize::from(the_line))
    }

    /// Writes the file's `mod … where` line, below the rest of the header, if it is written as a line. `first`: the first group, with its names' ids.
    pub(crate) fn module_line(
        &mut self,
        rows: &Rows<'_>,
        first: Option<(&Scoped, &[(TokIx, GlobalId)])>,
    ) {
        // (what is said of the print's own lines ends here, if stated ones follow)
        if !self.under_the_line[0].is_empty()
            && self.applied.as_a_line.is_some()
            && self.out.text.contains(THE_PRINTS_OWN)
        {
            self.out.text.push('\n');
        }
        self.line_begins = (self.out.text.len(), self.out.places.len());
        let written = match (self.applied.as_a_line, first) {
            (None, _) => return,
            (Some(_), Some((g, minted))) => {
                let member = g.below().next().filter(|_| g.modules.is_empty());
                self.opens_a_block(rows, minted, (member.unwrap_or(g), 0, 0))
            }
            (Some(levels), None) => {
                let mut pen = Pen::new(self, rows, &[]);
                pen.line(DeclSort::Import);
                pen.begins_a_section(true);
                pen.opens(TokKind::LBrace, None, false);
                for name in primed("ℓ").take(levels as usize) {
                    let no = pen.new_bound(name.into(), true, false, Where::Nowhere);
                    pen.next_kind = Some(antt_ide::TokenKind::Level);
                    pen.name(
                        TokKind::Name,
                        Text::Of(no),
                        Mark::Binds(no),
                        Span::default(),
                    );
                    pen.levels.push(no);
                }
                pen.closes();
                pen.ends_the_head();
                pen.block(|_| {});
                pen.leaves(&pen.p.under_the_line.concat());
                pen.finish().map(|_| ())
            }
        };
        if let Err(why) = written {
            self.left_out("the `mod … where` line", &why);
        }
        (self.last, self.header_goes_on) = (Some(DeclSort::Other), true);
    }

    /// One group that has passed the session's check, with the ids that the session gave its names. `name`: what the session calls
    /// the group, for the line that stands for it if it is left out. `refused`: what antt refused of it as it was built ([`Part::Group`]), which a line above it says. `said`: the host's comment on it, which stands above all that. What is
    /// ill typed as it was built need not be so as it is read: a host can say what no text says, that a `0` is a number and never an end of the interval.
    pub(crate) fn group(
        &mut self,
        rows: &Rows<'_>,
        g: &Scoped,
        (minted, fields): (&[(TokIx, GlobalId)], &[FieldOpened]),
        (name, refused, said): (&str, &[String], &[String]),
        how: &How,
    ) -> Held {
        let name = format!("`{}`", crate::names::shown(name));
        self.said = said.to_vec();
        self.spelled_by_group.push(Vec::new());
        // (a `mutual` block's wrapper lists no blocks: its members do, all the same ones)
        let under = match &g.kind {
            ScopedKind::Mutual(members) => members.first().unwrap_or(g),
            _ => g,
        };
        let blocks = g.blocks();
        self.is_under_the_line = blocks.first() == Some(&ModuleId::OF_THE_LINE);
        self.again_under_other_names = *how == How::Again;
        self.spares_parentheses = !matches!(how, How::Again | How::Prefix);
        self.prefix_alone = *how == How::Prefix;
        if *how == How::LeftOut {
            let why =
                "antt's own scope checker would read it as something other than what was built";
            self.left_out_under(Some(&blocks), &name, why);
            return Held::No;
        }
        let of_an_author = g.what_antt_read();
        self.fixity_lines_of_this_group.clear();
        self.writes_what_waits(&blocks);
        let shared = self.open_of(&blocks);
        self.leaves_all_but(shared);
        // (if the group is left out, the headers that were opened for its sake are taken back)
        let before = self.stands_at();
        let mut outer = 0;
        for (k, (.., nlevels)) in under.modules.iter().enumerate() {
            let own = outer..outer + *nlevels as usize;
            outer = own.end;
            if k < shared {
                continue;
            }
            self.writes_what_waits(&blocks);
            if let Err(why) = self.opens_a_block(rows, minted, (under, k, own.start)) {
                self.goes_back_to(before);
                let with_it = format!("a `mod _` block's header, and with it {name},");
                self.left_out_under(Some(&blocks[..k]), &with_it, &why);
                return Held::No;
            }
        }
        self.writes_what_waits(&blocks);
        // (the lines above the group are written when it is known that the group is: [`Pen::finish`])
        let mut above = self.said.clone();
        let lists = match &g.kind {
            ScopedKind::Open { names, openee, .. } if names.is_empty() => {
                minted.first().map(|it| (it.1, *openee))
            }
            _ => None,
        };
        // (The print is written from the tree alone. Whoever comes from an author's file looks for the author's words.)
        if !of_an_author.is_empty() {
            let what = if lists.is_some() { "this line" } else { &name };
            above.push(format!("in {what} its author wrote:"));
        }
        for at in of_an_author {
            let words = at.text(rows.tk.src()).trim_end().lines();
            above.extend(words.map(|line| format!("  {line}")));
        }
        if !refused.is_empty() {
            let named = |name: &String| format!("`{}`", crate::names::shown(name));
            let all: Vec<String> = refused.iter().map(named).collect();
            above.push(format!(
                "antt refused {} as it was built: the module's report says why",
                all.join(", ")
            ));
        }
        if g.ast.derives_nothing() {
            above.push(format!(
                "{name} was built with no derived definitions, and this text gets them: what uses it may be read otherwise"
            ));
        }
        if let How::Refused(refusal) = how {
            above.push(does_not_read_back(&name, refusal));
        }
        // (the `module` line stands for it, and is written already)
        if lists.is_some_and(|it| Some(it.0) == self.applied.parameters) {
            let line = |said: &String| format!("{}\n", format!("-- {said}").trim_end());
            let (above, (text, places)) =
                (String::from_iter(above.iter().map(line)), self.line_begins);
            self.out.text.insert_str(text, &above);
            for place in &mut self.out.places[places..] {
                place.at = place.at.start + above.len() as u32..place.at.end + above.len() as u32;
            }
            self.out.incomplete |= matches!(how, How::Refused(_));
            self.said.clear();
            return Held::AsBuilt;
        }
        self.header_goes_on &= lists.is_some() && blocks.len() == 1;
        if self.header_goes_on {
            self.last = Some(DeclSort::Import);
        }
        let mut pen = Pen::new(self, rows, minted);
        (pen.above, pen.does_not_read_back) = (above, matches!(how, How::Refused(_)));
        pen.fields = fields;
        match lists {
            Some((by, value)) => pen.applied_line(g, by, value),
            None => {
                pen.declare_all(g, Layer::Member);
                pen.group(g, outer, Standing::Alone);
            }
        }
        if let Err(why) = pen.finish() {
            self.goes_back_to(before);
            self.left_out_under(Some(&blocks), &name, &why);
            return Held::No;
        }
        if self.header_goes_on {
            self.last = Some(DeclSort::Other);
        }
        let gives = |it: &&Block| !(it.levels.is_empty() && it.binders.is_empty());
        if let Some(block) = self.blocks.iter().find(gives) {
            (self.declared_in).extend(minted.iter().map(|it| (it.1, block.id)));
        }
        (self.given).extend(lists.map(|it| (it.0, self.blocks.len())));
        let new = std::mem::take(&mut self.fixity_lines_of_this_group);
        self.fixity_lines.extend(new);
        self.said.clear();
        Held::AsBuilt
    }

    /// Writes the header of the `k`th block that `under` stands in, whose level parameters begin at `from` among the group's; and under the `module` line what waited for it.
    fn opens_a_block(
        &mut self,
        rows: &Rows<'_>,
        minted: &[(TokIx, GlobalId)],
        (under, k, from): (&Scoped, usize, usize),
    ) -> Result<(), String> {
        let (id, binders, nlevels) = &under.modules[k];
        let the_line = *id == ModuleId::OF_THE_LINE;
        let as_a_line = the_line && self.applied.as_a_line.is_some();
        let mut pen = Pen::new(self, rows, minted);
        let levels = &under.levels[from..from + *nlevels as usize];
        let (levels, bound) = pen.block_header(&under.ast, (binders, levels), as_a_line);
        let settled = pen.finish()?;
        let kept = |no: u32| {
            let (name, at) = &settled[no as usize];
            at.map(|at| (Arc::clone(name), at))
        };
        let respelled = (bound.iter())
            .map(|(_, no, _, built)| (Arc::clone(built), Arc::clone(&settled[*no as usize].0)))
            .filter(|(built, written)| built != written);
        self.blocks.push(Block {
            id: *id,
            levels: levels.into_iter().filter_map(kept).collect(),
            respelled: respelled.collect(),
            begins: self.spelled_by_group.len().saturating_sub(1),
            binders: (bound.into_iter())
                .filter_map(|(id, no, label, _)| kept(no).map(|(name, at)| (id, name, at, label)))
                .collect(),
        });
        // (no blank line stands between a block's header and its first line)
        self.last = None;
        if as_a_line {
            self.last = Some(DeclSort::Import);
        }
        let [stated, own] = self.under_the_line.clone();
        for (leaves, own) in [(stated, false), (own, true)] {
            if the_line && !leaves.is_empty() {
                let mut pen = Pen::new(self, rows, minted);
                (pen.above).extend(own.then(|| THE_PRINTS_OWN["-- ".len()..].to_string()));
                pen.leaves(&leaves);
                pen.finish()?;
            }
        }
        Ok(())
    }

    /// Where the print stands: how long its text and its list of places are, how many blocks stand open, what the last line is, and which lines wait.
    fn stands_at(&self) -> StandsAt {
        let out = (self.out.text.len(), self.out.places.len());
        (out, self.blocks.len(), self.last, self.waiting.clone())
    }

    /// Takes back what has been written, and the blocks that have been opened, since [`Printing::stands_at`] gave what is handed over: the headers that were opened for a group
    /// which is then left out. No header is written for the sake of the line that stands for it: a block that holds nothing but a comment is no text.
    fn goes_back_to(&mut self, ((text, places), open, last, waiting): StandsAt) {
        self.out.text.truncate(text);
        self.out.places.truncate(places);
        self.blocks.truncate(open);
        self.opened.retain(|o| o.depth <= open);
        self.given.retain(|it| it.1 <= open);
        (self.last, self.waiting) = (last, waiting);
    }

    /// Says in the print that `what` is left out of it, and why: where the print stands, but after the lines that wait.
    pub(crate) fn left_out(&mut self, what: &str, why: &str) {
        self.left_out_under(None, what, why);
    }

    /// [`Printing::left_out`] of a group that stands in the blocks `under`, outermost first; `None`: they are not known, and are taken for those that stand open. The line
    /// stands in those blocks. If they are the ones that stand open, and no line waits, it is written at once. Else it waits until it is known
    /// what comes next ([`Printing::writes_what_waits`]).
    pub(crate) fn left_out_under(&mut self, under: Option<&[ModuleId]>, what: &str, why: &str) {
        let open: Vec<ModuleId> = self.blocks.iter().map(|b| b.id).collect();
        let under = under.unwrap_or(&open);
        let line = format!("{what} is left out of this print (no verdict changes): {why}");
        let said = std::mem::take(&mut self.said);
        // (a line that waits is not overtaken)
        match *under == *open && self.waiting.is_empty() {
            true => self.lacks_under(&said, &line),
            false => self.waiting.push((under.to_vec(), said, line)),
        }
    }

    /// [`Printing::left_out_under`] of a group that the session did not take, on which the host's comment is `said`.
    pub(crate) fn not_taken(
        &mut self,
        under: Option<&[ModuleId]>,
        (what, why): (&str, &str),
        said: &[String],
    ) {
        self.said = said.to_vec();
        self.left_out_under(under, what, why);
    }

    /// A comment of the host's that no group follows: it stands at the end of what is printed, in no block.
    pub(crate) fn says_after_all(&mut self, said: &[String]) {
        self.writes_what_waits(&[]);
        self.leaves_all_but(0);
        self.says_together(said);
    }

    /// How many of the blocks `under`, from the outermost on, stand open.
    fn open_of(&self, under: &[ModuleId]) -> usize {
        (self.blocks.iter().zip(under))
            .take_while(|(open, id)| open.id == **id)
            .count()
    }

    /// Leaves the innermost blocks until `keep` stand open.
    fn leaves_all_but(&mut self, keep: usize) {
        let keep = keep.max(usize::from(self.applied.as_a_line.is_some()));
        if keep < self.blocks.len() {
            self.blocks.truncate(keep);
            self.opened.retain(|o| o.depth <= keep);
            self.given.retain(|it| it.1 <= keep);
            // (a blank line follows a block)
            self.last = Some(DeclSort::Other);
        }
    }

    /// Writes the lines that wait, in their order, now that what comes next stands in the blocks `next`. Each is written in as many of its own blocks as stand open; for
    /// that, blocks are left which neither it nor what comes next stands in. It stops at a line that stands in a block of `next` whose header is yet
    /// to be written. No header is written for a line's sake: a block that holds nothing but a comment is no text. So a line may stand in fewer blocks than
    /// its own; and in one that is not its own, where it follows an earlier line into it.
    fn writes_what_waits(&mut self, next: &[ModuleId]) {
        while let Some((under, ..)) = self.waiting.first() {
            let with_next = (under.iter().zip(next)).take_while(|(a, b)| a == b).count();
            if with_next > self.open_of(next) {
                break;
            }
            let keep = self.open_of(under).max(self.open_of(next));
            self.leaves_all_but(keep);
            let (_, said, line) = self.waiting.remove(0);
            self.lacks_under(&said, &line);
        }
    }

    /// Says in the print that `what` does not read back as it stands there ([`does_not_read_back`]).
    pub(crate) fn does_not_read_back(&mut self, what: &str, refusal: &str) {
        self.lacks(&does_not_read_back(what, refusal));
    }

    /// Says that at the end of the print.
    pub(crate) fn the_whole_does_not_read_back(&mut self, said: &OfTheWhole) {
        self.writes_what_waits(&[]);
        self.blocks.clear();
        match said {
            OfTheWhole::Refused(refusal) => self.does_not_read_back("this print", refusal),
            OfTheWhole::NotRead => self.says(
                "antt's own scope checker has not read this print back, or not all of it: the stack ran out on this run, or a check of antt's own failed",
            ),
            OfTheWhole::Still(name, how) => {
                let name = format!("`{}`", crate::names::shown(name));
                self.does_not_read_back(&name, how);
            }
        }
    }

    /// Says in the print that it ends before the module does: the module's plug-in stopped, or was not asked to begin.
    pub(crate) fn ends_early(&mut self) {
        self.writes_what_waits(&[]);
        self.blocks.clear();
        self.lacks("the module stopped here, and this print with it: the module's report says why");
    }

    /// A `--` line that says what the print lacks.
    fn lacks(&mut self, said: &str) {
        self.says(said);
        (self.out.incomplete, self.header_goes_on) = (true, false);
    }

    /// [`Printing::lacks`], right under the host's comment `above` on what is lacking.
    fn lacks_under(&mut self, above: &[String], said: &str) {
        self.says_together(above);
        if !above.is_empty() {
            self.last = None;
        }
        self.lacks(said);
    }

    /// `--` lines with no blank line between them.
    fn says_together(&mut self, lines: &[String]) {
        for (k, line) in lines.iter().enumerate() {
            if k > 0 {
                self.last = None;
            }
            self.says(line);
        }
    }

    /// A `--` line of the print's own.
    fn says(&mut self, said: &str) {
        let margin = " ".repeat(self.margin());
        let blank = if self.last.is_some() { "\n" } else { "" };
        let line = format!("{margin}-- {said}");
        self.out.text += &format!("{blank}{}\n", line.trim_end());
        self.last = Some(DeclSort::Other);
    }

    /// The print.
    pub(crate) fn done(mut self) -> Printed {
        self.writes_what_waits(&[]);
        self.out
    }
}

// ------------------------------------------------------------------------------- what the walk makes

/// A word's text.
enum Text {
    Fixed(&'static str),
    Own(Box<str>),
    /// the spelling of this binder or declared name ([`Pen::bound`]), which is settled when the walk is over
    Of(u32),
}

/// A statement of a `do` block that has statements after it ([`Pen::was_a_statement`]).
enum Statement<'x> {
    /// `b ← e`, with the node of the head, which stands at the `←`, and the rest
    Bind(&'x LamBinder, TmRef, TmRef, TmRef),
    /// `e`, and the rest
    Then(TmRef, TmRef),
}

struct Word {
    kind: TokKind,
    text: Text,
}

/// What a word, or a stretch of one, stands for, until the places are made.
enum Mark {
    Is(Stands),
    /// this binder or declared name is bound or declared here
    Binds(u32),
    /// a use of it
    Uses(u32),
}

struct Marked {
    /// [`Place::about`]
    about: Option<About>,
    /// [`Place::label`]
    label: Option<TokIx>,
    /// [`Place::kind`], where the printer decides it
    kind: Option<antt_ide::TokenKind>,
    word: u32,
    /// which bytes of the word are meant: all from this one to the word's end
    skip: u32,
    from: Span,
    what: Mark,
}

/// Where a [`Bound`] is bound or declared.
#[derive(Clone, Copy)]
enum Where {
    /// its word is not written, or not yet
    Nowhere,
    /// at this mark of the walk
    Mark(u32),
    /// at a place of the print so far
    Place(PlaceId),
}

/// In which of the layers that a reader looks a bare name up in a [`Bound`] lies, in the reader's order: whatever lies in an earlier layer is found first, and
/// within a layer what came into view last (`scope/plain_names.rs`, `Scoper::named_spelled`). Behind them all lie the module's earlier declarations and what its header brings.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Layer {
    /// a variable, a parameter of a `module _` block among them
    Local,
    /// a name that the group in hand declares
    Member,
    /// a `where` function, or a name that an `open` line brings
    Block,
}

/// A binder, a level parameter, a name that the group declares, or a name that an `open` line brings.
struct Bound {
    /// its name, or the hint for one
    base: Arc<str>,
    /// It cannot be respelled: text finds it by its spelling, or its spelling is written already. Once set it stays set, and the name is never `primed`.
    fixed: bool,
    /// text finds it by its spelling
    label: bool,
    generated: bool,
    /// It is to be respelled. Once set it stays set.
    primed: bool,
    layer: Layer,
    /// only a further walk over the module can respell it: an earlier group's walk wrote it, or it is a pun
    early: Option<Early>,
    /// it is declared, with this id if it has one; `None`: it is bound
    declared: Option<Option<GlobalId>>,
    /// it is a bare name of the module once the group has ended
    joins: bool,
    at: Where,
}

/// Whose binders a telescope is ([`Pen::telescope`]).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Telescope {
    /// a function type's domains
    Pi,
    /// the parameters of a `module _` block or a data type, which join those of the blocks around them ([`Pen::joins_the_blocks`])
    Parameters,
    /// a record's parameters
    OfARecord,
    /// a product's named components
    Other,
}

/// How much may stand bare where a term is wanted.
#[derive(Clone, Copy)]
enum Want {
    /// any expression
    Any,
    /// a sequence of items: an arrow's domain
    Sequence,
    /// an operand of this operator at this place
    Operand(Operator, Side),
    /// what arguments follow
    Head,
    /// what the dot of a projection follows
    Projected,
    /// one item
    Atom,
    /// An explicit argument of an application: one item, or a closed operator in operator form. (The sequence in which it stands is sorted into operands by the names in
    /// scope; where a keyword's form wants one item, the parser cuts one off before that.)
    Argument,
}

/// What kind of text a term is written as.
enum Rank {
    /// a λ, a `let`, an `unfold … in`, a `do` block: it reaches as far right as it can
    Tail,
    Arrow,
    Times,
    Operator(Operator),
    /// a keyword's form or a restriction: items that no further item may follow
    Items,
    /// an application
    Spine,
    /// What is read otherwise with anything beside it: a tactic's call takes the items that follow it, a system behind an item
    /// restricts that item, and a section's open place takes in what stands there.
    Alone,
    Atom,
}

/// Where a group stands, which decides the marks that it takes.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Standing {
    /// at the top of the module or of a `module _` block
    Alone,
    /// in a `mutual` block, which says for all its members what unfolds, and whether they are all private
    Member { private: bool },
    /// in a `where` block: no mark, and its clause's level parameters
    Helper,
}

/// What a walk leaves of each of its [`Bound`]s: how it is spelled, and its place.
type Settled = Vec<(Arc<str>, Option<PlaceId>)>;

/// The bracket that opens an implicit binder, argument or pattern.
fn opener(instance: bool) -> TokKind {
    match instance {
        true => TokKind::LInstance,
        false => TokKind::LBrace,
    }
}

/// The walk over one group, or over a header.
struct Pen<'a> {
    p: &'a mut Printing,
    rows: &'a Rows<'a>,
    minted: &'a [(TokIx, GlobalId)],
    /// of an `open` line, the fields that the session found for its names; empty if it found none
    fields: &'a [FieldOpened],
    words: Vec<Word>,
    /// the first word of a call's argument, with a word that another shape of the tactic has at that place: spelled so, it is escaped
    at_a_words_place: Set<(usize, &'static str)>,
    ann: Vec<TokAnn>,
    /// the operators that were written in operator form, with their fixities
    operators: std::collections::BTreeMap<Arc<str>, Option<antt_text::show::Fixity>>,
    marks: Vec<Marked>,
    /// the brackets that stand open: each one's opener
    open: Vec<u32>,
    blank: bool,
    /// for each block that stands open, the sort of its last line
    sorts: Vec<Option<DeclSort>>,
    /// the sorts of the walk's first and last lines at the top
    ends: Option<(DeclSort, DeclSort)>,
    bound: Vec<Bound>,
    /// the variables in force by id, the names that the group declares by token, and all that is in view by spelling: innermost last
    by_id: Map<BinderId, Vec<u32>>,
    /// The nested actions `(← e)` of the `do` statement that is being written, each by the variable that stands for it: the node of its head, which stands at
    /// the `←`, and `e`. Each is written where its variable is used, which is once.
    actions: Map<BinderId, (TmRef, TmRef)>,
    by_tok: Map<TokIx, u32>,
    by_name: TextMap<Arc<str>, Vec<u32>>,
    /// what came into view, in order
    scope: Vec<(Option<BinderId>, u32)>,
    /// how many names in view have each part ([`parts_of`])
    parts: TextMap<String, u32>,
    /// the level parameters in scope
    levels: Vec<u32>,
    /// the fixities of those of `bound` that have one
    fixities: Vec<(u32, Fixity)>,
    /// from which place of `scope` on stand the binders of the list in hand ([`Pen::one_list`]); past its end, if none is in hand
    list_from: usize,
    /// at which places of `scope` stand the parameters of the `module _` blocks that stood open when the walk began
    of_blocks: std::ops::Range<usize>,
    /// the names that an `open` line of the walk brings, which are in force once the walk has ended well, each with its entry of `bound`
    opened: Vec<(Opened, u32)>,
    /// for each of [`Printing::opened`], its entry of `bound`
    of_opened: Vec<u32>,
    /// the first name of every name written
    spelled: TextSet<String>,
    /// The next name that is written heads a term. Only there does a reader look for operators' parts, so only there does a name that
    /// is spelled like one stand in parentheses.
    heads_a_term: bool,
    /// the record type with no field is written next, where a reader takes it for a type ([`Self::ty`])
    a_type: bool,
    /// the name that is written next is a definition's, and the dot of a projection follows it
    before_a_dot: bool,
    /// the name that is being written stands on an `unfolding` line or after `unfold` ([`Pen::unfolded`])
    names_what_unfolds: bool,
    /// the name is a data type's, before `.c`
    before_a_constructor: bool,
    /// how many of the walk's functions that call themselves stand open ([`Pen::gives_out`])
    depth: u32,
    /// the `--` lines that stand right above what the walk makes, if that is printed
    above: Vec<String>,
    /// one of them says that it does not read back, so that the print lacks something
    does_not_read_back: bool,
    /// the walk writes a record: its name, and its own parameters ([`another_record`])
    record: Option<(u32, Vec<u32>)>,
    /// what is being bound or declared is in view of other groups: a declaration, a `module _` block's parameter ([`Printing::strikes`])
    seen_by_other_groups: bool,
    /// why the walk has given out, if it has
    gave_out: Option<&'static str>,
    /// Why the group's print would not read back as what was built, if the walk has found that it would not. The walk goes on, for what it notes
    /// ([`Noted`]), and the group is left out of the print.
    unreadable: Option<String>,
    /// the arena that [`Pen::is_meant_whole`] was last asked of, by its address, and its marks
    marks_of: std::cell::RefCell<(usize, Vec<u8>)>,
    /// the node whose form is being written, if its arena has a number: the arena's number, the node, and whether it is a name and no more
    node: Option<(u32, TmRef, bool)>,
    /// what the next name that is written is, where that is not the name at the head of `node`
    next_is: Option<About>,
    /// the color of the next name that is written, where the form that it stands in decides it ([`Place::kind`])
    next_kind: Option<antt_ide::TokenKind>,
}

impl<'a> Pen<'a> {
    /// A walk that begins under the blocks that stand open.
    fn new(p: &'a mut Printing, rows: &'a Rows<'a>, minted: &'a [(TokIx, GlobalId)]) -> Pen<'a> {
        let mut pen = Pen {
            p,
            rows,
            minted,
            fields: &[],
            words: Vec::new(),
            at_a_words_place: Set::default(),
            ann: Vec::new(),
            operators: Default::default(),
            marks: Vec::new(),
            open: Vec::new(),
            blank: false,
            sorts: vec![None],
            ends: None,
            bound: Vec::new(),
            by_id: Map::default(),
            actions: Map::default(),
            by_tok: Map::default(),
            by_name: TextMap::default(),
            scope: Vec::new(),
            parts: TextMap::default(),
            levels: Vec::new(),
            fixities: Vec::new(),
            list_from: usize::MAX,
            of_blocks: 0..0,
            opened: Vec::new(),
            of_opened: Vec::new(),
            spelled: TextSet::default(),
            heads_a_term: false,
            a_type: false,
            before_a_dot: false,
            names_what_unfolds: false,
            before_a_constructor: false,
            depth: 0,
            above: Vec::new(),
            does_not_read_back: false,
            record: None,
            seen_by_other_groups: false,
            gave_out: None,
            unreadable: None,
            marks_of: Default::default(),
            node: None,
            next_is: None,
            next_kind: None,
        };
        pen.push(TokKind::VOpen, Text::Fixed(""));
        for k in 0..pen.p.opened.len() {
            let (name, tok) = (Arc::clone(&pen.p.opened[k].name), pen.p.opened[k].tok);
            let no = pen.new_bound(name, true, false, Where::Nowhere);
            let b = &mut pen.bound[no as usize];
            (b.layer, b.early) = (Layer::Block, Some(Early::Opened(tok)));
            pen.of_opened.push(no);
            pen.enter(None, no);
        }
        let blocks = std::mem::take(&mut pen.p.blocks);
        let first = pen.scope.len();
        for block in &blocks {
            for (name, at) in &block.levels {
                let no = pen.new_bound(Arc::clone(name), true, false, Where::Place(*at));
                pen.levels.push(no);
            }
            for (id, name, at, label) in &block.binders {
                let no = pen.new_bound(Arc::clone(name), true, false, Where::Place(*at));
                let b = &mut pen.bound[no as usize];
                (b.label, b.early) = (*label, (!label).then_some(Early::Parameter(*id)));
                pen.enter(Some(*id), no);
            }
        }
        pen.p.blocks = blocks;
        pen.of_blocks = first..pen.scope.len();
        pen
    }

    /// A new entry of `bound`: a variable, which keeps its spelling until something says otherwise.
    fn new_bound(&mut self, base: Arc<str>, fixed: bool, generated: bool, at: Where) -> u32 {
        self.bound.push(Bound {
            base,
            fixed,
            label: false,
            generated,
            primed: false,
            layer: Layer::Local,
            early: None,
            declared: None,
            joins: false,
            at,
        });
        self.bound.len() as u32 - 1
    }

    /// Called on entry to each function of the walk that calls itself: whether the walk has met a bound, here or earlier. If not, it
    /// stands one level deeper until the function calls [`Pen::comes_up`]. The print's own bounds are asked first, so that the stack
    /// is the reason only where it alone is one.
    fn gives_out(&mut self) -> bool {
        let out_of_stack = self.rows.stack.exhausted();
        if self.gave_out.is_none() {
            self.gave_out = if self.depth >= MOST_DEEP {
                Some(TOO_DEEP)
            } else if self.words.len() > MOST_WORDS {
                Some(TOO_LONG)
            } else {
                out_of_stack.then_some(OUT_OF_STACK)
            };
        }
        self.depth += u32::from(self.gave_out.is_none());
        self.gave_out.is_some()
    }

    /// Called where a function leaves that asked [`Pen::gives_out`] and was told no.
    fn comes_up(&mut self) {
        self.depth -= 1;
    }

    // ---- words, brackets, lines

    fn push(&mut self, kind: TokKind, text: Text) -> u32 {
        self.words.push(Word { kind, text });
        self.ann.push(TokAnn {
            blank_before: !kind.is_virtual() && std::mem::take(&mut self.blank),
            ..TokAnn::default()
        });
        self.words.len() as u32 - 1
    }

    /// A word that stands for nothing.
    fn word(&mut self, kind: TokKind, text: Text) {
        self.push(kind, text);
    }

    fn rw(&mut self, r: Rw) {
        self.word(TokKind::Rw(r), Text::Fixed(r.spelling()));
    }

    /// The `where` that ends a declaration's head ([`TokAnn::ends_a_head`]).
    fn ends_the_head(&mut self) {
        self.rw(Rw::Where);
        self.ann.last_mut().expect("just pushed").ends_a_head = true;
    }

    fn number(&mut self, n: u64) {
        let kind = u32::try_from(n).map_or(TokKind::BigNumeral, TokKind::Numeral);
        self.word(kind, Text::Own(n.to_string().into()));
    }

    /// An opening bracket. `sep`: what stands between the items in it, if it holds a list. `spaced`: a space follows it.
    fn opens(&mut self, kind: TokKind, sep: Option<Sep>, spaced: bool) {
        let text = match kind {
            TokKind::LParen => "(",
            TokKind::LBrace => "{",
            TokKind::LInstance => "⦃",
            TokKind::HoleOpen => "{!",
            _ => Rw::LBrack.spelling(),
        };
        let at = self.push(kind, Text::Fixed(text));
        // (the closer is written in when it is there)
        let close = TokIx(at);
        self.ann[at as usize].group = Some(GroupAnn { close, sep, spaced });
        self.open.push(at);
    }

    /// The closer of the innermost open bracket.
    fn closes(&mut self) {
        let open = self.open.pop().expect("a bracket stands open") as usize;
        let (kind, text) = match self.words[open].kind {
            TokKind::LParen => (TokKind::RParen, ")"),
            TokKind::LBrace => (TokKind::RBrace, "}"),
            TokKind::LInstance => (TokKind::RInstance, "⦄"),
            TokKind::HoleOpen => (TokKind::HoleClose, "!}"),
            _ => (TokKind::Rw(Rw::RBrack), Rw::RBrack.spelling()),
        };
        let at = self.push(kind, Text::Fixed(text));
        let group = self.ann[open]
            .group
            .as_mut()
            .expect("an opener has its group");
        group.close = TokIx(at);
        self.ann[at as usize].spaced_closer = group.spaced;
    }

    /// The items of the separated group that was just opened.
    fn items<T>(&mut self, all: &[T], mut one: impl FnMut(&mut Self, &T)) {
        for (k, x) in all.iter().enumerate() {
            let first = self.words.len();
            one(self, x);
            if first < self.words.len() {
                self.ann[first].item_start = true;
                // (the separator follows the item's last written word: an item may end in the virtual token that closes a `do` block)
                let written = |w: &Word| !w.kind.is_virtual();
                let last =
                    (self.words.iter().rposition(written)).expect("the item has a written word");
                let last = &mut self.ann[last];
                (last.item_end, last.last_item) = (true, k + 1 == all.len());
            }
        }
    }

    /// `inside`, in parentheses if `wrapped`.
    fn parenthesized(&mut self, wrapped: bool, inside: impl FnOnce(&mut Self)) {
        if wrapped {
            self.opens(TokKind::LParen, None, false);
        }
        inside(self);
        if wrapped {
            self.closes();
        }
    }

    /// A line of this sort begins: a new item of the innermost block.
    fn line(&mut self, sort: DeclSort) {
        let last = self.sorts.last_mut().expect("a block stands open");
        if let Some(before) = last.replace(sort) {
            self.push(TokKind::VSep, Text::Fixed(""));
            self.blank = !crate::fmt::together(before, sort);
        }
        if self.sorts.len() == 1 {
            self.ends = Some((self.ends.map_or(sort, |(first, _)| first), sort));
        }
    }

    /// A line of a `data` or a `record` block begins, which no blank line parts from the line before it.
    fn row(&mut self) {
        let last = self.sorts.last_mut().expect("a block stands open");
        if last.replace(DeclSort::Other).is_some() {
            self.push(TokKind::VSep, Text::Fixed(""));
        }
    }

    /// The block that the keyword just written opens, filled by `inside`.
    fn block(&mut self, inside: impl FnOnce(&mut Self)) {
        self.push(TokKind::VOpen, Text::Fixed(""));
        self.sorts.push(None);
        inside(self);
        self.sorts.pop();
        self.push(TokKind::VClose, Text::Fixed(""));
    }

    // ---- names

    /// A word that stands for something.
    fn name(&mut self, kind: TokKind, text: Text, what: Mark, from: Span) {
        let about = self.next_is.take().or(self.node.map(|at| match at {
            (tree, node, true) => About::Node(tree, node),
            (tree, node, false) => About::Head(tree, node),
        }));
        let kind_of_name = self.next_kind.take();
        let word = self.push(kind, text);
        if let Mark::Binds(no) = what {
            self.bound[no as usize].at = Where::Mark(self.marks.len() as u32);
        }
        self.marks.push(Marked {
            about,
            label: None,
            kind: kind_of_name,
            word,
            skip: 0,
            from,
            what,
        });
    }

    /// The name `name`, dotted or not, of what no binder of the walk binds, as a text writes it.
    fn written(&mut self, name: &str, what: Mark, from: Span) {
        let first = first_name(name);
        if !self.unhide(first, None).is_empty() {
            self.cannot_be_read_back(|| hidden(first));
        }
        self.spelled.insert(first.to_string());
        let kind = match name.contains('.') {
            true => TokKind::QName,
            false => TokKind::Name,
        };
        let text = self.as_written(name);
        let a_part = std::mem::take(&mut self.heads_a_term) && self.is_part(name);
        // (behind a path, or a name that a module has too, the dot would lead on into a module)
        let leads_on = std::mem::take(&mut self.before_a_dot)
            && (name.contains('.') || self.p.modules.contains(name));
        self.parenthesized(a_part || leads_on, |pen| {
            pen.name(kind, Text::Own(text.into()), what, from)
        });
    }

    /// A new binder or declared name, spelled as the token `tok` says. `label`: text finds it by its spelling.
    fn bound(&mut self, tok: TokIx, label: bool) -> u32 {
        use crate::names::Origin;
        let (base, generated) = match self.rows.tk.origin(tok) {
            Origin::Generated { hint, .. } => (hint, true),
            Origin::Given { name, .. } => (name, false),
            Origin::Written(_) => (self.rows.tk.text(tok), false),
        };
        let fixed = label;
        // (no text may bind a part of an operator in scope, or the name of a level parameter in scope)
        let a_level = (self.levels.iter()).any(|l| *self.bound[*l as usize].base == *base);
        let id = self.rows.tk.binder_id(tok);
        let again = self.p.respelled.contains(&Early::Parameter(id));
        let unbindable = a_level || self.is_part(base);
        let struck = generated
            && (self.p.again_under_other_names || self.seen_by_other_groups)
            && self.p.struck.contains(base);
        let primed = !fixed && (unbindable || again || struck);
        let no = self.new_bound(base.into(), fixed, generated, Where::Nowhere);
        let b = &mut self.bound[no as usize];
        (b.label, b.primed) = (label, primed);
        no
    }

    /// The binders that come into view in `inside` make one list: a λ's, a telescope's, the patterns of a clause or of a case.
    fn one_list(&mut self, inside: impl FnOnce(&mut Self)) {
        let around = std::mem::replace(&mut self.list_from, self.scope.len());
        inside(self);
        self.list_from = around;
    }

    /// The word that binds or declares `no`, whose name is the token `tok`.
    fn binds(&mut self, no: u32, tok: TokIx) {
        self.next_is = Some(About::Name(tok));
        let text = match self.bound[no as usize].label && self.is_a_bare_number(tok) {
            true => Text::Own(self.rows.tk.text(tok).into()),
            false => Text::Of(no),
        };
        self.name(TokKind::Name, text, Mark::Binds(no), self.rows.tk.span(tok));
    }

    /// Whether `tok` is a record's label that is a number, with no marks.
    fn is_a_bare_number(&self, tok: TokIx) -> bool {
        matches!(self.rows.tk.tokens().kind(tok), TokKind::Numeral(_))
    }

    /// The binder whose name is the token `tok`, written. It is not in force yet ([`Pen::enter`]). `None` for a `_`.
    fn binder(&mut self, tok: TokIx, label: bool) -> Option<(BinderId, u32)> {
        if self.rows.tk.tokens().kind(tok) == TokKind::Rw(Rw::Underscore) {
            self.rw(Rw::Underscore);
            return None;
        }
        let no = self.bound(tok, label);
        self.binds(no, tok);
        Some((self.rows.tk.binder_id(tok), no))
    }

    /// `as x` behind a field's label, which is written as `written`, where the tree has a binder apart from it. Else the label is a pun ([`Pen::pun`]): where it is found in the way, a
    /// further walk writes it out, `f as f'`.
    fn bound_apart(&mut self, label: TokIx, written: u32, binder: TokIx) -> Option<u32> {
        let early = Early::Parameter(self.rows.tk.binder_id(binder));
        if binder == label && !self.p.respelled.contains(&early) {
            self.bound[written as usize].early = Some(early);
            return None;
        }
        let no = self.bound(binder, false);
        self.rw(Rw::As);
        self.binds(no, binder);
        Some(no)
    }

    /// The pun `x` of `{x}`: the token `tok` is an implicit argument's label and the variable that is bound to it. As it stands it cannot be respelled, since text finds the argument by the
    /// spelling. Where it is found in the way, a further walk writes it out, `{x = x'}`, and respells the variable alone ([`Pen::stands_in_the_way`]).
    fn pun(&mut self, tok: TokIx) -> Option<(BinderId, u32)> {
        let early = Early::Parameter(self.rows.tk.binder_id(tok));
        let written_out = self.p.respelled.contains(&early);
        if written_out {
            self.label(tok, false, Stands::Label);
            self.rw(Rw::Eq);
        }
        let bound = self.binder(tok, !written_out)?;
        self.bound[bound.1 as usize].early = (!written_out).then_some(early);
        Some(bound)
    }

    /// `no` comes into view, and into force under `id` if it is a variable.
    fn enter(&mut self, id: Option<BinderId>, no: u32) {
        if let Some(id) = id {
            self.by_id.entry(id).or_default().push(no);
        }
        let base = Arc::clone(&self.bound[no as usize].base);
        // (no text binds a name twice in one list: one of the two is respelled, the later one unless it cannot be)
        let list = self.scope.get(self.list_from..).unwrap_or(&[]);
        let alike = list
            .iter()
            .find(|(_, other)| self.bound[*other as usize].base == base);
        if let Some(&(_, earlier)) = alike {
            let (new, old) = (&self.bound[no as usize], &self.bound[earlier as usize]);
            let gives_way = if new.fixed && !old.fixed { earlier } else { no };
            self.bound[gives_way as usize].primed |= !self.bound[gives_way as usize].fixed;
        }
        for part in parts_of(&base) {
            *self.parts.entry(part.to_string()).or_default() += 1;
        }
        self.by_name.entry(base).or_default().push(no);
        self.scope.push((id, no));
    }

    fn enter_all(&mut self, binders: impl IntoIterator<Item = (BinderId, u32)>) {
        for (id, no) in binders {
            self.enter(Some(id), no);
        }
    }

    /// `no` joins the parameters of the `module _` blocks around it in one telescope: it is an inner block's parameter, or a data type's. No text has a name twice
    /// there, whether or not anything mentions them (`Scoper::check_not_module_param`). So `no` is respelled if a block's parameter is spelled like it. If it cannot
    /// be, a further walk over the module respells the block's parameter; if that cannot be respelled either, the group is left out. (A record's parameters and fields
    /// join them too, but the kernel refuses a record with a name twice among them.)
    fn joins_the_blocks(&mut self, no: u32) {
        let base = Arc::clone(&self.bound[no as usize].base);
        let alike: Vec<u32> = (self.scope[self.of_blocks.clone()].iter())
            .map(|(_, parameter)| *parameter)
            .filter(|parameter| self.bound[*parameter as usize].base == base)
            .collect();
        if alike.is_empty() {
            return;
        }
        if !self.bound[no as usize].fixed {
            self.bound[no as usize].primed = true;
            return;
        }
        // (where a further walk respells the block's parameter, this walk goes on, for what it notes)
        let gives_way =
            (alike.iter()).all(|parameter| self.bound[*parameter as usize].early.is_some());
        self.stands_in_the_way(&alike, None);
        if !gives_way {
            self.cannot_be_read_back(|| twice_in_one_telescope(&base));
        }
    }

    /// Takes out of view all but the first `len` names of `scope`.
    fn leave(&mut self, len: usize) {
        while self.scope.len() > len {
            let (id, no) = self.scope.pop().expect("the loop's condition");
            if let Some(id) = id {
                self.by_id.get_mut(&id).expect("it is in force").pop();
            }
            let base = &self.bound[no as usize].base;
            self.by_name.get_mut(base).expect("it is in view").pop();
            for part in parts_of(base) {
                *self
                    .parts
                    .get_mut(part)
                    .expect("counted when it came into view") -= 1;
            }
        }
    }

    /// Whether a reader takes the bare name `name` here for a part of an operator.
    fn is_part(&self, name: &str) -> bool {
        self.p.parts.contains(name) || self.parts.get(name).is_some_and(|n| *n > 0)
    }

    /// `name` as a text writes it. What stands behind `package.` is a whole name.
    fn as_written(&self, name: &str) -> String {
        match name.strip_prefix(BEHIND_PACKAGE) {
            Some(whole) => format!("{BEHIND_PACKAGE}{}", crate::names::written(whole)),
            None => crate::names::written(name).into_owned(),
        }
    }

    /// The names in view that keep the spelling `name` and that a reader finds before `behind`; before what lies behind them all, if that is `None`.
    fn nearer(&self, name: &str, behind: Option<u32>) -> Vec<u32> {
        let Some(alike) = self.by_name.get(name) else {
            return Vec::new();
        };
        // (an earlier layer first; within a layer, what came into view last)
        let rank = |k: usize| (self.bound[alike[k] as usize].layer, std::cmp::Reverse(k));
        let own = behind.and_then(|no| alike.iter().position(|b| *b == no));
        (0..alike.len())
            .filter(|k| own.is_none_or(|own| rank(*k) < rank(own)))
            .map(|k| alike[k])
            .filter(|no| !self.bound[*no as usize].primed)
            .collect()
    }

    /// Whether a name in view that cannot be respelled has the spelling `name`.
    fn is_hidden_for_good(&self, name: &str) -> bool {
        (self.nearer(name, None).iter()).any(|no| self.bound[*no as usize].fixed)
    }

    /// What a reader finds for the bare name `name` among the names in view.
    fn found(&self, name: &str) -> Option<u32> {
        let alike = self.nearer(name, None);
        let rank = |k: &usize| (self.bound[alike[*k] as usize].layer, std::cmp::Reverse(*k));
        (0..alike.len()).min_by_key(rank).map(|k| alike[k])
    }

    /// Sees to it that no nearer name is read where `name` is written. `behind`: which of the names in view is meant; `None`: none of
    /// them, but something that lies behind them all. Each nearer name of that spelling is respelled. Returns those that cannot be.
    fn unhide(&mut self, name: &str, behind: Option<u32>) -> Vec<u32> {
        let mut left = self.nearer(name, behind);
        left.retain(|nearer| {
            let b = &mut self.bound[*nearer as usize];
            b.primed = !b.fixed;
            !b.primed
        });
        left
    }

    /// No way is left to write a name so that a reader finds what is meant, because of `hiders`. A further walk over the module respells `hidden` itself, if that is
    /// a name that an `open` line brought: a kernel item holds its variables' names, but no name that an `open` line brings. Else those of `hiders` that
    /// an earlier group's walk wrote; or, if one of them cannot be respelled so, `hidden`, if such a walk wrote it.
    fn stands_in_the_way(&mut self, hiders: &[u32], hidden: Option<u32>) {
        if hiders.is_empty() {
            return;
        }
        let early = |no: &u32| self.bound[*no as usize].early;
        let own = hidden.as_ref().and_then(early);
        let mut found: Vec<Early> = hiders.iter().filter_map(early).collect();
        if found.len() < hiders.len() || matches!(own, Some(Early::Opened(_))) {
            found = own.into_iter().collect();
        }
        self.p.noted.in_the_way.extend(found);
    }

    /// The group's print would be read as something other than what was built, for this reason, and the walk has no way to mend that: the group is left out.
    fn cannot_be_read_back(&mut self, why: impl FnOnce() -> String) {
        self.unreadable.get_or_insert_with(why);
    }

    /// The node `t` of `ast` as a whole, as a recorded type says it.
    fn whole(&self, ast: &Ast, t: TmRef) -> Option<About> {
        Some(About::Node(ast.tree(), ast.as_built(t)))
    }

    /// A use of the binder or declared name `no`.
    fn uses(&mut self, no: u32, from: Span) {
        self.uses_as(no, from, Mark::Uses(no));
    }

    /// A use of `no`, which stands for `what`.
    fn uses_as(&mut self, no: u32, from: Span, what: Mark) {
        let base = Arc::clone(&self.bound[no as usize].base);
        let mut past = match self.bound[no as usize].primed {
            true => Vec::new(),
            false => self.unhide(&base, Some(no)),
        };
        // (what hides it cannot be respelled: then it is, if it can be; but a record's parameter, whose name the kernel's item holds, waits for a further walk that can)
        let waits = || {
            (self.record.iter()).any(|(_, own)| own.contains(&no))
                && (past.iter()).all(|it| self.bound[*it as usize].early.is_some())
        };
        if !past.is_empty() && !self.bound[no as usize].fixed && !waits() {
            self.bound[no as usize].primed = true;
            past.clear();
        }
        // (a further walk may mend it; if none does, the surface has no way yet to say which of the names alike is meant)
        self.stands_in_the_way(&past, Some(no));
        if !past.is_empty() {
            self.cannot_be_read_back(|| hidden(&base));
        }
        // (respelled, it is no part any more)
        let a_part = std::mem::take(&mut self.heads_a_term)
            && self.is_part(&base)
            && !self.bound[no as usize].primed;
        self.parenthesized(a_part, |pen| {
            pen.name(TokKind::Name, Text::Of(no), what, from)
        });
    }

    /// A use of the variable `id`.
    fn local(&mut self, id: BinderId, from: Span) {
        let no = self.by_id.get(&id).and_then(|v| v.last().copied());
        self.uses(no.expect("the session's check found each use bound"), from);
    }

    /// A use of the variable `id` in a formula, a dimension's or a cofibration's, which as a whole stands at `from`: the tree has no place for the variable
    /// itself.
    fn variable_of_a_formula(&mut self, id: BinderId, from: Span) {
        self.local(id, from);
    }

    /// A use of the name that the token `tok` declares in this group.
    fn member(&mut self, tok: TokIx, from: Span) {
        let no = self.by_tok.get(&tok).copied();
        self.uses(
            no.expect("a group mentions as its own only a name that is in view"),
            from,
        );
    }

    /// How the item `g` is written where the walk stands.
    fn spelling(&mut self, g: GlobalId) -> String {
        let row = (self.rows.row)(g);
        // (Two data types of the module may share a constructor's name. Bare, it means them all: one that is meant alone is written behind its type. So is one whose name is
        // hidden by a name that cannot be respelled, such as a constructor of the type that is being declared.)
        let of_the_module = |at: u32| row.whole[..at as usize] == *self.p.home.prefix;
        let own = &row.whole[row.own.unwrap_or(0) as usize..];
        let others = |(_, items): &(Source, Vec<GlobalId>)| items.iter().any(|i| *i != g);
        let best = match row.kind {
            GlobalKind::Con { sort }
                if row.own.is_some_and(of_the_module)
                    && !self.p.renamed.contains_key(&g)
                    && (self.p.brought.get(own).is_some_and(others)
                        || self.is_hidden_for_good(own)) =>
            {
                Err(sort)
            }
            _ => self.by_the_best_way(g),
        };
        best.unwrap_or_else(|sort| {
            self.before_a_constructor = true;
            let its_type = self.by_the_best_way(sort).expect("no constructor");
            self.before_a_constructor = false;
            format!("{its_type}.{own}")
        })
    }

    /// [`Pen::spelling`] without its rule for the module's own constructors: the name that the print has given `g`, else the best way that the header and the module's own
    /// names give, else the whole name. `Err`: the data type behind which the constructor `g` is to be written.
    fn by_the_best_way(&mut self, g: GlobalId) -> Result<String, GlobalId> {
        if let Some(name) = self.p.renamed.get(&g)
            && !(name.contains('.') && self.is_hidden_for_good(first_name(name)))
        {
            return Ok(name.to_string());
        }
        let row = (self.rows.row)(g);
        let (shut, open): (Vec<_>, Vec<_>) = (self.p.home.ways_to(&row.whole, row.own).into_iter())
            .partition(|way| self.is_shut(&row, way));
        let is_shut = |s: &str| shut.iter().any(|way| *way.text(&row.whole) == *s);
        // (a generated binder hides nothing, since it is respelled; unless it cannot be)
        let hides = |b: &&u32| {
            let b = &self.bound[**b as usize];
            !b.primed && (!b.generated || b.fixed)
        };
        let in_view = |s: &str| {
            (self.by_name.get(first_name(s))).map_or(0, |alike| alike.iter().filter(hides).count())
        };
        // Where a bare name for `g` cannot stand though it means `g`. A tactic's name that is a part of an operator in scope: in parentheses it takes no list and no option. A name to
        // unfold that the prelude brings: a reader unfolds by a bare name only what a line of the header or the module itself gives the right to (`scope/blocks.rs`, `unfolded`).
        // And where it means the type that `g` stands behind, `use Prim.{Dec as yes}`: [`Pen::a_row_hides`] lets that pass, for the first name of a path behind the type.
        let a_tactic = matches!(row.kind, GlobalKind::Tactic(..));
        let bare_ways: Vec<Spelling> = match row.kind {
            GlobalKind::Con { .. } => {
                let mut ways = self.p.home.ways_to(&row.whole, row.own);
                ways.retain(|way| !way.text(&row.whole).contains('.'));
                ways
            }
            _ => Vec::new(),
        };
        let cannot_stand = |s: &str| match self.p.brought.get(s) {
            Some((from, items)) if items.contains(&g) => {
                (a_tactic && self.is_part(s))
                    || (self.names_what_unfolds && *from == Source::Prelude)
            }
            Some(_) => bare_ways.iter().any(|way| *way.text(&row.whole) == *s),
            None => false,
        };
        let hidden = |s: &str| {
            in_view(s) + usize::from(self.a_row_hides(s, g) || cannot_stand(s) || is_shut(s))
        };
        let (mut way, past) = self.p.home.written_where(&row.whole, row.own, &hidden);
        let no_way = open.is_empty();
        let takes_nothing = self.names_what_unfolds || self.before_a_constructor;
        if no_way {
            self.p.noted.whole.insert(g);
            (self.p.noted.whole_in_a_term).extend((!takes_nothing).then_some(g));
        }
        // (No way is free: the best one is cleared, if it can be. An own item is not written whole here: inside its `module _` blocks that would mean it at
        // other arguments. For an item of the prelude's nothing is cleared, since `package.Prim.x` is always free: a given name stays.)
        let own = row.whole.starts_with(&*self.p.home.prefix);
        let of_the_prelude = row
            .own
            .is_some_and(|at| row.whole[..at as usize] == *PRIM_PREFIX);
        let a_given_name_stays = of_the_prelude && in_view(&way.text(&row.whole)) > 0;
        if past > 0
            && !of_the_prelude
            && let Some(best) = open.into_iter().next()
        {
            let text = best.text(&row.whole);
            let hiders = self.unhide(first_name(&text), None);
            if own {
                self.stands_in_the_way(&hiders, None);
            }
            if (hiders.is_empty() && !self.a_row_hides(&text, g)) || own {
                way = best;
            }
        }
        // (Where no path leads to the item's module: through one that passes the item on, as in a goal. The search is spared while a line may still be chosen for the item.)
        let whole = matches!(way, Spelling::ByName | Spelling::Whole);
        let asks = whole && row.own.is_some() && (self.p.further || !no_way);
        let around = self.rows.around.filter(|_| asks);
        let a_field = |_: &str| matches!(row.kind, GlobalKind::Field { .. });
        let through = around.and_then(|it| it.way_to(&it.as_asked(&row.whole, a_field)));
        if let GlobalKind::Con { sort } = row.kind
            && (whole || matches!(way, Spelling::Behind(..)))
            && !own
            && !matches!(through, Some(Spelling::Through(_)))
        {
            // (a name that passes levels to the type passes none to a constructor)
            if let Some(its_type) = self.p.some_way(sort).filter(|_| whole) {
                return Ok(format!("{its_type}.{}", self.own_name(g)));
            }
            // (behind its module's name a constructor's name means all that share it there)
            if (self.rows.shares_its_name)(g) {
                return Err(sort);
            }
        }
        // (what is unfolded is the item, whatever its name passes: so such a name serves where no path leads)
        if whole
            && self.names_what_unfolds
            && !matches!(through, Some(Spelling::Through(_)))
            && self.is_shut(&row, &Spelling::Whole)
            && let Some(text) = self.p.some_way(g)
        {
            return Ok(text.to_string());
        }
        if whole && self.is_shut(&row, &Spelling::Whole) {
            self.p.noted.shut.insert(g);
            if let GlobalKind::Con { sort } = row.kind {
                self.p.noted.shut.insert(sort);
            }
        }
        let text = match &through {
            Some(Spelling::Through(path)) => self.p.home.mounts.written(path),
            _ if whole => self.p.home.mounts.written(&row.whole),
            _ => way.text(&row.whole),
        };
        let text = text.into_owned();
        let hidden = a_given_name_stays
            || !self.unhide(first_name(&text), None).is_empty()
            || self.a_row_hides(&text, g);
        Ok(match hidden {
            // (a whole name whose first name, its library's or the prelude's, is hidden)
            true if whole => format!("{BEHIND_PACKAGE}{text}"),
            _ => text,
        })
    }

    /// Whether `way` goes down from a module, or as the whole name from a library, to the module of `row` and would not read back.
    fn is_shut(&self, row: &Row, way: &Spelling) -> bool {
        let from = match way {
            Spelling::Behind(_, from) => *from,
            Spelling::Whole => first_name(&row.whole).len() as u32 + 1,
            _ => return false,
        };
        let module = |upto: u32| &row.whole[..upto as usize - 1];
        (row.own)
            .is_some_and(|own| own > from && !(self.rows.leads_down)(module(from), module(own)))
    }

    /// A use of the module's own item `g` by the module's whole path, which means it as other modules see it ([`Head::FromOutside`]): inside the item's blocks no
    /// shorter way says that. A constructor whose name others have goes behind its type.
    fn meant_from_outside(&mut self, g: GlobalId, from: Span) {
        let own = self.own_name(g);
        let others = |(_, items): &(Source, Vec<GlobalId>)| items.iter().any(|i| *i != g);
        let name = match (self.rows.row)(g).kind {
            GlobalKind::Con { sort } if self.p.brought.get(&own).is_some_and(others) => {
                format!("{}.{own}", self.whole_path_of(sort))
            }
            _ => self.whole_path_of(g),
        };
        self.written(&name, Mark::Is(self.item(g)), from);
    }

    /// The module's whole path to its own item `g`, behind `package.` where a nearer name would be read in its place.
    fn whole_path_of(&mut self, g: GlobalId) -> String {
        let whole = (self.p.home.mounts.written(&(self.rows.row)(g).whole)).into_owned();
        let hidden =
            !self.unhide(first_name(&whole), None).is_empty() || self.a_row_hides(&whole, g);
        match hidden {
            true => format!("{BEHIND_PACKAGE}{whole}"),
            false => whole,
        }
    }

    /// Whether a reader who has passed every name in view finds something else where `name` is written for the item `g`: a bare name that the header brings
    /// or the module has declared is spelled like `name`, or like its first name as a reader takes it ([`first_name`]), and means neither `g` nor the type that `g` is written behind. (A
    /// reader looks the first name of a path up as a term's before it takes it for a library's or the prelude's, and then reads the rest as
    /// projections: `scope/means.rs`, `head`. But a name that the header gives a module comes before what `use` lines and the prelude bring: a path to `g` behind it, and its first
    /// name, are hidden only where a member of the item covers the path.) A bare name under which the header brings several constructors means them all, so it hides
    /// each of them that is meant alone.
    fn a_row_hides(&self, name: &str, g: GlobalId) -> bool {
        let Some((from, items)) = self.p.brought.get(first_name(name)) else {
            return false;
        };
        let row = (self.rows.row)(g);
        // (Asked of a bare name, this lets it pass as a path's first name. Not if it is itself a way to `g`: bare, it means what was brought.)
        let by_a_module = || {
            let ways = self.p.home.ways_to(&row.whole, row.own);
            let (down, others): (Vec<_>, Vec<_>) = (ways.iter())
                .map(|way| (matches!(way, Spelling::Behind(..)), way.text(&row.whole)))
                .partition(|(down, _)| *down);
            *from != Source::Module
                && !self.p.covered.contains(name)
                && (down.iter()).any(|(_, text)| **text == *name || first_name(text) == name)
                && (others.iter()).all(|(_, text)| **text != *name)
        };
        let behind = match row.kind {
            GlobalKind::Con { sort } => Some(sort),
            GlobalKind::Field { record, .. } => Some(record),
            _ => None,
        };
        let shared =
            first_name(name) == name && items.contains(&g) && items.iter().any(|other| *other != g);
        let meant = items.contains(&g) || behind.is_some_and(|owner| items.contains(&owner));
        shared || !(meant || by_a_module())
    }

    /// A use of the item `g`.
    fn global(&mut self, g: GlobalId, from: Span) {
        let name = self.spelling(g);
        if name.contains('@') {
            let shown = crate::names::shown(&name);
            self.cannot_be_read_back(|| format!("it names `{shown}`, which no text can write"));
        }
        self.written(&name, Mark::Is(self.item(g)), from);
    }

    /// The item `g` on an `unfolding` line or after `unfold`.
    fn unfolded(&mut self, g: GlobalId, from: Span) {
        self.names_what_unfolds = true;
        self.global(g, from);
        self.names_what_unfolds = false;
    }

    /// The head `op` as a name in view, if it is one: a variable, a name of the group's, a name that an `open` line in force brings.
    fn in_view(&self, ast: &Ast, op: &Head) -> Option<u32> {
        match op {
            Head::Sibling(tok) | Head::Where(tok) => self.by_tok.get(tok).copied(),
            Head::Local(id) => self.by_id.get(id).and_then(|v| v.last().copied()),
            Head::ProjOf { of, field } => {
                self.opened_at(ast, *of, *field).map(|k| self.of_opened[k])
            }
            _ => None,
        }
    }

    /// What a use of the item `g` stands for.
    fn item(&self, g: GlobalId) -> Stands {
        Stands::Global(name_in_a_place(self.rows.row, g))
    }

    /// What a bare name stands for that the constructors `candidates` share.
    fn one_of(&self, candidates: &[GlobalId]) -> Stands {
        one_of(self.rows.row, candidates)
    }

    /// How the bare name is written that the constructors `candidates` share: by the best text that the module has for every one of
    /// them, which after `use M.{nil as empty}` is `empty`. If it has none, by the name under which the first of them was declared.
    fn shared_name(&self, candidates: &[GlobalId]) -> String {
        let first = in_order(self.rows.row, candidates)[0].1;
        let best = self.shared_texts(candidates).into_iter().next();
        best.map_or_else(|| self.own_name(first), |(text, _)| text)
    }

    /// The texts that the module has for every one of `candidates`, the best first, each with whether it is a whole path.
    fn shared_texts(&self, candidates: &[GlobalId]) -> Vec<(String, bool)> {
        // (a name that the prelude or a line brings for each of them)
        let for_all = |(_, (_, items)): &(&String, &(Source, Vec<GlobalId>))| {
            candidates.iter().all(|c| items.contains(c))
        };
        let brought = (self.p.brought.sorted().filter(for_all)).map(|(name, _)| name.clone());
        let row = (self.p.together.iter()).find(|(row, _)| row.all == candidates);
        let behind = row.and_then(|(_, text)| text.clone());
        let whole = |path: &str| (self.p.home.mounts.written(path).into_owned(), true);
        let texts = |(_, c): &(Arc<str>, GlobalId)| -> Vec<(String, bool)> {
            let row = (self.rows.row)(*c);
            let ways = self.p.home.ways_to(&row.whole, row.own);
            let own = self.p.home.short(&row.whole).len() < row.whole.len();
            // (A bare name that a line brings goes by the whole name, which they may share: it may be brought for one of them alone.)
            let open = (ways.iter().chain([&Spelling::Whole]))
                .filter(|way| !matches!(way, Spelling::As(name) if !name.contains('.')))
                .filter(|way| own || !self.is_shut(&row, way));
            let text = |way: &Spelling| match way {
                Spelling::Whole => whole(&row.whole),
                _ => (way.text(&row.whole).into_owned(), false),
            };
            open.map(text).collect()
        };
        let named = in_order(self.rows.row, candidates);
        let (first, others) = named.split_first().expect("the session's check found one");
        let others: Vec<_> = others.iter().map(texts).collect();
        let shared = |text: &_| others.iter().all(|theirs| theirs.contains(text));
        let to_the_row = row.and_then(|(row, _)| {
            let path = format!("{}.{}", row.module, row.rest);
            match self.rows.around.and_then(|around| around.way_to(&path)) {
                None => Some(whole(&path)),
                Some(Spelling::Through(path)) => Some(whole(&path)),
                Some(_) => None,
            }
        });
        (brought.chain(behind).map(|text| (text, false)))
            .chain(texts(first).into_iter().filter(shared))
            .chain(to_the_row)
            .filter(|(text, _)| !self.p.covered.contains(text))
            .collect()
    }

    /// The name under which `g` was declared.
    fn own_name(&self, g: GlobalId) -> String {
        let row = (self.rows.row)(g);
        row.whole[row.own.unwrap_or(0) as usize..].to_string()
    }

    /// [`Pen::shared_name`], noted for whoever chooses the print's own lines ([`Noted::shared`]).
    fn shared_and_noted(&mut self, candidates: &[GlobalId]) -> String {
        let name = self.shared_name(candidates);
        (self.p.noted.shared).insert((name.clone(), candidates.to_vec()));
        name
    }

    /// A constructor's name: one constructor's, or the bare name that several share.
    fn constructor(&mut self, candidates: &[GlobalId], from: Span) {
        if let [one] = candidates {
            return self.global(*one, from);
        }
        let best = self.shared_and_noted(candidates);
        let texts = self.shared_texts(candidates);
        // (no name serves them all, and the one that is written means something else here)
        let others =
            |(_, items): &(Source, Vec<GlobalId>)| !candidates.iter().any(|c| items.contains(c));
        if texts.is_empty() && self.p.brought.get(&best).is_some_and(others) {
            self.cannot_be_read_back(|| NO_SHARED_NAME.to_string());
        }
        // (As for one item: the first text that no name hides which cannot give way, else a whole path behind `package.`. A line's name for a module comes before its name for an item.)
        let free = |(text, whole): &&(String, bool)| {
            let first = first_name(text);
            let hides = |(from, _): &(Source, _)| *whole || *from == Source::Module;
            !self.is_hidden_for_good(first)
                && (first == text || !self.p.brought.get(first).is_some_and(hides))
        };
        let name = match (texts.iter().find(free), texts.iter().find(|it| it.1)) {
            (Some((text, _)), _) => text.clone(),
            (None, Some((whole, _))) => format!("{BEHIND_PACKAGE}{whole}"),
            (None, None) => {
                let hidden = (!texts.is_empty()).then(|| candidates.to_vec());
                self.p.noted.shared_and_hidden.extend(hidden);
                best
            }
        };
        self.written(&name, Mark::Is(self.one_of(candidates)), from);
    }

    /// The module's source at `at`; nothing if that is no range of it.
    fn host_text(&self, at: Span) -> &'a str {
        match at.holds_in(self.rows.tk.src()) {
            true => at.text(self.rows.tk.src()),
            false => "",
        }
    }

    /// The label that the token `tok` names. (antt's own token of a projection holds the dot.)
    fn label_text(&self, tok: TokIx) -> &'a str {
        self.rows.tk.text(tok).trim_start_matches('.')
    }

    /// A name that no scope resolves, such as a field's or a named argument's, which stands for `stands`. `dot`: behind the dot of a
    /// projection.
    fn label(&mut self, tok: TokIx, dot: bool, stands: Stands) {
        let tk = self.rows.tk;
        let name = match dot || self.is_a_bare_number(tok) {
            true => crate::names::label(self.label_text(tok)),
            // (an update's `t.0x1` is the field `1` of `t`, and `t.«0x1»` a field of that name)
            false if tk.tokens().kind(tok) == TokKind::QName => {
                tk.tokens().written(tk.src(), tok).into()
            }
            false => crate::names::written(self.label_text(tok)),
        };
        let (kind, text) = match dot {
            true => (TokKind::ProjName, format!(".{name}")),
            false => (TokKind::Name, name.into_owned()),
        };
        if dot {
            self.next_kind = Some(antt_ide::TokenKind::Projection);
        }
        self.name(
            kind,
            Text::Own(text.into()),
            Mark::Is(stands),
            self.rows.tk.span(tok),
        );
        self.ann.last_mut().expect("just pushed").glued = dot;
        if let Some(mark) = self.marks.last_mut() {
            (mark.skip, mark.label) = (u32::from(dot), Some(tok));
        }
    }

    // ---- declarations

    /// The level parameters `toks` come into scope, written in braces if there are any.
    fn level_names(&mut self, ast: &Ast, toks: &[TokIx]) {
        if toks.is_empty() {
            return;
        }
        self.opens(TokKind::LBrace, None, false);
        for tok in toks {
            let no = self.bound(*tok, true);
            let k = self.levels.len() as u32;
            let bound = ast.level_bounds().iter().find(|it| it.0 == k);
            self.parenthesized(bound.is_some() && toks.len() > 1, |pen| {
                pen.next_kind = Some(antt_ide::TokenKind::Level);
                pen.binds(no, *tok);
                if let Some((_, least)) = bound {
                    pen.word(TokKind::Name, Text::Fixed("≥"));
                    pen.level(least, 0, pen.rows.tk.span(*tok));
                }
            });
            self.levels.push(no);
        }
        self.closes();
    }

    /// `mod _`, or `mod` and the module's own last name for the line whose body is the file.
    fn begins_a_section(&mut self, the_files: bool) {
        self.rw(Rw::Mod);
        if !the_files {
            return self.rw(Rw::Underscore);
        }
        let home = &self.p.home;
        let whole = home.mounts.written(home.prefix.trim_end_matches('.'));
        let own = whole.rsplit('.').next().expect("a path has a name");
        let own = crate::names::written(&atoms::canonical(own)).into_owned();
        self.word(TokKind::Name, Text::Own(own.into()));
    }

    /// The header of a `mod _` block, or the file's `mod … where` line. Returns what it binds: its level parameters and its variables.
    fn block_header(
        &mut self,
        ast: &Ast,
        (binders, levels): (&[Binder], &[TokIx]),
        as_a_line: bool,
    ) -> (Vec<u32>, Parameters) {
        self.line(match as_a_line {
            true => DeclSort::Import,
            false => DeclSort::Other,
        });
        self.begins_a_section(as_a_line);
        let (first_level, first) = (self.levels.len(), self.scope.len());
        self.level_names(ast, levels);
        self.seen_by_other_groups = true;
        self.telescope(ast, binders, Telescope::Parameters);
        self.seen_by_other_groups = false;
        self.ends_the_head();
        let variables = self.scope[first..].iter();
        (
            self.levels[first_level..].to_vec(),
            variables
                .filter_map(|(id, no)| {
                    let b = &self.bound[*no as usize];
                    Some(((*id)?, *no, b.label, Arc::clone(&b.base)))
                })
                .collect(),
        )
    }

    /// `use` lines for `leaves`, each with whether its path stands behind `package.`.
    fn leaves(&mut self, leaves: &[(Leaf, bool)]) {
        // `path`, which is the leaf's whole path or what is left of it in a list, and the leaf's `as` name
        let leaf = |pen: &mut Pen<'_>, path: &str, ((leaf, brought), _): &(Leaf, bool)| {
            let last = leaf.path.rsplit('.').next().unwrap_or(&leaf.path);
            let gives = leaf
                .rename
                .as_ref()
                .map_or(last, |rename| rename.canonical());
            pen.p.taken.insert(gives.to_string());
            // (A line given as data has no glob: its last name `*` is an item's. In a text that name is escaped, or the line would be one.)
            let path = match (path.strip_suffix(".*"), path) {
                (Some(module), _) => &format!("{module}.{ESCAPE_OPEN}*{ESCAPE_CLOSE}"),
                (None, "*") => &format!("{ESCAPE_OPEN}*{ESCAPE_CLOSE}"),
                (None, path) => path,
            };
            if !path.is_empty() {
                pen.in_a_line(path, brought, leaf.at);
            }
            if let Some(rename) = &leaf.rename {
                pen.rw(Rw::As);
                pen.in_a_line(rename.canonical(), brought, leaf.at);
            }
        };
        // What a leaf's last name stands behind, if the leaf can share a line. One with an `as` name has a line of its own. So has one that
        // brought nothing, which the header refused or did not come to: what a host states there may be no name at all, and is to cost no other leaf its reading.
        fn behind(((leaf, brought), _): &(Leaf, bool)) -> Option<&str> {
            match (&leaf.rename, brought) {
                (Some(_), _) | (_, Stands::Label) => None,
                // (a module's path stands in no list)
                (_, Stands::Module(_)) => None,
                _ if leaf.form == Some(LeafForm::Module) => None,
                (None, _) => Some(leaf.path.rsplit_once('.')?.0),
            }
        }
        let pen = self;
        // (Leaves that follow one another, bear the same marks and bring names from behind one path share a line, `from a.b use c, d`. Their order stays.)
        let together = |a: &(Leaf, bool), b: &(Leaf, bool)| {
            behind(a).is_some()
                && behind(a) == behind(b)
                && (a.0.0.public, a.0.0.unfoldable) == (b.0.0.public, b.0.0.unfoldable)
                && a.0.0.applied == b.0.0.applied
        };
        for line in leaves.chunk_by(together) {
            let first = &line[0].0.0;
            pen.line(DeclSort::Import);
            if first.unfoldable {
                pen.rw(Rw::Unfoldable);
            }
            let public = first.public;
            #[cfg(test)]
            let public = public && !NO_LINE_IS_PUB_IN_THIS_TEST.get();
            if public {
                pen.rw(Rw::Pub);
            }
            // (In a text the path behind `use` names a module, and anything else stands in the list of a `from` line, alone and with an `as` name too.)
            // (a line that says which it brings is written in that form, whatever came of it)
            let an_item = match first.form {
                Some(form) => form == LeafForm::Item,
                None => matches!(line[0].0.1, Stands::Global(_) | Stands::OneOf(_)),
            };
            let path = match behind(&line[0]).filter(|_| line.len() > 1) {
                Some(path) => Some(path),
                None => first
                    .path
                    .rsplit_once('.')
                    .filter(|_| an_item)
                    .map(|cut| cut.0),
            };
            // (the leaves of a line begin alike, so what covers the first name for one of them sends the line to the libraries)
            let hidden = pen.found(first_name(&first.path)).is_some();
            let rooted = match hidden || line.iter().any(|one| one.1) {
                true => BEHIND_PACKAGE,
                false => "",
            };
            // (a module that is given levels ends the path, or stands before the list)
            let given = first.applied.as_ref().and_then(|(names, passes)| {
                let cut = first.path.match_indices('.').nth(names.checked_sub(1)?);
                let module = &first.path[..cut.map_or(first.path.len(), |it| it.0)];
                (path.is_some() == cut.is_some()).then_some((module, passes))
            });
            let path = path.map(|path| given.map_or(path, |it| it.0));
            pen.begins_an_import(path.is_some());
            if let (None, Some((module, passes))) = (path, given) {
                pen.path_of_a_line(&format!("{rooted}{module}"), Some(passes));
                leaf(pen, "", &line[0]);
                continue;
            }
            let Some(path) = path else {
                leaf(pen, &format!("{rooted}{}", first.path), &line[0]);
                continue;
            };
            pen.path_of_a_line(&format!("{rooted}{path}"), given.map(|it| it.1));
            pen.rw(Rw::Use);
            pen.list_behind_use(line, |pen, one| {
                leaf(pen, &one.0.0.path[path.len() + 1..], one)
            });
        }
    }

    /// The word that begins a line which brings items of a module, or the module.
    fn begins_an_import(&mut self, of_items: bool) {
        self.rw(if of_items { Rw::From } else { Rw::Use });
    }

    /// The list behind the `use` of a `from` or `open` line.
    fn list_behind_use<T>(&mut self, all: &[T], mut one: impl FnMut(&mut Self, &T)) {
        for (k, x) in all.iter().enumerate() {
            if k > 0 {
                self.word(TokKind::Comma, Text::Fixed(","));
            }
            let first = self.words.len();
            one(self, x);
            if let Some(Text::Own(name)) = self.words.get_mut(first).map(|it| &mut it.text) {
                *name = crate::names::in_a_list(name).as_ref().into();
            }
        }
    }

    /// A name that a `use` line brings, which no variable in view hides.
    fn in_a_line(&mut self, name: &str, brought: &Stands, from: Span) {
        let kind = match name.contains('.') {
            true => TokKind::QName,
            false => TokKind::Name,
        };
        self.spelled.insert(first_name(name).to_string());
        let text = Text::Own(self.as_written(name).into());
        self.name(kind, text, Mark::Is(brought.clone()), from);
    }

    /// The line that stands for the group `g`, whose definition `by` lists `value` ([`Giving`]).
    fn applied_line(&mut self, g: &Scoped, by: GlobalId, value: TmRef) {
        self.each_name_has_its_line(g);
        let giving = self.p.applied.giving.iter().find(|it| it.by == by).cloned();
        // (the parser needs an argument, and reads levels alone as a line that gives no terms)
        let reads = match g.ast.get(value) {
            Tm::App(f, Arg::Levels(_)) => matches!(g.ast.get(*f), Tm::App(..)),
            other => matches!(other, Tm::App(..)),
        };
        let Some(giving) = giving.filter(|_| reads) else {
            let takes = matches!(g.ast.get(value), Tm::RecordLit(_));
            let why = if takes { NO_MODULE_LINE } else { NO_USE_LINE };
            return self.cannot_be_read_back(|| why.to_string());
        };
        let (whole, mut path) = giving.module;
        let library = first_name(&path);
        if self.p.brought.contains_key(library)
            || self.p.modules.contains(library)
            || self.p.declared_by_some_group.contains(library)
            || self.found(library).is_some()
        {
            path.insert_str(0, BEHIND_PACKAGE);
        }
        self.line(DeclSort::Import);
        self.begins_an_import(matches!(giving.gives, Gives::Items(_)));
        let first = self.words.len();
        self.spelled.insert(first_name(&path).to_string());
        self.path_of_a_line(&path, None);
        self.arguments(&g.ast, value, false);
        if self.a_hole_since(first) {
            self.cannot_be_read_back(|| A_HOLE_IN_A_USE.to_string());
        }
        let last = |path: &str| path.rsplit('.').next().unwrap_or_default().to_string();
        let at = g.ast.span(value);
        match giving.gives {
            Gives::Items(items) => {
                self.rw(Rw::Use);
                self.list_behind_use(&items, |pen, (item, path, name)| {
                    let item = pen.item(*item);
                    pen.in_a_line(path, &item, at);
                    if last(path) != *name {
                        pen.rw(Rw::As);
                        pen.in_a_line(name, &item, at);
                    }
                });
            }
            Gives::Module(name) if last(&path) == name => {}
            Gives::Module(name) => {
                self.rw(Rw::As);
                self.in_a_line(&name, &Stands::Module(whole), at);
            }
        }
    }

    /// Whether a hole's token has been written from the word `first` on.
    fn a_hole_since(&self, first: usize) -> bool {
        use TokKind::{Hole, HoleOpen, NamedHole};
        (self.words[first..].iter()).any(|w| matches!(w.kind, Hole | NamedHole | HoleOpen))
    }

    /// The group is left out if a name in it passes something and no line in force brings it so.
    fn each_name_has_its_line(&mut self, g: &Scoped) {
        // TODO: write what [`Ast::write_out_what_names_pass`] leaves
        let lacks = |t: &Tm| {
            let (Tm::Head(head) | Tm::OpApp { op: head, .. }) = t else {
                return None;
            };
            let (item, passes) = match head {
                Head::Global(item, passes) => (*item, passes),
                Head::Derived(it) => (it.sort, &it.passes),
                _ => return None,
            };
            (!passes.is_empty() && self.p.way(item, passes).is_none()).then_some(item)
        };
        if let Some(item) = g.ast.terms().find_map(lacks) {
            let name = self.own_name(item);
            let name = crate::names::shown(&name);
            self.cannot_be_read_back(|| {
                format!("it uses `{name}` at arguments for its module, and no `use` line of this print gives them here")
            });
        }
    }

    /// `a.b`, or `a.b {ℓ}`.
    fn path_of_a_line(&mut self, path: &str, passes: Option<&Passes>) {
        let kind = match path.contains('.') {
            true => TokKind::QName,
            false => TokKind::Name,
        };
        let text = self.as_written(path);
        self.word(kind, Text::Own(text.into()));
        if passes.is_some_and(Passes::is_same) {
            self.rw(Rw::Rest);
        } else if let Some(passes) = passes {
            let levels = passes.levels().iter().flatten().map(Level::of_the_kernels);
            self.opens(TokKind::LBrace, Some(Sep::Comma), false);
            self.items(&Vec::from_iter(levels), |pen, l| {
                pen.level(l, 0, Span::default())
            });
            self.closes();
        }
    }

    /// The name that the token `tok` declares comes into view. `joins`: it is a bare name of the module once the group has ended.
    fn declare(&mut self, tok: TokIx, joins: bool, layer: Layer) {
        self.seen_by_other_groups = true;
        let no = self.bound(tok, false);
        self.seen_by_other_groups = false;
        let id = (self.minted.iter().find(|(t, _)| *t == tok)).map(|(_, g)| *g);
        let base = &*self.bound[no as usize].base;
        let taken = self.p.taken.contains(base) || self.p.declared_by_some_group.contains(base);
        let b = &mut self.bound[no as usize];
        (b.fixed, b.declared, b.joins, b.layer) = (!b.generated, Some(id), joins, layer);
        b.primed = b.generated && (b.primed || taken);
        // (no text declares a name that an `open` line has brought into the block, or that a parameter of a block around it has, whether or not anything
        // mentions that one: it gives way. An implicit parameter cannot: there the reader's refusal stands above the group)
        if layer == Layer::Member && joins && b.fixed {
            let base = Arc::clone(&b.base);
            let early = |no: &u32| self.bound[*no as usize].early.is_some();
            let earlier: Vec<u32> = (self.nearer(&base, None).into_iter())
                .filter(early)
                .collect();
            self.stands_in_the_way(&earlier, None);
        }
        self.by_tok.insert(tok, no);
        self.enter(None, no);
    }

    /// The names that a group declares come into view, before any of it is written: a member of a `mutual` block may mention them all.
    fn declare_all(&mut self, g: &Scoped, layer: Layer) {
        let joins = !matches!(g.kind, ScopedKind::Open { .. });
        let fields: &[(TokIx, TmRef)] = match &g.kind {
            ScopedKind::Record(r) => &r.fields,
            _ => &[],
        };
        // (a field is a variable of its record's body, and outside it no bare name)
        for tok in g.declared_names() {
            if !fields.iter().any(|(f, _)| *f == tok) {
                self.declare(tok, joins, layer);
            }
        }
    }

    /// The word that declares the name that the token `tok` declares.
    fn declared(&mut self, tok: TokIx) {
        match self.by_tok.get(&tok) {
            Some(&no) => self.binds(no, tok),
            None => self.label(tok, false, Stands::Label),
        }
    }

    /// `infixl 6 ◌+◌`, on the line that has begun, above what declares the name.
    fn fixity_line(&mut self, no: u32, fixity: Fixity, from: Span) {
        self.fixities.push((no, fixity));
        self.rw(match fixity.assoc {
            Assoc::Non => Rw::Infix,
            Assoc::Left => Rw::Infixl,
            Assoc::Right => Rw::Infixr,
        });
        self.number(fixity.level.into());
        self.name(TokKind::Name, Text::Of(no), Mark::Uses(no), from);
    }

    /// `unfoldable`, `abbrev` and `axiom`, as a text needs them: there a definition is abstract unless it is marked.
    fn sealing_marks(&mut self, g: &Scoped) {
        if g.sealing.pattern {
            self.word(TokKind::Name, Text::Fixed("pattern"));
        }
        if g.sealing.unfoldable {
            self.rw(Rw::Unfoldable);
        }
        if !g.sealing.opaque {
            self.rw(Rw::Abbreviation);
        }
        if g.sealing.axiom {
            self.rw(Rw::Axiom);
        }
    }

    /// `unfolding g h`
    fn unfolding_line(&mut self, g: &Scoped) {
        if !g.sealing.unfolding.is_empty() {
            self.line(DeclSort::Line);
            self.rw(Rw::Unfolding);
            (g.sealing.unfolding.iter()).for_each(|(at, g)| self.unfolded(*g, *at));
        }
    }

    /// `pub keyword Name {ℓ} (params) : ty where`
    fn type_head(
        &mut self,
        ast: &Ast,
        (public, kw): (bool, Rw),
        name: TokIx,
        levels: &[TokIx],
        params: &[Binder],
        ty: TmRef,
    ) {
        self.line(DeclSort::Other);
        if public {
            self.rw(Rw::Pub);
        }
        self.rw(kw);
        self.declared(name);
        self.level_names(ast, levels);
        let of = match kw {
            Rw::Data => Telescope::Parameters,
            _ => Telescope::OfARecord,
        };
        self.telescope(ast, params, of);
        self.rw(Rw::Colon);
        self.tm(ast, ty, Want::Any, true);
        self.ends_the_head();
    }

    /// A group whose names are in view. `outer` of its level parameters are those of the blocks around it.
    fn group(&mut self, g: &Scoped, outer: usize, standing: Standing) {
        self.each_name_has_its_line(g);
        if self.gives_out() {
            return;
        }
        let (ast, in_view, in_scope) = (&g.ast, self.scope.len(), self.levels.len());
        let levels = &g.levels[outer.min(g.levels.len())..];
        for (tok, fixity) in &g.fixities {
            if let Some(&no) = self.by_tok.get(tok) {
                // (Constructors of several types may share a name. The tree has the name's one fixity line at each of the types. A text may have it once: a
                // `mutual` block's lines are its surroundings', and a `module _` block's join its surroundings' when it ends. A `where` block's are its own.)
                if standing != Standing::Helper {
                    let line = (self.bound[no as usize].base.to_string(), *fixity);
                    let lines = &self.p.fixity_lines;
                    let lines = lines.iter().chain(&self.p.fixity_lines_of_this_group);
                    if lines.into_iter().any(|l| *l == line) {
                        self.fixities.push((no, *fixity));
                        continue;
                    }
                    self.p.fixity_lines_of_this_group.push(line);
                }
                self.line(DeclSort::Fixity);
                self.fixity_line(no, *fixity, self.rows.tk.span(*tok));
            }
        }
        let public = !g.private
            && match standing {
                Standing::Alone => true,
                Standing::Member { private } => !private,
                Standing::Helper => false,
            };
        match &g.kind {
            ScopedKind::Function { name, .. } if g.sealing.bundle => {
                self.line(DeclSort::Other);
                if public {
                    self.rw(Rw::Pub);
                }
                self.rw(Rw::Unfolding);
                self.declared(*name);
                self.rw(Rw::Eq);
                self.opens(TokKind::LParen, Some(Sep::Comma), false);
                self.items(&g.sealing.unfolding, |pen, (at, g)| pen.unfolded(*g, *at));
                self.closes();
            }
            ScopedKind::Function { name, ty, clauses } => {
                self.line(DeclSort::Sig);
                if g.sealing.instance {
                    self.word(TokKind::Name, Text::Fixed("instance"));
                }
                if standing == Standing::Alone {
                    self.sealing_marks(g);
                }
                // (what is declared under a generated name is in no module's table)
                let generated = |no: &u32| self.bound[*no as usize].generated;
                if public && !self.by_tok.get(name).is_some_and(generated) {
                    self.rw(Rw::Pub);
                }
                self.declared(*name);
                self.level_names(ast, levels);
                self.rw(Rw::Colon);
                self.ty(ast, *ty, Want::Any, true);
                if standing == Standing::Alone {
                    self.unfolding_line(g);
                }
                clauses.iter().for_each(|c| self.clause(ast, *name, c));
            }
            ScopedKind::Data(d) => {
                self.type_head(ast, (public, Rw::Data), d.name, levels, &d.params, d.ty);
                self.block(|pen| {
                    for con in &d.cons {
                        pen.row();
                        con.names.iter().for_each(|c| pen.declared(*c));
                        pen.rw(Rw::Colon);
                        pen.tm(ast, con.ty, Want::Any, true);
                    }
                });
            }
            ScopedKind::Record(r) => {
                let first = self.scope.len();
                self.type_head(ast, (public, Rw::Record), r.name, levels, &r.params, r.ty);
                let own = self.scope[first..].iter().map(|(_, no)| *no).collect();
                self.record = self.by_tok.get(&r.name).map(|name| (*name, own));
                self.block(|pen| {
                    let params = pen.scope.len();
                    let around = std::mem::replace(&mut pen.list_from, params);
                    for (k, (field, ty)) in r.fields.iter().enumerate() {
                        let no = pen.bound(*field, true);
                        let id = (pen.minted.iter().find(|(t, _)| t == field)).map(|(_, g)| *g);
                        pen.bound[no as usize].declared = Some(id);
                        if let Some(fixity) = r.field_fixities[k] {
                            pen.row();
                            pen.fixity_line(no, fixity, pen.rows.tk.span(*field));
                        }
                        pen.row();
                        if r.field_public[k] {
                            pen.rw(Rw::Pub);
                        }
                        pen.binds(no, *field);
                        let binder = r.field_binders[k];
                        let apart = pen.bound_apart(*field, no, binder);
                        pen.rw(Rw::Colon);
                        pen.ty(ast, *ty, Want::Any, true);
                        pen.enter(Some(pen.rows.tk.binder_id(binder)), apart.unwrap_or(no));
                        if let Some(line) = &r.field_opened[k] {
                            pen.row();
                            if line.public {
                                pen.rw(Rw::Pub);
                            }
                            pen.rw(Rw::Open);
                            let at = pen.rows.tk.span(*field);
                            pen.name(TokKind::Name, Text::Of(no), Mark::Uses(no), at);
                            pen.rw(Rw::Use);
                            if line.names.is_empty() {
                                pen.word(TokKind::Name, Text::Fixed("*"));
                                continue;
                            }
                            // (the names are in force below, where their uses are written as projections)
                            pen.list_of_an_open(&line.names, |pen, (_, n)| {
                                pen.label(n.field, false, Stands::Label);
                                if pen.label_text(n.name) != pen.label_text(n.field) {
                                    pen.rw(Rw::As);
                                    pen.label(n.name, false, Stands::Label);
                                }
                                let no = pen.bound(n.name, true);
                                pen.enter(None, no);
                            });
                            let first = pen.scope.len() - line.names.len();
                            for (nth, own) in line.fixities.iter().enumerate() {
                                if let Some(own) = own {
                                    let at = pen.rows.tk.span(line.names[nth].name);
                                    pen.row();
                                    pen.fixity_line(pen.scope[first + nth].1, *own, at);
                                }
                            }
                        }
                    }
                    pen.list_from = around;
                    pen.leave(params);
                });
            }
            ScopedKind::Mutual(members) => {
                self.line(DeclSort::Other);
                // (only functions have bodies to unfold)
                if (members.iter()).all(|m| matches!(m.kind, ScopedKind::Function { .. })) {
                    self.sealing_marks(g);
                }
                self.rw(Rw::Mutual);
                // (a later member's fixity line is in force in the earlier ones too)
                for (tok, fixity) in members.iter().flat_map(|m| &m.fixities) {
                    if let Some(&no) = self.by_tok.get(tok) {
                        self.fixities.push((no, *fixity));
                    }
                }
                self.block(|pen| {
                    pen.unfolding_line(g);
                    let member = Standing::Member { private: g.private };
                    members.iter().for_each(|m| pen.group(m, outer, member));
                });
            }
            ScopedKind::Open {
                openee,
                names,
                defines,
                ..
            } => self.open_line(ast, *openee, names, *defines),
            ScopedKind::Ruleset { name, list } => {
                self.line(DeclSort::Other);
                if public {
                    self.rw(Rw::Pub);
                }
                match g.sealing.instance {
                    true => self.word(TokKind::Name, Text::Fixed("instances")),
                    false => self.rw(Rw::Ruleset),
                }
                self.declared(*name);
                self.rw(Rw::Eq);
                // (the grammar takes one item)
                self.tm(ast, *list, Want::Atom, false);
            }
        }
        self.leave(in_view);
        self.levels.truncate(in_scope);
        self.comes_up();
    }

    /// One clause of the function that the token `name` declares, with its `where` block.
    fn clause(&mut self, ast: &Ast, name: TokIx, c: &Clause) {
        self.line(DeclSort::Def);
        let in_view = self.scope.len();
        match &c.lhs {
            ClauseLhs::Alias => self.member(name, c.span),
            ClauseLhs::Patterns { pats, head_parts } => {
                self.member(name, head_parts.first().copied().unwrap_or(c.span));
                self.patterns(pats);
            }
        }
        self.rw(Rw::Eq);
        // (the body sees every function of the block, which is written after it; each of those sees itself and the ones before it)
        let without_the_block = self.scope.len();
        (c.where_.iter()).for_each(|w| self.declare_all(w, Layer::Block));
        // (a line that opens a term stands behind the function that holds the term, and is written in its place, with its names' fixities)
        let (toks, opened) = (self.rows.tk.tokens(), self.p.opened.len());
        let of_a_term = |k: usize| match (&c.where_[k].kind, &c.where_.get(k + 1)?.kind) {
            (ScopedKind::Function { name, clauses, .. }, ScopedKind::Open { names, .. })
                if crate::scope::names_an_opened_value(toks, *name) =>
            {
                Some((*name, clauses[0].body, names, &c.where_[k + 1].fixities))
            }
            _ => None,
        };
        for (value, _, names, fixities) in (0..c.where_.len()).filter_map(of_a_term) {
            for n in names {
                self.declare(n.name, false, Layer::Block);
                // (above the line a reader refuses what else has the name)
                let b = &mut self.bound[self.by_tok[&n.name] as usize];
                b.primed |= self.p.names(&b.base) || self.by_name[&*b.base].len() > 1;
                self.of_opened.push(self.by_tok[&n.name]);
                self.p.opened.push(Opened {
                    fixity: (fixities.iter().find(|(name, _)| *name == n.name)).map(|it| it.1),
                    // (deeper than any block, so that a walk which breaks off drops it)
                    depth: usize::MAX,
                    ..self.brought(n, (Head::Where(value), Vec::new()), (None, None))
                });
            }
        }
        // (the block's fixity lines are in force in the body too)
        for (tok, fixity) in c.where_.iter().flat_map(|w| &w.fixities) {
            if let Some(&no) = self.by_tok.get(tok) {
                self.fixities.push((no, *fixity));
            }
        }
        self.tm(ast, c.body, Want::Any, true);
        self.leave(without_the_block);
        // (the block's other `open` lines are left out: each use of what they bring is a projection in the tree)
        let functions = || {
            (c.where_.iter().enumerate())
                .filter(|(_, w)| !matches!(w.kind, ScopedKind::Open { .. }))
        };
        if functions().next().is_some() {
            self.rw(Rw::Where);
            self.block(|pen| {
                for (k, w) in functions() {
                    if let Some((_, term, names, fixities)) = of_a_term(k) {
                        for (name, fixity) in fixities {
                            pen.line(DeclSort::Fixity);
                            pen.fixity_line(pen.by_tok[name], *fixity, pen.rows.tk.span(*name));
                        }
                        pen.open_line(&w.ast, term, names, None);
                        continue;
                    }
                    for tok in w.declared_names() {
                        pen.enter(None, pen.by_tok[&tok]);
                    }
                    pen.group(w, w.levels.len(), Standing::Helper);
                }
            });
        }
        self.p.opened.truncate(opened);
        self.of_opened.truncate(opened);
        self.leave(in_view);
    }

    // ---- the names that `open` lines bring

    /// `t` as a variable or a definition with at most `most` projections: the head, and the labels in order.
    fn projected_from(&self, ast: &Ast, mut t: TmRef, most: usize) -> Option<(Head, Vec<String>)> {
        let mut labels = Vec::new();
        loop {
            match ast.get(t) {
                Tm::Proj(of, label) if labels.len() < most => {
                    labels.push(self.label_text(*label).to_string());
                    t = *of;
                }
                Tm::Head(head @ (Head::Local(_) | Head::Global(..) | Head::Where(_))) => {
                    labels.reverse();
                    return Some((head.clone(), labels));
                }
                _ => return None,
            }
        }
    }

    /// The name `n` for a field of a value, and the field's row, if it is known.
    fn brought(
        &self,
        n: &OpenedName,
        (head, mut labels): (Head, Vec<String>),
        (row, fixity): (Option<GlobalId>, Option<Fixity>),
    ) -> Opened {
        labels.extend(n.under.iter().map(|f| self.label_text(*f).to_string()));
        Opened {
            head,
            labels,
            field: self.label_text(n.field).to_string(),
            stands: row.map_or(Stands::Label, |id| self.item(id)),
            name: self.label_text(n.name).into(),
            tok: n.name,
            fixity: fixity.or(row.and_then(self.rows.fixity_of_a_field)),
            depth: self.p.blocks.len(),
        }
    }

    /// `open t use f, g as h, k.{x}`, whose names are in force once the walk has ended well.
    fn open_line(
        &mut self,
        ast: &Ast,
        openee: TmRef,
        names: &[OpenedName],
        defines: Option<TokIx>,
    ) {
        self.line(DeclSort::Import);
        self.rw(Rw::Open);
        let first = self.words.len();
        self.tm(ast, openee, Want::Sequence, false);
        // (The parser refuses a hole's token there, and with it the whole text: `parse.rs`, `open_decl`. A front end may build one: it is a hole in a body.)
        if self.a_hole_since(first) {
            self.cannot_be_read_back(|| A_HOLE_IN_AN_OPEN.to_string());
        }
        self.rw(Rw::Use);
        // (from a value that the line defines, a use projects by that definition's id)
        let defined = defines.and_then(|d| self.minted.iter().find(|(t, _)| *t == d));
        let value = match defined {
            Some((_, g)) => Some((Head::global(*g), Vec::new())),
            None => self.projected_from(ast, openee, usize::MAX),
        };
        let one = |pen: &mut Self, &(nth, n): &(usize, &OpenedName)| {
            let name = pen.label_text(n.name);
            let found = pen.fields.get(nth).and_then(|field| field.row);
            let stands = found.map_or(Stands::Label, |id| pen.item(id));
            pen.label(n.field, false, stands.clone());
            // (in a `where` block its clause has declared the name)
            if let Some(&no) = pen.by_tok.get(&n.name) {
                if n.name != n.field || pen.bound[no as usize].primed {
                    pen.rw(Rw::As);
                    pen.binds(no, n.name);
                }
                return pen.enter(None, no);
            }
            // The name is respelled if no text could bring it here: the module has declared it, a line of this block or of one around it brings it, a
            // variable in scope has it (`scope/open.rs`, `open_line`). And if an earlier walk found it in the way of a later group's names, or the print has written it
            // above, where a reader would refuse it.
            let no = pen.new_bound(name.into(), false, false, Where::Nowhere);
            // (all but the definition that the line itself makes of its value)
            let clashes = |other: &u32| pen.bound[*other as usize].layer != Layer::Member;
            let primed = pen.p.respelled.contains(&Early::Opened(n.name))
                || pen.p.declared.contains(name)
                || pen.p.written_above(name)
                || pen
                    .by_name
                    .get(name)
                    .is_some_and(|alike| alike.iter().any(clashes));
            let b = &mut pen.bound[no as usize];
            (b.layer, b.primed) = (Layer::Block, primed);
            if n.name != n.field || primed {
                pen.rw(Rw::As);
                let at = pen.rows.tk.span(n.name);
                pen.name(TokKind::Name, Text::Of(no), Mark::Is(stands.clone()), at);
            }
            pen.enter(None, no);
            let own = pen.fields.get(nth).and_then(|field| field.fixity);
            let brought = (value.clone()).map(|value| pen.brought(n, value, (found, own)));
            pen.opened.extend(brought.map(|opened| (opened, no)));
        };
        self.list_of_an_open(names, one);
    }

    /// `a, f.{b}, …`, each name written by `one`, which is given its number too.
    fn list_of_an_open(
        &mut self,
        names: &[OpenedName],
        one: impl Fn(&mut Self, &(usize, &OpenedName)) + Copy,
    ) {
        // (a name of the list itself, or the names that follow one another in one group, under the whole path of that group)
        let names: Vec<_> = names.iter().enumerate().collect();
        let in_one_group = |a: &(usize, &OpenedName), b: &(usize, &OpenedName)| {
            !a.1.under.is_empty() && a.1.under == b.1.under
        };
        let entries: Vec<_> = names.chunk_by(in_one_group).collect();
        self.list_behind_use(&entries, |pen, entry| {
            let under = &entry[0].1.under;
            if under.is_empty() {
                return one(pen, &entry[0]);
            }
            let mut inner_groups = Vec::new();
            for field in under.iter() {
                inner_groups.push(pen.words.len());
                pen.label(*field, false, Stands::Label);
                pen.word(TokKind::Dot, Text::Fixed("."));
                pen.opens(TokKind::LBrace, Some(Sep::Comma), false);
                pen.ann.last_mut().expect("just pushed").glued = true;
            }
            pen.items(entry, one);
            // (each group but the outermost is the one item of the group around it)
            for first in inner_groups.into_iter().skip(1).rev() {
                pen.closes();
                pen.ann[first].item_start = true;
                let last = pen.ann.last_mut().expect("just pushed");
                (last.item_end, last.last_item) = (true, true);
            }
            pen.closes();
        });
    }

    /// Whether the tree has the field `field` by a name that stands for the projection, and not as a projection that antt's own text wrote as one.
    fn by_a_name(&self, field: TokIx) -> bool {
        self.rows.tk.tokens().kind(field) != TokKind::ProjName
    }

    /// Which of the `open` lines' names in force is for the field `field` of the value `of`, the latest such line first.
    fn opened_at(&self, ast: &Ast, of: TmRef, field: TokIx) -> Option<usize> {
        let most = self.p.opened.iter().map(|o| o.labels.len()).max()?;
        if !self.by_a_name(field) {
            return None;
        }
        let (head, labels) = self.projected_from(ast, of, most)?;
        let field = self.label_text(field);
        (self.p.opened.iter())
            .rposition(|o| o.head == head && o.labels == labels && o.field == field)
    }

    /// [`Pen::opened_at`], as what the line brought.
    fn opened_as(&self, ast: &Ast, of: TmRef, field: TokIx) -> Option<&Opened> {
        Some(&self.p.opened[self.opened_at(ast, of, field)?])
    }

    // ---- binders and patterns

    /// `(x y : A) {z : B} [ φ ]`: each binder comes into force after its type. In a function type an unnamed domain is written `A →`, and an
    /// arrow follows the last bracket before one, and the last of all. Elsewhere an unnamed binder is written `(_ : A)`.
    fn telescope(&mut self, ast: &Ast, binders: &[Binder], of: Telescope) {
        let of_a_pi = of == Telescope::Pi;
        let around = std::mem::replace(&mut self.list_from, self.scope.len());
        let (mut k, mut waits) = (0, false);
        while k < binders.len() {
            let b = &binders[k];
            // (the binders after it that share its type)
            let run = 1 + binders[k + 1..].iter().take_while(|b| b.repeats).count();
            let bare = of_a_pi && b.name.is_none() && b.kind != BinderKind::Cof;
            if bare && waits {
                self.arrow();
            }
            match (b.name, b.kind) {
                (None, BinderKind::Cof) => self.tm(ast, b.ty, Want::Atom, false),
                (None, _) if bare => {
                    self.ty(ast, b.ty, Want::Sequence, false);
                    self.arrow();
                }
                (_, kind) => {
                    let implicit = kind.is_implicit();
                    let bracket = match implicit {
                        true => opener(kind == BinderKind::Instance),
                        false => TokKind::LParen,
                    };
                    self.opens(bracket, None, false);
                    let names = binders[k..k + run].iter().filter_map(|b| b.name);
                    let mut bound = Vec::new();
                    for name in names {
                        bound.extend(self.binder(name, implicit));
                    }
                    if of == Telescope::Parameters {
                        bound.iter().for_each(|(_, no)| self.joins_the_blocks(*no));
                    }
                    if b.name.is_none() {
                        self.rw(Rw::Underscore);
                    }
                    self.rw(Rw::Colon);
                    self.ty(ast, b.ty, Want::Any, true);
                    self.closes();
                    self.enter_all(bound);
                }
            }
            waits = !bare;
            k += run;
        }
        if of_a_pi && waits {
            self.arrow();
        }
        self.list_from = around;
    }

    fn arrow(&mut self) {
        self.rw(Rw::Arrow);
    }

    /// [`Pen::binder`] for a variable of a pattern, where a text reads a constructor's name, or a name that the group declares, as
    /// that and binds nothing.
    fn pattern_binder(&mut self, tok: TokIx) -> Option<(BinderId, u32)> {
        let (id, no) = self.binder(tok, false)?;
        let base = &self.bound[no as usize].base;
        let declared = |alike: &Vec<u32>| {
            alike
                .iter()
                .any(|b| self.bound[*b as usize].declared.is_some())
        };
        let read_otherwise =
            self.p.constructors.contains(&**base) || self.by_name.get(base).is_some_and(declared);
        self.bound[no as usize].primed |= read_otherwise && !self.bound[no as usize].fixed;
        Some((id, no))
    }

    fn tuple_pats(&mut self, ps: &[TuplePat], binds: &mut Vec<(BinderId, u32)>) {
        if self.gives_out() {
            return;
        }
        self.opens(TokKind::LParen, Some(Sep::Comma), false);
        self.items(ps, |pen, p| pen.tuple_pat(p, binds));
        self.closes();
        self.comes_up();
    }

    /// One part of a tuple pattern or of a record's.
    fn tuple_pat(&mut self, p: &TuplePat, binds: &mut Vec<(BinderId, u32)>) {
        match p {
            TuplePat::Name(t) | TuplePat::Anon(t) => binds.extend(self.pattern_binder(*t)),
            TuplePat::Tuple(ps) => self.tuple_pats(ps, binds),
            TuplePat::Record(labels, ps) => self.record_pat(labels, ps, binds),
        }
    }

    /// `record { x = p; y = q }`
    fn record_pat(&mut self, labels: &Labels, ps: &[TuplePat], binds: &mut Vec<(BinderId, u32)>) {
        if self.gives_out() {
            return;
        }
        self.labeled_parts(labels, ps, |pen, p| pen.tuple_pat(p, binds));
        self.comes_up();
    }

    /// [`Self::record_pat`], each part written by `part`.
    fn labeled_parts<P>(&mut self, labels: &Labels, ps: &[P], mut part: impl FnMut(&mut Self, &P)) {
        self.rw(Rw::Record);
        self.opens(TokKind::LBrace, Some(Sep::Semi), true);
        let rest = labels.rest.then_some(None);
        let fields: Vec<_> = labels.iter().zip(ps).map(Some).chain(rest).collect();
        self.items(&fields, |pen, field| {
            let Some((label, p)) = field else {
                return pen.rw(Rw::Rest);
            };
            pen.label(**label, false, Stands::Label);
            pen.rw(Rw::Eq);
            part(pen, p);
        });
        self.closes();
    }

    /// `((p , q) : A)` or `(record { x = p } : A)`. The type stands under none of the pattern's names: they come into force when the caller enters `binds`.
    fn annotated_pat(
        &mut self,
        ast: &Ast,
        labels: Option<&Labels>,
        parts: &[TuplePat],
        ty: TmRef,
        binds: &mut Vec<(BinderId, u32)>,
    ) {
        self.opens(TokKind::LParen, None, false);
        match labels {
            None => self.tuple_pats(parts, binds),
            Some(labels) => self.record_pat(labels, parts, binds),
        }
        self.rw(Rw::Colon);
        self.tm(ast, ty, Want::Any, true);
        self.closes();
    }

    fn pat_head(&mut self, con: &PatHead, from: Span) {
        self.heads_a_term = true;
        match con {
            PatHead::Con(candidates) => self.constructor(candidates, from),
            PatHead::Sibling(tok) => self.member(*tok, from),
            PatHead::Def(g) | PatHead::As(g, _) => self.global(*g, from),
            PatHead::Rest => {}
        }
    }

    /// The patterns of a clause or of a case, whose variables then come into force.
    fn patterns(&mut self, pats: &[ArgPat]) {
        let mut binds = Vec::new();
        pats.iter().for_each(|p| self.arg_pat(p, &mut binds));
        self.one_list(|pen| pen.enter_all(binds));
    }

    /// A pattern in an argument's place: `p`, `{x}` or `{x = p}`, the two last also in `⦃ ⦄`.
    fn arg_pat(&mut self, p: &ArgPat, binds: &mut Vec<(BinderId, u32)>) {
        match p {
            ArgPat::Explicit(p) => self.pat(p, true, binds),
            ArgPat::Named(field, p) => {
                self.opens(opener(field.instance), None, false);
                match p {
                    // (the pun: the field's name is the variable's; a text's `{_}` holds `Pat::Anon`)
                    Pat::Var(x) | Pat::Anon(x) if *x == field.tok => binds.extend(self.pun(*x)),
                    _ => {
                        self.label(field.tok, false, Stands::Label);
                        self.rw(Rw::Eq);
                        self.pat(p, false, binds);
                    }
                }
                self.closes();
            }
        }
    }

    /// A pattern; `atom`: where one item stands.
    fn pat(&mut self, p: &Pat, atom: bool, binds: &mut Vec<(BinderId, u32)>) {
        if self.gives_out() {
            return;
        }
        match p {
            Pat::Var(t) | Pat::Anon(t) => binds.extend(self.pattern_binder(*t)),
            Pat::Hyp(x, h) => {
                self.opens(TokKind::LParen, None, false);
                binds.extend(self.pattern_binder(*x));
                self.rw(Rw::Arrow);
                binds.extend(self.pattern_binder(*h));
                self.closes();
            }
            Pat::Tuple(ps) => {
                self.opens(TokKind::LParen, Some(Sep::Comma), false);
                self.items(ps, |pen, p| pen.pat(p, false, binds));
                self.closes();
            }
            Pat::Record(_, labels, ps) => {
                self.labeled_parts(labels, ps, |pen, p| pen.pat(p, false, binds));
            }
            Pat::Con { con, span, pats } => self.parenthesized(atom && !pats.is_empty(), |pen| {
                pen.pat_head(con, *span);
                pats.iter().for_each(|p| pen.arg_pat(p, binds));
            }),
        }
        self.comes_up();
    }

    // ---- levels, dimensions, cofibrations

    /// A level; `tight`: 0 where any level may stand, 1 to the left of `⊔`, 2 where an atom is wanted.
    fn level(&mut self, l: &Level, tight: u8, from: Span) {
        if self.gives_out() {
            return;
        }
        match l {
            Level::Num(n) => self.number((*n).into()),
            Level::Param(k) => {
                let no = self.levels.get(*k as usize).copied();
                let no = no.expect("a level parameter of the group, or of a block around it");
                self.name(TokKind::Name, Text::Of(no), Mark::Uses(no), from);
            }
            Level::Blank => self.rw(Rw::Underscore),
            Level::Plus(l, n) => self.parenthesized(tight > 1, |pen| {
                // (the lexer refuses a larger numeral in a level, and the whole text with it; the kernel's bound on levels lies far below)
                if *n > u64::from(u32::MAX) {
                    pen.cannot_be_read_back(|| A_LEVEL_PAST_THE_GRAMMAR.to_string());
                }
                pen.level(l, 2, from);
                pen.word(TokKind::Name, Text::Fixed("+"));
                pen.number(*n);
            }),
            Level::Max(a, b) => self.parenthesized(tight > 0, |pen| {
                pen.level(a, 1, from);
                pen.word(TokKind::Name, Text::Fixed("⊔"));
                pen.level(b, 0, from);
            }),
        }
        self.comes_up();
    }

    fn dim(&mut self, d: Dim, from: Span) {
        match d {
            Dim::Zero => self.number(0),
            Dim::One => self.number(1),
            Dim::Var(id) => self.variable_of_a_formula(id, from),
        }
    }

    /// A cofibration; `tight`: 0 where any may stand, 1 to the left of `∨` and beside `∧` on its right, 2 to the left of `∧`.
    fn cof(&mut self, c: &Cof, tight: u8, from: Span) {
        if self.gives_out() {
            return;
        }
        match c {
            Cof::Eq(r, s) => {
                self.dim(*r, from);
                self.rw(Rw::Eq);
                self.dim(*s, from);
            }
            Cof::Var(id) => self.variable_of_a_formula(*id, from),
            Cof::And(a, b) => self.parenthesized(tight > 1, |pen| {
                pen.cof(a, 2, from);
                pen.former_named("∧", from);
                pen.cof(b, 1, from);
            }),
            Cof::Or(a, b) => self.parenthesized(tight > 0, |pen| {
                pen.cof(a, 1, from);
                pen.former_named("∨", from);
                pen.cof(b, 0, from);
            }),
            Cof::Forall(i, body) => self.parenthesized(tight > 0, |pen| {
                pen.former_named("∀", from);
                let in_view = pen.scope.len();
                let bound = pen.binder(*i, false);
                pen.word(TokKind::Dot, Text::Fixed("."));
                pen.enter_all(bound);
                pen.cof(body, 0, from);
                pen.leave(in_view);
            }),
        }
        self.comes_up();
    }

    /// `[ φ ↦ e | … ]`
    fn faces(&mut self, ast: &Ast, faces: &[Face]) {
        self.opens(TokKind::Rw(Rw::LBrack), Some(Sep::Bar), true);
        self.items(faces, |pen, f| {
            pen.cof(&f.cof, 0, f.cof_span);
            pen.rw(Rw::MapsTo);
            pen.tm(ast, f.body, Want::Any, true);
        });
        self.closes();
    }

    /// `[ φ ↦ j. u | … ]`
    fn tubes(&mut self, ast: &Ast, tubes: &[Tube]) {
        self.opens(TokKind::Rw(Rw::LBrack), Some(Sep::Bar), true);
        self.items(tubes, |pen, t| {
            pen.cof(&t.cof, 0, t.cof_span);
            pen.rw(Rw::MapsTo);
            pen.under(t.dim, |pen| pen.tm(ast, t.body, Want::Any, true));
        });
        self.closes();
    }

    /// `i. e`: the binder `dim`, a dot, and what `inside` writes under it.
    fn under(&mut self, dim: TokIx, inside: impl FnOnce(&mut Self)) {
        let in_view = self.scope.len();
        let bound = self.binder(dim, false);
        self.word(TokKind::Dot, Text::Fixed("."));
        self.enter_all(bound);
        inside(self);
        self.leave(in_view);
    }

    /// `(i. A)`
    fn line_of_types(&mut self, ast: &Ast, dim: TokIx, line: TmRef) {
        self.opens(TokKind::LParen, None, false);
        self.under(dim, |pen| pen.tm(ast, line, Want::Any, true));
        self.closes();
    }

    // ---- operators

    /// If a text can write the application of `op` at the places `args` in operator form here: the operator's bare name, and what
    /// decides the parentheses. With `cleared`, a name in view that is spelled like the operator, or like a part of it, does not hide it.
    fn operator(
        &self,
        ast: &Ast,
        op: &Head,
        args: &[Option<TmRef>],
        cleared: bool,
    ) -> Option<(Arc<str>, Operator)> {
        let of_bound = |no: u32| {
            let fixity = self.fixities.iter().rev().find(|(b, _)| *b == no);
            let b = &self.bound[no as usize];
            (!b.primed).then(|| (Arc::clone(&b.base), fixity.map(|(_, f)| *f), Some(no)))
        };
        let free = |(name, fixity): &(Arc<str>, Option<Fixity>)| (Arc::clone(name), *fixity, None);
        // (by another name that means it alone, if it has one, where its name is one that constructors share, or has no form for this application)
        let alone = |one: GlobalId| {
            let known = self.p.operators.get(&one)?;
            let filled: Vec<bool> = args.iter().map(Option::is_some).collect();
            let serves = !self.p.shares_its_operator(one) && has_a_form_for(&known.0, &filled);
            let own = || self.p.operator_of_its_own(one, &filled);
            Some(match (!serves).then(own).flatten() {
                Some(own) => (own.into(), known.1, None),
                None => free(known),
            })
        };
        let (name, fixity, own) = match op {
            Head::Global(g, passes) if !passes.is_empty() => {
                let (name, fixity) = self.p.way(*g, passes)?;
                (!name.contains('.')).then(|| (name.into(), fixity, None))?
            }
            Head::Global(g, _) => alone(*g)?,
            Head::Con(candidates) => match candidates[..] {
                [] => return None,
                [one] => alone(one)?,
                // (Under the name that they share, which has one fixity: a header whose lines give it two is refused. One of them may go by a name of its own besides, which has
                // that fixity too: [`Noted::alone_in_sections`].)
                _ => {
                    let name = self.shared_name(candidates);
                    let (_, items) = self.p.brought.get(&name)?;
                    let first = in_order(self.rows.row, candidates)[0].1;
                    let fixity = self.p.operators.get(&first)?.1;
                    (candidates.iter().all(|c| items.contains(c)))
                        .then(|| (name.into(), fixity, None))?
                }
            },
            Head::Sibling(tok) | Head::Where(tok) => of_bound(*self.by_tok.get(tok)?)?,
            Head::Local(id) => of_bound(*self.by_id.get(id)?.last()?)?,
            Head::ProjOf { of, field } => {
                let k = self.opened_at(ast, *of, *field)?;
                let opened = &self.p.opened[k];
                (
                    Arc::clone(&opened.name),
                    opened.fixity,
                    Some(self.of_opened[k]),
                )
            }
            // (an item that is named by its module's path stands in no operator form)
            Head::Hole { .. }
            | Head::Placeholder
            | Head::Derived(_)
            | Head::Opened { .. }
            | Head::FromOutside(_) => return None,
        };
        let fits = in_force(&name, fixity) && atoms::holes(&name) == args.len();
        // (a nearer name is spelled like it, or one in view like a part of it)
        let hidden = !cleared
            && (self.found(&name) != own || parts_of(&name).any(|p| self.found(p).is_some()));
        (fits && !hidden).then(|| {
            let operator = Operator::named(&name, fixity.map(Fixity::for_the_printer));
            (name, operator)
        })
    }

    /// A part of an operator's name, or a section's token.
    fn part(&mut self, ast: &Ast, op: &Head, text: &str, from: Span) {
        let what = match op {
            Head::Global(g, _) => Mark::Is(self.item(*g)),
            Head::Con(candidates) => match candidates[..] {
                [one] => Mark::Is(self.item(one)),
                _ => Mark::Is(self.one_of(candidates)),
            },
            Head::Sibling(tok) | Head::Where(tok) => Mark::Uses(self.by_tok[tok]),
            Head::Local(id) => Mark::Uses(*self.by_id[id].last().expect("it is in force")),
            Head::ProjOf { of, field } => {
                let opened = self.opened_as(ast, *of, *field);
                Mark::Is(opened.map_or(Stands::Label, |o| o.stands.clone()))
            }
            _ => Mark::Is(Stands::Label),
        };
        self.next_kind = Some(antt_ide::TokenKind::OperatorPart);
        self.name(TokKind::Name, Text::Own(text.into()), what, from);
    }

    /// How an application of an operator is written: in operator form; as a section, by this token; prefix, if every place is filled; or not at all. `cleared`: as for
    /// [`Pen::operator`].
    fn op_shape(&self, ast: &Ast, t: TmRef, cleared: bool) -> OpShape {
        let Tm::OpApp { op, args, .. } = ast.get(t) else {
            unreachable!("asked of an operator's application");
        };
        let filled = args.iter().filter(|a| a.is_some()).count();
        match self.operator(ast, op, args, cleared) {
            // (In operator form the part `←` would be taken for something else: first in a bracket `(← a)` is a nested action, or is refused as ambiguous, and in a
            // statement of a `do` block `a ← b` is a bind. A section's token is one word, `←◌⇢`, and is read.)
            Some((name, _)) if filled == args.len() && parts_of(&name).any(|p| p == "←") => {
                OpShape::Prefix
            }
            Some(_) if filled == args.len() && self.p.prefix_alone => OpShape::Prefix,
            Some(_) if filled == args.len() && self.is_meant_whole(ast, t) => OpShape::Prefix,
            // (a part that is a name of the module or of its header too could be read as that name: spec §2.4, R1)
            Some((name, _)) if filled == args.len() && parts_of(&name).any(|p| self.p.names(p)) => {
                OpShape::Prefix
            }
            Some((name, o)) if filled == args.len() => OpShape::Infix(name, o),
            // (a section fills places at the two ends of the name alone, one at least, and leaves one open)
            Some((name, o)) if filled > 0 => {
                let (first, last) = (
                    o.leads && args[0].is_some(),
                    o.trails && args[args.len() - 1].is_some(),
                );
                match usize::from(first) + usize::from(last) == filled {
                    true => {
                        let filled = |end: bool| usize::from(end) * atoms::HOLE.len_utf8();
                        let token = &name[filled(first)..name.len() - filled(last)];
                        OpShape::Section(token.into(), o, first, last)
                    }
                    false => OpShape::Unwritten,
                }
            }
            _ if filled == args.len() => OpShape::Prefix,
            // (also where only places at the end are open: the name applied to the rest is another kernel term, equal by η alone)
            _ => OpShape::Unwritten,
        }
    }

    /// If `t` is a section, respells the nearer names that are spelled like its operator, a part of that or its token, those that can be ([`Pen::unhide`]), and notes the rest ([`Pen::stands_in_the_way`]): a
    /// section has no other form than the operator's. Where something stays in the way, the operator is noted, so that a line of the print's own brings it under another name
    /// ([`Noted::in_sections`]). To be called before [`Pen::rank`] is asked of `t`, whose answer this changes.
    fn makes_way_for_a_section(&mut self, ast: &Ast, mut t: TmRef) {
        while let Tm::Brought { by, .. } = ast.get(t) {
            t = *by;
        }
        if let Tm::OpApp { op, args, .. } = ast.get(t)
            && let OpShape::Section(token, ..) = self.op_shape(ast, t, true)
            && let Some((name, _)) = self.operator(ast, op, args, true)
        {
            let own = self.in_view(ast, op);
            let mut left = self.unhide(&name, own);
            // (a reader takes the section's token for a section only if nothing is spelled so)
            left.extend(self.unhide(&token, None));
            for part in parts_of(&name) {
                left.extend(self.unhide(part, None));
            }
            self.stands_in_the_way(&left, own);
            // (what no walk can respell stays in the way, and so does what the header brings or the module has declared under the token's spelling)
            let stays = left
                .iter()
                .any(|no| self.bound[*no as usize].early.is_none())
                || self.p.brought.contains_key(&*token);
            let applied: &[GlobalId] = match op {
                Head::Global(g, passes) if passes.is_empty() => std::slice::from_ref(g),
                Head::Con(candidates) => candidates,
                _ => &[],
            };
            if let (true, [g]) = (stays, applied) {
                self.p.noted.operators.insert(*g);
                self.p.noted.in_sections.insert(*g);
            }
        }
    }

    /// An application of an operator.
    fn op_app(&mut self, ast: &Ast, t: TmRef, ends: bool) {
        let Tm::OpApp { op, parts, args } = ast.get(t) else {
            unreachable!("asked of an operator's application");
        };
        let at = |k: usize| parts.get(k).copied().unwrap_or_else(|| ast.span(t));
        let applied: &[GlobalId] = match op {
            Head::Global(g, passes) if passes.is_empty() => std::slice::from_ref(g),
            Head::Con(candidates) => candidates,
            _ => &[],
        };
        for g in applied.iter().filter(|g| !self.p.operators.contains_key(g)) {
            self.p.noted.operators.insert(*g);
            if args.contains(&None) {
                self.p.noted.in_sections.insert(*g);
            }
        }
        if let ([g], true) = (applied, args.contains(&None)) {
            let filled = args.iter().map(Option::is_some).collect();
            self.p.noted.alone_in_sections.insert((*g, filled));
        }
        // (in operator form the name is not written, and a stated line may bring it for one of them alone)
        if applied.len() > 1 {
            self.shared_and_noted(applied);
        }
        let shape = self.op_shape(ast, t, false);
        // (its parts are written as they are: so a name in view keeps its spelling from here on)
        if let (OpShape::Infix(..) | OpShape::Section(..), Some(no)) =
            (&shape, self.in_view(ast, op))
        {
            self.bound[no as usize].fixed = true;
        }
        if let (OpShape::Section(..), Head::Con(all)) = (&shape, op)
            && self.is_meant_whole(ast, t)
        {
            self.is_bare_though_built_apart(all);
        }
        // (A λ over the open places is no section: antt elaborates the two differently. The walk goes on over what is filled, for what it notes. In the first walk the
        // operator may only lack the line that will bring it; and a header that fails there would cost the notes of every group under it.)
        if matches!(shape, OpShape::Unwritten) {
            match self.p.further {
                true => self.cannot_be_read_back(|| A_SECTION_THAT_IS_NOT_WRITTEN.to_string()),
                false => self.p.noted.a_section_waits = true,
            }
        }
        match shape {
            OpShape::Infix(name, o) => {
                self.operators.insert(Arc::clone(&name), o.fixity);
                let (mut hole, mut part) = (0, 0);
                for piece in atoms::pieces(&name) {
                    let Piece::Atom(atom) = piece else {
                        let side = match hole {
                            0 if o.leads => Side::First,
                            h if h + 1 == args.len() && o.trails => Side::Last,
                            _ => Side::Between,
                        };
                        let operand = args[hole].expect("every place is filled");
                        self.tm(
                            ast,
                            operand,
                            Want::Operand(o, side),
                            ends && side == Side::Last,
                        );
                        hole += 1;
                        continue;
                    };
                    self.part(ast, op, atom, at(part));
                    part += 1;
                }
            }
            OpShape::Section(token, o, first, last) => {
                if first {
                    let operand = args[0].expect("the shape says that the first place is filled");
                    self.tm(ast, operand, Want::Operand(o, Side::First), false);
                }
                self.part(ast, op, &token, at(0));
                if last {
                    let operand =
                        args[args.len() - 1].expect("the shape says that the last place is filled");
                    self.tm(ast, operand, Want::Operand(o, Side::Last), ends);
                }
            }
            OpShape::Prefix | OpShape::Unwritten => {
                self.head(ast, (op, self.is_meant_whole(ast, t)), at(0));
                // (as [`Pen::spine`] writes an application, which is what this is read back as: so the print of the print is the same text)
                let filled: Vec<TmRef> = args.iter().flatten().copied().collect();
                for (k, a) in filled.iter().enumerate() {
                    let last = ends && k + 1 == filled.len();
                    self.tm(ast, *a, Want::Argument, last);
                }
            }
        }
    }

    // ---- terms

    /// `t` is headed by a constructor of a block that stands open, and takes nothing from it.
    fn is_meant_whole(&self, ast: &Ast, t: TmRef) -> bool {
        let (Tm::Head(Head::Con(all))
        | Tm::OpApp {
            op: Head::Con(all), ..
        }) = ast.get(t)
        else {
            return false;
        };
        use crate::trees::lower::{MADE, is_apart_from_its_blocks};
        if !self.of_the_open_blocks(all) {
            return false;
        }
        let (mut kept, here) = (self.marks_of.borrow_mut(), std::ptr::from_ref(ast).addr());
        if kept.0 != here {
            *kept = (here, ast.marks(MADE));
        }
        is_apart_from_its_blocks((ast, &kept.1), t, self.rows.tk.tokens().minted)
    }

    /// A line above the group says that no whole path is written for them.
    fn is_bare_though_built_apart(&mut self, constructors: &[GlobalId]) {
        let said = format!(
            "`{}` was built apart from its `mod _` block, and stands here by its bare name, which has the block's parameters: at others this does not read back (no verdict changes).",
            crate::names::shown(&self.own_name(constructors[0]))
        );
        if !self.above.contains(&said) {
            self.above.push(said);
        }
        self.does_not_read_back = true;
    }

    /// One of them was declared in a block that stands open. There its bare name stands at the block's variables.
    fn of_the_open_blocks(&self, constructors: &[GlobalId]) -> bool {
        let open = |id: &ModuleId| self.p.blocks.iter().any(|it| it.id == *id);
        (constructors.iter()).any(|c| self.p.declared_in.get(c).is_some_and(open))
    }

    /// `whole`: [`Pen::is_meant_whole`].
    fn head(&mut self, ast: &Ast, (h, whole): (&Head, bool), from: Span) {
        self.heads_a_term = matches!(
            h,
            Head::Local(_)
                | Head::Global(..)
                | Head::FromOutside(_)
                | Head::Con(_)
                | Head::Sibling(_)
                | Head::Where(_)
        );
        match h {
            Head::Local(id) if self.actions.contains_key(id) => {
                self.heads_a_term = false;
                let (arrow, e) = self.actions[id];
                self.nested_action(ast, arrow, e);
            }
            Head::Local(id) => self.local(*id, from),
            Head::Global(g, passes) => match self.p.way(*g, passes) {
                Some((text, _)) => {
                    let text = text.to_string();
                    self.written(&text, Mark::Is(self.item(*g)), from);
                }
                None => self.global(*g, from),
            },
            Head::FromOutside(g) => self.meant_from_outside(*g, from),
            Head::Con(candidates) if whole => {
                let texts = (candidates.len() > 1).then(|| self.shared_texts(candidates));
                match (texts.into_iter().flatten().find(|it| it.1), &candidates[..]) {
                    (_, &[one]) => self.meant_from_outside(one, from),
                    (Some((text, _)), _) => {
                        self.written(&text, Mark::Is(self.one_of(candidates)), from)
                    }
                    _ => {
                        self.is_bare_though_built_apart(candidates);
                        self.constructor(candidates, from)
                    }
                }
            }
            Head::Con(candidates) => self.constructor(candidates, from),
            Head::Sibling(tok) | Head::Where(tok) => self.member(*tok, from),
            Head::Hole {
                contents: Some(e), ..
            } => {
                self.opens(TokKind::HoleOpen, None, true);
                self.tm(ast, *e, Want::Any, true);
                self.closes();
            }
            Head::Hole {
                name: Some(name), ..
            } => {
                // (antt's own token of a named hole holds the `?`)
                let name = self.rows.tk.text(*name).trim_start_matches('?');
                let text = format!("?{name}");
                self.word(TokKind::NamedHole, Text::Own(text.into()));
            }
            Head::Hole { .. } => self.word(TokKind::Hole, Text::Fixed("?")),
            // (the elaborator tells a blank as antt prints one, `?0`, from a `_` by the text at its place)
            Head::Placeholder if crate::token::is_a_printed_blank(self.host_text(from)) => {
                let text = Text::Own(self.host_text(from).into());
                self.word(TokKind::NamedHole, text);
            }
            Head::Placeholder => self.rw(Rw::Underscore),
            Head::Derived(it) => {
                let (sort, which) = (&it.sort, &it.which);
                let taken = |name: &str| (self.rows.has_constructor)(*sort, name);
                let member = which.written(|c| self.own_name(c), taken);
                let sort_as_written = match (it.from_outside, self.p.way(*sort, &it.passes)) {
                    (true, _) => self.whole_path_of(*sort),
                    (false, Some((text, _))) => text.to_string(),
                    (false, None) => self.spelling(*sort),
                };
                let name = format!("{sort_as_written}.{member}");
                self.written(&name, Mark::Is(self.item(*sort)), from);
            }
            Head::ProjOf { of, field } => match self.opened_at(ast, *of, *field) {
                Some(k) => {
                    let stands = self.p.opened[k].stands.clone();
                    self.heads_a_term = true;
                    self.uses_as(self.of_opened[k], from, Mark::Is(stands));
                }
                None => {
                    self.tm(ast, *of, Want::Projected, false);
                    self.label(*field, true, Stands::Label);
                }
            },
            Head::Opened { .. } => unreachable!("the session's check found none left"),
        }
    }

    /// What kind of text `t` is written as.
    fn rank(&self, ast: &Ast, mut t: TmRef) -> Rank {
        while let Tm::Brought { by, .. } = ast.get(t) {
            t = *by;
        }
        match ast.get(t) {
            Tm::Lam(..) | Tm::Let { .. } | Tm::Unfold(..) => Rank::Tail,
            Tm::Pi(..) | Tm::Ext(..) => Rank::Arrow,
            Tm::Times(_) => Rank::Times,
            Tm::OpApp { args, .. } => match self.op_shape(ast, t, false) {
                OpShape::Infix(_, o) => Rank::Operator(o),
                OpShape::Section(..) => Rank::Alone,
                OpShape::Prefix if args.iter().any(Option::is_some) => Rank::Spine,
                OpShape::Prefix => Rank::Atom,
                OpShape::Unwritten => Rank::Spine,
            },
            Tm::App(..) if self.statement(ast, t).is_some() => Rank::Tail,
            Tm::App(..) => Rank::Spine,
            Tm::Sub(..)
            | Tm::Type(_)
            | Tm::Coe { .. }
            | Tm::Hcom { .. }
            | Tm::Com { .. }
            | Tm::Elim { .. }
            | Tm::Back(_) => Rank::Items,
            Tm::Tactic { .. } | Tm::V(_) | Tm::Vin(_) | Tm::Vproj(_) | Tm::InS(_) | Tm::OutS(_) => {
                Rank::Alone
            }
            Tm::Brought { .. } => unreachable!("followed above"),
            Tm::Head(_)
            | Tm::Proj(..)
            | Tm::ProjN(..)
            | Tm::Refused(_)
            | Tm::Tuple(_)
            | Tm::RecordLit(_)
            | Tm::RecordUpdate(..)
            | Tm::RecTy(..)
            | Tm::I
            | Tm::F
            | Tm::Prf(_)
            | Tm::Dim(_)
            | Tm::Numeral(_)
            | Tm::Text(_)
            | Tm::Cof(_) => Rank::Atom,
            Tm::Sys(_) => Rank::Alone,
            Tm::PatVar(_) | Tm::PatAnon(_) | Tm::PatHyp(..) | Tm::PatTuple(_) | Tm::PatNest(_) => {
                unreachable!("no root of a finished group reaches a pattern's node")
            }
        }
    }

    /// [`Self::tm`] where a reader takes what stands for a type.
    fn ty(&mut self, ast: &Ast, t: TmRef, want: Want, ends: bool) {
        self.a_type = matches!(ast.get(t), Tm::RecTy(fields, _) if fields.is_empty());
        self.tm(ast, t, want, ends);
    }

    /// The term `t` where `want` says how much may stand bare. `ends`: nothing follows it inside the bracket, or on the line, that
    /// it stands in, so that it may reach as far right as it can.
    fn tm(&mut self, ast: &Ast, t: TmRef, want: Want, ends: bool) {
        if self.gives_out() {
            return;
        }
        self.makes_way_for_a_section(ast, t);
        let bare = match (want, self.rank(ast, t)) {
            (Want::Projected, _) => self.takes_the_dot(ast, t),
            (Want::Any, _) | (_, Rank::Atom) => true,
            // (what reaches as far right as it can may end a sequence)
            (Want::Atom | Want::Argument | Want::Operand(_, Side::Last), Rank::Tail) => ends,
            (_, Rank::Tail | Rank::Arrow | Rank::Alone) => false,
            (Want::Head, rank) => matches!(rank, Rank::Spine),
            // (a closed operator begins and ends with a part of its own, so among an application's arguments it is one operand)
            (Want::Argument, Rank::Operator(o)) if !o.leads && !o.trails => {
                self.p.spares_parentheses
            }
            (Want::Atom | Want::Argument, _) => false,
            (Want::Sequence, _) | (Want::Operand(..), Rank::Items | Rank::Spine) => true,
            // (A `×` in a `×` is a component that is itself a product. Under another operator, a component's name would be
            // bound to the end of the whole sequence.)
            (Want::Operand(..), Rank::Times) => false,
            (Want::Operand(over, side), Rank::Operator(o)) => over.takes_bare(side, o),
        };
        self.parenthesized(!bare, |pen| pen.form(ast, t, ends || !bare));
        self.comes_up();
    }

    /// Whether `t`, which is written next, stands bare before the dot of a projection. Of a definition its spelling decides ([`Pen::written`]). Behind a
    /// name that is being declared a reader takes no dot.
    fn takes_the_dot(&mut self, ast: &Ast, mut t: TmRef) -> bool {
        while let Tm::Brought { by, .. } = ast.get(t) {
            t = *by;
        }
        match ast.get(t) {
            Tm::Head(Head::Global(g, _)) => {
                self.before_a_dot = (self.rows.row)(*g).kind == GlobalKind::Def;
                self.before_a_dot
            }
            Tm::Head(h) => matches!(h, Head::Local(_) | Head::ProjOf { .. }),
            other => matches!(other, Tm::Proj(..) | Tm::ProjN(..) | Tm::Tuple(_)),
        }
    }

    /// What `t` was in its author's text, if that was a statement of a `do` block with statements after it; with the head that the block looked up, and under which name.
    /// A `do` block is sugar, and is gone from the tree (`scope/expr.rs`, `expr_do`): `b ← e` and the rest are `◌>>=◌ e (λ b. rest)`, with the head placed at the `←`; `e` and
    /// the rest are `◌>>◌ e rest`, with the head placed where its application to `e` stands, at the whole statement, and the rest after it.
    fn was_a_statement<'x>(
        &self,
        ast: &'x Ast,
        t: TmRef,
    ) -> Option<(Statement<'x>, &'x Head, &'static str)> {
        let Tm::App(f, Arg::Explicit(rest)) = ast.get(t) else {
            return None;
        };
        let Tm::App(h, Arg::Explicit(e)) = ast.get(*f) else {
            return None;
        };
        let (Tm::Head(head), at) = (ast.get(*h), ast.span(*h)) else {
            return None;
        };
        match (self.host_text(at), ast.get(*rest)) {
            ("←", Tm::Lam(binders, body)) => match &binders[..] {
                [b] => Some((
                    Statement::Bind(b, *h, *e, *body),
                    head,
                    crate::scope::DO_BIND,
                )),
                _ => None,
            },
            ("" | "←", _) => None,
            // (the rest stands after the statement: a host that gives all that it builds one place has built no block)
            _ if at == ast.span(*f) && at.end <= ast.span(*rest).start => {
                Some((Statement::Then(*e, *rest), head, crate::scope::DO_THEN))
            }
            _ => None,
        }
    }

    /// [`Pen::was_a_statement`], if a `do` block that stands here would look the same head up, so that `t` can be written as a statement again.
    fn statement<'x>(&self, ast: &'x Ast, t: TmRef) -> Option<(Statement<'x>, &'x Head)> {
        let (statement, head, name) = self.was_a_statement(ast, t)?;
        let found = match (self.found(name), head) {
            (Some(no), _) => self.in_view(ast, head) == Some(no),
            (None, Head::Global(g, passes)) => match self.p.way(*g, passes) {
                Some((text, _)) => text == name,
                None => {
                    (self.p.brought.get(name)).is_some_and(|(_, items)| items[..] == [*g])
                        && !self.p.applied.ways.iter().any(|it| it.2 == name)
                }
            },
            (None, _) => false,
        };
        found.then_some((statement, head))
    }

    /// `let T : Type 0 = record {} in T`: by itself `record {}` may be the type's value.
    #[inline(never)]
    fn the_type_with_no_field(&mut self, from: Span) {
        let named = self.new_bound("T".into(), false, true, Where::Nowhere);
        self.rw(Rw::Let);
        self.name(TokKind::Name, Text::Of(named), Mark::Binds(named), from);
        self.rw(Rw::Colon);
        self.rw(Rw::Type);
        self.number(0);
        self.rw(Rw::Eq);
        self.rw(Rw::Record);
        self.opens(TokKind::LBrace, Some(Sep::Semi), true);
        self.closes();
        self.rw(Rw::In);
        let in_view = self.scope.len();
        self.enter(None, named);
        self.uses(named, from);
        self.leave(in_view);
    }

    /// `let p : ty = val`, written. It gives what `p` binds, which is not in force yet.
    fn let_head(
        &mut self,
        ast: &Ast,
        pat: &LetPat,
        ty: Option<TmRef>,
        val: TmRef,
    ) -> Vec<(BinderId, u32)> {
        self.rw(Rw::Let);
        let mut bound = Vec::new();
        match pat {
            LetPat::Name(x) | LetPat::Arguments(x) => bound.extend(self.binder(*x, false)),
            LetPat::Instance(x) => {
                self.word(TokKind::Name, Text::Fixed("instance"));
                bound.extend(self.binder(*x, false));
            }
            LetPat::Tuple(ps) => self.tuple_pats(ps, &mut bound),
            LetPat::Record(labels, ps) => self.record_pat(labels, ps, &mut bound),
        }
        if let Some(ty) = ty {
            self.rw(Rw::Colon);
            self.tm(ast, ty, Want::Any, true);
        }
        self.rw(Rw::Eq);
        self.tm(ast, val, Want::Any, true);
        bound
    }

    /// What was a `do` block, of which `t` is the first statement ([`Pen::statement`]), as a `do` block. A `let` among the statements is written as a
    /// statement: `let p = e` and the rest are `let p = e in rest`.
    fn do_block(&mut self, ast: &Ast, mut t: TmRef) {
        self.rw(Rw::Do);
        // (A block looks the two names up where it stands: no binder of a statement of its own is found. So a statement whose head is such a binder is none of this
        // block's: it begins a block of its own, as the last statement of this one.)
        let outside = self.bound.len() as u32;
        self.block(|pen| {
            let mut row = true;
            'statement: loop {
                if std::mem::replace(&mut row, false) {
                    pen.row();
                }
                if let Tm::Let { pat, ty, val, body } = ast.get(t) {
                    let bound = pen.let_head(ast, pat, *ty, *val);
                    pen.one_list(|pen| pen.enter_all(bound));
                    (t, row) = (*body, true);
                    continue;
                }
                let from_outside =
                    |head: &Head| pen.in_view(ast, head).is_none_or(|no| no < outside);
                let Some((statement, head)) =
                    (pen.statement(ast, t)).filter(|(_, head)| from_outside(head))
                else {
                    return pen.tm(ast, t, Want::Any, true);
                };
                // (a nested action of the statement that comes: it is written where its variable is used, and makes no row)
                if let Statement::Bind(LamBinder::Name(x), arrow, e, rest) = statement
                    && pen.stands_for_an_action(*x)
                {
                    pen.actions.insert(pen.rows.tk.binder_id(*x), (arrow, e));
                    t = rest;
                    continue 'statement;
                }
                let what = pen.looked_up_by_a_block(ast, head);
                match statement {
                    Statement::Bind(binder, arrow, e, rest) => {
                        let mut bound = Vec::new();
                        match binder {
                            // (left of `←` a reader takes no constructor's name)
                            LamBinder::Name(x) => bound.extend(pen.pattern_binder(*x)),
                            LamBinder::Anon(x) => bound.extend(pen.binder(*x, false)),
                            LamBinder::Tuple(ps) => pen.tuple_pats(ps, &mut bound),
                            LamBinder::Record(labels, ps) => {
                                pen.record_pat(labels, ps, &mut bound);
                            }
                            LamBinder::Annotated { labels, parts, ty } => {
                                pen.annotated_pat(ast, labels.as_ref(), parts, *ty, &mut bound);
                            }
                            LamBinder::Typed { name, ty, .. } => {
                                pen.opens(TokKind::LParen, None, false);
                                bound.extend(pen.binder(*name, false));
                                pen.rw(Rw::Colon);
                                pen.tm(ast, *ty, Want::Any, true);
                                pen.closes();
                            }
                            LamBinder::Implicit { field, name } => {
                                pen.opens(opener(field.instance), None, false);
                                if field.tok != *name {
                                    pen.label(field.tok, false, Stands::Label);
                                    pen.rw(Rw::Eq);
                                }
                                bound.extend(match field.tok == *name {
                                    true => pen.binder(*name, true),
                                    false => pen.pattern_binder(*name),
                                });
                                pen.closes();
                            }
                        }
                        pen.next_kind = Some(antt_ide::TokenKind::OperatorPart);
                        pen.next_is = pen.whole(ast, arrow);
                        pen.name(TokKind::Name, Text::Fixed("←"), what, ast.span(arrow));
                        pen.tm(ast, e, Want::Any, true);
                        pen.one_list(|pen| pen.enter_all(bound));
                        (t, row) = (rest, true);
                    }
                    Statement::Then(e, rest) => {
                        pen.tm(ast, e, Want::Any, true);
                        (t, row) = (rest, true);
                    }
                }
            }
        });
    }

    /// What the `←` of a statement or of a nested action stands for: `head`, which the block looked up. (The block goes by the head's name, which is not
    /// written: so that name stays.)
    fn looked_up_by_a_block(&mut self, ast: &Ast, head: &Head) -> Mark {
        match self.in_view(ast, head) {
            Some(no) => {
                self.bound[no as usize].fixed = true;
                Mark::Uses(no)
            }
            None => match head {
                Head::Global(g, _) => Mark::Is(self.item(*g)),
                _ => unreachable!("a name in view, or an item"),
            },
        }
    }

    /// Whether the binder whose name is the token `x` is one that the scope checker made for a nested action (`scope/expr.rs`, `nested_action`).
    fn stands_for_an_action(&self, x: TokIx) -> bool {
        use crate::names::Origin;
        matches!(self.rows.tk.origin(x), Origin::Generated { by, .. } if crate::scope::nested_action_of(by).is_some())
    }

    /// `(← e)`, for the use of its variable.
    fn nested_action(&mut self, ast: &Ast, arrow: TmRef, e: TmRef) {
        let Tm::Head(head) = ast.get(arrow) else {
            unreachable!("a statement's head")
        };
        let what = self.looked_up_by_a_block(ast, head);
        self.opens(TokKind::LParen, None, false);
        self.next_kind = Some(antt_ide::TokenKind::OperatorPart);
        self.next_is = self.whole(ast, arrow);
        self.name(TokKind::Name, Text::Fixed("←"), what, ast.span(arrow));
        self.tm(ast, e, Want::Any, true);
        self.closes();
    }

    /// A chain of projections: what they are from, and the labels. A long one has brackets, before whose closers a line may be broken ([`antt_text::show::Chain`]).
    fn projections(&mut self, ast: &Ast, t: TmRef) {
        let (mut of, mut chain) = (t, Vec::new());
        loop {
            match ast.get(of) {
                // (written by the name that an `open` line in force brings)
                Tm::Proj(under, field) if self.opened_at(ast, *under, *field).is_some() => break,
                Tm::Proj(under, _) | Tm::ProjN(under, ..) => {
                    chain.push(of);
                    of = *under;
                }
                _ => break,
            }
        }
        let mut word = antt_text::show::Chain::default();
        let anew: Vec<bool> = (chain.iter().rev())
            .map(|projection| {
                let anew;
                (word, anew) = match ast.get(*projection) {
                    Tm::ProjN(_, k, _) => word.then(&k.to_string()),
                    Tm::Proj(_, field) => word.then(self.label_text(*field)),
                    _ => unreachable!("gathered above"),
                };
                anew
            })
            .collect();
        for _ in anew.iter().filter(|it| **it) {
            self.opens(TokKind::LParen, None, false);
        }
        self.tm(ast, of, Want::Projected, false);
        for (projection, anew) in chain.into_iter().rev().zip(anew) {
            if anew {
                self.closes();
            }
            match ast.get(projection) {
                Tm::Proj(_, field) => {
                    self.next_is = self.whole(ast, projection);
                    self.label(*field, true, Stands::Label);
                }
                Tm::ProjN(_, k, label) => {
                    let (kind, text) = (TokKind::ProjNum(*k), Text::Own(format!(".{k}").into()));
                    if let Some(tok) = label.0 {
                        self.next_is = self.whole(ast, projection);
                        self.next_kind = Some(antt_ide::TokenKind::Projection);
                        self.name(kind, text, Mark::Is(Stands::Label), self.rows.tk.span(tok));
                        let mark = self.marks.last_mut().expect("just pushed");
                        (mark.skip, mark.label) = (1, Some(tok));
                    } else {
                        self.word(kind, text);
                    }
                    self.ann.last_mut().expect("just pushed").glued = true;
                }
                _ => unreachable!("gathered above"),
            }
        }
    }

    /// An application: a head and the arguments after it.
    fn spine(&mut self, ast: &Ast, t: TmRef, ends: bool) {
        // (what was a statement of a `do` block, and cannot be written as one for want of the bare name: a line of the print's own may bring that)
        if let Some((_, Head::Global(g, passes), name)) = self.was_a_statement(ast, t)
            && self.own_name(*g) == name
            && passes.is_empty()
        {
            self.p.noted.looked_up.insert(*g);
        }
        let mut head = t;
        while let Tm::App(f, _) = ast.get(head) {
            head = *f;
        }
        self.tm(ast, head, Want::Head, false);
        self.arguments(ast, t, ends);
    }

    /// The arguments of the application `t`.
    fn arguments(&mut self, ast: &Ast, t: TmRef, ends: bool) {
        let (mut head, mut items) = (t, Vec::new());
        while let Tm::App(f, _) = ast.get(head) {
            items.push(head);
            head = *f;
        }
        while let Some(item) = items.pop() {
            let last = ends && items.is_empty();
            match ast.get(item) {
                Tm::App(_, Arg::Explicit(a)) => {
                    self.tm(ast, *a, Want::Argument, last);
                }
                Tm::App(_, Arg::Named(x, a)) => {
                    self.opens(opener(x.instance), None, false);
                    self.next_is = self.whole(ast, *a);
                    self.label(x.tok, false, Stands::Label);
                    self.rw(Rw::Eq);
                    self.tm(ast, *a, Want::Any, true);
                    self.closes();
                }
                Tm::App(_, Arg::Levels(levels)) => {
                    self.opens(TokKind::LBrace, Some(Sep::Comma), false);
                    // (written for a name alone, they are not what its type was recorded of)
                    let node = self.node;
                    self.node = node.filter(|_| ast.as_built(head) == head);
                    self.items(levels, |pen, l| pen.level(l, 0, ast.span(item)));
                    self.node = node;
                    self.closes();
                }
                _ => unreachable!("gathered above"),
            }
        }
    }

    /// A form's word and the atoms that follow it.
    fn keyword(&mut self, ast: &Ast, kw: Rw, atoms: &[TmRef]) {
        self.rw(kw);
        for a in atoms {
            self.tm(ast, *a, Want::Atom, false);
        }
    }

    /// A form that is written as a tactic's call, under the name `name` of `Prim`.
    fn former(&mut self, ast: &Ast, name: &str, atoms: &[TmRef], from: Span) {
        self.former_named(name, from);
        for a in atoms {
            self.tm(ast, *a, Want::Atom, false);
        }
    }

    fn former_named(&mut self, name: &str, from: Span) {
        self.global((self.rows.of_prim)(name), from);
    }

    /// The form that `t` is, with no parentheses around it.
    fn form(&mut self, ast: &Ast, t: TmRef, ends: bool) {
        let (from, in_view) = (ast.span(t), self.scope.len());
        let a_name = match ast.get(t) {
            Tm::Head(_) => true,
            // (written by the opened name)
            Tm::Proj(of, field) => self.opened_as(ast, *of, *field).is_some(),
            // (a call that is the tactic's name alone)
            Tm::Tactic {
                tactic,
                shape,
                options,
                ..
            } => {
                matches!((self.rows.row)(*tactic).kind, GlobalKind::Tactic(shapes, _) if shapes[*shape as usize].places.is_empty())
                    && options.is_empty()
            }
            _ => false,
        };
        let node_around =
            (self.node).replace((ast.tree(), ast.as_built(t), a_name && ast.as_built(t) == t));
        // (what it binds is no part of a list of binders that it stands in)
        let list_around = std::mem::replace(&mut self.list_from, usize::MAX);
        match ast.get(t) {
            Tm::Head(h) => {
                let whole = self.is_meant_whole(ast, t);
                self.head(ast, (h, whole), from)
            }
            Tm::Refused(_) => {
                let text = Text::Own(from.text(self.rows.tk.src()).into());
                self.name(TokKind::Name, text, Mark::Is(Stands::Written), from);
                if let Some(ann) = self.ann.last_mut() {
                    ann.as_it_stands = true;
                }
            }
            Tm::Proj(of, field) if self.opened_at(ast, *of, *field).is_some() => {
                let (of, field) = (*of, *field);
                self.head(ast, (&Head::ProjOf { of, field }, false), from);
            }
            Tm::Proj(..) | Tm::ProjN(..) => self.projections(ast, t),
            Tm::App(..) if self.statement(ast, t).is_some() => self.do_block(ast, t),
            Tm::App(..) => self.spine(ast, t, ends),
            Tm::OpApp { .. } => self.op_app(ast, t, ends),
            Tm::Lam(binders, body) => {
                let (binders, body) = ast.whole_lambda(binders, *body, false);
                self.rw(Rw::Lambda);
                self.lam_binders(ast, &binders);
                self.word(TokKind::Dot, Text::Fixed("."));
                self.tm(ast, body, Want::Any, true);
            }
            Tm::Pi(binders, cod) => {
                self.telescope(ast, binders, Telescope::Pi);
                // (bare, a restriction behind dimensions is read with them as an extension type)
                let want = match ast.get(*cod) {
                    Tm::Sub(..) => Want::Atom,
                    _ => Want::Any,
                };
                self.ty(ast, *cod, want, true);
            }
            Tm::Ext(dims, ty, faces) => {
                self.opens(TokKind::LParen, None, false);
                let bound: Vec<_> = dims.iter().filter_map(|d| self.binder(*d, false)).collect();
                self.rw(Rw::Colon);
                self.rw(Rw::I);
                self.closes();
                self.one_list(|pen| pen.enter_all(bound));
                self.rw(Rw::Arrow);
                self.tm(ast, *ty, Want::Head, false);
                self.faces(ast, faces);
            }
            Tm::Sub(ty, faces) => {
                self.tm(ast, *ty, Want::Head, false);
                self.faces(ast, faces);
            }
            Tm::Times(components) => {
                let mut k = 0;
                while k < components.len() {
                    let run = 1 + components[k + 1..].iter().take_while(|c| c.repeats).count();
                    // (the last component's name binds nothing, and no text writes one)
                    let named = match components[k].name {
                        Some(_) => run - usize::from(k + run == components.len()),
                        None => 0,
                    };
                    if named > 0 {
                        self.telescope(ast, &components[k..k + named], Telescope::Other);
                        self.rw(Rw::Times);
                    }
                    for j in k + named..k + run {
                        let last = j + 1 == components.len();
                        let side = if last { Side::Last } else { Side::First };
                        let want = Want::Operand(times(), side);
                        self.ty(ast, components[j].ty, want, ends && last);
                        if !last {
                            self.rw(Rw::Times);
                        }
                    }
                    k += run;
                }
            }
            Tm::Tuple(es) => {
                self.opens(TokKind::LParen, Some(Sep::Comma), false);
                self.items(es, |pen, e| pen.tm(ast, *e, Want::Any, true));
                self.closes();
            }
            Tm::RecordLit(fields) | Tm::RecordUpdate(_, fields) => {
                self.rw(Rw::Record);
                if let Tm::RecordUpdate(of, _) = ast.get(t) {
                    // (one token or one bracket group)
                    match ast.get(*of) {
                        Tm::Head(_) | Tm::Tuple(_) => self.tm(ast, *of, Want::Atom, false),
                        _ => self.parenthesized(true, |pen| pen.tm(ast, *of, Want::Any, true)),
                    }
                }
                self.opens(TokKind::LBrace, Some(Sep::Semi), true);
                self.items(fields, |pen, (f, e)| {
                    // (the elaborator records the label's type, and which field it names, by its token)
                    pen.next_is = Some(About::Name(*f));
                    pen.label(*f, false, Stands::Label);
                    pen.rw(Rw::Eq);
                    pen.tm(ast, *e, Want::Any, true);
                });
                self.closes();
            }
            Tm::RecTy(fields, _) if fields.is_empty() && !std::mem::take(&mut self.a_type) => {
                self.parenthesized(true, |pen| pen.the_type_with_no_field(from));
            }
            Tm::RecTy(fields, labels) => {
                self.rw(Rw::Record);
                self.opens(TokKind::LBrace, Some(Sep::Semi), true);
                let (around, mut k) = (self.list_from, 0);
                self.list_from = self.scope.len();
                self.items(fields, |pen, field| {
                    // (a label keeps its spelling, and it or the binder apart from it is in view in the types of the later fields)
                    let binder = field.name.expect("the session's check found it");
                    let label = pen.bound(labels[k], true);
                    pen.binds(label, labels[k]);
                    let apart = pen.bound_apart(labels[k], label, binder);
                    pen.rw(Rw::Colon);
                    pen.ty(ast, field.ty, Want::Any, true);
                    pen.enter(Some(pen.rows.tk.binder_id(binder)), apart.unwrap_or(label));
                    k += 1;
                });
                self.list_from = around;
                self.closes();
            }
            Tm::Let { pat, ty, val, body } => {
                let bound = self.let_head(ast, pat, *ty, *val);
                self.rw(Rw::In);
                self.one_list(|pen| pen.enter_all(bound));
                self.tm(ast, *body, Want::Any, true);
            }
            Tm::Unfold(unfolding, body) => {
                self.rw(Rw::Unfold);
                unfolding.iter().for_each(|(at, g)| self.unfolded(*g, *at));
                self.rw(Rw::In);
                self.tm(ast, *body, Want::Any, true);
            }
            Tm::Type(l) => {
                self.rw(Rw::Type);
                self.level(l, 2, from);
            }
            Tm::I => self.rw(Rw::I),
            Tm::F => self.rw(Rw::F),
            Tm::Prf(c) => {
                self.opens(TokKind::Rw(Rw::LBrack), None, true);
                self.cof(c, 0, from);
                self.closes();
            }
            Tm::Dim(d) => self.dim(*d, from),
            Tm::Numeral(digits) => {
                let kind = digits.parse().map_or(TokKind::BigNumeral, TokKind::Numeral);
                self.word(kind, Text::Own((**digits).into()));
            }
            Tm::Text(quoted) => self.word(TokKind::Text, Text::Own((**quoted).into())),
            Tm::Cof(c) => {
                self.opens(TokKind::LParen, None, false);
                self.cof(c, 0, from);
                self.closes();
            }
            Tm::Sys(faces) => self.faces(ast, faces),
            Tm::Coe {
                kind,
                r,
                s,
                dim,
                line,
                body,
            } => {
                self.keyword(ast, kind.keyword(), &[*r, *s]);
                self.line_of_types(ast, *dim, *line);
                self.tm(ast, *body, Want::Atom, ends);
            }
            Tm::Hcom { r, s, cap, tubes } => {
                self.keyword(ast, Rw::Hcom, &[*r, *s, *cap]);
                self.tubes(ast, tubes);
            }
            Tm::Com {
                r,
                s,
                dim,
                line,
                cap,
                tubes,
            } => {
                self.keyword(ast, Rw::Com, &[*r, *s]);
                self.line_of_types(ast, *dim, *line);
                self.tm(ast, *cap, Want::Atom, false);
                self.tubes(ast, tubes);
            }
            Tm::V(parts) => self.former(ast, "V", parts, from),
            Tm::Vin(parts) => self.former(ast, "vin", parts, from),
            Tm::Vproj(parts) => self.former(ast, "vproj", parts, from),
            Tm::InS(e) => self.former(ast, "in_s", &[*e], from),
            Tm::OutS(e) => self.former(ast, "out_s", &[*e], from),
            Tm::Tactic {
                tactic,
                shape,
                name_at,
                args,
                options,
                own: _,
            } => {
                self.global(*tactic, *name_at);
                let GlobalKind::Tactic(shapes, declared) = (self.rows.row)(*tactic).kind else {
                    unreachable!("the session's check found a tactic's row");
                };
                let mut args = args.iter();
                for (k, place) in shapes[*shape as usize].places.iter().enumerate() {
                    match place {
                        crate::tactic::Place::Word(w) => self.word(TokKind::Name, Text::Fixed(w)),
                        crate::tactic::Place::Term | crate::tactic::Place::List => {
                            let a = args.next().expect("one for each place that is no word");
                            for other in shapes {
                                if let Some(crate::tactic::Place::Word(w)) = other.places.get(k) {
                                    self.at_a_words_place.insert((self.words.len(), w));
                                }
                            }
                            self.tm(ast, *a, Want::Atom, false);
                        }
                    }
                }
                for (which, n) in options {
                    self.word(
                        TokKind::Name,
                        Text::Fixed(declared.options[*which as usize].word),
                    );
                    self.number(*n);
                }
            }
            Tm::Back(e) => {
                self.word(TokKind::Name, Text::Fixed(crate::tactic::BACK_MARK));
                self.tm(ast, *e, Want::Sequence, false);
            }
            Tm::Brought { by, .. } => self.tm(ast, *by, Want::Any, ends),
            Tm::Elim {
                scrut,
                motives,
                cases,
            } => {
                self.rw(Rw::Elim);
                if let Some(scrut) = scrut {
                    self.tm(ast, *scrut, Want::Atom, false);
                }
                if !motives.is_empty() {
                    self.rw(Rw::As);
                    (motives.iter()).for_each(|m| self.tm(ast, *m, Want::Atom, false));
                }
                self.opens(TokKind::Rw(Rw::LBrack), Some(Sep::Bar), true);
                self.items(cases, |pen, c| {
                    let in_view = pen.scope.len();
                    pen.pat_head(&c.con, c.con_span);
                    pen.patterns(&c.pats);
                    pen.rw(Rw::MapsTo);
                    pen.tm(ast, c.body, Want::Any, true);
                    pen.leave(in_view);
                });
                self.closes();
            }
            Tm::PatVar(_) | Tm::PatAnon(_) | Tm::PatHyp(..) | Tm::PatTuple(_) | Tm::PatNest(_) => {
                unreachable!("no root of a finished group reaches a pattern's node")
            }
        }
        self.leave(in_view);
        self.list_from = list_around;
        self.node = node_around;
    }

    /// The binders of a λ, which come into force one after another.
    fn lam_binders(&mut self, ast: &Ast, binders: &[LamBinder]) {
        let around = std::mem::replace(&mut self.list_from, self.scope.len());
        let mut k = 0;
        while k < binders.len() {
            let mut bound = Vec::new();
            match &binders[k] {
                LamBinder::Name(x) | LamBinder::Anon(x) => bound.extend(self.binder(*x, false)),
                LamBinder::Implicit { field, name } => {
                    self.opens(opener(field.instance), None, false);
                    match field.tok == *name {
                        true => bound.extend(self.pun(*name)),
                        false => {
                            self.label(field.tok, false, Stands::Label);
                            self.rw(Rw::Eq);
                            bound.extend(self.pattern_binder(*name));
                        }
                    }
                    self.closes();
                }
                LamBinder::Typed { name, ty, .. } => {
                    self.opens(TokKind::LParen, None, false);
                    bound.extend(self.binder(*name, false));
                    // (the binders after it that share its type)
                    while let Some(LamBinder::Typed {
                        name,
                        repeats: true,
                        ..
                    }) = binders.get(k + 1)
                    {
                        bound.extend(self.binder(*name, false));
                        k += 1;
                    }
                    self.rw(Rw::Colon);
                    self.tm(ast, *ty, Want::Any, true);
                    self.closes();
                }
                LamBinder::Tuple(ps) => self.tuple_pats(ps, &mut bound),
                LamBinder::Record(labels, ps) => self.record_pat(labels, ps, &mut bound),
                LamBinder::Annotated { labels, parts, ty } => {
                    self.annotated_pat(ast, labels.as_ref(), parts, *ty, &mut bound);
                }
            }
            self.enter_all(bound);
            k += 1;
        }
        self.list_from = around;
    }

    // ---- the end of a walk

    /// How each of `bound` is spelled: by its name or hint; or, if it is to be respelled, as `x'`, `x''`, `x'3` and so on ([`giving_way`]), the first that
    /// is nobody's in the group or the module, no part of an operator's name there, and not struck. So is each part of a respelled operator's name that the old name did not have.
    fn spellings(&mut self) -> Vec<Arc<str>> {
        for b in &self.bound {
            self.spelled.insert(b.base.to_string());
            self.spelled.extend(parts_of(&b.base).map(str::to_string));
        }
        let mut tried: TextMap<Arc<str>, u32> = TextMap::default();
        let mut spellings = Vec::with_capacity(self.bound.len());
        let taken = |pen: &Pen<'_>, name: &str| {
            pen.spelled.contains(name)
                || pen.p.taken.contains(name)
                || pen.p.parts.contains(name)
                || pen.p.met.contains(name)
                || pen.p.declared_by_some_group.contains(name)
                || pen.p.struck.contains(name)
        };
        for b in &self.bound {
            let mut name = b.base.to_string();
            let kept = |part: &str| parts_of(&b.base).any(|old| old == part);
            while b.primed
                && (taken(self, &name)
                    || parts_of(&name).any(|part| !kept(part) && taken(self, part)))
            {
                let k = tried.entry(Arc::clone(&b.base)).or_default();
                *k += 1;
                name = giving_way(&b.base, *k as usize);
            }
            self.spelled.extend(parts_of(&name).map(str::to_string));
            self.spelled.insert(name.clone());
            spellings.push(name.into());
        }
        spellings
    }

    /// Lays out what the walk made, adds it to the print, and takes the names that it declared into the module's. If it cannot be printed, nothing is written, and why comes
    /// back, for the line that stands for it.
    fn finish(mut self) -> Result<Settled, String> {
        // (what a further walk goes by is noted of a group that is left out too)
        (self.p.noted.written).extend(self.spelled.sorted().cloned());
        // (what an earlier group's walk wrote is here under the spelling that it got there)
        for b in self.bound.iter().filter(|b| b.early.is_none() || b.label) {
            self.p.noted.written.insert(b.base.to_string());
            (self.p.noted.written).extend(parts_of(&b.base).map(str::to_string));
        }
        let spellings = self.spellings();
        if let Some(of_the_group) = self.p.spelled_by_group.last_mut() {
            of_the_group.extend(self.spelled.sorted().cloned());
        }
        for name in (self.bound.iter().map(|b| &b.base)).chain(&spellings) {
            self.p.noted.own.insert(name.to_string());
            (self.p.noted.own).extend(parts_of(name).map(str::to_string));
        }
        if let Some(why) = self.gave_out.map(str::to_string).or(self.unreadable.take()) {
            return Err(why);
        }
        let Some((first, last)) = self.ends else {
            return Ok(Vec::new());
        };
        self.push(TokKind::VClose, Text::Fixed(""));
        self.push(TokKind::Eof, Text::Fixed(""));
        // the words as a text, one space apart, and as that text's tokens
        let (mut src, mut toks) = (String::new(), Tokens::default());
        for (k, w) in self.words.iter().enumerate() {
            let start = src.len();
            match &w.text {
                Text::Fixed(text) => src += text,
                Text::Own(text) => src += text,
                Text::Of(no) => src += &crate::names::written(&spellings[*no as usize]),
            }
            if self.at_a_words_place.contains(&(k, &src[start..])) {
                src.insert(start, ESCAPE_OPEN);
                src.push(ESCAPE_CLOSE);
            }
            toks.toks.push(Token {
                kind: w.kind,
                span: Span::new(start, src.len()),
                line: 0,
                col: 0,
                leading: (0, 0),
                trailing: (0, 0),
            });
            src.push(' ');
        }
        let indent = self.p.margin();
        let ann = Ann {
            toks: std::mem::take(&mut self.ann),
            operators: (std::mem::take(&mut self.operators).into_iter())
                .map(|(name, fixity)| (name.to_string(), fixity))
                .collect(),
        };
        let Ok((text, at)) = crate::fmt::laid_out(&src, &toks, &ann, indent, self.rows.stack)
        else {
            return Err(TOO_DEEP.to_string());
        };
        // (the kernel's item for a record holds its parameters' names, so one that is respelled makes another item, which no reader of the text sees)
        if let Some((name, own)) = self.record.take() {
            let of_blocks = (self.p.blocks.iter()).flat_map(|b| b.respelled.iter().cloned());
            let as_built = |no: &u32| Arc::clone(&self.bound[*no as usize].base);
            let own = (own.iter())
                .map(|no| (as_built(no), Arc::clone(&spellings[*no as usize])))
                .filter(|(built, written)| built != written);
            let respelled: Vec<_> = of_blocks.chain(own).collect();
            if !respelled.is_empty() {
                (self.above).push(another_record(&spellings[name as usize], &respelled));
                self.does_not_read_back = true;
            }
        }
        // (where no blank line stands between what came last and the group, none stands above the group's `--` lines: `antt fmt` keeps none there)
        if (self.p.last).is_some_and(|before| crate::fmt::together(before, first)) {
            self.p.last = None;
        }
        for said in std::mem::take(&mut self.above) {
            self.p.says(&said);
            // (no blank line stands between such a line and the next, or the group)
            self.p.last = None;
        }
        self.p.out.incomplete |= self.does_not_read_back;
        if self
            .p
            .last
            .is_some_and(|before| !crate::fmt::together(before, first))
        {
            self.p.out.text.push('\n');
        }
        self.p.last = Some(last);
        let base = self.p.out.text.len() as u32;
        self.p.out.text += &text;
        // the places, by where they begin, the wider first
        let range = |m: &Marked| {
            let (word, start) = (toks.toks[m.word as usize].span, base + at[m.word as usize]);
            start + m.skip..start + (word.end - word.start)
        };
        let mut order: Vec<usize> = (0..self.marks.len()).collect();
        order.sort_by_key(|k| {
            let at = range(&self.marks[*k]);
            (at.start, std::cmp::Reverse(at.end))
        });
        let first_id = self.p.out.places.len();
        let mut id_of = vec![PlaceId(0); self.marks.len()];
        for (k, mark) in order.iter().enumerate() {
            id_of[*mark] = PlaceId((first_id + k) as u32);
        }
        let place_of = |b: &Bound| match b.at {
            Where::Nowhere => None,
            Where::Mark(mark) => Some(id_of[mark as usize]),
            Where::Place(at) => Some(at),
        };
        for mark in order {
            let m = &self.marks[mark];
            let stands = match &m.what {
                Mark::Is(stands) => stands.clone(),
                Mark::Binds(no) => match self.bound[*no as usize].declared {
                    Some(id) => Stands::Declared(id.map(|id| name_in_a_place(self.rows.row, id))),
                    None => Stands::Bound,
                },
                // (what is bound nowhere in the print: no use of such a thing is written)
                Mark::Uses(no) => {
                    place_of(&self.bound[*no as usize]).map_or(Stands::Label, Stands::Local)
                }
            };
            self.p.out.places.push(Place {
                at: range(m),
                from: m.from,
                stands,
                // (the other colors hang on the session's tables: [`Items::lay_over`])
                kind: m.kind,
                field: None,
                declared_at: None,
                about: m.about,
                label: m.label,
            });
        }
        let settled: Settled = (self.bound.iter().zip(&spellings))
            .map(|(b, name)| (Arc::clone(name), place_of(b)))
            .collect();
        for (no, b) in self.bound.iter().enumerate() {
            let (true, Some(Some(id))) = (b.joins, b.declared) else {
                continue;
            };
            let name = &spellings[no];
            match b.generated {
                true => {
                    self.p.taken.insert(name.to_string());
                    self.p.parts.extend(parts_of(name).map(str::to_string));
                    self.p.renamed.insert(id, Arc::clone(name));
                    (self.p.brought).insert(name.to_string(), (Source::Module, vec![id]));
                }
                false => {
                    let fixity = self.fixities.iter().find(|(f, _)| *f as usize == no);
                    let kind = (self.rows.row)(id).kind;
                    (self.p).brings(Source::Module, name, id, kind, fixity.map(|(_, f)| *f));
                }
            }
            self.p.matches(name, (self.rows.row)(id).pattern);
            self.p.declared.insert(name.to_string());
        }
        for (mut opened, no) in std::mem::take(&mut self.opened) {
            opened.name = Arc::clone(&spellings[no as usize]);
            self.p.taken.insert(opened.name.to_string());
            self.p.noted.own.insert(opened.name.to_string());
            (self.p.noted.own).extend(parts_of(&opened.name).map(str::to_string));
            // (its parts are counted while it is in view, [`Pen::new`]: they leave with its block)
            self.p.opened.push(opened);
        }
        Ok(settled)
    }
}

// ------------------------------------------------------------------------------- the print's own lines

/// An item of another module that a print is to have a name for, with the best path by which a `use` line of the module can come to it.
pub(crate) struct Wanted {
    pub item: GlobalId,
    /// its whole name
    pub whole: Arc<str>,
    /// how a place names it ([`name_in_a_place`])
    pub place: Arc<str>,
    pub kind: GlobalKind,
    /// the module that the path begins with, by its whole name
    pub module: Arc<str>,
    /// the rest of the path: a row of that module's table, or what stands behind one
    pub rest: String,
    /// the path comes to the item's type, and the item stands behind that: it has no row of its own there
    pub behind_its_type: bool,
    /// the fixity that the row gives the item
    pub fixity: Option<Fixity>,
    /// the tree applies it as an operator, and the module's text cannot ([`Noted::operators`])
    pub applied: bool,
    /// … with a place left open ([`Noted::in_sections`])
    pub in_a_section: bool,
    /// the tree has a section of it by itself ([`Noted::alone_in_sections`]) that no name of its own in the module can write, and that a name of its row's shape can
    pub alone_in_a_section: bool,
    /// it was written by its whole name ([`Noted::whole`])
    pub named: bool,
    /// it is one of several constructors that the tree has under one name: that name ([`Noted::shared`])
    pub shared: Option<String>,
    /// an author's `do` block looked it up under its own name ([`Noted::looked_up`])
    pub looked_up: bool,
    /// it is marked `instance`: brought bare, it would be a candidate in the print and not in the module
    pub instance: bool,
}

/// Constructors that the tree has under one name, and the path to a row that denotes just these.
#[derive(Clone)]
pub(crate) struct Together {
    pub all: Vec<GlobalId>,
    /// the module that the path begins with, by its whole name
    pub module: Arc<str>,
    pub rest: String,
}

/// How items, and constructors that share a row, are written under the print's own lines.
pub(crate) type Texts = (Vec<(GlobalId, String)>, Vec<(Together, Option<String>)>);

/// A leaf of a `use` line, with what it brought.
type Leaf = (crate::session::entry::UseLine, Stands);

/// A `use` line that a print has and its module does not state.
#[derive(Clone)]
pub(crate) struct Line {
    pub leaf: crate::session::entry::UseLine,
    /// what its path stands for
    pub stands: Stands,
    /// what it brings bare, if that is an item: the name, the item, its kind and its fixity ([`Printing::brings`])
    pub brings: Option<(String, GlobalId, GlobalKind, Option<Fixity>)>,
}

impl Line {
    /// The name that it brings.
    pub(crate) fn name(&self) -> &str {
        let last = self.leaf.path.rsplit('.').next().unwrap_or_default();
        self.leaf.rename.as_ref().map_or(last, Name::canonical)
    }
}

/// `name`, `name'`, `name''`, `name'3` and so on: what a name that has to give way is respelled as.
pub(crate) fn primed(name: &str) -> impl Iterator<Item = String> + '_ {
    (0..).map(move |k| primed_at(name, k))
}

/// The `k`-th of [`primed`].
fn primed_at(name: &str, k: usize) -> String {
    match k {
        0..=2 => format!("{name}{}", "'".repeat(k)),
        k => format!("{name}'{k}"),
    }
}

/// The operator's name `name` with the `k`-th spelling of [`primed`] for each of its parts: `◌+'◌`, `if'◌then'◌else'◌`.
fn with_its_parts_primed(name: &str, k: usize) -> String {
    let prime = primed_at("", k);
    let piece = |piece| match piece {
        Piece::Hole => atoms::HOLE.to_string(),
        Piece::Atom(atom) => format!("{atom}{prime}"),
    };
    atoms::pieces(name).map(piece).collect()
}

/// The `k`-th spelling of [`primed`] for `name`. The prime stands at the end: `x'`. An operator's name that begins or ends with a hole is
/// primed part by part, `◌+'◌`: `◌+◌'` would be a second operator whose first part is `+`, with no fixity, and with both in scope a reader refuses `a + b`.
fn giving_way(name: &str, k: usize) -> String {
    let open_ended =
        name.starts_with(antt_text::atoms::HOLE) || name.ends_with(antt_text::atoms::HOLE);
    match open_ended && atoms::alternates(name) {
        true => with_its_parts_primed(name, k),
        false => primed_at(name, k),
    }
}

/// [`giving_way`], but part by part also for a name such as `⟦◌⟧`.
fn each_part_primed(name: &str, k: usize) -> String {
    match parts_of(name).next() {
        Some(_) => with_its_parts_primed(name, k),
        None => giving_way(name, k),
    }
}

/// What [`lines`] goes by, beside the items.
pub(crate) struct Header<'a> {
    /// the modules that the stated lines bring, each with its name in the module; empty if that name passes levels
    pub stated: &'a [(&'a str, &'a str)],
    /// the path by which a line names a module, as the text writes it
    pub path: &'a dyn Fn(&str) -> String,
    /// whether a reader of the module takes the spelling for something already, anywhere in the module
    pub taken: &'a dyn Fn(&str) -> bool,
    /// whether the whole name of something that the module can reach begins with the spelling. What has no line is written whole
    pub heads_a_whole_name: &'a dyn Fn(&str) -> bool,
    /// the names that stand for any of several constructors ([`Noted::shared`])
    pub shared: &'a [&'a (String, Vec<GlobalId>)],
    /// whether the prelude or a stated line brings the name for the item
    pub means: &'a dyn Fn(&str, GlobalId) -> bool,
}

/// Chooses the `use` lines that a print has beside those that its module states, so that each of `wanted` has a short name in it. It gives the
/// lines, in the order of their paths, and how each item is then written.
///
/// A name under which the tree has several constructors, for the type to decide, is brought for each of them, `from lib.A use nil` and `from lib.B use empty as nil`; where the name
/// is not free, under the next spelling that is, an operator's name primed part by part, `from lib.A use nil as nil'` and `from lib.B use empty as nil'`. One of them that is cited alone is still written
/// behind its module's name. (Applied alone as an operator it is written in operator form, which a reader takes for them all: that group comes to its prefix form, [`How::Prefix`].) One of
/// which the tree has a section by itself is brought under a name of its own besides, `from lib.A use ◌∙◌ as ◌∙'◌`, if it is another module's and no stated line gives it one that can write the section.
/// Those of `together` are written behind their row's module instead, `F.nil`.
/// What an author's `do` block looked up is brought bare too, `from lib.M use ◌>>=◌`, so that the block can be written as one.
/// An operator that the tree applies is brought bare, `from lib.M use ◌+◌`, so that it can stand in operator form, if its name and the parts of its
/// name are free; of two that are spelled alike, the one whose whole name comes first. One whose name is not free, and of which the tree has a section, is brought under
/// that name with each of its parts primed, `from lib.M use ◌+◌ as ◌+'◌`: a section can be written in no other form than the operator's. Every other item is written behind its
/// module's name: the one that a stated line gives it, since a header names a module once (none, if that name passes levels); else the one that `use lib.M` brings, the last name of
/// the module's path, or that name primed if it is not free, `use lib.M as M'`.
///
/// What is chosen hangs on what is handed over alone, and not on the order of `wanted`.
pub(crate) fn lines(
    mut wanted: Vec<Wanted>,
    together: &[Together],
    header: &Header<'_>,
) -> (Vec<Line>, Texts) {
    wanted.sort_by(|a, b| (&a.whole, &a.place).cmp(&(&b.whole, &b.place)));
    let mut c = Choice {
        header,
        chosen: TextSet::default(),
        lines: Vec::new(),
        texts: Vec::new(),
        shared: Vec::new(),
    };
    // each module's name in the print; an empty one is yet to be chosen
    let mut names: std::collections::BTreeMap<&str, String> = Default::default();
    for (module, given) in header.stated {
        names.insert(module, given.to_string());
    }
    // (A name that constructors share is brought for each of them; but an open-ended one not with two fixities, which no header may give such a name.)
    for w in &wanted {
        // (a line brings a bare name)
        let Some(name) = w.shared.as_deref().filter(|name| !name.contains('.')) else {
            continue;
        };
        // (a reader holds the fixities of one name against one another only where the name has an open end)
        let open_ended =
            name.starts_with(antt_text::atoms::HOLE) || name.ends_with(antt_text::atoms::HOLE);
        let mut fellows = (wanted.iter()).filter(|other| c.fellows(name, other.item, w.item));
        if !open_ended || fellows.all(|other| other.fixity == w.fixity) {
            // (under the first spelling that is free for it; one that a line brings for a fellow counts as free, so that the fellows meet under one)
            (0..MOST_PRIMES).any(|k| c.bring(w, &each_part_primed(name, k), Some(name)));
        }
    }
    // (what a `do` block looks up: the block writes no name that could be qualified)
    for w in (wanted.iter()).filter(|w| w.looked_up && !w.rest.contains('.')) {
        // (under its own name, which is the one that the block looks up, whatever the row is called by which a line comes to it)
        let own = w.whole.rsplit('.').next().unwrap_or(&w.whole);
        c.bring(w, own, None);
    }
    // (then the operators: a module's name gives way to a part of one)
    let mut behind: Vec<&Wanted> = Vec::new();
    for w in &wanted {
        // (what has been brought already is not brought again: with its fellows, or for a `do` block; but for a section of one of the fellows alone, which wants a name that means that one)
        let with_its_fellows = c.shared.iter().any(|(g, _)| *g == w.item);
        let primed = |k| with_its_parts_primed(&w.rest, k);
        let an_operator = !w.rest.contains('.') && in_force(&w.rest, w.fixity);
        let for_itself = !with_its_fellows && w.applied;
        let bare = c.texts.iter().any(|(g, _)| *g == w.item)
            || (an_operator
                && (((for_itself || w.alone_in_a_section) && c.bring(w, &w.rest, None))
                    || ((w.alone_in_a_section || (for_itself && w.in_a_section))
                        && (1..MOST_PRIMES).any(|k| c.bring(w, &primed(k), None)))));
        behind.extend((!bare && w.named).then_some(w));
    }
    let modules = behind.iter().map(|w| &w.module);
    for module in modules.chain(together.iter().map(|row| &row.module)) {
        names.entry(module).or_default();
    }
    // (each module can take a spelling from all the others)
    let spellings = MOST_PRIMES + names.len();
    for (module, name) in &mut names {
        if header.stated.iter().any(|(m, _)| m == module) {
            continue;
        }
        let path = (header.path)(module);
        let last = path.rsplit('.').next().unwrap_or(module);
        if name.is_empty() {
            // (A module whose path is one name is written by that name, with a line or without; but by none that begins as a whole path does. Where
            // so many spellings are taken, the module gets no line, and its items stay whole.)
            let free = |name: &String| {
                c.free(name)
                    && name != antt_text::show::ROOT_WORD
                    && (!(header.heads_a_whole_name)(name) || *name == path)
            };
            let Some(free) = primed(last).take(spellings).find(free) else {
                continue;
            };
            c.chosen.insert(free.clone());
            *name = free;
        }
        // (what is no atom gets no line, and the module's items stay whole)
        let rename = match *name != last {
            true => match Name::atom(name) {
                Ok(rename) => Some(rename),
                Err(_) => {
                    name.clear();
                    continue;
                }
            },
            false => None,
        };
        c.lines.push(Line {
            leaf: leaf(path, rename),
            stands: Stands::Module((*module).into()),
            brings: None,
        });
    }
    let named = behind.iter().filter(|w| !names[&*w.module].is_empty());
    (c.texts).extend(named.map(|w| (w.item, format!("{}.{}", names[&*w.module], w.rest))));
    let together = together.iter().map(|row| {
        let name = Some(&names[&*row.module]).filter(|name| !name.is_empty());
        (row.clone(), name.map(|name| format!("{name}.{}", row.rest)))
    });
    c.lines.sort_by(|a, b| a.leaf.path.cmp(&b.leaf.path));
    (c.lines, (c.texts, together.collect()))
}

/// How many spellings are tried for an operator's name ([`with_its_parts_primed`]), and for a module's beside those that other modules have taken.
const MOST_PRIMES: usize = 64;

/// A leaf of the print's own: `use path [as rename]`.
fn leaf(path: String, rename: Option<Name>) -> crate::session::entry::UseLine {
    crate::session::entry::UseLine {
        applied: Default::default(),
        path,
        rename,
        public: false,
        unfoldable: false,
        at: Span::default(),
        form: None,
    }
}

/// What [`lines`] has chosen so far.
struct Choice<'a> {
    header: &'a Header<'a>,
    /// the names that the lines so far bring, with the parts of those that are operators'
    chosen: TextSet<String>,
    lines: Vec<Line>,
    /// how each item that has been seen to is written
    texts: Vec<(GlobalId, String)>,
    /// The constructors for which a name that they share has been brought, each with that name. It is no way to cite one of them alone: a reader would find them all.
    shared: Vec<(GlobalId, String)>,
}

impl Choice<'_> {
    /// Whether a module can be brought as `name`: nothing in the module is spelled so, and no line chosen so far brings it.
    fn free(&self, name: &str) -> bool {
        !(self.header.taken)(name) && !self.chosen.contains(name)
    }

    /// Whether the tree has both constructors under `name` at one place, where the type decides between them.
    fn fellows(&self, name: &str, a: GlobalId, b: GlobalId) -> bool {
        let both = |(shared, all): &&(String, Vec<GlobalId>)| {
            shared == name && all.contains(&a) && all.contains(&b)
        };
        a != b && self.header.shared.iter().any(both)
    }

    /// [`Self::free`] of `word`, which is `name` or a part of it, for `item`. A constructor may share `name` with its fellows, those with which the tree has it under `shared`: a
    /// line, of the print's own or a stated one, may have brought it for one of those already.
    fn free_beside_its_fellows(
        &self,
        word: &str,
        name: &str,
        shared: &str,
        item: GlobalId,
    ) -> bool {
        let brought_for_a_fellow =
            (self.shared.iter()).any(|(g, text)| text == name && self.fellows(shared, *g, item));
        let stated_for_a_fellow = (self.header.shared.iter())
            .filter(|(in_the_tree, all)| in_the_tree == shared && all.contains(&item))
            .flat_map(|(_, all)| all)
            .any(|g| *g != item && (self.header.means)(name, *g));
        (!(self.header.taken)(word) || stated_for_a_fellow)
            && (!self.chosen.contains(word) || brought_for_a_fellow)
    }

    /// Brings the item `w` bare, as `name`, if that and the parts of it are free. `shared`: the name stands for the one that the tree has for it and its fellows, and is
    /// written only where the tree has them all. Returns whether it is brought.
    fn bring(&mut self, w: &Wanted, name: &str, shared: Option<&str>) -> bool {
        // (a leaf comes to a constructor or a field by a row of its own, and not through its type)
        if w.behind_its_type || w.instance {
            return false;
        }
        let words = || std::iter::once(name).chain(parts_of(name));
        // (a name that is to mean the item alone is free of its fellows too)
        let free = |word: &str| match shared {
            Some(shared) => self.free_beside_its_fellows(word, name, shared, w.item),
            None => !(self.header.taken)(word) && !self.chosen.contains(word),
        };
        if !words().all(free) {
            return false;
        }
        let rename = match Some(name) != w.rest.rsplit('.').next() {
            true => match Name::of_canonical(name) {
                Ok(rename) => Some(rename),
                Err(_) => return false,
            },
            false => None,
        };
        self.chosen.extend(words().map(str::to_string));
        let module = (self.header.path)(&w.module);
        self.lines.push(Line {
            leaf: leaf(format!("{module}.{}", w.rest), rename),
            stands: Stands::Global(Arc::clone(&w.place)),
            brings: Some((name.to_string(), w.item, w.kind, w.fixity)),
        });
        match shared {
            Some(_) => self.shared.push((w.item, name.to_string())),
            None => self.texts.push((w.item, name.to_string())),
        }
        true
    }
}

/// How an application of an operator is written ([`Pen::op_shape`]).
enum OpShape {
    /// `a + b`: the operator's bare name
    Infix(Arc<str>, Operator),
    /// `(a +◌)`: the section's token, and whether an operand stands before it and after it
    Section(Box<str>, Operator, bool, bool),
    /// `◌+◌ a b`
    Prefix,
    /// a section that the print cannot write as one where it stands: the group is left out
    Unwritten,
}
