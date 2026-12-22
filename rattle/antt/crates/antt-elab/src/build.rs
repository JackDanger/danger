// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The surface builder: how a front end that is not antt's parser makes the declaration groups
//! that [`crate::session::entry::Entry::submit`] takes.
//!
//! A scoped term names a local variable by its binder's id ([`BinderId`]): the place where the
//! binder's name is written in the front end's own text, or, for a name that the front end
//! generated, that name's number. So a use means the enclosing binder of that id, and there is
//! nothing to keep in step while a term is built: no stack of
//! live binders, no marks, no order in which things must be made. A front end mints a name at its place
//! ([`Var::named`]), mentions it ([`Group::local`]) and binds it with the former that binds
//! ([`Group::lam`], [`Group::pi`] …), in any order, bottom-up or top-down (the names a clause's
//! patterns bind too: the compiler of matches reads them in the patterns' order, whatever their
//! numbers; `tests::build::a_clauses_binders_may_be_numbered_in_any_order`):
//!
//! ```ignore
//! let finished = branded(|brand| {                             // one call per name table
//!     let mut names = NameTable::new(source, brand);            // the front end's own text
//!     let mut entry = Entry::open(module, &import_lines, &mut resolver, options)?;
//!     let mut b = entry.builder();                              // one serves the whole entry
//!     let mut g = b.group(&[], &[]);                            // one per declaration group
//!     let x = Var::named(&mut names, &Name::atom("x")?, place_of_binder)?; // a binder: one occurrence of a name
//!     let body = g.local(x, place_of_use);                      // a use, made before the λ around it
//!     let id = g.lam(vec![LamBind::Name(x)], body, place_of_lambda);
//!     // (a former borrows the group: make a child first, `let f = g.local(..); g.app(f, ..)`)
//!     g.clause(Lhs::Alias, id, Vec::new(), place_of_clause);
//!     let built = g.function(name, ty)?;                        // a closer gives a Built
//!     let out = entry.submit(&names, &built);                   // checked, then elaborated
//!     Ok(entry.finish(&names))                                  // nothing with a `'t` leaves the call
//! })?;
//! ```
//!
//! A `GlobalId` comes from the session: the export sets of `Entry::prelude` and `Entry::import`,
//! `Entry::field`, `Entry::member`, and `Submitted::minted` for what an earlier group declared. Imports are not
//! groups: the import lines go to `Entry::open`; `using` lists, renames and aliases only settle
//! which spelling denotes which id, which is part of resolving names, whoever does that. A node's
//! `at` is the stretch of the front end's text the whole form occupies, first token to last,
//! without parentheses that only group; or, for what stands in no text, a ticket (`NameTable::place`). Errors are reported there, and
//! the session asks only that it lie in the text or be a ticket of the table.
//!
//! What comes back in words is antt's. A message, a note, and a goal's context, type and boundary
//! are TEXT, for a person to read. What stands in backticks there is antt's own syntax, or a term
//! as antt prints it. (But for one thing: where antt says which term it has set aside, "?2 stands
//! for `…`", "the term `…`, whose type antt has not confirmed …", it quotes THE FRONT END'S TEXT at that
//! node's span.) So a name that a module declares has the module's name before it. And a
//! remedy ("write `[φ] → …` without a binder name") is spelled as antt's text would spell it, which
//! the front end's user may have no way to write. (An error can hold that remedy separately, as its advice,
//! which a front end may leave out.) What a program can go by is the kind
//! ([`crate::elab::error::ElabErrorKind`]), the place, and the other fields of the reports. The words
//! are no part of the interface, and may change with any version. What changes in the rest is
//! recorded separately.
//!
//! One occurrence of a name may bind more than once, where neither binder stands in the other's
//! scope: a parameter written once is bound by the signature's Π and again, from the same [`Var`],
//! by each clause's pattern. (Not so a DECLARED name: a `where`-function that is written once and
//! built under three clauses is three declarations, and each needs a [`NameRef`] of its own, minted
//! at the one place.) A name that binds an instance, in `⦃ ⦄` or by `let instance`, must do so at each of its binders in the group, or the group is refused.
//!
//! A name that the front end makes up as it translates stands in no text: a variable for a hoisted
//! subterm, the λ of a generated term, a helper declaration. [`Var::generated`] makes such a
//! binder and [`NameTable::generated`] a name to declare a function by, each from a hint to show,
//! a word on who made it and an anchor for messages. No text names one (`crate::names`).
//!
//! The ids of one group come from ONE table over ONE text, or two binders could share an id. The types
//! see to that. A name, a variable and whatever is made of them have their table's `'t` in their types
//! ([`crate::names::Brand`]), and so have the builder, the group and the entry. So a program that hands one
//! of them something of another table does not compile. The entry is opened, and all
//! of this made, inside the call of [`crate::names::branded`] that the table's brand comes from. Where in the
//! text a name stands does not matter: before or after its scope, before or after another binder's name.
//!
//! What the builder holds a front end to as nodes are made ([`Misuse`], kept with the place in the
//! front end's text and the Rust file and line of the offending call; the first one sticks, no
//! later former nests anything further, and the closer returns it; [`Group::misuse`] shows it
//! sooner):
//!
//! - a node is placed ONCE, in the group it was made in ([`Node`] is move-only and holds a share of
//!   its group's identity). Spans are keys in the elaborator (goals, holes under `--allow-holes`),
//!   so one node standing at two places would be wrong, whatever its variables mean
//!   there. (The one sharing the scoped tree has is made for the front end: the `y` of
//!   `(x y : A)` shares its group's type, [`Bind::Again`].)
//! - the shapes the scoped tree's own comments require (a product of two components or more; as
//!   many arguments as a form takes; a repeated binder after a typed one; a `_` where one is
//!   said; no clauses, constructor lines or fields given to a group whose
//!   closer does not take them). Nothing compares a group with the tree antt's scope checker
//!   would make of the same program: a tree the formers and the session's check accept is
//!   elaborated as the tree it is. The elaborator has so far been run only on trees of the scope
//!   checker's making, so where a front end has the choice, the shapes said on each former are
//!   the safe ones;
//! - nothing nests deeper than the checking thread's stack can follow. antt's parser and scope
//!   checker refuse too deep a text as they descend it, probing the stack
//!   (`crates/antt-terms/src/stack.rs`); a front end that enters here has probed nothing. Nearly
//!   all walkers over a scoped tree probe too or are loops, but they would refuse later, without
//!   the place of the misuse. So every node, pattern, cofibration and level knows its depth as it
//!   is made and one past the limit is refused ([`DEPTH_BYTES`]).
//!
//! The first two are bugs in the front end and never its user's mistake. The last can be the
//! USER's doing, a program nested too deep (`where` blocks in one another included, which have a
//! flat cap of their own: [`WHERE_DEPTH_LIMIT`]), and a front end should say so in its own words
//! as antt's parser does ([`MisuseKind::TooDeep`]). After a closer's `Err` nothing of the group
//! exists: a front end that goes on hands the session `Entry::submit_refused` with the names the
//! group would have declared and a `ScopeError` at the misuse's place (kind `ResourceLimit` for
//! `TooDeep` and `NoNumberLeft`, `Scope` otherwise), so that later groups can still mention those names.
//!
//! What a call is refused for does not stay in the group. A placeholder stands for a refused node,
//! and once a group holds a misuse it takes nothing more, beginning with the call that was refused:
//! every node that a former makes in it is a placeholder, and what is given to it for its
//! declaration, such as a clause or a fixity, is dropped. antt relies on this where a group is gone
//! on with after a plug-in has misused it. The misuse is reported as the plug-in's and taken off the
//! group. A host then goes on with its group ([`crate::session::entry::Entry::term`]). The
//! placeholders are left in the group, and antt hands on no node that mentions one. (A group that a plug-in
//! left in the place of the lent one is not gone on with: [`MisuseKind::LeftByPlugin`].)
//!
//! What it does NOT check is scoping: that every variable mentioned is bound by a binder that
//! encloses it, and the rule on binding again (above), is one walk over the finished group, made by
//! the session when the group is submitted (`session/entry.rs` `check_group`, whose doc comment
//! lists every check; a group that fails is refused whole, nothing of it admitted, and
//! `Submitted::refused` says why), with the other facts about the session's tables.
//! And no builder can know that a front end looked up the RIGHT binder for a name of its source:
//! which spelling denotes what is the front end's scoping, or antt's scoping service over this
//! builder.
//!
//! Which group or entry a handle belongs to is told by an `Identity` (below),
//! not by a number. Every group has an identity of its own, and each node made in it holds a share
//! of that: a node is placed in that group and in no other ([`MisuseKind::OtherGroup`]). Every entry
//! has an identity too. An entry is a [`crate::session::entry::Entry`] (each module that a plug-in
//! fills has one to itself), a recording session of a front end's tests, or one text that antt's own
//! scope checker reads. Its builders hold shares, and so does what they make that is handed on: a
//! group, a `module _` block, a `where`-function and a `Built`. These hold global ids, block numbers
//! and a nesting that mean something to that entry alone, so only a builder, a group or a call of
//! that entry takes them ([`MisuseKind::OtherEntry`]; `Submitted::refused` where a `Built` is
//! submitted). It makes no difference whether the other group or entry still lives.
//!
//! No global state: the one counter lives in the [`Builder`] the front end owns, and the count of
//! builders in the entry. It numbers the `module _` blocks, whose numbers go into cache keys. Only
//! an entry makes a builder, and it gives each a run of block numbers of its own. So within one
//! entry no two blocks that can be closed have one number, whoever built them.
//!
//! NOT told apart: a `GlobalId`. It is a number that is copied freely, holds no share and has no `'t`. The
//! session checks only that it is a row of its own table, so it reads one from another entry as its own.
//! antt then elaborates and checks another tree than the front end meant.

use crate::ast::{
    self, Arg, ArgLabel, Ast, Binder, BinderId, BinderKind, Coercion, Derived, Fixity, GlobalId,
    Head, Labels, LamBinder, LetPat, Tm, TmRef, TuplePat,
};
use crate::names::{GeneratedRef, Mark, NameRef, NameTable};
use crate::scope::{
    Clause, ClauseLhs, ConDecl, DataDecl, ModuleId, OpenedName, RecordDecl, Scoped, ScopedKind,
    Sealing,
};
use crate::session::entry::Built;
use crate::span::Span;
use crate::token::TokIx;
use std::marker::PhantomData;

/// Stack set aside per level of nesting for the walkers that recurse over a scoped tree. Under a
/// limited stack budget the builder refuses nesting past
/// `(stack - StackBudget::MARGIN) / DEPTH_BYTES` levels: 261,888 on the 1 GiB thread of a check.
///
/// What a walker would refuse later the bound refuses early: where the tree is made, and with the
/// place of the misuse. It is not what keeps a walker from overflowing the stack: each checks the
/// budget as it descends or is a loop (`tools/recursion-audit`, whose list names the exceptions).
///
/// The six walkers below are those that runs met under the default step limit, measured before any of
/// them checked the stack or became a loop. The constant is nearly twice what the hungriest of them took
/// without optimization, and some six times what it took at `opt-level` 1. The table has bytes of stack a level: a stack's size
/// divided by the shallowest nest that overflowed it and by the deepest that did not
/// (with a given compiler and flags).
/// At `opt-level` 3 no frame was measured.
///
/// | the walker | what nests | `opt-level` 0 | `opt-level` 1 |
/// |---|---|---|---|
/// | `spell`, `clauses/scan.rs` | a recursive call's argument | 2,150 to 2,240 | 645 to 699 |
/// | `Row::constrain`, `clauses/problem.rs` | tuple patterns in a clause | 1,790 to 1,950 | 336 to 407 |
/// | `irrefutable`, `clauses/equations.rs` | tuple patterns in an `elim` case | 1,530 to 1,790 | 353 to 447 |
/// | `memo_wanted`'s `build`, `clauses/lower.rs` | constructor patterns | 1,340 to 1,530 | 559 to 599 |
/// | `GroupKey::tm`, `restrictions`, `faces`, `incr/key.rs` | restrictions, through a face's body | 1,190 to 1,340 | not measured |
/// | `GroupKey::tm`, `operators`, `operands`, `incr/key.rs` | operators, through the second operand | 1,190 to 1,340 | not measured |
pub const DEPTH_BYTES: usize = 4096;

/// How deep `where` blocks may nest in one another under a LIMITED stack budget (an unlimited one
/// bounds nothing). A flat cap: they nest through larger frames than terms do, unmeasured per
/// level, and no program comes near it.
pub const WHERE_DEPTH_LIMIT: u32 = 1_000;

/// What tells one group, or one entry, from every other: a share of a heap cell whose ADDRESS is the
/// identity, as the kernel tells its sessions apart (`SessionToken` in
/// `crates/antt-terms/src/value.rs`). The owner holds a share, and so does everything made for it
/// that can outlive it. While a share lives the cell is not freed, so no later owner is given its
/// address: what was kept from an owner that is gone is still told from every owner there is. Two
/// are equal when they are shares of one cell. `Debug` prints neither the address nor what the cell holds.
///
/// The cell of an ENTRY's identity counts the arenas that the entry's builders have made ([`Identity::next_arena`]), and holds the number of levels of the `module` line plus one, or 0 until a builder begins it, and their bounds.
#[derive(Clone)]
pub(crate) struct Identity(
    std::sync::Arc<(
        [std::sync::atomic::AtomicU32; 2],
        std::sync::OnceLock<antt_text::copy::LevelBounds>,
    )>,
);

impl std::fmt::Debug for Identity {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Identity(())")
    }
}

impl Identity {
    /// A new owner's: equal to its own clones and to nothing else.
    pub(crate) fn new() -> Identity {
        Identity(Default::default())
    }

    /// A number for the next arena that is made under this entry ([`Ast::tree`]), counted from 1: no other arena of the entry has it, whichever of
    /// the entry's builders made that. (The 2³²nd arena and all after it share the last number.)
    fn next_arena(&self) -> u32 {
        use std::sync::atomic::Ordering::Relaxed;
        let made = self.0.0[0].try_update(Relaxed, Relaxed, |made| Some(made.saturating_add(1)));
        made.unwrap_or(u32::MAX).saturating_add(1)
    }

    /// How many level parameters the entry's `module` line has, if a builder has begun it.
    pub(crate) fn levels_of_the_line(&self) -> Option<u32> {
        (self.0.0[1].load(std::sync::atomic::Ordering::Relaxed)).checked_sub(1)
    }

    /// The bounds on those; empty until the line's header is closed.
    pub(crate) fn bounds_of_the_line(&self) -> antt_text::copy::LevelBounds {
        self.0.1.get().cloned().unwrap_or_default()
    }
}

/// A new owner's, so that a type that holds one can derive `Default`.
impl Default for Identity {
    fn default() -> Identity {
        Identity::new()
    }
}

impl PartialEq for Identity {
    fn eq(&self, other: &Identity) -> bool {
        std::sync::Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for Identity {}

/// A binder, or a mention of one: the occurrence of its name that binds it, or a name generated for
/// it. Made from the [`NameRef`] of that occurrence, or by [`Var::generated`]; every use of the
/// variable is made from the same `Var`.
#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
pub struct Var<'t> {
    /// (for a generated binder, a `NameRef` over its token: [`Var::name`] never hands it out)
    name: NameRef<'t>,
    id: BinderId,
}

impl<'t> Var<'t> {
    /// The variable bound by the occurrence `name` of its name. (For a written `_`: [`Blank::at`].) `names` is the table that `name` was minted in: with another
    /// table the call does not compile.
    /// ```compile_fail,E0521
    /// # use antt_elab::{build::Var, names::{NameTable, branded}, span::Span};
    /// # let x_name = antt_elab::names::Name::atom("x").unwrap();
    /// branded(|a| branded(|b| {
    ///     let (mut own, other) = (NameTable::new("x", a), NameTable::new("x", b));
    ///     let name = own.name(&x_name, Span::new(0, 1)).unwrap();
    ///     Var::of(&other, name);
    /// }));
    /// ```
    /// With its own it does:
    /// ```
    /// # use antt_elab::{build::Var, names::{NameTable, branded}, span::Span};
    /// # let x_name = antt_elab::names::Name::atom("x").unwrap();
    /// # branded(|a| branded(|b| {
    /// #     let (mut own, other) = (NameTable::new("x", a), NameTable::new("x", b));
    /// #     let name = own.name(&x_name, Span::new(0, 1)).unwrap();
    /// Var::of(&own, name);
    /// # }));
    /// ```
    pub fn of(names: &NameTable<'_, 't>, name: NameRef<'t>) -> Var<'t> {
        Var {
            name,
            id: names.toks().binder_id(name.tok()),
        }
    }

    /// A new occurrence of `name` at `at`, as a binder ([`NameTable::name`] then [`Var::of`]).
    pub fn named(
        names: &mut NameTable<'_, 't>,
        name: &crate::names::Name,
        at: Span,
    ) -> Result<Var<'t>, crate::names::NameRefused> {
        let n = names.name(name, at)?;
        Ok(Var::of(names, n))
    }

    /// A new binder named `name` that stands in no text but that text may cite by its spelling
    /// ([`NameTable::given`], then [`Var::of`]); `by` and `anchor` are as for [`Var::generated`].
    pub fn given(
        names: &mut NameTable<'_, 't>,
        name: &crate::names::Name,
        by: &str,
        anchor: Span,
    ) -> Result<Var<'t>, crate::names::NameRefused> {
        let n = names.given(name, by, anchor)?;
        Ok(Var::of(names, n))
    }

    /// A new binder whose name stands in no text and that no text names
    /// ([`crate::names::Origin::Generated`]): `hint` is
    /// what antt shows for it, `by` names who made it (a noun phrase: "Rattle's plug-in"), and
    /// `anchor` is the place that messages about it point at, in the front end's text or a ticket. Refused unless `anchor` is such a place
    /// ([`NameTable::is_a_place`]).
    ///
    /// Each call gives another binder, whatever the hint and the anchor: two of one hint at one
    /// anchor may stand in each other's scope. No text names it: to a goal, a message or
    /// `antt info` it is a variable that cannot be written there, and it hides no written variable
    /// of the same spelling. A tactic under it does take it as a hypothesis. It cannot be a record's field or an
    /// implicit binder, which text finds by their spelling ([`MisuseKind::WrongShape`]).
    pub fn generated(
        names: &mut NameTable<'_, 't>,
        hint: &crate::names::Name,
        by: &str,
        anchor: Span,
    ) -> Result<Var<'t>, crate::names::NameRefused> {
        let tok = names.generated_binder(hint, by, anchor)?;
        Ok(Var {
            name: NameRef::of_name_tok(tok),
            id: names.toks().binder_id(tok),
        })
    }

    /// The variable a binder of antt's own scope checker is: `tok` is the binder's name token (or
    /// its written `_`) in the file's own token stream and `site` its place, which is its identity.
    pub(crate) fn of_tok(tok: TokIx, underscore: bool, site: Span) -> Var<'t> {
        Var {
            name: if underscore {
                NameRef::of_underscore_tok(tok)
            } else {
                NameRef::of_name_tok(tok)
            },
            id: BinderId::at(site),
        }
    }

    /// The variable whose name is the token `tok`, which stands in no text and has the id `id`
    /// ([`crate::token::Tokens::binder_id`]): what antt's own scope checker makes for a plug-in
    /// ([`crate::plugin::Scope::generated`]), having the file's tokens and no [`NameTable`].
    pub(crate) fn unwritten(tok: TokIx, id: BinderId) -> Var<'t> {
        Var {
            name: NameRef::of_name_tok(tok),
            id,
        }
    }

    /// The occurrence it was made from; `None` for a generated binder, which has none, and for a written `_`, which names nothing.
    pub fn name(self) -> Option<NameRef<'t>> {
        (!self.id.is_generated() && !self.name.is_underscore()).then_some(self.name)
    }

    /// Its id in the scoped tree.
    pub fn id(self) -> BinderId {
        self.id
    }

    /// What `use M t̄` gives, for terms that name a group's variables. The variable is bound around each use by a `let` ([`LetBind::Arguments`], [`Group::let_below_implicits`]), whose value is `parameters`, the definition that takes `M`'s
    /// ([`crate::session::entry::Entry::parameters_of`]), applied to `t̄`.
    pub fn gives(self, parameters: GlobalId) -> crate::ast::Passes {
        let step = antt_text::show::Step::Let(self.id.packed(), parameters.0);
        crate::ast::Passes::by([step])
    }

    pub(crate) fn tok(self) -> TokIx {
        self.name.tok()
    }

    /// A variable known by its id alone (the replay test makes a use from the id the scope
    /// checker wrote; `name` is not read for a use).
    #[cfg(test)]
    pub(crate) fn for_test(name: NameRef<'t>, id: BinderId) -> Var<'t> {
        Var { name, id }
    }

    /// (tests) [`NameRef::of_any_table`].
    #[cfg(test)]
    pub(crate) fn of_any_table<'u>(self) -> Var<'u> {
        Var {
            name: self.name.of_any_table(),
            id: self.id,
        }
    }
}

/// The name that a function or a `where`-function is declared by, and by which its own group
/// mentions it: an occurrence in the text, or a name generated for it. [`Group::function`],
/// [`Group::where_function`], [`Group::sibling`] and [`Group::where_ref`] take either
/// (`impl Into<Declaring>`).
#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
pub struct Declaring<'t>(TokIx, Mark<'t>);

impl<'t> From<NameRef<'t>> for Declaring<'t> {
    fn from(n: NameRef<'t>) -> Declaring<'t> {
        Declaring(n.tok(), PhantomData)
    }
}

impl<'t> From<GeneratedRef<'t>> for Declaring<'t> {
    fn from(n: GeneratedRef<'t>) -> Declaring<'t> {
        Declaring(n.tok(), PhantomData)
    }
}

/// A written `_`: a binder that takes a slot and that nothing can mention. Made by
/// [`Blank::at`]; [`Blank::var`] gives it to a telescope, which takes either a name or a `_`.
#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
pub struct Blank<'t>(Var<'t>);

impl<'t> Blank<'t> {
    /// A written `_` at `at`: the front end's text has a `_` there. This is the one way by which a front end comes by one. The name table's own function is
    /// not public, so that nothing is DECLARED by a `_`:
    /// ```compile_fail,E0624
    /// # use antt_elab::{names::{NameTable, branded}, span::Span};
    /// branded(|a| NameTable::new("_", a).underscore(Span::new(0, 1)).is_ok());
    /// ```
    /// ```
    /// # use antt_elab::{build::Blank, names::{NameTable, branded}, span::Span};
    /// branded(|a| assert!(Blank::at(&mut NameTable::new("_", a), Span::new(0, 1)).is_ok()));
    /// ```
    pub fn at(
        names: &mut NameTable<'_, 't>,
        at: Span,
    ) -> Result<Blank<'t>, crate::names::NameRefused> {
        let n = names.underscore(at)?;
        Ok(Blank(Var::of(names, n)))
    }

    /// The binder it is, for [`Bind::Named`], which takes a name or a `_` (`(_ : A) → B`).
    pub fn var(self) -> Var<'t> {
        self.0
    }

    /// The `_` a binder of antt's own scope checker is: `x` was made by [`Var::of_tok`] from a
    /// written `_` token.
    pub(crate) fn of_underscore(x: Var<'t>) -> Blank<'t> {
        assert!(
            x.name.is_underscore(),
            "a named binder is not a written underscore"
        );
        Blank(x)
    }

    /// The `_` a token of antt's own lexer is (the replay test).
    #[cfg(test)]
    pub(crate) fn for_test(x: Var<'t>) -> Blank<'t> {
        Blank(x)
    }
}

/// A term of the group being built. Move-only: it is placed once.
#[must_use = "a node that is placed nowhere is not part of the group"]
#[derive(Debug, PartialEq, Eq)]
pub struct Node {
    at: TmRef,
    /// a share of the identity of the group that it was made in
    of: Identity,
}

impl Node {
    /// A number by which a front end can keep a table of its nodes: two that it has made in one group have different numbers. A plug-in keeps such a table
    /// for one call: antt's scope checker drops the nodes of a function whose clause it refuses, and their numbers are given out again.
    pub fn number(&self) -> u32 {
        self.at.0
    }
}

/// A record's parameters and type, placed in its group, and where the type stands.
pub(crate) struct RecordHead {
    params: Vec<Binder>,
    ty: TmRef,
    at: Span,
}

/// An interval expression.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct Dim<'t>(ast::Dim, Mark<'t>);

impl<'t> Dim<'t> {
    /// `0`
    pub const ZERO: Dim<'t> = Dim(ast::Dim::Zero, PhantomData);
    /// `1`
    pub const ONE: Dim<'t> = Dim(ast::Dim::One, PhantomData);

    /// An interval variable.
    pub fn var(i: Var<'t>) -> Dim<'t> {
        Dim(ast::Dim::Var(i.id), PhantomData)
    }
}

/// A cofibration, with its depth. One pointer wide, so that a front end recursing over a nested
/// formula keeps small stack frames.
#[must_use]
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Cof<'t>(Box<CofParts>, Mark<'t>);

#[derive(Clone, PartialEq, Eq, Debug)]
struct CofParts {
    c: ast::Cof,
    depth: u32,
    /// made by a group that already held a misuse: it stands for nothing, and placing it anywhere is
    /// a misuse too
    poisoned: bool,
}

impl<'t> Cof<'t> {
    fn of(c: ast::Cof, depth: u32, poisoned: bool) -> Cof<'t> {
        Cof(Box::new(CofParts { c, depth, poisoned }), PhantomData)
    }

    /// What a cofibration former gives once its group holds a misuse: it stands for nothing.
    fn nothing() -> Cof<'t> {
        Cof::of(ast::Cof::Eq(ast::Dim::Zero, ast::Dim::Zero), 0, true)
    }

    /// `r = s`
    pub fn eq(r: Dim<'t>, s: Dim<'t>) -> Cof<'t> {
        Cof::of(ast::Cof::Eq(r.0, s.0), 0, false)
    }

    /// A cofibration variable.
    pub fn var(x: Var<'t>) -> Cof<'t> {
        Cof::of(ast::Cof::Var(x.id), 0, false)
    }
}

/// A universe level as written, with its depth. One pointer wide, as [`Cof`] is.
#[must_use]
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Level(Box<LevelParts>);

#[derive(Clone, PartialEq, Eq, Debug)]
struct LevelParts {
    l: ast::Level,
    depth: u32,
    /// made by a group that already held a misuse: it stands for nothing, and placing it anywhere is
    /// a misuse too
    poisoned: bool,
}

impl Level {
    fn of(l: ast::Level, depth: u32, poisoned: bool) -> Level {
        Level(Box::new(LevelParts { l, depth, poisoned }))
    }

    /// What a level former gives once its group holds a misuse: it stands for nothing.
    fn nothing() -> Level {
        Level::of(ast::Level::Num(0), 0, true)
    }

    /// A numeral.
    pub fn num(n: u32) -> Level {
        Level::of(ast::Level::Num(n), 0, false)
    }

    /// The k-th level parameter in scope (the enclosing modules' first, then the group's); the
    /// session checks it is below the group's level names.
    pub fn param(k: u32) -> Level {
        Level::of(ast::Level::Param(k), 0, false)
    }

    /// Whether it may be the bound of the parameter number `k` ([`Group::level_at_least`]).
    pub(crate) fn can_be_a_bound(&self, k: u32) -> bool {
        use antt_terms::level::{Level, LevelParam};
        let earlier = Vec::from_iter((0..k).map(|j| Level::param(LevelParam(j), 0)));
        self.0.l.as_a_bound(&earlier).is_some()
    }

    /// A level that is left to inference, as antt's text writes `_`. In a declaration's own sort it is the join of the levels of what the type holds.
    pub fn blank() -> Level {
        Level::of(ast::Level::Blank, 0, false)
    }
}

/// A pattern, with its depth.
#[must_use]
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Pat<'t> {
    p: ast::Pat,
    depth: u32,
    /// made by a group that already held a misuse: it stands for nothing, and placing it anywhere is
    /// a misuse too
    poisoned: bool,
    table: Mark<'t>,
}

impl<'t> Pat<'t> {
    /// A variable. Given a written `_` ([`Blank::var`]), the same as [`Pat::anon`].
    pub fn var(x: Var<'t>) -> Pat<'t> {
        let p = match x.name.is_underscore() {
            true => ast::Pat::Anon(x.tok()),
            false => ast::Pat::Var(x.tok()),
        };
        Pat {
            p,
            depth: 0,
            poisoned: false,
            table: PhantomData,
        }
    }

    /// `_`
    pub fn anon(x: Blank<'t>) -> Pat<'t> {
        Pat {
            p: ast::Pat::Anon(x.0.tok()),
            depth: 0,
            poisoned: false,
            table: PhantomData,
        }
    }

    /// `(x → h)`: a recursive field and its hypothesis.
    pub fn hyp(x: Var<'t>, h: Var<'t>) -> Pat<'t> {
        Pat {
            p: ast::Pat::Hyp(x.tok(), h.tok()),
            depth: 0,
            poisoned: false,
            table: PhantomData,
        }
    }

    /// What a pattern former gives once the group holds a misuse: nothing is nested further.
    fn nothing() -> Pat<'t> {
        Pat {
            p: ast::Pat::Tuple(Vec::new()),
            depth: 0,
            poisoned: true,
            table: PhantomData,
        }
    }
}

/// A pattern in an argument place.
#[must_use]
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ArgPat<'t> {
    p: ast::ArgPat,
    depth: u32,
    /// made by a group that already held a misuse: it stands for nothing, and placing it anywhere is
    /// a misuse too
    poisoned: bool,
    table: Mark<'t>,
}

impl<'t> ArgPat<'t> {
    /// A pattern at an explicit argument place.
    pub fn explicit(p: Pat<'t>) -> ArgPat<'t> {
        ArgPat {
            p: ast::ArgPat::Explicit(p.p),
            depth: p.depth,
            poisoned: p.poisoned,
            table: PhantomData,
        }
    }

    /// `{x = p}` (for the pun `{x}`, the field's occurrence is also the variable's).
    pub fn named(field: NameRef<'t>, p: Pat<'t>) -> ArgPat<'t> {
        Self::labeled(label(field, false), p)
    }

    /// `⦃x = p⦄` (and the pun `⦃x⦄`, as in [`ArgPat::named`]).
    pub fn instance(field: NameRef<'t>, p: Pat<'t>) -> ArgPat<'t> {
        Self::labeled(label(field, true), p)
    }

    fn labeled(label: ArgLabel, p: Pat<'t>) -> ArgPat<'t> {
        ArgPat {
            p: ast::ArgPat::Named(label, p.p),
            depth: p.depth,
            poisoned: p.poisoned,
            table: PhantomData,
        }
    }
}

fn label(name: NameRef<'_>, instance: bool) -> ArgLabel {
    ArgLabel {
        tok: name.tok(),
        instance,
    }
}

/// An irrefutable tuple pattern of a λ or a `let`. Its parts are names, `_`, tuples and records' patterns only, as
/// in antt's surface; a front end whose language writes more there refuses the rest itself, as
/// its user's mistake.
#[must_use]
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TuplePattern<'t> {
    p: TuplePat,
    depth: u32,
    /// made by a group that already held a misuse: it stands for nothing, and placing it anywhere is
    /// a misuse too
    poisoned: bool,
    table: Mark<'t>,
}

impl<'t> TuplePattern<'t> {
    /// A variable. Given a written `_` ([`Blank::var`]), the same as [`TuplePattern::anon`].
    pub fn name(x: Var<'t>) -> TuplePattern<'t> {
        let p = match x.name.is_underscore() {
            true => TuplePat::Anon(x.tok()),
            false => TuplePat::Name(x.tok()),
        };
        TuplePattern {
            p,
            depth: 0,
            poisoned: false,
            table: PhantomData,
        }
    }

    /// `_`
    pub fn anon(x: Blank<'t>) -> TuplePattern<'t> {
        TuplePattern {
            p: TuplePat::Anon(x.0.tok()),
            depth: 0,
            poisoned: false,
            table: PhantomData,
        }
    }
}

/// The constructor a pattern matches.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum PatHead<'t> {
    /// admitted constructors so named (the session checks them as it does [`Group::constructor_ref`]'s)
    Con(Vec<GlobalId>),
    /// a constructor of the group being built, by the occurrence that declares it
    Sibling(NameRef<'t>),
    /// a definition, at one pattern for each of its explicit arguments: the pattern is what its call computes to
    Def(GlobalId),
    /// no constructor: a later case of an `elim`, with one pattern, a variable or a blank, for what the cases above it leave
    Rest,
}

/// The head of an operator application.
#[derive(Debug)]
pub enum OpHead<'t> {
    /// an operator that is a local variable (a module parameter, a record field)
    Local(Var<'t>),
    /// an admitted definition (not a constructor: [`Group::global`])
    Global(GlobalId),
    /// `Global`, with arguments for its module's `module` line ([`Group::global_at`])
    GlobalAt(GlobalId, ast::Passes),
    /// an overloaded constructor: every constructor so named in scope ([`Group::constructor_ref`])
    Con(Vec<GlobalId>),
    /// a member of the group being built, by the occurrence that declares it
    Sibling(NameRef<'t>),
    /// a `where`-bound function of the clause it stands in
    Where(NameRef<'t>),
    /// an opened name as an operator: the field (by its occurrence in the `open`'s list)
    /// projected from the opened value, which is built again at this use, every node of it at
    /// the place of the use, as antt's scope checker places them. (An opened name where a TERM
    /// stands is the projection itself: [`Group::proj`] of the rebuilt value.)
    ProjOf { of: Node, field: NameRef<'t> },
}

/// An argument of an application.
#[derive(Debug)]
pub enum Argument<'t> {
    /// `f e`
    Explicit(Node),
    /// `{x = e}`
    Named(NameRef<'t>, Node),
    /// `⦃x = e⦄`
    Instance(NameRef<'t>, Node),
    /// `{ℓ, …}`
    Levels(Vec<Level>),
}

/// One binder of a Π telescope or a `×` chain.
#[derive(Debug)]
pub enum Bind<'t> {
    /// `(x : A)` / `{x : A}` / `⦃x : A⦄`: never `Cof`
    Named {
        name: Var<'t>,
        kind: BinderKind,
        ty: Node,
    },
    /// the `y` of `(x y : A)`: it shares the type of the binder before it
    Again { name: Var<'t> },
    /// `A →`, an unnamed `×` component, `[φ] →`: binds nothing, is never `Implicit` or `Instance`, and is `Cof` only at a `[φ]`. `marker` is
    /// the `→` of `A →` (also of `[φ] →`), the `[` of a `[φ]` in a telescope, and for a `×` component the `×` after it,
    /// the last component taking the `×` before it; it is only where an error about this binder
    /// is reported
    Domain {
        kind: BinderKind,
        ty: Node,
        marker: Span,
    },
}

/// One binder of a λ.
#[derive(Debug)]
pub enum LamBind<'t> {
    /// `λ x`
    Name(Var<'t>),
    /// `λ _`
    Anon(Blank<'t>),
    /// `{x}` or `{x = y}`: the implicit's name and the variable bound (the same occurrence for a pun)
    Implicit { field: NameRef<'t>, name: Var<'t> },
    /// `⦃x⦄` or `⦃x = y⦄`, likewise
    Instance { field: NameRef<'t>, name: Var<'t> },
    /// `λ (x : A)`
    Typed { name: Var<'t>, ty: Node },
    /// the `y` of `λ (x y : A)`
    TypedAgain { name: Var<'t> },
    /// `λ (p , q)`: the components of an irrefutable tuple pattern
    Tuple(Vec<TuplePattern<'t>>),
    /// `λ record { x = p ; y = q }`: each field's label as written, and its part
    Record(RecordPattern<'t>),
    /// `λ ((p , q) : A)`: [`LamBind::Tuple`] with its type
    AnnotatedTuple(Vec<TuplePattern<'t>>, Node),
    /// `λ (record { x = p } : A)`: [`LamBind::Record`] with its type
    AnnotatedRecord(RecordPattern<'t>, Node),
}

/// `record { x = p ; y = q }` as a pattern: each field's label as written, with its part.
#[derive(Debug)]
pub struct RecordPattern<'t, P = TuplePattern<'t>> {
    pub fields: Vec<(NameRef<'t>, P)>,
    /// it ends in `..`
    pub rest: bool,
}

impl<'t, P> From<Vec<(NameRef<'t>, P)>> for RecordPattern<'t, P> {
    fn from(fields: Vec<(NameRef<'t>, P)>) -> RecordPattern<'t, P> {
        let rest = false;
        RecordPattern { fields, rest }
    }
}

impl RecordPattern<'_> {
    fn depth(&self) -> u32 {
        self.fields.iter().map(|f| f.1.depth).max().unwrap_or(0)
    }

    fn apart(self) -> (Labels, Vec<TuplePat>) {
        let (written, parts) = self.fields.into_iter().map(|(l, p)| (l.tok(), p.p)).unzip();
        let rest = self.rest;
        (Labels { written, rest }, parts)
    }
}

/// `φ ↦ e`; `at` is the formula's own place.
#[derive(Debug)]
pub struct Face<'t> {
    pub cof: Cof<'t>,
    pub at: Span,
    pub body: Node,
}

/// `φ ↦ j. u`
#[derive(Debug)]
pub struct Tube<'t> {
    pub cof: Cof<'t>,
    pub at: Span,
    pub dim: Var<'t>,
    pub body: Node,
}

/// What `let` binds.
#[derive(Debug)]
pub enum LetBind<'t> {
    /// `let x` (a name: antt's `let` takes no `_`)
    Name(Var<'t>),
    /// `let instance x`
    Instance(Var<'t>),
    /// the variable of [`Var::gives`], which is used in no other way
    Arguments(Var<'t>),
    /// `let (p , q)`: the components of an irrefutable tuple pattern
    Tuple(Vec<TuplePattern<'t>>),
    /// `let record { x = p ; y = q }`: each field's label as written, and its part
    Record(RecordPattern<'t>),
}

/// `let p : A = e in b`: fields, so that the value and the body cannot be swapped unseen.
#[derive(Debug)]
pub struct Let<'t> {
    pub pat: LetBind<'t>,
    pub ty: Option<Node>,
    pub value: Node,
    pub body: Node,
}

/// `coe r s (i. A) a`; the parts of `fcoe` and `tcoe` too
#[derive(Debug)]
pub struct Coe<'t> {
    pub from: Node,
    pub to: Node,
    pub dim: Var<'t>,
    pub line: Node,
    pub body: Node,
}

/// `hcom r s a [ φ ↦ j. u | … ]`
#[derive(Debug)]
pub struct Hcom<'t> {
    pub from: Node,
    pub to: Node,
    pub cap: Node,
    pub tubes: Vec<Tube<'t>>,
}

/// `com r s (i. A) a [ φ ↦ j. u | … ]`
#[derive(Debug)]
pub struct Com<'t> {
    pub from: Node,
    pub to: Node,
    pub dim: Var<'t>,
    pub line: Node,
    pub cap: Node,
    pub tubes: Vec<Tube<'t>>,
}

/// One case of an `elim`: `c p̄ ↦ body`.
#[derive(Debug)]
pub struct Case<'t> {
    pub con: PatHead<'t>,
    /// where the constructor's name stands
    pub at: Span,
    pub pats: Vec<ArgPat<'t>>,
    pub body: Node,
}

/// A clause's left side.
#[derive(Debug)]
pub enum Lhs<'t> {
    /// `f = e`
    Alias,
    /// `f p̄ = e`: one pattern per argument place, and the places of `f`'s name parts. The head goes
    /// in as places, never as a node: in antt's own files they are where this clause writes the
    /// name; a front end whose clauses do not repeat the head gives the places in the function's
    /// header, the same for every clause (nothing reads them but the session's check that they are
    /// places, [`NameTable::is_a_place`], and the key of the group's record, which holds where a host put each thing)
    Patterns {
        pats: Vec<ArgPat<'t>>,
        head_parts: Vec<Span>,
    },
}

/// One name of an `open`'s list: `f`, or `f as h`.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct Opened<'t> {
    /// the field's name in its record
    pub field: NameRef<'t>,
    /// the name that the field gets where the `open` stands: the same occurrence where there is no `as`
    pub name: NameRef<'t>,
}

/// A field that is opened under its own name.
impl<'t> From<NameRef<'t>> for Opened<'t> {
    fn from(name: NameRef<'t>) -> Opened<'t> {
        Opened { field: name, name }
    }
}

/// A `where`-bound function of a clause, closed ([`Group::where_function`]). (From a text also an `open` line of the block.)
#[must_use = "a where-function that no clause takes is not part of the group"]
#[derive(Debug)]
pub struct WhereFunction<'t> {
    group: Scoped,
    /// how deep `where` blocks nest in it, itself included
    depth: u32,
    /// the entry whose builder made its group
    entry: Identity,
    table: Mark<'t>,
}

impl WhereFunction<'_> {
    pub(crate) fn scoped(&self) -> &Scoped {
        &self.group
    }

    /// Of an `open` line: the fixities that its names have got.
    pub(crate) fn with_fixities(mut self, fixities: Vec<(TokIx, Fixity)>) -> Self {
        self.group.fixities = fixities;
        self
    }

    /// Of an `open` line: its list.
    pub(crate) fn listed(&mut self) -> &mut [OpenedName] {
        match &mut self.group.kind {
            ScopedKind::Open { names, .. } => names,
            _ => &mut [],
        }
    }
}

/// The parameters of an enclosing `module _` block, built once ([`Group::module_header`]) and given to
/// every group of the block's body. Those groups are submitted one after another: the session refuses one that enters the block again,
/// after a group outside it or under other blocks than before.
#[must_use = "a module header no group is given stands around nothing"]
#[derive(Debug)]
pub struct Module<'t> {
    id: ModuleId,
    nlevels: u32,
    tele: Ast,
    binders: Vec<Binder>,
    /// the entry whose builder made its header's group
    entry: Identity,
    table: Mark<'t>,
}

impl Module<'_> {
    /// The tokens that name its parameters, in the parameters' order; `None` for a parameter without a name.
    pub(crate) fn parameter_names(&self) -> impl Iterator<Item = Option<TokIx>> + '_ {
        self.binders.iter().map(|b| b.name)
    }
}

/// A front end's bug: what it did, where in its source it was building, and the Rust call.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct Misuse {
    pub kind: MisuseKind,
    pub at: Span,
    pub caller: &'static std::panic::Location<'static>,
}

/// What a front end did wrong.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum MisuseKind {
    /// a node made in another group
    OtherGroup,
    /// a `module _` block, a `where`-function or a member of a `mutual` block that a builder of
    /// another entry made (another [`crate::session::entry::Entry`], another module that a plug-in
    /// fills, another recording session)
    OtherEntry,
    /// this is not the group that the front end made: antt lent that one to a plug-in
    /// ([`crate::plugin::Scope::group`]), and found this one in its place when the plug-in
    /// returned. It is the plug-in's bug and not the front end's. `plugin` is that plug-in's
    /// [`crate::plugin::Plugin::describe`], and [`Misuse::at`] is the use that it was called for
    LeftByPlugin { plugin: Box<str> },
    /// nested deeper than the checker can follow: terms, patterns, cofibrations or levels past what
    /// its stack allows ([`DEPTH_BYTES`]), or `where` blocks in one another past
    /// [`WHERE_DEPTH_LIMIT`]. The one refusal that can be the front end's USER's doing
    TooDeep { limit: u32, of: Nested },
    /// the builder has no number left for a `module _` block: a limit of antt's
    NoNumberLeft,
    /// a shape the scoped tree does not have (what is wrong, in words)
    WrongShape(&'static str),
}

/// What nests too deep.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Nested {
    /// terms, patterns, cofibrations or levels
    Terms,
    /// `where` blocks in one another
    WhereBlocks,
}

impl std::fmt::Display for Misuse {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let place = if self.at == Span::default() {
            String::new()
        } else {
            format!(" at {} of its text", self.at.in_words())
        };
        let what = match &self.kind {
            MisuseKind::OtherGroup => {
                "a node made in another group was placed in this one".to_string()
            }
            MisuseKind::OtherEntry => {
                "a `mod _` block, a `where`-function or a member of a `mutual` block was put together with something that a builder of another entry made (another `Entry`, another module that a plug-in fills, or another recording session): make all of them with builders of one entry".to_string()
            }
            // (the front end built nothing amiss, the call is antt's own, and the place is the use's)
            MisuseKind::LeftByPlugin { plugin } => {
                return write!(
                    f,
                    "a plug-in ({plugin}), called for the use of its syntax at bytes {}..{} of the text, left this group in the place of the one that antt lent it, so this group cannot be closed and the front end must begin a new one: a bug in the plug-in, not in the front end",
                    self.at.start, self.at.end
                );
            }
            MisuseKind::TooDeep {
                limit,
                of: Nested::Terms,
            } => format!(
                "it is nested deeper than {limit} levels, more than the checker's stack can follow"
            ),
            MisuseKind::TooDeep {
                limit,
                of: Nested::WhereBlocks,
            } => format!("`where` blocks nest deeper than {limit} levels in one another"),
            MisuseKind::NoNumberLeft => format!(
                "this builder has no number left for a `mod _` block: {NUMBERS_FOR_BLOCKS}"
            ),
            MisuseKind::WrongShape(why) => (*why).to_string(),
        };
        let lead = if matches!(
            self.kind,
            MisuseKind::TooDeep { .. } | MisuseKind::NoNumberLeft
        ) {
            "the tree the front end built cannot be checked"
        } else {
            "the front end built a malformed tree"
        };
        write!(
            f,
            "{lead}{place}: {what} (the call at {}:{})",
            self.caller.file(),
            self.caller.line()
        )
    }
}

impl std::error::Error for Misuse {}

/// What mints groups: whose they are, the module-block numbers, and the depth a group may nest to.
/// Only [`crate::session::entry::Entry::builder`] makes one (for a front end's tests,
/// [`crate::session::entry::testing::RecordingSession::builder`]), with the stack budget the module
/// is checked under, a share of the entry's identity and a run of block numbers of its own: no two
/// builders of one entry give one number to a block that can be closed.
/// One builder serves a whole entry. `module _` blocks are numbered in the order their header groups
/// are BEGUN ([`Builder::module_group`]), from 0 in an entry's first builder, whatever other groups
/// are made between and whether or not a header is then closed: the number goes into cache keys, and
/// antt's own scope checker numbers blocks the same way.
#[derive(Debug)]
pub struct Builder<'t> {
    /// the entry that made it
    entry: Identity,
    next_module: u32,
    /// one past the last block number that it may give
    end: u32,
    max_depth: u32,
    /// whether the stack budget it was made with is a limited one
    limited: bool,
    /// whether a front end builds with it
    a_hosts: bool,
    table: Mark<'t>,
}

/// How many block numbers an entry's first builder has: a quarter of all. One builder serves a whole
/// entry, and a text is too short for as many blocks (under 2 GiB). The last number of a
/// builder's is kept for the blocks that it begins past the others, which never close.
const FIRST: u32 = 1 << 30;
/// How many each later builder has.
const LATER: u32 = 1 << 23;
pub(crate) const NUMBERS_FOR_BLOCKS: &str = "an entry's first builder numbers 2³⁰ − 1 blocks, each of the next 127 numbers 2²³ − 1, and a later one none; one builder serves a whole entry";

impl<'t> Builder<'t> {
    /// A builder whose entry is its own, shared with no other builder. antt's own scope checker makes
    /// one for each text that it reads, and the crate's tests make them.
    pub(crate) fn alone(stack: antt_terms::StackBudget) -> Builder<'t> {
        Builder {
            a_hosts: false,
            ..Builder::nth(stack, 0, Identity::new())
        }
    }

    /// The `nth` builder of `entry`, counted from 0, for groups that will be checked on a thread with
    /// this stack budget. An unlimited budget bounds nothing. The first 128 have block numbers. A
    /// later one has none: its every `module _` block is a misuse.
    pub(crate) fn nth(stack: antt_terms::StackBudget, nth: u32, entry: Identity) -> Builder<'t> {
        let (first, end) = match nth {
            0 => (0, FIRST),
            1..128 => (FIRST + (nth - 1) * LATER, FIRST + nth * LATER),
            _ => (u32::MAX - 1, u32::MAX),
        };
        let max_depth = if stack.is_limited() {
            let room = stack
                .bytes()
                .saturating_sub(antt_terms::StackBudget::MARGIN);
            u32::try_from(room / DEPTH_BYTES).unwrap_or(u32::MAX)
        } else {
            u32::MAX
        };
        Builder {
            entry,
            next_module: first,
            end,
            max_depth,
            limited: stack.is_limited(),
            a_hosts: true,
            table: PhantomData,
        }
    }

    /// The group of a `module _` block's HEADER, to be closed by [`Group::module_header`]: it is
    /// given the level names the header itself declares and NO enclosing blocks (every group of the
    /// body is given each enclosing block), and the block is given its NUMBER at this call.
    #[track_caller]
    pub fn module_group(&mut self, levels: &[NameRef<'t>]) -> Group<'t> {
        let mut g = self.group(levels, &[]);
        g.module_id = Some(ModuleId(self.next_module));
        if self.next_module + 1 == self.end {
            g.bad(MisuseKind::NoNumberLeft, Span::default());
        } else {
            self.next_module += 1;
        }
        g
    }

    /// As [`Builder::module_group`], for a named block, whose number says so ([`ModuleId::is_named`]).
    pub(crate) fn named_group(&mut self, levels: &[NameRef<'t>]) -> Group<'t> {
        let mut g = self.module_group(levels);
        g.module_id = (g.module_id).map(|it| ModuleId(it.0 + antt_tree::rows::Block::NAMED));
        g
    }

    /// As [`Builder::module_group`], for the `module` line: the block to whose parameters a `use` line gives arguments. It has a number of its own. An entry has at most one, however many modules it
    /// holds, and a group lists it first. The module takes these levels from this call on, whether or not a group comes to stand under the line.
    #[track_caller]
    pub fn module_line(&mut self, levels: &[NameRef<'t>]) -> Group<'t> {
        let mut g = self.group(levels, &[]);
        g.module_id = Some(ModuleId::OF_THE_LINE);
        use std::sync::atomic::Ordering::Relaxed;
        let line = levels.len() as u32 + 1;
        if (self.entry.0.0[1].compare_exchange(0, line, Relaxed, Relaxed)).is_err() {
            let what = "a second `mod … where` line for the whole module: an entry has one; make it once, and give it to each group under it";
            g.bad(MisuseKind::WrongShape(what), Span::default());
        }
        g
    }

    /// The entry that made it.
    pub(crate) fn entry(&self) -> &Identity {
        &self.entry
    }

    /// A new group, with its level parameter names (the enclosing modules' first, in order, then
    /// its own; none may be `+` or `⊔`, the signs of level expressions: [`crate::session::entry::Entry::submit`]
    /// rejects such a group) and the enclosing `module _` blocks, outermost first. Two groups are made otherwise:
    /// a `where`-bound function's takes its clause's group's level names, the very same `NameRef`s
    /// and not others of the same spelling ([`Group::clause`] compares them), and NO blocks (its
    /// clause's group lists them); a module header's is made by [`Builder::module_group`]. The groups of one block are submitted one after
    /// another ([`Module`]).
    ///
    /// The blocks' telescopes are copied into the group, by a recursion as deep as the deepest level,
    /// cofibration or pattern in them: call it with blocks only where there is stack for that. A
    /// block that a builder of another entry made is a misuse, and nothing of it is copied.
    ///
    /// A block whose names are another table's does not compile:
    /// ```compile_fail,E0521
    /// # use antt_elab::{names::{NameTable, branded}, span::Span};
    /// # use antt_elab::session::entry::testing::RecordingSession;
    /// # let x_name = antt_elab::names::Name::atom("x").unwrap();
    /// # let (at, stack) = (Span::new(0, 1), antt_terms::StackBudget::UNLIMITED);
    /// branded(|a| branded(|b| {
    ///     let (mut own, mut other) = (NameTable::new("x", a), NameTable::new("x", b));
    ///     let (level, theirs) = (own.name(&x_name, at).unwrap(), other.name(&x_name, at).unwrap());
    ///     let mut builder = RecordingSession::on_stack(stack).builder();
    ///     let header = RecordingSession::on_stack(stack).builder().module_group(&[theirs]);
    ///     let block = header.module_header(Vec::new(), at).unwrap();
    ///     builder.group(&[level], &[&block]);
    /// }));
    /// ```
    /// With a block of the same builder and table it does:
    /// ```
    /// # use antt_elab::{names::{NameTable, branded}, span::Span};
    /// # use antt_elab::session::entry::testing::RecordingSession;
    /// # let x_name = antt_elab::names::Name::atom("x").unwrap();
    /// # let (at, stack) = (Span::new(0, 1), antt_terms::StackBudget::UNLIMITED);
    /// # branded(|a| branded(|b| {
    /// #     let (mut own, mut other) = (NameTable::new("x", a), NameTable::new("x", b));
    /// #     let (level, theirs) = (own.name(&x_name, at).unwrap(), other.name(&x_name, at).unwrap());
    /// #     let mut builder = RecordingSession::on_stack(stack).builder();
    /// let header = builder.module_group(&[level]);
    /// #     let block = header.module_header(Vec::new(), at).unwrap();
    /// #     assert!(builder.group(&[level], &[&block]).misuse().is_none());
    /// # }));
    /// ```
    #[track_caller]
    pub fn group(&mut self, levels: &[NameRef<'t>], modules: &[&Module<'t>]) -> Group<'t> {
        let mut misuse = None;
        let mut ast = Ast::default();
        ast.set_tree(self.entry.next_arena());
        #[cfg(antt_second_reading)]
        crate::second_reading::begin_with_idle_nodes(&mut ast);
        let mut mods = Vec::with_capacity(modules.len());
        for m in modules {
            let inside = m.id == ModuleId::OF_THE_LINE && !mods.is_empty();
            if m.entry != self.entry || inside {
                misuse = Some(Misuse {
                    kind: match inside {
                        true => MisuseKind::WrongShape(
                            "the module's `mod … where` line is listed after another block: list it first",
                        ),
                        false => MisuseKind::OtherEntry,
                    },
                    at: Span::default(),
                    caller: std::panic::Location::caller(),
                });
                break;
            }
            let shift = ast.graft(&m.tele);
            let mut binders = m.binders.clone();
            for b in &mut binders {
                b.ty.0 += shift;
            }
            mods.push((m.id, binders, m.nlevels));
        }
        // (a module's telescope passed the limit when it was built)
        let depth = vec![0; ast.len()];
        Group {
            own: Identity::new(),
            entry: self.entry.clone(),
            ast,
            depth,
            max_depth: self.max_depth,
            limited: self.limited,
            a_hosts: self.a_hosts,
            lent: false,
            misuse,
            levels: levels.iter().map(|n| n.tok()).collect(),
            modules: mods,
            private: false,
            sealing: Sealing::default(),
            fixities: Vec::new(),
            opened: Vec::new(),
            clauses: Vec::new(),
            cons: Vec::new(),
            fields: Vec::new(),
            field_fixities: Vec::new(),
            field_public: Vec::new(),
            field_opened: Vec::new(),
            field_binders: Vec::new(),
            to_open: Vec::new(),
            where_depth: 0,
            module_id: None,
            floor: 0,
            hoisted: Vec::new(),
        }
    }
}

/// One declaration group being built: its arena and what its closer will need. A node that is placed nowhere is ignored. All its names are names of
/// one table. A former that is given a name of a second table does not compile:
/// ```compile_fail,E0521
/// # use antt_elab::{build::Var, names::{NameTable, branded}, span::Span};
/// # use antt_elab::session::entry::testing::RecordingSession;
/// # let x_name = antt_elab::names::Name::atom("x").unwrap();
/// # let (at, stack) = (Span::new(0, 1), antt_terms::StackBudget::UNLIMITED);
/// branded(|a| branded(|b| {
///     let (mut own, mut other) = (NameTable::new("x", a), NameTable::new("x", b));
///     let x = Var::named(&mut own, &x_name, at).unwrap();
///     let y = Var::named(&mut other, &x_name, at).unwrap();
///     let mut g = RecordingSession::on_stack(stack).builder().group(&[], &[]);
///     let _ = (g.local(x, at), g.local(y, at));
/// }));
/// ```
/// With both names of one table it does:
/// ```
/// # use antt_elab::{build::Var, names::{NameTable, branded}, span::Span};
/// # use antt_elab::session::entry::testing::RecordingSession;
/// # let x_name = antt_elab::names::Name::atom("x").unwrap();
/// # let (at, stack) = (Span::new(0, 1), antt_terms::StackBudget::UNLIMITED);
/// # branded(|a| branded(|b| {
/// #     let (mut own, mut other) = (NameTable::new("x", a), NameTable::new("x", b));
/// #     let x = Var::named(&mut own, &x_name, at).unwrap();
/// let y = Var::named(&mut own, &x_name, at).unwrap();
/// #     let mut g = RecordingSession::on_stack(stack).builder().group(&[], &[]);
/// #     let _ = (g.local(x, at), g.local(y, at));
/// # }));
/// ```
#[derive(Debug)]
pub struct Group<'t> {
    /// what tells it from every other group: each of its nodes holds a share
    own: Identity,
    /// the entry whose builder made it
    entry: Identity,
    ast: Ast,
    /// per node of `ast`, how deep it nests
    depth: Vec<u32>,
    max_depth: u32,
    /// whether its builder's stack budget is a limited one (the `where` cap holds only then)
    limited: bool,
    a_hosts: bool,
    /// whether antt's scope checker has it on loan from a front end ([`Group::lent`])
    lent: bool,
    misuse: Option<Misuse>,
    levels: Vec<TokIx>,
    modules: Vec<(ModuleId, Vec<Binder>, u32)>,
    private: bool,
    sealing: Sealing,
    fixities: Vec<(TokIx, Fixity)>,
    opened: Vec<crate::scope::OpenedHere>,
    clauses: Vec<Clause>,
    cons: Vec<ConDecl>,
    fields: Vec<(TokIx, TmRef)>,
    field_fixities: Vec<Option<Fixity>>,
    field_public: Vec<bool>,
    field_opened: Vec<Option<crate::scope::FieldLine>>,
    field_binders: Vec<TokIx>,
    /// [`Group::opens_under`]
    to_open: Vec<OpenedName>,
    /// how deep `where` blocks nest under this group's clauses
    where_depth: u32,
    /// the block's number, for a group begun as a module header ([`Builder::module_group`])
    module_id: Option<ModuleId>,
    /// no node with a lower number is placed ([`Group::raise_floor`]); 0 except while a plug-in is at work
    floor: u32,
    /// what [`Group::hoist`] was given and [`Group::hoisted`] has not taken
    hoisted: Vec<(Var<'t>, Span)>,
}

/// What a closer makes of a group; the parts given for another kind are a misuse.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Closing {
    Function,
    Data,
    Record,
    Other,
}

/// What a binder's type is, as far as the binder's kind depends on it ([`Group::sort_of`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum NodeSort {
    /// `𝕀`: the binder is an interval variable
    Interval,
    /// `𝔽`: the binder is a cofibration variable
    Cofibrations,
    /// `[φ]`: the binder is a proof of a cofibration
    Prf,
    /// anything else: a term variable
    Other,
}

/// What antt's own scope checker says when a former it called refused something: an internal
/// error of antt's, never the checked file's fault.
#[cold]
#[track_caller]
pub(crate) fn scope_checker_misused_the_builder(m: &Misuse) -> ! {
    panic!(
        "internal error in antt's scope checker (it misused the surface builder): {m}; this is a bug in antt, not in the file being checked: please report this with the file"
    )
}

/// THE SCOPE CHECKER'S DOORS: crate-private methods by which antt's own scope checker, which owns
/// a [`Builder`] and begins and ends every group through it, still writes a node straight into a
/// group's arena ("raw": without the public formers' checks) or hands one on as a reference. They
/// are temporary: the scope checker is being moved onto the public formers one kind of node at a
/// time, and the doors go when nothing uses them. A group they
/// wrote to is closed by a public closer (`function`, `data`, `record`, `module_header` …).
impl<'t> Group<'t> {
    /// The `module _` blocks that the group was begun in, outermost first, if a builder of `entry` made it.
    pub(crate) fn blocks_for(&self, entry: &Identity) -> Option<Vec<ModuleId>> {
        (self.entry == *entry).then(|| self.modules.iter().map(|(id, ..)| *id).collect())
    }

    /// Whether [`Group::set_pattern`] has marked it.
    pub(crate) fn is_a_pattern(&self) -> bool {
        self.sealing.pattern
    }

    /// The raw doors compute no depth. So they are for a group under the unlimited budget, as the scope
    /// checker's own builder has it, where no depth is ever compared, and for a group that a front end
    /// has lent to the scope checker, which probes the stack itself as it descends the text.
    #[track_caller]
    fn raw_door(&self) {
        assert!(
            !self.limited || self.lent,
            "the raw doors are for the unlimited budget, and for a group that is lent to the scope checker"
        );
    }

    /// Push a node as the scope checker made it. (Its depth is not computed, and is written as 0: the
    /// vector is kept the arena's length.)
    pub(crate) fn raw_push(&mut self, span: Span, tm: ast::Tm) -> TmRef {
        self.raw_door();
        let r = self.ast.push(span, tm);
        self.depth.push(0);
        r
    }

    /// The arena itself, for the operator resolver (which is lent it for a whole sequence) and the
    /// scope checker's in-place writes (one overwrite; a transient pattern's payload moved out when
    /// it is read back). Call [`Group::raw_synced`] after anything that may have pushed.
    pub(crate) fn raw_ast(&mut self) -> &mut Ast {
        self.raw_door();
        &mut self.ast
    }

    /// A node made by a former, as the raw reference the operator resolver still takes (and the one
    /// overwrite the scope checker makes). It goes through the public formers' own check that the node is this group's (a
    /// misuse otherwise, which the group's public closer returns).
    pub(crate) fn raw_take(&mut self, n: Node, at: Span) -> TmRef {
        self.take(n, at).0
    }

    /// [`Group::raw_take`] for a caller with no place of its own at hand: a misuse is said at the
    /// node's own place. Never inlined: it is reached from functions whose frame is paid once per
    /// level of a nested term.
    #[inline(never)]
    pub(crate) fn raw_take_here(&mut self, n: Node) -> TmRef {
        let at = self.place(&n);
        self.take(n, at).0
    }

    /// After [`Group::raw_ast`] was lent: the depth vector is the arena's length again.
    pub(crate) fn raw_synced(&mut self) {
        self.depth.resize(self.ast.len(), 0);
    }

    /// The faces of a restriction `A [ φ ↦ u | … ]`, for the operator resolver, which places the
    /// restriction itself: each face's binders are recorded and its body taken, as [`Group::sys`]
    /// does.
    pub(crate) fn raw_faces(&mut self, faces: Vec<Face<'t>>, at: Span) -> Vec<ast::Face> {
        self.faces(faces, at).0
    }

    /// A level argument `{ℓ}`, for the operator resolver, which places the application.
    pub(crate) fn raw_level(&mut self, l: Level, at: Span) -> ast::Level {
        self.sound(l.0.poisoned, at);
        l.0.l
    }

    /// A raw reference into this group's arena as a node a former can take. Two calls with one
    /// reference give two nodes: "placed once" is not checked across this door. Call
    /// [`Group::raw_synced`] first if the arena was lent.
    pub(crate) fn raw_node(&mut self, r: TmRef) -> Node {
        self.raw_door();
        debug_assert!(
            (r.0 as usize) < self.depth.len(),
            "a reference past the depth vector: call raw_synced after lending the arena"
        );
        Node {
            at: r,
            of: self.own.clone(),
        }
    }

    /// The node `r` as a cofibration, if it is one or is a variable. The node is not to be placed afterward.
    pub(crate) fn raw_cof(&mut self, r: TmRef) -> Option<Cof<'t>> {
        if let Tm::Head(Head::Local(x)) = self.ast.get(r) {
            return Some(Cof::of(ast::Cof::Var(*x), 0, false));
        }
        Some(Cof::of(
            self.ast.take_cof(r)?,
            self.depth[r.0 as usize],
            false,
        ))
    }

    /// The reference a node will be placed as, without placing it: to read the node in the arena
    /// before deciding which former takes it.
    pub(crate) fn raw_ref(&self, n: &Node) -> TmRef {
        assert!(n.of == self.own, "a node of another group");
        n.at
    }

    /// Take the group out of `self` to lend it to antt's scope checker, which writes through the
    /// raw doors, and leave a hollow one, which is another group: no node of the lent one is placed
    /// in it. What is written through the raw doors is not counted as nesting: the parser and the
    /// scope checker probe the stack themselves as they descend the text. The group's formers and
    /// closers hold whoever calls them meanwhile, a plug-in say, to the bounds that they hold the front
    /// end to. [`Group::returned`] undoes it.
    pub(crate) fn lent(&mut self) -> Group<'t> {
        let hollow = Group {
            own: Identity::new(),
            entry: self.entry.clone(),
            ast: Ast::default(),
            depth: Vec::new(),
            max_depth: 0,
            limited: false,
            a_hosts: false,
            lent: false,
            misuse: None,
            levels: Vec::new(),
            modules: Vec::new(),
            private: false,
            sealing: Sealing::default(),
            fixities: Vec::new(),
            opened: Vec::new(),
            clauses: Vec::new(),
            cons: Vec::new(),
            fields: Vec::new(),
            field_fixities: Vec::new(),
            field_public: Vec::new(),
            field_opened: Vec::new(),
            field_binders: Vec::new(),
            to_open: Vec::new(),
            where_depth: 0,
            module_id: None,
            floor: 0,
            hoisted: Vec::new(),
        };
        let mut group = std::mem::replace(self, hollow);
        group.lent = true;
        group
    }

    /// [`Ast::note`] of the group's arena.
    pub(crate) fn note(&mut self, said: Vec<crate::scope::PatternRead>) {
        self.ast.note(said);
    }

    /// Put back what [`Group::lent`] took.
    pub(crate) fn returned(&mut self, mut group: Group<'t>) {
        group.raw_synced();
        group.lent = false;
        *self = group;
    }

    /// How many nodes the group has, and [`Ast::made`] of those made since it had `from`.
    pub(crate) fn nodes(&self) -> u32 {
        self.ast.len() as u32
    }

    pub(crate) fn made(&mut self, from: u32, by: crate::ast::Maker) {
        self.ast.made(from, by);
    }

    /// [`Ast::made_for_no_text`] of the nodes made since the group had `from`.
    pub(crate) fn made_for_no_text(&mut self, from: u32) {
        self.ast.made_for_no_text(from as usize);
    }

    /// [`Group::constructor_ref`] of a text's name, which may be the module's whole path.
    pub(crate) fn constructor_written(
        &mut self,
        all: Vec<GlobalId>,
        whole: bool,
        at: Span,
    ) -> Node {
        let n = self.constructor_ref(all, at);
        if whole {
            self.ast.meant_from_outside(n.at);
        }
        n
    }

    pub(crate) fn stands_for_a_block(&mut self, n: &Node, at: Span) {
        let r = self.raw_ref(n);
        self.ast.stands_for_a_block(r, at);
    }

    pub(crate) fn is_misused(&self) -> bool {
        self.misuse.is_some()
    }

    /// The first misuse, taken off the group: what a plug-in did to the group is reported where it was
    /// called, as its fault, and the misuse comes off once no plug-in is at work in the group any
    /// more (`Scoper::syntax_use`). A host then goes on with its group. The scope checker lets its group go. The group has
    /// taken nothing since it held the misuse.
    pub(crate) fn take_misuse(&mut self) -> Option<Misuse> {
        self.misuse.take()
    }

    /// Whether `n` is a node of this group, made since it had `from` nodes.
    pub(crate) fn made_since(&self, n: &Node, from: u32) -> bool {
        n.of == self.own && from <= n.at.0 && (n.at.0 as usize) < self.depth.len()
    }

    /// The entry whose builder made it.
    pub(crate) fn entry(&self) -> &Identity {
        &self.entry
    }

    /// What tells it from every other group. A share that is kept over a call that is lent the group
    /// by `&mut` shows afterward whether the group in place is still the one that was lent.
    pub(crate) fn own(&self) -> &Identity {
        &self.own
    }

    /// The plug-in that describes itself as `plugin` left this group in the place of the one that it
    /// was lent for the use at `at`: it holds a misuse from now on, so that a host that is handed it
    /// does not close it. (A misuse that it holds already stays in the place of this one.)
    #[track_caller]
    pub(crate) fn left_by_a_plugin(&mut self, plugin: &str, at: Span) {
        self.bad(
            MisuseKind::LeftByPlugin {
                plugin: plugin.into(),
            },
            at,
        );
    }

    /// From now on place no node with a number below `floor`; returns what the floor was. While a
    /// plug-in builds the term for one use of its syntax, it places what was made since it was called
    /// and nothing older: a node of this group that it kept from an earlier use is not placed.
    pub(crate) fn raise_floor(&mut self, floor: u32) -> u32 {
        std::mem::replace(&mut self.floor, floor)
    }

    /// Whether a node is `𝕀`, `𝔽` or a `[φ]`, the three types that decide what kind of binder it
    /// gives: read BEFORE the node is moved into its binder. (A node of another group answers
    /// `Other`, and the former it is then given to refuses it.)
    pub(crate) fn sort_of(&self, n: &Node) -> NodeSort {
        if n.of != self.own || n.at.0 as usize >= self.depth.len() {
            return NodeSort::Other;
        }
        match self.ast.get(n.at) {
            Tm::I => NodeSort::Interval,
            Tm::F => NodeSort::Cofibrations,
            Tm::Prf(_) => NodeSort::Prf,
            _ => NodeSort::Other,
        }
    }

    /// The arena, to read what was built.
    pub(crate) fn raw_ast_ref(&self) -> &Ast {
        &self.ast
    }

    /// The group's level names as it was begun with them.
    pub(crate) fn raw_levels(&self) -> &[TokIx] {
        &self.levels
    }
}

#[cfg(test)]
impl WhereFunction<'_> {
    /// (tests) [`NameRef::of_any_table`].
    pub(crate) fn of_any_table<'u>(self) -> WhereFunction<'u> {
        WhereFunction {
            table: PhantomData,
            ..self
        }
    }
}

#[cfg(test)]
impl Builder<'_> {
    /// (tests) [`NameRef::of_any_table`].
    pub(crate) fn of_any_table<'u>(self) -> Builder<'u> {
        Builder {
            table: PhantomData,
            ..self
        }
    }
}

#[cfg(test)]
impl Group<'_> {
    /// (tests) [`NameRef::of_any_table`]. Nothing is hoisted in the group that comes back.
    pub(crate) fn of_any_table<'u>(self) -> Group<'u> {
        Group {
            hoisted: Vec::new(),
            ..self
        }
    }
}

impl Module<'_> {
    /// The block's number ([`Builder::module_group`] gave it).
    pub(crate) fn id(&self) -> ModuleId {
        self.id
    }

    /// Its number, and how many levels and terms it binds.
    pub(crate) fn counted(&self) -> (ModuleId, u32, u32) {
        (self.id, self.nlevels, self.binders.len() as u32)
    }

    /// (tests) [`NameRef::of_any_table`].
    #[cfg(test)]
    pub(crate) fn of_any_table<'u>(self) -> Module<'u> {
        Module {
            table: PhantomData,
            ..self
        }
    }
}

impl<'t> Group<'t> {
    /// The first misuse, if any.
    pub fn misuse(&self) -> Option<&Misuse> {
        self.misuse.as_ref()
    }

    #[track_caller]
    fn bad(&mut self, kind: MisuseKind, at: Span) {
        if self.misuse.is_none() {
            self.misuse = Some(Misuse {
                kind,
                at,
                caller: std::panic::Location::caller(),
            });
        }
    }

    /// Leave the variable `x` with the group for whoever will bind it, with a place of the caller's choosing.
    /// A plug-in cannot keep `x` in itself between calls of [`crate::plugin::Plugin::build`]: `build` is
    /// written for every `'t`, so `&self` can hold nothing that has `'t` in its type.
    pub fn hoist(&mut self, x: Var<'t>, at: Span) {
        self.hoisted.push((x, at));
    }

    /// Take what [`Group::hoist`] was given since the last call of this, in that order. What nobody has
    /// taken when the group is closed is dropped. The list is the group's: the host and every plug-in that
    /// builds into the group share it. One that asks for a term inside another's takes the list before it
    /// asks, and hoists it again after taking its own.
    pub fn hoisted(&mut self) -> Vec<(Var<'t>, Span)> {
        std::mem::take(&mut self.hoisted)
    }

    /// `x` is a name, not a written `_` (which has formers of its own: [`Blank`]).
    #[track_caller]
    fn named(&mut self, x: Var<'t>, at: Span) {
        self.no_blank(x.name, at);
    }

    #[track_caller]
    fn no_blank(&mut self, name: NameRef<'t>, at: Span) {
        if name.is_underscore() {
            self.bad(
                MisuseKind::WrongShape("a written `_` where a named binder is said"),
                at,
            );
        }
    }

    /// If `label` is true, `x`'s name is also a label, found by its spelling (`.f`, `{x = e}`) in a
    /// type, where binders have no id. So it must be written or given.
    #[track_caller]
    fn no_label(&mut self, x: Var<'t>, label: bool, at: Span) {
        if label && x.id.is_generated() {
            self.bad(
                MisuseKind::WrongShape(
                    "a record's field or an implicit binder needs a written or a given name (`Var::named`, `Var::given`): text finds these by their spelling, and a generated name has none",
                ),
                at,
            );
        }
    }

    /// `x` may name a telescope's binder of the kind `kind`. An instance binder is no `_`, since its argument could not be given.
    #[track_caller]
    fn names_a_binder(&mut self, x: Var<'t>, kind: BinderKind, at: Span) {
        self.no_label(x, kind.is_implicit(), at);
        if kind == BinderKind::Instance {
            self.named(x, at);
        }
    }

    /// A cofibration, level or pattern a poisoned group made stands for nothing: placing it is a
    /// misuse here too (it belongs to no group, so it can reach a clean one).
    #[track_caller]
    fn sound(&mut self, poisoned: bool, at: Span) {
        if poisoned {
            self.bad(
                MisuseKind::WrongShape(
                    "a cofibration, level or pattern made by a group that already held a misuse",
                ),
                at,
            );
        }
    }

    /// Where `n` stands in the front end's text (nowhere, for a node of another group: its number
    /// means nothing in this arena, and `take` refuses it next).
    fn place(&self, n: &Node) -> Span {
        if n.of == self.own && (n.at.0 as usize) < self.depth.len() {
            self.ast.span(n.at)
        } else {
            Span::default()
        }
    }

    /// The reference a placed node becomes, with its depth (a node of another group is a misuse;
    /// a placeholder stands in for it).
    #[track_caller]
    fn take(&mut self, n: Node, at: Span) -> (TmRef, u32) {
        let here = n.of == self.own && (n.at.0 as usize) < self.depth.len();
        if !here || n.at.0 < self.floor {
            self.bad(
                match here {
                    true => MisuseKind::WrongShape(
                        "a node was placed that was made before the plug-in was called for this use",
                    ),
                    false => MisuseKind::OtherGroup,
                },
                at,
            );
            let r = self.ast.push(at, Tm::Head(Head::Placeholder));
            self.depth.push(0);
            return (r, 0);
        }
        (n.at, self.depth[n.at.0 as usize])
    }

    /// One level more than `below`, refused past the limit.
    #[track_caller]
    fn deeper(&mut self, below: u32, at: Span) -> u32 {
        let d = below.saturating_add(1);
        if d > self.max_depth {
            self.bad(
                MisuseKind::TooDeep {
                    limit: self.max_depth,
                    of: Nested::Terms,
                },
                at,
            );
        }
        d
    }

    /// A new node over children of the given greatest depth.
    #[track_caller]
    fn node(&mut self, at: Span, tm: Tm, below: u32) -> Node {
        let d = self.deeper(below, at);
        // (once the group holds a misuse nothing is nested further: its closer will refuse it)
        let (tm, d) = if self.misuse.is_some() {
            (Tm::Head(Head::Placeholder), 1)
        } else {
            (tm, d)
        };
        let r = self.ast.push(at, tm);
        self.depth.push(d);
        Node {
            at: r,
            of: self.own.clone(),
        }
    }

    // ---------------------------------------------------------------- leaves

    /// A use of the variable `x`, at `at`: the place of the name as the front end's text has it.
    /// (No check reads the text there.) A use of a written `_` ([`Blank::var`]) is refused when the group is submitted: nothing can mention one.
    #[track_caller]
    pub fn local(&mut self, x: Var<'t>, at: Span) -> Node {
        self.node(at, Tm::Head(Head::Local(x.id)), 0)
    }

    /// A definition, sort, record or projection function already admitted. (Not a constructor: the
    /// session refuses a group that mentions one so. [`Group::constructor_ref`] is for those, a path
    /// constructor too.)
    #[track_caller]
    pub fn global(&mut self, g: GlobalId, at: Span) -> Node {
        self.node(at, Tm::Head(Head::global(g)), 0)
    }

    /// [`Group::global`] of an item to which `passes` is given for the parameters of its module's `module` line, before any that are written.
    #[track_caller]
    pub fn global_at(&mut self, g: GlobalId, passes: ast::Passes, at: Span) -> Node {
        self.node(at, Tm::Head(Head::Global(g, passes)), 0)
    }

    /// [`Group::global`] for an item of the module that this group belongs to, meant as other modules see it: inside the `module _` blocks
    /// that it was declared in it takes their level parameters and parameters as arguments, where [`Group::global`] stands for the item at the blocks' own
    /// variables. Outside those blocks the two elaborate alike; write [`Group::global`] there, which a tactic's list also knows.
    #[track_caller]
    pub fn global_from_outside(&mut self, g: GlobalId, at: Span) -> Node {
        self.node(at, Tm::Head(Head::FromOutside(g)), 0)
    }

    /// An overloaded constructor name: every constructor so named in scope, in any order (the session checks that
    /// each is a constructor's row, and that no two are of one data type; the elaborator picks by the
    /// type checked against).
    #[track_caller]
    pub fn constructor_ref(&mut self, candidates: Vec<GlobalId>, at: Span) -> Node {
        if candidates.is_empty() {
            self.bad(
                MisuseKind::WrongShape("a constructor with no candidates"),
                at,
            );
        }
        self.node(at, Tm::Head(Head::Con(candidates)), 0)
    }

    /// A member of this group that is not admitted yet (the function in its own clauses, a sibling
    /// of a mutual block, a sort or an earlier constructor in a constructor's type), by the
    /// occurrence that declares it. Every mention is made from the SAME `NameRef`, the declaring
    /// occurrence's: a mention binds nothing, and the elaborator finds the member by that
    /// occurrence. (Likewise [`Group::where_ref`], [`PatHead::Sibling`], [`OpHead::Sibling`],
    /// [`OpHead::Where`] and an opened field's name.)
    #[track_caller]
    pub fn sibling(&mut self, member: impl Into<Declaring<'t>>, at: Span) -> Node {
        self.node(at, Tm::Head(Head::Sibling(member.into().0)), 0)
    }

    /// A `where`-bound function of the clause this stands in, by the `NameRef` that declares it under
    /// that clause.
    #[track_caller]
    pub fn where_ref(&mut self, f: impl Into<Declaring<'t>>, at: Span) -> Node {
        self.node(at, Tm::Head(Head::Where(f.into().0)), 0)
    }

    /// The clauses so far are dropped, with their nodes, which are those since the group had `from`. The scope checker's refusal of one is the function's body.
    pub(crate) fn refused_for_a_body(&mut self, from: u32, refusal: crate::scope::ScopeError) {
        let at = refusal.span;
        self.clauses.clear();
        self.hoisted.clear();
        self.ast.truncate(from as usize);
        self.depth.truncate(from as usize);
        let body = self.refused(refusal);
        self.clause(Lhs::Alias, body, Vec::new(), at);
    }

    /// A copy of the function `name : ty`, whose group had `nodes` when `ty` was made, with the left sides `left`. The clause at `at` has the block `where_`, and a refusal for
    /// its right side. For each other right side stands a hole of no width, which leaves no goal.
    pub(crate) fn cut(
        &self,
        (name, ty, nodes): (TokIx, TmRef, u32),
        left: Vec<(ClauseLhs, Span)>,
        (at, mut where_, refusal): (Span, Vec<Scoped>, &crate::scope::ScopeError),
    ) -> Scoped {
        let mut ast = self.ast.up_to(nodes as usize);
        let (name_of_it, contents) = (None, None);
        let hole = Tm::Head(Head::Hole {
            name: name_of_it,
            contents,
        });
        let clause = |(lhs, span): (ClauseLhs, Span)| {
            let (body, where_) = match span == at {
                true => (
                    ast.push(refusal.span, Tm::Refused(Box::new(refusal.clone()))),
                    std::mem::take(&mut where_),
                ),
                false => (
                    ast.push(Span::at(span.end as usize), hole.clone()),
                    Vec::new(),
                ),
            };
            Clause {
                span,
                lhs,
                body,
                where_,
            }
        };
        let clauses = left.into_iter().map(clause).collect();
        self.a_part(ast, ScopedKind::Function { name, ty, clauses })
    }

    /// A group that is cut from this one.
    fn a_part(&self, ast: Ast, kind: ScopedKind) -> Scoped {
        let mut part = Scoped {
            ast,
            kind,
            private: true,
            sealing: Sealing::default(),
            levels: self.levels.clone(),
            modules: self.modules.clone(),
            fixities: Vec::new(),
            opened: self.opened.clone(),
        };
        let roots = part.roots();
        part.ast.forget_what_was_dropped(roots, self.a_hosts);
        part
    }

    /// Text that the scope checker refused, to stand as a probe's contents ([`Tm::Refused`]).
    #[track_caller]
    pub(crate) fn refused(&mut self, refusal: crate::scope::ScopeError) -> Node {
        let at = refusal.span;
        self.node(at, Tm::Refused(Box::new(refusal)), 0)
    }

    /// `?` / `?name` / `{! e !}`. A hole has a name or contents, and not both: no text writes that.
    #[track_caller]
    pub fn hole(&mut self, name: Option<NameRef<'t>>, contents: Option<Node>, at: Span) -> Node {
        if name.is_some() && contents.is_some() {
            self.bad(
                MisuseKind::WrongShape("a hole with both a name and contents"),
                at,
            );
        }
        let (contents, below) = match contents {
            Some(c) => {
                let (r, d) = self.take(c, at);
                (Some(r), d)
            }
            None => (None, 0),
        };
        self.node(
            at,
            Tm::Head(Head::Hole {
                name: name.map(|n| n.tok()),
                contents,
            }),
            below,
        )
    }

    /// `_` where a term stands.
    #[track_caller]
    pub fn placeholder(&mut self, at: Span) -> Node {
        self.node(at, Tm::Head(Head::Placeholder), 0)
    }

    /// A definition the elaborator derives for data sort `sort`.
    #[track_caller]
    pub fn derived(&mut self, sort: GlobalId, which: Derived, at: Span) -> Node {
        self.derived_at(sort, which, (false, Default::default()), at)
    }

    /// [`Group::derived`], meant as other modules see it, as [`Group::global_from_outside`] means an item: inside the `module _` blocks that `sort` was
    /// declared in it takes their level parameters and parameters as arguments. Outside those blocks the two elaborate alike; write [`Group::derived`] there.
    #[track_caller]
    pub fn derived_from_outside(&mut self, sort: GlobalId, which: Derived, at: Span) -> Node {
        self.derived_at(sort, which, (true, Default::default()), at)
    }

    #[track_caller]
    pub(crate) fn derived_at(
        &mut self,
        sort: GlobalId,
        which: Derived,
        (from_outside, passes): (bool, ast::Passes),
        at: Span,
    ) -> Node {
        let it = ast::DerivedFor {
            sort,
            which,
            from_outside,
            passes,
        };
        self.node(at, Tm::Head(Head::Derived(it.into())), 0)
    }

    /// `Type ℓ`
    #[track_caller]
    pub fn universe(&mut self, level: Level, at: Span) -> Node {
        self.sound(level.0.poisoned, at);
        self.node(at, Tm::Type(level.0.l), level.0.depth)
    }

    /// `𝕀`
    #[track_caller]
    pub fn interval(&mut self, at: Span) -> Node {
        self.node(at, Tm::I, 0)
    }

    /// `𝔽`
    #[track_caller]
    pub fn cofibrations(&mut self, at: Span) -> Node {
        self.node(at, Tm::F, 0)
    }

    /// `[φ]` standing as a type.
    #[track_caller]
    pub fn prf(&mut self, cof: Cof<'t>, at: Span) -> Node {
        self.sound(cof.0.poisoned, at);
        self.node(at, Tm::Prf(cof.0.c), cof.0.depth)
    }

    /// An interval expression where a term stands. `Dim::ZERO` and `Dim::ONE` are read as ends of the
    /// interval where a dimension is expected, and as the numbers 0 and 1 where a term is checked
    /// against a type (antt's own text writes the two alike). For the number alone: [`Group::numeral`].
    #[track_caller]
    pub fn dim(&mut self, d: Dim<'t>, at: Span) -> Node {
        self.node(at, Tm::Dim(d.0), 0)
    }

    /// The numeral written with the decimal `digits` (leading zeros are dropped), read by the type
    /// expected where it stands. It is always a number, `"0"` and `"1"` too: where a dimension is
    /// expected the elaborator refuses it (`TypeMismatch`). For an end of the interval: [`Group::dim`].
    /// Anything but one or more ASCII digits is a misuse.
    #[track_caller]
    pub fn numeral(&mut self, digits: &str, at: Span) -> Node {
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            self.bad(
                MisuseKind::WrongShape("a numeral that is not one or more decimal digits"),
                at,
            );
            return self.dim(Dim::ZERO, at);
        }
        let digits = match digits.trim_start_matches('0') {
            "" => "0",
            d => d,
        };
        self.node(at, Tm::Numeral(digits.into()), 0)
    }

    /// [`Group::numeral`] for a number that the host holds as an integer: the node that `numeral` makes of its decimal digits. Every `n` is accepted. For a number above
    /// `u128::MAX`, pass its digits to `numeral`.
    #[track_caller]
    pub fn numeral_of(&mut self, n: u128, at: Span) -> Node {
        self.node(at, Tm::Numeral(n.to_string().into()), 0)
    }

    /// `"…"`: the quoted text that spells `text`. Any text can be spelled (`antt_text::quoted::write`).
    #[track_caller]
    pub fn text(&mut self, text: &str, at: Span) -> Node {
        self.node(at, Tm::Text(antt_text::quoted::write(text).into()), 0)
    }

    /// `(φ)`: a cofibration where a term stands.
    #[track_caller]
    pub fn cof(&mut self, cof: Cof<'t>, at: Span) -> Node {
        self.sound(cof.0.poisoned, at);
        self.node(at, Tm::Cof(cof.0.c), cof.0.depth)
    }

    // ---------------------------------------------------------------- levels, cofibrations

    /// `ℓ + n`. (Sum a written chain `ℓ + m + n` yourself, into one node: the chain is flat text
    /// that can be longer than any stack, and antt's scope checker folds it the same way.)
    #[track_caller]
    pub fn level_plus(&mut self, l: Level, n: u64, at: Span) -> Level {
        let depth = self.deeper(l.0.depth, at);
        if self.misuse.is_some() {
            return Level::nothing();
        }
        Level::of(ast::Level::Plus(Box::new(l.0.l), n), depth, l.0.poisoned)
    }

    /// `ℓ ⊔ ℓ'`
    #[track_caller]
    pub fn level_max(&mut self, a: Level, b: Level, at: Span) -> Level {
        let depth = self.deeper(a.0.depth.max(b.0.depth), at);
        if self.misuse.is_some() {
            return Level::nothing();
        }
        let poisoned = a.0.poisoned || b.0.poisoned;
        Level::of(
            ast::Level::Max(Box::new(a.0.l), Box::new(b.0.l)),
            depth,
            poisoned,
        )
    }

    /// The level parameter number `k`, one of the group's own, is at least `least`, as in `{h ≥ ℓ + 1}`: it means its join with `least`. `least` names earlier parameters alone, and has no
    /// blank. Call it in rising order of `k`.
    #[track_caller]
    pub fn level_at_least(&mut self, k: u32, least: Level, at: Span) {
        self.sound(least.0.poisoned, at);
        if k < self.modules.iter().map(|it| it.2).sum() {
            let what = "`level_at_least` was called for a level parameter of a block around the group: call it on the block's header";
            self.bad(MisuseKind::WrongShape(what), at);
        }
        self.ast.bound_level(k, least.0.l);
    }

    /// `φ ∧ ψ`
    #[track_caller]
    pub fn cof_and(&mut self, a: Cof<'t>, b: Cof<'t>, at: Span) -> Cof<'t> {
        let depth = self.deeper(a.0.depth.max(b.0.depth), at);
        if self.misuse.is_some() {
            return Cof::nothing();
        }
        let (a, b) = (*a.0, *b.0);
        Cof::of(
            ast::Cof::And(Box::new(a.c), Box::new(b.c)),
            depth,
            a.poisoned || b.poisoned,
        )
    }

    /// `φ ∨ ψ`
    #[track_caller]
    pub fn cof_or(&mut self, a: Cof<'t>, b: Cof<'t>, at: Span) -> Cof<'t> {
        let depth = self.deeper(a.0.depth.max(b.0.depth), at);
        if self.misuse.is_some() {
            return Cof::nothing();
        }
        let (a, b) = (*a.0, *b.0);
        Cof::of(
            ast::Cof::Or(Box::new(a.c), Box::new(b.c)),
            depth,
            a.poisoned || b.poisoned,
        )
    }

    /// `∀ i. φ`
    #[track_caller]
    pub fn cof_forall(&mut self, i: Var<'t>, body: Cof<'t>, at: Span) -> Cof<'t> {
        self.named(i, at);
        let depth = self.deeper(body.0.depth, at);
        if self.misuse.is_some() {
            return Cof::nothing();
        }
        let body = *body.0;
        Cof::of(
            ast::Cof::Forall(i.tok(), Box::new(body.c)),
            depth,
            body.poisoned,
        )
    }

    // ---------------------------------------------------------------- formers that bind nothing

    /// `f e`, `f {x = e}`, `f ⦃x = e⦄` or `f {ℓ, …}`: one argument at a time. Each call nests one level over its
    /// function, so `f e₁ … eₙ` is n levels deep (as in antt's own tree); a run of projections
    /// likewise.
    #[track_caller]
    pub fn app(&mut self, f: Node, arg: Argument<'t>, at: Span) -> Node {
        let (f, df) = self.take(f, at);
        let (arg, da) = match arg {
            Argument::Explicit(a) => {
                let (a, d) = self.take(a, at);
                (Arg::Explicit(a), d)
            }
            Argument::Named(n, a) => {
                let (a, d) = self.take(a, at);
                (Arg::Named(label(n, false), a), d)
            }
            Argument::Instance(n, a) => {
                let (a, d) = self.take(a, at);
                (Arg::Named(label(n, true), a), d)
            }
            Argument::Levels(ls) => {
                if ls.is_empty() {
                    self.bad(MisuseKind::WrongShape("level arguments with no level"), at);
                }
                let poisoned = ls.iter().any(|l| l.0.poisoned);
                self.sound(poisoned, at);
                let d = ls.iter().map(|l| l.0.depth).max().unwrap_or(0);
                (Arg::Levels(ls.into_iter().map(|l| l.0.l).collect()), d)
            }
        };
        self.node(at, Tm::App(f, arg), df.max(da))
    }

    /// An operator application: its head, the place of each name part as written, and one argument
    /// per hole of its pattern, left to right (`None` for a hole a section leaves open).
    #[track_caller]
    pub fn op_app(
        &mut self,
        op: OpHead<'t>,
        parts: Vec<Span>,
        args: Vec<Option<Node>>,
        at: Span,
    ) -> Node {
        let mut below = 0;
        let op = match op {
            OpHead::Local(x) => Head::Local(x.id),
            OpHead::Global(g) => Head::global(g),
            OpHead::GlobalAt(g, passes) => Head::Global(g, passes),
            OpHead::Con(cs) => {
                if cs.is_empty() {
                    self.bad(
                        MisuseKind::WrongShape("a constructor with no candidates"),
                        at,
                    );
                }
                Head::Con(cs)
            }
            OpHead::Sibling(n) => Head::Sibling(n.tok()),
            OpHead::Where(n) => Head::Where(n.tok()),
            OpHead::ProjOf { of, field } => {
                let (of, d) = self.take(of, at);
                below = d;
                Head::ProjOf {
                    of,
                    field: field.tok(),
                }
            }
        };
        let mut out = Vec::with_capacity(args.len());
        for a in args {
            out.push(match a {
                Some(a) => {
                    let (a, d) = self.take(a, at);
                    below = below.max(d);
                    Some(a)
                }
                None => None,
            });
        }
        self.node(
            at,
            Tm::OpApp {
                op,
                parts,
                args: out,
            },
            below,
        )
    }

    /// `(e).f`. `field` is the name without its dot, minted at the place of the bare name
    /// ([`NameTable::name`] takes nothing else); a named hole's name likewise goes without its `?`.
    /// An opened name where a term stands is this, of the opened value built again at the use.
    #[track_caller]
    pub fn proj(&mut self, e: Node, field: NameRef<'t>, at: Span) -> Node {
        let (e, d) = self.take(e, at);
        self.node(at, Tm::Proj(e, field.tok()), d)
    }

    /// `(e).k`
    #[track_caller]
    pub fn proj_n(&mut self, e: Node, k: u32, at: Span) -> Node {
        let (e, d) = self.take(e, at);
        self.node(at, Tm::ProjN(e, k, crate::ast::Label::default()), d)
    }

    /// [`Self::proj_n`], for antt's scope checker: the token `label` wrote `k`.
    #[track_caller]
    pub(crate) fn proj_n_written(
        &mut self,
        e: Node,
        k: u32,
        label: crate::token::TokIx,
        at: Span,
    ) -> Node {
        let (e, d) = self.take(e, at);
        self.node(at, Tm::ProjN(e, k, crate::ast::Label(Some(label))), d)
    }

    /// A tuple, or a tuple pattern, has two components or more: `(e)` is `e` in brackets, and `()` is no text.
    #[track_caller]
    fn two_or_more(&mut self, components: usize, at: Span) {
        if components < 2 {
            self.bad(
                MisuseKind::WrongShape("a tuple, or a tuple pattern, of fewer than two components: give one component as itself"),
                at,
            );
        }
    }

    #[track_caller]
    fn take_all(&mut self, es: Vec<Node>, at: Span) -> (Vec<TmRef>, u32) {
        let mut below = 0;
        let mut out = Vec::with_capacity(es.len());
        for e in es {
            let (e, d) = self.take(e, at);
            below = below.max(d);
            out.push(e);
        }
        (out, below)
    }

    /// `(e , e' , …)`: two components or more.
    #[track_caller]
    pub fn tuple(&mut self, es: Vec<Node>, at: Span) -> Node {
        self.two_or_more(es.len(), at);
        let (es, d) = self.take_all(es, at);
        self.node(at, Tm::Tuple(es), d)
    }

    /// `record { f = e ; … }`: each field's name as written, and its value.
    #[track_caller]
    pub fn record_lit(&mut self, fields: Vec<(NameRef<'t>, Node)>, at: Span) -> Node {
        let (fields, below) = self.take_fields(fields, at);
        self.node(at, Tm::RecordLit(fields), below)
    }

    /// `record r { f = e ; … }`: the value `of`, with these fields given anew.
    #[track_caller]
    pub fn record_update(&mut self, of: Node, fields: Vec<(NameRef<'t>, Node)>, at: Span) -> Node {
        let (of, d) = self.take(of, at);
        let (fields, below) = self.take_fields(fields, at);
        self.node(at, Tm::RecordUpdate(of, fields), below.max(d))
    }

    #[track_caller]
    fn take_fields(
        &mut self,
        fields: Vec<(NameRef<'t>, Node)>,
        at: Span,
    ) -> (Vec<(crate::token::TokIx, TmRef)>, u32) {
        let (names, values): (Vec<_>, _) = fields.into_iter().map(|(n, e)| (n.tok(), e)).unzip();
        let (values, below) = self.take_all(values, at);
        (names.into_iter().zip(values).collect(), below)
    }

    #[track_caller]
    fn faces(&mut self, faces: Vec<Face<'t>>, at: Span) -> (Vec<ast::Face>, u32) {
        let mut below = 0;
        let mut out = Vec::with_capacity(faces.len());
        for f in faces {
            self.sound(f.cof.0.poisoned, f.at);
            let (body, d) = self.take(f.body, at);
            below = below.max(d).max(f.cof.0.depth);
            out.push(ast::Face {
                cof: f.cof.0.c,
                cof_span: f.at,
                body,
            });
        }
        (out, below)
    }

    #[track_caller]
    fn tubes(&mut self, tubes: Vec<Tube<'t>>, at: Span) -> (Vec<ast::Tube>, u32) {
        let mut below = 0;
        let mut out = Vec::with_capacity(tubes.len());
        for t in tubes {
            self.sound(t.cof.0.poisoned, t.at);
            let (body, d) = self.take(t.body, at);
            below = below.max(d).max(t.cof.0.depth);
            out.push(ast::Tube {
                cof: t.cof.0.c,
                cof_span: t.at,
                dim: t.dim.tok(),
                body,
            });
        }
        (out, below)
    }

    /// A system standing alone: a partial element.
    #[track_caller]
    pub fn sys(&mut self, faces: Vec<Face<'t>>, at: Span) -> Node {
        let (fs, d) = self.faces(faces, at);
        self.node(at, Tm::Sys(fs), d)
    }

    /// `A [ φ ↦ u | … ]`: the cubical subtype.
    #[track_caller]
    pub fn sub(&mut self, ty: Node, faces: Vec<Face<'t>>, at: Span) -> Node {
        let (ty, dt) = self.take(ty, at);
        let (fs, d) = self.faces(faces, at);
        self.node(at, Tm::Sub(ty, fs), d.max(dt))
    }

    /// `in_s e`
    #[track_caller]
    pub fn in_s(&mut self, e: Node, at: Span) -> Node {
        let (e, d) = self.take(e, at);
        self.node(at, Tm::InS(e), d)
    }

    /// `out_s e`
    #[track_caller]
    pub fn out_s(&mut self, e: Node, at: Span) -> Node {
        let (e, d) = self.take(e, at);
        self.node(at, Tm::OutS(e), d)
    }

    /// `V r A B e`: the parts in the order written.
    #[track_caller]
    pub fn v(&mut self, parts: [Node; 4], at: Span) -> Node {
        // (no closure: `#[track_caller]` does not pass through one)
        let [a, b, c, d] = parts;
        let (a, da) = self.take(a, at);
        let (b, db) = self.take(b, at);
        let (c, dc) = self.take(c, at);
        let (d, dd) = self.take(d, at);
        let below = da.max(db).max(dc).max(dd);
        self.node(at, Tm::V([a, b, c, d]), below)
    }

    /// `vin r a b`: the parts in the order written.
    #[track_caller]
    pub fn vin(&mut self, parts: [Node; 3], at: Span) -> Node {
        // (no closure: `#[track_caller]` does not pass through one)
        let [a, b, c] = parts;
        let (a, da) = self.take(a, at);
        let (b, db) = self.take(b, at);
        let (c, dc) = self.take(c, at);
        let below = da.max(db).max(dc);
        self.node(at, Tm::Vin([a, b, c]), below)
    }

    /// `vproj r v e`: the parts in the order written.
    #[track_caller]
    pub fn vproj(&mut self, parts: [Node; 3], at: Span) -> Node {
        // (no closure: `#[track_caller]` does not pass through one)
        let [a, b, c] = parts;
        let (a, da) = self.take(a, at);
        let (b, db) = self.take(b, at);
        let (c, dc) = self.take(c, at);
        let below = da.max(db).max(dc);
        self.node(at, Tm::Vproj([a, b, c]), below)
    }

    /// A call of a tactic ([`crate::tactic`]): the tactic's row, which of its shapes the call has, where its name stands (`at` if
    /// it stands in no text), and an argument for each place of the shape that is no word, in order. An argument at a list's
    /// place is one entry or a [`Group::tuple`] of two entries or more, each perhaps a [`Group::back`]. (The session checks that the row is a
    /// tactic's, that it has the shape, and that the arguments are as many as the shape takes.)
    #[track_caller]
    pub fn tactic(
        &mut self,
        tactic: GlobalId,
        shape: usize,
        name_at: Span,
        args: Vec<Node>,
        at: Span,
    ) -> Node {
        self.tactic_with(tactic, shape, name_at, args, Vec::new(), at)
    }

    /// [`Group::tactic`], for a call that gives options ([`crate::tactic::Opt`]): for each, in the order in which the call is to be written, which of the
    /// tactic's options it is, counted from 0, and the number. (The session checks that the tactic has each, and that none is given twice.)
    #[track_caller]
    pub fn tactic_with(
        &mut self,
        tactic: GlobalId,
        shape: usize,
        name_at: Span,
        args: Vec<Node>,
        options: Vec<(usize, u64)>,
        at: Span,
    ) -> Node {
        let (args, d) = self.take_all(args, at);
        let shape = u32::try_from(shape).unwrap_or(u32::MAX);
        let options = (options.into_iter())
            .map(|(which, n)| (u32::try_from(which).unwrap_or(u32::MAX), n))
            .collect();
        self.node(
            at,
            Tm::Tactic {
                tactic,
                shape,
                name_at,
                args,
                options,
                own: None,
            },
            d,
        )
    }

    /// `call`, a call of a tactic, with `set` as the set that the tactic names for itself ([`crate::tactic::Tactic::its_own_set`]).
    #[track_caller]
    pub fn with_its_own_set(&mut self, call: Node, set: GlobalId, at: Span) -> Node {
        let from = self.depth.len() as u32;
        let set = self.global(set, at).at;
        self.made_for_no_text(from);
        match self.ast.get(call.at).clone() {
            Tm::Tactic {
                tactic,
                shape,
                name_at,
                args,
                options,
                own: None,
            } => {
                let own = Some(set);
                let with = Tm::Tactic {
                    tactic,
                    shape,
                    name_at,
                    args,
                    options,
                    own,
                };
                self.ast.replace(call.at, with);
            }
            _ => self.bad(
                MisuseKind::WrongShape(
                    "only a call of a tactic has a set of its own, and one at most",
                ),
                at,
            ),
        }
        call
    }

    /// `← e`: an entry of a tactic's list, taken the other way.
    #[track_caller]
    pub fn back(&mut self, e: Node, at: Span) -> Node {
        let (e, d) = self.take(e, at);
        self.node(at, Tm::Back(e), d)
    }

    // ---------------------------------------------------------------- formers that bind

    #[track_caller]
    fn binders(&mut self, binds: Vec<Bind<'t>>, at: Span) -> (Vec<Binder>, u32) {
        let mut below = 0;
        let mut out: Vec<Binder> = Vec::with_capacity(binds.len());
        for b in binds {
            match b {
                Bind::Named { name, kind, ty } => {
                    if kind == BinderKind::Cof {
                        self.bad(
                            MisuseKind::WrongShape(
                                "a named binder of kind `Cof` (a `[φ]` binds no name: `Bind::Domain`)",
                            ),
                            at,
                        );
                    }
                    self.names_a_binder(name, kind, at);
                    let (ty, d) = self.take(ty, at);
                    below = below.max(d);
                    out.push(Binder {
                        name: Some(name.tok()),
                        marker: None,
                        kind,
                        ty,
                        repeats: false,
                    });
                }
                Bind::Again { name } => match out.last() {
                    Some(prev) if prev.name.is_some() => {
                        let (kind, ty) = (prev.kind, prev.ty);
                        self.names_a_binder(name, kind, at);
                        out.push(Binder {
                            name: Some(name.tok()),
                            marker: None,
                            kind,
                            ty,
                            repeats: true,
                        });
                    }
                    _ => self.bad(
                        MisuseKind::WrongShape(
                            "`Bind::Again` (the `y` of `(x y : A)`) with no named binder before it",
                        ),
                        at,
                    ),
                },
                Bind::Domain { kind, ty, marker } => {
                    // (an implicit argument is given, matched and inferred by its name; in a
                    // signature's telescope the elaborator would take this one for an explicit
                    // argument without a word)
                    if kind.is_implicit() {
                        self.bad(
                            MisuseKind::WrongShape(
                                "an implicit binder with no name (`Bind::Domain` of kind `Implicit` or `Instance`)",
                            ),
                            at,
                        );
                    }
                    let proof = self.sort_of(&ty) == NodeSort::Prf;
                    let (ty, d) = self.take(ty, at);
                    // (the elaborator reads the domain's own sort, and would take this one for an
                    // ordinary argument without a word; after `take`, whose refusal of another
                    // group's node comes first)
                    if kind == BinderKind::Cof && !proof {
                        self.bad(
                            MisuseKind::WrongShape(
                                "a binder of kind `Cof` whose type is no `[φ]` (`Group::prf` makes one; another type takes the kind `Explicit`)",
                            ),
                            at,
                        );
                    }
                    below = below.max(d);
                    out.push(Binder {
                        name: None,
                        marker: Some(marker),
                        kind,
                        ty,
                        repeats: false,
                    });
                }
            }
        }
        (out, below)
    }

    /// `(x : A) … → B`
    // (This former, `lam`, `let_` and `tuple_tuple` are never inlined: a front end calls them
    // from the function it descends a nested term in, whose frame is paid once per level.)
    #[inline(never)]
    #[track_caller]
    pub fn pi(&mut self, binds: Vec<Bind<'t>>, cod: Node, at: Span) -> Node {
        if binds.is_empty() {
            self.bad(MisuseKind::WrongShape("a function type with no binder"), at);
        }
        let (bs, d) = self.binders(binds, at);
        let (cod, dc) = self.take(cod, at);
        self.node(at, Tm::Pi(bs, cod), d.max(dc))
    }

    /// `(a : A) × B × …`: flat, two components or more, the last a binder like the others, none
    /// `Implicit`.
    #[track_caller]
    pub fn times(&mut self, binds: Vec<Bind<'t>>, at: Span) -> Node {
        if binds.len() < 2 {
            self.bad(
                MisuseKind::WrongShape("a product of fewer than two components"),
                at,
            );
        }
        // (a product has no implicit components; the elaborator would not look at the kind)
        let implicit = |b: &Bind<'t>| matches!(b, Bind::Named { kind, .. } if kind.is_implicit());
        if binds.iter().any(implicit) {
            self.bad(
                MisuseKind::WrongShape("an implicit component of a product"),
                at,
            );
        }
        // (A component's name is a binder and no label: components are projected by `.0`, `.1`. So it may be generated.)
        let (bs, d) = self.binders(binds, at);
        self.node(at, Tm::Times(bs), d)
    }

    /// `record { f : A ; g : B f }`: a record type with no name. Each field's name is its label, so it is written or given, and binds the field in
    /// the types of the later fields. With no field it is the unit type. The labels `0`, `1`, … are said by [`Group::times`].
    #[track_caller]
    pub fn record_type(&mut self, fields: Vec<(Var<'t>, Node)>, at: Span) -> Node {
        (fields.iter()).for_each(|(name, _)| self.no_label(*name, true, at));
        let fields = fields.into_iter().map(|(x, ty)| (x.name, x, ty));
        self.record_type_as(fields.collect(), at)
    }

    /// `record { f as x : A ; g as y : B x }`: [`Group::record_type`], each field with its label and, apart from it, the variable that binds the field in the types of the later ones.
    #[track_caller]
    pub fn record_type_as(&mut self, fields: Vec<(NameRef<'t>, Var<'t>, Node)>, at: Span) -> Node {
        let (mut binds, mut labels) = (Vec::with_capacity(fields.len()), Vec::new());
        for (label, name, ty) in fields {
            self.named(name, at);
            self.no_blank(label, at);
            labels.push(label.tok());
            let kind = BinderKind::Explicit;
            binds.push(Bind::Named { name, kind, ty });
        }
        let (bs, d) = self.binders(binds, at);
        self.node(at, Tm::RecTy(bs, labels), d)
    }

    /// `(ī : 𝕀) → A [sys]`: the extension type.
    #[track_caller]
    pub fn ext(&mut self, dims: Vec<Var<'t>>, ty: Node, faces: Vec<Face<'t>>, at: Span) -> Node {
        if dims.is_empty() {
            self.bad(
                MisuseKind::WrongShape("an extension type with no dimension"),
                at,
            );
        }
        let (ty, dt) = self.take(ty, at);
        let (fs, d) = self.faces(faces, at);
        self.node(
            at,
            Tm::Ext(dims.into_iter().map(Var::tok).collect(), ty, fs),
            d.max(dt),
        )
    }

    /// `λ b̄. body`: the binders left to right, the first outermost. Each binder, or group with one type, gets a node of its own, so that it can wait by itself.
    #[inline(never)]
    #[track_caller]
    pub fn lam(&mut self, binds: Vec<LamBind<'t>>, body: Node, at: Span) -> Node {
        if binds.is_empty() {
            self.bad(MisuseKind::WrongShape("a λ with no binder"), at);
        }
        let mut below = 0;
        let mut out: Vec<LamBinder> = Vec::with_capacity(binds.len());
        for b in binds {
            let instance = matches!(b, LamBind::Instance { .. });
            match b {
                LamBind::Name(x) => {
                    self.named(x, at);
                    out.push(LamBinder::Name(x.tok()));
                }
                LamBind::Anon(x) => {
                    out.push(LamBinder::Anon(x.0.tok()));
                }
                LamBind::Implicit { field, name } | LamBind::Instance { field, name } => {
                    self.named(name, at);
                    out.push(LamBinder::Implicit {
                        field: label(field, instance),
                        name: name.tok(),
                    });
                }
                LamBind::Typed { name, ty } => {
                    let (ty, d) = self.take(ty, at);
                    below = below.max(d);
                    out.push(LamBinder::Typed {
                        name: name.tok(),
                        ty,
                        repeats: false,
                    });
                }
                LamBind::TypedAgain { name } => match out.last() {
                    Some(LamBinder::Typed { ty, .. }) => {
                        let ty = *ty;
                        out.push(LamBinder::Typed {
                            name: name.tok(),
                            ty,
                            repeats: true,
                        });
                    }
                    _ => self.bad(
                        MisuseKind::WrongShape("`LamBind::TypedAgain` (the `y` of `λ (x y : A)`) with no typed binder before it"),
                        at,
                    ),
                },
                LamBind::Tuple(ps) => {
                    self.two_or_more(ps.len(), at);
                    below = below.max(ps.iter().map(|p| p.depth).max().unwrap_or(0));
                    for p in &ps {
                        self.sound(p.poisoned, at);
                    }
                    out.push(LamBinder::Tuple(ps.into_iter().map(|p| p.p).collect()));
                }
                LamBind::Record(fields) => {
                    below = below.max(fields.depth());
                    let (labels, ps) = self.labeled_parts(fields, at);
                    out.push(LamBinder::Record(labels, ps));
                }
                LamBind::AnnotatedTuple(ps, ty) => {
                    self.two_or_more(ps.len(), at);
                    let (ty, d) = self.take(ty, at);
                    below = below.max(d);
                    below = below.max(ps.iter().map(|p| p.depth).max().unwrap_or(0));
                    for p in &ps {
                        self.sound(p.poisoned, at);
                    }
                    out.push(LamBinder::Annotated {
                        labels: None,
                        parts: ps.into_iter().map(|p| p.p).collect(),
                        ty,
                    });
                }
                LamBind::AnnotatedRecord(fields, ty) => {
                    let (ty, d) = self.take(ty, at);
                    below = below.max(d);
                    below = below.max(fields.depth());
                    let (labels, parts) = self.labeled_parts(fields, at);
                    out.push(LamBinder::Annotated {
                        labels: Some(labels),
                        parts,
                        ty,
                    });
                }
            }
        }
        let (mut body, mut depth) = self.take(body, at);
        let opens = |it: &LamBinder| !matches!(it, LamBinder::Typed { repeats: true, .. });
        loop {
            let last = out.split_off(out.iter().rposition(opens).unwrap_or(0));
            let made = self.node(at, Tm::Lam(last, body), below.max(depth));
            if out.is_empty() {
                return made;
            }
            self.ast.made_for_no_text(made.at.0 as usize);
            (body, depth) = self.take(made, at);
        }
    }

    /// `let p : A = e in b`
    #[inline(never)]
    #[track_caller]
    pub fn let_(&mut self, parts: Let<'t>, at: Span) -> Node {
        let mut below = 0;
        let pat = match parts.pat {
            LetBind::Name(x) => {
                self.named(x, at);
                LetPat::Name(x.tok())
            }
            LetBind::Instance(x) => {
                self.named(x, at);
                LetPat::Instance(x.tok())
            }
            LetBind::Arguments(x) => {
                self.named(x, at);
                LetPat::Arguments(x.tok())
            }
            LetBind::Tuple(ps) => {
                self.two_or_more(ps.len(), at);
                below = ps.iter().map(|p| p.depth).max().unwrap_or(0);
                for p in &ps {
                    self.sound(p.poisoned, at);
                }
                LetPat::Tuple(ps.into_iter().map(|p| p.p).collect())
            }
            LetBind::Record(fields) => {
                below = fields.depth();
                let (labels, ps) = self.labeled_parts(fields, at);
                LetPat::Record(labels, ps)
            }
        };
        let ty = match parts.ty {
            Some(t) => {
                let (t, d) = self.take(t, at);
                below = below.max(d);
                Some(t)
            }
            None => None,
        };
        let (val, dv) = self.take(parts.value, at);
        let (body, db) = self.take(parts.body, at);
        self.node(at, Tm::Let { pat, ty, val, body }, below.max(dv).max(db))
    }

    /// [`Self::let_`], below the implicit and instance binders of the λs with which `b` begins, since they can't stand under a `let`. For the `let` of [`Var::gives`].
    #[track_caller]
    pub fn let_below_implicits(&mut self, mut parts: Let<'t>, at: Span) -> Node {
        let implicit = |it: &&LamBinder| matches!(it, LamBinder::Implicit { .. });
        let ((mut body, mut depth), mut above) = (self.take(parts.body, at), Vec::new());
        while let Tm::Lam(binders, under) = self.ast.get(body)
            && let first @ 1.. = binders.iter().take_while(implicit).count()
        {
            let (mut binders, under, place) = (binders.clone(), *under, self.ast.span(body));
            let rest = binders.split_off(first);
            above.push((place, binders));
            body = match rest.is_empty() {
                true => under,
                false => self.node(place, Tm::Lam(rest, under), depth - 1).at,
            };
            depth = self.depth[body.0 as usize];
        }
        let of = self.own.clone();
        parts.body = Node { at: body, of };
        let mut made = self.let_(parts, at);
        for (place, binders) in above.into_iter().rev() {
            let (under, below) = self.take(made, place);
            made = self.node(place, Tm::Lam(binders, under), below);
        }
        made
    }

    /// `unfold ḡ in e` (spec §4.15): `e` is elaborated with each `g` unfolded, and the whole equals `e` only where they unfold. Each
    /// `g` comes with where an error about it is reported, and is what [`Group::unfold`] takes. There is one at least; one that is given twice stands once, as a text names each once.
    #[track_caller]
    pub fn unfold_in(&mut self, unfolding: Vec<(Span, GlobalId)>, body: Node, at: Span) -> Node {
        let unfolding = each_once(unfolding);
        if unfolding.is_empty() {
            self.bad(
                MisuseKind::WrongShape("`unfold … in` with nothing to unfold"),
                at,
            );
        }
        let (body, below) = self.take(body, at);
        self.node(at, Tm::Unfold(unfolding, body), below)
    }

    /// `coe r s (i. A) a`
    #[track_caller]
    pub fn coe(&mut self, parts: Coe<'t>, at: Span) -> Node {
        self.coercion(Coercion::Coe, parts, at)
    }

    /// `fcoe r s (i. X p̄ ē) a`: between the indices of a data type (spec §4.8)
    #[track_caller]
    pub fn fcoe(&mut self, parts: Coe<'t>, at: Span) -> Node {
        self.coercion(Coercion::Formal, parts, at)
    }

    /// `tcoe r s (i. X p̄) a`: along the parameters of a data type that has indices (spec §4.8)
    #[track_caller]
    pub fn tcoe(&mut self, parts: Coe<'t>, at: Span) -> Node {
        self.coercion(Coercion::Total, parts, at)
    }

    /// What [`Self::coe`], [`Self::fcoe`] and [`Self::tcoe`] make, by its `kind`.
    #[track_caller]
    pub(crate) fn coercion(&mut self, kind: Coercion, parts: Coe<'t>, at: Span) -> Node {
        let (r, d1) = self.take(parts.from, at);
        let (s, d2) = self.take(parts.to, at);
        let (line, d3) = self.take(parts.line, at);
        let (body, d4) = self.take(parts.body, at);
        self.node(
            at,
            Tm::Coe {
                kind,
                r,
                s,
                dim: parts.dim.tok(),
                line,
                body,
            },
            d1.max(d2).max(d3).max(d4),
        )
    }

    /// `hcom r s a [ φ ↦ j. u | … ]`
    #[track_caller]
    pub fn hcom(&mut self, parts: Hcom<'t>, at: Span) -> Node {
        let (r, d1) = self.take(parts.from, at);
        let (s, d2) = self.take(parts.to, at);
        let (cap, d3) = self.take(parts.cap, at);
        let (tubes, d4) = self.tubes(parts.tubes, at);
        self.node(
            at,
            Tm::Hcom { r, s, cap, tubes },
            d1.max(d2).max(d3).max(d4),
        )
    }

    /// `com r s (i. A) a [ φ ↦ j. u | … ]`
    #[track_caller]
    pub fn com(&mut self, parts: Com<'t>, at: Span) -> Node {
        let (r, d1) = self.take(parts.from, at);
        let (s, d2) = self.take(parts.to, at);
        let (line, d3) = self.take(parts.line, at);
        let (cap, d4) = self.take(parts.cap, at);
        let (tubes, d5) = self.tubes(parts.tubes, at);
        self.node(
            at,
            Tm::Com {
                r,
                s,
                dim: parts.dim.tok(),
                line,
                cap,
                tubes,
            },
            d1.max(d2).max(d3).max(d4).max(d5),
        )
    }

    /// `elim e with motives [ cases ]` (a function's clauses are sugar for one).
    #[track_caller]
    pub fn elim(
        &mut self,
        scrut: Option<Node>,
        motives: Vec<Node>,
        cases: Vec<Case<'t>>,
        at: Span,
    ) -> Node {
        // (`elim e as M […]` and `elim […]` are texts; `elim as M […]` is none)
        if scrut.is_none() && !motives.is_empty() {
            self.bad(
                MisuseKind::WrongShape("an `elim` with a motive and nothing that it eliminates: build `λ x. elim x as M […]`"),
                at,
            );
        }
        let mut below = 0;
        let scrut = match scrut {
            Some(s) => {
                let (s, d) = self.take(s, at);
                below = below.max(d);
                Some(s)
            }
            None => None,
        };
        let (motives, dm) = self.take_all(motives, at);
        let mut out = Vec::with_capacity(cases.len());
        for c in cases {
            for p in &c.pats {
                self.sound(p.poisoned, c.at);
            }
            let a_name = matches!(
                &c.pats[..],
                [ArgPat {
                    p: ast::ArgPat::Explicit(ast::Pat::Var(_) | ast::Pat::Anon(_)),
                    ..
                }]
            );
            if c.con == PatHead::Rest && (out.is_empty() || !a_name) {
                let what = "a case with no constructor: it must come after the first case, and hold one variable or blank";
                self.bad(MisuseKind::WrongShape(what), c.at);
            }
            let (body, d) = self.take(c.body, at);
            below = below
                .max(d)
                .max(c.pats.iter().map(|p| p.depth).max().unwrap_or(0));
            out.push(ast::Case {
                con: pat_head(c.con),
                con_span: c.at,
                pats: c.pats.into_iter().map(|p| p.p).collect(),
                body,
            });
        }
        self.node(
            at,
            Tm::Elim {
                scrut,
                motives,
                cases: out,
            },
            below.max(dm),
        )
    }

    // ---------------------------------------------------------------- patterns

    /// `(p , q , …)` at an argument or field of a `×` type.
    #[track_caller]
    pub fn pat_tuple(&mut self, ps: Vec<Pat<'t>>, at: Span) -> Pat<'t> {
        self.two_or_more(ps.len(), at);
        let depth = self.deeper(ps.iter().map(|p| p.depth).max().unwrap_or(0), at);
        if self.misuse.is_some() {
            return Pat::nothing();
        }
        let mut out = Vec::with_capacity(ps.len());
        let mut poisoned = false;
        for p in ps {
            poisoned |= p.poisoned;
            out.push(p.p);
        }
        Pat {
            p: ast::Pat::Tuple(out),
            depth,
            poisoned,
            table: PhantomData,
        }
    }

    /// `record { x = p ; y = q }` at an argument or field of a record type: each field's label as written, and its part.
    #[track_caller]
    pub fn pat_record(&mut self, pattern: RecordPattern<'t, Pat<'t>>, at: Span) -> Pat<'t> {
        let RecordPattern { fields, rest } = pattern;
        let depth = self.deeper(fields.iter().map(|f| f.1.depth).max().unwrap_or(0), at);
        if self.misuse.is_some() {
            return Pat::nothing();
        }
        let poisoned = fields.iter().any(|f| f.1.poisoned);
        let (written, ps) = fields.into_iter().map(|(l, p)| (l.tok(), p.p)).unzip();
        Pat {
            p: ast::Pat::Record(at, Labels { written, rest }, ps),
            depth,
            poisoned,
            table: PhantomData,
        }
    }

    /// A constructor applied to patterns; `at` is where its name stands.
    #[track_caller]
    pub fn pat_con(&mut self, con: PatHead<'t>, pats: Vec<ArgPat<'t>>, at: Span) -> Pat<'t> {
        if con == PatHead::Rest {
            let what = "a constructor's pattern with no constructor";
            self.bad(MisuseKind::WrongShape(what), at);
        }
        let depth = self.deeper(pats.iter().map(|p| p.depth).max().unwrap_or(0), at);
        if self.misuse.is_some() {
            return Pat::nothing();
        }
        let mut out = Vec::with_capacity(pats.len());
        let mut poisoned = false;
        for p in pats {
            poisoned |= p.poisoned;
            out.push(p.p);
        }
        Pat {
            p: ast::Pat::Con {
                con: pat_head(con),
                span: at,
                pats: out,
            },
            depth,
            poisoned,
            table: PhantomData,
        }
    }

    /// `(p , q , …)` inside an irrefutable tuple pattern.
    #[inline(never)]
    #[track_caller]
    pub fn tuple_tuple(&mut self, ps: Vec<TuplePattern<'t>>, at: Span) -> TuplePattern<'t> {
        self.two_or_more(ps.len(), at);
        let depth = self.deeper(ps.iter().map(|p| p.depth).max().unwrap_or(0), at);
        if self.misuse.is_some() {
            return TuplePattern {
                p: TuplePat::Tuple(Vec::new()),
                depth: 0,
                poisoned: true,
                table: PhantomData,
            };
        }
        let mut out = Vec::with_capacity(ps.len());
        let mut poisoned = false;
        for p in ps {
            poisoned |= p.poisoned;
            out.push(p.p);
        }
        TuplePattern {
            p: TuplePat::Tuple(out),
            depth,
            poisoned,
            table: PhantomData,
        }
    }

    /// The fields of a record's pattern as the tree holds them: the labels, and the parts.
    #[track_caller]
    fn labeled_parts(&mut self, pattern: RecordPattern<'t>, at: Span) -> (Labels, Vec<TuplePat>) {
        for (_, p) in &pattern.fields {
            self.sound(p.poisoned, at);
        }
        pattern.apart()
    }

    /// `record { x = p ; y = q }` inside an irrefutable pattern: each field's label as written, and its part.
    #[inline(never)]
    #[track_caller]
    pub fn tuple_record(&mut self, pattern: RecordPattern<'t>, at: Span) -> TuplePattern<'t> {
        let depth = self.deeper(pattern.depth(), at);
        if self.misuse.is_some() {
            return TuplePattern {
                p: TuplePat::Tuple(Vec::new()),
                depth: 0,
                poisoned: true,
                table: PhantomData,
            };
        }
        let poisoned = pattern.fields.iter().any(|f| f.1.poisoned);
        let (labels, ps) = pattern.apart();
        TuplePattern {
            p: TuplePat::Record(labels, ps),
            depth,
            poisoned,
            table: PhantomData,
        }
    }

    // ---------------------------------------------------------------- the group

    pub(crate) fn set_instances_told(&mut self, told: Vec<ast::InstanceTold>) {
        self.ast.set_instances_told(told);
    }

    /// [`Scoped::opened`], which the scope checker reads off its text.
    pub(crate) fn set_opened(&mut self, opened: Vec<crate::scope::OpenedHere>) {
        self.opened = opened;
    }

    /// Which parameter of the blocks around the group `var` is, from the first of the outermost.
    pub(crate) fn parameter(&self, var: Var<'t>) -> Option<u32> {
        let mut binders = self.modules.iter().flat_map(|block| &block.1);
        Some(binders.position(|b| b.name == Some(var.tok()))? as u32)
    }

    /// [`Ast::read_for_a_host`]. What is `lent` to the term also serves the prints that stand in no such term.
    pub(crate) fn read_for_a_host(
        &mut self,
        term: (u32, Span, bool),
        names: Vec<(BinderId, String)>,
        lent: (
            Vec<crate::scope::OpenedHere>,
            std::sync::Arc<crate::scope::Told>,
        ),
    ) {
        for one in &lent.0 {
            if !self.opened.contains(one) {
                self.opened.push(one.clone());
            }
        }
        self.ast.read_for_a_host(term, names, lent);
    }

    /// Its names are private to the module and the modules below it. (In antt's own text that is a declaration
    /// NOT marked `pub`; here, where a group is data, a group is public unless this is called.) For a `mutual`
    /// block, call it on each member that is private, or pass `private` to [`mutual`] for them all. A
    /// `where`-bound function is always private. A group that holds a misuse is not marked.
    pub fn set_private(&mut self) {
        if self.misuse.is_some() {
            return;
        }
        self.private = true;
    }

    /// The function that this group declares is ABSTRACT (spec §4.14): it equals its body only where a declaration
    /// unfolds it. (In antt's own text that is every definition NOT marked `abbrev`; here, where a group is data, a
    /// function unfolds everywhere unless this is called.) For a group closed by [`Group::function`], outside a
    /// `mutual` block. A group that holds a misuse is left as it is.
    pub fn set_abstract(&mut self) {
        self.sealing.opaque |= self.misuse.is_none();
    }

    /// Marked `pattern`: the name of the function that this group declares may head a pattern. Its call must compute to constructors and tuples that hold each explicit
    /// argument, and again only where matching forces it; the session refuses any other. For a group closed by [`Group::function`], outside a `mutual` block, that is not abstract.
    pub fn set_pattern(&mut self) {
        self.sealing.pattern |= self.misuse.is_none();
    }

    /// Marked `instance`: what this group declares may fill an omitted `⦃x⦄`. For a function, an axiom, a member of a `mutual` block or a `where`-bound function.
    pub fn set_instance(&mut self) {
        self.sealing.instance |= self.misuse.is_none();
    }

    /// Marked `unfoldable`: whoever can name the function that this group declares may unfold it. Without this, an abstract
    /// function is unfolded in its own module and the modules below it alone. For the same groups as
    /// [`Group::set_abstract`]; on a function that unfolds everywhere already (neither that nor [`Group::unfold`] was
    /// called) the session that admits the group refuses it. A group that holds a misuse is left as it is.
    pub fn set_unfoldable(&mut self) {
        self.sealing.unfoldable |= self.misuse.is_none();
    }

    /// `unfolding g` under the signature: the body of the function that this group declares, and not its type, is
    /// elaborated with `g` unfolded. `g` is a definition (one that unfolds everywhere already is idle here, and no error; so is an axiom, even another module's, which a text may not name here) that a text
    /// in this group's place might unfold: one of the same module or of a module above it, or one that is marked
    /// `unfoldable` where it is declared. ([`crate::scope::Import::unfold`] can be false on a row even where a host may unfold
    /// `g`: a `pub use` without `unfoldable` clears it, and that rule binds only texts.) The session
    /// that admits the group refuses any other. A plug-in's group is also held to what it may cite: `g` is `pub`, or the group's module is
    /// `g`'s own or stands below it. `at`: where an error about it is reported, a place of the text. For the same groups
    /// as [`Group::set_abstract`]. A definition that the line has already is not added again: a text names each once. Nothing is added to a group that holds a misuse.
    pub fn unfold(&mut self, g: GlobalId, at: Span) {
        if self.misuse.is_some() || self.sealing.unfolding.iter().any(|(_, had)| *had == g) {
            return;
        }
        self.sealing.unfolding.push((at, g));
    }

    /// No advice is wanted. If the function that this group declares is refused, antt does not run it
    /// again with more definitions unfolded to find a line that cures it: its report has no `unfolding_help` and no note of it. Nor does it run it again
    /// to add advice to the refusal of a tactic that found no proof or met a bound of its own, unless one is of an `rw` that found no occurrence of its endpoint. The verdict and the errors' codes are the same. Use it for a group that no author edits: the runs can cost more than the refusal itself.
    /// Whether it is called must go by the module's identity alone, since a refusal can be kept under that.
    /// For the same groups as [`Group::set_abstract`]. A group that holds a misuse is left as it is.
    pub fn no_unfolding_help(&mut self) {
        self.sealing.no_help |= self.misuse.is_none();
    }

    /// A fixity for a name that the group declares or, as an `open`, brings: once, and by that `NameRef`. A field's goes to [`Group::field_decl`], and that of a name in a
    /// field's `open` list to [`Group::listed_name_has`]. The session refuses any other. Nothing is added to a group that holds a misuse.
    pub fn fixity(&mut self, name: NameRef<'t>, f: Fixity) {
        if self.misuse.is_some() {
            return;
        }
        self.fixities.push((name.tok(), f));
    }

    /// One clause of the function this group declares, after the ones before it; its
    /// `where`-bound functions in order. A `where`-bound function may mention (`where_ref`) only
    /// the ones before it in `wheres`, and itself as a `sibling`; the clause's body may mention them
    /// all. `at` is the whole clause, left side and body (for a front end whose clauses do not
    /// repeat the head, from the clause's first pattern to the end of its body): each clause its
    /// own stretch, since its errors are reported there. Nothing is added to a group that holds a
    /// misuse, including a misuse that this call finds: neither the clause nor its `where`-bound functions.
    #[track_caller]
    pub fn clause(&mut self, lhs: Lhs<'t>, body: Node, wheres: Vec<WhereFunction<'t>>, at: Span) {
        let (body, _) = self.take(body, at);
        let lhs = match lhs {
            Lhs::Alias => ClauseLhs::Alias,
            // (`f = e`, which is what a text with no pattern gives)
            Lhs::Patterns { pats, .. } if pats.is_empty() => ClauseLhs::Alias,
            Lhs::Patterns { pats, head_parts } => {
                for p in &pats {
                    self.sound(p.poisoned, at);
                    // (made by a group of another builder, it may be deeper than this one allows)
                    if p.depth > self.max_depth {
                        self.bad(
                            MisuseKind::TooDeep {
                                limit: self.max_depth,
                                of: Nested::Terms,
                            },
                            at,
                        );
                    }
                }
                ClauseLhs::Patterns {
                    pats: pats.into_iter().map(|p| p.p).collect(),
                    head_parts,
                }
            }
        };
        let mut where_ = Vec::with_capacity(wheres.len());
        let mut where_depth = self.where_depth;
        for w in wheres {
            if w.entry != self.entry {
                self.bad(MisuseKind::OtherEntry, at);
            }
            // (made by a group of another builder, whose budget may be unlimited, it may nest
            // `where` blocks deeper than this one allows)
            if self.limited && w.depth > WHERE_DEPTH_LIMIT {
                self.bad(
                    MisuseKind::TooDeep {
                        limit: WHERE_DEPTH_LIMIT,
                        of: Nested::WhereBlocks,
                    },
                    at,
                );
            }
            // (a level of a where-function's group is a number into these names, and the function is
            // elaborated under its clause's)
            if w.group.levels != self.levels {
                self.bad(
                    MisuseKind::WrongShape(
                        "a where-function's group was not made with the same `NameRef`s for its level names as the group of the clause it stands in",
                    ),
                    at,
                );
            }
            where_depth = where_depth.max(w.depth);
            where_.push(w.group);
        }
        if self.misuse.is_some() {
            return;
        }
        self.where_depth = where_depth;
        self.clauses.push(Clause {
            span: at,
            lhs,
            body,
            where_,
        });
    }

    /// The parts a closer does not take must not have been given.
    #[track_caller]
    fn only(&mut self, closing: Closing, at: Span) {
        let stray = (closing != Closing::Function && !self.clauses.is_empty())
            || (closing != Closing::Data && !self.cons.is_empty())
            || (closing != Closing::Record && !self.fields.is_empty())
            || !self.to_open.is_empty();
        if closing != Closing::Function && self.sealing != Sealing::default() {
            self.bad(
                MisuseKind::WrongShape(
                    "`set_abstract`, `set_unfoldable`, `unfold` or `no_unfolding_help` was called on a group that does not declare a function",
                ),
                at,
            );
        }
        if stray {
            self.bad(
                MisuseKind::WrongShape(
                    "clauses, constructor lines, fields or opened names were given to a group whose closer does not take them",
                ),
                at,
            );
        }
    }

    fn finish(self, kind: ScopedKind, private: bool) -> Result<Scoped, Misuse> {
        if let Some(m) = self.misuse {
            return Err(m);
        }
        let mut group = Scoped {
            ast: self.ast,
            kind,
            private,
            sealing: self.sealing,
            levels: self.levels,
            modules: self.modules,
            fixities: self.fixities,
            opened: self.opened,
        };
        let roots = group.roots();
        group.ast.forget_what_was_dropped(roots, self.a_hosts);
        Ok(group)
    }

    /// [`Group::finish`] for a closer that gives a [`Built`], which is its group's entry's.
    fn built(self, kind: ScopedKind, private: bool) -> Result<Built<'t>, Misuse> {
        let entry = self.entry.clone();
        self.finish(kind, private)
            .map(|group| Built::from_builder(group, Some(entry)))
    }

    /// Close the group as a function: its signature's name and type, and the clauses given so far.
    #[track_caller]
    pub fn function(
        mut self,
        name: impl Into<Declaring<'t>>,
        ty: Node,
    ) -> Result<Built<'t>, Misuse> {
        let at = self.place(&ty);
        let (ty, _) = self.take(ty, at);
        if self.clauses.is_empty() {
            self.bad(
                MisuseKind::WrongShape(
                    "a function with no clause (an axiom is closed by `Group::axiom`)",
                ),
                at,
            );
        }
        self.only(Closing::Function, at);
        let clauses = std::mem::take(&mut self.clauses);
        let private = self.private;
        self.built(
            ScopedKind::Function {
                name: name.into().0,
                ty,
                clauses,
            },
            private,
        )
    }

    /// Close the group as an AXIOM (in antt's own text `axiom name : ty`): a name and its type, with no clause.
    /// The session that admits the group checks the type as it checks any signature, and admits the name by it alone. Nothing
    /// unfolds it. Its report has the status `axiom`, the run's verdict is at best `accepted:with-axioms`, and the run lists it
    /// ([`crate::session::axioms_of`]). It stands by itself: no member of a `mutual` block, no `where`-bound function. A group
    /// that was given a clause, or on which [`Group::set_abstract`], [`Group::set_unfoldable`] or [`Group::unfold`] was called, is
    /// a misuse: an axiom has no body for them to speak of.
    #[track_caller]
    pub fn axiom(mut self, name: impl Into<Declaring<'t>>, ty: Node) -> Result<Built<'t>, Misuse> {
        let at = self.place(&ty);
        let (ty, _) = self.take(ty, at);
        if !self.clauses.is_empty() {
            self.bad(
                MisuseKind::WrongShape("an axiom with a clause: an axiom has a type and no body"),
                at,
            );
        }
        if self.sealing.speaks_of_a_body() {
            self.bad(
                MisuseKind::WrongShape(
                    "`set_abstract`, `set_unfoldable`, `unfold` or `no_unfolding_help` was called on an axiom's group: an axiom has no body, so nothing unfolds it and it unfolds nothing",
                ),
                at,
            );
        }
        self.only(Closing::Function, at);
        self.sealing = Sealing {
            opaque: true,
            axiom: true,
            instance: self.sealing.instance,
            ..Sealing::default()
        };
        let private = self.private;
        self.built(
            ScopedKind::Function {
                name: name.into().0,
                ty,
                clauses: Vec::new(),
            },
            private,
        )
    }

    /// Close the group as `unfolding K = (f, g)`, over what [`Group::unfold`] was given: whoever can name `K` may unfold all of that by it. It is no term.
    /// `at`: where its name stands.
    #[track_caller]
    pub fn bundle(mut self, name: NameRef<'t>, at: Span) -> Result<Built<'t>, Misuse> {
        let ty = self.placeholder(at);
        let (ty, _) = self.take(ty, at);
        let unfolding = std::mem::take(&mut self.sealing.unfolding);
        if !self.clauses.is_empty() || self.sealing != Sealing::default() {
            let what = "a bundle takes calls of `unfold`, and no clause or mark";
            self.bad(MisuseKind::WrongShape(what), at);
        }
        self.only(Closing::Function, at);
        self.sealing = Sealing {
            opaque: true,
            unfoldable: true,
            unfolding,
            bundle: true,
            ..Sealing::default()
        };
        let (name, clauses, private) = (name.tok(), Vec::new(), self.private);
        self.built(ScopedKind::Function { name, ty, clauses }, private)
    }

    /// Close the group as a `where`-bound function of a clause, to be given to [`Group::clause`].
    /// Make its group with no module blocks: the group of the clause it stands in lists them.
    #[track_caller]
    pub fn where_function(
        mut self,
        name: impl Into<Declaring<'t>>,
        ty: Node,
    ) -> Result<WhereFunction<'t>, Misuse> {
        let at = self.place(&ty);
        let (ty, _) = self.take(ty, at);
        if self.clauses.is_empty() {
            self.bad(MisuseKind::WrongShape("a function with no clause"), at);
        }
        if !self.modules.is_empty() {
            self.bad(
                MisuseKind::WrongShape(
                    "a where-function's group was made with module blocks: the group of the clause it stands in lists them",
                ),
                at,
            );
        }
        if self.sealing.speaks_of_a_body() {
            self.bad(
                MisuseKind::WrongShape(
                    "`set_abstract`, `set_unfoldable`, `unfold` or `no_unfolding_help` was called on a where-function's group: a where-function unfolds what its enclosing function unfolds (call `unfold` on that function's group), and it is neither abstract nor `unfoldable`, since nothing outside that function can name it; nor does it get unfolding help of its own",
                ),
                at,
            );
        }
        self.only(Closing::Function, at);
        let clauses = std::mem::take(&mut self.clauses);
        // (`where` blocks nest through other and larger frames than terms do (the session's checks
        // of a group, the elaborator's handling of a helper's group), none of them measured per
        // level: a flat cap far below what any of them could exhaust, and far above any program)
        let depth = self.where_depth.saturating_add(1);
        // (an unlimited budget bounds nothing, this cap included: antt's own front end, which
        // probes the stack as it goes, has no such cap)
        if self.limited && depth > WHERE_DEPTH_LIMIT {
            self.bad(
                MisuseKind::TooDeep {
                    limit: WHERE_DEPTH_LIMIT,
                    of: Nested::WhereBlocks,
                },
                at,
            );
        }
        let entry = self.entry.clone();
        self.finish(
            ScopedKind::Function {
                name: name.into().0,
                ty,
                clauses,
            },
            true,
        )
        .map(|group| WhereFunction {
            group,
            depth,
            entry,
            table: PhantomData,
        })
    }

    /// One constructor line of the data declaration this group declares: several names sharing one
    /// type. Nothing is added to a group that holds a misuse, including a misuse that this call finds.
    #[track_caller]
    pub fn constructor_decl(&mut self, names: &[NameRef<'t>], ty: Node) {
        let at = self.place(&ty);
        let (ty, _) = self.take(ty, at);
        if names.is_empty() {
            self.bad(
                MisuseKind::WrongShape("a constructor line with no name"),
                at,
            );
        }
        if self.misuse.is_some() {
            return;
        }
        self.cons.push(ConDecl {
            names: names.iter().map(|n| n.tok()).collect(),
            ty,
        });
    }

    /// Close the group as a data declaration: its name, parameters, the type after the colon, and
    /// the constructor lines given so far.
    #[track_caller]
    pub fn data(
        mut self,
        name: NameRef<'t>,
        params: Vec<Bind<'t>>,
        ty: Node,
    ) -> Result<Built<'t>, Misuse> {
        let at = self.place(&ty);
        let (params, _) = self.binders(params, at);
        let (ty, _) = self.take(ty, at);
        self.only(Closing::Data, at);
        let cons = std::mem::take(&mut self.cons);
        let private = self.private;
        self.built(
            ScopedKind::Data(DataDecl {
                name: name.tok(),
                params,
                ty,
                cons,
            }),
            private,
        )
    }

    /// One field of the record this group declares (its type binds the earlier fields), with the
    /// fixity the body declared for it, if any. Nothing is added to a group that holds a misuse,
    /// including a misuse that this call finds.
    #[track_caller]
    pub fn field_decl(&mut self, name: Var<'t>, ty: Node, fixity: Option<Fixity>) {
        self.no_label(name, true, self.place(&ty));
        self.field_decl_as(name.name, name, ty, fixity);
    }

    /// `f as x : A`: [`Group::field_decl`], with the variable that binds the field in the later fields' types apart from its label. The fixity is the label's.
    #[track_caller]
    pub fn field_decl_as(
        &mut self,
        label: NameRef<'t>,
        name: Var<'t>,
        ty: Node,
        fixity: Option<Fixity>,
    ) {
        let at = self.place(&ty);
        self.named(name, at);
        self.no_blank(label, at);
        let (ty, _) = self.take(ty, at);
        if self.misuse.is_some() {
            return;
        }
        self.fields.push((label.tok(), ty));
        self.field_binders.push(name.tok());
        self.field_fixities.push(fixity);
        self.field_public.push(true);
        self.field_opened.push(None);
    }

    /// The field given last ([`Group::field_decl`]) is private to the record's module and the modules below it:
    /// elsewhere it cannot be named, and no value of the record can be made. In antt's own text that is a field
    /// not marked `pub`. With no field given yet, nothing happens.
    pub fn last_field_is_private(&mut self) {
        if let Some(public) = self.field_public.last_mut() {
            *public = false;
        }
    }

    /// The field given last, `f`, is opened: where the record has no field `x`, `r.x` means `r.f.x`, in the record's module and the modules below it, and
    /// everywhere if `public`. In antt's own text that is `open f use *` or `pub open f use *` under the field. antt refuses the record unless the field's type is a
    /// declared record. The field must be public if `public` is said. With no field given yet, nothing happens.
    /// The names given to [`Group::opens_under`] since the last such call are the line's list, `open f use {…}`: then those alone come through.
    pub fn last_field_is_opened(&mut self, public: bool) {
        if let Some(opened) = self.field_opened.last_mut() {
            let names = std::mem::take(&mut self.to_open);
            let fixities = vec![None; names.len()];
            *opened = Some(crate::scope::FieldLine {
                public,
                names,
                fixities,
                ahead: None,
            });
        }
    }

    /// The name `name`, which the list of the field opened last brings, has a fixity of its own, which goes with it to whoever opens the record. If that list has no such name, nothing happens.
    pub fn listed_name_has(&mut self, name: NameRef<'t>, fixity: Fixity) {
        if let Some(Some(line)) = self.field_opened.last_mut()
            && let Some(k) = line.names.iter().position(|n| n.name == name.tok())
        {
            line.fixities[k] = Some(fixity);
        }
    }

    /// The `open` line under the last field so far.
    pub(crate) fn last_line(&mut self) -> &mut crate::scope::FieldLine {
        let line = self.field_opened.last_mut().and_then(Option::as_mut);
        line.expect("the last field is opened")
    }

    /// Close the group as a record declaration.
    #[track_caller]
    pub fn record(
        mut self,
        name: NameRef<'t>,
        params: Vec<Bind<'t>>,
        ty: Node,
    ) -> Result<Built<'t>, Misuse> {
        let head = self.record_head(params, ty);
        self.record_under(name, head)
    }

    /// Whether an `open` line under one of the fields so far lists a name of which `is` holds.
    pub(crate) fn lists(&self, is: impl Fn(TokIx) -> bool) -> bool {
        (self.field_opened.iter().flatten()).any(|line| line.names.iter().any(|n| is(n.name)))
    }

    /// The first half of [`Group::record`].
    #[track_caller]
    pub(crate) fn record_head(&mut self, params: Vec<Bind<'t>>, ty: Node) -> RecordHead {
        let at = self.place(&ty);
        let (params, _) = self.binders(params, at);
        let (ty, _) = self.take(ty, at);
        RecordHead { params, ty, at }
    }

    /// A copy of the record with the fields so far, and one more, `last`, whose type is a refusal.
    pub(crate) fn record_so_far(
        &self,
        name: TokIx,
        head: &RecordHead,
        (last, refusal): (TokIx, &crate::scope::ScopeError),
    ) -> Scoped {
        let mut ast = self.ast.up_to(self.nodes() as usize);
        let refused = ast.push(refusal.span, Tm::Refused(Box::new(refusal.clone())));
        let kind = ScopedKind::Record(RecordDecl {
            name,
            params: head.params.clone(),
            ty: head.ty,
            fields: [&self.fields[..], &[(last, refused)]].concat(),
            field_binders: [&self.field_binders[..], &[last]].concat(),
            field_fixities: [&self.field_fixities[..], &[None]].concat(),
            field_public: [&self.field_public[..], &[false]].concat(),
            field_opened: [&self.field_opened[..], &[None]].concat(),
        });
        self.a_part(ast, kind)
    }

    /// The second half of [`Group::record`].
    #[track_caller]
    pub(crate) fn record_under(
        mut self,
        name: NameRef<'t>,
        RecordHead { params, ty, at }: RecordHead,
    ) -> Result<Built<'t>, Misuse> {
        self.only(Closing::Record, at);
        let mut marks = self.field_opened.iter().zip(&self.field_public);
        if marks.any(|(opened, public)| opened.as_ref().is_some_and(|line| line.public) && !public)
        {
            let why = "a private field was opened publicly";
            self.bad(MisuseKind::WrongShape(why), at);
        }
        let (fields, field_fixities, field_public) = (
            std::mem::take(&mut self.fields),
            std::mem::take(&mut self.field_fixities),
            std::mem::take(&mut self.field_public),
        );
        let (private, field_opened) = (self.private, std::mem::take(&mut self.field_opened));
        let field_binders = std::mem::take(&mut self.field_binders);
        self.built(
            ScopedKind::Record(RecordDecl {
                name: name.tok(),
                params,
                ty,
                fields,
                field_binders,
                field_fixities,
                field_public,
                field_opened,
            }),
            private,
        )
    }

    /// Names of an `open`'s list that stand in groups: in `f.{g.{x}}`, `x` is under `f` and `g`. They come in the order of the calls, before the names that the
    /// closer is given ([`Group::open_record`], [`Group::open_value`]).
    pub fn opens_under(&mut self, under: &[NameRef<'t>], names: &[Opened<'t>]) {
        let under: std::sync::Arc<[TokIx]> = under.iter().map(|field| field.tok()).collect();
        self.to_open.extend(names.iter().map(|n| OpenedName {
            under: under.clone(),
            field: n.field.tok(),
            name: n.name.tok(),
            ahead: None,
        }));
    }

    /// Close the group as an `open t use {…}`: nothing is admitted; the session checks that the value is of a record type which has the fields,
    /// and that this is `record`, if one is given. The list has at least one name; a failure is
    /// reported under the first. Each opened name is then resolved at each use as a projection of the opened value,
    /// built again there ([`Group::proj`], [`OpHead::ProjOf`]).
    #[track_caller]
    pub fn open_record(
        mut self,
        record: impl Into<Option<GlobalId>>,
        openee: Node,
        names: &[Opened<'t>],
    ) -> Result<Built<'t>, Misuse> {
        let record = record.into();
        let at = self.place(&openee);
        let (openee, _) = self.take(openee, at);
        let names = self.opened_names(names, at);
        let private = self.private;
        self.built(
            ScopedKind::Open {
                record,
                openee,
                names,
                defines: None,
            },
            private,
        )
    }

    /// [`Group::open_record`] in the `where` block of a clause, to be given to [`Group::clause`] among the block's functions. The elaborator checks the value where it reads the block.
    pub(crate) fn open_in_a_where_block(
        mut self,
        openee: Node,
    ) -> Result<WhereFunction<'t>, Misuse> {
        let at = self.place(&openee);
        let (openee, _) = self.take(openee, at);
        let names = self.opened_names(&[], at);
        let entry = self.entry.clone();
        let kind = ScopedKind::Open {
            record: None,
            openee,
            names,
            defines: None,
        };
        self.finish(kind, true).map(|group| WhereFunction {
            group,
            depth: 1,
            entry,
            table: PhantomData,
        })
    }

    /// The list of an `open` as the scoped tree holds it, with `last` at its end.
    #[track_caller]
    fn opened_names(&mut self, last: &[Opened<'t>], at: Span) -> Vec<OpenedName> {
        self.opens_under(&[], last);
        let names = std::mem::take(&mut self.to_open);
        self.only(Closing::Other, at);
        if names.is_empty() {
            self.bad(MisuseKind::WrongShape("an `open` with an empty list"), at);
        }
        names
    }

    /// [`Group::open_record`] for a value that is to be elaborated once and not at each use: besides the
    /// check, the group admits `value` as a private definition `name`, with the type that it synthesizes, closed over the
    /// group's `module _` blocks like any definition. It unfolds everywhere. Each opened name is then a projection of
    /// that definition ([`Group::global`], with the id that the group's submission gives for `name`).
    #[track_caller]
    pub fn open_value(
        mut self,
        record: impl Into<Option<GlobalId>>,
        value: Node,
        names: &[Opened<'t>],
        name: impl Into<Declaring<'t>>,
    ) -> Result<Built<'t>, Misuse> {
        let record = record.into();
        let at = self.place(&value);
        let (openee, _) = self.take(value, at);
        let names = self.opened_names(names, at);
        self.built(
            ScopedKind::Open {
                record,
                openee,
                names,
                defines: Some(name.into().0),
            },
            true,
        )
    }

    /// Closes the group as the definition that takes the parameters of the module's line ([`Builder::module_line`]), under which the group stands, so that other modules can give it terms. `name` is generated
    /// from the hint `module`.
    #[track_caller]
    pub fn parameters(mut self, name: GeneratedRef<'t>, at: Span) -> Result<Built<'t>, Misuse> {
        let nothing = self.record_lit(Vec::new(), at);
        self.arguments(nothing, name)
    }

    /// Closes the group as the definition `name` that lists what `use (M t̄)` gives to `M`. `value`: the definition that takes `M`'s parameters ([`crate::session::entry::Entry::parameters_of`]), applied to
    /// `t̄`. A name passes them by `Step::Terms` of the definition's id, in groups that stand in this group's blocks.
    #[track_caller]
    pub fn arguments(
        mut self,
        value: Node,
        name: impl Into<Declaring<'t>>,
    ) -> Result<Built<'t>, Misuse> {
        let at = self.place(&value);
        let (openee, _) = self.take(value, at);
        self.only(Closing::Other, at);
        let kind = ScopedKind::Open {
            record: None,
            openee,
            names: Vec::new(),
            defines: Some(name.into().0),
        };
        let private = self.private;
        self.built(kind, private)
    }

    /// Close the group as a `ruleset S = L`: nothing is admitted; the session reads the members off `list`, which is
    /// one entry or a tuple of two entries or more, each a top-level name, perhaps under the marker `←` ([`Group::back`]).
    #[track_caller]
    pub fn ruleset(mut self, name: NameRef<'t>, list: Node) -> Result<Built<'t>, Misuse> {
        let at = self.place(&list);
        let (list, _) = self.take(list, at);
        self.only(Closing::Other, at);
        let private = self.private;
        self.built(
            ScopedKind::Ruleset {
                name: name.tok(),
                list,
            },
            private,
        )
    }

    /// Close the group as the header of a `module _` block (a group made by
    /// [`Builder::module_group`]; one made by [`Builder::group`] is refused): its parameters, which
    /// every group of the block's body is then given ([`Builder::group`]), and how many level
    /// parameters it declares: the level names this group was made with. `at` is where the header stands, for a
    /// misuse's place. From inside the block a name that the block declares is mentioned WITHOUT
    /// these parameters, at a recursive call too: antt gives them itself (docs/elaborator/s4 §4.12).
    /// Refused if it is private or has a fixity. Its types may name the levels of this block and of those around it.
    #[track_caller]
    pub fn module_header(mut self, params: Vec<Bind<'t>>, at: Span) -> Result<Module<'t>, Misuse> {
        let (binders, _) = self.binders(params, at);
        self.only(Closing::Other, at);
        let nlevels = self.levels.len() as u32;
        if self.private || !self.fixities.is_empty() {
            let what = "`set_private` or `fixity` was called on a module header's group: mark the groups of its body private instead, and leave a parameter's fixity out";
            self.bad(MisuseKind::WrongShape(what), at);
        }
        if !self.modules.is_empty() {
            self.bad(
                MisuseKind::WrongShape(
                    "a module header made with enclosing modules: give each group of the body every block",
                ),
                at,
            );
        }
        let Some(id) = self.module_id else {
            self.bad(
                MisuseKind::WrongShape(
                    "module_header was called on a group made by Builder::group: make a header's group with Builder::module_group, which gives the block its number",
                ),
                at,
            );
            return Err(self.misuse.expect("just recorded"));
        };
        if id == ModuleId::OF_THE_LINE {
            let bounds = self.ast.levels_at_least(nlevels as usize);
            _ = self.entry.0.1.set(bounds.unwrap_or_default());
        }
        match self.misuse {
            Some(m) => Err(m),
            None => Ok(Module {
                id,
                nlevels,
                tele: self.ast,
                binders,
                entry: self.entry,
                table: PhantomData,
            }),
        }
    }
}

fn pat_head(h: PatHead<'_>) -> ast::PatHead {
    match h {
        PatHead::Con(cs) => ast::PatHead::Con(cs),
        PatHead::Sibling(n) => ast::PatHead::Sibling(n.tok()),
        PatHead::Def(g) => ast::PatHead::Def(g),
        PatHead::Rest => ast::PatHead::Rest,
    }
}

/// A `mutual` block of functions and data declarations, each closed by its own closer with the
/// others' names mentioned as siblings. `levels` are the level parameter names of the enclosing
/// `module _` blocks (a `mutual` block declares none of its own); the wrapper lists no `module _`
/// blocks itself: each member does.
///
/// Refused if two members list different `module _` blocks (the session reads the first
/// member's for all), if builders of two entries made them, or if a member is itself a `mutual`
/// block: the session refuses such a block
/// when it is submitted, but only after walks that go down it by recursion, and nothing else
/// bounds how deep blocks nest in one another.
#[track_caller]
pub fn mutual<'t>(
    levels: &[NameRef<'t>],
    members: Vec<Built<'t>>,
    private: bool,
) -> Result<Built<'t>, Misuse> {
    if (members.iter()).any(|m| matches!(m.scoped().kind, ScopedKind::Mutual(_))) {
        return Err(Misuse {
            kind: MisuseKind::WrongShape(
                "`mutual` blocks do not nest: a member of this one is itself a `mutual` block; give the outer block the inner one's members",
            ),
            at: Span::default(),
            caller: std::panic::Location::caller(),
        });
    }
    if members.iter().any(|m| m.scoped().sealing.axiom) {
        return Err(Misuse {
            kind: MisuseKind::WrongShape(
                "a member of this `mutual` block is an axiom: an axiom stands by itself, so submit it before the block",
            ),
            at: Span::default(),
            caller: std::panic::Location::caller(),
        });
    }
    if (members.iter()).any(|m| m.scoped().sealing.speaks_of_a_body()) {
        return Err(Misuse {
            kind: MisuseKind::WrongShape(
                "`set_abstract`, `set_unfoldable`, `unfold` or `no_unfolding_help` was called on a member of a `mutual` block: a block unfolds as a whole, so say it of the block (`mutual_with`); a block gets no unfolding help",
            ),
            at: Span::default(),
            caller: std::panic::Location::caller(),
        });
    }
    if members.iter().any(|m| m.scoped().ast.derives_nothing()) {
        return Err(Misuse {
            kind: MisuseKind::WrongShape(
                "`derives_nothing` was called on a member of a `mutual` block: say it of the block",
            ),
            at: Span::default(),
            caller: std::panic::Location::caller(),
        });
    }
    // (the block is its members' entry's; one of no member is nobody's)
    let entry = members.first().and_then(Built::entry).cloned();
    if members.iter().any(|m| m.entry() != entry.as_ref()) {
        return Err(Misuse {
            kind: MisuseKind::OtherEntry,
            at: Span::default(),
            caller: std::panic::Location::caller(),
        });
    }
    let blocks = |m: &Built<'t>| -> Vec<ModuleId> {
        m.scoped().modules.iter().map(|(id, _, _)| *id).collect()
    };
    if let Some(first) = members.first()
        && members.iter().any(|m| blocks(m) != blocks(first))
    {
        return Err(Misuse {
            kind: MisuseKind::WrongShape(
                "the members of a mutual block list different module blocks: build a block's header once and give it to every group of its body",
            ),
            at: Span::default(),
            caller: std::panic::Location::caller(),
        });
    }
    let block = Scoped {
        ast: Ast::default(),
        kind: ScopedKind::Mutual(members.into_iter().map(Built::into_scoped).collect()),
        private,
        sealing: Sealing::default(),
        levels: levels.iter().map(|n| n.tok()).collect(),
        modules: Vec::new(),
        fixities: Vec::new(),
        opened: Vec::new(),
    };
    Ok(Built::from_builder(block, entry))
}

/// The definitions of an `unfolding` line or an `unfold … in`, each at its first place: a text that names one twice is refused.
fn each_once(mut unfolding: Vec<(Span, GlobalId)>) -> Vec<(Span, GlobalId)> {
    let mut had = crate::hash::Set::new();
    unfolding.retain(|(_, g)| had.insert(*g));
    unfolding
}

/// [`mutual`] of functions, with what the block says of unfolding (spec §4.14). A block unfolds as a whole, so this is said of the
/// block and of no member: `sealing.opaque`, the block is abstract ([`Group::set_abstract`]); `sealing.unfoldable`
/// ([`Group::set_unfoldable`]); `sealing.unfolding`, what its bodies unfold ([`Group::unfold`]). With [`Sealing::default`] it is
/// [`mutual`]: the block unfolds everywhere. Also refused if it says anything and a member is a data declaration, which has no body.
#[track_caller]
pub fn mutual_with<'t>(
    levels: &[NameRef<'t>],
    members: Vec<Built<'t>>,
    private: bool,
    sealing: Sealing,
) -> Result<Built<'t>, Misuse> {
    if sealing.axiom || sealing.instance || sealing.bundle {
        return Err(Misuse {
            kind: MisuseKind::WrongShape(
                "`mutual_with` was told that the block is an axiom or an instance: close an axiom by `Group::axiom`, and mark a member by `Group::set_instance`",
            ),
            at: Span::default(),
            caller: std::panic::Location::caller(),
        });
    }
    let functions = |m: &Built<'t>| matches!(m.scoped().kind, ScopedKind::Function { .. });
    if sealing != Sealing::default() && !members.iter().all(functions) {
        return Err(Misuse {
            kind: MisuseKind::WrongShape(
                "`mutual_with` was given something to say of unfolding for a block that holds a data declaration; only functions have bodies to unfold: use `mutual`",
            ),
            at: Span::default(),
            caller: std::panic::Location::caller(),
        });
    }
    let entry = members.first().and_then(Built::entry).cloned();
    let mut block = mutual(levels, members, private)?.into_scoped();
    block.sealing = Sealing {
        unfolding: each_once(sealing.unfolding),
        ..sealing
    };
    Ok(Built::from_builder(block, entry))
}
