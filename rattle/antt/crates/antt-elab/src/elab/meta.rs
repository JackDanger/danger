// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a report tells of a metavariable: where it came from.

use crate::ast::ImplicitBinder;
use antt_terms::syntax::{Ix, MetaId, Terms, Tm, TmId};

use super::determined::How;
use crate::span::Span;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct ConstraintId(pub u32);

/// Where an omitted implicit argument belongs in the application it was omitted from, so that the
/// edit a message or the report offers for it can be written as offered: whether the head is a
/// record field's projection `r.f` (the braces follow `.f`, never the projection function's
/// name `R.f`), and whether explicit arguments of the head come before it (the braces follow
/// those, never the head directly).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub(crate) struct Applied {
    pub projection: bool,
    pub after_arguments: bool,
    /// the item that heads the application, if an item does
    pub item: Option<HeadItem>,
    /// the node that names an opened field, if the projection is one, with its arena's number: no `.f` is written there
    pub opened: Option<(u32, crate::ast::TmRef)>,
}

/// The item that heads an application, or whose level argument was left out, and the node that names it: so that whoever tells the reader what to write there can write the head as
/// the text has it, or, where no text has it, by the item (`super::Elab::item_to_write`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct HeadItem {
    pub kernel: super::KernelRef,
    /// A `module _` block around the place declares the item, and the text means it as other modules see it (`crate::ast::Head::FromOutside`). Only its whole path
    /// means that there: its bare name stands for the item at the block's own variables.
    pub from_outside: bool,
    /// the node that names it, a head or an operator application, with its arena's number ([`crate::ast::Ast::tree`]); none where antt made the reference with no node in hand
    pub node: Option<(u32, crate::ast::TmRef)>,
}

impl Applied {
    /// The edit as a template for the report, `slot` standing for the value to supply and `…` for
    /// what is already written and stays: `f {B = ▢}`, `f … {B = ▢}`, `….f {B = ▢}`,
    /// `….f … {B = ▢}` (`head` is the projection function's name `R.f` for a projection; an opened field is written as it is named at the place). `as_written`: how the head is to be written at the
    /// place, ready as it is ([`super::shows::Elab::head_to_write`]); without it, `head` is written, the name that the head was declared under.
    pub fn edit(
        self,
        head: &str,
        as_written: Option<&str>,
        binder: &ImplicitBinder,
        slot: &str,
    ) -> String {
        use crate::names::written;
        let head = match (self.projection, as_written) {
            (true, Some(ready)) if self.opened.is_some() => ready.to_string(),
            (true, _) => format!("….{}", written(head.rsplit('.').next().unwrap_or(head))),
            (false, Some(ready)) => ready.to_string(),
            (false, None) => written(head).into_owned(),
        };
        // (the user is told to write this group, so it must read back)
        let group = binder.given(slot);
        match self.after_arguments {
            true => format!("{head} … {group}"),
            false => format!("{head} {group}"),
        }
    }

    /// The edit in words, for a refusal ("give it …"): `operator_form` when the head is an
    /// operator that the application's text applies in operator form (`a ∈ s`), where braces
    /// cannot be written; `dotted` when a projection's field is written `.f` there (an opened
    /// field is applied under a name of its own). `as_written`: as for [`Applied::edit`].
    pub fn in_words(
        self,
        head: &str,
        as_written: Option<&str>,
        binder: &ImplicitBinder,
        operator_form: bool,
        dotted: bool,
    ) -> String {
        use crate::names::written;
        // (an opened field whose name at the place is known: as of any function)
        let projection = self.projection && !(self.opened.is_some() && as_written.is_some());
        let field = written(head.rsplit('.').next().unwrap_or(head));
        let head = match as_written.filter(|_| !projection) {
            Some(ready) => ready.into(),
            None => written(head),
        };
        // (the user is told to write this group, so it must read back)
        let group = binder.given("…");
        let braces = format!("`{group}`");
        let they = if binder.instance {
            "`⦃ ⦄`"
        } else {
            "braces"
        };
        let before = "the arguments that come before it in";
        match (projection, self.after_arguments, operator_form) {
            (false, false, false) => format!("as `{head} {group}`"),
            (false, false, true) => format!(
                "as `{head} {group}`, with the operator written before its operands ({they} cannot stand between an operator's parts)"
            ),
            (false, true, false) => format!(
                "by adding {braces} after {before} `{head}`'s type (not straight after `{head}`)"
            ),
            (false, true, true) => format!(
                "by writing the operator before its operands, `{head} …`, and adding {braces} after the operands that come before it in `{head}`'s type"
            ),
            (true, false, _) if dotted => format!(
                "by adding {braces} straight after `.{field}`, keeping what is written before `.{field}` (not as `{head} {group}`)"
            ),
            (true, true, _) if dotted => format!(
                "by adding {braces} after {before} `.{field}`'s type, keeping what is written before `.{field}` (not as `{head} {group}`)"
            ),
            // (an opened field whose name at the place is not known; in operator form that name goes before its operands first)
            (true, false, false) => format!(
                "by adding {braces} straight after the name the field `{field}` is opened as there (not as `{head} {group}`)"
            ),
            (true, false, true) => format!(
                "by writing the operator the field `{field}` is opened as there before its operands, and adding {braces} straight after it ({they} cannot stand between an operator's parts)"
            ),
            (true, true, false) => format!(
                "by adding {braces} after {before} the field `{field}`'s type, written after the name the field is opened as there (not as `{head} {group}`)"
            ),
            (true, true, true) => format!(
                "by writing the operator the field `{field}` is opened as there before its operands, and adding {braces} after the operands that come before it in the field's type"
            ),
        }
    }
}

/// Where a metavariable came from (spec §5.1 `Origin`): what the report says when it is left
/// unsolved (and, of a written `_` that was solved, where); nothing the unifier decides by.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Origin {
    /// a hole `?` / `{! e !}`: reported as a goal, never solved, never unified against
    Hole { span: Span },
    /// `_` in a checked position
    Placeholder { span: Span },
    /// what stood in the place of a term whose check waited (spec §5.3 "A term waits for its type"; Norell's guarded
    /// constant); `run` gathers what it waited for. `text`: the term as the
    /// user wrote it, abridged (`Elab::written_briefly`), so that whatever names this metavariable
    /// can say which term it is; empty if there is no text at `span`.
    Guarded {
        span: Span,
        run: Guard,
        text: String,
        /// whether the term mentions a `let`-bound entry, so that some of the metavariable's arguments stand for `let`s
        over_lets: bool,
    },
    /// the omitted implicit argument `{binder}` of `head`, applied at `site`; `how`: what of the
    /// signature determines it (spec §4.11). By its result type only, it is inferred where the
    /// application is checked and left to the report where it is synthesized (§5.4); `applied`:
    /// how the head stands there, for the edit a message offers
    Implicit {
        head: String,
        binder: ImplicitBinder,
        how: Option<How>,
        site: Span,
        applied: Applied,
    },
    /// a `where`-bound function, lifted (spec §4.12): a definition over the clause's context, which is shown under a metavariable's name
    Lifted { name: String, site: Span },
    /// the omitted implicit field `{field}` of constructor `con`; `after_fields`: explicit fields of
    /// the constructor come before it, so its braces follow those and not the constructor's name;
    /// `site`: the application's text, read to tell whether the constructor is in operator form
    Field {
        con: String,
        field: ImplicitBinder,
        site: Span,
        after_fields: bool,
        /// the constructor itself
        item: Option<HeadItem>,
    },
    /// what is left of another metavariable after pruning arguments it cannot depend on (spec
    /// §5.3 step 5): reported, if unsolved, as that one. `on_behalf`: the metavariable being
    /// solved whose scope forced the pruning (`from`'s value enters its value), or `None` for
    /// the intersection of two spines of `from` itself — what a scope failure on the remainder
    /// is explained by. Also the twin of a SOLVED `from` over its support, made solved,
    /// with `None`
    Pruned {
        from: MetaId,
        what: String,
        site: Span,
        on_behalf: Option<MetaId>,
    },
    /// a constituent of the data type the TYPE metavariable `from` was refined to when an exactly
    /// applied constructor of one data type met it (spec §4.5: the constructor forces
    /// that type applied to fresh arguments): a parameter or an index; `what` says which, for the
    /// report; reported, if unsolved, where `from` is decided. Likewise a component's type of the product that `from` was
    /// refined to when a tuple pattern met it. Also the type of a step that waits for `from`, which need not be a type (spec §4.5; messages call it a part of `from`)
    Refined {
        from: MetaId,
        what: String,
        site: Span,
    },
    /// a constituent (a parameter or an index; for a bare constructor's stated Π also an implicit
    /// field's placeholder; levels have `LevelOrigin::stated_by`) of the type a constructor of one data
    /// type STATES FOR ITSELF where no type is expected (spec §4.5 — one synthesizes as a function
    /// head does, with a metavariable per omitted argument of its data type);
    /// `what` says which; decided, if nothing else does, by putting
    /// the application where its data type is known. `short`: a parameter of a path constructor that lacks arguments or dimensions
    ConType {
        con: String,
        what: String,
        site: Span,
        short: bool,
    },
    /// one field of a record-typed metavariable η-split when a projection met it (spec §5.2):
    /// `from := λ x̄. record { …; field = ?this x̄; … }`; reported, if unsolved, as that field of
    /// that one
    Projected {
        from: MetaId,
        field: String,
        what: String,
        site: Span,
    },
}

impl Origin {
    /// `written`: how the head of the application is written at the site, if that is known (`Elab::head_to_write`). The sentence names the head so,
    /// as the line on what to write does. The datum `head` is the declared name either way.
    pub(crate) fn reported_under(
        &self,
        numbers: &antt_text::print::MetaNumbers,
        written: Option<&str>,
    ) -> crate::report::Origin {
        use crate::report::{Origin as ROrigin, OriginKind};
        let (kind, head, binder, from) = match self {
            Origin::Hole { .. } | Origin::Placeholder { .. } | Origin::Guarded { .. } => {
                (OriginKind::Placeholder, None, None, None)
            }
            Origin::Implicit {
                head, binder, how, ..
            } => (
                if *how == Some(How::ByResult) {
                    OriginKind::ResultDetermined
                } else {
                    OriginKind::Implicit
                },
                Some(head.clone()),
                Some(binder.name.clone()),
                None,
            ),
            Origin::Field { con, field, .. } => (
                OriginKind::Field,
                Some(con.clone()),
                Some(field.name.clone()),
                None,
            ),
            Origin::Pruned { from, .. } => {
                (OriginKind::Pruned, None, None, Some(numbers.shown(from.0)))
            }
            Origin::Refined { from, .. } => {
                (OriginKind::Refined, None, None, Some(numbers.shown(from.0)))
            }
            Origin::ConType { con, .. } => (OriginKind::ConType, Some(con.clone()), None, None),
            Origin::Projected { from, field, .. } => (
                OriginKind::Projected,
                None,
                Some(field.clone()),
                Some(numbers.shown(from.0)),
            ),
            // (solved when made, so never reported; named like an implicit of itself)
            Origin::Lifted { name, .. } => (OriginKind::Implicit, Some(name.clone()), None, None),
        };
        ROrigin {
            kind,
            head,
            binder,
            from,
            site: self.site(),
            describe: self.described_under(written),
        }
    }

    /// What the metavariable stands for, for the reader.
    pub fn describe(&self) -> String {
        self.described_under(None)
    }

    /// [`Self::describe`]; `written`: as for [`Self::reported_under`].
    pub(crate) fn described_under(&self, written: Option<&str>) -> String {
        let named = |declared: &str| match written {
            Some(written) => written.to_string(),
            None => crate::names::shown(declared).to_string(),
        };
        match self {
            Origin::Hole { .. } => "a hole".to_string(),
            Origin::Placeholder { .. } => "`_`".to_string(),
            // (true of one that waits and of one whose comparison has failed; short, because it
            // stands in the middle of messages whose one-line summary is capped, with the remedy
            // at their end: the note has the rest, `Elab::note_the_terms_that_wait`)
            Origin::Guarded { text, .. } if text.is_empty() => {
                "a term whose type antt has not confirmed".to_string()
            }
            Origin::Guarded { text, .. } => {
                format!("the term `{text}`{}", crate::report::NOT_CONFIRMED)
            }
            Origin::Implicit { head, binder, .. } => {
                format!(
                    "the implicit argument {binder} of `{head}`",
                    binder = binder.shown(),
                    head = named(head)
                )
            }
            Origin::Lifted { name, .. } => format!(
                "the `where`-bound function `{name}`",
                name = crate::names::shown(&name)
            ),
            Origin::Field { con, field, .. } => {
                format!(
                    "the implicit field {field} of constructor `{con}`",
                    field = field.shown(),
                    con = named(con)
                )
            }
            Origin::Pruned { what, .. }
            | Origin::Refined { what, .. }
            | Origin::ConType { what, .. } => what.clone(),
            Origin::Projected { field, what, .. } => format!(
                "the `.{field}` component of {what}",
                field = crate::names::label(field)
            ),
        }
    }

    pub fn site(&self) -> Span {
        match self {
            Origin::Hole { span } | Origin::Placeholder { span } | Origin::Guarded { span, .. } => {
                *span
            }
            Origin::Implicit { site, .. }
            | Origin::Lifted { site, .. }
            | Origin::Field { site, .. }
            | Origin::Pruned { site, .. }
            | Origin::Refined { site, .. }
            | Origin::ConType { site, .. }
            | Origin::Projected { site, .. } => *site,
        }
    }

    /// A definition that is shown under a metavariable's name, rather than something inferred.
    pub fn is_definition(&self) -> bool {
        matches!(self, Origin::Lifted { .. })
    }
}

/// The holes of a text, in the order of their places: each one's place, and its name if it has one ([`crate::scope::Scoped::holes`]).
pub(crate) type HolesOfTheText = std::sync::Arc<[(Span, Option<std::sync::Arc<str>>)]>;

/// Where the telling of a run that has guessed leaves what would fit.
#[derive(Default)]
pub(crate) struct WhatWaits {
    /// `Some`: it is wanted
    pub fits: std::cell::RefCell<Option<Vec<Fit>>>,
}

/// A blank's text is read once for each case or face that it stands in. This is one such reading: its place, what it is in words, its metavariable, and the ways in which the text there can write what it stands for in a run that guessed, the best first.
pub(crate) type Fit = (Span, String, MetaId, Vec<String>);

/// A [`WhatWaits`] that outlives its task.
pub(crate) type StillWaiting = std::rc::Rc<WhatWaits>;

/// An obligation left at the horizon (spec §5.7): the report's record of an unsolved
/// metavariable or level metavariable (§7.2 `Obligation`).
pub(crate) type Unsolved = crate::report::Obligation;

/// One run of the check of a term, by number: what the constraints left by its comparisons carry.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Guard(pub(crate) u32);

/// More level metavariables than a declaration can have: each takes tens of bytes, so this many would take over a hundred gigabytes. A level
/// metavariable is a level parameter past the declaration's own.
pub(crate) const LEVEL_METAS_MOST: u32 = 1 << 31;

/// How a level parameter reads that stands `k` past the declaration's own, in a term that the kernel shows.
pub(crate) fn spare_level_name(k: u32) -> String {
    match k.checked_sub(LEVEL_METAS_MOST) {
        None => format!("?ℓ{k}"),
        Some(j) => format!("?lemma-ℓ{j}"),
    }
}

/// The cold exit of a stack probe: unwinds as a store's limit does, calling no panic hook.
#[cold]
#[inline(never)]
pub(crate) fn stack_exhausted(stack: antt_terms::StackBudget) -> ! {
    std::panic::resume_unwind(Box::new(antt_terms::store::ResourceLimitExceeded {
        resource: antt_terms::store::Resource::Stack,
        bytes: 0,
        limit: stack.bytes() as u64,
        steps: 0,
    }))
}

/// What one position of a closed term's spine holds when it is applied back to its context: the
/// variable bound at this LEVEL of the context, or a proof `*`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SpineAt {
    Var(u32),
    Prf,
}

/// How to apply a lifted definition back to the context it was lifted from, from that context or
/// any extension of it (levels are stable under extension; only the indices are recomputed).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Spine(pub(crate) Vec<SpineAt>);

impl Spine {
    /// What the definition is applied to, in order.
    pub fn entries(&self) -> &[SpineAt] {
        &self.0
    }

    /// `head` applied to the telescope's entries as seen from a context of `depth` entries.
    ///
    /// # Panics
    /// If a context of `depth` entries lacks a variable that the definition is applied to.
    pub fn apply(&self, ts: &Terms, head: TmId, depth: u32) -> TmId {
        let mut t = head;
        for a in &self.0 {
            let a = match *a {
                SpineAt::Var(lvl) => {
                    assert!(
                        lvl < depth,
                        "a lifted definition applied outside its context"
                    );
                    ts.add(Tm::Var(Ix(depth - 1 - lvl)))
                }
                SpineAt::Prf => ts.add(Tm::Prf),
            };
            t = ts.add(Tm::App(t, a));
        }
        t
    }
}

/// A `where`-bound function as lifted by [`super::shows::meta::MetaCxt::define_closed`].
#[derive(Clone, Debug)]
pub(crate) struct Lifted {
    pub meta: MetaId,
    pub spine: Spine,
}

/// What one entry of a context contributes to a telescope closed over the whole of it,
/// kept on the step that bound the entry ([`super::Lin`]).
#[derive(Clone, Copy)]
pub(crate) enum ClosedEntry {
    /// a defined entry (a `let`): nothing
    Defined,
    /// a bound entry: its name, and its type as a term over the telescope's earlier entries
    Bound(antt_terms::syntax::Name, TmId),
}
