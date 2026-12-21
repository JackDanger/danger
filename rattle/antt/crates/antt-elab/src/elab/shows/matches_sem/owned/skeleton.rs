// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The label as a clause's left-hand side (18.2's `Skeleton`).

use super::*;
use crate::ast::ImplicitBinder;
use crate::elab::shows::written_out::{Holds, names_that_cover};
use crate::elab::shows::{View, view};
use antt_matches::sem::MayWrite;
use antt_terms::syntax::TmId;

const MOST_NAMES: usize = 128;

/// What a clause to paste does not take apart, though the match has ([`Reads::written_whole`]).
#[derive(Default)]
struct Wholes {
    /// the records that are written whole, each with its name, and the private fields
    records: Vec<(Slot, Option<NamedItem>)>,
    /// a slot that is written, and the constructor's slot, in such a record or in a column that is left out, whose pattern is written there
    moves: Vec<(Slot, Slot)>,
    /// how many of the first columns are not written at all: the implicit binders that an `elim` with no motive opens (12.2)
    left_out: usize,
}

impl<'v> Reads<'_, '_, '_, '_, 'v> {
    /// The label's slots in preorder, by a work list: a pattern nests as deep as its author likes.
    ///
    /// `proposed`: the refusal proposes it as a clause to write, and shows no term beside it. Then a variable that nothing names is a blank, as an author would write it: `f zero j _`. Anywhere else it
    /// keeps the name that the message's terms show it by, so that a reader can tell where `x'` stands.
    pub(super) fn skeleton(&mut self, label: &Label<K>, proposed: bool) -> m::Skeleton {
        (self.skeleton_naming(label, (proposed, proposed), None, None)).0
    }

    /// The label as it stands, with a blank for each variable that nothing names.
    pub(super) fn skeleton_with_blanks(&mut self, label: &Label<K>) -> m::Skeleton {
        self.skeleton_naming(label, (true, false), None, None).0
    }

    /// [`Reads::skeleton`], in which `named` keeps its name whatever that is: the clause's body is to name it. `to_paste`: it must read as a clause ([`Reads::written_whole`]).
    ///
    /// `by_names`: a constructor is proposed by the definitions marked `pattern` that share out its values. At the first place where those are several, by the one of this number, and how many
    /// there are is written back; at a later such place by none. The third part is a slot that keeps a place of its own: no definition is proposed that would hide it.
    ///
    /// Also returns the slot of each place.
    pub(super) fn skeleton_naming(
        &mut self,
        label: &Label<K>,
        (proposed, to_paste): (bool, bool),
        named: Option<MVar>,
        mut by_names: Option<(usize, &mut usize, Option<Slot>)>,
    ) -> (m::Skeleton, Vec<Option<Slot>>) {
        let of = self.function();
        let head = match label.form {
            Form::LocalElim => None,
            _ if self.judge.local.is_some() => None,
            Form::Clauses | Form::Statement => Some(self.function_named(of.name)),
        };
        // (asked as every proposal asks it: no for a `where` function, a member of a block and a function of a `module _` block, whatever fixity lines they have)
        let operator = head.is_some() && {
            let el = &*self.judge.el;
            let name = self.spelled(el.name(of.name));
            !el.toks.minted
                && crate::fixity::is_operator_name(&name)
                && (el.seen).in_operator_form_at(&el.place(), &el.whole_name_at(of.name), &name)
        };
        // each slot that is still to be written, with its binder, if an implicit place is written by it; the next one last
        // (no slot: an argument of a definition marked `pattern` that lies beneath a variable, or a field at which no name may stand)
        let mut todo: Vec<(Option<Slot>, Option<ImplicitBinder>)> =
            (label.columns.iter().enumerate().rev())
                .map(|(k, &slot)| {
                    let binder = (of.columns.get(k))
                        .and_then(|&column| of.skeleton.get(column).cloned().flatten());
                    (Some(slot), binder)
                })
                .collect();
        let (mut places, mut first) = (Vec::new(), true);
        let whole = match to_paste {
            true => self.written_whole(label, named),
            false => Wholes::default(),
        };
        todo.truncate(todo.len() - whole.left_out);
        let (mut wholes, mut labeled, mut stood) = (Vec::new(), Vec::new(), Vec::new());
        while let Some((slot, binder)) = todo.pop() {
            stood.push(slot);
            let Some(mut slot) = slot else {
                let (implicit, holds) = (None, m::SkeletonHolds::Variable { name: None });
                places.push(m::SkeletonPlace { implicit, holds });
                continue;
            };
            let implicit = match (label.row(slot).implicit, binder) {
                (true, Some(binder)) => Some(self.judge.el.named_implicit(&binder)),
                _ => None,
            };
            if let Some((_, name)) = whole.records.iter().find(|(record, _)| *record == slot) {
                wholes.push(places.len());
                let holds = m::SkeletonHolds::Variable { name: name.clone() };
                places.push(m::SkeletonPlace { implicit, holds });
                continue;
            }
            if let Some((_, from)) = whole.moves.iter().find(|(to, _)| *to == slot) {
                slot = *from;
            }
            let row = label.row(slot).clone();
            // (a refusal's label is settled where the refusal is made)
            let (value, ty) = row.held.as_held();
            // (a definition marked `pattern` does not stand at or around a constructor that was moved)
            if let (Parts::Con(..), Some(ty), Some((nth, of, kept))) =
                (&row.parts, ty, &mut by_names)
                && whole.moves.is_empty()
            {
                let mut names = self.names_for(label, (slot, ty), named);
                let holds_it = |from: &Slot| {
                    let mut todo = vec![*from];
                    std::iter::from_fn(|| {
                        let next = todo.pop()?;
                        todo.extend(label.row(next).parts.steps().map(|it| it.1));
                        Some(next)
                    })
                    .any(|it| Some(it) == *kept)
                };
                if *kept != Some(slot)
                    && !names.is_empty()
                    && holds_it(&slot)
                    && !(names.iter()).all(|(_, args)| args.iter().flatten().any(holds_it))
                {
                    names.clear();
                }
                let nth = match names.len() {
                    0 | 1 => names.len().checked_sub(1),
                    several => std::mem::take(&mut first).then(|| {
                        **of = several;
                        *nth
                    }),
                };
                if let Some((holds, args)) = nth.map(|nth| names.swap_remove(nth)) {
                    todo.extend(args.into_iter().rev().map(|slot| (slot, None)));
                    places.push(m::SkeletonPlace { implicit, holds });
                    continue;
                }
            }
            let holds = match (&row.parts, row.own) {
                (Parts::Con(c, slots), _) => {
                    let fields = self.implicit_binders(*c);
                    todo.extend(
                        (slots.iter().enumerate().rev())
                            .map(|(k, &part)| (Some(part), fields.get(k).cloned().flatten())),
                    );
                    m::SkeletonHolds::Con {
                        constructor: self.con_in_a_pattern(*c),
                        parts: slots.len() as u32,
                        operator: self.con_in_operator_form(*c),
                    }
                }
                (Parts::Tuple(slots, _), _) if slots.is_empty() => {
                    m::SkeletonHolds::Variable { name: None }
                }
                (Parts::Tuple(slots, labels), _) => {
                    for (k, &part) in slots.iter().enumerate().rev() {
                        let whole = matches!(label.row(part).parts, Parts::Whole);
                        let no_name = whole && self.may_write(label, slot, k) != MayWrite::APattern;
                        todo.push(((!no_name).then_some(part), None));
                    }
                    let by_labels = self.takes_no_tuple(label, slot);
                    labeled.extend(slots.iter().filter(|_| by_labels));
                    match by_labels {
                        true => m::SkeletonHolds::Record {
                            labels: (0..slots.len())
                                .map(|k| self.a_label(labels.nth(k)))
                                .collect(),
                        },
                        false => m::SkeletonHolds::Tuple {
                            parts: slots.len() as u32,
                        },
                    }
                }
                (Parts::Whole, Some(own)) => {
                    let again = (self.bound_again.iter()).find(|(old, _)| *old == own);
                    let shown = match again.map(|(_, new)| *new) {
                        Some(new) => self.variable(new),
                        None => self.named_by_its_print(value),
                    };
                    let name = shown.filter(|name| {
                        let blank = proposed && named != Some(own);
                        // (no pattern binds `p.0`)
                        let projection = to_paste && name.spelled().contains('.');
                        // (a label is no name for a part: at a field with implicit arguments none may stand)
                        let label = labeled.contains(&slot) && !self.is_named_in_the_text(own);
                        !(blank
                            && (projection || label || self.is_made_up(own, name, ty.is_none())))
                    });
                    match ty {
                        None => m::SkeletonHolds::Dimension { name },
                        Some(_) => m::SkeletonHolds::Variable { name },
                    }
                }
                (Parts::Whole, None) => m::SkeletonHolds::Decided {
                    value: self.term(value),
                },
            };
            places.push(m::SkeletonPlace { implicit, holds });
        }
        // (One spelling names one place. A record that is written whole gives way, and so does the second place of a variable whose constructor was written twice.)
        if !wholes.is_empty() || !whole.moves.is_empty() {
            let others = (0..places.len()).filter(|at| !wholes.contains(at));
            let mut taken: Vec<String> = Vec::new();
            for at in Vec::from_iter(others.chain(wholes.iter().copied())) {
                if let m::SkeletonHolds::Variable { name } | m::SkeletonHolds::Dimension { name } =
                    &mut places[at].holds
                {
                    name.take_if(|name| taken.iter().any(|it| it == name.spelled()));
                    taken.extend(name.iter().map(|name| name.spelled().to_string()));
                }
            }
        }
        // A variable hides a module of its spelling in the patterns of its own clause: beside `lib.Low.pa` a variable `lib` is proposed as a blank. Not the one that the
        // proposal's right-hand side names.
        if proposed {
            let kept = named.and_then(|x| self.variable(x));
            let first_of_a_path = |place: &m::SkeletonPlace| match &place.holds {
                m::SkeletonHolds::Con {
                    constructor: con, ..
                } => (con.spelled().split_once('.')).map(|(first, _)| first.to_string()),
                _ => None,
            };
            let hidden: Vec<String> = places.iter().filter_map(first_of_a_path).collect();
            for place in &mut places {
                if let m::SkeletonHolds::Variable { name } | m::SkeletonHolds::Dimension { name } =
                    &mut place.holds
                    && let Some(written) = name
                    && hidden.iter().any(|first| first == written.spelled())
                    && kept
                        .as_ref()
                        .is_none_or(|kept| kept.spelled() != written.spelled())
                {
                    *name = None;
                }
            }
        }
        let skeleton = m::Skeleton {
            head,
            operator,
            arguments: (label.columns.len() - whole.left_out) as u32,
            places,
        };
        (skeleton, stood)
    }

    /// The match opens a record by itself where an index equation wants a component (4.7, 8.2). If no clause takes that record apart, and it takes no tuple pattern or the body names a projection of
    /// it (`named`, as `p.1`), it is written whole; a private field is written as a blank. Each constructor in those, or in a column that is left out, goes to the slots that an equation has decided to its value and at which some
    /// clause writes a constructor. If one would then be written nowhere, the label is written as it stands.
    fn written_whole(&mut self, label: &Label<K>, named: Option<MVar>) -> Wholes {
        let parts = |slot: Slot| match &label.row(slot).parts {
            Parts::Con(_, parts) | Parts::Tuple(parts, _) => &parts[..],
            Parts::Whole => &[],
        };
        let shown = named.and_then(|x| self.variable(x));
        let projected = shown.as_ref().and_then(|x| x.spelled().split_once('.'));
        // whether `named` lies as many parts beneath `slot` as `path` has labels
        let leads_to_it = |slot: Slot, path: &str| {
            let mut level = vec![slot];
            for _ in path.split('.') {
                level = level.into_iter().flat_map(parts).copied().collect();
            }
            level.iter().any(|slot| label.row(*slot).own == named)
        };
        let (mut wholes, mut outside) = (Wholes::default(), Vec::new());
        if label.form == Form::LocalElim && self.judge.cases_of.is_none() {
            wholes.left_out = label.columns.len().saturating_sub(1);
        }
        let (left_out, written) = label.columns.split_at(wholes.left_out);
        let mut todo = written.to_vec();
        while let Some(slot) = todo.pop() {
            if let Parts::Tuple(..) = label.row(slot).parts
                && let projected = projected.filter(|(_, path)| leads_to_it(slot, path))
                && (projected.is_some() || self.takes_no_tuple(label, slot))
                && let Some(written) = self.judge.name_of_the_whole(self.member, label, slot)
            {
                let el = &*self.judge.el;
                let name = (projected.map(|(name, _)| el.named_bare(name, None)))
                    .or_else(|| written.map(|tok| el.named_at(tok)));
                wholes.records.push((slot, name));
            } else {
                outside.push(slot);
                for (k, part) in parts(slot).iter().enumerate() {
                    match self.is_private(label, slot, k) {
                        true => wholes.records.push((*part, None)),
                        false => todo.push(*part),
                    }
                }
            }
        }
        if wholes.records.is_empty() && left_out.is_empty() {
            return wholes;
        }
        let mut taken_apart = outside.clone();
        taken_apart.retain(|slot| matches!(label.row(*slot).parts, Parts::Con(..)));
        let mut asked = self.judge.decided_and_matched(self.member, label);
        asked.retain(|slot| outside.contains(slot));
        let [taken_apart, asked] = [taken_apart, asked].map(|slots| {
            Vec::from_iter(
                slots
                    .into_iter()
                    .map(|slot| (slot, self.held_at(label, slot))),
            )
        });
        let (ts, stack) = (self.judge.el.terms(), self.judge.el.seen.stack());
        let free = &mut crate::elab::shows::termmap::Uncounted::in_a_task(stack);
        // each slot with whether it lies where nothing is written
        let records = wholes.records.iter().map(|(slot, _)| slot);
        let mut todo = Vec::from_iter(records.chain(left_out).map(|slot| (*slot, true)));
        while let Some((slot, mut hidden)) = todo.pop() {
            match label.row(slot).parts {
                Parts::Tuple(..) if !hidden && self.takes_no_tuple(label, slot) => {
                    wholes.records.push((slot, None));
                    hidden = true;
                }
                Parts::Con(..) if hidden => {
                    let its = self.held_at(label, slot);
                    let mut same = |(_, other): &&(Slot, TmId)| {
                        crate::elab::shows::termmap::alike_where_read(ts, free, its, *other)
                    };
                    let before = wholes.moves.len();
                    (wholes.moves)
                        .extend(asked.iter().filter(&mut same).map(|(to, _)| (*to, slot)));
                    hidden = wholes.moves.len() == before;
                    // (a slot that was itself taken apart has this constructor, but not what lies beneath it)
                    if hidden && !taken_apart.iter().any(|other| same(&other)) {
                        return Wholes::default();
                    }
                }
                _ => {}
            }
            todo.extend(parts(slot).iter().map(|part| (*part, hidden)));
        }
        wholes
    }

    /// Whether what `slot` holds is of a record type at which no tuple pattern stands (8.1).
    fn takes_no_tuple(&mut self, label: &Label<K>, slot: Slot) -> bool {
        (label.row(slot).held.as_held().1).is_some_and(|ty| {
            matches!(
                view(self.judge.st, ty),
                View::Record { .. } | View::Labeled(_)
            )
        })
    }

    /// What a pattern may write at part `k` of `slot`.
    fn may_write(&mut self, label: &Label<K>, slot: Slot, k: usize) -> MayWrite {
        let row = label.row(slot);
        let ty = (row.held.as_held().1).filter(|_| matches!(row.parts, Parts::Tuple(..)));
        match ty.map(|ty| view(self.judge.st, ty)) {
            Some(View::Record { id, .. }) => self.judge.may_write(id, k),
            _ => MayWrite::APattern,
        }
    }

    /// Whether that part is a field that cannot be named here.
    fn is_private(&mut self, label: &Label<K>, slot: Slot, k: usize) -> bool {
        self.may_write(label, slot, k) == MayWrite::Nothing
    }

    /// Whether `y` is such a field.
    pub(super) fn is_a_private_field(&mut self, label: &Label<K>, y: MVar) -> bool {
        label.in_order().into_iter().any(|slot| {
            let mut parts = label.row(slot).parts.steps();
            let k = parts.position(|(_, part)| label.row(part).own == Some(y));
            k.is_some_and(|k| self.is_private(label, slot, k))
        })
    }

    /// What `slot` holds, computed at its head.
    fn held_at(&mut self, label: &Label<K>, slot: Slot) -> TmId {
        let value = label.row(slot).held.as_held().0;
        let value = self.judge.st.head_in_a_share(value);
        self.here.k.quote(self.judge.st, value)
    }

    /// The definitions marked `pattern` that share out what `slot`, of type `ty`, holds: each as a proposal writes it, with the slots of its arguments.
    fn names_for(
        &mut self,
        label: &Label<K>,
        (slot, ty): (Slot, Val),
        named: Option<MVar>,
    ) -> Vec<(m::SkeletonHolds, Vec<Option<Slot>>)> {
        let free = |slot: Slot| {
            let row = label.row(slot);
            matches!(row.parts, Parts::Whole) && (named.is_none() || row.own != named)
        };
        let at = |slot: Slot| match &label.row(slot).parts {
            Parts::Con(c, slots) => {
                let (implicit, explicit): (Vec<Slot>, _) =
                    slots.iter().partition(|field| label.row(**field).implicit);
                match implicit.into_iter().all(free) {
                    true => Holds::Con(*c, explicit),
                    false => Holds::Itself,
                }
            }
            Parts::Tuple(slots, _) => Holds::Tuple(slots.clone()),
            Parts::Whole if free(slot) && label.row(slot).own.is_some() => Holds::Anything,
            Parts::Whole => Holds::Itself,
        };
        let (el, st, here) = (&mut *self.judge.el, &mut *self.judge.st, &self.here);
        let (mut fit, mut patterns) = (Vec::new(), Vec::new());
        for (name, g, it) in el.patterns_to_propose(here, st) {
            let Some(args) = it
                .arguments_at(slot, &at)
                .filter(|_| fit.len() < MOST_NAMES)
            else {
                continue;
            };
            if el.fits_at(&here.k, st, (g, &it), ty) {
                fit.push((name, g, args));
                patterns.push(it.at_blanks());
            }
        }
        if fit.is_empty() {
            return Vec::new();
        }
        let case = el.as_a_pattern(st, slot, &at);
        let used = names_that_cover(el, st, &here.k, (case, ty), &patterns);
        let each = used.into_iter().flatten().map(|k| {
            let (name, g, args) = &fit[k];
            let whole = el.whole_name_of(el.seen.kernel_of(*g)).expect("admitted");
            let holds = m::SkeletonHolds::Con {
                constructor: el.named_so(&crate::names::written(name), Some(whole)),
                parts: args.len() as u32,
                operator: !el.toks.minted
                    && crate::fixity::is_operator_name(name)
                    && el.seen.in_operator_form_at(&el.place(), whole, name),
            };
            (holds, args.clone())
        });
        each.collect()
    }

    fn is_named_in_the_text(&self, x: MVar) -> bool {
        (self.stands.iter()).any(|(y, stands)| *y == x && stands.named_in_the_text)
    }

    /// Whether a proposal writes a blank for `x`. The name by which `x` is shown is nobody's: no clause of the text writes it, and it is the word that the judge falls back on where the signature or the declaration has no name either
    /// (`Judge::name_for`, `Judge::fresh_dims`), with whatever the printer put after it to tell it apart. (A binder that its declaration does call `x` is taken for one too; then a proposal has a blank
    /// where it could have had that name.)
    fn is_made_up(&self, x: MVar, name: &NamedItem, dimension: bool) -> bool {
        let bare = (name.spelled())
            .trim_end_matches(|c: char| c == '\'' || c == '′' || c.is_ascii_digit());
        // (Nor does a proposal write a name that a pattern would not bind: a field that is declared under an operator's name, or spelled as a constructor is. The text's own names do bind.)
        !self.is_named_in_the_text(x)
            && (bare == if dimension { "i" } else { "x" }
                // (a prime is the printer's, put there to tell the binder's declared name from something else in scope: the name is then nobody's)
                || name.spelled().ends_with(['\'', '′'])
                || self
                    .is_read_as_something_else_in_a_pattern(&self.judge.el.place(), name.spelled()))
    }

    /// Of each field of a constructor, in order, its binder if it is implicit.
    pub(super) fn implicit_binders(&self, c: ConRef) -> Vec<Option<ImplicitBinder>> {
        let data = self.judge.el.seen.directory();
        let declared = (data.global_of_conref(c)).and_then(|g| data.constructors_of_any(g));
        (declared.iter().flat_map(|declared| &declared.fields))
            .map(|field| field.implicit.clone())
            .collect()
    }
}
