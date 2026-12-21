// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an editor is told: types at nodes, names and binders, fields at labels, and what was filled in.
//! A run takes notes, and looks no further than at a goal's head as it stands. The notes are worked out when the group
//! ends, beside its meter, so that no verdict hangs on the editor.

use crate::call::{Const, Head, Leading, Prefix, binder};
use crate::fit::{At, Call, Slot};
use crate::{Cx, El, Sort};
use antt_tree::Place;
use antt_tree::finding::parts::Sortless;
use antt_tree::finding::{BlankOrigin, Shown, Thing};
use antt_tree::ids::{Ref, Table};
use antt_tree::made::{Filled, Hover, Hovered, Shows};
use antt_tree::syntax::{ArgKind, Marks, Tm as Text, TmId, Var};
use antt_values::data::spine;
use antt_values::hash::Map;
use antt_values::{BitSet, BlankId, Lenv, Levels, Name, Node, RecId, Scope, Tm, Val, View};

pub enum Noted {
    Plain(Hovered, Shows),
    Typed(Hovered, fn(Shown) -> Shows, Val),
    Term(TmId, Tm, Val),
    Bound(Var),
    /// a label, with the type of its value
    Label(Place, Val),
    Head(TmId, Prefix),
    /// a name that a tactic has read as this term, whose last so many arguments the text leaves out
    ReadAs(TmId, Tm, usize),
    Round(Box<Round>),
    /// the head of that number is applied to something that is no function
    Broken(u32),
    /// the application that it heads is refused: the level arguments so far, and which of them are not known
    Refused(Box<Round>, Levels, BitSet),
    /// the application that it heads is whole
    Used(u32),
    Written(Place, Tm),
    /// an argument in a declaration's own types
    LeftOut(Place, BlankOrigin, Tm),
    Goal(TmId, Val),
}

impl Noted {
    /// The head whose round it is, and its terms.
    fn terms(&mut self) -> (u32, &mut [Tm]) {
        match self {
            Noted::Round(it) => (it.head, &mut it.terms),
            Noted::Term(_, t, _)
            | Noted::ReadAs(_, t, _)
            | Noted::Written(_, t)
            | Noted::LeftOut(_, _, t) => (NONE, std::slice::from_mut(t)),
            _ => (NONE, &mut []),
        }
    }
}

/// A constant or term at as many arguments as its type shows places.
pub struct Round {
    head: u32,
    of: TmId,
    thing: Thing,
    con: bool,
    /// how many places lead, and the skeleton after them
    silent: usize,
    skeleton: u32,
    scope: Scope,
    slots: Vec<Slot>,
    terms: Vec<Tm>,
    values: Vec<Val>,
    cod: Tm,
}

/// no head is noted
pub const NONE: u32 = u32::MAX;

fn covers(outer: Place, inner: Place) -> bool {
    outer.start <= inner.start && inner.end <= outer.end
}

impl El<'_, '_> {
    #[cold]
    fn noted(&mut self, cx: Cx, it: Noted) -> u32 {
        if self.ambient(cx).again != 0 {
            return NONE;
        }
        self.told.hovers.push((cx, it));
        self.told.hovers.len() as u32 - 1
    }

    /// Work for a reader, whose steps are not the run's. Nothing, if it meets a limit.
    pub fn uncounted<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        let work = |el: &mut Self| {
            el.looks.passes(antt_tree::looks::Door::ForAReader);
            work(el)
        };
        let form = self.lifts.for_a_form;
        let done = antt_values::view::for_a_reader(self, |el| el.m, work);
        self.lifts.for_a_form = form;
        done.map_err(|it| self.looks.felt(crate::limit_of(it))).ok()
    }

    #[inline]
    pub fn hover(&mut self, cx: Cx, it: impl FnOnce() -> Noted) {
        if self.mode.hovers {
            self.noted(cx, it());
        }
    }

    /// `how`: `Shows::Checked` or `Shows::Synthesized`.
    #[inline]
    pub fn hover_node(&mut self, cx: Cx, e: TmId, how: fn(Shown) -> Shows, tm: Tm, ty: Val) {
        if self.mode.hovers {
            self.noted(cx, Noted::Typed(Hovered::Node(e), how, ty));
            self.noted(cx, Noted::Term(e, tm, ty));
        }
    }

    /// A λ that the text does not write stands around `e`, which has its type beneath.
    pub fn inserts_before(&self, e: TmId, goal: crate::Goal) -> bool {
        let binds = matches!(
            self.tree[e],
            Text::Lam(..) | Text::Elim { subject: None, .. } | Text::Unfold(..)
        );
        !binds && self.place(goal.ahead).0.is_some()
    }

    #[cold]
    pub fn note_the_goal(&mut self, cx: Cx, e: TmId, ty: Val) {
        let head = self.m.open(ty);
        let (table, id, sort) = match self.m.view(head) {
            View::Call(d, ..) | View::Rigid(d, ..) => (Table::Def, d.0, 0),
            View::Data(d, sort, ..) => (Table::Data, d.0, sort),
            View::Record(r, ..) => (Table::Record, r.0, 0),
            _ => return,
        };
        if (self.looks).parts_are_wanted(Ref(table, self.m.outer_id(id).1), sort) {
            self.noted(cx, Noted::Goal(e, ty));
        }
    }

    pub fn hover_name(&mut self, cx: Cx, at: Hovered, ty: Val) {
        self.hover(cx, || Noted::Typed(at, Shows::Name, ty));
    }

    #[inline]
    pub fn hover_type(&mut self, cx: Cx, e: TmId, tm: Tm, sort: Sort) {
        if !self.mode.hovers {
            return;
        }
        let sortless = match sort {
            Sort::Kan(l) => {
                return self.hover_node(cx, e, Shows::Checked, tm, self.m.universe_at(l));
            }
            Sort::Pre => Sortless::Pretype,
            Sort::Interval => Sortless::Interval,
            Sort::Cof => Sortless::Cofibrations,
            Sort::Proof => Sortless::Proofs,
        };
        if sort == Sort::Pre {
            self.noted(cx, Noted::Term(e, tm, Val::NONE));
        }
        let it = Noted::Plain(Hovered::Node(e), Shows::Sortless(sortless));
        self.noted(cx, it);
    }

    pub fn hover_field(&mut self, cx: Cx, at: Hovered, r: Option<RecId>, k: usize, given: bool) {
        if let (true, Some(r)) = (self.mode.hovers, r) {
            let (record, k) = (self.m.outer_id(r.0).1, k as u32);
            self.noted(cx, Noted::Plain(at, Shows::Field { record, k, given }));
        }
    }

    /// Of the fields noted since `from`, on the way to one, that one counts; `of`: the projection.
    pub fn the_last_field_counts(&mut self, from: usize, of: Option<TmId>) {
        let all = &mut self.told.hovers;
        if all.len() > from {
            all.drain(from..all.len() - 1);
            if let (Some(e), Some((_, Noted::Plain(at, _)))) = (of, all.last_mut()) {
                *at = Hovered::LabelOf(e);
            }
        }
    }

    /// What was noted since `from` is told if the run ends here, as far as nothing in it is given up.
    pub fn keep_hovers_aside(&mut self, from: usize) {
        let mut these = self.told.hovers.split_off(from);
        if !self.nothing_open() {
            these.retain(|it| match it.1 {
                Noted::Typed(_, _, ty) => self.uncounted(|el| el.first_open(ty)) == Some(None),
                _ => matches!(it.1, Noted::Plain(..) | Noted::Bound(_)),
            });
        }
        let (at, before) = &self.told.refused_hovers;
        if *at != from || before.len() <= these.len() {
            self.told.refused_hovers = (from, these);
        }
    }

    /// Adds the notes kept from a dropped try, with withdrawn definitions written out. A note that names one with no body tells nothing more.
    pub(crate) fn takes_the_hovers_kept_aside(&mut self) {
        let mut all = std::mem::take(&mut self.told.refused_hovers.1);
        if all.is_empty() {
            return;
        }
        // (each body names earlier ones alone, and a term comes after its parts: so a part is gone through once)
        let gone = self.items.withdrawn.sorted();
        let mut todo = Vec::from_iter(gone.iter().filter_map(|it| it.1.1).flatten());
        let (bodies, some) = (todo.len(), !gone.is_empty());
        let terms = all.iter_mut().flat_map(|it| &*it.1.terms().1);
        todo.extend(terms.filter(|t| some && **t != Tm(0)));
        todo[bodies..].sort_unstable_by_key(|t| t.0);
        let mut done: Map<Tm, Option<Tm>> = Map::default();
        for t in todo {
            let written = self.unless_it_stops(|el| {
                let (mut met, mut lost) = (false, false);
                let new = el.m.rewrite(t, &mut |m, part, _| {
                    let its = done.get(&part).copied().or_else(|| {
                        let both = el.items.withdrawn.get(&m.terms.def(part)?.0)?.1;
                        let both = both.map(|it| it.map(|t| done.get(&t).copied().flatten()));
                        Some(match both {
                            Some([Some(ty), Some(body)]) => Some(m.out().mk(Node::The(ty, body))),
                            _ => None,
                        })
                    })?;
                    (met, lost) = (met || its != Some(part), lost || its.is_none());
                    its.or(Some(part))
                });
                (!lost).then_some(if met { new } else { t })
            });
            done.insert(t, written.flatten());
        }
        for (cx, mut it) in all {
            let (head, terms) = it.terms();
            let put = |t: &mut Tm| done.get(t).map_or(Some(*t), |it| *it).map(|it| *t = it);
            let stands = terms.iter_mut().try_for_each(put);
            let it = stands.map_or(Noted::Broken(head), |()| it);
            self.told.hovers.push((cx, it));
        }
    }

    /// The head of the application that is applied next.
    #[inline]
    pub fn hover_head(&mut self, cx: Cx, e: TmId, prefix: Prefix) {
        if self.mode.hovers {
            self.told.head = Some(self.noted(cx, Noted::Head(e, prefix)));
        }
    }

    /// The text beneath is one more reading of a clause.
    pub fn in_a_copy(&mut self, cx: Cx) -> Cx {
        if !self.mode.hovers {
            return cx;
        }
        self.told.copies += 1;
        let copy = self.told.copies;
        self.with_ambient(cx, |it| it.copy = copy)
    }

    #[cold]
    pub fn hover_round(
        &mut self,
        (cx, of, head): (Cx, TmId, u32),
        (c, slots, terms): (&Call, Vec<Slot>, Vec<Tm>),
        (leading, skeleton): (Option<Leading>, u32),
    ) {
        let silent = self.how_many(leading);
        let it = Round {
            head,
            of,
            thing: c.head,
            con: c.con.is_some(),
            silent,
            skeleton,
            scope: c.scope,
            slots,
            terms,
            values: self.calls.values[c.base..][..c.len].to_vec(),
            cod: c.cod,
        };
        self.noted(cx, Noted::Round(Box::new(it)));
    }

    /// A constructor `of` a chain, as a round of its own. `all`: the values of its parameters, then anything for its fields.
    #[cold]
    pub fn hover_link(
        &mut self,
        (cx, of): (Cx, TmId),
        (thing, skeleton, mut cod): (Thing, u32, Tm),
        (scope, all): (Scope, Val),
        fields: &[Tm],
    ) {
        let (args, mut values) = (self.head_and_args(of).1, self.m.parts(all).to_vec());
        values.push(Val::STAR);
        let (silent, mut slots) = (values.len() - fields.len(), Vec::new());
        while let Node::Pi(dom, rest) = self.m.node(cod) {
            let arg = (slots.len().checked_sub(silent)).map(|k| self.tree[args][k]);
            let (is, at) = match arg.map(|it| (it.kind, it.upto)) {
                Some((ArgKind::Explicit(e), upto)) => (At::Text(e), upto),
                _ => (At::Found, self.tree.at(of)),
            };
            let (by_name, applied, was) = (false, false, None);
            slots.push(Slot {
                dom,
                is,
                at,
                by_name,
                applied,
                was,
                lacks: None,
            });
            cod = rest;
        }
        let it = Round {
            head: NONE,
            of,
            thing,
            con: true,
            silent,
            skeleton,
            scope,
            slots,
            terms: [&vec![Tm(0); silent], fields].concat(),
            values,
            cod,
        };
        self.noted(cx, Noted::Round(Box::new(it)));
    }

    #[cold]
    pub fn hover_refused(&mut self, (cx, of, head): (Cx, TmId, u32), c: &mut Call, all: &[Slot]) {
        let left_out = |it: &&Slot| matches!(it.is, At::Omitted(_) | At::Instance(_));
        let slots = Vec::from_iter(all.iter().filter(left_out).copied());
        let (levels, star) = (self.instance(c).levels(), self.mk(Node::Star));
        let it = Round {
            head,
            of,
            thing: c.head,
            con: c.con.is_some(),
            silent: 0,
            skeleton: 0,
            scope: c.scope,
            terms: vec![star; slots.len()],
            slots,
            values: Vec::new(),
            cod: c.cod,
        };
        self.noted(cx, Noted::Refused(Box::new(it), levels, c.open.clone()));
    }

    fn place_hovered(&self, at: Hovered) -> Place {
        match at {
            Hovered::Node(e) | Hovered::Head(e) | Hovered::LabelOf(e) => self.tree.at(e),
            Hovered::Binder(x) => self.tree[x].at,
            Hovered::Token(at) | Hovered::Formula(at) => at,
        }
    }

    /// The values of the arguments, where `terms` has them.
    fn passed_in(&mut self, cx: Cx, it: &Round) -> Vec<Val> {
        let each = |(&t, &v)| if t == Tm(0) { v } else { self.later(cx, t) };
        it.terms.iter().zip(&it.values).map(each).collect()
    }

    /// The type of a declared type, with its binders as they are declared.
    fn with_its_names(&mut self, what: Const, mut ty: Tm) -> Tm {
        let names = match what {
            Const::Data(d, sort) => {
                let data = self.m.data(d);
                [&data.names[..], &data.sorts[sort as usize].names].concat()
            }
            Const::Record(r) => self.m.record(r).names.to_vec(),
            _ => return ty,
        };
        let mut all = Vec::new();
        while let (Node::Pi(dom, rest), Some(&x)) = (self.m.node(ty), names.get(all.len())) {
            all.push((x, dom));
            ty = rest;
        }
        (all.into_iter().rev()).fold(ty, |t, (x, dom)| self.m.out().pi(x, dom, t))
    }

    /// The type of a constant at what leads, where no round tells its levels. `open`: those that a refused round had not found.
    fn type_unapplied(&mut self, cx: Cx, p: Prefix, open: Option<&BitSet>) -> Option<Val> {
        let Head::Const(_, ty, levels, leading) = p.head else {
            return None;
        };
        let mut c = self.call(
            &p,
            ty,
            levels,
            Scope::empty(Lenv::new(levels.all, cx.k.held())),
            None,
        );
        if let Some(open) = open {
            (c.open, c.left_out.0) = (open.clone(), open.clone());
        }
        self.make_all_levels(&mut c);
        let levels = self.instance(&mut c).levels();
        let n = self.how_many(Some(leading));
        let each = |k| match leading {
            Leading::Blocks(_) => Some(self.block_parameter(cx, k, p.at).ok()?.0.val),
            Leading::ParamsOf(of) => Some(self.m.params(of).get(k)),
            Leading::Passed(of) => Some(self.m.part(of, k)),
            Leading::Shown(of) => Some(self.m.part(of, k)).filter(|&it| it != Val::STAR),
            Leading::Stated(..) => None,
        };
        let values = (0..n).map(each).collect::<Option<Vec<_>>>()?;
        let scope = Scope::empty(Lenv::new(levels, cx.k.held()));
        self.past_leading(scope, ty, &values)
    }

    fn past_leading(&mut self, scope: Scope, ty: Tm, values: &[Val]) -> Option<Val> {
        let past = |t, _| match self.m.node(t) {
            Node::Pi(_, cod) => Some(cod),
            _ => None,
        };
        let text = values.iter().try_fold(ty, past)?;
        Some(self.m.eval_with(scope, values, text))
    }

    fn filling(
        &mut self,
        cx: Cx,
        at: Place,
        origin: BlankOrigin,
        of: Option<TmId>,
        t: Tm,
    ) -> Filled {
        let asked = self.mode.asked.fillings.expect("asked");
        let read = at.start <= asked.end && asked.start <= at.end;
        let t = if read { t } else { self.mk(Node::Star) };
        let term = self.show_tm(cx, t);
        Filled {
            at,
            origin,
            of,
            term,
            read,
        }
    }

    fn fillings_of(&mut self, cx: Cx, it: &Round, into: &mut Vec<Filled>) {
        for (slot, &t) in it.slots.iter().zip(&it.terms) {
            let (name, instance) = match slot.is {
                At::Blank(e) => {
                    let at = self.tree.at(e);
                    into.push(self.filling(cx, at, BlankOrigin::Written, None, t));
                    continue;
                }
                At::Omitted(name) => (name, false),
                At::Instance(name) => (name, true),
                _ => continue,
            };
            let (head, binder) = (it.thing, binder(name, instance));
            let origin = match it.con {
                true => BlankOrigin::Field {
                    con: head,
                    field: binder,
                },
                false => BlankOrigin::Implicit {
                    head,
                    binder,
                    by_result: false,
                },
            };
            let at = if it.con { self.tree.at(it.of) } else { slot.at };
            into.push(self.filling(cx, at, origin, Some(it.of), t));
        }
    }

    fn fillings_of_a_name(
        &mut self,
        cx: Cx,
        (e, t, left_out): (TmId, Tm, usize),
        into: &mut Vec<Filled>,
    ) {
        let (Text::Global(g, _) | Text::FromOutside(g)) = self.tree[e] else {
            return;
        };
        let (all, args) = (&self.looks.row(g).telescope, spine(self.m.terms, t).1);
        let given = args.len().saturating_sub(left_out);
        for (it, &t) in all.iter().skip(given).flatten().zip(&args[given..]) {
            let origin = BlankOrigin::Implicit {
                head: Thing::Item(g),
                binder: binder(self.m.name(&it.name), it.instance),
                by_result: false,
            };
            into.push(self.filling(cx, self.tree.at(e), origin, Some(e), t));
        }
    }

    /// Each argument in braces, or else in `⦃ ⦄`, that a whole call leaves out, with what was found for it.
    pub fn omitted_in_calls(&mut self, braces: bool) -> Vec<(Place, Name, Result<Tm, BlankId>)> {
        let mut all = Vec::new();
        for (cx, it) in std::mem::take(&mut self.told.hovers) {
            let Noted::Round(it) = it else { continue };
            for (slot, t) in it.slots.iter().zip(it.terms) {
                if let (At::Omitted(name), true) | (At::Instance(name), false) = (slot.is, braces) {
                    all.push((slot.at, name, Ok(self.m.zonk(cx.k, t))));
                }
            }
        }
        all
    }

    /// What one note comes to. `all`: the notes from this one on.
    fn worked_out(&mut self, first: u32, all: &[(Cx, Noted)], say: &mut Vec<(Hovered, Shows)>) {
        let (cx, asked) = (all[0].0, self.mode.asked);
        let inside = |el: &Self, at| {
            asked
                .within
                .is_none_or(|it| covers(it, el.place_hovered(at)))
        };
        let around = |el: &Self, e| (asked.terms_over).is_some_and(|it| covers(el.tree.at(e), it));
        match &all[0].1 {
            Noted::Plain(at, it) => say.push((*at, it.clone())),
            &Noted::Typed(at, how, ty) if inside(self, at) => {
                say.push((at, how(self.show(cx, ty))))
            }
            &Noted::Term(e, t, ty) if around(self, e) => {
                let (t, ty) = (self.show_tm(cx, t), ty.some().map(|ty| self.show(cx, ty)));
                say.push((Hovered::Node(e), Shows::Term(t, ty)));
            }
            &Noted::Bound(x) if inside(self, Hovered::Binder(x)) => {
                let star = self.mk(Node::Star);
                say.push((Hovered::Binder(x), Shows::Bound(self.show_tm(cx, star))));
            }
            &Noted::Label(at, ty) if inside(self, Hovered::Token(at)) => {
                let ty = self.m.former(ty);
                say.push((Hovered::Token(at), Shows::Name(self.show(cx, ty))));
            }
            &Noted::Head(e, prefix) => self.of_a_head((cx, e, prefix), first, &all[1..], say),
            Noted::Round(it) => {
                let values = self.passed_in(cx, it);
                for (p, slot) in it.slots.iter().enumerate() {
                    let sorted = matches!(
                        self.m.node(slot.dom),
                        Node::Interval | Node::CofSort | Node::PrfSort(_)
                    );
                    let (At::Text(e) | At::Blank(e), false) = (slot.is, sorted) else {
                        continue;
                    };
                    let (typed, term) = (inside(self, Hovered::Node(e)), around(self, e));
                    if typed || term {
                        let ty = self.m.eval_with(it.scope, &values[..p], slot.dom);
                        let ty = self.show(cx, ty);
                        say.extend(typed.then_some((Hovered::Node(e), Shows::Checked(ty))));
                        if term {
                            let t = self.show_tm(cx, it.terms[p]);
                            say.push((Hovered::Node(e), Shows::Term(t, Some(ty))));
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn of_a_head(
        &mut self,
        (cx, e, mut prefix): (Cx, TmId, Prefix),
        number: u32,
        later: &[(Cx, Noted)],
        say: &mut Vec<(Hovered, Shows)>,
    ) {
        let (h, section) = match self.tree[e] {
            Text::Section(h, _) => (h, true),
            _ => (self.head_and_args(e).0, false),
        };
        let operator = self.tree.marks(e).has(Marks::OPERATOR);
        let (Text::Var(_)
        | Text::Global(..)
        | Text::FromOutside(_)
        | Text::Con(_)
        | Text::OwnCon(..)
        | Text::Sibling(_)
        | Text::Where(_)
        | Text::Derived { .. }
        | Text::Proj(..)
        | Text::ProjN(..)) = self.tree[h]
        else {
            return;
        };
        let (asked, head) = (self.mode.asked, self.tree.at(h));
        let typed = operator || asked.within.is_none_or(|it| covers(it, head));
        let term = h != e && !operator && asked.terms_over.is_some_and(|it| covers(head, it));
        if !typed && !term {
            return;
        }
        let (mut rounds, mut whole, mut open) = (Vec::new(), false, None);
        for (_, it) in later {
            match it {
                Noted::Round(it) if it.head == number => rounds.push(&**it),
                &Noted::Broken(of) if of == number => break,
                Noted::Refused(it, found, not) if it.head == number => {
                    if let (Head::Const(_, _, levels, _), true) =
                        (&mut prefix.head, rounds.is_empty())
                    {
                        (levels.all, open) = (*found, Some(not));
                    }
                    break;
                }
                &Noted::Used(of) if of == number => {
                    whole = true;
                    break;
                }
                _ => {}
            }
        }
        if let Head::Const(what, ty, ..) = &mut prefix.head {
            *ty = self.with_its_names(*what, *ty);
        }
        let ty = match (prefix.head, rounds.first()) {
            (Head::Term(_, ty), _) => Some(ty),
            (Head::Const(Const::Con(_) | Const::Short(_) | Const::PathCon(_), ..), _) => None,
            (Head::Const(_, ty, ..), Some(first)) => {
                let values = self.passed_in(cx, first);
                self.past_leading(first.scope, ty, &values[..first.silent])
            }
            _ => self.type_unapplied(cx, prefix, open),
        };
        let Some(ty) = ty else { return };
        if term {
            let t = match (prefix.head, rounds.first()) {
                (Head::Term(out, _), _) => Some(out.tm),
                (Head::Const(what, ..), Some(first)) => {
                    let ls = first.scope.lv.levels();
                    let f = self.m.reference(match what {
                        Const::Def(d) => Node::Def(d, ls),
                        Const::Data(d, sort) => Node::Data(d, sort, ls),
                        Const::Record(r) => Node::Record(r, ls),
                        _ => unreachable!("it has a type"),
                    });
                    Some(self.m.out().app(f, &first.terms[..first.silent]))
                }
                _ => None,
            };
            let shown = t.map(|t| Shows::Term(self.show_tm(cx, t), Some(self.show(cx, ty))));
            say.extend(shown.map(|it| (Hovered::Node(h), it)));
        }
        let projects = matches!(self.tree[h], Text::Proj(..) | Text::ProjN(..)) && !operator;
        match projects {
            _ if !typed => return,
            true if h != e => say.push((Hovered::Node(h), Shows::Synthesized(self.show(cx, ty)))),
            true => {}
            false if matches!(prefix.thing, Thing::Decl(d) if self.being_compiled(cx, d).is_some()) =>
                {}
            false => say.push((Hovered::Head(h), Shows::Name(self.show(cx, ty)))),
        }
        if projects || section || h == e || !whole {
            return;
        }
        let (mut types, mut last) = (Vec::new(), ty);
        for it in rounds {
            let (values, mut skeleton) = (self.passed_in(cx, it), it.skeleton);
            for (p, slot) in it.slots.iter().enumerate().skip(it.silent) {
                if let Node::Interval | Node::CofSort | Node::PrfSort(_) = self.m.node(slot.dom) {
                    return;
                }
                let implicit;
                (implicit, skeleton) = self.place(skeleton);
                if implicit.is_none() {
                    types.push(self.m.eval_with(it.scope, &values[..p], slot.dom));
                }
            }
            last = self.m.eval_with(it.scope, &values, it.cod);
        }
        let types = types.into_iter().chain([last]).map(|ty| self.show(cx, ty));
        say.push((Hovered::Head(h), Shows::AtItsUse(types.collect())));
    }

    /// A note that cannot be worked out is passed over. `asking`: the places whose goals are told.
    pub(crate) fn hovers_worked_out(&mut self, asking: &[Place]) -> (Vec<Hover>, Vec<Filled>) {
        let all = std::mem::take(&mut self.told.hovers);
        let (mut hovers, mut filled, mut said) = (Vec::new(), Vec::new(), Vec::new());
        for (k, (cx, it)) in all.iter().enumerate() {
            if let &Noted::Goal(e, ty) = it {
                if asking.iter().any(|&it| covers(self.tree.at(e), it)) {
                    let (at, is) = (Hovered::Node(e), Shows::Goal(self.show(*cx, ty)));
                    hovers.push(Hover { at, is, copy: 0 });
                }
                continue;
            }
            if self.mode.asked.fillings.is_some() {
                match it {
                    Noted::Round(it) => self.fillings_of(*cx, it, &mut filled),
                    &Noted::LeftOut(at, origin, t) => {
                        filled.push(self.filling(*cx, at, origin, None, t))
                    }
                    &Noted::Written(at, t) => {
                        filled.push(self.filling(*cx, at, BlankOrigin::Written, None, t))
                    }
                    &Noted::ReadAs(e, t, left_out) => {
                        self.fillings_of_a_name(*cx, (e, t, left_out), &mut filled)
                    }
                    _ => {}
                }
                continue;
            }
            let work = |el: &mut Self| el.worked_out(k as u32, &all[k..], &mut said);
            if self.unless_it_stops(work).is_some() {
                let copy = self.ambient(*cx).copy;
                hovers.extend(said.drain(..).map(|(at, is)| Hover { at, is, copy }));
            }
            said.clear();
        }
        for (cx, it) in &all {
            if let (Noted::Refused(it, ..), Some(_)) = (it, self.mode.asked.fillings)
                && self.wording
            {
                self.fillings_of(*cx, it, &mut filled);
            }
        }
        (hovers, filled)
    }
}
