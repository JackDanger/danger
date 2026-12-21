// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The task as terms, and its answer as terms of the context.

use super::sight::Named as NamedOutside;
use super::{Arg, Is, Met, Reading};
use crate::told::{blank, meta};
use crate::wait::{Ending, Ends, On, Role, When};
use crate::{Cx, El, Named, Res};
use antt_tree::Finding;
use antt_tree::call::{self, For, Reads, Root, Task};
use antt_tree::finding::parts::ForTheKernel;
use antt_tree::finding::{BlankOrigin, CannotInfer};
use antt_tree::ids::{Ref, Table};
use antt_tree::syntax::{Item, LamBinder, Tm as Text, TmId, Var};
use antt_values::{
    self as values, At, BlankId, Entry, GONE, Level, Machine, Map, Name, Node, Open, Set, Tm, Val,
    View, Writer,
};
use std::cell::{Cell, RefCell};
use std::rc::Rc;

/// The parameters that stand for an entry's own levels where the kernel is asked about it: above a declaration's, below `NAMED_LEVELS`.
const ASKED: std::ops::Range<u32> = 40_000..56_384;

/// Name, type and the value of a `let`. What cannot be read, and what a face has fixed, is a `let` that nothing names.
type Bound = (Name, Tm, Option<Tm>);

/// A blank with the entries of its context from some level on, over which it is closed.
pub struct Closed {
    pub id: BlankId,
    /// its context when it was handed, or the call's if that is longer
    at: values::Cx,
    /// how many entries it shares with `home`, the context of which its function is a term
    from: u32,
    home: values::Cx,
    binders: Vec<Bound>,
    /// the levels of those that cannot be read
    unread: Vec<u32>,
    /// it stands under no variable, and under no further face or symbol
    plain: bool,
    /// the levels at which it takes an argument
    args: Vec<u32>,
    /// a term of `home`
    ty: Tm,
    /// an instance whose own type was open, be it through a `let`
    open_type: bool,
}

/// What an entry is handed over.
#[derive(Default)]
pub struct Own {
    pub blanks: Vec<Closed>,
    pub levels: Vec<u32>,
    /// those whose types are being read; one whose type leads to itself
    around: Vec<On>,
    ring: Option<On>,
}

impl Own {
    pub fn has(&self, on: On) -> bool {
        match on {
            On::Blank(b) => self.blanks.iter().any(|c| c.id == b),
            On::Level(p) => self.levels.contains(&p),
        }
    }
}

/// What it takes to read a tactic's answer.
#[derive(Default)]
pub struct Handed {
    /// the values of the call's context, and how many
    at: Option<values::Cx>,
    pub open: Vec<Closed>,
    pub levels: Vec<u32>,
    around: Vec<On>,
    ring: Option<On>,
    /// of the call's context
    depth: u32,
    /// how many level parameters the declaration has
    params: u32,
    /// The values of the entries past the context's own: variables that a match has solved, then, from `calls` on, the recursive calls in
    /// the text.
    more: Vec<Tm>,
    calls: usize,
    pub own: Vec<(TmId, Own)>,
    /// the texts that were checked while the task ran
    pub checked: Vec<TmId>,
    /// the last of those holds a hole, so the task has ended there
    pub met_a_hole: Cell<bool>,
    /// the task has ended at a text in which a call was refused that a row goes past
    pub undone: Cell<bool>,
    /// the levels that have no type, and what was found since that names one
    bare: Vec<u32>,
    pub over_bare: RefCell<Vec<Tm>>,
    /// the task's steps where it last asked whether to begin anew
    pub spent: Cell<u64>,
    /// without the hypotheses that nothing names
    pub lean: bool,
    /// the task may not go through them; it has asked to
    pub barred: bool,
    pub wanted: Cell<bool>,
    /// the `let`s whose values were open
    lets: Vec<u32>,
    /// the `let`s that are handed as variables because their terms wait
    pub withheld: Vec<u32>,
    /// `withheld`, and the `let`s whose values are or hold holes
    pub to_come: Vec<u32>,
    /// a type names a `let` of a hole
    pub hides_a_hole: bool,
    /// a hole is a part of the value of a `let` that no type names
    pub shows_a_hole: bool,
    /// after a no the task is made again without that value, or is to wait for the hole that a type names
    pub asks_again: bool,
    /// the tactic has asked what follows a no
    pub was_told: Cell<bool>,
}

/// Which `let`s a task gets as variables, with no value.
#[derive(Clone, Copy)]
pub enum Holes {
    /// each whose value is a hole
    Whole,
    /// each whose value is a hole, if no type names it
    Shown,
    /// as `Whole`, and each whose value holds a hole, if no type names it
    Hidden,
}

impl Closed {
    pub fn has_an_open_type(&self, el: &El) -> bool {
        self.open_type && el.m.terms.hole(self.ty)
    }

    pub fn blank(&self) -> BlankId {
        self.id
    }
}

impl Handed {
    /// How many entries the task has past the context's own.
    pub fn entries_past(&self) -> usize {
        self.more.len()
    }

    /// Notes the term if it names a level that has no type.
    pub fn hears_of(&self, el: &mut El, found: Tm) {
        let mut named = vec![false; self.depth as usize];
        el.needs(found, self.depth, &mut named);
        if self.bare.iter().any(|&l| named[l as usize]) {
            self.over_bare.borrow_mut().push(found);
        }
    }

    /// The blank of this number: those that are open, then the own ones.
    pub fn numbered(&self, k: u32) -> &Closed {
        let mut all = (self.open.iter()).chain(self.own.iter().flat_map(|it| &it.1.blanks));
        all.nth(k as usize).expect("a blank of the task")
    }
}

/// How a term of the context is written.
struct Plan<'p> {
    /// None: as a term of the context still, with further parameters for the own levels
    handed: Option<&'p Handed>,
    own: &'p Own,
    /// how many of the own blanks are bound
    bound: u32,
    /// the calls that are written as their entries
    calls: Vec<Tm>,
    done: Map<(Tm, u32), Tm>,
    /// a blank that is named before it is bound
    lost: Option<On>,
}

/// A reading as terms of the context.
pub(super) struct Seen {
    pub own: Own,
    tm: Tm,
    ty: Tm,
}

impl El<'_, '_> {
    pub(super) fn nothing(&mut self) -> (Tm, Option<Tm>) {
        let [zero, one] = [0, 1].map(|n| self.m.level_nat(n));
        (self.mk(Node::Type(one)), Some(self.mk(Node::Type(zero))))
    }

    /// The names of the entries, by level.
    fn entry_names(&self, cx: Cx, depth: u32) -> Vec<Name> {
        let mut names = vec![(Name(0), false); depth as usize];
        for (var, named, name) in self.names_of(cx) {
            if let Named::Level(l) = named
                && let Some(it @ (_, false)) = names.get_mut(l as usize)
            {
                *it = (name, var.is_some());
            }
        }
        names.into_iter().map(|it| it.0).collect()
    }

    fn over_binders(&mut self, all: &[Bound], t: Tm, lam: bool) -> Tm {
        (all.iter().rev()).fold(t, |t, &(x, a, value)| match value {
            Some(value) => self.m.out().let_in(x, a, value, t),
            None if lam => {
                let binder = self.binder_for(a);
                self.m.out().lam(x, binder, t)
            }
            None => self.m.out().pi(x, a, t),
        })
    }

    /// The entries of `k` from a level on, with the names of `cx`.
    /// An entry that names one of `but`, or an entry that cannot be read, cannot be read.
    /// Returns the levels of all that cannot.
    fn telescope(
        &mut self,
        cx: Cx,
        k: values::Cx,
        from: u32,
        but: &[On],
    ) -> (Vec<Bound>, Vec<u32>) {
        let (names, mut unread) = (self.entry_names(cx, k.depth), Vec::new());
        let mut gone = Vec::new();
        let entry = |l: u32| {
            let (outer, kind) = (self.m.outer(k, l), self.m.entry_at(k, l));
            if let Entry::Proof | Entry::Fixed | Entry::Dead = kind {
                let (ty, value) = self.nothing();
                gone.push(l);
                return (Name(0), ty, value);
            }
            let (ty, value) = (self.m.type_at(k, l), self.m.value_at(k, l));
            // (a solution that holds a hole may read more than its context has)
            let mut reads = |v| self.m.read(&values::Ren::own(outer), v).is_ok();
            let has_a_term = !self.sketch || reads(ty) && (kind != Entry::Let || reads(value));
            let (mut ty, mut value) = match kind {
                _ if !has_a_term => {
                    let (ty, value) = self.nothing();
                    unread.push(l);
                    return (Name(0), ty, value);
                }
                Entry::Var | Entry::Dim | Entry::Cof => (self.m.quote(outer, ty), None),
                _ => (self.m.quote(outer, ty), Some(self.m.quote(outer, value))),
            };
            let (mut open, both) = (Vec::new(), [ty].into_iter().chain(value));
            both.clone().for_each(|t| self.all_open(t, &mut open));
            let mut named = vec![
                false;
                if gone.len() + unread.len() > 0 {
                    l as usize
                } else {
                    0
                }
            ];
            (both
                .filter(|_| !named.is_empty())
                .collect::<Vec<_>>()
                .into_iter())
            .for_each(|t| self.name_levels(t, l, &mut named));
            if open.iter().any(|on| but.contains(on))
                || gone.iter().chain(&unread).any(|&at| named[at as usize])
            {
                unread.push(l);
                (ty, value) = self.nothing();
            }
            (names[l as usize], ty, value)
        };
        let all = (from..k.depth).map(entry).collect();
        (all, [gone, unread].concat())
    }

    /// How many entries the two share, if neither extends the other: a part of a solution has its binders in the place of the call's
    /// last entries, where the whole did not see those.
    pub(super) fn parts_from(&self, k: values::Cx, call: values::Cx) -> Option<u32> {
        let shares = |&n: &u32| self.m.binders_of(k, n) == self.m.binders_of(call, n);
        let most = k.depth.min(call.depth);
        (0..=most).rev().find(shares).filter(|&n| n < most)
    }

    /// Over all its context, or over what that has beyond `call`. `around`: it, and the blanks whose types lead to it.
    fn closed(&mut self, id: BlankId, call: Option<Cx>, around: &[On]) -> Closed {
        let k = self.m.row(id).cx;
        let home = call.map_or_else(|| self.m.outer(k, 0), |it| it.k);
        let from = self.parts_from(k, home).unwrap_or(home.depth);
        let assumed = |cx| (self.ambient(cx).assumed, self.ambient(cx).unfolded);
        let as_there = call.map(assumed) == Some(assumed(self.origin(id).cx));
        let (cx, ty) = (self.origin(id).cx, self.m.row(id).ty);
        let (binders, unread) = self.telescope(cx, k, from, around);
        let args = (from..).zip(&binders).filter(|it| it.1.2.is_none());
        let bound = |l| matches!(self.m.entry_at(k, l), Entry::Var | Entry::Dim | Entry::Cof);
        let lets = !(from..k.depth).any(bound);
        let in_a_case = (from..cx.depth()).any(|l| self.m.entry_at(cx.k, l) == Entry::Dead);
        let lets = lets && !(in_a_case && self.m.is_pretype(k.depth, ty));
        let at = call.filter(|_| k.depth < from).map_or(k, |it| it.k);
        let mut open = Vec::new();
        if self.role(id) == Role::Instance {
            let mut bare = at;
            bare.lets = Val::NONE;
            let ty = self.m.quote(bare, ty);
            self.all_open(ty, &mut open);
        }
        let ty = self.m.quote(at, ty);
        let (tm, cx) = (
            self.over_binders(&binders, ty, false),
            self.m.outer(at, from),
        );
        let ty = self.m.weaken(At { tm, cx }, home);
        Closed {
            open_type: !open.is_empty(),
            id,
            at,
            from,
            home,
            plain: lets && as_there,
            args: args.map(|it| it.0).collect(),
            ty,
            binders,
            unread,
        }
    }

    /// Its solution is whole, and names a variable for which it was handed no argument.
    pub(super) fn names_what_it_lacks(&mut self, c: &Closed) -> bool {
        let (it, depth) = (self.m.blank(c.id, c.at.env), c.at.depth);
        c.unread.iter().any(|&l| {
            if let Entry::Proof | Entry::Fixed | Entry::Dead = self.m.entry_at(c.at, l) {
                return false;
            }
            let t = self.m.quote(c.at, it);
            let t = self.m.zonk(c.at, t);
            !self.m.terms.hole(t) && self.m.terms.mentions(t, depth - 1 - l, depth - l)
        })
    }

    /// The blank, or its solution, as the function of the arguments with which it was handed.
    pub(super) fn as_a_function(&mut self, c: &Closed) -> Tm {
        let f = self.at_a_place(c, Vec::new(), (None, c.home.depth));
        let both = |m: &mut Machine| {
            let applied = m.eval_in(c.home.env, f);
            let args = Vec::from_iter(c.args.iter().map(|&l| m.value_at(c.at, l)));
            [m.apps(applied, args), m.blank(c.id, c.at.env)]
        };
        if c.unread.is_empty() {
            let depth = c.at.depth.max(c.home.depth);
            (self.m).audit("a blank as a function", depth, Val::NONE, both, &[f]);
        }
        f
    }

    /// That function at these arguments, in a context of this depth, which may extend the call's.
    fn at_a_place(
        &mut self,
        c: &Closed,
        mut args: Vec<Tm>,
        (call, depth): (Option<values::Cx>, u32),
    ) -> Tm {
        let lacks = c.args.get(args.len()..).unwrap_or_default();
        let depth = depth + lacks.len() as u32;
        args.iter_mut()
            .for_each(|a| *a = self.m.shift(*a, lacks.len() as u32));
        args.extend((0..lacks.len() as u32).rev().map(|x| self.m.out().var(x)));
        let (mut given, mut with) = (args.into_iter(), Vec::new());
        let there = |el: &mut Self, with: &[Tm], l: u32, v: Val| {
            let t = el.m.quote(el.m.outer(c.at, l), v);
            let put = |_: &mut Machine, l: u32| Some(with[(l - c.from) as usize]);
            (el.m.moved_by(t, [l, depth, c.from], &put))
                .expect("a variable of the term was given no value")
        };
        for l in c.from..c.at.depth {
            let known = !c.unread.contains(&l) || self.m.entry_at(c.at, l) == Entry::Fixed;
            let it = match c.args.contains(&l) {
                true => given.next().expect("an argument for each place"),
                false if self.stands_as_it_was(c, call, &with, depth) => {
                    self.m.out().var(depth - 1 - l)
                }
                false if known => {
                    let v = self.m.value_at(c.at, l);
                    there(self, &with, l, v)
                }
                false => self.mk(Node::Star),
            };
            with.push(it);
        }
        // (a text that waited is handed as it is written)
        let waited = call.is_none() && self.role(c.id) == Role::StandIn && !self.is_open(c.id);
        let written = (waited && c.unread.is_empty()).then(|| {
            let node = self.m.blank_node_under(c.id, c.at, 0);
            let t = self.m.zonk(c.at, node);
            let put = |_: &mut Machine, l: u32| Some(with[(l - c.from) as usize]);
            let t = Some(t).filter(|&t| !self.m.terms.hole(t))?;
            self.m.moved_by(t, [c.at.depth, depth, c.from], &put)
        });
        let it = self.m.blank(c.id, c.at.env);
        let t = (written.flatten()).unwrap_or_else(|| there(self, &with, c.at.depth, it));
        let t = self.m.out().app(t, given.as_slice());
        let t = self.m.reduced(t);
        lacks.iter().rev().fold(t, |t, &l| {
            let (x, a, _) = c.binders[(l - c.from) as usize];
            let binder = self.binder_for(a);
            self.m.out().lam(x, binder, t)
        })
    }

    /// The next entry is one of the call's context, and all before it are given as themselves.
    fn stands_as_it_was(
        &mut self,
        c: &Closed,
        call: Option<values::Cx>,
        with: &[Tm],
        depth: u32,
    ) -> bool {
        let l = with.len() as u32;
        let itself = |(at, &it): (u32, &Tm)| self.m.terms.var(it) == Some(depth - 1 - at);
        call.is_some_and(|k| {
            c.from == 0
                && l < k.depth
                && (0..).zip(with).all(itself)
                && self.m.binders_of(k, l + 1) == self.m.binders_of(c.at, l + 1)
        })
    }

    /// The value of a blank that is the function `f`, a term under the first entries of `cx`.
    pub(super) fn at_its_arguments(&mut self, cx: Cx, c: &Closed, f: Tm) -> Val {
        let mut f = self.m.eval_in(self.m.outer(cx.k, c.home.depth).env, f);
        if !c.plain && c.home.depth > 0 {
            let cx = self.with_values(cx, self.m.outer(cx.k, c.from));
            let there = self.with_values(cx, c.at);
            let faces = self.faces_since(cx, there);
            f = self.m.subst(f, faces);
        }
        let args = Vec::from_iter(c.args.iter().map(|&l| self.m.value_at(c.at, l)));
        self.m.apps(f, args)
    }

    fn own_in(
        &mut self,
        met: &Met,
        it: &Reading,
        named: &NamedOutside,
        t: Tm,
        own: &mut Own,
        seen: &mut Set<On>,
    ) {
        self.m.meter.probe();
        let mut found = Vec::new();
        self.all_open(t, &mut found);
        for on in found {
            own.ring = own.ring.or(own.around.contains(&on).then_some(on));
            if !seen.insert(on) || self.comes_from_outside(it, named, on).is_some() {
                continue;
            }
            match on {
                On::Level(p) => own.levels.push(p),
                On::Blank(b) if !self.made_in(it.entry, b) => {}
                On::Blank(b) => {
                    own.around.push(on);
                    let c = self.closed(b, Some(met.cx), &own.around);
                    for t in self.call_behind(b).into_iter().chain([c.ty]) {
                        self.own_in(met, it, named, t, own, seen);
                    }
                    own.around.pop();
                    let mut names = Vec::new();
                    if self.hangs_on_a_hole(on) {
                        self.all_open(c.ty, &mut names);
                        names.retain(|&on| own.has(on));
                    }
                    if !(self.hangs_on_a_hole(on) && names.is_empty()) {
                        own.blanks.push(c);
                    }
                }
            }
        }
    }

    /// The `let`s that would hide what is open, each with its value as a term of the context.
    fn open_lets(&mut self, cx: Cx) -> Rc<[(u32, Tm)]> {
        let (k, mut all) = (cx.k, Vec::new());
        if self.nothing_open() {
            return Rc::default();
        }
        let key = Some((k, self.m.moves()));
        if self.tasks.open_lets.0 == key && !self.sketch {
            return self.tasks.open_lets.1.clone();
        }
        let (kinds, values) = (
            self.m.entries_at(k, 0..k.depth),
            self.m.entries_from(k.env.list, 0),
        );
        for (l, (kind, value)) in (0..).zip(kinds.into_iter().zip(values)) {
            if kind == Entry::Let && self.m.open_in(value) != Open::Nothing {
                let mut open = Vec::new();
                self.open_in_value(value, &mut open);
                if !self.is_unknown(value) && open.into_iter().any(|on| !self.hangs_on_a_hole(on)) {
                    let it = self.showing_all(&all, self.m.outer(k, l), k, value);
                    all.push((l, it));
                }
            }
        }
        self.tasks.open_lets = (key, all.into());
        self.tasks.open_lets.1.clone()
    }

    /// The levels that a term of this depth names; of the blanks for which `but` holds, not those that they share with the context.
    fn each_level(&mut self, t: Tm, depth: u32, but: &dyn Fn(BlankId) -> bool) -> Vec<u32> {
        let (mut work, mut seen, mut all) = (vec![(t, 0)], Set::default(), Vec::new());
        while let Some((t, under)) = work.pop() {
            if self.m.terms.loose(t) <= under || !seen.insert((t, under)) {
                continue;
            }
            self.m.meter.walk(1);
            match self.m.node(t) {
                Node::Var(x) => all.push(depth + under - 1 - x),
                Node::Blank(id) => {
                    let place = self.m.place(t);
                    all.extend((0..place.shared.min(depth)).filter(|_| !but(id)));
                    work.extend(place.terms().map(|x| (x.1, under)));
                }
                _ => work.extend(self.m.terms.kids(t).map(|(c, more)| (c, under + more))),
            }
        }
        all
    }

    /// A value of the context `cx` as a term of `to`, which extends it, with the values of these `let`s for their variables.
    fn showing_all(&mut self, lets: &[(u32, Tm)], cx: values::Cx, to: values::Cx, v: Val) -> Tm {
        let t = self.read_before(cx, to, v);
        self.with_these_lets(lets, to, t)
    }

    fn with_these_lets(&mut self, lets: &[(u32, Tm)], k: values::Cx, t: Tm) -> Tm {
        let n = k.depth;
        let at = |l: u32| lets.binary_search_by_key(&l, |it| it.0);
        let put = |m: &mut Machine, l: u32| match at(l) {
            Ok(k) => Some(lets[k].1),
            Err(_) => Some(m.out().var(n - 1 - l)),
        };
        // (a blank is handed without the `let`s around it)
        let names =
            |el: &mut Self| (el.each_level(t, n, &|_| true).into_iter()).any(|l| at(l).is_ok());
        match lets.first().filter(|_| names(self)) {
            Some(first) => (self.m.moved_by(t, [n, n, first.0], &put))
                .expect("a variable of the term was given no value"),
            None => t,
        }
    }

    /// A term of the call's context with the values, as they are now, of the `let`s that the task knows as open.
    pub(super) fn as_now_known(&mut self, h: &Handed, cx: Cx, t: Tm) -> Tm {
        let (k, mut lets) = (cx.k, Vec::new());
        for &l in &h.lets {
            let value = self.m.value_at(k, l);
            let it = self.showing_all(&lets, self.m.outer(k, l), k, value);
            lets.push((l, it));
        }
        self.with_these_lets(&lets, k, t)
    }

    /// The last entry is a `let` of this term, which is handed as it is: to read its value may be to compute it.
    pub fn note_written_let(&mut self, cx: Cx, value: At) {
        if self.tree.calls() > 0 {
            (self.tasks.lets).insert(self.m.binders_of(cx.k, cx.depth()), value);
        }
    }

    /// As the texts of the definitions show, with nothing computed.
    fn is_a_path_type(&mut self, k: values::Cx, ty: Val) -> bool {
        let ty = self.m.open(ty);
        let mut d = match self.m.view(ty) {
            View::Call(d, ..) => d,
            it => return matches!(it, View::Ext(..)),
        };
        loop {
            let body = self.m.body_text(d, k.held());
            let head = body.map(|t| self.m.terms.head_of(self.m.terms.lams(t).1));
            match head.map(|t| self.m.node(t)) {
                Some(Node::Def(next, _)) => d = next,
                it => return matches!(it, Some(Node::Ext(..))),
            }
        }
    }

    fn holds_a_hole(&mut self, v: Val) -> bool {
        let mut open = Vec::new();
        if self.holes_met() > 0 {
            self.open_in_value(v, &mut open);
        }
        (open.into_iter()).any(|on| matches!(on, On::Blank(b) if self.role(b) == Role::Hole))
    }

    /// The `let`s whose values are holes where they stand, by level.
    fn lets_of_holes(&mut self, k: values::Cx) -> Vec<(u32, BlankId)> {
        let depth = if self.sketch { k.depth } else { 0 };
        let its = |l| {
            let (mut before, v) = (self.m.outer(k, l), self.m.value_at(k, l));
            before.lets = Val::NONE;
            (self.m.entry_at(k, l) == Entry::Let && self.role_of(v)? == Role::Hole).then_some(())?;
            let t = self.m.read(&values::Ren::own(before), v).ok()?;
            Some((l, where_it_stands(self.m, t, l)?))
        };
        (0..depth).filter_map(its).collect()
    }

    /// Such a hole is written by its `let`, also where a solution has brought it.
    fn by_their_lets(&mut self, lets: &[(u32, BlankId)], k: values::Cx, t: Tm) -> Tm {
        let mut open = Vec::new();
        if !lets.is_empty() {
            self.all_open(t, &mut open);
        }
        if !lets.iter().any(|it| open.contains(&On::Blank(it.1))) {
            return t;
        }
        self.m.rewrite(t, &mut |m, t, under| {
            let Some(b) = where_it_stands(m, t, k.depth + under) else {
                return (!m.terms.hole(t)).then_some(t);
            };
            let its = lets.iter().rfind(|it| it.1 == b)?.0;
            Some(m.out().var(k.depth + under - 1 - its))
        })
    }

    /// Nothing is known of the value but its type: its `let` is handed as a variable.
    fn is_unknown(&mut self, v: Val) -> bool {
        v.meta() && matches!(self.role_of(v), Some(Role::Hole | Role::StandIn))
    }

    pub(super) fn seen(&mut self, met: &Met, it: &Reading, named: &NamedOutside) -> Seen {
        let lets = match it.subject || met.tactic(self).matches {
            true => self.open_lets(met.cx),
            false => Rc::default(),
        };
        let (k, tm) = (met.cx.k, self.computed_ahead(met.cx, it.tm));
        let tm = self.m.zonk(k, tm);
        let ty = self.showing_all(&lets, k, k, it.ty);
        let (mut own, both) = (Own::default(), self.mk(Node::The(tm, ty)));
        if !it.subject {
            self.own_in(met, it, named, both, &mut own, &mut Set::default());
        }
        Seen { own, tm, ty }
    }

    /// What is asked of the call's text before its task is made.
    pub(super) fn entries_end(&mut self, met: &Met, when: When) -> Res {
        if when == When::Last {
            self.last_words_inside(met)?;
        }
        for arg in &met.args {
            if let Arg::Subject(it) = arg
                && it.may_be_open()
            {
                let marks = [it.from, it.to, self.mark()];
                self.horizon_between(marks, Ends::AnEntry(Ending::Text))?;
            }
        }
        let matches = met.tactic(self).matches;
        let why = match (matches, met.tactic(self).asks_for_its_goal) {
            (true, true) => Ending::Matching,
            (true, false) => Ending::Joining,
            _ => Ending::Bound,
        };
        for it in met.listed().flat_map(|it| it.is.readings()) {
            if it.may_be_open() && !it.subject {
                let marks = [it.from, it.to, self.mark()];
                self.horizon_between(marks, Ends::AnEntry(why))?;
            }
            if !(matches || self.is_gone_past(met) || self.goes_into_no_term(met))
                && let Some((open, own)) = self.hinders_binding(met, it, false)
            {
                let recursion = own.then(|| self.left_to_the_tactic(met)).flatten();
                return Err(recursion.unwrap_or_else(|| self.is_not_determined(it.text, open)));
            }
        }
        Ok(())
    }

    pub(super) fn is_not_determined(&self, text: TmId, open: On) -> Finding {
        self.mentions_what_is_open(ForTheKernel::Entry, text, open)
    }

    pub(crate) fn mentions_what_is_open(
        &self,
        what: ForTheKernel,
        text: TmId,
        open: On,
    ) -> Finding {
        let waits = |&on: &On| match on {
            On::Blank(b) if self.role(b) == Role::StandIn => self.waits_for(b)?.first().copied(),
            _ => None,
        };
        let mut seen = Set::default();
        let chain = std::iter::successors(Some(open), waits).take_while(|&on| seen.insert(on));
        let last = chain.last().expect("the first");
        let through = match open {
            On::Blank(b) if last != open => Some(blank(b)),
            _ => None,
        };
        let open = meta(last);
        let no = CannotInfer::TermForTheKernelMentionsSomethingOpen {
            what,
            open,
            through,
        };
        no.at(self.tree.at(text)).about(open)
    }

    /// What is open in the entry's term beside arguments of its own, and levels of its own that a type shows; and whether it is the
    /// entry's own.
    /// `dropped`: it goes into no term, so a call in it need give none.
    pub(super) fn hinders_binding(
        &mut self,
        met: &Met,
        it: &Reading,
        dropped: bool,
    ) -> Option<(On, bool)> {
        if self.nothing_open() {
            return None;
        }
        if it.subject {
            let ty = self.read_anew(met.cx, it.ty);
            let open = self.first_open(ty)?;
            return Some((open, !self.is_older(it.from, open)));
        }
        let named = self.named_outside(met);
        let seen = self.seen(met, it, &named);
        let (mut all, mut typed) = (Vec::new(), Vec::new());
        (seen.own.blanks.iter()).for_each(|c| self.all_open(c.ty, &mut all));
        typed.extend(&all);
        self.all_open(seen.ty, &mut typed);
        self.all_open(seen.tm, &mut all);
        // (a hole in what goes into no term holds nothing up, nor does what is left to it)
        let mut owed = Vec::new();
        self.open_in_what_is_owed(met, it, &mut owed);
        owed.retain(|&on| !(self.sketch && self.is_left_to_a_hole(on)));
        all.extend(owed);
        // (an entry is no function of its blanks if it holds a form or a binder's type that goes, or has met something open outside)
        let declared = self.ambient(met.cx).declared_type;
        let apart = |t| match self.tree[t] {
            Text::Lam(all, _) => {
                declared && (self.tree[all].iter()).any(|it| matches!(it, LamBinder::Typed(..)))
            }
            it => matches!(it, Text::Unfold(..)),
        };
        if let Some(c) = seen.own.blanks.first()
            && (it.met_open.get()
                || self.find_text(it.text, apart).is_some()
                || self.a_blank_under_a_binder_names(met, it, &seen.own))
        {
            return Some((On::Blank(c.id), true));
        }
        let function = met.tactic(self).reads == Reads::OfTheRest;
        // (a tactic that rewrites takes a `where` function by its name)
        let rewrites = self.sketch && met.tactic(self).asks_for_its_goal;
        if let (true, Text::Where(_)) = (rewrites, self.tree[it.text]) {
            all.retain(|&on| !(self.is_older(met.begun, on) && self.is_left_to_a_hole(on)));
        }
        // (a level of which an equation waits cannot be any level)
        let waiting = self.still_waiting(it.from).into_iter();
        let tied = Vec::from_iter(waiting.filter(|it| it.0.is_err()).flat_map(|it| it.3));
        let sees = |el: &Self, cx| el.ambient(cx).instances;
        let apart = |el: &Self, b| sees(el, el.origin(b).cx) != sees(el, met.cx);
        let more = |&on: &On| match on {
            On::Level(_) if tied.contains(&on) => true,
            On::Blank(b) if self.hangs_on_a_hole(on) => {
                seen.own.has(on) || function && self.made_in(it.entry, b)
            }
            On::Blank(b) if self.role(b) == Role::StandIn => {
                !(dropped && self.tasks.in_vain.contains_key(&b))
            }
            // (the task looks up where the call stands)
            On::Blank(b) if self.role(b) == Role::Instance && apart(self, b) => true,
            On::Blank(b) => (seen.own.blanks.iter()).all(|c| c.id != b || !c.plain),
            On::Level(p) => !(seen.own.has(on) && typed.contains(&on)) || self.is_written_above(p),
        };
        let open = all.into_iter().find(more)?;
        Some((open, seen.own.has(open)))
    }

    /// A `_` in the type of a binder, under another of the entry, has been solved by way of these blanks.
    fn a_blank_under_a_binder_names(&mut self, met: &Met, it: &Reading, own: &Own) -> bool {
        let (tree, mut types, mut seen) = (self.tree, Vec::new(), Set::default());
        tree.walk(it.text, |t| {
            if let Text::Lam(all, _) = tree[t] {
                types.extend(tree[all].iter().filter_map(|it| match *it {
                    LamBinder::Typed(_, ty) | LamBinder::Pattern(_, Some(ty)) => Some(ty),
                    _ => None,
                }));
            }
            seen.insert(t)
        });
        let mut in_types = Set::default();
        (types.into_iter()).for_each(|ty| tree.walk(ty, |t| in_types.insert(t)));
        let all = (it.from.blanks..self.mark().blanks).filter(|_| !in_types.is_empty());
        all.map(BlankId).any(|b| {
            let (origin, mut open) = (self.origin(b), Vec::new());
            let k = origin.cx.k;
            if origin.what == BlankOrigin::Written
                && origin.text.is_some_and(|t| in_types.contains(&t))
                && self.made_in(it.entry, b)
                && (met.cx.depth()..k.depth).any(|l| self.m.entry_at(k, l) == Entry::Var)
                && let Some(v) = self.m.solution(b)
            {
                self.open_in_value(v, &mut open);
            }
            open.into_iter().any(|on| own.has(on))
        })
    }

    /// What is open in the term and is not among `own` is handed as open.
    fn open_from(&mut self, h: &mut Handed, own: &Own, t: Tm, seen: &mut Set<On>) {
        self.m.meter.probe();
        let mut found = Vec::new();
        self.all_open(t, &mut found);
        for on in found.into_iter().rev() {
            h.ring = h.ring.or(h.around.contains(&on).then_some(on));
            match on {
                _ if own.has(on) || !seen.insert(on) => {}
                On::Level(p) => h.levels.push(p),
                On::Blank(b) => {
                    h.around.push(on);
                    let c = self.closed(b, None, &h.around);
                    self.open_from(h, &Own::default(), c.ty, seen);
                    h.around.pop();
                    h.open.push(c);
                }
            }
        }
    }

    pub(super) fn level_by(&mut self, l: Level, f: impl Fn(u32) -> Option<u32>) -> Level {
        let l = self.with_bounds(l);
        let pairs = self.m.terms.level_pairs(l);
        let pairs = Vec::from_iter(pairs.filter_map(|(p, k)| Some((f(p)?, k))));
        self.m.level(self.m.terms.level_constant(l), pairs)
    }

    /// A universe or a reference with `f` of each level parameter; where it gives none, 0.
    fn with_levels(&mut self, t: Tm, f: impl Fn(u32) -> Option<u32>) -> Option<Tm> {
        if let Node::Type(l) = self.m.node(t) {
            let l = self.level_by(l, f);
            return Some(self.mk(Node::Type(l)));
        }
        let ls = self.m.terms.levels(self.m.terms.levels_at(t)?);
        let ls = Vec::from_iter(ls.iter().map(|&l| self.level_by(l, &f)));
        let ls = self.m.levels(&ls);
        Some(self.m.at_levels(t, ls))
    }

    /// The levels over which these terms are bound follow the `declared` ones. Returns how many they are.
    pub fn over_their_levels(&mut self, terms: &mut [Tm], declared: u32) -> u32 {
        let mut all = Vec::new();
        let mut level = |m: &mut Machine, l: Level| {
            let place = |(p, k): (u32, u64)| match all.iter().position(|&it| it == p) {
                _ if !ASKED.contains(&p) => (p, k),
                Some(at) => (declared + at as u32, k),
                None => {
                    all.push(p);
                    (declared + all.len() as u32 - 1, k)
                }
            };
            let pairs = Vec::from_iter(m.terms.level_pairs(l).map(place));
            m.level(m.terms.level_constant(l), pairs)
        };
        for t in terms.iter_mut().filter(|_| self.tree.calls() > 0) {
            *t = self.m.rewrite(*t, &mut |m, t, _| match m.node(t) {
                _ if m.terms.flags(t) & values::LEVEL == 0 => Some(t),
                Node::Type(l) => {
                    let l = level(m, l);
                    Some(m.out().mk(Node::Type(l)))
                }
                _ => {
                    let ls = m.terms.levels(m.terms.levels_at(t)?);
                    let ls = Vec::from_iter(ls.iter().map(|&l| level(m, l)));
                    let ls = m.levels(&ls);
                    Some(m.at_levels(t, ls))
                }
            });
        }
        all.len() as u32
    }

    /// The term, which stands under the further variables already, with those and with numbers for the blanks, levels and calls.
    fn written_by(&mut self, p: &mut Plan, t: Tm, under: u32) -> Tm {
        if !self.m.terms.hole(t) && (p.calls.is_empty() || self.m.terms.loose(t) <= under) {
            return t;
        }
        if let Some(&known) = p.done.get(&(t, under)) {
            return known;
        }
        self.m.deeper();
        let (own, handed, asked) = (p.own, p.handed, self.tasks.asked);
        let place = |all: &[u32], q| all.iter().position(|&it| it == q).map(|k| k as u32);
        let level = |q: u32| match (place(&own.levels, q), handed) {
            (Some(k), Some(h)) => Some(h.params + h.levels.len() as u32 + k),
            (Some(k), None) => Some(ASKED.start + (asked + k) % ASKED.len() as u32),
            (None, Some(h)) => Some(place(&h.levels, q).map_or(q, |k| h.params + k)),
            (None, None) => Some(q),
        };
        let new = match self.m.node(t) {
            _ if let Some(k) = self.which_call(&p.calls, t, under) => {
                let later = handed.map_or(0, |h| h.more.len() - h.calls - k - 1);
                self.m.out().var(under + p.bound + later as u32)
            }
            Node::Var(_) => t,
            Node::Moved(inner, []) => self.written_by(p, inner, under),
            Node::Moved(inner, at) => {
                let t = self.m.instantiate(inner, at);
                self.written_by(p, t, under)
            }
            Node::Blank(id) => {
                let mut entry = |el: &mut Self, l: u32| {
                    let x = el.m.entry_of(t, l)?;
                    Some(el.written_by(p, x, under))
                };
                let among = |all: &'_ [Closed]| all.iter().position(|c| c.id == id);
                let star = self.mk(Node::Star);
                if let Some(k) = among(&own.blanks) {
                    let arg = |&l| entry(self, l).unwrap_or(star);
                    let args = Vec::from_iter(own.blanks[k].args.iter().map(arg));
                    p.lost = p.lost.or((k as u32 >= p.bound).then_some(On::Blank(id)));
                    let x = (under + p.bound).saturating_sub(1 + k as u32);
                    let head = self.m.out().var(x);
                    self.m.out().app(head, &args)
                } else if let Some(h) = handed {
                    let k = among(&h.open).expect("it is handed");
                    let arg = |&l| entry(self, l).unwrap_or(star);
                    let args = Vec::from_iter(h.open[k].args.iter().map(arg));
                    let head = self.m.numbered(k as u32);
                    self.m.out().app(head, &args)
                } else {
                    let all = (0..self.m.row(id).cx.depth).map(|l| entry(self, l));
                    let all = Vec::from_iter(all);
                    self.m.blank_at(id, &all)
                }
            }
            _ => match self.with_levels(t, level) {
                Some(new) => new,
                None => {
                    let kids = self.m.terms.kids(t);
                    let kids = kids.map(|(c, more)| self.written_by(p, c, under + more));
                    let kids = Vec::from_iter(kids);
                    self.m.out().remake(t, &kids)
                }
            },
        };
        p.done.insert((t, under), new);
        new
    }

    /// A term of the context under so many of the own blanks, with so many calls as their entries. `Err`: it names a later blank.
    fn written(
        &mut self,
        handed: Option<&Handed>,
        own: &Own,
        [bound, calls]: [usize; 2],
        t: Tm,
    ) -> Result<Tm, On> {
        let (bound, done, lost) = (bound as u32, Map::default(), None);
        let by = bound + handed.map_or(0, |h| h.more.len() as u32);
        let calls = handed.map_or(&[][..], |h| &h.more[h.calls..][..calls]);
        let calls = Vec::from_iter(calls.iter().map(|&it| self.m.shift(it, by)));
        let weakened = self.m.shift(t, by);
        let mut p = Plan {
            handed,
            own,
            bound,
            calls,
            done,
            lost,
        };
        let new = self.written_by(&mut p, weakened, 0);
        if let Some((h, values::Cx { env, depth, .. })) = handed.and_then(|h| Some((h, h.at?)))
            && cfg!(antt_audit_read_back)
            && p.lost.is_none()
        {
            let levels = [&h.levels[..], &own.levels].concat();
            let under = h.more.len() as u32 + bound;
            let back = self.numbers_put(h, &levels, new, under, &mut Map::default());
            let put = own.blanks[..bound as usize].iter();
            let put = Vec::from_iter(put.map(|c| self.as_a_function(c)));
            let back = self.in_context(h, &put, back);
            let both = |m: &mut Machine| [back, t].map(|t| m.later_in(env, t));
            (self.m).audit(
                "a term that is handed to a task",
                depth,
                Val::NONE,
                both,
                &[back, t],
            );
        }
        p.lost.map_or(Ok(new), Err)
    }

    /// `call`: where the call stands, if the blank is an entry's own.
    fn stands_for(&self, c: &Closed, call: Option<Cx>) -> For {
        let (own, sees) = (call.is_some(), |cx| self.ambient(cx).instances);
        let holds_a_hole = (self.origin(c.id).text).is_some_and(|t| self.has_a_hole(t));
        match self.role(c.id) {
            _ if self.hangs_on_a_hole(On::Blank(c.id)) => For::Hole,
            // (under an instance of the entry's own it is looked up where it stands)
            Role::Instance
                if call.is_some_and(|cx| sees(cx) != sees(self.origin(c.id).cx))
                    && self.waits_for(c.id).is_none_or(|all| !all.is_empty()) =>
            {
                For::Check
            }
            Role::Instance => For::Instance,
            Role::StandIn if self.call_behind(c.id).is_some() => For::Recursion,
            Role::StandIn if self.waits_for_a_hole_too(c.id) => For::BesideAHole,
            // (the task does not see the hole, so it cannot be given the term)
            Role::StandIn if own && self.sketch && holds_a_hole => For::Hole,
            Role::StandIn if self.behind(c.id).is_some() => For::Guard,
            Role::StandIn => For::Check,
            _ if own && !c.args.is_empty() && !self.standing(self.origin(c.id).cx).open => {
                For::Beneath
            }
            _ if own && !(c.args.is_empty() && self.origin(c.id).an_argument) => For::Inner,
            _ => For::Argument,
        }
    }

    /// The written variables in scope by slot, each with its entry; those that have none here, with their terms and types.
    fn written_variables(&mut self, met: &Met) -> (Task, Vec<(Var, Tm, Tm)>) {
        let (cx, slots) = (met.cx, self.tree[met.call].slots);
        let mut by_slot = vec![None; slots as usize];
        for (var, named, _) in self.names_of(cx) {
            if let Some(x) = var
                && let Some(place @ None) = by_slot.get_mut(self.tree[x].slot as usize)
            {
                *place = Some((x, named));
            }
        }
        let (mut task, mut more) = (Task::default(), Vec::new());
        let kinds = self.m.entries_at(cx.k, 0..cx.depth());
        let live = |l: u32| Some(l).filter(|&l| kinds[l as usize] != Entry::Dead);
        for (x, named) in by_slot.into_iter().flatten() {
            let entry = match named {
                Named::Level(l) => live(l),
                Named::Subject(hidden) => (self.matches.outside(hidden).entry(self.m.terms))
                    .inspect(|&l| task.barred.push(l)),
                Named::Told(_) => None,
                Named::Term { .. } => {
                    let written = named.written(self.m, cx.k).expect("a term");
                    let [tm, ty] = written.map(|it| {
                        let t = self.m.weaken(it, cx.k);
                        self.m.zonk(cx.k, t)
                    });
                    match self.m.node(ty) {
                        Node::Interval | Node::CofSort => {
                            self.m.terms.var(tm).map(|ix| cx.depth() - 1 - ix)
                        }
                        _ => {
                            more.push((x, tm, ty));
                            Some(cx.depth() + more.len() as u32 - 1)
                        }
                    }
                }
            };
            task.written.push((x, entry));
        }
        (task, more)
    }

    /// The entries of the context by whose types and values the tactic may go: any may prove a side condition.
    pub(super) fn goes_by(&mut self, met: &Met) -> Vec<u32> {
        let (n, only) = (met.cx.depth(), met.shape(self).only);
        if only || met.tactic(self).sees_all {
            return Vec::from_iter((0..n).filter(|_| !only));
        }
        let (written, more) = self.written_variables(met);
        let mut named = vec![false; n as usize];
        (more.iter().flat_map(|it| [it.1, it.2])).for_each(|t| self.name_levels(t, n, &mut named));
        let mut all = written.in_reach(self.tree);
        all.retain(|&l| l < n);
        all.extend((0..n).filter(|&l| named[l as usize]));
        all.extend(self.candidate_levels(met.cx));
        all
    }

    /// `levels`: of a match's variables, in the order that they would have without recursion.
    pub fn in_plain_order(&mut self, cx: Cx, levels: Vec<u32>) -> Cx {
        if levels.is_sorted() || self.tree.calls() == 0 {
            return cx;
        }
        let (mut sorted, mut all) = (levels.clone(), self.placed(cx));
        sorted.sort_unstable();
        all.retain(|it| !levels.contains(&it.0));
        all.extend(levels.into_iter().zip(sorted));
        self.tasks.placed.push(all);
        let placed = self.tasks.placed.len() as u32;
        self.with_standing(cx, |it| it.placed = placed)
    }

    fn placed(&self, cx: Cx) -> Vec<(u32, u32)> {
        let at = self.standing(cx).placed.checked_sub(1);
        at.map_or(Vec::new(), |k| self.tasks.placed[k as usize].clone())
    }

    /// What the group has lifted and the terms written so far name, each after those that it names.
    fn locals(&mut self, w: &mut Writer) -> Vec<call::Local> {
        let mut all = Vec::new();
        for k in (0..self.lifts.heads.len()).rev() {
            let head = self.lifts.heads[k];
            if let (Node::Def(d, _), true) = (self.m.node(head), w.has(head)) {
                let (id, ty) = (self.m.outer_id(d.0).1, self.m.type_text(d));
                let body = self.m.body_text(d, values::Held::NONE);
                let mut helpers = self.helpers().iter().map(|it| it.1);
                let of = helpers.find(|it| self.m.terms.head_of(it.tm) == head);
                all.push(call::Local {
                    id,
                    name: self.looks.name_of(Ref(Table::Def, id)).into(),
                    of: of.map(|it| it.decl),
                    ty: w.term(self.m, ty),
                    body: body.map(|t| w.term(self.m, t)),
                });
            }
        }
        all.reverse();
        all
    }

    /// Marks the levels that a term of this depth names.
    fn needs(&mut self, t: Tm, depth: u32, needed: &mut [bool]) {
        match self.m.terms.hole(t) {
            true => self.name_levels(t, depth, needed),
            false => (self.m.free(t, false)).for_each(|x| needed[(depth - 1 - x) as usize] = true),
        }
    }

    /// A value of a shorter context, as a term of the longer.
    fn read_before(&mut self, cx: values::Cx, to: values::Cx, v: Val) -> Tm {
        let tm = self.m.quote(cx, v);
        let tm = self.naming_less(cx, v, tm).unwrap_or(tm);
        self.m.weaken(At { tm, cx }, to)
    }

    /// A form's constant takes what the call's term names: the value is handed computed, if a variable goes from it so and computing
    /// it does not take long.
    fn naming_less(&mut self, cx: values::Cx, v: Val, written: Tm) -> Option<Tm> {
        const UNITS: u64 = 1 << 16;
        let terms = self.m.terms;
        let an_end = |&r: &Tm| matches!(terms.node(r), Node::Zero | Node::One);
        let computes = |n: Node<'_>| match n {
            Node::Elim(..) | Node::The(..) | Node::Coe(_) | Node::HCom(..) => true,
            Node::ExtApp(_, at) => at.iter().any(an_end),
            Node::FCoe(_) | Node::TCoe(..) | Node::Cap(..) | Node::VProj(_) => true,
            _ => matches!(n, Node::PathCon(..) | Node::OutS(_) | Node::Sys(_)),
        };
        (self.tasks.for_a_form
            && !terms.hole(written)
            && !self.tasks.take_long.contains(&v)
            && values::data::any_node(terms, written, &mut Default::default(), computes))
        .then_some(())?;
        let both = |el: &mut Self| {
            let plain = el.m.without_lets(cx, written);
            Some((el.m.as_computed(plain), el.computed(cx, v, Val::NONE)?))
        };
        let both = values::view::within(self, |el| el.m, UNITS, both);
        if both.is_none() {
            self.tasks.take_long.insert(v);
        }
        let (plain, computed) = both??;
        let kept = Set::from_iter(self.free_in(computed));
        (self.free_in(plain).iter().any(|x| !kept.contains(x))).then_some(computed)
    }

    /// The task of a call: the entries in reach, and all that they name (s4 §4.13).
    /// `at_first`: of many hypotheses none, if the tactic wants them for side conditions alone and nothing would keep it from beginning
    /// anew.
    /// `barred`: none at all, as far as that can be. What `found` names has its type.
    pub(super) fn hand(
        &mut self,
        met: &Met,
        (holes, found): (Holes, &[Tm]),
        [at_first, barred]: [bool; 2],
    ) -> Res<(Task, Handed)> {
        const MANY: usize = 64;
        let (cx, k, n) = (met.cx, met.cx.k, met.cx.depth());
        let here = self.ambient(cx);
        self.tasks.for_a_form =
            here.in_a_form || here.in_where && self.group_holds(crate::text::UNFOLD);
        let (names_here, mut more) = self.written_variables(met);
        let named = self.named_outside(met);
        let lets = self.open_lets(cx);
        let of_holes = self.lets_of_holes(k);
        let goal = met.goal.map(|goal| self.showing_all(&lets, k, k, goal.ty));
        let goal = goal.map(|t| self.by_their_lets(&of_holes, k, t));
        let seen = met.args.iter().flat_map(Arg::readings);
        let mut seen = Vec::from_iter(seen.map(|it| self.seen(met, it, &named)));
        for it in &mut seen {
            [it.tm, it.ty] = [it.tm, it.ty].map(|t| self.by_their_lets(&of_holes, k, t));
        }
        let types = |it: &'_ Seen| Vec::from_iter(it.own.blanks.iter().map(|c| c.ty));
        let given = || met.listed().flat_map(|it| it.is.given());
        let calls = self.served_at(cx, met.served.clone()).into_iter();
        let calls = Vec::from_iter(calls.map(|(call, ty)| (call, self.quote(cx, ty))));
        // (values at which a goal is said to fail are checked against all that is assumed)
        let it = met.tactic(self);
        let sees_all = (it.by_hypotheses || it.sees_all) && !met.shape(self).only;
        let mut needed = vec![sees_all; n as usize];
        // (that the functions in hand have their types is to be shown)
        (self.functions_around(cx).iter()).for_each(|it| needed[it.1 as usize] = false);
        let mut reach = names_here.in_reach(self.tree);
        let unread = met.args.iter().any(|it| matches!(it, Arg::Rest));
        if met.shape(self).only && !unread && met.tactic(self).reads != Reads::OnDemand {
            (more, reach) = Default::default();
        }
        let plain = |it: &Seen| (it.own.blanks.iter()).all(|c| self.role(c.id) == Role::Free);
        let again = !(self.wording || self.sketch || met.stands.tried || met.stands.in_a_try);
        let lean = (barred || at_first && reach.len() >= MANY && again)
            && !(it.by_hypotheses || it.sees_all || it.reads == Reads::OnDemand)
            && seen.iter().all(plain);
        let mut in_reach = vec![false; n as usize];
        (reach.into_iter().filter(|&l| l < n)).for_each(|l| in_reach[l as usize] = true);
        let mut candidate = vec![false; n as usize];
        for l in self.candidate_levels(cx).filter(|&l| l < n) {
            (candidate[l as usize], needed[l as usize]) = (true, true);
        }
        // (a subject is handed as a variable, but where it may be searched for calls of what is listed)
        let subjects = met.args.iter().flat_map(|it| {
            let is = matches!(it, Arg::Subject(_));
            it.readings().map(move |_| is)
        });
        let names = met.listed().any(|it| matches!(it.is, Is::Name(_)));
        let carries = !it.sees_all && (it.matches || !names);
        let carried = |(it, is): &(&Seen, bool)| {
            *is && carries && !self.m.terms.hole(it.tm) && self.m.terms.var(it.tm).is_none()
        };
        let carried = seen.iter().zip(subjects).filter(carried);
        let carried = Vec::from_iter(carried.map(|it| (it.0.tm, it.0.ty)));
        let place = |t: Tm| carried.iter().rev().position(|it| it.0 == t);
        let mut typed = vec![false; n as usize];
        for (it, read) in seen.iter().zip(met.args.iter().flat_map(Arg::readings)) {
            let bare = self.m.terms.var(it.tm).filter(|_| read.subject && carries);
            for t in [vec![it.tm, it.ty], types(it)].concat() {
                match bare {
                    _ if t == it.tm && place(t).is_some() => {}
                    Some(x) if lean && t == it.tm => needed[(n - 1 - x) as usize] = true,
                    _ if lean => (self.each_level(t, n, &|b| it.own.has(On::Blank(b))))
                        .into_iter()
                        .for_each(|l| typed[l as usize] = true),
                    _ => self.needs(t, n, &mut typed),
                }
            }
        }
        let all = given().flat_map(|it| it.2.iter().copied());
        let all = all.chain(calls.iter().flat_map(|it| [it.0, it.1]));
        let all = all.chain(more.iter().flat_map(|it| [it.1, it.2]));
        // (a look-up may find an instance that holds a hole)
        let marked = self.marked_with_holes(cx);
        let all = all.chain(marked.iter().chain(found).copied());
        (all.chain(goal)).for_each(|t| self.needs(t, n, &mut typed));
        let (mut entries, mut faces) = (Vec::with_capacity(n as usize), Vec::new());
        let (mut withheld, mut to_come, mut bare) = (Vec::new(), Vec::new(), Vec::new());
        let (mut in_a_type, mut hides_a_hole) = (vec![false; n as usize], false);
        let mut shows_a_hole = false;
        (seen.iter().map(|it| it.ty).chain(goal)).for_each(|t| self.needs(t, n, &mut in_a_type));
        let mut before = k;
        for l in (0..n).rev() {
            let upto = before;
            before = self.m.outer(upto, l);
            let kind = self.m.entry_at(upto, l);
            let is_named = typed[l as usize];
            // (a value in which nothing is open assumes nothing)
            let open = !self.nothing_open() && self.m.value_at(upto, l).meta();
            let plain_let = kind == Entry::Let && !(it.sees_all || candidate[l as usize] || open);
            let is_needed = needed[l as usize] && !(plain_let && sees_all);
            let spare = matches!(kind, Entry::Var | Entry::Let) && !(is_named || is_needed);
            let ty = self.m.type_at(upto, l);
            // (a variable that is the one element of its type serves as well as any that is still open)
            let mut the_one = || {
                barred
                    && kind == Entry::Var
                    && self.m.open_in(ty) == Open::Nothing
                    && self.m.only_element(n, ty).is_some()
            };
            if spare && (!in_reach[l as usize] || lean && !the_one()) || kind == Entry::Dead {
                entries.push((None, None));
                bare.extend((kind != Entry::Dead).then_some(l));
                continue;
            }
            let v = self.m.value_at(upto, l);
            // (of a proof of an equation that nothing names the type is all that counts)
            let carried = lean && !candidate[l as usize];
            let idle = kind == Entry::Let && !is_named && (carried || self.is_a_path_type(k, ty));
            let earlier = &of_holes[..of_holes.partition_point(|it| it.0 < l)];
            let ty = self.showing_all(&lets, before, k, ty);
            let ty = self.by_their_lets(earlier, k, ty);
            // (a second `let` of a hole is the first)
            let again = |b| earlier.iter().any(|it| it.1 == b);
            let again = (of_holes.get(earlier.len())).is_some_and(|it| it.0 == l && again(it.1));
            let unknown = kind == Entry::Let && !again && self.is_unknown(v);
            let named = unknown && in_a_type[l as usize];
            let part = kind == Entry::Let && !(unknown || idle || is_named) && self.holds_a_hole(v);
            let withholds = match holes {
                Holes::Shown => unknown && !named,
                Holes::Hidden => unknown || part,
                Holes::Whole => unknown,
            };
            (hides_a_hole, shows_a_hole) = (hides_a_hole || named, shows_a_hole || part);
            withheld.extend((withholds && self.role_of(v) == Some(Role::StandIn)).then_some(l));
            to_come.extend(withholds.then_some(l));
            let value = match kind {
                Entry::Let if !(idle || withholds) => {
                    let here = self.m.binders_of(k, l + 1);
                    let t = match self.tasks.lets.get(&here) {
                        Some(&At { tm, cx }) => {
                            let tm = self.m.zonk(cx, tm);
                            self.m.weaken(At { tm, cx }, k)
                        }
                        None => self.read_before(before, k, v),
                    };
                    Some(self.by_their_lets(earlier, k, t))
                }
                Entry::Fixed => {
                    let (x, to) = (self.mk(Node::Var(n - 1 - l)), self.quote(cx, v));
                    let under = self.m.terms.var(to).map_or(l, |ix| l.max(n - 1 - ix)) + 1;
                    faces.push((
                        under,
                        if v == Val::TOP {
                            x
                        } else {
                            self.mk(Node::Eq(x, to))
                        },
                    ));
                    None
                }
                _ => None,
            };
            ([ty].into_iter().chain(value)).for_each(|t| self.needs(t, n, &mut typed));
            if let (Some(t), true) = (value, in_a_type[l as usize]) {
                self.needs(t, n, &mut in_a_type);
            }
            entries.push((Some(ty), value));
        }
        entries.reverse();
        faces.sort_by_key(|it| it.0);
        let further = more
            .iter()
            .map(|it| (it.1, it.2))
            .chain(calls.iter().copied());
        entries.extend(further.clone().map(|it| (Some(it.1), Some(it.0))));
        entries.extend(carried.iter().map(|it| (Some(it.1), None)));
        let further = further.chain(carried.iter().copied());

        let params = self.tree[self.has_the_levels(cx)].levels.len() as u32;
        let mut h = Handed {
            at: Some(k),
            depth: n,
            params,
            more: further.map(|it| it.0).collect(),
            calls: more.len(),
            withheld,
            to_come,
            hides_a_hole,
            shows_a_hole,
            bare,
            lean,
            barred,
            lets: lets.iter().map(|it| it.0).collect(),
            ..Handed::default()
        };
        let none = Own::default();
        if !self.nothing_open() {
            let (all, met) = (
                entries.iter().flat_map(|it| [it.0, it.1]),
                &mut Set::default(),
            );
            let all = all.chain([goal]).flatten().chain(marked);
            all.for_each(|t| self.open_from(&mut h, &none, t, met));
            for it in &seen {
                let all = types(it).into_iter().chain([it.tm, it.ty]);
                all.for_each(|t| self.open_from(&mut h, &it.own, t, met));
            }
        }

        if let Some(open) = h.ring.or(seen.iter().find_map(|it| it.own.ring)) {
            return Err(self.is_not_determined(met.e, open));
        }
        let (mut w, mut lost) = (std::mem::take(&mut self.tasks.writer), None);
        let variable = |k| {
            let x = self.mk(Node::Var(k as u32));
            w.term(self.m, x)
        };
        let variables = Vec::from_iter((0..carried.len()).map(variable));
        let mut root = |el: &mut Self, own: &Own, bound: [usize; 2], t: Tm| -> Root {
            let t = el.written(Some(&h), own, bound, t);
            lost = lost.or(t.err());
            t.map_or(0, |t| w.term(el.m, t))
        };
        let mut given_open = Vec::new();
        (given().flat_map(|it| &it.2)).for_each(|&t| self.all_open(t, &mut given_open));
        given_open.retain(|&on| !self.is_older(met.begun, on));
        let made = |el: &Self, b| el.made_by(met, b) || given_open.contains(&On::Blank(b));
        let open = h.open.iter().map(|c| call::Open {
            ty: root(self, &none, [0; 2], c.ty),
            arity: c.args.len() as u32,
            at: self.origin(c.id).at,
            stands: match self.stands_for(c, None) {
                For::Argument if made(self, c.id) => For::OwnArgument,
                For::Instance if made(self, c.id) => For::OwnInstance,
                For::Hole if made(self, c.id) => For::OwnHole,
                stands => stands,
            },
            number: c.id.0,
        });
        let open = Vec::from_iter(open);
        let names = self
            .entry_names(cx, n)
            .into_iter()
            .map(|x| self.m.text_of(x));
        let further = more
            .iter()
            .map(|it| self.tree.name(self.tree[it.0].name).into());
        let results = calls.iter().chain(&carried).map(|_| "result".into());
        let names = Vec::from_iter(names.chain(further).chain(results));
        let first_call = n as usize + more.len();
        let each =
            |(l, (name, (ty, value))): (u32, (String, (Option<Tm>, Option<Tm>)))| call::Entry {
                name,
                ty: ty.map(|t| root(self, &none, [0; 2], t)),
                value: value.map(|t| {
                    let earlier = (l as usize).saturating_sub(first_call);
                    root(self, &none, [0, earlier], t)
                }),
                instance: candidate.get(l as usize) == Some(&true),
            };
        let entries = Vec::from_iter((0..).zip(names.into_iter().zip(entries)).map(each));
        let faces = Vec::from_iter(
            faces
                .into_iter()
                .map(|(l, t)| (l, root(self, &none, [0; 2], t))),
        );
        let goal = goal.map(|t| root(self, &none, [0; 2], t));
        let head = |(item, levels, args): &(Item, Vec<Level>, Vec<Tm>)| {
            let levels = Vec::from_iter(levels.iter().map(|&l| self.mk(Node::Type(l))));
            let [levels, args] = [&levels, args]
                .map(|all| Vec::from_iter(all.iter().map(|&t| root(self, &none, [0; 2], t))));
            let item = *item;
            call::Head { item, levels, args }
        };
        let mut heads = Vec::from_iter(given().map(head)).into_iter();
        let mut next = seen.iter();
        let mut read = |el: &mut Self, it: &Reading| {
            let (Seen { own, tm, ty }, mut shown) = (next.next().expect("it was seen"), Vec::new());
            el.all_open(*ty, &mut shown);
            let blank = |(j, c): (usize, &Closed)| call::Blank {
                ty: root(el, own, [j, 0], c.ty),
                at: el.origin(c.id).at,
                stands: match (el.stands_for(c, Some(cx)), el.role(c.id)) {
                    // (a match finds it as any argument)
                    (For::Check, Role::Instance)
                        if c.args.is_empty() && shown.contains(&On::Blank(c.id)) =>
                    {
                        For::Argument
                    }
                    (stands, _) => stands,
                },
            };
            call::Read {
                blanks: own.blanks.iter().enumerate().map(blank).collect(),
                levels: own.levels.len() as u32,
                term: match place(*tm).filter(|_| own.blanks.is_empty()) {
                    Some(k) => variables[k],
                    None => root(el, own, [own.blanks.len(), calls.len()], *tm),
                },
                ty: root(el, own, [own.blanks.len(), 0], *ty),
                in_brackets: match (el.tasks.kept_late.iter())
                    .rfind(|late| (late.0, late.1) == (it.entry, it.text))
                {
                    Some(late) => el.in_brackets(late.2),
                    None => it.in_brackets.clone(),
                },
            }
        };
        let arg = |arg: &Arg| match arg {
            Arg::Rest => call::Arg::Rest,
            Arg::Subject(it) => call::Arg::Subject(read(self, it)),
            Arg::List(all) => call::Arg::List(Vec::from_iter(all.iter().map(|it| call::Listed {
                text: it.text,
                whole: it.whole,
                back: it.back,
                by: it.by,
                is: match &it.is {
                    Is::Name(all) => call::Is::Name(heads.by_ref().take(all.len()).collect()),
                    Is::Term(it) => call::Is::Term(read(self, it)),
                    Is::Where(f, it) => {
                        call::Is::Where(read(self, f), it.as_ref().map(|it| read(self, it)))
                    }
                },
            }))),
        };
        let args = Vec::from_iter(met.args.iter().map(arg));
        let locals = self.locals(&mut w);
        let mut nodes = Vec::new();
        w.finish(&mut nodes);
        let gone = (h.open.iter().map(|c| c.id)).find(|&b| self.m.is_given_up(b));
        let gone = gone.map(Ok).or(w.open.take().filter(|&it| it == Err(GONE)));
        self.tasks.writer = w;
        if let Some(gone) = gone {
            return Err(self.holds_what_is_gone(gone, self.tree.at(met.e)));
        }
        if let Some(open) = lost {
            return Err(self.is_not_determined(met.e, open));
        }
        let symbols = self.symbols(cx).into_iter().map(|p| self.m.outer_id(p.0).1);
        // (open levels go as parameters, and an entry's own as the first patterns)
        let most = values::level::MOST_PARAMETERS as usize / 2;
        let own = seen.iter().map(|it| it.own.levels.len());
        let all = params as usize + h.levels.len() + own.clone().sum::<usize>();
        if all >= ASKED.start as usize || own.chain([h.levels.len()]).any(|it| it >= most) {
            values::limit::limit(values::Limit::Ids)
        }
        let total = first_call as u32;
        let task = Task {
            nodes,
            levels: (params, h.levels.len() as u32),
            open,
            locals,
            symbols: symbols.collect(),
            entries,
            faces,
            written: (names_here.written.into_iter())
                .map(|(x, l)| (x, l.filter(|&l| l < total)))
                .collect(),
            barred: names_here.barred,
            placed: self.placed(cx),
            goal,
            args,
            stands: met.stands,
            room: (self.mode.steps, self.mode.bytes, self.mode.floor),
        };
        let texts = met.args.iter().flat_map(Arg::readings).map(|it| it.text);
        h.own = texts.zip(seen.into_iter().map(|it| it.own)).collect();
        Ok((task, h))
    }

    /// Terms of the context, as the task has them. A term that names an own blank, or what the task does not see, has no root.
    pub(super) fn hand_more(&mut self, h: &Handed, own: &Own, terms: &[Option<Tm>]) -> call::Terms {
        let mut w = Writer::default();
        let root = |t: &Option<Tm>| {
            let mut open = Vec::new();
            self.all_open((*t)?, &mut open);
            let seen = |on: &On| match *on {
                On::Blank(b) => h.open.iter().any(|c| c.id == b),
                On::Level(p) => h.levels.contains(&p) || own.levels.contains(&p),
            };
            open.iter().all(seen).then_some(())?;
            let t = self.written(Some(h), own, [0; 2], (*t)?).ok()?;
            Some(w.term(self.m, t))
        };
        let (roots, mut nodes) = (Vec::from_iter(terms.iter().map(root)), Vec::new());
        w.finish(&mut nodes);
        call::Terms { nodes, roots }
    }

    fn numbers_put(
        &mut self,
        h: &Handed,
        levels: &[u32],
        t: Tm,
        under: u32,
        done: &mut Map<(Tm, u32), Tm>,
    ) -> Tm {
        let level = !levels.is_empty() && self.m.terms.flags(t) & values::LEVEL != 0;
        if !(level || self.m.terms.hole(t)) {
            return t;
        }
        if let Some(&known) = done.get(&(t, under)) {
            return known;
        }
        self.m.deeper();
        let level = |p: u32| match p.checked_sub(call::NAMED_LEVELS) {
            _ if p == GONE || ASKED.contains(&p) => Some(p),
            Some(k) => Some(levels[levels.len() - 1 - k as usize]),
            None => Some(p.checked_sub(h.params).map_or(p, |k| levels[k as usize])),
        };
        let (head, args) = values::data::spine(self.m.terms, t);
        let new = match (self.m.node(head), self.with_levels(t, level)) {
            (Node::Blank(id), _) => {
                let args = args.into_iter();
                let args = args.map(|a| self.numbers_put(h, levels, a, under, done));
                let args = Vec::from_iter(args);
                self.at_a_place(h.numbered(id.0), args, (h.at, h.depth + under))
            }
            (_, Some(new)) => new,
            _ => {
                let kids = self.m.terms.kids(t);
                let kids = kids.map(|(c, k)| self.numbers_put(h, levels, c, under + k, done));
                let kids = Vec::from_iter(kids);
                self.m.out().remake(t, &kids)
            }
        };
        done.insert((t, under), new);
        new
    }

    /// The terms of an answer, with blanks and levels for their numbers; the first stands under so many `rests`. `of`: the entry whose own
    /// levels they count; none: those of all in turn. `named`: what stands for [`call::NAMED_LEVELS`].
    pub(super) fn taken(
        &mut self,
        h: &Handed,
        (of, named): (Option<&Own>, &[u32]),
        (nodes, roots): (&[u8], &[Root]),
        rests: usize,
    ) -> Option<Vec<Tm>> {
        let all = of
            .into_iter()
            .chain(h.own.iter().map(|it| &it.1).filter(|_| of.is_none()));
        let levels = Vec::from_iter(
            h.levels
                .iter()
                .chain(all.flat_map(|it| &it.levels))
                .chain(named.iter().rev())
                .copied(),
        );
        let (mut terms, mut done) = (self.m.terms_from(nodes, roots).ok()?, Map::default());
        for (k, t) in terms.iter_mut().enumerate() {
            let under = h.more.len() + if k == 0 { rests } else { 0 };
            *t = self.numbers_put(h, &levels, *t, under as u32, &mut done);
        }
        Some(terms)
    }

    /// One term that names no own blank, under a variable for each of `rests`, as a term of the context.
    /// `named`: what stands for [`call::NAMED_LEVELS`].
    pub(super) fn back_in_context(&mut self, h: &Handed, named: &[u32], rests: &[Tm], t: Tm) -> Tm {
        let own = h.own.iter().flat_map(|it| &it.1.levels);
        let levels = Vec::from_iter(
            h.levels
                .iter()
                .chain(own)
                .chain(named.iter().rev())
                .copied(),
        );
        let under = (h.more.len() + rests.len()) as u32;
        let t = self.numbers_put(h, &levels, t, under, &mut Map::default());
        self.in_context(h, rests, t)
    }

    /// Such a term, under the task's entries and a variable for each of `rests`, as a term of the context.
    pub(super) fn in_context(&mut self, h: &Handed, rests: &[Tm], t: Tm) -> Tm {
        let put = [&h.more[..], rests].concat();
        match put.is_empty() {
            true => t,
            false => self.m.put_for(t, h.depth, &put),
        }
    }

    /// A term of the entry's text and its type, over the own blanks that they name and over the own levels.
    fn bound_over(&mut self, it: &Reading, own: &Own, both: [Tm; 2]) -> Res<[Tm; 2]> {
        if let Some(open) = own.ring {
            return Err(self.is_not_determined(it.text, open));
        }
        let under = |el: &mut Self, count, t| {
            (el.written(None, own, [count, 0], t)).map_err(|on| el.is_not_determined(it.text, on))
        };
        let [tm, ty] = both.map(|t| under(self, own.blanks.len(), t));
        let (mut tm, mut ty) = (tm?, ty?);
        for (j, c) in own.blanks.iter().enumerate().rev() {
            let a = under(self, j, c.ty)?;
            tm = self.m.out().lam(Name(0), values::Binder::Term, tm);
            ty = self.m.out().pi(Name(0), a, ty);
        }
        self.tasks.asked += own.levels.len() as u32;
        Ok([tm, ty])
    }

    /// An entry that goes into no term, with its type. `Err` inside: it is no function of this blank.
    pub(super) fn over_its_own(&mut self, met: &Met, it: &Reading) -> Res<Result<[Tm; 2], On>> {
        let named = self.named_outside(met);
        let Seen { own, tm, ty } = self.seen(met, it, &named);
        let stays = |c: &&Closed| match self.role(c.id) {
            Role::StandIn => self.behind(c.id).is_some(),
            _ => it.met_open.get(),
        };
        match own.blanks.iter().find(stays) {
            Some(c) => Ok(Err(On::Blank(c.id))),
            None => self.bound_over(it, &own, [tm, ty]).map(Ok),
        }
    }

    pub(super) fn open_in_what_is_owed(&mut self, met: &Met, it: &Reading, found: &mut Vec<On>) {
        for k in met.owed..self.owed().len() {
            let (cx, tm, ty, _) = self.owed()[k].parts();
            if self.read_in(it.entry, cx) {
                ([tm].into_iter().chain(ty)).for_each(|t| self.all_open(t, found));
            }
        }
    }

    /// What the entry's text owes to the kernel is closed over the blanks that go with the entry; under a face of that text it cannot be.
    pub(super) fn owed_over_its_own(
        &mut self,
        met: &Met,
        it: &Reading,
        outside: &NamedOutside,
    ) -> Res {
        for k in met.owed..self.owed().len() {
            let (cx, tm, ty, _) = self.owed()[k].parts();
            if !self.read_in(it.entry, cx) {
                continue;
            }
            let (from, mut named) = (met.cx.depth(), vec![false; cx.depth() as usize]);
            let mut binders = self.telescope(cx, cx.k, from, &[]).0;
            let (tm, (one, zero)) = (self.m.zonk(cx.k, tm), self.nothing());
            let ty = ty.map(|ty| self.m.zonk(cx.k, ty));
            ([tm].into_iter().chain(ty)).for_each(|t| self.name_levels(t, cx.depth(), &mut named));
            for (l, it) in (from..cx.depth()).zip(&mut binders).rev() {
                match named[l as usize] {
                    true => ([it.1].into_iter().chain(it.2))
                        .for_each(|t| self.name_levels(t, l, &mut named)),
                    false => (it.1, it.2) = (one, zero),
                }
            }
            let [tm, ty] = match ty {
                Some(ty) => [tm, ty],
                None => {
                    binders.push((Name(0), tm, None));
                    [zero.expect("a type"), one]
                }
            };
            let both = [(tm, true), (ty, false)].map(|it| self.over_binders(&binders, it.0, it.1));
            let (mut own, whole) = (Own::default(), self.mk(Node::The(both[1], both[0])));
            self.own_in(met, it, outside, whole, &mut own, &mut Set::default());
            let blanks = own.blanks.iter().map(|c| On::Blank(c.id));
            let levels = own.levels.iter().map(|&p| On::Level(p));
            let Some(first) = blanks.chain(levels).next() else {
                continue;
            };
            if self.ambient(met.cx).assumed != self.ambient(cx).assumed {
                return Err(self.is_not_determined(it.text, first));
            }
            // (what stands for a term that has been read is no variable)
            if let Some(c) = own.blanks.iter().find(|c| self.behind(c.id).is_some()) {
                return Err(self.is_not_determined(it.text, On::Blank(c.id)));
            }
            let [tm, ty] = self.bound_over(it, &own, both)?;
            let outer = self.with_values(cx, self.m.outer(cx.k, from));
            self.owe_anew(k, outer, tm, ty);
        }
        Ok(())
    }
}

/// The blank, if the term of this depth is one at the variables of its own context.
fn where_it_stands(m: &mut Machine, t: Tm, depth: u32) -> Option<BlankId> {
    let Node::Blank(b) = m.node(t) else {
        return None;
    };
    let (terms, mut all) = (m.terms, 0..m.row(b).cx.depth);
    let own = |it, l| terms.var(it).is_some_and(|x| x + l + 1 == depth);
    all.all(|l| m.entry_of(t, l).is_none_or(|it| own(it, l)))
        .then_some(b)
}
