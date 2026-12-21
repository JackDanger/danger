// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A text belongs to the context in which it was written, and goes to another by a map on levels alone. A blank's node is such a
//! map too, from the blank's context to its place: the first levels go to themselves, and each other to a term or to nothing.
//! A node shares a level only if the place's variable of that level IS the entry; and no text that is put at a place may name
//! a level for which the place gives nothing. Nodes are made and taken apart here alone, and so are the texts of blanks kept.

use crate::hash::Set;
use crate::hold::Held;
use crate::machine::{Exact, Machine};
use crate::read::Ren;
use crate::scope::{Cx, Entry, Scope};
use crate::term::{BlankId, Node, Terms, Tm};
use crate::value::*;

/// A term with the context in which it stands.
#[derive(Clone, Copy)]
pub struct At {
    pub tm: Tm,
    pub cx: Cx,
}

/// A text of a blank's context that names no let, and so may be put at any place.
#[derive(Clone, Copy, Default)]
pub(crate) struct Bare(Tm);

impl Bare {
    /// To be looked at.
    pub(crate) fn text(self) -> Tm {
        self.0
    }
}

/// Of a blank, in its context as it is now; 0 until they are there.
#[derive(Default)]
pub(crate) struct Texts {
    bare: Bare,
    ty: Bare,
    /// the term that it was given, which may name lets
    written: Tm,
    /// that, or the bare one, with all put in that had been solved
    finished: Tm,
    /// the text of which these are to be read again, so that they name nothing that it did not
    stale: Tm,
    /// `Blanks::taken` when these were last looked at
    seen: u32,
    /// the finished term has been noted for the hold (hold.rs)
    held: bool,
}

/// What a place gives for a level of the blank's context.
#[derive(Clone, Copy)]
pub enum Given {
    Shared,
    Term(Tm),
    /// the level is a let's or is dead, or the blank has lost it
    Nothing,
}

/// A node, as it counts now that its blank may have lost levels.
pub struct Place<'h> {
    terms: &'h Terms,
    pub shared: u32,
    /// of the place, if anything is shared; of the blank's context
    depth: u32,
    home: u32,
    rest: &'h [Tm],
}

impl<'h> Place<'h> {
    /// The levels past those that are shared, in runs: the first, how many, and the term for it if there is one.
    fn runs(&self) -> impl Iterator<Item = (u32, u32, Option<Tm>)> + use<'h> {
        let (terms, home, mut next) = (self.terms, self.home, self.shared);
        self.rest.iter().map_while(move |&x| {
            let (l, none) = (next, nothing(terms, x));
            next += none.max(1);
            (l < home).then(|| (l, next.min(home) - l, (none == 0).then_some(x)))
        })
    }

    pub fn terms(&self) -> impl Iterator<Item = (u32, Tm)> + use<'h> {
        self.runs().filter_map(|it| Some((it.0, it.2?)))
    }

    pub fn gives(&self, level: u32) -> Given {
        match self.runs().find(|it| level < it.0 + it.1) {
            _ if level < self.shared => Given::Shared,
            Some((.., Some(x))) => Given::Term(x),
            _ => Given::Nothing,
        }
    }

    /// The indices of the levels that are shared.
    pub fn shared_indices(&self) -> std::ops::Range<u32> {
        self.depth - self.shared..self.depth
    }

    pub(crate) fn is_home(&self) -> bool {
        self.shared == self.home
    }
}

/// For how many levels a child of a node gives nothing.
fn nothing(terms: &Terms, t: Tm) -> u32 {
    match terms.node(t) {
        Node::Nothing(levels) => levels,
        _ => 0,
    }
}

/// From one depth to another: the levels below `fixed` stay, and the others go to terms of the new depth, or nowhere.
struct Move<'a, 'h> {
    from: u32,
    to: u32,
    fixed: u32,
    /// the depths count only by their difference, so that no blank comes to share anything
    loose: bool,
    /// an open blank may stand at a level that goes nowhere; if it comes to name it, its solution cannot be put there
    lenient: bool,
    /// names it in a memo that is kept
    stamp: u32,
    f: &'a Goes<'a, 'h>,
}

type Goes<'a, 'h> = dyn Fn(&mut Machine<'h>, u32) -> Option<Tm> + 'a;

impl<'h> Machine<'h> {
    /// The first variables of `inner` are those of `outer`, as far as can be seen: faces and solutions may have changed types, and
    /// what is dead in either may be anything.
    pub fn extends(&mut self, inner: Cx, outer: Cx) -> bool {
        if self.is_made_from(inner, outer) {
            return true;
        }
        let (mut a, mut b) = (self.cut(inner.tys, outer.depth), outer.tys);
        let key = [a.0 | 1, b.0];
        if inner.depth < outer.depth || a == b || self.reading.fronts.get(key) != 0 {
            return inner.depth >= outer.depth;
        }
        let (mut level, mut plain) = (outer.depth, true);
        while a != b {
            self.meter.walk(1);
            level -= 1;
            let (x, y, class) = (self.part(a, 1), self.part(b, 1), |m: &Self, it| {
                m.class_of(it)
            });
            let told = (x.flags() | y.flags()) & (ATOMS | META | SYM) == 0;
            let lets = |m: &Self, it| m.class_of(it) <= Entry::Let;
            let alike = class(self, a) == class(self, b) || lets(self, a) && lets(self, b);
            if !alike || told && self.differ(inner.depth, Val::NONE, 1 << 8, |_| [x, y]) {
                // (one binder has two types on two faces)
                let [own, other] = [inner, outer].map(|cx| self.binders_of(cx, level + 1));
                if own != other
                    && [inner, outer]
                        .map(|cx| self.entry_at(cx, level))
                        .iter()
                        .all(|it| *it != Entry::Dead)
                {
                    return false;
                }
                plain = false;
            }
            (a, b) = (self.part(a, 0), self.part(b, 0));
        }
        if plain {
            self.reading.fronts.put(key, 1);
        }
        true
    }

    /// A name for the first `n` binders of the context, whatever has become of them.
    pub fn binders_of(&self, cx: Cx, n: u32) -> Val {
        self.cut(cx.born, n)
    }

    /// By more binders, faces, or what is said anew of its entries.
    pub fn is_made_from(&self, inner: Cx, outer: Cx) -> bool {
        inner.depth >= outer.depth && self.cut(inner.born, outer.depth) == outer.born
    }

    /// The term in a context whose first variables were bound again as those of its own.
    pub fn rebound(&mut self, it: At, to: Cx) -> Tm {
        assert!(
            self.terms.fits(it.tm, it.cx.depth),
            "a term of another context"
        );
        assert!(
            self.extends(to, it.cx),
            "a context that is not like the term's"
        );
        if self.has_dead(to.env.list) {
            let named = self.levels_named(it.tm, it.cx.depth, false);
            let live = named.iter().all(|&l| self.entry_at(to, l) != Entry::Dead);
            assert!(live, "a term names what is dead where it goes");
        }
        self.shift(it.tm, to.depth - it.cx.depth)
    }

    /// The term in a context that was made from its own.
    #[track_caller]
    pub fn weaken(&mut self, it: At, to: Cx) -> Tm {
        self.weaken_under(it, 0, to)
    }

    /// The same of a term that stands under so many more variables, which stay innermost.
    #[track_caller]
    pub fn weaken_under(&mut self, it: At, under: u32, to: Cx) -> Tm {
        assert!(
            self.terms.fits(it.tm, it.cx.depth + under),
            "a term names a variable that its context lacks"
        );
        let same = self.is_made_from(to, it.cx);
        assert!(same, "a context that does not extend the term's");
        match to.depth - it.cx.depth {
            0 => it.tm,
            by => self.shifted(it.tm, by, under),
        }
    }

    /// A term of depth `from` at depth `to`: the levels below `fixed` stay, and each other level goes to the term of depth
    /// `to` that `f` gives. None: it names a level for which there is none, or an open blank in it may come to.
    pub fn moved_by(&mut self, t: Tm, depths: [u32; 3], f: &Goes<'_, 'h>) -> Option<Tm> {
        self.moved_so(t, depths, f, [false; 2], None)
    }

    /// The same, but an open blank may stand at such a level; with a memo that is kept, in which the number names the depths
    /// and `f`.
    pub fn moved_with(
        &mut self,
        t: Tm,
        depths: [u32; 3],
        f: &Goes<'_, 'h>,
        kept: (u32, &mut Exact<2>),
    ) -> Option<Tm> {
        self.moved_so(t, depths, f, [false, true], Some(kept))
    }

    /// As `moved_by`, to a place whose depth is not in hand.
    pub fn moved_off(&mut self, t: Tm, from: u32, f: &Goes<'_, 'h>) -> Option<Tm> {
        self.moved_so(t, [from, 0, 0], f, [true, false], None)
    }

    fn moved_so(
        &mut self,
        t: Tm,
        [from, to, fixed]: [u32; 3],
        f: &Goes<'_, 'h>,
        [off, lenient]: [bool; 2],
        kept: Option<(u32, &mut Exact<2>)>,
    ) -> Option<Tm> {
        assert!(
            self.terms.fits(t, from) && fixed <= from.min(to),
            "a term names a variable that its context lacks"
        );
        // (only a term that shares shows that its depth is what it is said to be)
        let loose = off || !self.terms.rooted(t);
        let mut by = Move {
            from,
            to,
            fixed,
            loose,
            lenient,
            stamp: 0,
            f,
        };
        if let Some((stamp, done)) = kept {
            by.stamp = stamp;
            return self.move_under(t, 0, &by, done);
        }
        let mut done = self.reading.memos.pop().unwrap_or_default();
        let new = self.move_under(t, 0, &by, &mut done);
        done.clear();
        self.reading.memos.push(done);
        new
    }

    /// The term with `f` put for each free variable, by its index; `f` gives terms of the new context.
    pub fn substitute(&mut self, t: Tm, f: &dyn Fn(&mut Self, u32) -> Tm) -> Tm {
        let from = self.terms.loose(t);
        let new = self.moved_off(t, from, &|m, l| Some(f(m, from - 1 - l)));
        new.expect("a variable of the term was given no value")
    }

    /// The same where levels go to levels.
    pub fn renamed(
        &mut self,
        t: Tm,
        [from, to]: [u32; 2],
        f: &dyn Fn(u32) -> Option<u32>,
    ) -> Option<Tm> {
        let fixed = (0..from.min(to))
            .find(|&l| f(l) != Some(l))
            .unwrap_or(from.min(to));
        self.moved_by(t, [from, to, fixed], &|m, l| {
            f(l).map(|l| m.out().var(to - 1 - l))
        })
    }

    /// The term in the first `depth` variables of its context. None: it names another.
    pub fn strengthen(&mut self, it: At, depth: u32) -> Option<Tm> {
        self.moved_by(it.tm, [it.cx.depth, depth, depth], &|_, _| None)
    }

    /// A term under `with.len()` more variables than `depth`, at these terms of that depth, the outermost first.
    pub fn put_for(&mut self, t: Tm, depth: u32, with: &[Tm]) -> Tm {
        let depths = [depth + with.len() as u32, depth, depth];
        let put = |_: &mut Self, l: u32| Some(with[(l - depth) as usize]);
        self.moved_by(t, depths, &put)
            .expect("a variable of the term was given no value")
    }

    fn move_under(
        &mut self,
        t: Tm,
        under: u32,
        by: &Move<'_, 'h>,
        done: &mut Exact<2>,
    ) -> Option<Tm> {
        let terms = self.terms;
        if terms.loose(t) <= under && !terms.rooted(t) {
            return Some(t);
        }
        let level = |m: &mut Self, l: u32| match l {
            _ if l < by.fixed => Some(m.out().var(by.to + under - 1 - l)),
            _ if l >= by.from => Some(m.out().var(by.from + under - 1 - l)),
            _ => (by.f)(m, l).map(|it| m.shift(it, under)),
        };
        if let Some(x) = terms.var(t) {
            return level(self, by.from + under - 1 - x);
        }
        let pair = |a: u32, b: u32| u64::from(a) << 32 | u64::from(b);
        let key = [pair(t.0, by.stamp), pair(by.from, under)];
        match done.get(key) {
            0 => {}
            known => return (known != u64::MAX).then_some(Tm(known as u32)),
        }
        self.deeper();
        let new = if let Node::Blank(id) = self.node(t) {
            let place = self.place(t);
            let kept = place.shared.min(by.fixed);
            let mut read = self.bound_from(self.row(id).cx, kept);
            read.retain(|l| self.row(id).dead().binary_search(l).is_err());
            let (mut all, mut lost) = (Vec::new(), Vec::new());
            for l in kept..place.shared {
                let given = self.row(id).guard || read.binary_search(&l).is_ok();
                let new = given.then(|| level(self, l)).flatten();
                lost.extend((given && new.is_none()).then_some(l));
                all.push((1, new));
            }
            for (l, count, x) in place.runs() {
                let new = x.and_then(|x| self.move_under(x, under, by, done));
                lost.extend((x.is_some() && new.is_none()).then_some(l));
                all.push((count, new));
            }
            let named = match self.solution(id) {
                _ if lost.is_empty() => false,
                Some(_) => {
                    let named = self.support(id, !by.lenient);
                    lost.iter().any(|l| named.binary_search(l).is_ok())
                }
                None => !by.lenient && lost.iter().any(|l| read.binary_search(l).is_ok()),
            };
            let dead = |l: &u32| self.row(id).dead().binary_search(l).is_ok();
            let bound = |l: &u32| read.binary_search(l).is_ok() || dead(l);
            for l in Vec::from_iter(lost.iter().copied().filter(|l| !named && bound(l))) {
                self.blanks.short.insert((id, l));
            }
            (!named).then(|| self.node_at(id, kept, if by.loose { 0 } else { by.to + under }, &all))
        } else {
            let new = self.over_kids(t, |m, c, more| m.move_under(c, under + more, by, done));
            new.map(|new| self.reduced(new))
        };
        if new.is_some() || by.stamp == 0 || !terms.hole(t) {
            done.put(key, new.map_or(u64::MAX, |it| it.0.into()));
        }
        new
    }

    /// A text that is put in its place may name that level: a written term may name a let, and what a let computes away.
    fn is_given_at(&self, id: BlankId, level: u32) -> bool {
        self.row(id).guard || self.may_read(id, level)
    }

    pub(crate) fn may_read(&self, id: BlankId, level: u32) -> bool {
        !matches!(
            self.entry_at(self.row(id).cx, level),
            Entry::Let | Entry::Dead
        )
    }

    // Nodes.

    pub fn place(&self, node: Tm) -> Place<'h> {
        let (Node::Blank(id), (prefix, skip, rest)) = (self.node(node), self.terms.placing(node))
        else {
            unreachable!("this term is no blank")
        };
        let home = self.row(id).cx.depth;
        Place {
            terms: self.terms,
            shared: prefix.min(home),
            depth: prefix + skip,
            home,
            rest: if home > prefix { rest } else { &[] },
        }
    }

    /// The node at this depth that shares so many levels, and then gives a term for one level or nothing for some. It shares
    /// more as far as a term IS the variable of its level.
    pub(crate) fn node_at(
        &mut self,
        id: BlankId,
        shared: u32,
        depth: u32,
        at: &[(u32, Option<Tm>)],
    ) -> Tm {
        let var = |x: Option<Tm>| self.terms.var(x?);
        let itself =
            |&(it, l): &(&(u32, Option<Tm>), u32)| l < depth && var(it.1) == Some(depth - 1 - l);
        let more = at.iter().zip(shared..).take_while(itself).count();
        let (shared, mut rest, mut none) = (shared + more as u32, Vec::new(), 0);
        for &(count, x) in at[more..].iter().chain([&(0, Some(Tm(0)))]) {
            let Some(x) = x else {
                none += count;
                continue;
            };
            rest.extend((none > 0).then(|| self.out().mk(Node::Nothing(none))));
            rest.extend((count > 0).then_some(x));
            none = 0;
        }
        self.out().blank(id, shared, depth - shared, &rest)
    }

    /// Its node in a context that was made from its own.
    pub fn blank_node(&mut self, id: BlankId, cx: Cx) -> Tm {
        assert!(
            self.is_made_from(cx, self.row(id).cx),
            "a context that does not extend the blank's"
        );
        self.blank_node_under(id, cx, 0)
    }

    /// The same in one that is like such a context, under so many more variables.
    pub fn blank_node_under(&mut self, id: BlankId, cx: Cx, under: u32) -> Tm {
        let home = self.row(id).cx;
        assert!(
            self.extends(cx, home),
            "a context that does not extend the blank's"
        );
        self.out()
            .blank(id, home.depth, cx.depth + under - home.depth, &[])
    }

    /// Its node with all written out, for each level of its context.
    pub fn blank_at(&mut self, id: BlankId, at: &[Option<Tm>]) -> Tm {
        assert!(at.len() == self.row(id).cx.depth as usize);
        self.node_at(id, 0, 0, &Vec::from_iter(at.iter().map(|&x| (1, x))))
    }

    /// A node that is a number for another task, and no blank of this one.
    pub fn numbered(&mut self, n: u32) -> Tm {
        self.out().blank(BlankId(n), 0, 0, &[])
    }

    /// What a node gives for a level, as a term of its place.
    pub fn entry_of(&mut self, node: Tm, level: u32) -> Option<Tm> {
        let place = self.place(node);
        match place.gives(level) {
            Given::Shared => Some(self.out().var(place.depth - 1 - level)),
            Given::Term(x) => Some(x),
            Given::Nothing => None,
        }
    }

    /// The same node with what it shares written out, but for what is dead.
    pub(crate) fn written_out(&mut self, node: Tm) -> Tm {
        let (Node::Blank(id), (1.., ..)) = (self.node(node), self.terms.placing(node)) else {
            return node;
        };
        let place = self.place(node);
        let entry = |l| {
            (
                1,
                self.is_given_at(id, l)
                    .then(|| self.out().var(place.depth - 1 - l)),
            )
        };
        let mut all = Vec::from_iter((0..place.shared).map(entry));
        all.extend(place.runs().map(|it| (it.1, it.2)));
        self.node_at(id, 0, 0, &all)
    }

    /// Of a node that shares nothing, at this depth, with `f` of each term.
    pub(crate) fn sharing(&mut self, node: Tm, depth: u32, f: impl Fn(&mut Self, Tm) -> Tm) -> Tm {
        let (Node::Blank(id), place) = (self.node(node), self.place(node)) else {
            unreachable!("this term is no blank")
        };
        let all = Vec::from_iter(place.runs().map(|it| (it.1, it.2.map(|x| f(self, x)))));
        self.node_at(id, 0, depth, &all)
    }

    /// The same node under `by` more variables, past the innermost `under`; `kids` have been moved so.
    pub(crate) fn node_weakened(&mut self, node: Tm, by: u32, under: u32, kids: &[Tm]) -> Tm {
        let (Node::Blank(id), (prefix, skip, _)) = (self.node(node), self.terms.placing(node))
        else {
            unreachable!("this term is no blank")
        };
        let inner = (skip..under.min(skip + prefix))
            .rev()
            .map(|x| self.out().var(x));
        let all = [&Vec::from_iter(inner), kids].concat();
        let kept = prefix - under.saturating_sub(skip).min(prefix);
        self.out().blank(id, kept, skip.max(under) + by, &all)
    }

    /// The environment that a node denotes in a frame.
    pub(crate) fn place_in(&mut self, env: Env, node: Tm) -> Scope {
        let place = self.place(node);
        let mut list = self.root_of(env, place.depth, place.shared);
        for (_, count, x) in place.runs() {
            list = match x {
                None => self.without_values(list, count),
                Some(x) => {
                    let v = self.later(env, x);
                    self.link(list, v, 0)
                }
            };
        }
        Scope { list, lv: env.lv }
    }

    // Texts.

    /// Its context with nothing dead.
    fn home(&self, id: BlankId) -> Cx {
        match self.row(id) {
            row if row.pruned == 0 => row.cx,
            row => self.outer(row.born, row.cx.depth),
        }
    }

    /// The text in the blank's context, which may have lost levels since it was written. None: it names one of them.
    pub fn at_home(&mut self, id: BlankId, it: At) -> Option<Tm> {
        let home = self.row(id).cx;
        let t = if it.cx.depth <= home.depth {
            self.weaken(it, home)
        } else {
            assert!(
                self.is_made_from(it.cx, home),
                "a context that does not extend the blank's"
            );
            let without = |m: &mut Self| {
                let tm = m.without_lets(it.cx, it.tm);
                m.strengthen(At { tm, ..it }, home.depth)
            };
            self.strengthen(it, home.depth).or_else(|| without(self))?
        };
        // (what a let's value computes away is named at the blank's own place alone)
        let named = match self.row(id).dead() {
            [] => Vec::new(),
            _ => {
                let bare = self.without_lets(self.home(id), t);
                self.levels_named(bare, home.depth, false)
            }
        };
        let dead = |l| self.row(id).dead().binary_search(l).is_ok();
        (!named.iter().any(dead)).then_some(t)
    }

    /// From now on that is how its solution is written.
    pub(crate) fn give_text(&mut self, id: BlankId, it: At) -> Tm {
        let written = self.at_home(id, it);
        let written = written.expect("a solution names a variable that its blank may not read");
        let row = self.row_mut(id);
        (row.texts.bare, row.texts.written, row.cost) = (Bare::default(), written, (0, 0));
        row.texts.finished = Tm(0);
        (row.texts.stale, row.texts.held) = (Tm(0), false);
        written
    }

    /// Solves it by a text.
    pub fn solve_by(&mut self, id: BlankId, it: At) {
        let (tm, cx) = (self.at_home(id, it), self.row(id).cx);
        let tm = tm.expect("a solution names a variable that its blank may not read");
        let value = self.later_in(cx.env, tm);
        self.solve(id, value, Some(At { tm, cx }));
    }

    /// Its solution, written otherwise.
    pub fn respell(&mut self, id: BlankId, it: At) {
        self.give_text(id, it);
        self.blanks.supports.clear();
        self.reading.within.clear();
        self.reading.anywhere.clear();
    }

    /// A spelling has been taken back: all that may have taken it in is written anew.
    pub fn forget_spellings(&mut self) {
        for id in (0..self.blanks_made()[0]).map(BlankId) {
            let row = self.row_mut(id);
            (row.texts.bare, row.texts.ty) = Default::default();
            (row.texts.finished, row.cost) = (Tm(0), (0, 0));
        }
        self.blanks.supports.clear();
        self.reading.forget_texts();
    }

    /// Its type, written otherwise.
    pub fn retype(&mut self, id: BlankId, it: At) {
        assert!(!self.is_frozen(id));
        let (ty, env) = (self.at_home(id, it), self.row(id).cx.env);
        let value = self.eval_in(
            env,
            ty.expect("a type names a variable that its blank may not read"),
        );
        let row = self.row_mut(id);
        (row.ty, row.texts.ty) = (value, Bare::default());
        self.hands_on_its_age(id, value);
        let own = self.blank(id, env);
        self.set_cell(own, value);
    }

    /// `names_open` of its solution, and of its text: what fills a guard may name more than its value holds, and so may what names it.
    pub(crate) fn solution_names_open(&mut self, it: Option<(BlankId, u32)>, id: BlankId) -> bool {
        let (row, at) = (self.row(id), self.home(id).env);
        let (v, t) = (
            row.solved(),
            Some(row.texts.written).filter(|&t| t != Tm(0) && (row.guard || self.terms.hole(t))),
        );
        self.names_open(it, v)
            || self.names_open(it, self.row(id).entry)
            || t.is_some_and(|t| {
                let mut named = match self.terms.rooted(t) {
                    true => self.written(t, false),
                    false => self.free(t, false),
                };
                self.text_names_open(it, t)
                    || named.any(|x| self.names_open(it, self.at_index(at, x)))
            })
    }

    /// It was solved by another blank.
    pub(crate) fn is_an_alias(&self, id: BlankId) -> bool {
        let given = self.row(id).texts.written;
        given != Tm(0) && matches!(self.node(given), Node::Blank(_))
    }

    /// The text of its solution, in which other solved blanks may stand.
    pub(crate) fn bare(&mut self, id: BlankId) -> Bare {
        self.freshen(id);
        let row = self.row(id);
        if row.texts.bare.0 == Tm(0) {
            let (cx, v, ty, given) = (row.cx, row.solved(), row.ty, row.texts.written);
            struct Busy<'a, 'h>(&'a mut Machine<'h>, BlankId);
            impl Drop for Busy<'_, '_> {
                fn drop(&mut self) {
                    self.0.row_mut(self.1).busy = false;
                }
            }
            self.row_mut(id).busy = true;
            let Busy(m, _) = &mut Busy(self, id);
            let but = std::mem::replace(&mut m.reading.but, v);
            let older = m.reading.lasts;
            m.reading.lasts |= m.is_frozen(id);
            let since = m.meter.steps();
            let t = match given {
                Tm(0) => {
                    let (stale, home) = (m.row(id).texts.stale, m.home(id));
                    let t = match stale {
                        Tm(0) => m.folded_reading(&Ren::bare(cx), v, ty),
                        _ => m.read_afresh(home, stale, ty),
                    };
                    m.as_found(cx, t, ty)
                }
                _ => m.without_lets(m.home(id), given),
            };
            m.was_written(id, since);
            (m.row_mut(id).texts.bare, m.reading.but) = (Bare(t), but);
            m.reading.lasts = older;
            m.hold(Held::Read(m.home(id), t, [v, ty]));
        }
        self.row(id).texts.bare
    }

    #[cold]
    pub(crate) fn mark_taken_apart(&mut self, on: Val) {
        let head = self.stuck_head(on);
        if self.kind(head) == Kind::Blank {
            let id = BlankId(self.aux(head));
            self.row_mut(id).taken_apart = true;
        }
    }

    /// The head of the applications is the node of a solved blank.
    pub(crate) fn is_solved(&self, t: Tm) -> bool {
        matches!(self.node(self.terms.head_of(t)), Node::Blank(id) if self.solution(id).is_some())
    }

    /// A text that takes a blank apart which has been solved since names more than its value does: it is read again.
    fn freshen(&mut self, id: BlankId) {
        let (row, now) = (self.row(id), self.blanks.taken);
        if row.texts.seen == now || row.guard || row.busy {
            return;
        }
        let mut work = vec![row.texts.bare.0, row.texts.written, row.texts.finished];
        work.retain(|&t| t != Tm(0));
        let (mut seen, mut stale) = (Set::default(), false);
        while let Some(t) = work.pop().filter(|_| !stale) {
            if self.terms.hole(t) && seen.insert(t) {
                self.meter.walk(1);
                work.extend(self.terms.children(t));
                stale = match self.node(t) {
                    Node::Proj(on, _) | Node::ExtApp(on, _) | Node::OutS(on) => self.is_solved(on),
                    Node::App(f, args) => (self.terms.cases(f))
                        .is_some_and(|it| args.get(it.1).is_some_and(|&on| self.is_solved(on))),
                    Node::Moved(inner, _) => {
                        work.push(inner);
                        false
                    }
                    _ => false,
                };
            }
        }
        let texts = &mut self.row_mut(id).texts;
        texts.seen = now;
        if stale {
            let old = if texts.bare.0 == Tm(0) {
                texts.written
            } else {
                texts.bare.0
            };
            (texts.bare, texts.written, texts.stale) = (Bare::default(), Tm(0), old);
            texts.finished = Tm(0);
            self.blanks.supports.clear();
        }
    }

    pub(crate) fn bare_type(&mut self, id: BlankId) -> Bare {
        let row = self.row(id);
        if row.texts.ty.0 == Tm(0) {
            let (cx, ty, older) = (row.cx, row.ty, self.reading.lasts);
            self.reading.lasts |= self.is_frozen(id);
            let t = self.folded_reading(&Ren::bare(cx), ty, Val::NONE);
            (self.row_mut(id).texts.ty, self.reading.lasts) = (Bare(t), older);
        }
        self.row(id).texts.ty
    }

    /// Whether the text of its solution names that level.
    pub(crate) fn may_name(&mut self, id: BlankId) -> impl Fn(u32) -> bool + use<> {
        let (t, home) = (self.bare(id).0, self.row(id).cx.depth);
        let named = self.variables_in(t);
        move |level| named.has((home - 1 - level) as usize)
    }

    /// Its value at a place of the blank; none if that is open, and was moved past what the text names.
    pub(crate) fn at_place(&mut self, id: BlankId, t: Bare, at: Scope) -> Val {
        let (home, list) = (
            self.row(id).cx.depth,
            self.cut(at.list, self.row(id).cx.depth),
        );
        let at = Scope { list, ..at };
        if self.has_dead(list) {
            let named = self.levels_named(t.0, home, false);
            if named.iter().any(|&l| self.at_level(at, l) == Val::DEAD) {
                let open = self.solution(id).is_none();
                assert!(
                    open,
                    "a solution names a variable that its place does not give"
                );
                return Val::NONE;
            }
        }
        self.eval_in(at, t.0)
    }

    /// The value that a text of the blank's context has where the blank's value `v` stands.
    pub fn value_in_place_of(&mut self, v: Val, it: At) -> Val {
        let (id, at) = (BlankId(self.aux(v)), self.place_of(v));
        let t =
            (self.at_home(id, it)).expect("a text names a variable that its blank may not read");
        let t = Bare(self.without_lets(self.home(id), t));
        (self.at_place(id, t, at).some())
            .expect("a solution names a variable that its place does not give")
    }

    /// The text of its solution that names no let.
    pub fn own_term(&mut self, id: BlankId) -> At {
        let (tm, cx) = (self.bare(id).0, self.home(id));
        At { tm, cx }
    }

    /// Its solution as it is written at its own place, with all put in.
    pub fn finished_term(&mut self, id: BlankId) -> At {
        self.freshen(id);
        let t = match [self.row(id).texts.finished, self.row(id).texts.written] {
            [Tm(0), Tm(0)] => self.bare(id).0,
            [Tm(0), t] | [t, _] => t,
        };
        let cx = self.home(id);
        let tm = self.zonk(cx, t);
        let row = self.row(id);
        if !row.texts.held
            && !self.terms.hole(tm)
            && !self.terms.children(tm).is_empty() | (self.terms.loose(tm) > 0)
        {
            self.hold(Held::Read(cx, tm, [row.solved(), row.ty]));
            self.row_mut(id).texts.held = true;
        }
        self.row_mut(id).texts.finished = tm;
        At { tm, cx }
    }

    /// A text of the blank's context, put where this node of the blank stands.
    pub fn in_place_of(&mut self, node: Tm, it: At) -> Tm {
        (self.put_in_place(node, it))
            .expect("a solution names a variable that its place does not give")
    }

    fn put_in_place(&mut self, node: Tm, it: At) -> Option<Tm> {
        let (Node::Blank(id), place) = (self.node(node), self.place(node)) else {
            unreachable!("this term is no blank")
        };
        let t =
            (self.at_home(id, it)).expect("a text names a variable that its blank may not read");
        if place.is_home() {
            return Some(self.shift(t, place.depth.saturating_sub(place.home)));
        }
        let given = Vec::from_iter(place.terms());
        let entry =
            |_: &mut Self, l| Some(given[given.binary_search_by_key(&l, |it| it.0).ok()?].1);
        let put = |m: &mut Self, t, lenient| match place.shared {
            0 => m.moved_so(t, [place.home, 0, 0], &entry, [true, lenient], None),
            shared => {
                let depths = [place.home, place.depth, shared];
                m.moved_so(t, depths, &entry, [false, lenient], None)
            }
        };
        // (an open blank in it loses an entry only if that has no text without the lets either)
        put(self, t, false).or_else(|| {
            // (a let may have the blank's own solution for its value)
            let but = std::mem::replace(&mut self.reading.but, self.blanks.value_of(id));
            let mut t = self.without_lets(self.home(id), t);
            self.reading.but = but;
            // (a reading that was kept may have written that value by the blank)
            if matches!(self.node(t), Node::Blank(it) if it == id) && self.solution(id).is_some() {
                t = self.bare(id).0;
            }
            put(self, t, true)
        })
    }

    /// A term of `r`'s own context, under so many more variables, with all put in that has been solved. No value is read for
    /// it, so that all that was written stays. `head`: it is eliminated.
    pub(crate) fn fill_in(&mut self, r: &Ren, t: Tm, under: u32, head: bool) -> Tm {
        let (terms, cx, folds) = (self.terms, r.home, self.reading.folds);
        if !terms.hole(t) {
            return t;
        }
        let tried = self.reading.tried;
        if let Node::Blank(id) = self.node(t) {
            self.given_up_met = self.given_up_met.or(self.is_given_up(id).then_some(id));
            let young = self.frozen_below()[0] > 0 && !self.is_frozen(id);
            self.reading.tried += u32::from(young || self.is_given_up(id));
        }
        let way = u64::from(under) << 32 | u64::from(self.count(r.lets)) << 2;
        let way = way | u64::from(folds) << 1 | u64::from(head);
        let way = way | u64::from(self.reading.names_stay) << 63;
        let lets = self.reading.over.last().filter(|_| under > 0);
        let key = [t.0.into(), cx.env.list.0, way, lets.map_or(0, |it| it.1)];
        let kept = terms.weight(t) > 8 || terms.tag(t) == crate::term::tag::BLANK;
        if kept && let Some(known) = self.finished(key) {
            return known;
        }
        self.deeper();
        let heads = matches!(
            self.node(t),
            Node::App(..) | Node::Proj(..) | Node::ExtApp(..) | Node::OutS(_)
        );
        let eliminated = match self.node(t) {
            Node::Let(..) if head => Some(2),
            Node::Both(..) if head => Some(0),
            _ => heads.then_some(0),
        };
        let inside = |m: &mut Self| {
            let each = |(k, (c, more))| {
                let (mark, is_let) = (m.reading.over.len(), matches!(m.node(t), Node::Let(..)));
                for _ in 0..more {
                    let name = m
                        .reading
                        .over
                        .last()
                        .filter(|_| under > 0 || m.reading.over.len() > mark);
                    let name = name
                        .map_or(1, |it| it.1)
                        .wrapping_mul(0x9E37_79B9_7F4A_7C15);
                    m.reading
                        .over
                        .push((is_let, name.rotate_left(7) ^ u64::from(is_let)));
                }
                let new = m.fill_in(r, c, under + more, Some(k) == eliminated);
                m.reading.over.truncate(mark);
                new
            };
            let kids = Vec::from_iter(terms.kids(t).enumerate().map(each));
            m.out().remake(t, &kids)
        };
        let new = match self.node(t) {
            Node::Type(l) => {
                let l = self.solved_level(l);
                self.out().mk(Node::Type(l))
            }
            _ if let Some(ls) = terms.levels_at(t) => {
                let ls = self.solved_levels(ls);
                self.at_levels(t, ls)
            }
            Node::Moved(inner, []) => self.fill_in(&Ren::own(Cx::empty(cx.env.lv)), inner, 0, head),
            Node::Moved(inner, with) => {
                let t = self.instantiate(inner, with);
                self.fill_in(r, t, under, head)
            }
            // (of a record, the field alone)
            Node::Proj(on, _)
                if let Node::Blank(id) = self.node(on)
                    && self.solution(id).is_some()
                    && !self.row(id).guard
                    && let whole = self.own_term(id)
                    && let Node::Rec(..) = self.node(whole.tm) =>
            {
                let whole = self.in_place_of(on, whole);
                let field = self.out().remake(t, &[whole]);
                let field = self.reduced(field);
                self.fill_in(r, field, under, head)
            }
            Node::Blank(id) => {
                let (place, row) = (self.place(t), self.row(id));
                let (both, front) = ([row.head, row.solved()], place.shared.min(cx.depth));
                let folds = folds || row.a_name && self.reading.names_stay;
                let front = self.outer(row.cx, front);
                let fits = self.extends(cx, front);
                assert!(fits, "a blank's node in another context");
                let solved = self.solution(id).is_some();
                let own = self.cut(cx.env.list, place.home) == self.home(id).env.list;
                let own = own && solved && place.is_home() && place.home > 0;
                let is_let = |v| own.then(|| self.as_variable(r, v))?;
                if let Some(level) = both.into_iter().find_map(is_let) {
                    return self.out().var(cx.depth + under - 1 - level);
                }
                let each = |(l, count, x): (u32, u32, Option<Tm>)| {
                    let x = x.map(|x| self.fill_in(r, x, under, false));
                    // (for a let the place gives a let)
                    let there = |x| (cx.depth + under).checked_sub(1 + self.terms.var(x)?);
                    let gives = |&x: &Tm| there(x).is_some_and(|l| self.is_let_at(cx, under, l));
                    match self.entry_at(self.row(id).cx, l) {
                        Entry::Let => (count, x.filter(gives)),
                        _ => (count, x),
                    }
                };
                let all = Vec::from_iter(place.runs().map(each));
                // (of another binder's lets it shares those that have the value and the type of its own)
                let kept = match self.is_made_from(cx, front) {
                    true => place.shared,
                    false => self.count(self.common(cx.born, front.born)),
                };
                let said = |m: &Self, cx: Cx, l| [m.at_level(cx.env, l), m.type_at(cx, l)];
                let given = |l| {
                    let other = l < front.depth && self.entry_at(front, l) == Entry::Let;
                    let other = other && said(self, cx, l) != said(self, front, l);
                    (1, (!other).then(|| self.out().var(place.depth - 1 - l)))
                };
                let all = [Vec::from_iter((kept..place.shared).map(given)), all].concat();
                let node = self.node_at(id, kept, place.depth, &all);
                match solved && !folds {
                    true => {
                        let new = self.solution_for(id, node, (cx, under), head);
                        // (where a let is not given, a blank may stand for its value)
                        self.fill_in(r, new, under, false)
                    }
                    false => node,
                }
            }
            _ if heads => {
                let new = inside(self);
                self.reduced(new)
            }
            _ => inside(self),
        };
        if kept {
            self.keep_finished(key, new, self.reading.tried != tried);
        }
        new
    }

    /// Of a term that is being filled in: the variable of this level is a let's.
    fn is_let_at(&self, cx: Cx, under: u32, level: u32) -> bool {
        match level.checked_sub(cx.depth) {
            None => self.entry_at(cx, level) == Entry::Let,
            Some(k) => self.reading.over[self.reading.over.len() - (under - k) as usize].0,
        }
    }

    /// A solution where its node stands. Where it is eliminated it gets its type, unless it was found and computes there.
    fn solution_for(&mut self, id: BlankId, node: Tm, (cx, under): (Cx, u32), head: bool) -> Tm {
        let (mut text, shared) = (self.finished_term(id), self.place(node).shared);
        if text.cx.lets != Val::NONE {
            let named = match self.terms.rooted(text.tm) {
                true => self.written(text.tm, false),
                false => self.free(text.tm, false),
            };
            let mut lets = (named.map(|x| text.cx.depth - 1 - x))
                .filter(|&l| l < shared && self.entry_at(text.cx, l) == Entry::Let);
            // (written text names the binder, whatever a face has made of its value)
            let binder = |l| self.cut(cx.born, l + 1) == self.cut(text.cx.born, l + 1);
            let value = |l| self.at_level(cx.env, l) == self.at_level(text.cx.env, l);
            let same = |l| l >= cx.depth || value(l) || self.row(id).guard && binder(l);
            if !lets.all(|l| self.is_let_at(cx, under, l) && same(l)) {
                text = self.own_term(id);
            }
        }
        let new = self.in_place_of(node, text);
        let computes = |m: &Self| {
            let forms = matches!(
                m.node(new),
                Node::Lam(..) | Node::Rec(..) | Node::ExtLam(_) | Node::InS(_)
            );
            forms && !m.row(id).guard
        };
        if !head || self.infers(new) || computes(self) {
            return new;
        }
        let (ty, cx) = (self.bare_type(id).0, self.home(id));
        let tm = self.zonk(cx, ty);
        let ty = self.put_in_place(node, At { tm, cx });
        // (where that cannot be had, this is a copy in what was found for another blank, and computes)
        assert!(ty.is_some() || !self.place(node).is_home());
        ty.map_or(new, |ty| self.out().mk(Node::The(ty, new)))
    }
}
