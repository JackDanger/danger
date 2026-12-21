// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Atoms: classes of terms that convert. Terms are compared only if nothing tells them apart at sight.

use super::Call;
use super::kit::K;
use super::read::{Look, Shape};
use super::write::{Ex, Node};
use antt_values::{Cx, DataId, Lenv, Levels, Machine, Map, Reach, Run, Set, Tag, Val, View};
use std::rc::Rc;

/// A term with more nodes than this is long.
const SHORT: u32 = 100;
/// The steps in which to see whether an atom computes to a predecessor.
const A_LOOK: u64 = 2_000;

/// A class of terms that convert, by the order in which the call has met it; or a product of such classes.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Atom(pub u32);

#[derive(Clone)]
pub enum Is {
    Plain,
    /// of `* - / % min max ^`
    Op(K, Val, Val),
    Pred(Val),
    /// of two atoms or more, sorted; no text has written it
    Monomial(Rc<[Atom]>),
}

pub struct Class {
    pub is: Is,
    /// those whose variables are in sight, and all
    writings: Vec<Val>,
    anywhere: Vec<Val>,
    /// of the first: with its calls folded, and in head form
    folded: Val,
    pub head: Val,
    /// of each argument in the head form, a number that equal values share, if one is seen
    prints: Option<Rc<[Option<u64>]>>,
    /// no text has written it, and it is not shown
    pub own: bool,
    /// of one that no text writes as a predecessor: of what it is one
    after: Option<Option<Val>>,
}

/// The classes that have one head under the same frames: all, and those with an argument that shows no print.
#[derive(Default)]
struct Kin {
    all: Vec<Atom>,
    unseen: Vec<Atom>,
}

#[derive(Default)]
pub struct Atoms {
    pub all: Vec<Class>,
    by_value: Map<Val, Atom>,
    /// the class among whose writings a value stands
    written: Map<Val, Atom>,
    /// an operation on numbers that are read is told by these
    by_operands: Map<(u8, Ex, Ex), Atom>,
    families: Map<Val, u64>,
    kin: Map<u64, Kin>,
    by_prints: Map<(u64, Rc<[Option<u64>]>), Vec<Atom>>,
    monomials: Map<Rc<[Atom]>, Atom>,
    /// the depth and the variables of the context in which a number was read last
    home: (u32, Val),
    /// The writings that were met under a binder of the goal's, each with a front of that context in which it stands; and those that are out of sight.
    inner: Vec<(Atom, Val, (u32, Val))>,
    hidden: Set<Val>,
    /// the classes whose writings in sight have changed
    unsettled: Vec<Atom>,
    reach: Reach,
    /// above all variables that atoms name
    depth: u32,
    /// What is read now is of our own writing. Work that was broken off may have left it set.
    pub writes: bool,
}

fn mix(h: u64, x: u64) -> u64 {
    (h.rotate_left(23) ^ x).wrapping_mul(0x9E37_79B9_7F4A_7C15)
}

impl<'h> Call<'_, '_, 'h> {
    pub fn class(&self, it: Atom) -> &Class {
        &self.known.atoms.all[it.0 as usize]
    }

    pub fn class_mut(&mut self, it: Atom) -> &mut Class {
        &mut self.known.atoms.all[it.0 as usize]
    }

    /// The class of a term that is read as an atom.
    pub fn atom(&mut self, cx: Cx, v: Val) -> Atom {
        self.known.atoms.writes = false;
        let e = self.number(cx, v, false);
        match *self.known.exs.node(e) {
            Node::At(it) => Atom(it),
            _ => self.class_of(cx, v, Is::Plain, None),
        }
    }

    /// Its writings, the first met first.
    pub fn writings(&self, it: Atom) -> &[Val] {
        &self.class(it).writings
    }

    /// The writing that proofs and messages show.
    pub fn shown(&mut self, it: Atom) -> Val {
        let class = self.class(it);
        let first = class.writings.first().unwrap_or(&class.anywhere[0]);
        let (first, head) = (*first, class.head);
        match first != head && !self.is_short(first) && self.is_short(head) {
            true => head,
            false => first,
        }
    }

    /// Whether the value has few nodes as it is written, each counted where it stands.
    pub fn is_short(&mut self, v: Val) -> bool {
        let (m, mut todo, mut size) = (&*self.tc.m, vec![v], 0);
        while let Some(v) = todo.pop().filter(|_| size <= SHORT) {
            size += 1;
            if v.tag() > Tag::Lit && v.tag() != Tag::Var {
                if m.is_closure(v) {
                    size += u32::from(m.terms.weight(m.text_in(v)));
                }
                todo.extend(m.parts(v).from(m.has_lenv(v).into()).iter());
            }
        }
        self.toil(u64::from(size) / 8);
        size <= SHORT
    }

    pub fn at(&mut self, cx: Cx, v: Val, is: Is, operands: Option<(K, Ex, Ex)>) -> Ex {
        let it = self.class_of(cx, v, is, operands);
        self.ex(Node::At(it.0))
    }

    fn class_of(&mut self, cx: Cx, v: Val, is: Is, operands: Option<(K, Ex, Ex)>) -> Atom {
        let look = self.top(v);
        let (key, all) = (
            operands.map(|(op, a, b)| (op as u8, a, b)),
            &mut self.known.atoms,
        );
        all.depth = all.depth.max(cx.depth);
        let known = (key.and_then(|it| all.by_operands.get(&it)))
            .or_else(|| all.by_value.get(&look.folded))
            .copied();
        let it = known.unwrap_or_else(|| {
            let [folded, head] = self.compared_as(&look);
            let told = key.is_some() && !matches!(is, Is::Pred(_));
            let known = self.known.atoms.by_value.get(&head).copied();
            let it = known.unwrap_or_else(|| self.among_its_kin(folded, head, told));
            self.known.atoms.by_value.insert(head, it);
            it
        });
        let (is, all) = (self.or_a_power(is, look.head), &mut self.known.atoms);
        all.by_value.insert(look.folded, it);
        let met = all.written.insert(v, it).is_some();
        all.by_operands.extend(key.map(|key| (key, it)));
        if !met && cx.depth > self.tc.cx.depth {
            all.inner.push((it, v, (cx.depth, cx.env.list)));
        }
        let class = &mut all.all[it.0 as usize];
        // (what a text has written is shown before what we have)
        let (first, unseen) = (class.own && !all.writes, class.writings.is_empty());
        for list in [&mut class.writings, &mut class.anywhere] {
            list.retain(|it| !first || *it != v);
            match first {
                true => list.insert(0, v),
                false => list.extend((!met).then_some(v)),
            }
        }
        class.own &= !first;
        if unseen && class.anywhere.len() > 1 {
            all.unsettled.push(it);
            self.settle_all();
        } else if matches!(class.is, Is::Plain) && !matches!(is, Is::Plain) {
            class.is = is;
            if !unseen {
                self.known.forms.forget();
            }
        }
        it
    }

    fn or_a_power(&self, is: Is, head: Val) -> Is {
        match (is, self.tc.m.view(head)) {
            (Is::Plain, View::Rigid(d, _, args))
                if args.len() == 2 && self.kit.operation(d) == Some(K::Pow) =>
            {
                Is::Op(K::Pow, args.get(0), args.get(1))
            }
            (is, _) => is,
        }
    }

    /// Conversion tells variables by their levels, and a proof names what is in sight. So a class goes by its writings in sight.
    pub fn enters(&mut self, cx: Cx) {
        let (m, all) = (&mut *self.tc.m, &mut self.known.atoms);
        let in_sight =
            |m: &Machine, (depth, list)| depth <= cx.depth && m.cut(cx.env.list, depth) == list;
        let here = (cx.depth, cx.env.list);
        if all.home != here && !(all.hidden.is_empty() && in_sight(m, all.home)) {
            // (what may be broken off comes first)
            m.meter.tick(all.inner.len() as u64);
            for (_, v, front) in &mut all.inner {
                if !in_sight(m, *front) {
                    let depth = m.reach(*v, &mut all.reach);
                    *front = (depth, m.cut(front.1, depth));
                }
            }
            for &(it, v, front) in &all.inner {
                let changed = match in_sight(m, front) {
                    true => all.hidden.remove(&v),
                    false => all.hidden.insert(v),
                };
                all.unsettled.extend(changed.then_some(it));
            }
            all.inner.retain(|it| it.2.0 > self.tc.cx.depth);
        }
        all.home = here;
        self.settle_all();
    }

    fn settle_all(&mut self) {
        while let Some(&it) = self.known.atoms.unsettled.last() {
            let all = &mut self.known.atoms;
            let class = &mut all.all[it.0 as usize];
            let seen = class.anywhere.iter().filter(|v| !all.hidden.contains(*v));
            class.writings = seen.copied().collect();
            self.settle(it);
            self.known.atoms.unsettled.pop();
        }
    }

    /// What the class is, by its writings in sight.
    fn settle(&mut self, it: Atom) {
        let looks = Vec::from_iter(self.writings(it).to_vec().into_iter().map(|v| self.top(v)));
        let Some(first) = looks.first() else {
            return;
        };
        let told = looks.iter().find_map(|look| match look.shape {
            Shape::Op(op, a, b) => Some(Is::Op(op, a, b)),
            Shape::Pred(a) => Some(Is::Pred(a)),
            _ => None,
        });
        let is = self.or_a_power(told.unwrap_or(Is::Plain), first.head);
        let [folded, head] = self.compared_as(first);
        let class = self.class_mut(it);
        (class.is, class.folded, class.head, class.after) = (is, folded, head, None);
        self.known.forms.forget();
    }

    /// The value that is compared, and the head form. An operation is compared by its operands.
    fn compared_as(&mut self, look: &Look) -> [Val; 2] {
        match look.shape {
            Shape::Op(..) => [look.head; 2],
            Shape::Pred(_) => [look.folded, self.tc.m.force(look.head)],
            _ => [look.folded, look.head],
        }
    }

    fn new_class(&mut self, is: Is, folded: Val, head: Val) -> Atom {
        let all = &mut self.known.atoms;
        all.all.push(Class {
            is,
            writings: Vec::new(),
            anywhere: Vec::new(),
            folded,
            head,
            prints: None,
            own: true,
            after: None,
        });
        Atom(all.all.len() as u32 - 1)
    }

    /// The class with which the term converts, or a new one. `told`: its operands have told that there is none.
    fn among_its_kin(&mut self, folded: Val, head: Val, told: bool) -> Atom {
        if told || head.tag() == Tag::Var {
            return self.new_class(Is::Plain, folded, head);
        }
        let family = self.family(head);
        let first = self.known.atoms.kin.get(&family).map(|it| it.all[0]);
        let Some(first) = first else {
            let it = self.new_class(Is::Plain, folded, head);
            self.known.atoms.kin.entry(family).or_default().all.push(it);
            return it;
        };
        // (the first of its kin is looked at when there is a second)
        if self.class(first).prints.is_none() {
            let prints = self.prints(self.class(first).head);
            self.filed(family, first, prints);
        }
        let (prints, all) = (self.prints(head), &self.known.atoms);
        let (kin, seen) = (&all.kin[&family], prints.iter().all(Option::is_some));
        let alike = seen.then(|| all.by_prints.get(&(family, prints.clone())));
        let others = if seen { &kin.unseen } else { &kin.all };
        let may_be = |it: &&Atom| {
            let its = all.all[it.0 as usize].prints.as_deref().unwrap_or_default();
            (its.iter().zip(&*prints)).all(|(a, b)| a.is_none() || b.is_none() || a == b)
        };
        let looked = others.len() as u64;
        let alike = alike.flatten().into_iter().flatten();
        let in_sight = |it: &&Atom| !all.all[it.0 as usize].writings.is_empty();
        let likely = alike.chain(others.iter().filter(may_be)).filter(in_sight);
        let likely = Vec::from_iter(likely.copied());
        self.toil(looked / 4);
        let (depth, nat) = (self.known.atoms.depth as usize, self.kit.numbers);
        for it in likely {
            let other = self.class(it).folded;
            if self.tc.m.conv(depth, nat, other, folded) {
                return it;
            }
        }
        let it = self.new_class(Is::Plain, folded, head);
        (self.known.atoms.kin.entry(family).or_default().all).push(it);
        self.filed(family, it, prints);
        it
    }

    fn filed(&mut self, family: u64, it: Atom, prints: Rc<[Option<u64>]>) {
        self.class_mut(it).prints = Some(prints.clone());
        let all = &mut self.known.atoms;
        match prints.iter().all(Option::is_some) {
            true => all.by_prints.entry((family, prints)).or_default().push(it),
            false => all.kin.entry(family).or_default().unseen.push(it),
        }
    }

    /// Of a head form or a call: a mark for its outermost frame or its head, the arguments there, and what the frame stands on.
    fn layer(&mut self, v: Val) -> (u64, Run<'h>, Option<Val>) {
        self.toil(1);
        let (mark, below) = match self.tc.m.view(v) {
            View::App(f, args) => return (0, args, Some(self.tc.m.force(f))),
            View::Rigid(d, _, args) | View::Call(d, _, args) => {
                return (1 << 32 | u64::from(d.0), args, None);
            }
            View::Proj(r, label) => (2 << 32 | u64::from(label.0), Some(r)),
            View::ExtApp(p, _) => (3 << 32, Some(p)),
            View::OutS(x) => (4 << 32, Some(x)),
            View::Elim(_, on, ..) => {
                let (data, sort) = self.tc.eliminator(v);
                // (any two elements of an empty type may be equal)
                let empty = self.tc.m.data(DataId(data)).cons.is_empty();
                let mark = mix(5 << 32 | u64::from(data), sort.into());
                (mark, (!empty).then_some(on))
            }
            View::Var(l) => (6 << 32 | u64::from(l), None),
            _ => (7 << 32, None),
        };
        (mark, Run::EMPTY, below.map(|it| self.tc.m.force(it)))
    }

    /// A number for its head and the kinds of its frames, which terms that convert share.
    fn family(&mut self, v: Val) -> u64 {
        let (mut way, mut next, mut family) = (Vec::new(), Some(v), 0);
        while let Some(v) = next {
            if let Some(&known) = self.known.atoms.families.get(&v) {
                family = known;
                break;
            }
            let (mark, args, below) = self.layer(v);
            way.push((v, mark, args.len()));
            next = below;
        }
        for (v, mark, args) in way.into_iter().rev() {
            // (arguments count one by one, however they are grouped)
            family = if mark == 0 { family } else { mix(family, mark) };
            family = (0..args).fold(family, |h, _| mix(h, 1));
            self.known.atoms.families.insert(v, family);
        }
        family
    }

    /// Of each argument.
    fn prints(&mut self, v: Val) -> Rc<[Option<u64>]> {
        let (mut all, mut next) = (Vec::new(), Some(v));
        while let Some(v) = next {
            let (_, args, below) = self.layer(v);
            self.toil(args.len() as u64);
            all.extend(args.iter().rev().map(|x| self.tc.m.print_of(x)));
            next = below;
        }
        all.into()
    }

    /// The product of these atoms, which are sorted.
    pub fn monomial(&mut self, factors: Vec<Atom>) -> Atom {
        self.toil(1 + factors.len() as u64 / 4);
        if let [it] = factors[..] {
            return it;
        }
        if let Some(&known) = self.known.atoms.monomials.get(&factors[..]) {
            return known;
        }
        let factors = Rc::<[Atom]>::from(factors);
        let it = self.new_class(Is::Monomial(factors.clone()), Val::NONE, Val::NONE);
        self.known.atoms.monomials.insert(factors, it);
        it
    }

    /// The operation at these numbers, as a value.
    pub fn operation(&mut self, cx: Cx, op: K, args: &[Val]) -> Val {
        let (d, lv) = (self.kit.def(op), Lenv::new(Levels::NONE, cx.held()));
        self.tc.m.call_value(d, lv, args)
    }

    /// The number of which the atom computes to the predecessor, though no text writes it so.
    pub fn computes_to_a_predecessor(&mut self, cx: Cx, it: Atom) -> Option<Val> {
        let class = self.class(it);
        if let Some(known) = class.after {
            return known;
        }
        let (head, folded) = (class.head, class.folded);
        let found = match self.tc.m.view(head) {
            View::Elim(_, on, ..) if self.tc.eliminator(head).0 == self.kit.nat.0.0 => {
                let (depth, nat) = (self.known.atoms.depth as usize, self.kit.numbers);
                let less = self.operation(cx, K::Pred, &[on]);
                let same = (self.tc).a_look(A_LOOK, |tc| tc.m.conv(depth, nat, folded, less));
                (same == Some(true)).then_some(on)
            }
            _ => None,
        };
        self.class_mut(it).after = Some(found);
        found
    }
}
