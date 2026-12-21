// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The heads that a type shows, by which a look-up tells a candidate from its goal before a blank is made (s4 §4.11a).

use crate::El;
use crate::drive::emptied;
use antt_tree::Item;
use antt_tree::ids::Sort;
use antt_tree::rows::Kernel;
use antt_values::data::spine;
use antt_values::hash::{Map, Set};
use antt_values::kept::{KEYS, of_item};
use antt_values::{DefId, Held, Kind, Lenv, Levels, Node, Tm, Val, View, narrow};

/// What a value is headed by.
#[derive(Clone, Copy, PartialEq)]
pub enum Key {
    Any,
    Data(u32, u32),
    Record(u32),
    Former(u8, u32),
    /// a definition that does not unfold, a variable, another stuck value
    Def(u32),
    Var(u32),
    Stuck,
}

/// So many parts of a value are looked at, so far down, with so much work for one candidate.
const PARTS: usize = 4;
const DOWN: u32 = 3;
const WORK: u64 = 1 << 14;
const SIZE: u64 = 255;
/// From this level on lie a candidate's own variables, which stand for anything.
pub const OWN: u32 = 1 << 22;

impl Key {
    /// Equal keys have equal words, and `Any` has 0; the lowest byte is free.
    pub fn word(self) -> u64 {
        let (tag, a, b) = match self {
            Key::Any => (0, 0, 0),
            Key::Data(d, sort) => (1, d, sort),
            Key::Record(r) => (2, r, 0),
            Key::Former(k, n) => (3, n, k.into()),
            Key::Def(d) => (5, d, 0),
            Key::Var(x) => (6, x, 0),
            Key::Stuck => (7, 0, 0),
        };
        u64::from(a) << 32 | u64::from(b % (1 << 20)) << 12 | tag << 8
    }
}

#[derive(Default)]
pub struct State {
    /// of candidates, each value before its parts: its key, and how many rows it takes with them
    rows: Vec<u64>,
    of_items: Map<(Item, Held), u32>,
    of_types: Map<Val, u32>,
    /// of goals, as far as they have been looked into
    seen: Vec<Seen>,
}

impl State {
    pub fn again(mut self) -> State {
        self.rows.clear();
        self.seen.clear();
        State {
            of_items: emptied(self.of_items),
            of_types: emptied(self.of_types),
            ..self
        }
    }
}

struct Seen {
    key: u64,
    form: Val,
    depth: u32,
    /// their places in the list; 0: not looked at
    parts: [u32; PARTS],
}

impl El<'_, '_> {
    #[expect(
        clippy::disallowed_methods,
        reason = "bindings are in the key of the session"
    )]
    pub fn key_of_value(&mut self, v: Val) -> Key {
        let v = self.m.force(v);
        match self.m.view(v) {
            View::Data(d, sort, ..) => Key::Data(d.0, sort),
            View::Record(r, ..) => Key::Record(r.0),
            View::Pi(..) => Key::Former(0, 0),
            View::RecTy(labels, _) => Key::Former(1, labels.0),
            View::Type(_) => Key::Former(2, 0),
            View::Ext(n, ..) => Key::Former(3, n),
            View::Function if self.m.kind(v) == Kind::DataPart => Key::Data(
                self.m.aux(v),
                self.m.part(v, 1).as_nat().expect("a sort") as u32,
            ),
            View::Function if self.m.kind(v) == Kind::RecordPart => Key::Record(self.m.aux(v)),
            _ if !v.stuck() || v.meta() && self.m.blocker(v).is_some() => Key::Any,
            View::Rigid(d, ..) if self.m.is_op(d) => Key::Any,
            View::Rigid(d, ..) => Key::Def(d.0),
            View::Var(x) => Key::Var(x),
            View::App(f, _) if let View::Var(x) = self.m.view(f) => Key::Var(x),
            _ => Key::Stuck,
        }
    }

    /// With the head form. What is no type shows no head.
    pub fn key_at(&mut self, v: Val, is_type: bool) -> (Key, Val) {
        // (a cell keeps the folded form if it is opened first)
        let v = self.m.open(v);
        if !is_type && v.waits() {
            let ty = self.m.type_of(v);
            let ty = self.m.force(ty);
            if let View::Data(..) = self.m.view(ty) {
                return (Key::Any, v);
            }
        }
        let v = self.m.force(v);
        match self.key_of_value(v) {
            Key::Var(OWN..) => (Key::Any, v),
            key @ (Key::Def(_) | Key::Var(_) | Key::Stuck) if !is_type => {
                let ty = self.m.type_of(v);
                let a_type = self.m.force(ty).as_universe().is_some();
                (if a_type { key } else { Key::Any }, v)
            }
            key => (key, v),
        }
    }

    /// Part `k` of a head form, on which two equal ones agree: whether it is a type, and the first free level there.
    fn part_shown(&mut self, depth: u32, form: Val, k: usize) -> Option<(Val, bool, u32)> {
        let m = &mut *self.m;
        Some(match m.view(form) {
            View::Data(.., parts) | View::Record(.., parts) => {
                ((k < parts.len()).then(|| parts.get(k))?, false, depth)
            }
            View::RecTy(_, &[first, ..]) if k == 0 => {
                (m.eval_in(m.scope_of(form), first), true, depth)
            }
            View::RecTy(_, &[first, second, ..]) if k == 1 => {
                let at = m.scope_of(form);
                let first = m.eval_in(at, first);
                let x = m.variable(depth, first).1;
                (m.eval_with(at, &[x], second), true, depth + 1)
            }
            View::Ext(n, ..) if k == 0 => {
                let dims = self.m.new_dims(depth, form);
                (self.m.family(form, dims), true, depth + n)
            }
            _ => return None,
        })
    }

    fn lay_rows(&mut self, depth: u32, v: Val, is_type: bool, down: u32) {
        self.m.meter.probe();
        let (at, (key, form)) = (self.keys.rows.len(), self.key_at(v, is_type));
        let key = if key == Key::Stuck { Key::Any } else { key };
        self.keys.rows.push(key.word());
        let mut end = at + 1;
        for k in 0..if key == Key::Any || down == 0 {
            0
        } else {
            PARTS
        } {
            let Some((part, is_type, depth)) = self.part_shown(depth, form, k) else {
                break;
            };
            let from = self.keys.rows.len();
            self.lay_rows(depth, part, is_type, down - 1);
            if self.keys.rows[from] > SIZE {
                end = self.keys.rows.len();
            }
        }
        self.keys.rows.truncate(end);
        self.keys.rows[at] |= (end - at) as u64;
    }

    /// The same with nothing run. False: the text does not show all heads.
    fn lay_rows_of_a_text(&mut self, t: Tm, down: u32) -> bool {
        self.m.meter.probe();
        let (at, (head, args)) = (self.keys.rows.len(), spine(self.m.terms, t));
        let (key, params, indices) = match self.m.node(head) {
            Node::Data(d, sort, _) => {
                let it = self.m.data(d);
                let indices = it.sorts[sort as usize].indices.len();
                (Key::Data(d.0, sort), &it.params[..], indices)
            }
            Node::Record(r, _) => (Key::Record(r.0), &self.m.record(r).params[..], 0),
            Node::Type(_) => (Key::Former(2, 0), &[][..], 0),
            Node::Var(_) | Node::Con(..) | Node::Nat(_) => (Key::Any, &[][..], 0),
            Node::Lam(..) | Node::Rec(..) if args.is_empty() => (Key::Any, &[][..], 0),
            _ => return false,
        };
        self.keys.rows.push(key.word());
        let mut end = at + 1;
        let shown = if key == Key::Any || down == 0 || args.len() < params.len() + indices {
            0
        } else {
            PARTS
        };
        for (k, &part) in args.iter().enumerate().take(shown) {
            let from = self.keys.rows.len();
            let of = params
                .get(k)
                .map(|&ty| self.m.node(self.m.terms.head_of(ty)));
            if let Some(Node::Record(..) | Node::Data(..)) = of {
                self.keys.rows.push(1);
            } else if !self.lay_rows_of_a_text(part, down - 1) {
                return false;
            }
            if self.keys.rows[from] > SIZE {
                end = self.keys.rows.len();
            }
        }
        self.keys.rows.truncate(end);
        self.keys.rows[at] |= (end - at) as u64;
        true
    }

    /// What a candidate of this type gives at variables of its own, and the first free level. None: it binds a dimension or a face,
    /// and is not to be read behind those (`cube`).
    fn end_of(&mut self, mut ty: Val, cube: bool) -> Option<(Val, u32)> {
        let mut depth = OWN;
        loop {
            ty = self.m.force(ty);
            ty = match self.m.view(ty) {
                View::Pi(..) if cube && let Some(phi) = self.partial(ty) => {
                    let [s] = self.branches(phi)[..] else {
                        return None;
                    };
                    let there = self.m.subst(ty, s);
                    let there = self.m.open(there);
                    self.m.pi_cod(there, Val::STAR)
                }
                View::Pi(dom, _) if cube || self.is_a_term(dom) => {
                    let dom = self.m.pi_dom(ty);
                    let x = self.m.variable(depth, dom).1;
                    depth += 1;
                    self.m.pi_cod(ty, x)
                }
                View::Pi(..) => return None,
                View::Sub(base, ..) => base,
                _ => return Some((ty, depth)),
            };
        }
    }

    /// What a function of this type gives is stuck on one of its arguments.
    pub fn ends_in_an_argument(&mut self, ty: Val) -> bool {
        let mut work = Vec::from_iter(self.end_of(ty, false).map(|it| it.0));
        while let Some(v) = work.pop() {
            let v = self.m.force(v);
            let v = self.m.stuck_head(v);
            match self.m.kind_of(v) {
                Some(Kind::Var) if self.m.aux(v) >= OWN => return true,
                Some(Kind::StuckTCoe | Kind::StuckCoe) => {
                    let start = self.m.app(self.m.part(v, 2), self.m.part(v, 0));
                    work.extend([start, self.m.part(v, 3)]);
                }
                _ => {}
            }
        }
        false
    }

    /// Somewhere, however far in, the goal shows another head than what a candidate of this type gives.
    pub fn refutes(&mut self, depth: u32, goal: Val, ty: Val) -> bool {
        let Some((end, own)) = self.end_of(ty, false) else {
            return false;
        };
        let (mut work, mut seen) = (vec![((end, own), (goal, depth), true)], Set::default());
        while let Some((a, b, is_type)) = work.pop() {
            self.m.deeper();
            let [(own, x), (theirs, y)] = [a, b].map(|(v, _)| self.key_at(v, is_type));
            if matches!(own, Key::Any | Key::Stuck) || theirs == Key::Any || !seen.insert((x, y)) {
                continue;
            }
            if [own, theirs]
                .iter()
                .any(|it| self.may_yet_compute(it.word()))
            {
                continue;
            }
            if own != theirs {
                return true;
            }
            for k in 0.. {
                let (Some(p), Some(q)) = (self.part_shown(a.1, x, k), self.part_shown(b.1, y, k))
                else {
                    break;
                };
                work.push(((p.0, p.2), (q.0, q.2), p.1));
            }
        }
        false
    }

    /// Of what a candidate of this type gives at all its arguments.
    fn rows_of(&mut self, ty: Val, cube: bool) -> u32 {
        let at = self.keys.rows.len();
        let lay = |el: &mut Self| {
            let end = el.end_of(ty, cube);
            end.map(|(end, depth)| el.lay_rows(depth, end, true, DOWN))
                .is_some()
        };
        let laid = antt_values::view::within(self, |el| el.m, WORK, lay);
        if laid != Some(true) {
            self.keys.rows.truncate(at);
            self.keys.rows.push(1);
        }
        narrow(at)
    }

    /// The keys of a marked definition.
    pub fn keys_of_item(&mut self, g: Item, held: Held) -> Option<u32> {
        if let Some(&known) = self.keys.of_items.get(&(g, held)) {
            return Some(known);
        }
        let (Kernel::Def(d) | Kernel::Sealed(d) | Kernel::Field(d)) = self.looks.row(g).kernel
        else {
            return None;
        };
        let d = self.m.def_id(d);
        let (at, mut end) = (self.keys.rows.len(), self.m.type_text(d));
        while let Node::Pi(dom, cod) = self.m.node(end)
            && self.is_a_term(dom)
        {
            end = cod;
        }
        if self.lay_rows_of_a_text(end, DOWN) && !self.shows_nothing(narrow(at)) {
            self.keys.of_items.insert((g, held), at as u32);
            return Some(at as u32);
        }
        self.keys.rows.truncate(at);
        let find = |el: &mut Self, held| {
            let ty = el.m.def_type(d, Lenv::new(Levels::NONE, held));
            let at = antt_tree::looks::blindly(el, |el| &mut el.looks, |el| el.rows_of(ty, true));
            let (at, from) = (at as usize, el.m.of_items.keys.len());
            el.m.of_items.keys.extend(el.keys.rows.drain(at..));
            [from, el.m.of_items.keys.len()].map(|n| n as u64)
        };
        let [from, to] = of_item(self, |el| el.m, (KEYS, d, held), find)?;
        let found = narrow(self.keys.rows.len());
        (self.keys.rows).extend(&self.m.of_items.keys[from as usize..to as usize]);
        self.keys.of_items.insert((g, held), found);
        Some(found)
    }

    /// The first row of the keys of a variable's type.
    pub fn keys_of_type(&mut self, ty: Val) -> u32 {
        if let Some(&known) = self.keys.of_types.get(&ty) {
            return known;
        }
        let found = self.rows_of(ty, false);
        self.keys.of_types.insert(ty, found);
        found
    }

    /// The same of a part of a candidate's type, whatever that costs.
    pub fn all_keys(&mut self, ty: Val) -> Vec<u64> {
        let at = self.keys.rows.len();
        match self.end_of(ty, true) {
            Some((end, depth)) => self.lay_rows(depth, end, true, DOWN),
            None => self.keys.rows.push(1),
        }
        self.keys.rows.split_off(at)
    }

    pub fn lay_these(&mut self, rows: &[u64]) -> u32 {
        self.keys.rows.extend(rows);
        narrow(self.keys.rows.len() - rows.len())
    }

    /// Somewhere the two show other heads.
    pub fn rows_apart(&mut self, a: u32, b: u32) -> bool {
        self.m.meter.probe();
        let [x, y] = [a, b].map(|row| self.keys.rows[row as usize]);
        if x & !SIZE != y & !SIZE || x <= SIZE {
            return x > SIZE && y > SIZE && !self.may_yet_compute(x) && !self.may_yet_compute(y);
        }
        let (mut p, mut q) = (a + 1, b + 1);
        while p < a + (x & SIZE) as u32 && q < b + (y & SIZE) as u32 {
            if self.rows_apart(p, q) {
                return true;
            }
            [p, q] = [p, q].map(|row| row + (self.keys.rows[row as usize] & SIZE) as u32);
        }
        false
    }

    /// 0: any goal may meet it.
    pub fn head_of_row(&mut self, row: u32) -> u64 {
        let head = self.keys.rows[row as usize] & !SIZE;
        if self.may_yet_compute(head) { 0 } else { head }
    }

    /// Of the whole and of its first part.
    pub fn heads(&mut self, row: u32) -> [u64; 2] {
        let parts = self.keys.rows[row as usize] & SIZE > 1;
        let whole = self.head_of_row(row);
        [whole, if parts { self.head_of_row(row + 1) } else { 0 }]
    }

    /// The record or data type that a head names.
    pub fn class_of(&self, head: u64) -> Option<Kernel> {
        let (id, sort) = ((head >> 32) as u32, (head >> 12) as u32 % (1 << 20));
        let data = || self.m.outer_id(id).1;
        match Key::Data(id, sort).word() == head {
            true => Some(Kernel::Sort(Sort { data: data(), sort })),
            false => (Key::Record(id).word() == head).then(|| Kernel::Record(data())),
        }
    }

    /// The same, or the definition.
    pub fn item_of(&self, head: u64) -> Option<Kernel> {
        let d = (head >> 32) as u32;
        let def = || (Key::Def(d).word() == head).then(|| Kernel::Def(self.m.outer_id(d).1));
        self.class_of(head).or_else(def)
    }

    /// Of a goal; 0: any candidate may meet it.
    pub fn head_seen(&mut self, seen: u32) -> u64 {
        let head = self.keys.seen[seen as usize].key;
        if self.may_yet_compute(head) { 0 } else { head }
    }

    /// The end of a candidate's type, to be read like a goal.
    pub fn see_the_end(&mut self, ty: Val) -> Option<u32> {
        let (end, depth) = self.end_of(ty, true)?;
        Some(self.see(depth, end, true))
    }

    /// A goal, whose variables lie below `depth`, or a part of one.
    pub fn see(&mut self, depth: u32, v: Val, is_type: bool) -> u32 {
        let (mut key, form) = self.key_at(v, is_type);
        if key == Key::Stuck && depth >= OWN {
            key = Key::Any;
        }
        let (key, parts) = (key.word(), [0; PARTS]);
        (self.keys.seen).push(Seen {
            key,
            form,
            depth,
            parts,
        });
        self.keys.seen.len() as u32 - 1
    }

    /// The head is a definition whose holes are not filled. It is asked where keys are compared, so that no kept key rests on it.
    fn may_yet_compute(&mut self, word: u64) -> bool {
        let d = (word >> 32) as u32;
        word & !SIZE == Key::Def(d).word() && self.m.lacks_its_body(DefId(d))
    }

    pub fn shows_nothing(&self, row: u32) -> bool {
        self.keys.rows[row as usize] <= SIZE
    }

    /// Somewhere the goal shows another head than the candidate.
    pub fn apart(&mut self, row: u32, seen: u32) -> bool {
        self.m.meter.probe();
        let (own, it) = (self.keys.rows[row as usize], &self.keys.seen[seen as usize]);
        if own & !SIZE != it.key || own <= SIZE {
            let theirs = it.key;
            return own > SIZE
                && theirs != 0
                && !self.may_yet_compute(own)
                && !self.may_yet_compute(theirs);
        }
        let (depth, form, mut next) = (it.depth, it.form, row + 1);
        if self.may_yet_compute(own) {
            return false;
        }
        for k in 0..PARTS {
            if next == row + (own & SIZE) as u32 {
                break;
            }
            let below = self.keys.rows[next as usize];
            if below > SIZE {
                let mut part = self.keys.seen[seen as usize].parts[k];
                if part == 0 {
                    let Some((v, is_type, depth)) = self.part_shown(depth, form, k) else {
                        return false;
                    };
                    part = self.see(depth, v, is_type);
                    self.keys.seen[seen as usize].parts[k] = part;
                }
                if self.apart(next, part) {
                    return true;
                }
            }
            next += (below & SIZE) as u32;
        }
        false
    }
}
