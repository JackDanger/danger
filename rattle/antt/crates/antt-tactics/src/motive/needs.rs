// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which parts of a goal a search can pass by. A value that converts with the term has every variable of the term's normal form, and computing brings in
//! no variable that a value does not name, but for a path's ends and what a subtype prescribes, which come from types. So a part that lacks one of the
//! term's variables, in itself and, where it applies a path or `out_s`, in its types, holds no occurrence.

use super::Search;
use crate::Tc;
use crate::no::Part;
use crate::walk::Ty;
use antt_values::value::{ATOMS, OPEN};
use antt_values::{
    Cx, DIM, Entry, FIELDS, Kind, Map, Name, Node, Ren, Run, Scope, Set, Tag, Tm, Val, View, data,
    tag,
};
use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

/// The steps allowed for finding a term's variables after the first, or a pattern's one variable.
const A_LOOK: u64 = 1_000;
/// The most variables that are sought. Each has a bit of a mask, from the lowest up.
const MOST: usize = 55;
/// The mask's highest bit: a path is applied or `out_s` is used, so that types may bring variables.
const APPLIES: u64 = 1 << 63;
/// The memory that an entry of a table is counted as.
const BYTES: usize = 40;

/// A variable's level and the fields projected from it, the innermost first. With no fields it is the whole variable.
type Path = (u32, Vec<Name>);

/// The variables that an occurrence has to name. With none, nothing is passed by.
#[derive(Default)]
pub(crate) struct Needs {
    needed: Vec<Path>,
    /// the depth of the root
    root: u32,
    /// Only closed parts are passed by: the root has a variable of the cube, so a face may change the term and take variables from it.
    closed_alone: bool,
    /// for the term and its type under a face: whether it still shows a variable
    shows: Map<(Val, Val), bool>,
    /// variables count whole in the look in hand
    whole: bool,
    /// for looks by fields, and by whole variables
    memos: [Memos; 2],
    /// the memo of `applies`
    texts: Map<Tm, bool>,
}

#[derive(Default)]
struct Memos {
    /// places that name all that is needed, whatever their types
    holding: Set<Val>,
    names: Map<Val, u64>,
    by_types: Map<Val, u64>,
}

/// The needs of the last search, kept for the next one with the same term, type, root, solved blanks and options.
#[derive(Default)]
pub(crate) struct Last(Option<((Val, Val, Cx, u32, [bool; 2]), Rc<RefCell<Needs>>)>);

impl Needs {
    pub(crate) fn of(tc: &mut Tc, search: &Search) -> Rc<RefCell<Needs>> {
        let (root, it) = (search.root, (search.target.a, search.target.ty));
        let how = [search.pattern.is_some(), tc.reads_texts];
        let key = (it.0, it.1, root, tc.m.moves(), how);
        if let Some((_, known)) = (tc.ways.needs.0.as_ref()).filter(|it| it.0 == key) {
            return known.clone();
        }
        let new = Rc::new(RefCell::new(match search.pattern {
            // (if any two elements of an empty type convert, they need not name the same variables)
            _ if !tc.m.reads_empty_types => Needs::default(),
            Some(_) => Needs::of_a_pattern(tc, root, it),
            None => Needs::of_a_term(tc, root, it),
        }));
        tc.ways.needs.0 = Some((key, new.clone()));
        new
    }

    /// The first variable is sought with no bound of its own. The others, unless one is enough, as long as the term writes more, within `A_LOOK` steps.
    fn of_a_term(tc: &mut Tc, root: Cx, it: (Val, Val)) -> Needs {
        let closed_alone = tc.m.cube_levels(root).next().is_some();
        let mut scan = Scan::new(root.depth, it, None);
        scan.up_to_the_first(tc);
        if !(closed_alone || scan.todo.is_empty()) {
            tc.to_spare_work(A_LOOK, |tc| {
                let written = writes(tc, root.depth, it.0, MOST);
                scan.go_on(tc, written);
            });
        }
        Needs {
            needed: scan.found,
            root: root.depth,
            closed_alone,
            ..Needs::default()
        }
    }

    /// One variable at most, and none if the root has a variable of the cube.
    fn of_a_pattern(tc: &mut Tc, root: Cx, it: (Val, Val)) -> Needs {
        let mut scan = Scan::new(root.depth, it, Some(root));
        if tc.m.cube_levels(root).next().is_none() {
            tc.to_spare_work(A_LOOK, |tc| {
                scan.go_on(tc, 1);
            });
        }
        Needs {
            needed: scan.found,
            root: root.depth,
            ..Needs::default()
        }
    }

    /// Whether parts may still be passed by under a face, where the term and its type have become `it`.
    pub(crate) fn stand_under(&mut self, tc: &mut Tc, it: (Val, Val)) -> bool {
        // (over a root with no variable of the cube, a face takes no variable from the term)
        if !self.closed_alone || self.needed.is_empty() {
            return true;
        }
        *self.shows.entry(it).or_insert_with(|| {
            let mut scan = Scan::new(self.root, it, None);
            scan.up_to_the_first(tc);
            !scan.found.is_empty()
        })
    }

    /// False only if no occurrence can lie in `v`. If `v` as it stands may hold one, it is computed up to a folded call and looked at again.
    pub(crate) fn may_hold(&mut self, tc: &mut Tc, v: Val, ty: Ty) -> bool {
        self.whole = false;
        self.looks_at(tc, v, ty)
    }

    fn looks_at(&mut self, tc: &mut Tc, v: Val, ty: Ty) -> bool {
        if self.needed.is_empty() || self.memos().holding.contains(&v) {
            return true;
        }
        if !self.holds(tc, v, ty) {
            return false;
        }
        let now = tc.fold(v);
        let named = self.names(tc, now);
        if self.is_all(named) {
            tc.m.holds_beside(BYTES);
            self.memos().holding.insert(v);
        }
        self.holds(tc, now, ty)
    }

    /// The same for a head with its first frames. Fields are not compared: the frames left out may project others.
    pub(crate) fn may_begin(&mut self, tc: &mut Tc, v: Val) -> bool {
        self.whole = self.needed.iter().any(|it| !it.1.is_empty());
        self.looks_at(tc, v, Ty::Unknown)
    }
}

/// Whether a part of a pattern, read at depth `d`, names a variable of the root outside its blanks.
fn writes_a_variable(tc: &mut Tc, root: Cx, v: Val, d: u32) -> bool {
    let Ok(t) = tc.m.read_back(&Ren::own(root), v, d) else {
        return true;
    };
    let (mut todo, mut seen) = (vec![(t, d - root.depth)], Set::default());
    while let Some((t, under)) = todo.pop() {
        match tc.m.node(t) {
            _ if tc.m.terms.loose(t) <= under || !seen.insert((t, under)) => {}
            Node::Var(_) => return true,
            Node::Blank(_) => {}
            _ => todo.extend(tc.m.terms.kids(t).map(|it| (it.0, under + it.1))),
        }
    }
    false
}

/// Of a stuck part of a pattern: it rests on a variable, or is a constant that is applied and no more. A constant's call may give a
/// constructor, record or path at an instance, and what takes that apart may then drop any variable.
fn stays_stuck(tc: &mut Tc, mut v: Val) -> bool {
    let (mut applied, mut met) = (true, 0_u64);
    while tc.m.is_frame(v) {
        met += 1;
        tc.spend(met.is_multiple_of(8).into());
        applied &= tc.m.kind(v) == Kind::App;
        v = tc.m.force(tc.m.part(v, 0));
    }
    match tc.m.view(v) {
        View::Var(_) => true,
        View::Rigid(..) => applied,
        _ => false,
    }
}

/// How many variables of the root the value writes outside its blanks, up to `many`. No call is unfolded.
fn writes(tc: &mut Tc, root: u32, a: Val, many: usize) -> usize {
    let (mut todo, mut seen, mut found) = (vec![a], Set::default(), 0);
    while let Some(v) = todo.pop().filter(|_| found < many) {
        let v = tc.m.peek(v);
        if v.flags() & OPEN == 0 || !seen.insert(v) {
            continue;
        }
        tc.m.meter.walk(1);
        match tc.m.view(v) {
            View::Var(l) => found += usize::from(l < root),
            View::Blank(..) => {}
            View::Lazy => todo.push(tc.m.open(v)),
            _ if tc.m.kind(v) == Kind::Link => {}
            // (a partial element must not be computed without its face)
            _ if tc.m.kind(v) == Kind::Delay && tc.m.part(v, 0).tag() == Tag::Cell => {
                todo.extend(tc.m.parts(tc.m.part(v, 0)).iter())
            }
            _ => todo.extend(tc.m.parts(v).iter()),
        }
    }
    found
}

/// Reads the term's η-long normal form from the left and collects its variables. It leaves out what conversion may ignore.
struct Scan {
    root: u32,
    /// the root, if it has unknowns: what an instance may drop or make equal is left out too
    pattern: Option<Cx>,
    /// value, type (`NONE` if the value is a type), depth
    todo: VecDeque<(Val, Val, u32)>,
    /// each application or field that η made of a stuck value, with that value; and the stuck values whose spines have been read
    shown: Map<Val, Val>,
    read: Set<Val>,
    seen: Set<Val>,
    /// the memo of `tells`
    told: Map<Val, bool>,
    /// the memo of `names_the_root`
    naming: Map<Val, bool>,
    found: Vec<Path>,
    /// The parts that stand under nothing but binders and records, with the number of the records; and that of the part in hand.
    /// Such records may be the fields of a variable's field, so as many of the last fields do not count.
    records: Map<Val, usize>,
    within: Option<usize>,
}

impl Scan {
    fn new(root: u32, (a, ty): (Val, Val), pattern: Option<Cx>) -> Scan {
        Scan {
            root,
            pattern,
            todo: VecDeque::from([(a, ty, root)]),
            shown: Map::default(),
            read: Set::default(),
            seen: Set::default(),
            told: Map::default(),
            naming: Map::default(),
            found: Vec::new(),
            records: Map::from_iter([(a, 0)]),
            within: None,
        }
    }

    /// If the steps run out here, `tc.doing` tells that the term itself was being read.
    fn up_to_the_first(&mut self, tc: &mut Tc) {
        let rename = |tc: &mut Tc, from, to| match &mut tc.doing {
            Part::Form(name, _) if *name == from => *name = to,
            _ => {}
        };
        rename(tc, "rw", "rw-reading");
        self.go_on(tc, 1);
        rename(tc, "rw-reading", "rw");
    }

    /// Reads on until `enough` variables are found or nothing is left: from the left up to the first, then what lies near the root first,
    /// so that one large part does not use up the look.
    fn go_on(&mut self, tc: &mut Tc, enough: usize) {
        while self.found.len() < enough
            && let Some((v, ty, d)) = match self.found.is_empty() {
                true => self.todo.pop_back(),
                false => self.todo.pop_front(),
            }
        {
            tc.spend(1);
            tc.m.deeper();
            let writes = |tc: &mut Tc, root| !v.meta() || writes_a_variable(tc, root, v, d);
            if v.flags() & OPEN != 0
                && self.seen.insert(v)
                && match self.pattern {
                    Some(root) => writes(tc, root),
                    None => self.names_the_root(tc, v),
                }
            {
                tc.m.holds_beside(BYTES);
                let from = self.todo.len();
                self.one(tc, v, ty, d);
                self.todo.make_contiguous()[from..].reverse();
            }
        }
    }

    /// Whether a variable of the root stands in the value, with solved blanks read through and no call unfolded. The flag of a value that
    /// was made over a blank stays set when the solution is closed, and such a value may be dear to compute.
    fn names_the_root(&mut self, tc: &mut Tc, v: Val) -> bool {
        let (mut way, mut met) = (vec![(Val::NONE, vec![v])], 0_u64);
        while let Some((of, parts)) = way.last_mut() {
            let Some(x) = parts.pop().map(|x| tc.m.peek(x)) else {
                self.naming.insert(*of, false);
                way.pop();
                continue;
            };
            let known = match tc.m.view(x) {
                _ if x.flags() & OPEN == 0 => Some(false),
                View::Var(l) => Some(l < self.root),
                // (a list of entries is held whole)
                _ if tc.m.kind(x) == Kind::Link => Some(true),
                _ => self.naming.get(&x).copied(),
            };
            if known == Some(true) {
                (way.iter().skip(1)).for_each(|it| _ = self.naming.insert(it.0, true));
                return true;
            }
            if known.is_none() {
                met += 1;
                tc.spend(met.is_multiple_of(8).into());
                tc.m.holds_beside(BYTES);
                let opens = matches!(tc.m.view(x), View::Lazy) && (x.meta() || tc.m.was_asked(x));
                let parts = match tc.m.kind(x) {
                    _ if opens => vec![tc.m.open(x)],
                    // (a partial element must not be computed without its face)
                    Kind::Delay if tc.m.part(x, 0).tag() == Tag::Cell => {
                        tc.m.parts(tc.m.part(x, 0)).iter().rev().collect()
                    }
                    _ => tc.m.parts(x).iter().rev().collect(),
                };
                way.push((x, parts));
            }
        }
        false
    }

    /// Whether a blank or a rigid variable stands in this part of a pattern, so that an instance may change its form.
    fn is_unknown(&self, tc: &mut Tc, v: Val) -> bool {
        self.pattern.is_some() && (v.meta() || tc.names_a_rigid(v))
    }

    /// Whether elements of the type differ if they name other variables: so at universes, data types and stuck types (but one that an instance may set computing),
    /// and at functions and records that lead to such a type.
    fn tells(&mut self, tc: &mut Tc, ty: Val, d: u32) -> bool {
        tc.m.meter.probe();
        let m = &mut *tc.m;
        let ty = m.force(ty);
        match m.view(ty) {
            View::Type(_) | View::Data(..) => return true,
            View::Pi(..) | View::RecTy(..) | View::Record(..) => {}
            _ => {
                let moves = |tc: &mut Tc| tc.undetermined(ty) || !stays_stuck(tc, ty);
                return ty.stuck() && !(self.pattern.is_some() && moves(tc));
            }
        }
        if let Some(&known) = self.told.get(&ty) {
            return known;
        }
        tc.spend(1);
        let m = &mut *tc.m;
        m.deeper();
        let is = if ty.tag() == Tag::Pi {
            let dom = m.pi_dom(ty);
            let dom = m.force(dom);
            let (class, x) = m.variable(d, dom);
            class != Entry::Proof && {
                let cod = m.pi_cod(ty, x);
                self.tells(tc, cod, d + 1)
            }
        } else {
            let (mut earlier, count) = (Vec::new(), m.tele(ty, FIELDS).len());
            (0..count).zip(d..).any(|(k, d)| {
                let field = tc.m.entry_type(ty, FIELDS, k, |_, j| earlier[j]);
                earlier.push(tc.m.var(d as usize, field));
                self.tells(tc, field, d)
            })
        };
        self.told.insert(ty, is);
        is
    }

    /// One value at its type: η at functions and records, else its own form.
    fn one(&mut self, tc: &mut Tc, v: Val, ty: Val, d: u32) {
        let ty = tc.m.force(ty);
        self.within = self.records.get(&v).copied();
        let m = &mut *tc.m;
        match m.view(ty) {
            View::Nothing | View::Type(_) => return self.formed(tc, v, Val::NONE, d),
            View::Pi(..) => {
                let dom = m.pi_dom(ty);
                let dom = m.force(dom);
                if let (Entry::Var | Entry::Dim | Entry::Cof, x) = m.variable(d, dom) {
                    let (v, at) = (m.open(v), m.app(v, x));
                    if v.stuck() {
                        m.deeper();
                        self.shown.insert(at, *self.shown.get(&v).unwrap_or(&v));
                    }
                    if let Some(within) = self.within {
                        self.records.insert(at, within);
                    }
                    self.todo.push_back((at, m.pi_cod(ty, x), d + 1));
                }
                return;
            }
            View::RecTy(..) | View::Record(..) => {
                let now = m.force(v);
                if let View::Rec(_, fields) = m.view(now) {
                    let within = |x| Some((x, self.within? + 1));
                    (fields.iter().filter_map(within))
                        .for_each(|it| _ = self.records.insert(it.0, it.1));
                    return self.fields(tc, ty, FIELDS, fields, d);
                }
                if self.tells(tc, ty, d) {
                    self.by_eta(tc, now, ty, d);
                }
                return;
            }
            _ => {}
        }
        if self.tells(tc, ty, d) {
            self.formed(tc, v, ty, d);
        }
    }

    fn by_eta(&mut self, tc: &mut Tc, v: Val, ty: Val, d: u32) {
        let m = &mut *tc.m;
        let written = *self.shown.get(&v).unwrap_or(&v);
        // (a field of a variable's field makes its run of fields longer by the one that the record takes off)
        let mut on = v;
        while let View::Proj(below, _) = m.view(on) {
            on = m.open(below);
        }
        let within = (self.within).map(|it| it + usize::from(on.tag() != Tag::Var));
        for (k, &label) in m.terms.labels(m.labels(ty)).iter().enumerate() {
            m.deeper();
            let field = m.proj(v, label);
            within.map(|it| self.records.insert(field, it));
            self.shown.insert(field, written);
            self.todo.push_back((field, m.field_type(ty, v, k), d));
        }
    }

    fn fields(&mut self, tc: &mut Tc, ty: Val, which: u32, all: Run, d: u32) {
        for (k, x) in all.iter().enumerate() {
            if x.flags() & OPEN != 0 {
                let its = tc.m.entry_type(ty, which, k, |_, j| all.get(j));
                self.todo.push_back((x, its, d));
            }
        }
    }

    /// The arguments of an application or a constant, from number `from` on, at their types.
    fn arguments(&mut self, tc: &mut Tc, v: Val, from: usize, d: u32) {
        let (f, args) = tc.m.function(v);
        for (k, x) in args.iter().enumerate().skip(from) {
            if x.flags() & OPEN != 0 {
                let its = tc.m.along(f, args.to(k), true);
                self.todo.extend(its.some().map(|its| (x, its, d)));
            }
        }
    }

    /// A value at a type that has no η, or (`ty` is `NONE`) a type.
    fn formed(&mut self, tc: &mut Tc, v: Val, ty: Val, d: u32) {
        let v = tc.m.force(v);
        let skips = match tc.m.view(v) {
            View::Con(c, _) => !tc.builds(c, ty),
            View::PathCon(..) => self.is_unknown(tc, v),
            _ => false,
        };
        let m = &mut *tc.m;
        match m.view(v) {
            _ if skips => {}
            _ if v.neutral() => self.spine(tc, v, d),
            View::Con(c, fields) => {
                let at = tc.m.con_ref(c).at;
                self.fields(tc, ty, at, fields, d);
            }
            View::PathCon(c, ..) => {
                let params = tc.m.con_of(c).1.params.len();
                self.arguments(tc, v, params, d);
            }
            View::Data(..) | View::Record(..) => self.arguments(tc, v, 0, d),
            View::Pi(..) => {
                let dom = m.pi_dom(v);
                let dom = m.force(dom);
                if let (Entry::Var | Entry::Dim | Entry::Cof, x) = m.variable(d, dom) {
                    let cod = m.pi_cod(v, x);
                    (self.todo).extend([(dom, Val::NONE, d), (cod, Val::NONE, d + 1)]);
                }
            }
            _ => {}
        }
    }

    /// A stuck value: its head, then the arguments of its frames. What η made of a value is read as that value, once.
    fn spine(&mut self, tc: &mut Tc, v: Val, d: u32) {
        let v = *self.shown.get(&v).unwrap_or(&v);
        if !self.read.insert(v) || self.pattern.is_some() && !stays_stuck(tc, v) {
            return;
        }
        let (mut frames, mut head) = (Vec::new(), v);
        while tc.m.is_frame(head) {
            tc.spend(1);
            let moves = match tc.m.view(head) {
                View::ExtApp(_, dims) => dims.iter().any(|i| self.is_unknown(tc, i)),
                View::Kan(_) => self.is_unknown(tc, head),
                _ => false,
            };
            if moves {
                return;
            }
            frames.push(head);
            head = tc.m.force(tc.m.part(head, 0));
        }
        let m = &mut *tc.m;
        match m.view(head) {
            View::Var(l) if l < self.root => {
                let label = |&it: &Val| match m.view(it) {
                    View::Proj(_, label) => Some(label),
                    _ => None,
                };
                let mut fields = Vec::from_iter(frames.iter().rev().map_while(label));
                fields.truncate(fields.len().saturating_sub(self.within.unwrap_or(0)));
                self.note(l, fields);
            }
            View::Var(l) if l < d => {}
            View::Rigid(..) => self.arguments(tc, head, 0, d),
            View::Kan(Kind::StuckCoe) if self.pattern.is_none() => {
                let (m, i) = (&mut *tc.m, Val::dim(d));
                let [r, line, u] = [0, 2, 3].map(|k| m.part(head, k));
                let (inside, from) = (m.app(line, i), m.app(line, r));
                (self.todo).extend([(inside, Val::NONE, d + 1), (u, from, d)]);
            }
            View::Kan(Kind::StuckHCom) if self.pattern.is_none() => {
                let [ty, cap] = [2, 3].map(|k| tc.m.part(head, k));
                self.todo.extend([(ty, Val::NONE, d), (cap, ty, d)]);
            }
            View::Kan(Kind::StuckTCoe) if self.pattern.is_none() => {
                let all = m.parts(head);
                let from = m.tcoe_type(all.get(0), all.get(0), all.get(2), all.from(4));
                self.todo.push_back((all.get(3), from, d));
            }
            _ if self.pattern.is_some() => return,
            _ => {}
        }
        for &frame in frames.iter().rev() {
            match tc.m.view(frame) {
                View::App(..) => self.arguments(tc, frame, 0, d),
                View::Elim(..) => {
                    let cases = tc.m.elim_whole(frame, 0);
                    self.arguments(tc, cases, 0, d);
                }
                _ => {}
            }
        }
    }

    /// Each variable once; only the first keeps its fields.
    fn note(&mut self, level: u32, mut fields: Vec<Name>) {
        if !self.found.is_empty() {
            fields.clear();
        }
        if self.found.iter().all(|it| it.0 != level) {
            self.found.push((level, fields));
        }
    }
}

/// What the parts of the goal name, read as they stand: nothing is computed but types.
impl Needs {
    /// The mask of all needed variables.
    fn memos(&mut self) -> &mut Memos {
        &mut self.memos[usize::from(self.whole)]
    }

    fn all(&self) -> u64 {
        (1 << self.needed.len()) - 1
    }

    fn is_all(&self, named: u64) -> bool {
        self.all() & !named == 0
    }

    fn is_closed(&self, v: Val) -> bool {
        v.flags() & OPEN == 0 && !(self.closed_alone && v.flags() & ATOMS != 0)
    }

    /// Whether `v` names all needed variables, counting those of types if it applies a path or `out_s`.
    fn holds(&mut self, tc: &mut Tc, v: Val, ty: Ty) -> bool {
        let tells = match ty {
            Ty::Type => false,
            Ty::Of(ty) => !self.is_closed(ty),
            Ty::Unknown => true,
        };
        if self.is_closed(v) && !tells {
            return false;
        }
        let named = self.names(tc, v);
        if self.is_all(named) || named & APPLIES == 0 {
            return self.is_all(named);
        }
        let more = match ty {
            Ty::Type => 0,
            Ty::Of(ty) => self.of_a_type(tc, ty),
            Ty::Unknown => return true,
        };
        let more = more | self.by_types(tc, v);
        self.is_all(named | more)
    }

    /// The path, if the value is a variable under projections. With `reads_texts`, an argument not yet computed is read by its text.
    fn path(&self, tc: &Tc, mut v: Val) -> Option<Path> {
        let mut fields = Vec::new();
        loop {
            v = match tc.m.view(v) {
                View::Var(l) => return Some((l, Vec::from_iter(fields.into_iter().rev()))),
                View::Proj(on, label) => (fields.push(label), on).1,
                View::Lazy if !tc.m.is_put_off(v) => tc.m.cell(v).some()?,
                View::Lazy if tc.m.kind(v) == Kind::Put => {
                    fields.push(Name(tc.m.aux(v).checked_sub(1)?));
                    tc.m.part(v, 0)
                }
                View::Lazy if tc.reads_texts => {
                    let mut t = tc.m.text_in(v);
                    while let Node::Proj(on, label) = tc.m.node(t) {
                        fields.push(label);
                        t = on;
                    }
                    tc.m.at_index(tc.m.scope_of(v), tc.m.terms.var(t)?)
                }
                _ => return None,
            }
        }
    }

    /// The needed variables that the path names: same level, and one run of fields begins the other.
    fn met_by(&self, (level, fields): Path) -> u64 {
        if self.closed_alone {
            return self.all();
        }
        let along = |it: &Path| self.whole || it.1.iter().zip(&fields).all(|(a, b)| a == b);
        let meets = |it: &Path| it.0 == level && along(it);
        (self.needed.iter().zip(0..)).fold(0, |all, (it, k)| all | u64::from(meets(it)) << k)
    }

    /// `APPLIES` if the text applies a path or uses `out_s`, else 0.
    fn applies(&mut self, tc: &mut Tc, t: Tm) -> u64 {
        let terms = tc.m.terms;
        let takes_apart = |it: Node| matches!(it, Node::ExtApp(..) | Node::OutS(_));
        let is = terms.flags(t) & DIM != 0
            && *(self.texts.entry(t))
                .or_insert_with(|| data::any_node(terms, t, &mut Set::default(), takes_apart));
        APPLIES * u64::from(is)
    }

    /// The values to look into: a solved blank's solution, a computed cell's value, a list's entries, else the parts. An open blank holds no place.
    fn parts<'h>(&self, tc: &mut Tc<'_, 'h>, v: Val) -> Run<'h> {
        let (now, parts) = (tc.m.peek(v), tc.m.parts(v));
        match tc.m.view(v) {
            _ if now != v => tc.m.run_of(&[now]),
            View::Lazy if v.flags() & OPEN != 0 && tc.m.cell(v) != Val::NONE => {
                tc.m.run_of(&[tc.m.cell(v)])
            }
            View::Blank(..) => Run::EMPTY,
            _ if tc.m.kind(v) == Kind::Link => parts.to(2),
            _ => parts,
        }
    }

    /// The mask of the needed variables that the value names, with `APPLIES`. That bit is not to be read if all are named.
    fn names(&mut self, tc: &mut Tc, v: Val) -> u64 {
        tc.m.meter.probe();
        if self.closed_alone && v.flags() & ATOMS != 0 {
            return self.all();
        }
        if v.tag() <= Tag::Lit {
            return 0;
        }
        if let Some(&known) = self.memos().names.get(&v) {
            return known;
        }
        if v.tag() != Tag::Cell {
            tc.m.deeper();
        }
        tc.m.holds_beside(BYTES);
        // (a blank's solution may hold the list in which the blank stands: this ends the loop)
        if v.meta() {
            let all = self.all();
            self.memos().names.insert(v, all);
        }
        let it = self.names_anew(tc, v);
        self.memos().names.insert(v, it);
        it
    }

    fn names_anew(&mut self, tc: &mut Tc, v: Val) -> u64 {
        tc.m.meter.probe();
        if let Some(path) = self.path(tc, v) {
            return self.met_by(path);
        }
        // (an end of a path is cheap to find, and names less than the path's type)
        let takes_apart =
            |tc: &Tc| matches!(tc.m.node(tc.m.text_in(v)), Node::ExtApp(..) | Node::OutS(_));
        if tc.m.kind(v) == Kind::Moved || tc.m.kind(v) == Kind::Thunk && takes_apart(tc) {
            tc.m.open(v);
        }
        let parts = self.parts(tc, v);
        let as_written = parts.same(tc.m.parts(v));
        let mut it = 0;
        for open in [true, false] {
            for x in parts.iter().filter(|x| (x.flags() & OPEN != 0) == open) {
                it |= self.names(tc, x);
                if self.is_all(it) {
                    return match as_written {
                        true => self.by_its_text(tc, v).unwrap_or(it),
                        false => it,
                    };
                }
            }
        }
        match tc.m.kind(v) {
            Kind::ExtApp | Kind::OutS if as_written => it | APPLIES,
            kind if kind.is_closure() && as_written => it | self.applies(tc, tc.m.text_in(v)),
            _ => it,
        }
    }

    /// For a closure of an argument whose scope names all needed variables: the mask by its text, which may project other fields. Only with `reads_texts`.
    fn by_its_text(&mut self, tc: &mut Tc, v: Val) -> Option<u64> {
        let fields = |it: &Path| !it.1.is_empty();
        (tc.reads_texts && tc.m.kind(v) == Kind::Thunk && self.needed.iter().any(fields))
            .then_some(())?;
        let (t, at) = (tc.m.text_in(v), tc.m.scope_of(v));
        (!tc.m.terms.hole(t)).then_some(())?;
        let (mut it, mut todo, mut seen) = (self.applies(tc, t), vec![(t, 0)], Set::default());
        while let Some((t, under)) = todo.pop()
            && !self.is_all(it)
        {
            if tc.m.terms.loose(t) <= under || !seen.insert((t, under)) {
                continue;
            }
            tc.m.meter.walk(1);
            match self.projected(tc, at, t, under) {
                Some(named) => it |= named,
                None => todo.extend(tc.m.terms.kids(t).map(|it| (it.0, under + it.1))),
            }
        }
        Some(it)
    }

    /// The mask, if the text is a variable of the scope `at` under any number of projections.
    fn projected(&mut self, tc: &mut Tc, at: Scope, mut t: Tm, under: u32) -> Option<u64> {
        let mut more = Vec::new();
        while tc.m.terms.tag(t) == tag::PROJ
            && let Node::Proj(on, label) = tc.m.node(t)
        {
            more.push(label);
            t = on;
        }
        let x = tc.m.at_index(at, tc.m.terms.var(t)?.checked_sub(under)?);
        let Some((level, mut fields)) = self.path(tc, x) else {
            return Some(self.names(tc, x));
        };
        fields.extend(more.into_iter().rev());
        Some(self.met_by((level, fields)))
    }

    /// What a path's ends or a subtype's prescription in this type may name.
    fn of_a_type(&mut self, tc: &mut Tc, ty: Val) -> u64 {
        tc.m.meter.probe();
        let named = self.names(tc, ty);
        match !self.is_all(named) && named & APPLIES != 0 {
            true => named | self.by_types(tc, ty),
            false => named,
        }
    }

    /// What the value's variables and their types name. A variable in a closure's scope counts whole, since one field's type may name another field.
    fn by_types(&mut self, tc: &mut Tc, v: Val) -> u64 {
        tc.m.meter.probe();
        if v.flags() & OPEN == 0 {
            return 0;
        }
        if let Some(&known) = self.memos().by_types.get(&v) {
            return known;
        }
        tc.m.meter.walk(1);
        tc.m.holds_beside(BYTES);
        if v.meta() {
            let all = self.all();
            self.memos().by_types.insert(v, all);
        }
        let mut it = 0;
        if v.stuck() && self.path(tc, v).is_some() {
            let ty = tc.m.type_of(v);
            it = self.names(tc, v) | self.of_a_type(tc, ty);
        } else {
            for x in self.parts(tc, v).iter() {
                it |= self.by_types(tc, x);
                if self.is_all(it) {
                    break;
                }
            }
        }
        self.memos().by_types.insert(v, it);
        it
    }
}
