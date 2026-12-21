// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Why a value is no solution: each offense is rigid, or can be pruned, or may yet go away (s5 §5.3, condition 3).

use super::C;
use super::solve::{Inverse, as_an_entry, at_variables};
use crate::wait::{Role, Stage};
use antt_tree::finding::Blocked;
use antt_values::conv::{Judgment, On, Reads};
use antt_values::cube::FIELDS;
use antt_values::hash::Set;
use antt_values::{BlankId, Entry, Kind, Run, Tag, Val, View, Why};

/// So often a call is opened by a layer; then it goes to its head form.
const LAYERS: u32 = 64;

/// Whether conversion reads a place.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum At {
    Unread,
    NotFollowed,
    /// read, but the blank itself may be dropped if it is all of a case, or of an argument of cases
    InCases,
    Read,
}

pub struct Found {
    /// a variable, or the blank itself
    pub rigid: Option<Option<u32>>,
    pub prune: Vec<(BlankId, Vec<u32>)>,
    /// blanks that lose all levels from one on
    pub prune_from: Vec<(BlankId, u32)>,
    pub why: Blocked,
    pub occurs: bool,
    /// a field is taken of it
    pub projected: bool,
    /// variables at places that are not followed
    pub doubtful: Vec<Val>,
    /// a repeated variable stands where no reading drops it
    pub stays: bool,
    seen: Set<(Val, At)>,
    /// a value, its type if that is at hand, the depth, and how it is read
    work: Vec<(Val, Val, u32, At)>,
}

pub fn scan(c: &mut C, j: Judgment, inverse: &Inverse, v: Val) -> Found {
    let mut found = Found {
        rigid: None,
        prune: Vec::new(),
        prune_from: Vec::new(),
        why: Blocked::Scope,
        occurs: false,
        projected: false,
        doubtful: Vec::new(),
        stays: false,
        seen: Set::default(),
        work: Vec::new(),
    };
    let ty = c.type_of_pair(j).unwrap_or(Val::NONE);
    found.work.push((v, ty, j.cx.depth, At::Read));
    while let Some(next) = found.work.pop().filter(|_| found.rigid.is_none()) {
        let from = found.work.len();
        found.value(c, inverse, next);
        found.work[from..].reverse();
    }
    found
}

impl Found {
    fn offends(&mut self, c: &C, inverse: &Inverse, x: Val, at: At) {
        let (View::Var(l) | View::Dim(l) | View::CofVar(l)) = c.view(x) else {
            self.occurs = true;
            match at {
                At::Unread => self.why = Blocked::OccursUnread,
                At::InCases => self.why = Blocked::Occurs,
                _ => self.rigid = Some(None),
            }
            return;
        };
        match at {
            _ if inverse.sees_some_of(c, l) => {
                self.why = Blocked::NonLinear;
                self.stays |= at >= At::InCases && inverse.has_no_place_for(l);
            }
            At::InCases | At::Read => self.rigid = Some(Some(l)),
            At::NotFollowed if !self.doubtful.contains(&x) => self.doubtful.push(x),
            _ => self.why = Blocked::ScopeUnread,
        }
    }

    fn value(&mut self, c: &mut C, inverse: &Inverse, (v, ty, d, at): (Val, Val, u32, At)) {
        let (mut v, mut layers) = (c.open(v), 0);
        loop {
            if !c.offends(&inverse.ren, v, d) || !self.seen.insert((v, at)) {
                return;
            }
            if !v.waits() {
                break;
            }
            if at >= At::InCases && !v.meta() && self.at_a_forced_place(c, inverse, v, d) {
                return;
            }
            layers += 1;
            let on = c.principal_of(v);
            v = match c.offends(&inverse.ren, on, d) {
                _ if layers > LAYERS => c.force(v),
                false => c.on_its_head_form(v),
                true => c.step(v),
            };
            v = c.open(v);
        }
        c.meter.walk(16);
        let whole = at != At::InCases || c.blocker(v) == inverse.ren.occurs;
        let at = if whole { at } else { At::Read };
        let ty = c.force(ty);
        let typed = |c: &C, kinds: &[Kind]| c.kind_of(ty).is_some_and(|it| kinds.contains(&it));
        match c.view(v) {
            _ if v.neutral() => {
                let ty = c.type_of(v).some().or(ty.some());
                let own = match ty.map(|ty| c.is_read(d, ty)) {
                    Some(Reads::Yes) => At::Read,
                    Some(Reads::One) if inverse.ren.elements => return,
                    Some(Reads::One | Reads::AtMostOne) => At::Unread,
                    Some(Reads::Open(b)) => {
                        c.note(On::Blank(b));
                        At::Unread
                    }
                    _ => At::NotFollowed,
                };
                self.neutral(c, inverse, v, d, at.min(own));
            }
            View::Dim(_) | View::CofVar(_) => self.offends(c, inverse, v, at),
            View::Con(con, fields) => {
                let which = match c.view(ty) {
                    View::Data(of, ..) => Some(c.con_ref(con)).filter(|it| it.data == of),
                    _ => None,
                };
                let which = which.map(|it| it.at);
                self.entries(c, inverse, fields, ty, which, d, at);
            }
            View::Rec(_, fields) => {
                let which = typed(c, &[Kind::RecTy, Kind::Record]).then_some(FIELDS);
                self.entries(c, inverse, fields, ty, which, d, at);
            }
            View::Data(..) | View::Record(..) => self.arguments(c, inverse, v, d, at),
            View::Pi(..)
                if c.pi_dom(v) != Val::NONE && c.kind_of(c.cell(v)) != Some(Kind::ProofSort) =>
            {
                let dom = c.pi_dom(v);
                self.work.push((dom, Val::NONE, d, at));
                let x = c.read_variable(d, dom).1;
                let cod = c.pi_cod(v, x);
                self.work.push((cod, Val::NONE, d + 1, at));
            }
            View::RecTy(_, fields) => {
                let mut earlier = Vec::new();
                for (k, d) in (0..fields.len()).zip(d..) {
                    let field = c.entry_type(v, FIELDS, k, |_, j| earlier[j]);
                    self.work.push((field, Val::NONE, d, at));
                    earlier.push(c.read_var(d, field));
                }
            }
            View::Ext(n, ..) => {
                let dims = c.run_of(&Vec::from_iter((d..d + n).map(Val::dim)));
                let (family, faces) = (c.family(v, dims), c.boundary(v, dims));
                self.work.push((family, Val::NONE, d + n, at));
                for k in (0..faces.len()).step_by(2) {
                    for s in c.clauses(faces.get(k)) {
                        let [family, side] = [family, faces.get(k + 1)].map(|v| c.subst(v, s));
                        let side = c.app(side, Val::STAR);
                        self.work.push((side, family, d + n, at));
                    }
                }
            }
            View::Lam(..) | View::Function
                if ty.tag() == Tag::Pi
                    && !matches!(c.pi_dom(ty), dom if c.kind_of(dom) == Some(Kind::ProofSort)) =>
            {
                let dom = c.pi_dom(ty);
                let x = c.read_variable(d, dom).1;
                let (body, cod) = (c.app(v, x), c.pi_cod(ty, x));
                self.work.push((body, cod, d + 1, at));
            }
            _ => self.not_followed(c, inverse, [v, ty], d, at),
        }
    }

    /// A variable that is the argument at a forced place of a call stays, however the call is opened.
    fn at_a_forced_place(&mut self, c: &mut C, inverse: &Inverse, v: Val, d: u32) -> bool {
        c.meter.probe();
        let View::Call(f, lv, args) = c.view(v) else {
            return false;
        };
        let forced = c.forced_of(f, lv.held(), args.len());
        let held = |&(k, x): &(usize, Val)| forced.places.has(k) && x.tag() == Tag::Var;
        let all = Vec::from_iter((0..).zip(args.iter().map(|x| c.open(x))).filter(held));
        let ty = if all.is_empty() {
            Val::NONE
        } else {
            c.type_of(v)
        };
        if ty != Val::NONE && (forced.former || c.is_read(d, ty) == Reads::Yes) {
            (all.into_iter()).for_each(|it| self.value(c, inverse, (it.1, Val::NONE, d, At::Read)));
        }
        self.rigid.is_some() || self.stays
    }

    fn not_followed(&mut self, c: &mut C, inverse: &Inverse, [v, ty]: [Val; 2], d: u32, at: At) {
        let mut ren = inverse.ren.clone();
        while let Err(stop) = c.read_at(&ren, v, ty, d) {
            let path = Vec::from_iter(c.path(stop));
            let last = *path.last().expect("what offends");
            let whole = |c: &C, it| matches!(c.kind_of(it), Some(Kind::Blank | Kind::App));
            let taken_apart = |&it: &Val| c.blocker(it) == ren.occurs && !whole(c, it);
            if let (Why::Occurs, Some(it)) = (stop.why, path.into_iter().rfind(taken_apart)) {
                self.projected |= c.kind(it) == Kind::Proj;
                return (self.why, self.occurs) = (Blocked::Occurs, true);
            }
            match c.flexible(stop) {
                Some(b) => return self.flexible(c, b, last),
                None if stop.why == Why::Untyped => return self.why = Blocked::NotInvertible,
                None => self.offends(c, inverse, last, at.min(At::NotFollowed)),
            }
            // (the value may hang on another variable than the first)
            let (View::Var(_) | View::Dim(_) | View::CofVar(_)) = c.view(last) else {
                return;
            };
            let to = ren.dst;
            if c.send(&mut ren, last, to).is_some() {
                return;
            }
            (ren.dst, ren.stamp) = (ren.dst + 1, c.stamp());
        }
    }

    fn flexible(&mut self, c: &mut C, on: BlankId, offense: Val) {
        c.note(On::Blank(on));
        if let View::Blank(..) = c.view(offense) {
            (self.why, self.occurs) = (Blocked::Occurs, true);
        }
    }

    fn entries(
        &mut self,
        c: &mut C,
        inverse: &Inverse,
        all: Run,
        of: Val,
        which: Option<u32>,
        d: u32,
        at: At,
    ) {
        for (k, x) in all.iter().enumerate() {
            if c.offends(&inverse.ren, x, d) {
                let ty = which.map_or(Val::NONE, |which| {
                    c.entry_type(of, which, k, |_, j| all.get(j))
                });
                self.work.push((x, ty, d, at));
            }
        }
    }

    fn arguments(&mut self, c: &mut C, inverse: &Inverse, v: Val, d: u32, at: At) {
        let (ty, args) = c.function(v);
        for (k, x) in args.iter().enumerate() {
            if c.offends(&inverse.ren, x, d) {
                let dom = c.along(ty, args.to(k), true);
                self.work.push((x, dom, d, at));
            }
        }
    }

    /// A stuck value, whose type has been looked at.
    fn neutral(&mut self, c: &mut C, inverse: &Inverse, v: Val, d: u32, at: At) {
        if !c.offends(&inverse.ren, v, d) {
            return;
        }
        c.deeper();
        let (own, on) = (inverse.ren.occurs, c.blocker(v));
        match (c.view(v), on) {
            (View::Blank(..), _) if on != own => self.another(c, inverse, v, d, at),
            (View::Blank(..) | View::Var(_), _) => self.offends(c, inverse, v, at),
            // (by η a field of the blank is a blank of its own)
            (View::Proj(..), Some(_)) if on == own => {
                (self.why, self.projected) = (Blocked::Occurs, true)
            }
            // (applied to terms it still occurs; applied to dimensions, a face of its solution may compute it away)
            (View::App(below, _), Some(_)) if on == own => self.neutral(c, inverse, below, d, at),
            (View::App(head, args) | View::ExtApp(head, args), Some(_))
                if on != own
                    && c.kind(head) == Kind::Blank
                    && args.iter().all(|x| !c.offends(&inverse.ren, x, d)) =>
            {
                self.another(c, inverse, v, d, at)
            }
            (_, Some(b)) => {
                if let Err(stop) = c.read_back(&inverse.ren, v, d) {
                    self.flexible(c, b, c.path(stop).last().expect("it"))
                }
            }
            (View::App(below, _), _) => {
                self.neutral(c, inverse, below, d, at);
                let cases = super::cases::is_eliminated(c, below);
                self.arguments(
                    c,
                    inverse,
                    v,
                    d,
                    if cases { at.min(At::InCases) } else { at },
                );
            }
            (View::Rigid(f, ..), _) => {
                let at = at.min(if c.lacks_its_body(f) {
                    At::NotFollowed
                } else {
                    At::Read
                });
                self.arguments(c, inverse, v, d, at)
            }
            (View::ExtApp(below, dims), _) => {
                self.neutral(c, inverse, below, d, at);
                dims.iter()
                    .for_each(|r| self.work.push((r, Val::NONE, d, at)));
            }
            (View::Kan(Kind::StuckCoe | Kind::StuckTCoe), _) => {
                let [from, line, x] = [0, 2, 3].map(|k| c.part(v, k));
                let (at_a_point, start) = (c.app(line, Val::dim(d)), c.app(line, from));
                let typed = c.kind(v) == Kind::StuckCoe;
                self.work.push((at_a_point, Val::NONE, d + 1, at));
                self.work
                    .push((x, if typed { start } else { Val::NONE }, d, at));
                let rest = c.parts(v).to(2).iter().chain(c.parts(v).from(4).iter());
                self.work.extend(rest.map(|it| (it, Val::NONE, d, at)));
            }
            (View::Proj(below, _), _) => self.neutral(c, inverse, below, d, at),
            (View::Elim(_, below, ..), _) => {
                let on = if c.take_nothing([v, v]) {
                    At::Unread
                } else {
                    at
                };
                self.neutral(c, inverse, below, d, on);
                let cases = c.elim_whole(v, 0);
                self.arguments(c, inverse, cases, d, at.min(At::InCases));
            }
            _ => self.not_followed(c, inverse, [v, Val::NONE], d, at),
        }
    }

    /// The offense lies in the environment of another open blank, which `applied` applies.
    fn another(&mut self, c: &mut C, inverse: &Inverse, applied: Val, d: u32, at: At) {
        let v = c.principal_of(applied);
        let (id, place) = (BlankId(c.aux(v)), c.place_of(v));
        let (own, role) = (c.row(id).cx, c.host.role(id));
        if role == Role::StandIn && c.host.stage() > Stage::Walk && c.host.narrow(id) {
            return;
        }
        let mut variables = Vec::new();
        let mut pattern = at >= At::InCases && role == Role::Free && at_variables(c, applied, d);
        if let Some(from) = c
            .lacks_all_from(&inverse.ren, v)
            .filter(|_| pattern && inverse.repeated.is_empty())
        {
            c.note(On::Blank(id));
            return self.prune_from.push((id, from));
        }
        for l in c.unread(&inverse.ren, v) {
            let (entry, x) = (c.entry_at(own, l), c.at_level(place, l));
            let x = as_an_entry(c, x, Stage::Horizon);
            match c.view(x) {
                View::Var(level) | View::Dim(level) | View::CofVar(level) => {
                    self.flexible(c, id, x);
                    pattern &= entry == Entry::Var && !inverse.sees_some_of(c, level);
                    variables.push(l);
                }
                _ => self.work.push((x, Val::NONE, d, At::Unread)),
            }
        }
        c.note(On::Blank(id));
        if pattern && !variables.is_empty() {
            self.prune.push((id, variables));
        }
    }
}
