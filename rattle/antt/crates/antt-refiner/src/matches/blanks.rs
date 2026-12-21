// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The blanks of recursive calls, read as text where they are forced (matches §11.2a).

use super::calls::{Met, Serving, Step};
use super::witness::{Barred, Walk};
use super::{Judge, K};
use crate::{Cx, El, Res};
use antt_matches::rec;
use antt_matches::sem::{Ask, LeafName};
use antt_matches::text::{Body, Call, CallArg, Clause, Function, Pat, PatVar};
use antt_tree::Finding;
use antt_tree::finding::{Aside, Thing};
use antt_tree::syntax::TmId;
use antt_values::hash::Map;
use antt_values::limit::Meter;
use antt_values::{ConId, Entry, Held, Kind, Machine, Open, Subst, Tag, Tm, Val, View};

/// The price, in steps, of looking at a part of a value.
const A_PART: u64 = 64;

/// What the run has found.
pub struct Reading {
    /// by call and column
    texts: Map<(TmId, u32), CallArg<K>>,
    /// of those that the cases of a catch-all read: whether they read otherwise, and what may serve them all
    copied: Map<(TmId, u32), (bool, Vec<Near>)>,
    /// the refusal of the recursion
    pub first: Finding,
    /// a text rests on what an instance can move
    unstable: bool,
    /// the body at hand is read for one case of a catch-all
    pub in_a_copy: bool,
    /// the run has served calls before it came to read them
    pub turned: bool,
}

/// A text of the clause whose value may be the blank's, and whether it is.
type Near = (CallArg<K>, bool);

impl Reading {
    pub fn after(first: Finding) -> Reading {
        let (texts, copied, unstable, in_a_copy, turned) = Default::default();
        Reading {
            texts,
            copied,
            first,
            unstable,
            in_a_copy,
            turned,
        }
    }

    /// What the cases of a catch-all read otherwise is "anything else", if no text serves them all.
    fn note(&mut self, blank: (TmId, u32), text: CallArg<K>, near: Vec<Near>) {
        let known = self.texts.entry(blank).or_insert_with(|| text.clone());
        let all = (self.copied.entry(blank)).or_insert_with(|| (false, near.clone()));
        all.1.retain_mut(|(it, fits)| {
            let here = near.iter().find(|here| same(it, &here.0));
            here.inspect(|here| *fits &= here.1).is_some()
        });
        if !same(known, &text) {
            (*known, all.0) = (CallArg::Other, true);
        }
    }

    /// The refusal, and whether it stands.
    pub fn put_into(mut self, calls: &mut [Vec<(TmId, Call<K>)>]) -> (Finding, bool) {
        for (e, call) in calls.iter_mut().flatten() {
            for (arg, j) in call.args.iter_mut().zip(0..) {
                *arg = self.texts.get(&(*e, j)).unwrap_or(arg).clone();
                let otherwise = self.copied.get(&(*e, j)).filter(|it| it.0);
                match otherwise.and_then(|it| it.1.first()) {
                    Some((text, true)) => *arg = text.clone(),
                    near => self.unstable |= near.is_some(),
                }
            }
        }
        let unread = |it| matches!(self.texts.get(&it), None | Some(CallArg::Blank));
        let stands = self.unstable || self.first.blank_of_a_call.is_some_and(unread);
        (self.first, stands)
    }
}

fn same(a: &CallArg<K>, b: &CallArg<K>) -> bool {
    use CallArg::*;
    let mut todo = vec![(a, b)];
    while let Some(pair) = todo.pop() {
        match pair {
            (Blank, Blank) | (Other, Other) => {}
            (Variable(x, _), Variable(y, _)) if x == y => {}
            (
                Con {
                    cons,
                    explicit,
                    named,
                },
                Con {
                    cons: c,
                    explicit: e,
                    named: n,
                },
            ) if cons == c && explicit.len() == e.len() => {
                todo.extend(explicit.iter().zip(e));
                todo.extend(named.iter().zip(n).map(|(a, b)| (&a.1, &b.1)));
            }
            (Tuple(a, _), Tuple(b, _)) if a.len() == b.len() => todo.extend(a.iter().zip(b)),
            _ => return false,
        }
    }
    true
}

fn written_again(meter: &Meter, p: &Pat<K>) -> CallArg<K> {
    meter.probe();
    let again = |p| written_again(meter, p);
    match p {
        Pat::Variable { name, .. }
        | Pat::Dimension {
            name: Some(name), ..
        } => CallArg::Variable(*name, 0),
        Pat::Blank { .. } | Pat::Dimension { .. } => CallArg::Blank,
        Pat::Con {
            cons,
            explicit,
            named,
            ..
        } => CallArg::Con {
            cons: cons.clone(),
            explicit: explicit.iter().map(again).collect(),
            named: (named.iter().filter(|it| !it.passed_over))
                .map(|it| (it.positions.clone(), again(&it.pat)))
                .collect(),
        },
        Pat::Tuple { parts, labels, .. } => {
            CallArg::Tuple(parts.iter().map(again).collect(), labels.clone())
        }
        Pat::WithHypothesis { field, .. } => again(field),
    }
}

/// A value and its type.
type Typed = (Val, Val);

/// A call in one branch of the faces above it.
struct Branch {
    cx: Cx,
    face: Subst,
    /// all that is assumed there
    assumed: Val,
    /// how many variables that fixes
    fixed: usize,
    /// the call, and where it was met
    tm: Tm,
    met: Cx,
    args: Vec<Typed>,
}

impl El<'_, '_> {
    /// Each blank that has been solved is looked at where its call stands.
    pub fn read_the_blanks(
        &mut self,
        leaf: &Serving,
        names: &[LeafName<K>],
        mut met: Vec<Met>,
    ) -> Res {
        met.sort_by_key(|it| it.0);
        for all in met.chunk_by(|a, b| a.0 == b.0) {
            let mut j = Judge::new(self, leaf.leaf, &leaf.text);
            (j.base, j.own) = (leaf.base, leaf.own.clone());
            let mut reading = leaf.block.reading.take().expect("this run");
            reading.unstable |= j.read_one(leaf, names, all, &mut reading).is_err();
            leaf.block.reading.replace(Some(reading));
            j.refusal.take().map_or(Ok(()), Err)?;
        }
        Ok(())
    }
}

impl Judge<'_, '_, '_> {
    /// The answer in each branch.
    fn in_each<B, R>(
        &mut self,
        all: &[(&Branch, B)],
        mut ask: impl FnMut(&mut Self, &B) -> Ask<R>,
    ) -> Ask<Vec<R>> {
        let each = |(branch, it): &(&Branch, B)| {
            (self.cx, self.face) = (branch.cx, branch.face);
            ask(self, it)
        };
        all.iter().map(each).collect()
    }

    fn read_one(
        &mut self,
        leaf: &Serving,
        names: &[LeafName<K>],
        met: &[Met],
        reading: &mut Reading,
    ) -> Ask<()> {
        let call = &leaf.block.calls[leaf.clause][&met[0].0];
        let mut all = leaf
            .block
            .functions
            .iter()
            .flat_map(|f| f.clauses.iter().map(move |c| (f, c)));
        let (f, clause) = all.nth(leaf.clause).expect("its clause");
        let (outer, mut branches) = (self.cx, Vec::new());
        for &(_, cx, tm) in met {
            (self.cx, self.face) = (cx, self.el.faces_since(outer, cx));
            let (face, m) = (self.face, &mut *self.el.m);
            let new = |m: &Machine, l| {
                m.entry_at(cx.k, l) == Entry::Fixed
                    && (l >= outer.depth() || m.entry_at(outer.k, l) != Entry::Fixed)
            };
            let mut map = Vec::from_iter(
                (m.cube_levels(cx.k))
                    .filter(|&l| new(m, l))
                    .map(|l| (l, m.at_level(cx.k.env, l))),
            );
            let assumed = m.substitution(&mut map, Held::NONE);
            let (fixed, assumed) = (m.entries(assumed).count(), m.clause(assumed));
            let args = self
                .arguments(call, tm)?
                .args
                .iter()
                .map(|it| (it.value.val, it.ty.val))
                .collect();
            branches.push(Branch {
                cx: self.cx,
                face,
                assumed,
                fixed,
                tm,
                met: cx,
                args,
            });
        }
        // (a branch that lies within another is no branch of its own; it fixes more)
        let within = |m: &mut Machine, a: &Branch, b: &Branch| {
            b.fixed < a.fixed && m.entails(a.assumed, b.assumed) && !m.entails(b.assumed, a.assumed)
        };
        let own = Vec::from_iter(
            branches
                .iter()
                .filter(|a| !branches.iter().any(|b| within(self.el.m, a, b))),
        );
        let outside = (0..self.base).map(|l| self.el.m.at_level(outer.k.env, l));
        let outside = Barred::of(
            self.el.m,
            outside.filter(|x| x.tag() <= Tag::Dim && x.flags() != 0),
        );
        let moves = own
            .iter()
            .any(|it| Walk::new(self.el.m, &mut self.el.matches.reach, &outside).names(it.assumed));
        for j in (0..call.args.len()).filter(|&j| matches!(call.args[j], CallArg::Blank)) {
            let told = Vec::from_iter(own.iter().filter(|it| self.el.is_told(it.tm, j)));
            let solved = told
                .into_iter()
                .map(|&it| (it, (self.el.m.open(it.args[j].0), it.args[j].1)));
            let solved = Vec::from_iter(solved);
            let solved = Vec::from_iter(
                solved
                    .into_iter()
                    .filter(|it| self.kind(it.1.0) != Some(Kind::Blank) && it.1.0 != Val::DEAD),
            );
            // (what hangs on a hole is not forced yet)
            let waits = |it: &(_, Typed)| self.el.m.open_in(it.1.0) == Open::Terms;
            if solved.is_empty() || self.el.sketch && solved.iter().any(waits) {
                continue;
            }
            // (nor is what hangs on a blank that went with a tactic's entry)
            if solved.iter().any(|it| self.holds_what_is_gone(it.0, j)) {
                continue;
            }
            // (behind all that is matched no node reads its text)
            let plain = |c: &Clause<K>| {
                c.body == Body::Term
                    && (j..call.args.len()).all(|k| rec::names_beneath(f, c, k).is_none())
            };
            let data =
                |j: &mut Self, r: &Typed| j.head(r.1).map(|ty| j.kind(ty) == Some(Kind::Data));
            let behind = !moves
                && leaf.block.members.len() == 1
                && f.clauses.iter().all(plain)
                && (self.in_each(&solved, data).inspect_err(|_| self.go_on()))
                    .is_ok_and(|all| !all.contains(&false));
            (self.cx, self.face) = (outer, Subst::ID);
            let at = ((f, clause, j), met[0].0, [moves, behind]);
            match self.read_a_blank(leaf, names, at, &solved, reading) {
                Err(_) if behind && self.drive.waited.is_some() => self.go_on(),
                read => read?,
            }
        }
        Ok(())
    }

    fn holds_what_is_gone(&mut self, it: &Branch, j: usize) -> bool {
        let steps = self.el.spine(it.tm).1;
        let mut plain = steps.iter().take_while(|it| matches!(it, Step::Arg(_)));
        let Some(&Step::Arg(arg)) = plain.nth(j) else {
            return false;
        };
        self.el.m.given_up_met = None;
        self.el.m.zonk(it.met.k, arg);
        self.el.m.given_up_met.take().is_some()
    }

    /// Notes the text for the blank of call `e` at column `j`. `moves`: the faces above it may; `behind`: no node reads that text.
    fn read_a_blank(
        &mut self,
        leaf: &Serving,
        names: &[LeafName<K>],
        ((f, clause, j), e, [moves, behind]): ((&Function<K>, &Clause<K>, usize), TmId, [bool; 2]),
        solved: &[(&Branch, Typed)],
        reading: &mut Reading,
    ) -> Ask<()> {
        let (outer, call) = (self.cx, &leaf.block.calls[leaf.clause][&e]);
        let label = &leaf.nodes.as_ref().expect("it has calls").label;
        let deep = label.rows.len();
        let p = (call.of == f.id)
            .then(|| label.read(self, label.columns[j]))
            .transpose()?;
        let p = p.map(|(p, ty)| (p.val, ty.map_or(Val::INTERVAL, |ty| ty.val)));
        let typed = |it: &LeafName<K>| Some((it.name, (it.value.val, it.ty?.val)));
        let mut names = Vec::from_iter(names.iter().filter_map(typed));
        let tree = self.el.tree;
        names.sort_by_key(|it| super::pats::var(tree, it.0).map(|x| tree[x].slot));
        let stays = |j: &mut Self, &r: &Typed| match p {
            Some(p) => j.equal(r, p),
            None => j.head(r.1).map(|ty| {
                use View::*;
                matches!(
                    j.el.m.view(ty),
                    Type(_) | Pi(..) | Ext(..) | Record(..) | RecTy(..)
                )
            }),
        };
        if !self.in_each(solved, stays)?.contains(&false) {
            reading.note((e, j as u32), CallArg::Blank, Vec::new());
            return Ok(());
        }
        let (mut shaped, mut apart) = (None, false);
        if let Some(p) = p {
            let beneath = rec::names_beneath(f, clause, j);
            names.retain(|it| beneath.iter().flatten().any(|x| *x == it.0));
            let all = self.in_each(solved, |judge, &r| {
                judge.by_its_shape((f, clause, j), r, p, deep)
            })?;
            let alike = |it: &Option<_>| matches!((it, &all[0]), (Some(a), Some(b)) if same(a, b));
            shaped = all[0].clone().filter(|_| all.iter().all(alike));
            // (at a name, one reading that is apart from it moves the argument for all)
            if beneath.is_none() {
                (shaped, apart) = (all.iter().flatten().next().cloned(), true);
            }
        }
        // (the refusal is that of the first case in which the blank does not stay)
        let before = reading.texts.get(&(e, j as u32));
        let refused = reading.first.blank_of_a_call == Some((e, j as u32))
            && matches!(before, None | Some(CallArg::Blank));
        let lasts = match (p, &shaped) {
            (Some(p), Some(_)) if !apart && refused => !self
                .in_each(solved, |j, &r| j.apart(r, p, 0))?
                .contains(&false),
            _ => shaped.is_some(),
        };
        let text = match shaped {
            Some(text) => text,
            None => self.as_text(solved, &names, deep)?,
        };
        let looked_at = p.map_or_else(|| Vec::from_iter(names.iter().map(|it| it.1)), |p| vec![p]);
        let fixed = |j: &mut Self, &r: &Typed| {
            Ok(j.out_of_reach(&leaf.recursion, &[&looked_at[..], &[r]].concat()))
        };
        let stable = !moves && (lasts || !self.in_each(solved, fixed)?.contains(&false));
        if !stable && behind {
            return Ok(());
        }
        if !stable {
            let member = &leaf.block.members[call.of.0 as usize];
            let left_out = member.columns[j].map_or(Thing::None, |it| Thing::Label(it.0, it.1));
            let (at, of) = (self.el.tree.at(e), Thing::Decl(member.decl));
            let it = Aside::BlankIsNotFixed(at, of, left_out, j as u32 + 1);
            reading.first = reading.first.clone().aside(it);
        }
        // (a case may have one value for two parts, and has taken the first)
        let (mut written, mut near) = (Vec::new(), Vec::new());
        (self.cx, self.face) = (outer, Subst::ID);
        let left = reading.copied.get(&(e, j as u32)).map(|it| &it.1);
        match p {
            _ if leaf.case.is_empty() || apart || left.is_some_and(Vec::is_empty) => {}
            Some(p) => self.parts_written((f, clause, j), p, &mut Vec::new(), &mut written)?,
            None => written.extend(names.iter().map(|it| (CallArg::Variable(it.0, 0), it.1))),
        }
        written.retain(|it| left.is_none_or(|all| all.iter().any(|x| same(&x.0, &it.0))));
        for (text, it) in written {
            let fits = !(self.in_each(solved, |j, &r| j.equal(r, it))?).contains(&false);
            let apart = |j: &mut Self, &r: &Typed| j.apart(r, it, deep);
            if fits || lasts && self.in_each(solved, apart)?.contains(&false) {
                near.push((text, fits));
            }
        }
        reading.note((e, j as u32), text, near);
        reading.unstable |= !stable;
        Ok(())
    }

    fn equal(&mut self, a: Typed, b: Typed) -> Ask<bool> {
        Ok(match b.1 {
            Val::INTERVAL => self.amb(a.0) == self.amb(b.0),
            ty => self.converts(None, a.1, ty)? && self.converts(Some(ty), a.0, b.0)?,
        })
    }

    /// Of a value at a data type whose head is a point constructor: that, and the fields.
    fn taken_apart(&mut self, (v, ty): Typed) -> Ask<Option<(ConId, Vec<Typed>)>> {
        let (v, ty) = (self.head(v)?, self.head(ty)?);
        if self.kind(ty) != Some(Kind::Data) || v.neutral() || v.tag() == Tag::Obj {
            return Ok(None);
        }
        let (c, fields) = self.el.m.as_con(v).expect("a constructor");
        let fields = self.fields_at(c, ty, &fields.to_vec());
        Ok(Some((
            c,
            fields.iter().map(|it| (it.value.val, it.ty.val)).collect(),
        )))
    }

    /// The recursive fields that take no argument.
    fn parts_of(&mut self, c: ConId) -> impl Iterator<Item = usize> + use<> {
        let recs = self.el.m.con_of(c).3.recs.iter().enumerate();
        Vec::from_iter(
            recs.filter(|it| it.1.as_ref().is_some_and(|r| r.doms == 0))
                .map(|it| it.0),
        )
        .into_iter()
    }

    fn apart(&mut self, a: Typed, b: Typed, deep: usize) -> Ask<bool> {
        self.el.m.meter.probe();
        self.el.m.meter.tick_steps(A_PART);
        if a == b {
            return Ok(false);
        }
        let variable = |j: &mut Self, it: Typed| -> Ask<_> {
            let (v, ty) = (j.head(it.0)?, j.head(it.1)?);
            let own =
                v.tag() == Tag::Var && j.el.m.aux(v) >= j.base && j.kind(ty) == Some(Kind::Data);
            Ok(own.then(|| j.el.m.aux(v)))
        };
        let (x, y) = (variable(self, a)?, variable(self, b)?);
        Ok(match (self.taken_apart(a)?, self.taken_apart(b)?) {
            (Some((c, xs)), Some((d, ys))) if c == d => {
                for k in self.parts_of(c).filter(|_| deep > 0) {
                    if self.apart(xs[k], ys[k], deep - 1)? {
                        return Ok(true);
                    }
                }
                false
            }
            (Some(_), Some(_)) => true,
            (Some(_), None) => y.is_some(),
            (None, Some(_)) => x.is_some(),
            (None, None) => x.is_some() && y.is_some() && x != y,
        })
    }

    /// The proper parts of `p` for which the clause has a text, in the same order.
    fn parts_written(
        &mut self,
        (f, clause, j): (&Function<K>, &Clause<K>, usize),
        p: Typed,
        way: &mut Vec<(ConId, usize)>,
        all: &mut Vec<(CallArg<K>, Typed)>,
    ) -> Ask<()> {
        self.el.m.meter.probe();
        let Some((c, fields)) = self.taken_apart(p)? else {
            return Ok(());
        };
        let declared = self.facts_by(c)?;
        let decl = declared.con(c).expect("a constructor of its own type").1;
        for k in self.parts_of(c) {
            way.push((c, decl.fields[..k].iter().filter(|it| !it.implicit).count()));
            if let Some(text) = rec::part_written(f, clause, j, way) {
                let text = written_again(&self.el.m.meter, text);
                all.extend((!matches!(text, CallArg::Blank)).then_some((text, fields[k])));
                self.parts_written((f, clause, j), fields[k], way, all)?;
            }
            way.pop();
        }
        Ok(())
    }

    /// The first proper part of `p` that is not apart from `r`, with the way to it.
    fn first_part_like(
        &mut self,
        r: Typed,
        p: Typed,
        way: &mut Vec<(ConId, usize)>,
        deep: usize,
    ) -> Ask<Option<Typed>> {
        self.el.m.meter.probe();
        // (as it stands at the leaf)
        let face = std::mem::replace(&mut self.face, Subst::ID);
        let whole = self.taken_apart(p);
        self.face = face;
        let Some((c, fields)) = whole?.filter(|_| deep > 0) else {
            return Ok(None);
        };
        let declared = self.facts_by(c)?;
        let decl = declared.con(c).expect("a constructor of its own type").1;
        for k in self.parts_of(c) {
            way.push((c, decl.fields[..k].iter().filter(|it| !it.implicit).count()));
            if !self.apart(r, fields[k], deep)? {
                return Ok(Some(fields[k]));
            }
            if let found @ Some(_) = self.first_part_like(r, fields[k], way, deep - 1)? {
                return Ok(found);
            }
            way.pop();
        }
        Ok(None)
    }

    fn by_its_shape(
        &mut self,
        (f, clause, j): (&Function<K>, &Clause<K>, usize),
        r: Typed,
        p: Typed,
        deep: usize,
    ) -> Ask<Option<CallArg<K>>> {
        if rec::names_beneath(f, clause, j).is_none() {
            return Ok(self.apart(r, p, deep)?.then_some(CallArg::Other));
        }
        let mut way = Vec::new();
        Ok(match self.first_part_like(r, p, &mut way, deep)? {
            Some(part) if self.equal(r, part)? => {
                let again = |p| match written_again(&self.el.m.meter, p) {
                    CallArg::Blank => CallArg::Other,
                    text => text,
                };
                Some(rec::part_written(f, clause, j, &way).map_or(CallArg::Other, again))
            }
            _ => None,
        })
    }

    fn as_text(
        &mut self,
        all: &[(&Branch, Typed)],
        names: &[(PatVar, Typed)],
        deep: usize,
    ) -> Ask<CallArg<K>> {
        self.el.m.meter.probe();
        self.el.m.meter.tick_steps(A_PART);
        for &(name, it) in names {
            if !self.in_each(all, |j, &r| j.equal(r, it))?.contains(&false) {
                return Ok(CallArg::Variable(name, 0));
            }
        }
        let heads = self
            .in_each(all, |j, &r| j.taken_apart(r))?
            .into_iter()
            .collect::<Option<Vec<_>>>();
        let Some(heads) = heads.filter(|all| deep > 0 && all.iter().all(|it| it.0 == all[0].0))
        else {
            return Ok(CallArg::Other);
        };
        let c = heads[0].0;
        let declared = self.facts_by(c)?;
        let (mut explicit, mut named) = (Vec::new(), Vec::new());
        for (k, decl) in declared
            .con(c)
            .expect("a constructor of its own type")
            .1
            .fields
            .iter()
            .enumerate()
        {
            let fields = Vec::from_iter(all.iter().zip(&heads).map(|(it, head)| (it.0, head.1[k])));
            let text = self.as_text(&fields, names, deep - 1)?;
            match decl.implicit {
                true => named.push((vec![Some(k)], text)),
                false => explicit.push(text),
            }
        }
        let (cons, explicit, named) = (vec![c], explicit.into(), named.into());
        Ok(CallArg::Con {
            cons,
            explicit,
            named,
        })
    }

    /// No instance of Γ, of the functions in hand or of what does not unfold here moves these.
    fn out_of_reach(&mut self, recursion: &[u32], all: &[Typed]) -> bool {
        let (cx, m, looks) = (self.cx.k, &mut *self.el.m, self.el.looks);
        let mut moved = Vec::new();
        let fixed = |m: &mut antt_values::Machine, reach: &mut _, moved: &[Val], v, ty| {
            let barred = Barred::of(m, moved.iter().copied()).and_constants(looks);
            Walk::new(m, reach, &barred).if_any(cx, v, ty).is_some()
        };
        for l in 0..cx.depth {
            let (x, ty) = (m.at_level(cx.env, l), m.type_at(cx, l));
            match m.entry_at(cx, l) {
                Entry::Var
                    if l < self.base
                        || recursion.contains(&l)
                        || !fixed(m, &mut self.el.matches.reach, &moved, ty, None) =>
                {
                    moved.push(x)
                }
                Entry::Dim | Entry::Cof if l < self.base => moved.push(x),
                _ => {}
            }
        }
        all.iter().all(|&(v, ty)| {
            if m.open_in(v).max(m.open_in(ty)) != Open::Nothing {
                return false;
            }
            let (v, ty) = (m.subst(v, self.face), m.subst(ty, self.face));
            let reach = &mut self.el.matches.reach;
            fixed(m, reach, &moved, ty, None) && fixed(m, reach, &moved, v, Some(ty))
        })
    }
}
