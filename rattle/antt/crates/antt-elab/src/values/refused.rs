// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The way to the judgment at which conversion answers "different". Each judgment that does not hold comes down
//! to others, in order, of which the first that does not hold is the next.

use super::read::{At, Frame, METAS, Q, Reader, Spine, Unfolding};
use antt_terms::syntax::DefId;
use antt_values::{FIELDS, Kind, Machine, Name, Run, Tag, Val, View};

/// The most nodes of a side that is short.
pub(crate) const SHORT: usize = 200;

#[derive(Clone)]
pub(crate) struct Pair {
    /// how many variables were bound on the way, and the place after the last of them in `Reader::bound`
    bound: [u32; 2],
    /// one of them is of the cube, or a face was assumed
    pub(crate) in_the_cube: bool,
    /// what differs at a metavariable alone is passed over
    past_metas: bool,
    /// only whether there is another difference is asked
    asked: bool,
    /// `NONE`: two types
    pub(crate) ty: Val,
    pub(crate) sides: [Val; 2],
}

impl Pair {
    pub(crate) fn new(ty: Val, sides: [Val; 2]) -> Pair {
        let (bound, in_the_cube, past_metas, asked) = Default::default();
        Pair {
            bound,
            in_the_cube,
            past_metas,
            asked,
            ty,
            sides,
        }
    }

    fn at(&self, ty: Val, sides: [Val; 2]) -> Pair {
        Pair {
            ty,
            sides,
            ..self.clone()
        }
    }
}

impl<'h> Reader<'_, 'h> {
    fn differ(&mut self, depth: u32, it: &Pair) -> bool {
        !self.m.conv(
            (depth + it.bound[0]) as usize,
            it.ty,
            it.sides[0],
            it.sides[1],
        )
    }

    /// An elimination that waits, or a value stuck on one. Two such are compared by code that no author wrote.
    pub(crate) fn waits_to_eliminate(&mut self, mut v: Val) -> bool {
        while v.stuck() {
            v = match self.m.kind(v) {
                Kind::Elim | Kind::StuckHCom => return true,
                Kind::StuckCoe | Kind::StuckTCoe => self.m.force(self.m.part(v, 3)),
                _ if self.m.is_frame(v) => self.m.open(self.m.part(v, 0)),
                _ => return false,
            };
        }
        false
    }

    /// The judgments from `first` down, with their sides in head form; none, if it holds.
    pub(crate) fn way_to_the_refusal(&mut self, depth: u32, first: Pair) -> Vec<Pair> {
        let (mut way, mut next) = (Vec::new(), self.differ(depth, &first).then_some(first));
        while let Some(mut it) = next {
            self.in_head_form(&mut it);
            next = self.below(depth, &it);
            way.push(it);
        }
        way
    }

    fn in_head_form(&mut self, it: &mut Pair) {
        self.step();
        it.ty = self.m.force(it.ty);
        let eta = match self.m.view(it.ty) {
            View::Pi(..) | View::Ext(..) => true,
            View::RecTy(..) | View::Record(..) => !it.sides.iter().all(|&v| self.force(v).glued),
            _ => false,
        };
        it.sides = it.sides.map(|v| {
            if eta {
                self.force(v).v
            } else {
                self.m.force(v)
            }
        });
    }

    /// Of a long judgment that does not hold, the first short one on the way to a difference at no metavariable, or else the last, of those that name nothing that was bound on the way.
    /// `most`: the nodes of a short side. `computed`: the last is the one at which they part, with a long side in head form.
    pub(crate) fn a_short_part(
        &mut self,
        depth: u32,
        first: Pair,
        (most, computed): (usize, bool),
    ) -> Option<Pair> {
        let read = |r: &mut Self, it: &Pair, most| {
            let under = it.bound[0];
            let until = r.steps() + 64 * SHORT as u64;
            let both = (it.sides).map(|v| {
                r.quote_as_a_graph(
                    Q::new(depth + under).until(until),
                    v,
                    Unfolding::Nothing.into(),
                )
            });
            let outside = |&t: &_| !crate::elab::names_a_variable(r.ts, t, under);
            let short = |&t: &_| crate::elab::termmap::size_at_most(r.ts, t, most).is_some();
            (r.steps() <= until && both.iter().all(outside)).then(|| both.iter().all(short))
        };
        (read(self, &first, most) != Some(true)).then_some(())?;
        let (mut it, mut last) = (
            Pair {
                past_metas: true,
                ..first
            },
            None,
        );
        loop {
            let (sides, heads) = (it.sides, it.sides.map(|v| self.m.force(v)));
            let next = match it.ty != Val::NONE && heads.iter().all(|v| v.stuck()) {
                true => {
                    let [x, y] = heads.map(|v| self.spine(v));
                    self.between_spines(depth, &it, &x, &y)
                }
                false => {
                    self.in_head_form(&mut it);
                    self.below(depth, &it)
                }
            };
            let Some(next) = next.filter(|it| !it.in_the_cube) else {
                let mut there = Pair { sides: heads, ..it };
                for k in (0..2).filter(|_| computed) {
                    if read(self, &there.at(there.ty, [sides[k]; 2]), SHORT) == Some(true) {
                        there.sides[k] = sides[k];
                    }
                }
                return (computed && read(self, &there, most).is_some())
                    .then_some(there)
                    .or(last);
            };
            match read(self, &next, most) {
                Some(true) => return Some(next),
                Some(false) => last = Some(next.clone()),
                None => {}
            }
            it = next;
        }
    }

    fn ends_at_a_metavariable(&mut self, depth: u32, it: &Pair) -> bool {
        self.m.meter.probe();
        if !self.differ(depth, it) {
            return true;
        }
        let mut it = Pair {
            asked: true,
            ..it.clone()
        };
        loop {
            self.in_head_form(&mut it);
            match self.below(depth, &it) {
                // (`first_of` has found a part that ends elsewhere)
                Some(next) if !next.past_metas => return false,
                Some(next) => it = next,
                None => break,
            }
        }
        // (parts differ, and each of them ends so)
        if self
            .below(
                depth,
                &Pair {
                    past_metas: false,
                    ..it.clone()
                },
            )
            .is_some()
        {
            return true;
        }
        let open = |v: Val| {
            let head = v.stuck().then(|| self.spine(v).head);
            head.is_some_and(|it| matches!(self.m.view(it), View::Var(METAS..)))
        };
        it.sides.into_iter().any(open)
    }

    /// The first that does not hold. `sure`: one does not, so the last is not asked.
    fn first_of(&mut self, depth: u32, all: Vec<Pair>, sure: bool) -> Option<Pair> {
        let last = all.len();
        let differs = |(it, k): &(Pair, usize)| match it.past_metas {
            true => !self.ends_at_a_metavariable(depth, it),
            false => sure && *k == last || self.differ(depth, it),
        };
        let (it, _) = all.into_iter().zip(1..).find(differs)?;
        Some(Pair {
            past_metas: it.past_metas && !it.asked,
            ..it
        })
    }

    fn bind(&mut self, depth: u32, it: &mut Pair, name: Name, ty: Val) -> Val {
        let ty = self.m.force(ty);
        let x = self.m.variable(depth + it.bound[0], ty).1;
        it.in_the_cube |= x.tag() != Tag::Var;
        self.bound.push((name, ty, it.bound[1]));
        it.bound = [it.bound[0] + 1, self.bound.len() as u32];
        x
    }

    /// The variables that were bound on the way to it, with their types.
    pub(crate) fn bound_on_the_way(&self, it: &Pair) -> Vec<(Name, Val)> {
        let at = |after: u32| Some(self.bound[after.checked_sub(1)? as usize]);
        let inside_out = std::iter::successors(at(it.bound[1]), |it| at(it.2));
        let mut all = Vec::from_iter(inside_out.map(|it| (it.0, it.1)));
        all.reverse();
        all
    }

    fn dimensions(&mut self, depth: u32, it: &mut Pair, ext: Val) -> Run<'h> {
        let all = (0..self.m.binds(ext)).map(|_| self.bind(depth, it, Name(0), Val::INTERVAL));
        let all = Vec::from_iter(all);
        self.m.run_of(&all)
    }

    fn arguments(&mut self, it: &Pair, holder: Val, xs: Run<'h>, ys: Run<'h>) -> Vec<Pair> {
        let one = |(k, (x, y))| Some(it.at(self.type_at(&At::Arg(holder, k))?, [x, y]));
        (0..).zip(xs.iter().zip(ys.iter())).map_while(one).collect()
    }

    fn below(&mut self, depth: u32, it: &Pair) -> Option<Pair> {
        let (ty, [a, b], mut under) = (it.ty, it.sides, it.clone());
        let binder = |r: &Self, pi: Val| r.m.terms.binder(r.m.text_in(pi));
        let over_a_proof = |r: &mut Self, pi| {
            let dom = r.m.pi_dom(pi);
            let dom = r.m.force(dom);
            r.m.kind_of(dom) == Some(Kind::ProofSort)
        };
        match self.m.view(ty) {
            View::Pi(..) if over_a_proof(self, ty) => None,
            View::Pi(..) => {
                let (name, dom) = (binder(self, ty), self.m.pi_dom(ty));
                let x = self.bind(depth, &mut under, name, dom);
                Some(under.at(self.m.pi_cod(ty, x), [a, b].map(|f| self.m.app(f, x))))
            }
            View::Ext(..) => {
                let dims = self.dimensions(depth, &mut under, ty);
                Some(under.at(
                    self.m.family(ty, dims),
                    [a, b].map(|e| self.m.ext_app(e, dims, ty)),
                ))
            }
            View::Sub(of, ..) => Some(it.at(of, [a, b].map(|v| self.m.out_s(v)))),
            View::RecTy(..) | View::Record(..) => {
                let labels = self.m.terms.labels(self.m.labels(ty)).iter().enumerate();
                let field = |(k, &l)| {
                    it.at(
                        self.m.field_type(ty, a, k),
                        [a, b].map(|v| self.m.proj(v, l)),
                    )
                };
                let fields = labels.map(field).collect();
                self.first_of(depth, fields, true)
            }
            View::Type(_) => Some(it.at(Val::NONE, [a, b])),
            _ if a.stuck() && b.stuck() => {
                let [x, y] = [a, b].map(|v| self.spine(v));
                self.between_spines(depth, it, &x, &y)
            }
            View::Data(..) => self.between_constructors(depth, it.clone()),
            View::Nothing => match (self.m.view(a), self.m.view(b)) {
                (View::Pi(..), View::Pi(..)) => {
                    let doms = it.at(ty, [a, b].map(|pi| self.m.pi_dom(pi)));
                    if self.differ(depth, &doms) {
                        return Some(doms);
                    }
                    (!over_a_proof(self, a)).then_some(())?;
                    let x = self.bind(depth, &mut under, binder(self, a), doms.sides[0]);
                    Some(under.at(ty, [a, b].map(|pi| self.m.pi_cod(pi, x))))
                }
                (View::Ext(n, ..), View::Ext(k, ..)) if n == k => {
                    let dims = self.dimensions(depth, &mut under, a);
                    let mut all = vec![under.at(ty, [a, b].map(|it| self.m.family(it, dims)))];
                    for (k, end) in (0..dims.len()).flat_map(|k| [(k, Val::ZERO), (k, Val::ONE)]) {
                        let mut there = dims.to_vec();
                        there[k] = end;
                        let there = self.m.run_of(&there);
                        if let [Some(u), Some(w)] = [a, b].map(|it| self.m.on_a_face(it, there)) {
                            all.push(under.at(self.m.family(a, there), [u, w]));
                        }
                    }
                    self.first_of(depth, all, false)
                }
                (View::Sub(x, ..), View::Sub(y, ..)) => {
                    self.first_of(depth, vec![it.at(ty, [x, y])], false)
                }
                (View::RecTy(ours, _), View::RecTy(theirs, _)) => {
                    let [ours, theirs] = [ours, theirs].map(|it| self.m.terms.labels(it));
                    let mut earlier = Vec::new();
                    for k in (0..ours.len())
                        .take_while(|&k| ours.len() == theirs.len() && ours[k] == theirs[k])
                    {
                        let types =
                            [a, b].map(|it| self.m.entry_type(it, FIELDS, k, |_, j| earlier[j]));
                        if self.differ(depth, &under.at(ty, types)) {
                            return Some(under.at(ty, types));
                        }
                        earlier.push(self.bind(depth, &mut under, ours[k], types[0]));
                    }
                    None
                }
                (View::Data(d, s, _, xs), View::Data(e, t, _, ys)) if (d, s) == (e, t) => {
                    let all = self.arguments(it, a, xs, ys);
                    self.first_of(depth, all, false)
                }
                (View::Record(d, _, xs), View::Record(e, _, ys)) if d == e => {
                    let all = self.arguments(it, a, xs, ys);
                    self.first_of(depth, all, false)
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// A recursive field that is a constructor on both sides is no judgment of its own.
    fn between_constructors(&mut self, depth: u32, mut it: Pair) -> Option<Pair> {
        loop {
            self.step();
            let [a, b] = it.sides;
            (!(Machine::is_literal(a) && Machine::is_literal(b))).then_some(())?;
            let ((c, xs), (d, ys)) = self.m.as_con(a).zip(self.m.as_con(b))?;
            let its =
                matches!(self.m.view(it.ty), View::Data(of, ..) if of == self.m.con_ref(c).data);
            (c == d && its).then_some(())?;
            let (at, ty, info) = (self.m.con_ref(c).at, it.ty, self.m.con_of(c).3);
            let field = |k| {
                it.at(
                    self.m.entry_type(ty, at, k, |_, j| xs.get(j)),
                    [xs.get(k), ys.get(k)],
                )
            };
            let fields = Vec::from_iter((0..xs.len()).map(field));
            let next = self.first_of(depth, fields, true)?;
            if it.asked {
                return Some(next);
            }
            let k = (xs.iter().zip(ys.iter())).position(|(x, y)| [x, y] == next.sides)?;
            let sides = next.sides.map(|v| self.force(v).v);
            let plain = info.recs[k].as_ref().is_some_and(|it| it.doms == 0);
            if !plain
                || !sides
                    .iter()
                    .all(|v| matches!(v.tag(), Tag::Con | Tag::Con0))
            {
                return Some(next);
            }
            it = next.at(self.m.force(next.ty), sides);
        }
    }

    fn between_spines(&mut self, depth: u32, it: &Pair, x: &Spine, y: &Spine) -> Option<Pair> {
        let one_head = match (self.m.view(x.head), self.m.view(y.head)) {
            (View::Var(k), View::Var(l)) => k == l,
            (View::Rigid(d, lv, _), View::Rigid(e, lw, _)) => d == e && lv.levels() == lw.levels(),
            _ => false,
        };
        (one_head && x.frames.len() == y.frames.len()).then_some(())?;
        for (k, both) in x.frames.iter().zip(&y.frames).enumerate() {
            let all = match both {
                (&Frame::App(u), &Frame::App(w)) => vec![it.at(self.type_at(&x.at(k))?, [u, w])],
                (&Frame::Elim(e), &Frame::Elim(f)) => {
                    let [e, f] = [e, f].map(|it| self.eliminator(it));
                    let [xs, ys] = [e, f].map(|it| self.m.parts(it).from(2));
                    self.arguments(it, e, xs, ys)
                }
                (Frame::Proj(f), Frame::Proj(g)) if f == g => continue,
                (&Frame::ExtApp(e), &Frame::ExtApp(f))
                    if self.m.parts(e).from(1).same(self.m.parts(f).from(1)) =>
                {
                    continue;
                }
                _ => return None,
            };
            if let found @ Some(_) = self.first_of(depth, all, false) {
                return found;
            }
        }
        None
    }

    /// The judgment at which two types differ, as it is shown, and the two sides at which they part; whether it is the outermost pair of eliminations that wait, with the refusal beneath them; and whether nothing on the way is
    /// stuck but on a variable, and its sides on nothing. Two types of paths are asked of their ends, of a `refl` the second end first. `natives`: the native operations.
    pub(crate) fn refused_at(
        &mut self,
        depth: u32,
        types: [Val; 2],
        natives: &[DefId],
    ) -> Option<(Pair, [Val; 2], [bool; 2])> {
        let mut way = self.way_at_an_end(depth, types).unwrap_or_default();
        if way.is_empty() {
            way = self.way_to_the_refusal(depth, Pair::new(Val::NONE, types));
        }
        let wait = |it: &Pair| it.sides.iter().all(|&v| self.waits_to_eliminate(v));
        let waits = way.iter().position(wait);
        way.truncate(waits.map_or(way.len(), |at| at + 1));
        let parted = way.last()?.sides;
        let around = |r: &mut Self| r.arithmetic_around(depth, natives, &way);
        if let Some(at) = self.within(64 * SHORT as u64, around).flatten() {
            return Some((way.swap_remove(at), parted, [false; 2]));
        }
        if waits.is_some() {
            return Some((way.pop()?, parted, [true, false]));
        }
        let mut all = way.iter().flat_map(|it| [it.ty, it.sides[0], it.sides[1]]);
        let may_open = all.any(|v| v.stuck() && self.spine(v).head.tag() != Tag::Var);
        let last = way.pop()?;
        let for_good = !may_open && !last.sides.iter().any(|&v| self.m.force(v).stuck());
        Some((last, parted, [false, for_good]))
    }

    /// Of the calls of native operations right around the last judgment, the outermost pair that differs in more than one argument. It is told whole:
    /// `a + b + 0` against `a + b` is no matter of `a + b` against `a`.
    fn arithmetic_around(&mut self, depth: u32, natives: &[DefId], way: &[Pair]) -> Option<usize> {
        let mut found = None;
        for (at, it) in way.iter().enumerate().rev().skip(1) {
            if !it.sides.iter().all(|v| v.stuck()) {
                break;
            }
            let [x, y] = it.sides.map(|v| self.spine(v));
            let heads = [&x, &y].map(|it| self.rigid(it.head));
            if !matches!(heads[0], Some((d, true)) if heads[0] == heads[1] && natives.contains(&d))
            {
                break;
            }
            let mut apart = 0;
            for (k, both) in x.frames.iter().zip(&y.frames).enumerate() {
                if let (&Frame::App(u), &Frame::App(w)) = both {
                    let ty = self.type_at(&x.at(k))?;
                    apart += self.differ(depth, &it.at(ty, [u, w])) as u32;
                }
            }
            found = (apart > 1).then_some(at).or(found);
        }
        found
    }

    fn way_at_an_end(&mut self, depth: u32, types: [Val; 2]) -> Option<Vec<Pair>> {
        let types = types.map(|it| self.m.force(it));
        (types
            .iter()
            .all(|&it| matches!(self.m.view(it), View::Ext(1, ..))))
        .then_some(())?;
        let mut at = |end| {
            let end = self.m.run_of(&[end]);
            let [a, b] = types.map(|it| self.m.on_a_face(it, end));
            Some((end, [a?, b?]))
        };
        let mut ends = [at(Val::ZERO)?, at(Val::ONE)?];
        if ends[0].1[0] == ends[1].1[0] {
            ends.reverse();
        }
        ends.into_iter().find_map(|(end, sides)| {
            let [found, ty] = types.map(|it| self.m.family(it, end));
            self.m.conv_ty(depth as usize, found, ty).then_some(())?;
            Some(self.way_to_the_refusal(depth, Pair::new(ty, sides))).filter(|it| !it.is_empty())
        })
    }

    /// The axioms and sealed constants that head the sides on the way.
    pub(crate) fn assumed_where_they_differ(&mut self, depth: u32, first: Pair) -> Vec<DefId> {
        let way = self.way_to_the_refusal(depth, first.clone());
        let head = |v| {
            let v = Some(self.m.force(v)).filter(|v| v.stuck())?;
            let head = self.spine(v).head;
            self.rigid(head).map(|it| it.0)
        };
        [first]
            .iter()
            .chain(&way)
            .flat_map(|it| it.sides)
            .filter_map(head)
            .collect()
    }
}
