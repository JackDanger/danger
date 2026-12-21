// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A reading that keeps a value's sharing: what it meets again, at whatever depth, is bound once by a `let`, as high as the binders that it mentions allow, with no face between.

use super::read::{At, How, Q, Reader, Unfolding, Written};
use crate::hash::{Map, Set};
use antt_terms::syntax::{Ix, MetaId, Tm, TmId};
use antt_values::{Kind, Lenv, Tag, Val, View};
use std::cell::RefCell;
use std::rc::Rc;

/// The fewest nodes that a term is written as if it gets a name.
const LEAST: u64 = 16;
/// The most terms that are kept for one value.
const MOST_ENTRIES: usize = 4;
/// The most steps that the reading of a `let`'s type may take.
const MOST_STEPS_FOR_A_TYPE: u64 = 65_536;

/// A set of levels.
type Levels = Rc<Vec<u64>>;

/// A position that the reading is in.
struct Entered {
    number: u32,
    depth: u32,
    face: u32,
    /// the first of the positions above under the same faces
    same_face_from: usize,
    wants: Vec<Shared>,
    /// the positions above at which terms are bound that have placeholders here, lowest first
    needs: Vec<u32>,
}

/// A term that is to be bound, as it stands at its first place.
#[derive(Clone, Copy)]
struct Shared {
    term: TmId,
    ty: TmId,
    /// what stands at its other places: a variable with an index that no context is deep enough for
    stands: TmId,
    /// a term that holds another has the higher number
    done: u32,
    /// how many more binders the first place stands under than the `let`
    lift: u32,
}

#[derive(Clone)]
struct Met {
    q: Q,
    face: u32,
    place: Option<Val>,
    term: TmId,
    number: u32,
    done: u32,
    needs: Rc<[u32]>,
    /// once it has been asked for again: how it is bound, and the highest level that it or its type mentions
    asked: Option<Option<(Shared, Option<u32>)>>,
}

#[derive(Default)]
struct State {
    frames: Vec<Entered>,
    counts: [u32; 3],
    met: Map<Val, Vec<Met>>,
    sizes: Map<TmId, u64>,
    mentioned: Map<TmId, Levels>,
    wanted: Set<(u32, TmId)>,
    /// by the term of the position and its depth
    bound: Map<(TmId, u32), Vec<Shared>>,
}

pub(crate) struct Sharing {
    /// false where the whole is a function or record type: then such types get no names
    formers: bool,
    /// for what is no position: the own arguments of an eliminator
    pub(super) plain: Written,
    state: RefCell<State>,
}

impl Reader<'_, '_> {
    /// `v`, a type or a term of the type `ty`, with calls folded.
    pub(crate) fn quote_sharing(
        &mut self,
        q: Q,
        (ty, v): (Option<Val>, Val),
        solved_except: Option<&[MetaId]>,
    ) -> TmId {
        let (plain, state) = Default::default();
        let whole = self.force(v).v;
        let formers = !matches!(self.m.view(whole), View::Pi(..) | View::RecTy(..));
        let sharing = Sharing {
            formers,
            plain,
            state,
        };
        let how = How {
            sharing: Some(&sharing),
            solved_except,
            ..Unfolding::Nothing.into()
        };
        let t = self.quote_at_how(q, &ty.map_or(At::Unknown, At::Type), v, how);
        let at = sharing.state.into_inner().bound;
        if at.is_empty() {
            return t;
        }
        let (levels, bound, ways, written) = Default::default();
        let mut binding = Binding {
            at,
            base: q.lvl,
            levels,
            out: 0,
            bound,
            way: 0,
            ways,
            written,
        };
        binding.go(self, t)
    }

    fn typed_by_itself(&self, v: Val) -> bool {
        !matches!(v.tag(), Tag::Con | Tag::Rec | Tag::Lam)
            && !matches!(
                self.m.kind_of(v),
                Some(Kind::ExtLam | Kind::InS | Kind::VIn | Kind::Box | Kind::PathCon)
            )
    }

    /// How many nodes `t` has as a tree.
    fn size(&mut self, t: TmId, known: &mut Map<TmId, u64>) -> u64 {
        if let Some(&n) = known.get(&t) {
            return n;
        }
        self.m.deeper();
        let parts = self.ts.children(t).into_iter();
        let n = parts.fold(1u64, |n, it| n.saturating_add(self.size(it, known)));
        known.insert(t, n);
        n
    }

    fn mentions(&mut self, t: TmId, depth: u32, known: &Map<TmId, Levels>) -> Vec<u64> {
        let (mut work, mut seen) = (vec![(t, 0)], antt_values::Set::default());
        let mut found = vec![0u64; depth as usize / 64 + 1];
        while let Some((t, under)) = work.pop() {
            match (known.get(&t), self.ts.get(t)) {
                _ if !seen.insert((t, under)) => {}
                (Some(known), _) => found
                    .iter_mut()
                    .zip(known.iter())
                    .for_each(|(a, b)| *a |= b),
                (_, Tm::Var(Ix(i))) if i < under => {}
                (_, Tm::Var(Ix(i))) => {
                    let level = depth - 1 - (i - under);
                    found[level as usize / 64] |= 1 << (level % 64);
                }
                _ => self.ts.push_children_under(t, under, &mut work),
            }
            self.step();
        }
        // (what is known of a part may hold binders of `t` itself)
        found[depth as usize / 64] &= (1 << (depth % 64)) - 1;
        found
    }

    /// One position: its term is read unless what was read before serves.
    #[inline(never)]
    pub(super) fn at_a_position(
        &mut self,
        q: Q,
        at: &At<'_>,
        v: Val,
        unf: How<'_>,
        all: &Sharing,
    ) -> TmId {
        let w = self.read_through(v, unf).v;
        if w.tag() <= Tag::Lit || w.tag() == Tag::Var {
            return self.quote_at_how(
                q,
                at,
                w,
                How {
                    sharing: None,
                    ..unf
                },
            );
        }
        let itself = self.typed_by_itself(w);
        let mut place = if itself { None } else { self.type_at(at) };
        // (a constructor of a data type with no parameter, level or index has one type)
        if let (None, View::Con(c, _)) = (place, self.m.view(w))
            && let (d, data, con, _) = self.m.con_of(c)
            && data.params.len() + data.levels as usize + con.indices.len() == 0
        {
            place = Some(self.m.data_value(d, con.sort, Lenv::NONE, &[]));
        }
        let face = self.face.0;
        let number = {
            let state = &mut *all.state.borrow_mut();
            state.counts[0] += 1;
            let same = state.frames.last().filter(|above| above.face == face);
            let same_face_from = same.map_or(state.frames.len(), |it| it.same_face_from);
            let (number, depth, wants, needs) = (state.counts[0], q.lvl, Vec::new(), Vec::new());
            state.frames.push(Entered {
                number,
                depth,
                face,
                same_face_from,
                wants,
                needs,
            });
            number
        };
        let served = self.met_before(q, (w, place, itself), all);
        let here = place.map_or(*at, At::Type);
        let t = served.unwrap_or_else(|| {
            self.quote_at_how(
                q,
                &here,
                w,
                How {
                    in_position: true,
                    ..unf
                },
            )
        });
        let place = place.or_else(|| served.is_none().then(|| self.lazy_type(at)).flatten());
        let state = &mut *all.state.borrow_mut();
        let frame = state.frames.pop().expect("pushed above");
        needs_too(state, &frame.needs);
        if !frame.wants.is_empty() {
            state
                .bound
                .entry((t, q.lvl))
                .or_default()
                .extend(frame.wants);
        }
        if served.is_none() {
            state.counts[1] += 1;
            if self.size(t, &mut state.sizes) >= LEAST {
                let mentions = self.mentions(t, q.lvl, &state.mentioned);
                state.mentioned.insert(t, mentions.into());
            }
            let (done, needs, asked) = (state.counts[1], frame.needs.into(), None);
            let rows = state.met.entry(w).or_default();
            if rows.len() == MOST_ENTRIES {
                rows.remove(0);
            }
            rows.push(Met {
                q,
                face,
                place,
                term: t,
                number,
                done,
                needs,
                asked,
            });
        }
        t
    }

    /// The type of an argument's place.
    fn lazy_type(&mut self, at: &At<'_>) -> Option<Val> {
        matches!(at, At::Arg(..) | At::Type(_))
            .then(|| self.type_at(at))
            .flatten()
    }

    fn met_before(
        &mut self,
        q: Q,
        (w, place, itself): (Val, Option<Val>, bool),
        all: &Sharing,
    ) -> Option<TmId> {
        let (rows, face) = (all.state.borrow().met.get(&w)?.clone(), self.face.0);
        let fits = |r: &mut Self, it: &Met| {
            itself
                || it.place.zip(place).is_some_and(|(a, b)| {
                    let [a, b] = [a, b].map(|ty| r.solved(ty));
                    a == b || r.m.conv_ty(q.lvl.max(it.q.lvl) as usize, a, b)
                })
        };
        for (k, it) in rows.iter().enumerate() {
            self.step();
            // the lowest position above both places
            let above = |state: &State| state.frames.partition_point(|f| f.number < it.number);
            let lowest = above(&all.state.borrow()).checked_sub(1);
            let Some(lowest) = lowest.filter(|&at| all.state.borrow().frames[at].face == face)
            else {
                continue;
            };
            let asked = it.asked.unwrap_or_else(|| {
                let own = w.neutral().then(|| self.m.type_of(w).some()).flatten();
                let long = all
                    .state
                    .borrow()
                    .sizes
                    .get(&it.term)
                    .is_some_and(|it| *it >= 256);
                let former =
                    long && all.formers && matches!(self.m.view(w), View::Pi(..) | View::RecTy(..));
                let universe = match former.then(|| self.m.sort_of(it.q.lvl, w)) {
                    Some(antt_values::Sort::Kan(l)) => Some(self.m.universe_at(l)),
                    _ => None,
                };
                let types = [own, it.place, universe].into_iter().flatten();
                let asked = { types }.find_map(|ty| self.bound_at(it, ty, all));
                all.state.borrow_mut().met.get_mut(&w).expect("found above")[k].asked = Some(asked);
                asked
            });
            let Some((shared, top)) = asked.filter(|_| it.face == face) else {
                continue;
            };
            let under_all = |f: &Entered| top.is_some_and(|top| f.depth <= top);
            let at = (all.state.borrow().frames.partition_point(under_all))
                .max(all.state.borrow().frames[lowest].same_face_from);
            if at > lowest || !fits(self, it) {
                continue;
            }
            let state = &mut *all.state.borrow_mut();
            let (number, lift) = (state.frames[at].number, it.q.lvl - state.frames[at].depth);
            if state.wanted.insert((number, it.term)) {
                state.frames[at].wants.push(Shared { lift, ..shared });
            }
            needs_too(state, &[number]);
            return Some(shared.stands);
        }
        // (what gets no name stands at both places, if what it names is bound above this one)
        let same = rows.iter().rev().find(|it| {
            let in_reach = |n| {
                all.state
                    .borrow()
                    .frames
                    .binary_search_by_key(n, |f| f.number)
                    .is_ok()
            };
            (it.q.lvl, it.face) == (q.lvl, face)
                && (itself || it.place == place)
                && it.needs.last().is_none_or(in_reach)
        })?;
        needs_too(&mut all.state.borrow_mut(), &same.needs);
        Some(same.term)
    }

    /// How the term is bound at this type: not if it is small, or no larger than the type.
    fn bound_at(&mut self, it: &Met, ty: Val, all: &Sharing) -> Option<(Shared, Option<u32>)> {
        let state = &mut *all.state.borrow_mut();
        let mut mentions = (**state.mentioned.get(&it.term)?).clone();
        let size = state.sizes[&it.term];
        let most = size.saturating_mul(4).min(MOST_STEPS_FOR_A_TYPE);
        let q = it.q.until(self.steps() + most);
        let mut read = self.quote_as_a_graph(q, ty, Unfolding::Nothing.into());
        // (a type may share what the term shares)
        if self.steps() <= q.until && size >= 256 && self.size(read, &mut state.sizes) > most {
            read = self.within(most, |r| r.quote_sharing(it.q, (None, ty), None))?;
        } else if self.steps() > q.until {
            return None;
        }
        (self.size(read, &mut state.sizes) < size).then_some(())?;
        let its = self.mentions(read, it.q.lvl, &state.mentioned);
        mentions.iter_mut().zip(its).for_each(|(a, b)| *a |= b);
        let top = mentions.iter().rposition(|&it| it != 0);
        let top = top.map(|k| 64 * k as u32 + mentions[k].ilog2());
        let stands = self.ts.add(Tm::Var(Ix(u32::MAX - state.counts[2])));
        state.counts[2] += 1;
        state.mentioned.insert(stands, mentions.into());
        Some((
            Shared {
                term: it.term,
                ty: read,
                stands,
                done: it.done,
                lift: 0,
            },
            top,
        ))
    }
}

fn needs_too(state: &mut State, positions: &[u32]) {
    let Some(here) = state.frames.last_mut() else {
        return;
    };
    for p in positions.iter().filter(|p| **p < here.number) {
        if let Err(at) = here.needs.binary_search(p) {
            here.needs.insert(at, *p);
        }
    }
}

/// Lays the `let`s.
struct Binding {
    at: Map<(TmId, u32), Vec<Shared>>,
    base: u32,
    /// Of each binder on the way, outermost first: how many stand above it in what is written. `None`: it is not written, since what is being written is bound above it.
    levels: Vec<Option<u32>>,
    /// how many stand above here in what is written
    out: u32,
    /// of each term bound on the way, and of what stands for it: how many stand above its `let`
    bound: Map<TmId, u32>,
    /// a number for the way to here, which decides what is written for a term; by the way before its last step and that step
    way: usize,
    ways: Map<(usize, Option<Result<TmId, u32>>), usize>,
    written: Map<(TmId, usize), TmId>,
}

impl Binding {
    fn step(&mut self, step: Option<Result<TmId, u32>>) {
        let next = self.ways.len() + 1;
        self.way = *self.ways.entry((self.way, step)).or_insert(next);
    }

    fn go(&mut self, r: &mut Reader<'_, '_>, t: TmId) -> TmId {
        let (ts, under) = (r.ts, self.levels.len() as u32);
        if let Some(&level) = self.bound.get(&t) {
            return ts.add(Tm::Var(Ix(self.out - level - 1)));
        }
        if let Tm::Var(Ix(i)) = ts.get(t) {
            return ts.add(Tm::Var(Ix(match under.checked_sub(1 + i) {
                Some(binder) => self.out - 1 - self.levels[binder as usize].expect("it is written"),
                None => i - under + self.out,
            })));
        }
        if let Some(&written) = self.written.get(&(t, self.way)) {
            return written;
        }
        r.step();
        let here = self
            .at
            .get(&(t, self.base + under))
            .into_iter()
            .flatten()
            .copied();
        let mut here =
            Vec::from_iter(here.filter(|x| x.term != t && !self.bound.contains_key(&x.term)));
        here.sort_by_key(|x| x.done);
        let (mut lets, outside) = (Vec::new(), self.way);
        for x in &here {
            let before = self.way;
            self.levels
                .extend(std::iter::repeat_n(None, x.lift as usize));
            self.step(Some(Err(x.lift)));
            lets.push((self.go(r, x.ty), self.go(r, x.term)));
            self.way = before;
            self.step(Some(Ok(x.term)));
            self.levels.truncate(under as usize);
            self.bound
                .extend([(x.term, self.out), (x.stands, self.out)]);
            self.out += 1;
        }
        let parts = Vec::from_iter(ts.children_under(t).into_iter().map(|(part, more)| {
            let before = self.way;
            for _ in 0..more {
                self.levels.push(Some(self.out));
                self.out += 1;
                self.step(None);
            }
            let part = self.go(r, part);
            (self.way, self.out) = (before, self.out - more);
            self.levels.truncate(under as usize);
            part
        }));
        self.way = outside;
        for x in &here {
            self.bound.remove(&x.term);
            self.bound.remove(&x.stands);
        }
        self.out -= here.len() as u32;
        let body = if parts.is_empty() {
            t
        } else {
            ts.rebuild(t, &parts)
        };
        let bind = |body, (ty, term)| ts.add(Tm::Let(ts.name("s"), ty, term, body));
        let written = lets.into_iter().rfold(body, bind);
        self.written.insert((t, self.way), written);
        written
    }
}
