// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The places at which two calls of one definition are equal if the calls are: where its body holds a parameter rigidly.

use crate::bitset::BitSet;
use crate::globals::DefId;
use crate::hash::Set;
use crate::held::Held;
use crate::kept::{WALKS, of_item};
use crate::level::FIRST_BLANK;
use crate::machine::Machine;
use crate::term::{self, Binder, Level, Levels, List, Node, Tm};
use crate::value::Val;

#[derive(Clone, Default)]
pub struct Forced {
    pub places: BitSet,
    /// those that the body holds applied, where they are first met
    pub applied: BitSet,
    /// over the definition's level parameters
    pub levels: Levels,
    /// the body shows its form, so that the call's type need not be looked at
    pub former: bool,
}

struct Walk {
    held: Held,
    params: u32,
    /// arguments beyond those that the body binds
    more: u32,
    places: BitSet,
    applied: BitSet,
    /// the parameters not yet in `places`, by index
    left: BitSet,
    /// the text goes to a place that is held applied
    handed: bool,
    levels: Vec<Level>,
    /// the level parameters that have not been found by themselves
    unmet: BitSet,
    seen: Set<(Tm, Under, bool)>,
}

impl Walk {
    /// A text under so many of the parameters is next.
    fn begins(&mut self, params: u32) {
        let left = |&x: &usize| !self.places.has(params as usize - 1 - x);
        (self.left, self.params) = ((0..params as usize).filter(left).collect(), params);
        self.seen.clear();
    }
}

/// The binders between the parameters and the place, and those of them that are no generic variables, the outermost first.
#[derive(Clone, Default, PartialEq, Eq, Hash)]
struct Under(u32, BitSet);

impl Under {
    /// `opaque`: an index under them all.
    fn more(&self, n: u32, opaque: Option<u32>) -> Under {
        let mut it = Under(self.0 + n, self.1.clone());
        if let Some(level) = opaque.and_then(|x| it.0.checked_sub(x + 1)) {
            it.1.add(level as usize);
        }
        it
    }

    fn generic(&self, x: u32) -> bool {
        x < self.0 && !self.1.has((self.0 - 1 - x) as usize)
    }
}

/// The question of `dropped_by`; below it, those of `forced_of`.
const DROPPED: u64 = u64::MAX;
/// Marks an answer whose sets are too wide for its words, and stand in a list.
const LISTED: u64 = 1 << 62;

impl<'h> Machine<'h> {
    /// Of a definition at so many arguments, where these symbols hold.
    pub fn forced_of(&mut self, d: DefId, held: Held, args: usize) -> Forced {
        let row = self.shaped(d, held);
        if row.op != 0 {
            return Forced::default();
        }
        let Some(body) = self.open_body(row, held) else {
            if self.lacks_its_body(d) {
                return Forced::default();
            }
            let (count, ty) = (self.levels_of(d), self.type_text(d));
            let levels = self.out().identity(count);
            return Forced {
                places: BitSet::first(args),
                applied: BitSet::NONE,
                levels,
                former: self.shows_read(ty),
            };
        };
        let (params, mut rest) = (self.terms.lams(body).0, body);
        // (short of a proof, the calls are compared under its face alone)
        for k in 0..params as usize * usize::from(args < params as usize) {
            match self.terms.node(rest) {
                Node::Lam(Binder::Proof(_), _) if k >= args => return Forced::default(),
                Node::Lam(_, body) => rest = body,
                _ => unreachable!(),
            }
        }
        self.walked(WALKS + (args as u64).saturating_sub(params.into()), d, held)
    }

    fn walked(&mut self, what: u64, d: DefId, held: Held) -> Forced {
        let key = [u64::from(d.0) << 31 | what & 0x7fff_ffff, held.0.into()].map(Val::nat);
        let known = self.conv.forced.get(key[0], key[1]).unwrap_or_else(|| {
            let find = |m: &mut Self, held| m.walk(what, d, held);
            let found = of_item(self, |m| m, (what, d, held), find).unwrap_or_default();
            let known = match what {
                DROPPED => Val::nat(found[0]),
                _ => self.mk_tuple(found.map(Val::nat)),
            };
            self.conv.forced.put(key[0], key[1], known);
            known
        });
        let [places, rest] = match what {
            DROPPED => [known.0 >> 1, 0],
            _ => [0, 1].map(|k| self.part(known, k).0 >> 1),
        };
        let [places, applied] = match places.checked_sub(LISTED) {
            None => [places, rest >> 33].map(BitSet::word),
            Some(list) => {
                let mut both = self.terms.list(List(list as u32)).split(|&k| k == u32::MAX);
                [0; 2].map(|_| {
                    both.next()
                        .into_iter()
                        .flatten()
                        .map(|&k| k as usize)
                        .collect()
                })
            }
        };
        Forced {
            places,
            applied,
            levels: Levels((rest >> 1) as u32),
            former: rest & 1 == 1,
        }
    }

    /// The answer to a question from `WALKS` on (kept.rs): the places; those that are held applied, the levels and `former`.
    pub(crate) fn walk(&mut self, what: u64, d: DefId, held: Held) -> [u64; 2] {
        let it = match what {
            DROPPED => self.dropped_anew(d, held),
            _ => self.forced_anew(d, held, (what - WALKS) as u32),
        };
        let rest = u64::from(it.levels.0) << 1 | u64::from(it.former);
        if let (Some(places @ ..LISTED), Some(applied @ ..0x4000_0000)) =
            (it.places.as_word(), it.applied.as_word())
        {
            return [places, applied << 33 | rest];
        }
        let both = (it.places.iter().chain([u32::MAX as usize])).chain(it.applied.iter());
        let both = self.out().list(&Vec::from_iter(both.map(|k| k as u32)));
        [LISTED + u64::from(both.0), rest]
    }

    fn forced_anew(&mut self, d: DefId, held: Held, more: u32) -> Forced {
        let row = self.def_row(d);
        let Some(body) = self.open_body(row, held) else {
            return Forced::default();
        };
        let (params, inner) = self.terms.lams(body);
        self.meter.probe();
        let mut walk = Walk {
            held,
            params,
            more,
            places: BitSet::NONE,
            applied: BitSet::NONE,
            left: BitSet::first(params as usize),
            handed: false,
            levels: Vec::new(),
            unmet: BitSet::first(self.levels_of(d) as usize),
            seen: Set::default(),
        };
        let former = self.rigid(&mut walk, inner, &Under::default(), true);
        let applied = walk.applied.clone();
        // equal arguments have equal types
        let (mut ty, mut doms) = (self.type_text(d), Vec::new());
        while let Node::Pi(dom, cod) = self.terms.node(ty) {
            doms.push((dom, cod));
            ty = cod;
        }
        // and equal calls too
        if let Some(&(_, end)) = doms.get(((params + more) as usize).wrapping_sub(1)) {
            walk.begins(params + more);
            self.rigid(&mut walk, end, &Under::default(), true);
        }
        for (k, &(dom, _)) in doms.iter().enumerate().rev() {
            if walk.places.has(k) {
                walk.begins(k as u32);
                self.rigid(&mut walk, dom, &Under::default(), true);
            }
        }
        Forced {
            places: walk.places,
            applied,
            levels: self.levels(&walk.levels),
            former,
        }
    }

    /// The level parameters that stand by themselves among these levels.
    pub fn lone_parameters(&self, ls: Levels) -> BitSet {
        let lone = (self.terms.levels(ls).iter()).filter_map(|&l| self.terms.atom(l));
        (lone.filter(|it| it.0 < FIRST_BLANK))
            .map(|it| it.0 as usize)
            .collect()
    }

    /// For each of the first `n` domains of a written function type, the earlier places on which it may rest: those that it names,
    /// and those on which they rest. All, where the text does not show that domain. They go behind what the list holds.
    pub fn places_named(&mut self, mut ty: Tm, n: usize, into: &mut Vec<BitSet>) {
        let (from, mut k) = (into.len(), 0);
        while let (true, Node::Pi(dom, cod)) = (k < n, self.terms.node(ty)) {
            let named = self.places_in(dom, k);
            self.meter.walk((k / 64 * named.len() / 8) as u64);
            into.push((named.iter()).fold(named.clone(), |all, i| all.or(&into[from + i])));
            (ty, k) = (cod, k + 1);
        }
        into.extend((k..n).map(BitSet::first));
    }

    /// Of the innermost `k` variables those that the text names, the outermost first.
    pub fn places_in(&mut self, t: Tm, k: usize) -> BitSet {
        self.variables_below(t, k).turned(k)
    }

    /// The arguments at which its body does not look, however deep it hands them on.
    pub(crate) fn dropped_by(&mut self, d: DefId, held: Held) -> BitSet {
        self.walked(DROPPED, d, held).places
    }

    fn dropped_anew(&mut self, d: DefId, held: Held) -> Forced {
        let row = self.shaped(d, held);
        let body = self.open_body(row, held).filter(|_| row.op == 0);
        let (params, inner) = body.map_or((0, Tm(0)), |body| self.terms.lams(body));
        let mut left = BitSet::first(params as usize);
        let (mut work, mut seen) = (vec![(inner, 0)], Set::default());
        while let Some((t, under)) = work.pop().filter(|_| !left.is_empty())
            && !self.of_items.is_given_up()
        {
            if !self.names_among_from(t, under, &left, 0) || !seen.insert((t, under)) {
                continue;
            }
            self.deeper();
            let (head, args) = self.terms.applied(t);
            match (self.terms.node(t), self.terms.def(head)) {
                (Node::Var(x), _) => left.remove((x - under) as usize),
                (Node::App(..), Some((other, _))) => {
                    let dropped = self.dropped_by(other, held);
                    let read = |it: &(&Tm, usize)| !dropped.has(it.1);
                    work.extend(args.iter().zip(0..).filter(read).map(|it| (*it.0, under)));
                }
                _ => work.extend(self.terms.kids(t).map(|(kid, more)| (kid, under + more))),
            }
        }
        Forced {
            places: left.iter().map(|x| params as usize - 1 - x).collect(),
            ..Forced::default()
        }
    }

    fn rigid_levels(&self, walk: &mut Walk, ls: &[Level]) {
        for &l in ls {
            if self.terms.level_scope(l) > 0 && !walk.levels.contains(&l) {
                walk.levels.push(l);
                if let Some((p, _)) = self.terms.atom(l) {
                    walk.unmet.remove(p as usize);
                }
            }
        }
    }

    /// Does the text of a type show that its elements are told apart?
    pub fn shows_read(&mut self, mut ty: Tm) -> bool {
        loop {
            ty = match self.terms.node(ty) {
                Node::Pi(a, b) if !matches!(self.terms.node(a), Node::PrfSort(_)) => b,
                Node::App(f, _) => f,
                Node::Data(d, ..) => return !self.is_empty(d.0),
                node => return matches!(node, Node::Type(_)),
            }
        }
    }

    /// Arguments along the text of a function type: all, or those that the head forces.
    fn rigid_along(
        &mut self,
        walk: &mut Walk,
        ty: Tm,
        (args, of): (&[Tm], Option<&Forced>),
        under: &Under,
    ) {
        let mut ty = Some(ty);
        for (k, &a) in args.iter().enumerate() {
            let read;
            (read, ty) = match ty.map(|t| self.terms.node(t)) {
                Some(Node::Pi(dom, cod)) => (self.shows_read(dom), Some(cod)),
                _ => (false, None),
            };
            if of.is_none_or(|it| it.places.has(k)) {
                walk.handed = of.is_some_and(|it| it.applied.has(k));
                self.rigid(walk, a, under, read);
            }
        }
    }

    /// Notes what `t` holds rigidly. `read`: elements of its type are told apart. Yes: `t` shows that itself.
    fn rigid(&mut self, walk: &mut Walk, t: Tm, under: &Under, read: bool) -> bool {
        if self.of_items.is_given_up() {
            return false;
        }
        let terms = self.terms;
        let (head, ref args) = terms.applied(t);
        let node = terms.node(head);
        let new = self.names_among_from(t, under.0, &walk.left, 0)
            || !walk.unmet.is_empty() && terms.flags(t) & term::LEVEL != 0;
        let (more, handed) = (
            std::mem::take(&mut walk.more),
            std::mem::take(&mut walk.handed),
        );
        let former = matches!(
            node,
            Node::Data(..)
                | Node::Rec(..)
                | Node::Record(..)
                | Node::Con(..)
                | Node::Pi(..)
                | Node::RecTy(..)
                | Node::Type(_)
                | Node::Ext(..)
        );
        let constant = matches!(node, Node::Data(..) | Node::Record(..));
        if constant && more > 0 {
            let beyond = BitSet::first(more as usize).up(walk.params as usize);
            walk.places = walk.places.or(&beyond);
        }
        if !new && more == 0
            || !walk.seen.insert((t, under.clone(), read))
            || more > 0 && !constant && !matches!(node, Node::Def(..))
        {
            return former;
        }
        self.deeper();
        match node {
            Node::Var(x) if under.generic(x) && read => {
                args.iter()
                    .for_each(|&a| _ = self.rigid(walk, a, under, false));
            }
            Node::Var(x) if x >= under.0 => {
                let generic = |&a| Some(terms.var(a).filter(|&y| under.generic(y))? as usize);
                let all = args.iter().map(generic).collect::<Option<BitSet>>();
                if all.is_some_and(|all| all.len() == args.len()) {
                    let place = (walk.params - 1 - (x - under.0)) as usize;
                    if (handed || !args.is_empty()) && !walk.places.has(place) {
                        walk.applied.add(place);
                    }
                    walk.places.add(place);
                    walk.left.remove((x - under.0) as usize);
                    return true;
                }
            }
            Node::Data(d, sort, ls) => {
                self.rigid_levels(walk, terms.levels(ls));
                let ty = self.data(d).info().sorts[sort as usize].former_ty;
                self.rigid_along(walk, ty, (args, None), under);
            }
            Node::Record(r, ls) => {
                self.rigid_levels(walk, terms.levels(ls));
                let ty = self.record(r).derived.get().expect("installed").former_ty;
                self.rigid_along(walk, ty, (args, None), under);
            }
            Node::Def(d, ls) => {
                let inner = self.forced_of(d, walk.held, args.len() + more as usize);
                if read || inner.former {
                    let (ty, levels) = (self.type_text(d), self.inst_levels(inner.levels, ls));
                    let beyond = (inner.places.down(args.len())).and(&BitSet::first(more as usize));
                    walk.places = walk.places.or(&beyond.up(walk.params as usize));
                    self.rigid_levels(walk, terms.levels(levels));
                    self.rigid_along(walk, ty, (args, Some(&inner)), under);
                }
                return inner.former;
            }
            _ if !args.is_empty() => {}
            Node::Con(c, fields) => {
                let con = self.con_ref(c);
                let types = &self.data(con.data).info().cons[con.at as usize].fields;
                for (&field, &ty) in fields.iter().zip(types) {
                    let read = self.shows_read(ty);
                    self.rigid(walk, field, under, read);
                }
            }
            Node::Rec(_, fields) => {
                fields
                    .iter()
                    .for_each(|&x| _ = self.rigid(walk, x, under, false));
            }
            Node::Lam(Binder::Term | Binder::Dim, body) => {
                return self.rigid(walk, body, &under.more(1, None), read);
            }
            Node::Let(_, _, body) => return self.rigid(walk, body, &under.more(1, Some(0)), read),
            Node::The(_, x) => return self.rigid(walk, x, under, read),
            Node::Type(l) => self.rigid_levels(walk, &[l]),
            Node::Pi(a, b) if !matches!(terms.node(a), Node::PrfSort(_)) => {
                self.rigid(walk, a, under, true);
                self.rigid(walk, b, &under.more(1, None), true);
            }
            Node::RecTy(_, fields) => {
                for (&field, k) in fields.iter().zip(0..) {
                    self.rigid(walk, field, &under.more(k, None), true);
                }
            }
            Node::Ext(n, family, faces) => {
                self.rigid(walk, family, &under.more(n, None), true);
                for &[face, u] in faces {
                    if let Node::Eq(r, s) = terms.node(face)
                        && let (Node::Var(x), Node::Zero | Node::One) =
                            (terms.node(r), terms.node(s))
                    {
                        let read = self.shows_read(family);
                        self.rigid(walk, u, &under.more(n, Some(x)), read);
                    }
                }
            }
            _ => {}
        }
        former
    }
}
