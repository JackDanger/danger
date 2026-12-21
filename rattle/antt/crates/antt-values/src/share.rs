// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What large solutions cost where they are written many times: which are to be functions of their own, and which values are
//! left to a blank until a term is finished.

use crate::blank::Open;
use crate::globals::ConId;
use crate::hash::{Map, Set};
use crate::machine::Machine;
use crate::read::Ren;
use crate::scope::Cx;
use crate::term::{BlankId, Node, Tm};
use crate::value::*;
use crate::view::Sort;

/// In the build that tries them, all ways of sharing are taken at once.
pub const ALWAYS: bool = cfg!(antt_all_shared);
/// So many blanks make a chain; from this weight on a solution is large.
const MANY: usize = if ALWAYS { 1 } else { 8 };
const LARGE: u32 = if ALWAYS { 4 } else { 64 };
/// So many values are read where they are met.
pub(crate) const MUCH: usize = if ALWAYS { 8 } else { 1 << 14 };

impl<'h> Machine<'h> {
    /// Would the term with all solutions put in be many times as large as they are?
    fn outgrows(&mut self, t: Tm) -> bool {
        self.blanks.solved.len() >= MANY
            && (ALWAYS || {
                let (mut size, mut work) = self.parts_of(t);
                let (cost, mut seen) = (self.cost_with(size, &work), Set::default());
                while let Some((id, _)) = work.pop().filter(|_| cost > 8 * size + (1 << 12)) {
                    if seen.insert(id) {
                        let t = self.bare(id).text();
                        let (more, named) = self.parts_of(t);
                        size += more;
                        work.extend(named);
                    }
                }
                cost > 8 * size + (1 << 12)
            })
    }

    /// The size of a text, and the solved blanks in it, once for each place at which they are another text, and whether they are
    /// applied there.
    fn parts_of(&mut self, t: Tm) -> (u64, Vec<(BlankId, bool)>) {
        let (mut seen, mut work) = (std::mem::take(&mut self.reading.seen), vec![t]);
        let (mut size, mut solved) = (0, Vec::new());
        while let Some(t) = work.pop() {
            if !self.terms.hole(t) {
                size += u64::from(self.terms.weight(t));
            } else if seen.insert(t) {
                size += 1;
                work.extend(self.terms.children(t));
                let head = self.terms.app(t).map_or(t, |it| it.0);
                match self.node(head) {
                    Node::Blank(id) if self.solution(id).is_some() => solved.push((id, head != t)),
                    Node::Moved(inner, _) if head == t => work.push(inner),
                    _ => {}
                }
            }
        }
        seen.clear();
        self.reading.seen = seen;
        (size, solved)
    }

    fn cost_with(&mut self, size: u64, solved: &[(BlankId, bool)]) -> u64 {
        solved.iter().fold(size, |all, &(id, applied)| {
            let (cost, t) = (self.cost_of_solution(id), self.bare(id).text());
            // (a closed term is written once, wherever it stands)
            let once = !applied && self.terms.loose(t) == 0;
            all.saturating_add(if once { 1 + cost / 8 } else { cost })
        })
    }

    fn cost_of_solution(&mut self, id: BlankId) -> u64 {
        let (known, now) = (self.row(id).cost, self.moves() + 1);
        if known.1 == now || known.1 == u32::MAX {
            return known.0;
        }
        self.deeper();
        let t = self.bare(id).text();
        let (size, solved) = self.parts_of(t);
        let cost = self.through_solution((4, id), 0, |m| m.cost_with(size, &solved));
        let lasts = self.open_in_term(t) == Open::Nothing;
        self.row_mut(id).cost = (cost, if lasts { u32::MAX } else { now });
        cost
    }

    /// Of a term that would outgrow its parts: the large solutions that are applied, stand away from their contexts, or are
    /// links of a chain of types, at two places or more; each after those that it names.
    pub fn applied_twice(&mut self, t: Tm) -> Vec<BlankId> {
        if !self.terms.hole(t) || !self.outgrows(t) {
            return Vec::new();
        }
        let (mut order, mut places) = (Vec::new(), Map::default());
        self.count_places(t, &mut Set::default(), &mut places, &mut order);
        order.retain(|id| places[id].0 > 1 && self.cost_of_solution(*id) >= LARGE.into());
        order
    }

    /// Solved blanks, each with a level of its context for which some place gives no term: directly, or since the solution that holds
    /// the blank is put at such a place.
    /// `u32::MAX`: any level.
    pub fn short_somewhere(&mut self) -> Vec<(BlankId, u32)> {
        let (mut all, mut work) = (Set::default(), self.blanks.short.sorted());
        let mut nodes = Map::default();
        while let Some((id, l)) = work.pop() {
            let home = self.row(id).cx.depth;
            if self.solution(id).is_none() || (home..u32::MAX).contains(&l) || !all.insert((id, l))
            {
                continue;
            }
            if !nodes.contains_key(&id) {
                let t = self.bare(id).text();
                nodes.insert(id, self.nodes_in(t));
            }
            for &(node, inner, under) in &nodes[&id] {
                self.meter.walk(1);
                let Some(x) = under.filter(|_| l < home).map(|under| home + under - 1 - l) else {
                    work.push((inner, u32::MAX));
                    continue;
                };
                let place = self.place(node);
                let given = place
                    .terms()
                    .filter(|it| self.terms.mentions(it.1, x, x + 1));
                work.extend(given.map(|it| (inner, it.0)));
                work.extend((l < place.shared).then_some((inner, l)));
            }
        }
        all.sorted()
    }

    /// Notes that the blank has lost these levels, though the term that will solve it was written with them.
    pub fn is_short_of(&mut self, id: BlankId, levels: &[u32]) {
        self.blanks.short.extend(levels.iter().map(|&l| (id, l)));
    }

    /// The nodes of blanks, each under so many binders of the text; none, if it has variables of its own.
    fn nodes_in(&mut self, t: Tm) -> Vec<(Tm, BlankId, Option<u32>)> {
        let (mut all, mut work, mut seen) = (Vec::new(), vec![(t, Some(0))], Set::default());
        while let Some((t, under)) = work.pop() {
            if self.terms.hole(t) && seen.insert((t, under)) {
                self.meter.walk(1);
                work.extend((self.terms.kids(t)).map(|(c, more)| (c, under.map(|it| it + more))));
                match self.node(t) {
                    Node::Blank(id) => all.push((t, id, under)),
                    Node::Moved(inner, [_, ..]) => work.push((inner, None)),
                    _ => {}
                }
            }
        }
        all
    }

    /// A type that names variables and another solution is another text at each depth.
    pub fn is_a_link(&mut self, id: BlankId) -> bool {
        let (t, ty) = (self.bare(id).text(), self.row(id).ty);
        self.terms.hole(t)
            && !matches!(self.node(t), Node::Blank(_))
            && !self.support(id, false).is_empty()
            && self.force(ty).as_universe().is_some()
    }

    fn count_places(
        &mut self,
        t: Tm,
        seen: &mut Set<Tm>,
        places: &mut Map<BlankId, (u32, bool)>,
        order: &mut Vec<BlankId>,
    ) {
        if !self.terms.hole(t) || !seen.insert(t) {
            return;
        }
        self.deeper();
        let head = self.terms.app(t).map_or(t, |it| it.0);
        match self.node(head) {
            Node::Blank(id) if self.solution(id).is_some() => {
                if let std::collections::hash_map::Entry::Vacant(new) = places.entry(id) {
                    new.insert((0, self.is_a_link(id)));
                    let solution = self.bare(id).text();
                    self.count_places(solution, seen, places, order);
                    order.push(id);
                }
                let it = places.get_mut(&id).expect("met");
                it.0 += u32::from(head != t || !self.place(head).is_home() || it.1);
            }
            Node::Moved(inner, _) if head == t => self.count_places(inner, seen, places, order),
            _ => {}
        }
        (self.terms.children(t).iter()).for_each(|&c| self.count_places(c, seen, places, order));
    }

    /// The first blank that was solved by this value.
    pub fn solved_by(&mut self, v: Val) -> Option<BlankId> {
        while let Some(&id) = self.blanks.solved.get(self.reading.listed) {
            self.reading.listed += 1;
            let v = self
                .solution(id)
                .filter(|_| !self.row(id).guard && !self.is_an_alias(id));
            let open = |v: &Val| v.tag() > Tag::Lit && v.flags() & !SYM != 0;
            if let Some(v) = v
                .filter(open)
                .filter(|v| self.reading.solutions.get([v.0]) == 0)
            {
                self.reading.solutions.put([v.0], u64::from(id.0) + 1);
            }
        }
        let id = (self.reading.solutions.get([v.0]) as u32)
            .checked_sub(1)
            .map(BlankId);
        id.filter(|&id| !self.row(id).void)
    }

    /// The reading of a value of this type, or of one that it tells. Once much has been read, a large value that names variables
    /// is not read at each depth: a blank stands for it until the term is finished.
    /// `later`: so it does for any value.
    pub fn quote_or_name(&mut self, cx: Cx, v: Val, ty: Val, later: bool) -> Tm {
        if cx.lets != cx.all_lets() {
            return self.quote_at(cx, v, ty);
        }
        if !later && (self.reading.readings() < MUCH || self.is_small(v, &mut { LARGE })) {
            let t = self.folded_reading(&Ren::own(cx), v, ty);
            return self.as_computed(t);
        }
        let ty = match ty {
            Val::NONE if v.neutral() => self.type_of(v),
            Val::NONE if let Sort::Kan(l) = self.sort_of(cx.depth, v) => self.universe_at(l),
            ty => ty,
        };
        if ty == Val::NONE {
            return self.folded_reading(&Ren::own(cx), v, ty);
        }
        let (id, _) = self.new_blank(self.outer(cx, cx.bound), ty, u32::MAX);
        let v = self.kept_for(cx, v, ty, None);
        self.names(id, v);
        self.blank_node(id, cx)
    }

    fn is_small(&mut self, v: Val, left: &mut u32) -> bool {
        self.meter.probe();
        let v = self.peek(v);
        let leaf = |kind| matches!(kind, Kind::Var | Kind::Blank | Kind::Link);
        if v.flags() & !SYM == 0 || v.tag() <= Tag::Lit || leaf(self.kind(v)) || self.is_a_let(v) {
            return true;
        }
        let text = self
            .is_closure(v)
            .then(|| self.terms.weight(self.text_in(v)));
        *left = left.saturating_sub(text.map_or(1, u32::from));
        *left > 0 && self.parts(v).iter().all(|x| self.is_small(x, left))
    }

    /// Of a constructor's value: its type has no parameter, index or level.
    pub(crate) fn shows_its_type(&mut self, v: Val) -> bool {
        v.tag() == Tag::Con && {
            let data = self.data(self.con_ref(ConId(self.aux(v))).data);
            data.info().plain && data.params.is_empty() && data.levels == 0
        }
    }
}
