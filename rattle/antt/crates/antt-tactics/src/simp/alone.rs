// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The check of a round's line, and the places that are left alone if it fails.

use super::places::{Again, Over, Walked};
use super::rounds::{Fired, Refused, may_name};
use super::{add_new, once};
use crate::no::{Part, Res};
use crate::rules::Rules;
use crate::tc::Tc;
use crate::written::How;
use antt_values::{Cx, Machine, Map, Node, Set, Tm, Val};

/// Of a group of so many places at most, each is left out in turn.
const FEW: usize = 8;
/// The steps that it may take to walk a line with its places apart, for each node of its tree.
const FOR_A_NODE: u64 = 8;

/// The path `proof` at the round's dimension. A number that goes with it tells the place from all others.
pub(super) fn put(tc: &mut Tc, proof: Tm, dimension: Tm, number: Option<usize>) -> Tm {
    let it = tc.mk(Node::ExtApp(proof, &[dimension]));
    let number = number.map(|k| tc.m.nat_node(k as u64));
    number.map_or(it, |k| tc.mk(Node::Both(it, k)))
}

/// The part of a line without the numbers of places. No redex is contracted.
fn unnumbered(m: &mut Machine, it @ (t, under): (Tm, u32), done: &mut Map<(Tm, u32), Tm>) -> Tm {
    match m.node(t) {
        Node::Var(_) | Node::Blank(_) => return t,
        _ if !may_name(m, t, under) => return t,
        Node::Both(place, _) => return place,
        _ => {}
    }
    if let Some(&known) = done.get(&it) {
        return known;
    }
    m.deeper();
    let kids = m.terms.kids(t);
    let kids = Vec::from_iter(kids.map(|it| unnumbered(m, (it.0, under + it.1), done)));
    let new = m.out().remake(t, &kids);
    done.insert(it, new);
    new
}

impl Walked {
    /// Whether the line is a type. A written record that is projected tells no type, so such a line is taken with its redexes contracted,
    /// if each of these records stands at another place too, and all that stands twice has the type of its place.
    fn is_typed(&mut self, tc: &mut Tc, line: Cx) -> bool {
        if tc.sort(line, self.body).is_ok() {
            return true;
        }
        let (round, m) = (&self.round, &*tc.m);
        let record = |&t: &Tm| matches!(m.node(t), Node::Rec(..));
        let alone = |t: &Tm| record(t) && round.shared.iter().all(|it| it.1 != *t);
        if !round.waited_on.any(record) || round.waited_on.any(alone) {
            return false;
        }
        let contracted = |tc: &mut Tc, cx: Cx, t| {
            let stays = |m: &Machine, t, under| !may_name(m, t, cx.depth - line.depth + under);
            (tc.m).rewrite(t, &mut |m, t, under| stays(m, t, under).then_some(t))
        };
        let mut seen = Set::default();
        let mut all = (round.shared.iter()).filter(|it| seen.insert((it.1, it.0.depth)));
        let fits = |&(cx, t, ty): &(Cx, Tm, Val)| {
            let t = contracted(tc, cx, t);
            match ty {
                Val::NONE => tc.sort(cx, t).is_ok(),
                _ => tc.check(cx, t, ty).is_ok(),
            }
        };
        if !all.all(fits) {
            return false;
        }
        let body = contracted(tc, line, self.body);
        let is = tc.sort(line, body).is_ok();
        self.body = if is { body } else { self.body };
        is
    }

    /// Whether a part that has not changed states a type, which the round may have moved.
    fn states_a_type(&self, tc: &mut Tc) -> bool {
        let mut seen = Set::from_iter(self.fired.iter().map(|it| it.put));
        let (terms, mut todo) = (tc.m.terms, vec![self.body]);
        while let Some(t) = todo.pop() {
            if terms.loose(t) > 0 && seen.insert(t) {
                tc.m.meter.tick(1);
                match terms.node(t) {
                    Node::Let(..) | Node::The(..) => return true,
                    Node::Coe(_) | Node::TCoe(..) | Node::HCom(..) => return true,
                    _ => todo.extend(terms.children(t)),
                }
            }
        }
        false
    }

    /// Takes the numbers out of the line, if there are any, and gives the choice that keeps the places apart.
    fn unnumber(&mut self, tc: &mut Tc, line: Cx) -> Option<Choice> {
        let numbered = |it: &Fired| matches!(tc.m.node(it.put), Node::Both(..));
        let all = (self.fired.iter().any(numbered)).then(|| self.choice(tc, line))?;
        if self.round.places != self.fired.len() as u64 {
            // (a place that is used again under more binders still has its number)
            self.body = unnumbered(tc.m, (self.body, 0), &mut Map::default());
        }
        all
    }

    /// The choice in which all places move. Their numbers are taken out of the line.
    fn choice(&mut self, tc: &mut Tc, line: Cx) -> Option<Choice> {
        let (n, mut laid) = (self.fired.len(), Map::default());
        let at = |it: &Fired| (it.put, it.at.cx.depth - line.depth);
        laid.extend(self.fired.iter().map(at).zip((0..n).map(Some)));
        let mut all = Choice {
            parts: Vec::new(),
            whole: 0,
            at_start: Vec::new(),
            moves: vec![true; n],
            changed: Vec::new(),
        };
        for (k, it) in self.fired.iter_mut().enumerate() {
            if let Node::Both(place, _) = tc.m.node(it.put) {
                if self.round.waited_on.contains(&it.put) {
                    self.round.waited_on.insert(place);
                }
                it.put = place;
            }
            all.parts.push(Above {
                places: (k, k),
                text: it.put,
                kids: Vec::new(),
                now: it.put,
            });
        }
        all.whole = all.lay(tc.m, (self.body, 0), &mut laid)?;
        self.body = all.parts[all.whole].now;
        Some(all)
    }
}

/// A part of a line that holds places.
struct Above {
    /// the least and the greatest of their numbers
    places: (usize, usize),
    /// its text, with the parts among its children; a place has none
    text: Tm,
    kids: Vec<Option<usize>>,
    /// as it was written last
    now: Tm,
}

/// Which places of a line move. To change the choice writes anew only what lies above the places that change.
struct Choice {
    /// the places first
    parts: Vec<Above>,
    whole: usize,
    /// of each place: the term for it at the start of the line, and whether it moves
    at_start: Vec<Tm>,
    moves: Vec<bool>,
    /// since the line was written
    changed: Vec<usize>,
}

impl Choice {
    fn lay(
        &mut self,
        m: &mut Machine,
        it @ (t, under): (Tm, u32),
        laid: &mut Map<(Tm, u32), Option<usize>>,
    ) -> Option<usize> {
        (may_name(m, t, under) && !matches!(m.node(t), Node::Blank(_))).then_some(())?;
        if let Some(&known) = laid.get(&it) {
            return known;
        }
        m.deeper();
        let kids = m.terms.kids(t);
        let kids = Vec::from_iter(kids.map(|it| self.lay(m, (it.0, under + it.1), laid)));
        let places = kids.iter().flatten().map(|&k| self.parts[k].places);
        let places = places.reduce(|a, b| (a.0.min(b.0), a.1.max(b.1)));
        let at = places.map(|places| {
            let now = self.over(m, t, &kids);
            self.parts.push(Above {
                places,
                text: t,
                kids,
                now,
            });
            self.parts.len() - 1
        });
        laid.insert(it, at);
        at
    }

    fn over(&self, m: &mut Machine, text: Tm, kids: &[Option<usize>]) -> Tm {
        let now = |(&t, kid): (_, &Option<usize>)| kid.map_or(t, |k| self.parts[k].now);
        let kids = Vec::from_iter(m.terms.children(text).iter().zip(kids).map(now));
        m.out().remake(text, &kids)
    }

    fn set(&mut self, k: usize, moves: bool) {
        if std::mem::replace(&mut self.moves[k], moves) != moves {
            self.changed.push(k);
        }
    }

    fn write(&mut self, m: &mut Machine, at: usize) {
        let (first, last) = self.parts[at].places;
        let from = self.changed.partition_point(|&k| k < first);
        if self.changed.get(from).is_none_or(|&k| k > last) {
            return;
        }
        m.deeper();
        let kids = std::mem::take(&mut self.parts[at].kids);
        kids.iter().flatten().for_each(|&k| self.write(m, k));
        let it = &self.parts[at];
        let now = match (kids.is_empty(), self.moves[first]) {
            (true, true) => it.text,
            (true, false) => self.at_start[first],
            (false, _) => self.over(m, it.text, &kids),
        };
        (self.parts[at].now, self.parts[at].kids) = (now, kids);
    }

    /// Whether the line is typed at this choice.
    fn is_typed(&mut self, tc: &mut Tc, line: Cx) -> bool {
        self.changed.sort_unstable();
        self.write(tc.m, self.whole);
        self.changed.clear();
        tc.sort(line, self.parts[self.whole].now).is_ok()
    }

    /// Lets the group move, `whole` or `less` one place, if the line is then typed, and tells whether. `None`: given up at the count.
    fn takes(
        &mut self,
        tc: &mut Tc,
        (line, give_up_at): (Cx, u64),
        (group, [whole, less]): (&[usize], [bool; 2]),
    ) -> Option<bool> {
        group.iter().for_each(|&k| self.set(k, true));
        let less = group.iter().map(Some).filter(|_| less);
        for left in whole.then_some(None).into_iter().chain(less) {
            (tc.steps() <= give_up_at).then_some(())?;
            left.inspect(|&&k| self.set(k, false));
            if self.is_typed(tc, line) {
                return Some(true);
            }
            left.inspect(|&&k| self.set(k, true));
        }
        group.iter().for_each(|&k| self.set(k, false));
        Some(false)
    }
}

/// The places in groups, by a key of each, in the order met.
fn grouped<K: Eq + std::hash::Hash>(places: &[usize], key: impl Fn(usize) -> K) -> Vec<Vec<usize>> {
    let (mut all, mut known) = (Vec::<Vec<usize>>::new(), Map::default());
    for &k in places {
        let at = *known.entry(key(k)).or_insert(all.len());
        all.resize_with(all.len().max(at + 1), Vec::new);
        all[at].push(k);
    }
    all
}

impl Rules {
    /// The walk, if its line is well typed. Else the goal is walked again: with no type stated in unchanged parts, with shared places
    /// apart, and then with the places at fault left alone (`told.left_alone` has their equations).
    /// `Err`: no place can be rewritten, or the work was given up; with whether the rounds end at that. `fits`: those that were left
    /// before the first walk.
    pub(super) fn typed(
        &mut self,
        tc: &mut Tc,
        over: Over,
        mut first: Walked,
        fits: u32,
    ) -> Res<Result<Walked, (Refused, bool)>> {
        tc.m.meter.probe();
        let mut all = first.unnumber(tc, over.line);
        if first.is_typed(tc, over.line) {
            return Ok(Ok(first));
        }
        tc.refused_a_line |= self.rounds.depth == 0;
        let by = once(first.fired.iter().map(|it| it.equation));
        let (mut line, mut walked, mut again) = (first.body, first, Again::default());
        let (alone, mut had, mut stops) = (self.told.left_alone.len(), fits, false);
        loop {
            if over.is_overtaken(tc) {
                self.told.left_alone.truncate(alone);
                self.left.1 = fits;
                let began = tc.steps();
                let over = Over { began, ..over };
                let Some(first) = self.walk(tc, over, &Again::default())? else {
                    break;
                };
                return self.typed(tc, over, first, fits);
            }
            // A walk that only reads the goal in another way has the fits of the one before, so that sharing changes no verdict.
            if !again.plain && walked.states_a_type(tc) {
                (again.plain, self.left.1) = (true, had);
            } else if (again.apart || walked.round.places == walked.fired.len() as u64)
                && let Some(all) = all.take().or_else(|| walked.choice(tc, over.line))
            {
                let moves = self.sorted_out(tc, over, &walked, all);
                let Some(moves) = moves.filter(|_| tc.steps() <= self.give_up_at) else {
                    self.gives_up();
                    break;
                };
                stops = !self.leaves_alone(&walked, moves, &mut again);
                if stops {
                    break;
                }
            } else if again.apart || self.is_too_long(tc, walked.body) {
                stops = true;
                break;
            } else {
                (again.apart, self.left.1) = (true, fits);
                again.frozen.clear();
                self.told.left_alone.truncate(alone);
            }
            had = self.left.1;
            let Some(next) = self.walk(tc, over, &again)? else {
                break;
            };
            walked = next;
            if !over.is_overtaken(tc) {
                all = walked.unnumber(tc, over.line);
                if walked.is_typed(tc, over.line) {
                    return Ok(Ok(walked));
                }
                if again.frozen.is_empty() {
                    line = walked.body;
                }
            }
        }
        self.cut_at_the_count |= self.gave_up;
        let refused = Refused {
            by,
            a_function: false,
            kernel: Part::Kernel(over.line, line, Val::NONE),
        };
        Ok(Err((refused, stops)))
    }

    /// Freezes the places that do not move. Whether one of them is new.
    fn leaves_alone(&mut self, walked: &Walked, moves: Vec<bool>, again: &mut Again) -> bool {
        let mut new = false;
        for (it, _) in walked.fired.iter().zip(moves).filter(|it| !it.1) {
            new |= again.frozen.insert(it.way);
            // (a wider reading tries it again, so that no other equation is tried in its place)
            self.rounds.may_differ(Some(it.equation));
            if self.rounds.depth == 0 {
                add_new(&mut self.told.left_alone, [it.equation]);
                add_new(&mut self.told.left_alone_with, it.by.used.iter().copied());
            }
        }
        new
    }

    /// Whether a walk with the places apart would pass `give_up_at`.
    fn is_too_long(&mut self, tc: &mut Tc, line: Tm) -> bool {
        let steps = self.kept.written.size(tc, line).saturating_mul(FOR_A_NODE);
        let is = self.give_up_at < u64::MAX && tc.steps().saturating_add(steps) > self.give_up_at;
        self.cut_at_the_count |= is;
        is
    }

    /// For each place of a walk whose line is refused, whether it is rewritten: all but one, if that will do. Else, since typing mostly
    /// ties a place to one that is written alike, the groups of such places are tried beside what is taken already: whole, less one
    /// place, and then in parts, by the number of binders around or one by one. `None`: given up at the count.
    fn sorted_out(
        &mut self,
        tc: &mut Tc,
        over: Over,
        walked: &Walked,
        mut choice: Choice,
    ) -> Option<Vec<bool>> {
        let (fired, on) = (&walked.fired, (over.line, self.give_up_at));
        if fired.len() == 1 {
            return Some(vec![false]);
        }
        let all = Vec::from_iter(0..fired.len());
        let depth = |k: usize| fired[k].at.cx.depth;
        let deepest = all.iter().map(|&k| depth(k)).max().unwrap_or(0);
        let mut alike = Vec::new();
        for &Fired { equation, at, .. } in fired {
            let t = (self.kept.written).of(tc, at.cx, (at.v, at.ty), How::Letter);
            let there = tc.m.shift(t, deepest - at.cx.depth);
            alike.push((equation, tc.unnamed(there)));
            choice.at_start.push(at.inferring(tc, t));
        }
        if choice.takes(tc, on, (&all, [false, true]))? || all.len() <= 2 {
            return Some(choice.moves);
        }
        let mut todo = grouped(&all, |k| alike[k]);
        todo.reverse();
        while let Some(group) = todo.pop() {
            let (n, new) = (group.len(), group.len() < all.len());
            let ways = [new, new && (3..=FEW).contains(&n)];
            if !choice.takes(tc, on, (&group, ways))? && n > 1 {
                let mut parts = grouped(&group, depth);
                if parts.len() == 1 {
                    parts = grouped(&group, |k| k);
                }
                parts.sort_by_key(|it| depth(it[0]));
                todo.extend(parts.into_iter().rev());
            }
        }
        Some(choice.moves)
    }
}
