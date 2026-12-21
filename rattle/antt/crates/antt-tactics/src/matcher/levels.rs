// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Levels: those of a pattern held against the place's, substitution, and proposals for those that stand in joins alone.

use super::Binds;
use super::fit::Fit;
use crate::tc::Tc;
use antt_values::{Cx, LEVEL, Lenv, Level, Machine, Node, Set, Tm, Val};

/// The steps in which a lemma's type has to be written.
const TO_WRITE: u64 = 2_000;
/// The passes over the joins: a proposal may leave a single unknown in a further join.
const PASSES: u32 = 3;

impl Fit<'_> {
    /// Of two references or declared constants.
    pub fn levels(&mut self, tc: &mut Tc, p: Val, t: Val) -> bool {
        if self.vars.levels.is_empty() {
            return true;
        }
        let [ours, its] = [p, t].map(|it| tc.m.terms.levels(Lenv::of(tc.m.part(it, 0)).levels()));
        (ours.iter().zip(its)).all(|(&l, &k)| self.level(tc, l, k))
    }

    /// A parameter that is sought, bare or joined with its own bound, is the level that it meets, each time. Any other level fits unread;
    /// a join is kept, since it may be all that tells a parameter.
    pub fn level(&mut self, tc: &mut Tc, l: Level, met: Level) -> bool {
        if self.vars.levels.is_empty() {
            return true;
        }
        let ([l, met], terms) = ([l, met].map(|it| tc.m.solved_level(it)), tc.m.terms);
        if !(terms.level_pairs(l)).any(|it| self.vars.levels.contains(&it.0)) {
            return true;
        }
        let alone = match terms.atom(l) {
            Some((p, offset)) => (offset == 0).then_some(p),
            None => {
                self.b.joins.push((l, met));
                tc.m.holds_beside(size_of::<(Level, Level)>());
                let with_its_bound = |&&(p, least): &&(u32, Level)| {
                    let (own, least) = (tc.m.level_param(p), tc.m.solved_level(least));
                    self.vars.levels.contains(&p) && tc.m.level_max(own, least) == l
                };
                tc.pattern_bounds.iter().find(with_its_bound).map(|it| it.0)
            }
        };
        let Some(p) = alone else {
            return true;
        };
        self.kept.looks += 1;
        match self.b.levels.iter().find(|it| it.0 == p) {
            Some(&(_, old)) => tc.m.solved_level(old) == met,
            None => {
                self.b.levels.push((p, met));
                true
            }
        }
    }
}

impl Binds {
    /// Whether every one of these levels has a note.
    pub fn has_each_of(&self, levels: &[u32]) -> bool {
        (levels.iter()).all(|&p| self.levels.iter().any(|it| it.0 == p))
    }

    /// The level notes followed by `besides`. If some of `levels` are still missing and joins were met, proposals are added
    /// ([`in_joins`], one unknown a join) for those that the lemma's type `whole` names in joins only ([`Tc::only_in_joins`]).
    pub fn levels_at_last(
        &self,
        tc: &mut Tc,
        cx: Cx,
        whole: Val,
        levels: &[u32],
        besides: &[(u32, Level)],
    ) -> Vec<(u32, Level)> {
        let known = [&self.levels, besides].concat();
        let missing = |p: &u32| known.iter().all(|it| it.0 != *p);
        let missing = Vec::from_iter(levels.iter().copied().filter(missing));
        if missing.is_empty() || self.joins.is_empty() {
            return known;
        }
        let joined = tc.only_in_joins(cx, whole, &missing);
        in_joins(tc, &self.joins, &joined, known, false)
    }
}

/// The greatest level that comes to no more than `t` when it is raised by `n`; none, if even 0 comes to more.
fn lowered(m: &mut Machine, t: Level, n: u64) -> Option<Level> {
    let constant = m.terms.level_constant(t).checked_sub(n)?;
    let pairs = m.terms.level_pairs(t);
    let pairs = pairs.filter_map(|(p, k)| Some((p, k.checked_sub(n)?)));
    Some(m.level(constant, pairs.collect()))
}

/// `known` followed by proposals for those of `levels` that have no entry there. Each of `joins` is a pattern level with the level that it met.
/// For the one unknown `x` of a join, in which it stands as `x + n` and which met `t`: the first of 0 and the differences of all joins that
/// name `x` at which these come out right, else `t - n`. `several`: each unknown of a join gets `t - n` outright.
pub fn in_joins(
    tc: &mut Tc,
    joins: &[(Level, Level)],
    levels: &[u32],
    mut known: Vec<(u32, Level)>,
    several: bool,
) -> Vec<(u32, Level)> {
    let terms = tc.m.terms;
    let joins = Vec::from_iter(
        joins
            .iter()
            .map(|&(l, t)| (tc.m.solved_level(l), tc.m.solved_level(t))),
    );
    // (a long value meets one join many times)
    let (mut seen, mut tried) = (Set::default(), Set::default());
    let distinct = Vec::from_iter(joins.iter().copied().filter(|&it| seen.insert(it)));
    for _ in 0..PASSES {
        for &(join, met) in &joins {
            if !tried.insert((join, met, known.len())) {
                continue;
            }
            let open =
                |it: &(u32, u64)| levels.contains(&it.0) && known.iter().all(|k| k.0 != it.0);
            let open = Vec::from_iter(terms.level_pairs(join).filter(open));
            match open[..] {
                [(x, n)] if !several => {
                    let it = tc.proposed(&distinct, levels, &known, x);
                    known.extend(it.or_else(|| lowered(tc.m, met, n)).map(|it| (x, it)));
                }
                _ if several => {
                    let each = |&(x, n)| Some((x, lowered(tc.m, met, n)?));
                    known.extend(Vec::from_iter(open.iter().filter_map(each)));
                }
                _ => {}
            }
        }
    }
    known
}

impl Tc<'_, '_> {
    /// The first value for `x` at which each join that names it equals the level that it met, with 0 for the other unknowns.
    fn proposed(
        &mut self,
        joins: &[(Level, Level)],
        levels: &[u32],
        known: &[(u32, Level)],
        x: u32,
    ) -> Option<Level> {
        let (terms, zero) = (self.m.terms, self.m.level_nat(0));
        let offset = |l| Some(terms.level_pairs(l).find(|it| it.0 == x)?.1);
        let naming = Vec::from_iter(joins.iter().filter(|it| offset(it.0).is_some()));
        let mut values = vec![zero];
        values.extend((naming.iter()).filter_map(|it| lowered(self.m, it.1, offset(it.0)?)));
        let others = Vec::from_iter(levels.iter().map(|&p| (p, zero)));
        values.into_iter().find(|&value| {
            let with = [known, &[(x, value)], &others].concat();
            naming.iter().all(|&&(join, met)| {
                let it = self.level_with(join, &with);
                self.m.solved_level(it) == met
            })
        })
    }

    /// Those of `levels` that the written type never names bare or with an offset alone; none if it takes more than 2,000 steps to write.
    pub fn only_in_joins(&mut self, cx: Cx, whole: Val, levels: &[u32]) -> Vec<u32> {
        let Some(Some(t)) = self.within(TO_WRITE, |tc| tc.reading(cx, whole)) else {
            return Vec::new();
        };
        let (terms, mut left) = (self.m.terms, levels.to_vec());
        antt_values::data::any_node(terms, t, &mut Default::default(), |node| {
            let own = match node {
                Node::Type(ref l) => std::slice::from_ref(l),
                Node::Def(_, ls) | Node::Record(_, ls) | Node::PathCon(_, ls) => terms.levels(ls),
                Node::Data(_, _, ls) | Node::Elim(_, _, ls, ..) => terms.levels(ls),
                _ => &[],
            };
            for (p, _) in own.iter().filter_map(|&l| terms.atom(l)) {
                left.retain(|&it| it != p);
            }
            false
        });
        left
    }

    /// Substitution in a level.
    pub fn level_with(&mut self, l: Level, levels: &[(u32, Level)]) -> Level {
        level_with(self.m, l, levels)
    }

    /// Substitution of levels in a term; the parameters may be level blanks.
    pub fn with_levels(&mut self, t: Tm, levels: &[(u32, Level)]) -> Tm {
        let has_none = |m: &Machine, t| m.terms.flags(t) & LEVEL == 0 && !m.terms.hole(t);
        if levels.is_empty() || has_none(self.m, t) {
            return t;
        }
        self.m.rewrite(t, &mut |m, t, _| {
            if has_none(m, t) {
                return Some(t);
            } else if let Node::Type(l) = m.node(t) {
                let l = level_with(m, l, levels);
                return Some(m.out().mk(Node::Type(l)));
            }
            let own = m.terms.levels(m.terms.levels_at(t)?);
            let own = Vec::from_iter(own.iter().map(|&l| level_with(m, l, levels)));
            let own = m.levels(&own);
            Some(m.at_levels(t, own))
        })
    }
}

fn level_with(m: &mut Machine, l: Level, levels: &[(u32, Level)]) -> Level {
    let terms = m.terms;
    let (mut n, mut pairs) = (terms.level_constant(l), Vec::new());
    for (p, k) in terms.level_pairs(l) {
        match levels.iter().find(|it| it.0 == p) {
            Some(&(_, to)) => {
                n = n.max(terms.level_constant(to) + k);
                pairs.extend(terms.level_pairs(to).map(|(q, j)| (q, j + k)));
            }
            None => pairs.push((p, k)),
        }
    }
    m.level(n, pairs)
}
