// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The family of types along which an equation carries what is rewritten, and the further tries if the first one is ill typed.

use super::path::Path;
use super::{Call, Step};
use crate::motive::{Found, Search, Target, Turn};
use crate::walk::IN_THE_CASES;
use crate::{Res, Tc};
use antt_values::level::MAX_WRITTEN;
use antt_values::{Cx, DefId, Level, Node, Sort, Tm, Val};

/// The steps of one further try.
const A_TRY: u64 = 1_000_000;

/// A search for the term, which can be varied.
#[derive(Clone)]
pub struct Look {
    /// the call's context with the family's variable
    pub start: Cx,
    pub goal: Val,
    pub target: Target,
    pub opened: Vec<DefId>,
}

/// What a search has found.
pub struct Family {
    pub look: Look,
    pub found: Found,
    /// if it has a body that is well typed
    level: Option<Level>,
    /// how many occurrences the body leaves
    pub left: u64,
    /// the count of steps at which the search ended
    searched: u64,
}

/// The ordinary search for `a : ty`.
pub fn sought(a: Val, ty: Val) -> Target {
    Target {
        a,
        ty,
        late: true,
        held: false,
        only: None,
        plain: false,
    }
}

impl Look {
    /// For `a : ty` in `goal`.
    pub fn new(tc: &mut Tc, goal: Val, (a, ty): (Val, Val), opened: &[DefId]) -> Look {
        Look {
            start: tc.m.assume(tc.cx, ty).0,
            goal,
            target: sought(a, ty),
            opened: opened.to_vec(),
        }
    }

    pub fn search(&self, tc: &Tc) -> Search<'_> {
        Search {
            root: tc.cx,
            start: self.start,
            goal: self.goal,
            target: self.target,
            pattern: None,
            opened: &self.opened,
        }
    }

    fn with(&self, change: impl FnOnce(&mut Target)) -> Look {
        let mut it = self.clone();
        change(&mut it.target);
        it
    }

    pub fn opening(&self, more: &[DefId]) -> Look {
        let mut it = self.clone();
        it.opened.extend(more);
        it
    }

    /// The level of the family, if it is one of Kan types that a term can name.
    fn level(&self, tc: &mut Tc, body: Tm) -> Option<Level> {
        match tc.sort(self.start, body) {
            Ok(Sort::Kan(l)) if tc.m.terms.level_constant(l) <= MAX_WRITTEN => Some(l),
            _ => None,
        }
    }

    fn once(self, tc: &mut Tc) -> Res<Family> {
        let found = self.search(tc).run(tc)?;
        let searched = tc.steps();
        let level = found.body.and_then(|body| self.level(tc, body));
        Ok(Family {
            look: self,
            found,
            level,
            left: 0,
            searched,
        })
    }

    /// Whether the ordinary reading gives a family that is well typed.
    pub fn serves(self, tc: &mut Tc) -> bool {
        self.once(tc).is_ok_and(|it| it.level.is_some())
    }

    /// A stuck term is sought among the arguments of calls that have computed, and then in what these compute to; if that gives no
    /// family, and for any other term, the goal is read in the ordinary way.
    fn first(self, tc: &mut Tc) -> Res<Family> {
        let head = tc.m.force(self.target.a);
        if head.stuck()
            && let Ok(mut one) = self.with(|it| it.only = Some(Turn::First)).once(tc)
            && let Some(body) = one.found.body
        {
            if !one.found.by_arguments {
                return Ok(one);
            }
            if one.level.is_some() {
                let x = tc.m.value_at(self.start, tc.cx.depth);
                let mut look = self.with(|it| it.only = Some(Turn::Second));
                look.goal = tc.left(body, x);
                let two = look.once(tc)?;
                if two.found.body.is_none() {
                    return Ok(one);
                }
                if two.level.is_some() {
                    let (all, more) = (&mut one.found, two.found);
                    all.body = more.body;
                    all.out.count = all.out.count.saturating_add(more.out.count);
                    all.out.occurrences.extend(more.out.occurrences);
                    all.skipped.extend(more.skipped);
                    all.untyped += more.untyped;
                    let record = all.out.in_a_whole_record.take();
                    all.out.in_a_whole_record = record.or(more.out.in_a_whole_record);
                    one.level = two.level;
                    return Ok(one);
                }
            }
        }
        self.once(tc)
    }
}

impl Family {
    /// Leaves the occurrences that typing ties to the term, if that gives a well-typed family. It has no bound of its own, but gives up
    /// (`None`) on more occurrences than a try has steps.
    fn leaves_the_tied(&mut self, tc: &mut Tc, priced: bool) -> Option<()> {
        let n = self.found.out.count;
        (n <= A_TRY).then_some(())?;
        if n >= 2
            && let Some((body, left)) = self.look.search(tc).each_by_itself(tc, n as u32, priced)
            && let level @ Some(_) = self.look.level(tc, body)
        {
            (self.found.body, self.level, self.left) = (Some(body), level, left);
        }
        Some(())
    }

    /// The same as a try of its own. Whether it gave up.
    fn tries_the_tied(&mut self, tc: &mut Tc, priced: bool) -> bool {
        let done = tc.within(A_TRY, |tc| self.leaves_the_tied(tc, priced));
        let gave_up = done.flatten().is_none();
        tc.matcher.cut_short.update(|was| was || gave_up);
        gave_up
    }
}

/// One more search, kept only if it gives a well-typed family within `steps`.
fn tried(tc: &mut Tc, steps: u64, read: impl FnOnce(&mut Tc) -> Res<Family>) -> Option<Family> {
    let it = tc.within(steps, read)?.ok()?;
    it.level.is_some().then_some(it)
}

/// The calls that take a record whole are opened, as long as that shows more of them.
fn around_records(tc: &mut Tc, plainly: &Look, first: &[DefId]) -> Option<Family> {
    let (mut look, mut new) = (plainly.clone(), first.to_vec());
    while !new.is_empty() {
        look = look.opening(&new);
        let mut it = look.clone().once(tc).ok()?;
        if it.level.is_none() {
            it.leaves_the_tied(tc, true);
        }
        if it.level.is_some() {
            return Some(it);
        }
        new = it.found.out.kept_around_a_record;
        new.retain(|d| !look.opened.contains(d));
    }
    None
}

/// The tries after an ill-typed family, the cheap ones first. If none serves: the first family as it was, and whether a bound kept tied
/// occurrences from being found.
fn further(tc: &mut Tc, look: &Look, mut first: Family) -> (Family, bool) {
    if let Some(it) = tried(tc, A_TRY, |tc| look.with(|it| it.plain = true).first(tc)) {
        return (it, false);
    }
    let gave_up = first.tries_the_tied(tc, true);
    if first.level.is_some() {
        return (first, false);
    }
    let around = &first.found.out.kept_around_a_record;
    let in_a_record = first.found.out.in_a_whole_record.is_some();
    let held = |plain| look.with(|it| (it.held, it.plain) = (true, plain));
    let whole = look.opening(around).with(|it| it.only = Some(Turn::Whole));
    let found = (tc.within(A_TRY, |tc| around_records(tc, look, around)))
        .flatten()
        .or_else(|| tried(tc, IN_THE_CASES, |tc| held(false).once(tc)))
        .or_else(|| in_a_record.then(|| tried(tc, A_TRY, |tc| whole.once(tc)))?)
        .or_else(|| tried(tc, IN_THE_CASES, |tc| held(true).once(tc)));
    if let Some(it) = found {
        return (it, false);
    }
    let gave_up = gave_up && first.tries_the_tied(tc, false);
    (first, gave_up)
}

/// Rewrites `call.whole` by equation `k`.
pub fn step(tc: &mut Tc, call: &mut Call, k: usize, path: &Path) -> Res<Step> {
    let look = Look::new(tc, call.whole, (path.from, path.at), &call.list.opened);
    let before = std::mem::replace(&mut tc.doing, call.doing(k));
    tc.reads_texts = call.list.is_the_last(k);
    let found = look.clone().first(tc).map(|first| {
        let ill_typed = first.found.body.is_some() && first.level.is_none();
        let searched = first.searched;
        let it = if ill_typed {
            further(tc, &look, first)
        } else {
            (first, false)
        };
        (it, tc.steps() - searched)
    });
    tc.reads_texts = false;
    let ((family, gave_up), steps) = found?;
    let Some(body) = family.found.body else {
        return Err(call.no_occurrence(tc, k, path, &look, &family.found));
    };
    let Some(level) = family.level else {
        return Err(call.ill_typed(tc, (look.start, body), &family.found, gave_up));
    };
    tc.doing = before;
    call.whole = tc.left(body, path.to);
    call.may_be_open = tc.m.first_open(path.to).is_some();
    let (x, i) = (tc.m.name("x"), tc.m.out().var(0));
    let at = tc.m.quote(tc.cx, path.at);
    let [at, e] = [at, path.term].map(|t| tc.m.shift(t, 1));
    let (e, under) = (tc.mk(Node::ExtApp(e, &[i])), tc.m.shifted(body, 1, 1));
    let line = tc.m.out().let_in(x, at, e, under);
    call.tells_of(tc, k, path, (&family, body), steps);
    Ok(Step {
        line,
        level,
        right: path.right,
    })
}
