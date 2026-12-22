// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Fills holes. antt never solves a hole, so each query checks the text with `_` or a call of `search` in the hole's place, and mostly reads the term off a `let`.

use super::split::{fresh, left_open, refused_at, with_edits};
use super::{
    Edit, Surface, SurfaceAnalysis, in_the_hole, recovery, refine::outside_quotes, refine::parts,
};
use crate::report::{ConstraintRef, Goal, abridged};
use crate::session::Checked;
use crate::span::Span;
use std::ops::Range;

/// What antt finds with `_` in the place of holes ([`Surface::constraints`]). A hole is shown by its number, as in a goal.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Constraints {
    /// each hole whose `_` is solved, whole or in part, with the term, which may not check if written there
    pub solved: Vec<(antt_ide::Span, String)>,
    /// the comparisons that wait, in the text's order ([`crate::report::constraint_text`] words one)
    pub waiting: Vec<ConstraintRef>,
    /// each written `_`, omitted argument or level that stays open, with the number by which this answer shows it in its declaration
    pub blanks: Vec<(antt_ide::Span, String)>,
}

/// How often one edit of each refused declaration is given up, before all of its edits are.
const ROUNDS: usize = 5;

impl Surface {
    /// What antt finds for the holes of the declaration whose hole touches `offset`, or of all declarations if no hole does. `seen` is this front end's analysis of `text`. A hole where the text that shows `_` is refused stays a hole; the one at `offset` is then asked about by itself.
    /// It costs one check, or about seven if some are refused.
    pub fn constraints(
        &self,
        (path, text): (&str, &str),
        seen: &SurfaceAnalysis,
        offset: u32,
    ) -> Result<Constraints, String> {
        let declaration = |goals: &[Goal]| Some(goals.first()?.id.rsplit_once("/?")?.0.to_owned());
        let here = seen.hole_at(offset);
        if here.is_none() && seen.touches_a_hole(text, offset) {
            return Err(super::NO_HOLE.to_owned());
        }
        let is_asked = |(at, goals): &&(Span, Vec<Goal>)| {
            here.is_none_or(|here| declaration(&here.1) == declaration(goals))
                && !(seen.aside.contains(at) || seen.is_in_a_probe(*at))
        };
        let plain = recovery::without_comments(text);
        let (name, beside) = (free_name(seen, "it"), free_name(seen, "to_show_it"));
        let blank = |(hole, goals): &(Span, Vec<Goal>)| Edit {
            span: (*hole).into(),
            text: shown((&name, &beside), &plain, (*hole, goals), "_"),
        };
        let mut edits = Vec::from_iter(seen.goals.iter().filter(is_asked).map(blank));
        let (checked, written) = self.as_many((path, text), &mut edits)?;
        if let Some(stop) = &checked.stopped {
            return Err(abridged(&stop.words()));
        }
        let back = |place: Span| {
            let one = |at: u32, within: fn(antt_ide::Span) -> u32| {
                let Some(last) = written.partition_point(|it| it.start <= at).checked_sub(1) else {
                    return at;
                };
                let (now, was) = (&written[last], edits[last].span);
                match at.checked_sub(now.end) {
                    Some(past) => was.end + past,
                    None if at == now.start => was.start,
                    None => within(was),
                }
            };
            let (start, end) = (one(place.start, |it| it.start), one(place.end, |it| it.end));
            Span { start, end }
        };
        let declared = |at: u32| checked.decls.iter().rposition(|d| back(d.span).start <= at);
        let mut found = Constraints::default();
        for d in &checked.decls {
            let its = declared(back(d.span).start);
            if here.is_some_and(|here| declared(here.0.start) != its) {
                continue;
            }
            if let (Some(error), Some(_)) = (d.errors.first(), here) {
                return Err(abridged(&error.words()));
            }
            let open = || (d.goals.iter().flat_map(|g| &g.decides)).chain(&d.obligations);
            // (the number of the hole in whose place the blank `mark` stands)
            let of_a_hole = |mark: &str| {
                let at = open().find(|it| it.id == mark)?.span;
                let k = (edits.iter().zip(&written)).position(|(edit, now)| {
                    edit.text.find(" = _ ").map(|it| now.start + it as u32 + 3) == Some(at.start)
                })?;
                let id = &seen.hole_at(edits[k].span.start)?.1.first()?.id;
                Some(id.rsplit('/').next()?.split('.').next()?.to_owned())
            };
            for it in open() {
                if !written.iter().any(|now| now.contains(&it.span.start)) {
                    found.blanks.push((back(it.span).into(), it.id.clone()));
                }
                found
                    .waiting
                    .extend(it.constraints.iter().map(|it| ConstraintRef {
                        lhs: with_marks_as(&it.lhs, &of_a_hole),
                        rhs: with_marks_as(&it.rhs, &of_a_hole),
                        site: back(it.site),
                        ..it.clone()
                    }));
            }
            for (edit, now) in edits.iter().zip(&written) {
                let Some(value) = value(&d.goals, &name, (edit, now)) else {
                    continue;
                };
                let own = |head: &str| {
                    (open().find(|it| it.id == head)).is_some_and(|it| now.contains(&it.span.start))
                };
                if !value.split(' ').next().is_some_and(own) {
                    found
                        .solved
                        .push((edit.span, with_marks_as(&value, &of_a_hole)));
                }
            }
        }
        // (a `let` is refused as the argument of a recursive call)
        if let Some((hole, _)) = here.filter(is_asked)
            && edits.iter().all(|it| it.span != (*hole).into())
        {
            let term = self.of_a_blank_for((path, text), *hole);
            (found.solved).extend(
                term.filter(|it| is_whole(it))
                    .map(|it| ((*hole).into(), it)),
            );
        }
        found.solved.sort();
        found.waiting.sort_by_key(|it| it.site);
        found.waiting.dedup();
        found.blanks.sort();
        found.blanks.dedup();
        Ok(found)
    }

    /// The edits that fill the empty hole that touches `offset`, or each empty hole if none does, with what antt puts for a `_` in its place. They were accepted in one check. It costs the checks of
    /// [`Self::constraints`], and as many again at most. `Err`: why there is none, in words.
    pub fn solve(
        &self,
        (path, text): (&str, &str),
        seen: &SurfaceAnalysis,
        offset: u32,
    ) -> Result<Vec<Edit>, String> {
        let here = seen
            .hole_at(offset)
            .map(|_| seen.hole_to_fill(text, offset));
        let here = here.transpose()?;
        if here.as_ref().is_some_and(|it| !it.2.is_empty()) {
            return Err("the text in this hole would be lost. Empty the hole first".to_owned());
        }
        let plain = recovery::without_comments(text);
        let fills = |(span, term): (antt_ide::Span, String)| {
            let hole = Span::new(span.start as usize, span.end as usize);
            let wanted = here.as_ref().is_none_or(|it| it.0 == hole);
            let text = (wanted && in_the_hole(text, hole).is_empty() && is_whole(&term))
                .then(|| seen.written_for(&plain, hole, &term, true))?;
            Some(Edit { span, text })
        };
        let solved = self.constraints((path, text), seen, offset)?.solved;
        let mut edits = Vec::from_iter(solved.into_iter().filter_map(fills));
        match (&here, &edits[..]) {
            (Some(_), []) => return Err("antt can't determine this hole's term yet".to_owned()),
            (Some(here), [one, ..]) => drop(self.accepted((path, text), (one, here.1))?),
            (None, []) => {}
            (None, _) => {
                let (checked, written) = self.as_many((path, text), &mut edits)?;
                let mut open = written.iter().map(|it| left_open(it, &[], &checked));
                edits.retain(|_| open.next() == Some(None));
            }
        }
        let some = Some(edits).filter(|it| !it.is_empty());
        some.ok_or("antt can't fill any empty hole here".to_owned())
    }

    /// The edit that fills the hole that touches `offset` with what `search` finds, over the terms in the hole: `{! a b !}` asks `search (a, b)`. If the term that it finds cannot be written there, the call itself
    /// fills the hole. If `search` fails at an empty hole, the edit of [`Self::solve`] is tried. It mostly costs two or three checks. `Err`: why there is none, in words.
    pub fn auto(
        &self,
        (path, text): (&str, &str),
        seen: &SurfaceAnalysis,
        offset: u32,
    ) -> Result<Edit, String> {
        let (hole, goals, inside) = seen.hole_to_fill(text, offset)?;
        let tactic = ("search".to_owned(), antt_ide::TokenKind::Keyword);
        let is_hidden = ([hole.start, text.len() as u32].iter())
            .any(|at| !seen.names_at(*at).contains(&tactic));
        let search = if is_hidden { "Prim.search" } else { "search" };
        let call = match parts(&inside, " ").join(", ") {
            list if list.is_empty() => search.to_owned(),
            list => format!("{search} ({list})"),
        };
        let (plain, span) = (recovery::without_comments(text), hole.into());
        let given = |term: &str| {
            let new = seen.written_for(&plain, hole, term, true);
            let edit = Edit { span, text: new };
            self.accepted((path, text), (&edit, goals)).map(|_| edit)
        };
        let (name, beside) = (free_name(seen, "it"), free_name(seen, "to_show_it"));
        let new = shown((&name, &beside), &plain, (hole, goals), &call);
        let edit = Edit { span, text: new };
        let solved = |why| {
            let edits = self.solve((path, text), seen, offset).ok();
            edits.and_then(|mut it| it.pop()).ok_or(why)
        };
        let found = match self.accepted((path, text), (&edit, &[])) {
            Ok(checked) => (checked.decls.iter())
                .find_map(|d| value(&d.goals, &name, (&edit, &edit.written()))),
            // (a refusal that quotes the `let` is about text that nobody wrote)
            Err(why) if !why.contains(&beside) => return solved(why),
            Err(_) => None,
        };
        let found = found.filter(|it| is_whole(it));
        (found.and_then(|it| given(&it).ok())).map_or_else(|| given(&call).or_else(solved), Ok)
    }

    /// Checks `text` with `edits`, and removes refused ones until the rest are accepted; returns that check and where each edit stands. In a refused declaration the edit nearest to the error goes first.
    fn as_many(
        &self,
        text: (&str, &str),
        edits: &mut Vec<Edit>,
    ) -> Result<(Checked, Vec<Range<u32>>), String> {
        let mut round = 0;
        loop {
            let checked = match self.check_with(text, edits, self.options.allow_holes) {
                Err(_) if edits.is_empty() => {
                    self.check_with(text, edits, self.options.allow_holes)?
                }
                checked => checked?,
            };
            let written = with_edits(text.1, edits).1;
            let refused = Vec::from_iter(
                written
                    .iter()
                    .map(|it| Some(refused_at(it, &checked)?.span)),
            );
            if refused.iter().all(Option::is_none) {
                return Ok((checked, written));
            }
            let gives_up = round >= ROUNDS || checked.stopped.is_some();
            let goes = |k: usize| {
                let far = |j: &usize| {
                    let (now, error) = (&written[*j], refused[*j].unwrap_or_default());
                    (now.start.saturating_sub(error.end)).max(error.start.saturating_sub(now.end))
                };
                let nearest = || {
                    (0..written.len())
                        .filter(|j| refused[*j] == refused[k])
                        .min_by_key(far)
                };
                refused[k].is_some() && (gives_up || nearest() == Some(k))
            };
            let mut stays = (0..written.len()).map(|k| !goes(k));
            edits.retain(|_| stays.next() == Some(true));
            round += 1;
        }
    }
}

/// A name that nothing in the text or its header has.
fn free_name(seen: &SurfaceAnalysis, stem: &str) -> String {
    let bound = seen.bound.iter().map(|it| &it.name);
    let taken = || (bound.clone()).chain(seen.names_of_the_header.iter().map(|it| &it.0));
    fresh(stem, &|name| taken().all(|it| it != name))
}

/// Text for the place of `hole` that means `term`. The goal of the hole in it shows what `term` comes to, as the value of `name`.
fn shown(
    (name, beside): (&str, &str),
    plain: &str,
    (hole, goals): (Span, &[Goal]),
    term: &str,
) -> String {
    let goal = goals.first().and_then(|it| it.goal.as_ref());
    let is_a_type = goal.is_some_and(|it| matches!(parts(&it.glued, " ")[..], ["Type", _]));
    let ty = if is_a_type { "Type _" } else { "_" };
    let mut text = format!("(let {name} : {ty} = {term} in let {beside} : Type 0 = ? in {name})");
    // (a `do` block further on in the line is read by columns)
    let (before, after) = plain.split_at(hole.end as usize);
    let rest = after.lines().next().unwrap_or_default();
    if rest.split([' ', '(']).any(|it| it == "do") {
        let column = before
            .rsplit('\n')
            .next()
            .unwrap_or_default()
            .chars()
            .count();
        text = text + "\n" + &" ".repeat(column);
    }
    text
}

/// The value of `name` at the hole in the text of `edit`, which stands at `now`. `None` also if it is cut, or differs between branches.
fn value(goals: &[Goal], name: &str, (edit, now): (&Edit, &Range<u32>)) -> Option<String> {
    let hole = now.start + edit.text.rfind('?')? as u32;
    let value = |g: &Goal| {
        let entry = g.context.iter().rfind(|it| it.name == name)?;
        (entry.value.as_ref().filter(|it| !it.cut)).map(|it| it.glued.clone())
    };
    let mut all = Vec::from_iter(goals.iter().filter(|g| g.span.start == hole).map(value));
    all.dedup();
    all.pop().filter(|_| all.is_empty())?
}

/// Where the printed `term` has a `?` that begins a word, which no name does.
fn marks(term: &str) -> impl Iterator<Item = usize> {
    let begins = |at: &usize| {
        term[..*at]
            .chars()
            .last()
            .is_none_or(|c| " ([{⦃".contains(c))
    };
    (outside_quotes(term).filter(|it| it.1 == '?').map(|it| it.0)).filter(begins)
}

/// Whether the printed `term` shows no hole, nothing undetermined and nothing left out.
pub(crate) fn is_whole(term: &str) -> bool {
    marks(term).next().is_none() && !outside_quotes(term).any(|it| "…‹".contains(it.1))
}

/// The printed `term`, with what `new` gives for each `?N`.
fn with_marks_as(term: &str, new: &dyn Fn(&str) -> Option<String>) -> String {
    let (mut all, mut end) = (String::new(), 0);
    for at in marks(term) {
        let digits = term[at + 1..]
            .bytes()
            .take_while(u8::is_ascii_digit)
            .count();
        if let Some(new) = new(&term[at..=at + digits]) {
            all = all + &term[end..at] + &new;
            end = at + 1 + digits;
        }
    }
    all + &term[end..]
}
