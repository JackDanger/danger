// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `assumption` (s4 §4.13): the goal by its parts, from the listed terms, the hypotheses and their fields, by conversion. No lemma is applied.

use crate::added::*;
use crate::fields::{self, Cut, Fields, Structures};
use crate::no::{Class, Part};
use crate::search::fit::Rule;
use crate::search::seeker::Seeker;
use crate::search::{List, determined};
use crate::{Given, Made, No, Res, Tc};
use antt_tree::finding::Kind;
use antt_values::{Map, Node, RecId, Tm, Val};

/// How many of the parts that have no proof a refusal shows, and the steps of the look for those after the first.
const SHOWN: (usize, u64) = (12, 1_000_000);

/// What one try puts at hand. A goal that needs less does not pay for more.
#[derive(Clone, Copy, PartialEq)]
enum Takes {
    Nothing,
    NoField,
    /// the fields within the walk's counts
    Near,
    All,
    /// also those of records above Type 0 that are no structures
    Large,
}

/// A part that has no proof; how many binders of the goal's it begins with; the outermost declared record around it, with how many of those lie inside that.
type Left = (Tm, u32, Option<(u32, Tm)>);

struct Try {
    takes: Takes,
    at_hand: Vec<(Val, Val)>,
    /// a walk over fields has met its counts
    cut: bool,
    /// a walk has met a field that may be no structure
    large: bool,
    known: Structures,
    /// the records that were built, by goal and context
    proved: Map<(Val, Val), Val>,
    /// past how many more parts with no proof the try goes on
    goes_on: Option<usize>,
    /// a longer look has more to tell
    more: bool,
    /// this is the longer look
    last: bool,
    /// the first part with no proof, if it is a declared record
    record: Option<RecId>,
}

impl Try {
    fn lay_out(&mut self, seeker: &mut Seeker, roots: &[(Val, Val)]) -> Fields {
        let walked = if matches!(self.takes, Takes::Nothing | Takes::NoField) {
            &[]
        } else {
            roots
        };
        let found = fields::once(
            seeker.tc,
            seeker.cx.depth,
            (walked, self.takes == Takes::Near),
            (self.takes == Takes::Large, &mut self.known),
        );
        self.cut |= found.missed.cut != Cut::No;
        self.large |= found.may_be_no_structure;
        self.at_hand
            .extend(roots.iter().filter(|_| self.takes != Takes::Nothing));
        self.at_hand
            .extend(found.fields.iter().map(|it| (it.value, it.ty)));
        found
    }

    /// A proof; or the parts that have none, as types of the context in hand. `whole`: it is the call's goal, beneath its binders.
    fn prove(
        &mut self,
        seeker: &mut Seeker,
        goal: Val,
        whole: bool,
    ) -> Res<Result<Val, Vec<Left>>> {
        let cx = seeker.cx;
        seeker.tc.m.deeper();
        if let Some(path) = seeker.tc.refl(cx, goal) {
            return Ok(Ok(seeker.tc.m.eval_in(cx.env, path)));
        }
        if let Some(it) = self
            .at_hand
            .iter()
            .find(|it| seeker.tc.one_former(goal, it.1) && seeker.converts(goal, it.1))
        {
            return Ok(Ok(it.0));
        }
        // a constant with levels, at the goal's
        for n in (0..seeker.rules.has.facts.len()).filter(|_| self.takes != Takes::Nothing) {
            if let Some(proof) = (seeker.fits(&Rule::Fact(n), goal)).and_then(|it| seeker.made(it))
            {
                return Ok(Ok(proof.val));
            }
        }
        let written = |seeker: &mut Seeker, ty| seeker.tc.m.quote(cx, ty);
        if let Some((dom, pi)) = seeker.tc.term_pi(goal) {
            let (had, mut left) = (self.at_hand.len(), Vec::new());
            let entered = seeker.enters(pi, |seeker, inner| {
                let bound = seeker.hypotheses.last().map(|it| (it.var, it.ty));
                self.lay_out(seeker, bound.as_slice());
                Ok(self
                    .prove(seeker, inner, whole)?
                    .map_err(|parts| left = parts)
                    .ok())
            })?;
            self.at_hand.truncate(had);
            if let Some(proof) = entered {
                return Ok(Ok(proof));
            }
            let (dom, name) = (
                written(seeker, dom),
                seeker.tc.m.terms.binder(seeker.tc.m.text_in(pi)),
            );
            let under = |it: Left| (seeker.tc.m.out().pi(name, dom, it.0), it.1 + 1, it.2);
            return Ok(Err(left.into_iter().map(under).collect()));
        }
        let head = seeker.tc.m.force(goal);
        let declared = fields::declared_record(seeker.tc.m, head);
        if let Some(&proof) = self.proved.get(&(head, cx.env.list)) {
            return Ok(Ok(proof));
        }
        let by_fields = seeker
            .tc
            .m
            .record_fields(head)
            .filter(|_| seeker.tc.goes_by_fields(cx, head));
        let Some((at, types, labels)) = by_fields else {
            self.record = self
                .record
                .or(declared.filter(|_| self.goes_on.is_some() && !self.last));
            self.goes_on = self.goes_on.and_then(|it| it.checked_sub(1));
            return Ok(Err(vec![(written(seeker, goal), 0, None)]));
        };
        let (mut parts, mut left) = (Vec::new(), Vec::new());
        for (here, &part) in types.iter().enumerate() {
            let part = seeker.tc.m.eval_with(at, &parts, part);
            parts.push(match self.prove(seeker, part, false)? {
                Ok(proof) => proof,
                Err(more) => {
                    left.extend(more);
                    self.more |= here + 1 < types.len();
                    if self.goes_on.is_none()
                        || types[here + 1..]
                            .iter()
                            .zip(0..)
                            .any(|(&ty, x)| seeker.tc.m.terms.mentions(ty, x, x + 1))
                    {
                        break;
                    }
                    Val::DEAD
                }
            });
        }
        if !left.is_empty() && !whole && declared.is_some() {
            self.more = true;
            let record = self.last.then(|| written(seeker, goal));
            left.iter_mut()
                .for_each(|it| it.2 = record.map(|record| (it.1, record)));
        }
        if !left.is_empty() {
            return Ok(Err(left));
        }
        let proof = seeker.tc.m.record_value(labels, &parts);
        self.proved.insert((head, cx.env.list), proof);
        Ok(Ok(proof))
    }
}

pub fn assumption(tc: &mut Tc, given: Given) -> Res<Made> {
    let list = List::read(tc, &given, false)?;
    determined(tc, "assumption-goal-is-not-determined")?;
    tc.doing = Part::Word("assumption-looks");
    let (cx, goal, mut rules) = (tc.cx, tc.goal, list.rules());
    let mut roots = Vec::from_iter(list.givens.iter().map(|it| (it.val, it.ty)));
    for it in list.facts.iter().filter(|it| it.of.levels.is_empty()) {
        let t = tc.lemma_term(&it.of.lemma, cx.depth, &[]);
        roots.push((tc.m.eval_in(cx.env, t), it.of.whole));
    }
    rules.has.givens.clear();
    rules.has.facts = list
        .facts
        .iter()
        .filter(|it| it.of.args.is_empty() && !it.of.levels.is_empty())
        .cloned()
        .collect();
    (rules.left, rules.rounds.second) = ((u32::MAX, u32::MAX), true);
    let seeker = &mut Seeker::new(tc, &mut rules, cx);
    roots.extend(seeker.hypotheses.iter().rev().map(|it| (it.var, it.ty)));
    let (mut last, mut next) = (None, Some(Takes::Nothing));
    while let Some(takes) = next {
        let mut it = Try {
            takes,
            at_hand: Vec::new(),
            cut: false,
            large: false,
            known: Structures::default(),
            proved: Map::default(),
            goes_on: Some(0),
            more: false,
            last: false,
            record: None,
        };
        let steps = if takes == Takes::Large {
            fields::STEPS
        } else {
            u64::MAX
        };
        let tried = crate::tc::within(
            seeker,
            |seeker| seeker.tc,
            steps,
            |seeker| (it.lay_out(seeker, &roots), it.prove(seeker, goal, true)),
        );
        // (what is spelled as it is wanted comes first)
        let again = |seeker: &mut Seeker| seeker.tc.turns_to_eta().then_some(Takes::Nothing);
        let Some((walked, came_to)) = tried else {
            (seeker.cx, next) = (cx, again(seeker));
            seeker.hypotheses.retain(|it| it.level < cx.depth);
            continue;
        };
        let left = match came_to? {
            Ok(proof) => {
                let tc = &mut *seeker.tc;
                if (tc.read_by_others() || tc.stands.unfoldable) && takes != Takes::Nothing {
                    tc.note(tc.at, "assumption-is-read-by-others", Vec::new());
                }
                return Ok(Made::of(tc.m.quote_at(cx, proof, goal)));
            }
            Err(left) => left,
        };
        next = match takes {
            Takes::Nothing => Some(Takes::NoField),
            Takes::NoField => Some(Takes::Near),
            Takes::Near if it.cut => Some(Takes::All),
            Takes::Near | Takes::All if it.large => Some(Takes::Large),
            _ => again(seeker),
        };
        last = Some((left, walked, it));
    }
    let no = No::new(
        Kind::NoProofFound,
        Class::NothingFound,
        "assumption-not-at-hand",
        seeker.tc.at,
    );
    seeker.tc.has_refused(&no);
    let (mut left, walked, mut it) = last.expect("the tries were made");
    let tried = seeker.tc.stands.tried;
    let shut = it
        .record
        .and_then(|r| fields::shut(seeker.tc, r))
        .unwrap_or(Part::Absent);
    let mut and_more = false;
    if it.more && !tried {
        (seeker.cx, it.goes_on, it.last) = (cx, Some(SHOWN.0), true);
        seeker.hypotheses.retain(|it| it.level < cx.depth);
        let steps = seeker.tc.for_a_step(SHOWN.1);
        match crate::tc::within(
            seeker,
            |seeker| seeker.tc,
            steps,
            |seeker| it.prove(seeker, goal, true),
        ) {
            Some(all) => left = all?.err().unwrap_or(left),
            None => seeker
                .tc
                .note(seeker.tc.at, "assumption-names-the-first-alone", Vec::new()),
        }
        and_more = left.len() > SHOWN.0;
    }
    let (first, mut once) = (left[0].0, Vec::<Left>::new());
    left.into_iter()
        .take(SHOWN.0)
        .for_each(|it| once.extend((!once.iter().any(|had| had.0 == it.0)).then_some(it)));
    let also = Part::List(
        once[1..]
            .iter()
            .map(|it| Part::computed(cx, it.0))
            .collect(),
    );
    let no = no
        .with("left", Part::computed(cx, first))
        .with("also_left", also)
        .with("and_more", Part::Flag(and_more));
    let part = |&(it, under, within): &Left| {
        let within = within.map(|(inside, record)| {
            let (mut at, mut rest) = (cx, it);
            for _ in inside..under {
                let Node::Pi(dom, cod) = seeker.tc.m.node(rest) else {
                    unreachable!("a binder")
                };
                let dom = seeker.tc.m.eval_in(at.env, dom);
                (at, rest) = (seeker.tc.m.assume(at, dom).0, cod);
            }
            [
                ("outside", Part::Number((under - inside).into())),
                ("record", Part::Tm(at, record)),
            ]
        });
        Part::Row(
            [
                ("part", Part::Tm(cx, it)),
                ("binders", Part::Number(under.into())),
            ]
            .into_iter()
            .chain(within.into_iter().flatten())
            .collect(),
        )
    };
    let parts = Part::List(once.iter().filter(|_| !tried).map(part).collect());
    Err(no
        .with("fields", walked.missed.told(cx))
        .with("shut", shut)
        .with("@parts", parts))
}
