// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A goal that is a record of independent fields: each part is a goal of the call's own.

use super::course::{AtHand, Call, Done, Ended, Found, GoesOn, Of, SHARE};
use super::fit::Built;
use super::proof::{Head, Making, Proof};
use super::seeker::Seeker;
use super::shapes::constructor;
use super::words::{Left, Tried};
use crate::no::Res;
use antt_tree::looks::ForATest;
use antt_values::{Name, Val};

/// The parts have what is left of so many steps of the attempt, if that is more than a share.
const OF_THE_ATTEMPT: u64 = 5_000_000;

impl Call<'_, '_, '_> {
    /// Its constructor, if no field's type depends on another; and the labels.
    fn by_parts(&mut self, goal: Val) -> Option<(Built, Vec<Name>)> {
        let head = self.tc.m.force(goal);
        let labels = self.tc.m.record_fields(head)?.2;
        let built = constructor(self.tc, self.tc.cx, head).filter(|it| !it.2.contains(&false))?;
        Some((built, self.tc.m.terms.labels(labels).to_vec()))
    }

    pub fn has_parts(&mut self, goal: Val) -> bool {
        self.applies_rules() && self.by_parts(goal).is_some()
    }

    pub fn whole_or_by_parts(&mut self, goal: Val, of: Of) -> Res<Result<Found, Tried>> {
        let mut tried = Tried::default();
        match self.course(goal, of, &mut tried) {
            Ok(()) => Ok(Err(tried)),
            Err(Done::Found(found)) => Ok(Ok(found)),
            Err(Done::Refused(no)) => Err(no),
        }
    }

    /// The means, then the parts; `grind` before those or last.
    fn course(&mut self, goal: Val, of: Of, tried: &mut Tried) -> GoesOn {
        self.tc.m.deeper();
        self.means(goal, of, tried)?;
        let parts = (self.depth > 0).then(|| self.by_parts(goal)).flatten();
        let (own, levels, free) = match of {
            Of::TheCall => (true, self.parts, false),
            Of::APart { levels, free, .. } => (false, levels, free),
        };
        let mut had = Vec::new();
        if let Some(((_, telescope, _), labels)) = parts.as_ref().filter(|_| tried.has.records) {
            had = self.proved_by_themselves(*telescope, labels.len(), tried)?;
            let left = labels.iter().zip(&had).filter(|it| !*it.1);
            tried.fields_left = left.map(|it| *it.0).collect();
        }
        if tried.ran_to_the_end {
            self.last_means(goal, own, tried)?;
        }
        let parts = parts.filter(|_| tried.goes_on && self.fits > 0);
        tried.cut_short |= parts.is_some() && levels == 0;
        if let Some(parts) = parts.filter(|_| levels > 0) {
            if own {
                if !tried.grind_refused && self.grind_before_parts(goal) {
                    self.asks_grind_for(goal, tried)?;
                }
                let apart = self.kept.began + self.asked.spent.iter().sum::<u64>();
                let used = self.tc.steps().saturating_sub(apart);
                let steps = self.share(OF_THE_ATTEMPT).saturating_sub(used);
                let for_a_test = self.tc.looks.for_a_test(ForATest::StepsForParts);
                let steps = for_a_test.unwrap_or(steps.max(self.share(SHARE)));
                self.doing("search-tries-a-part", goal, tried);
                self.parts_have = (steps, None);
            }
            let met = self.rules.search.met;
            if let Some(proof) = self.each_part(parts, &had, (levels - 1, free), tried)? {
                return Err(Done::Found((proof, "ItsParts")));
            }
            self.rules.search.met = met;
        }
        tried.asked_last = own && !tried.grind_refused && !tried.grind_ran_on;
        if tried.asked_last {
            self.asks_grind_for(goal, tried)?;
        }
        Ok(())
    }

    /// Of each field, whether the means that were tried last prove it at a depth one less, under a variable for each that is left.
    /// Empty, if the look breaks off.
    fn proved_by_themselves(
        &mut self,
        mut telescope: Val,
        fields: usize,
        tried: &mut Tried,
    ) -> Res<Vec<bool>> {
        let (mut cx, from, mut had) = (self.tc.cx, self.tc.cx.depth, Vec::new());
        let (met, marks) = (self.rules.search.met, self.tc.marks());
        self.as_it_was_tried(tried);
        self.gives(Some(self.share(SHARE)));
        while let Some((ty, pi)) = self.tc.term_pi(telescope).filter(|_| had.len() < fields) {
            (self.rules.left, self.rules.spent) = ((self.depth - 1, self.fits), false);
            let mut seeker = Seeker::new(self.tc, &mut self.rules, cx);
            seeker.hypotheses.retain(|it| it.level < from);
            let proof = seeker.deepens(ty, self.depth - 1)?.ok();
            if self.rules.gave_up {
                had.clear();
                break;
            }
            had.push(proof.is_some());
            let field = proof.map(|it| it.val).unwrap_or_else(|| {
                let x;
                (cx, x) = self.tc.m.assume(cx, ty);
                x
            });
            telescope = self.tc.m.pi_cod(pi, field);
        }
        (self.rules.rewrites, self.rules.rounds.second) = (false, false);
        self.rules.search.met = met;
        self.tc.put_back(marks);
        if let Some((at, ended)) = tried.rewrote {
            tried.passes[at] = self.rewriting_pass(ended, self.share(SHARE));
        }
        Ok(had)
    }

    /// The means of the last search that ran to its end.
    pub fn as_it_was_tried(&mut self, tried: &Tried) {
        self.puts(tried.at_hand);
        self.rules.search.may = tried.has;
        self.rules.rounds.second = tried.reads_under_binders;
        self.rules.rewrites = tried.rewrote.is_some_and(|it| it.1 != Ended::BrokeOff)
            && !self.rules.search.rewriting.ran_out;
    }

    /// The first part that has no proof ends it, and is told in `tried.left`.
    fn each_part(
        &mut self,
        ((head, telescope, _), labels): (Built, Vec<Name>),
        had: &[bool],
        (levels, free): (u32, bool),
        tried: &mut Tried,
    ) -> Res<Option<Proof>> {
        let (cx, n) = (self.tc.cx, labels.len());
        let mut order = Vec::from_iter(0..n);
        let had = |k: usize| had.get(k) == Some(&true);
        // the types, if no text of one names an earlier field
        let (mut types, mut rest) = (Some(Vec::new()), telescope);
        while let Some((ty, pi)) = self.tc.term_pi(rest).filter(|_| types.is_some()) {
            types.take_if(|_| self.tc.mentions_its_variable(pi));
            types.iter_mut().for_each(|it| it.push(ty));
            let unnamed = self.tc.rigid(ty).1;
            rest = self.tc.m.pi_cod(pi, unnamed);
        }
        if types.is_some() {
            order.sort_by_key(|&k| had(k));
        }
        let (mut proofs, mut rest) = (vec![None; n], telescope);
        for k in order {
            let (ty, pi) = match &types {
                Some(types) => (types[k], Val::NONE),
                None => self.tc.term_pi(rest).expect("a field"),
            };
            let mut seeker = self.seeker();
            let written = seeker.written(ty);
            let same = |it: &&(Proof, Val)| seeker.written(it.1) == written;
            let again: Option<Proof> = proofs.iter().flatten().find(same).map(|it| it.0);
            let (had_a_proof, (steps, from)) = (had(k), self.parts_have);
            let free = free || had_a_proof;
            let now = self
                .tc
                .steps()
                .saturating_sub(self.asked.spent.iter().sum());
            let spent = now.saturating_sub(from.unwrap_or(now)) > steps;
            self.parts_have.1 = from.or(Some(now));
            let came = match again {
                Some(proof) => Ok((proof, "")),
                None if spent && !free => Err(None),
                None => {
                    self.begins_a_part();
                    let of = Of::APart {
                        levels,
                        had_a_proof,
                        free,
                    };
                    let came = self.whole_or_by_parts(ty, of)?;
                    if let Some(&found) = came.as_ref().ok().filter(|it| it.1 != "ItsParts") {
                        self.puts(AtHand::Facts);
                        self.has_served(found);
                    }
                    came.map_err(Some)
                }
            };
            let proof = match came {
                Ok((proof, _)) => proof,
                Err(its) => {
                    let inner = its.as_ref().and_then(|it| it.left.clone());
                    let mut left = inner.unwrap_or(match its {
                        None => Left::new(Err(steps)),
                        Some(ref its) => Left::new(Ok((ty, its.of_a_part()))),
                    });
                    left.path.insert(0, labels[k]);
                    tried.counted_twice |= its.as_ref().is_some_and(|it| it.counted_twice);
                    tried.cut_short |= its.is_none_or(|it| it.met().is_some());
                    tried.left = Some(left);
                    return Ok(None);
                }
            };
            tried.fields_left.retain(|it| *it != labels[k]);
            proofs[k] = Some((proof, ty));
            if types.is_none() {
                rest = self.tc.m.pi_cod(pi, proof.val);
            }
        }
        let (Head::Body(body), args) = (head, Vec::from_iter(proofs.into_iter().flatten())) else {
            unreachable!("a record's value")
        };
        let values = Vec::from_iter(args.iter().map(|it| it.0.val));
        let val = self.tc.m.eval_with(cx.env, &values, body);
        let made = Making::Applied((head, cx.depth), args, Vec::new());
        Ok(Some(self.hands(val, made)))
    }
}
