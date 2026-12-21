// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is said of a task that stopped, at a limit or on a fault.

use super::*;

/// The most memory that the task may take which computes a closed side of a refusal ([`TaskCx::normal_forms`]).
pub(in crate::session) const CLOSED_SIDE_BYTES: u64 = 512 << 20;

/// How many notes on terms that wait one declaration's report holds; the rest are counted in one
/// more ([`notes_on_what_is_shown`]). (A generated chain of 1,000 such terms with a goal at its end
/// shows 2,001 of them.)
const WAITING_NOTES: usize = 8;

/// The notes that say what a metavariable stands for, made of `waiting` (`Elab::note_the_terms_that_wait`
/// has an entry for EACH term of a task that waits or waited): for those whose `?N` is among `shown`, the
/// first [`WAITING_NOTES`] of them, and one more that counts the rest. After each comes the note at
/// the place that it speaks of ([`crate::report::Waits::noted`]).
fn notes_on_what_is_shown(
    waiting: &[crate::report::Waits],
    shown: &crate::hash::Set<u32>,
) -> Vec<Note> {
    let mut mine = waiting.iter().filter(|w| shown.contains(&w.n));
    let mut out: Vec<Note> = Vec::new();
    for w in mine.by_ref().take(WAITING_NOTES) {
        let (first, second) = w.noted();
        out.push(first);
        out.extend(second);
    }
    if let Some(w) = mine.next() {
        let more = crate::report::waiting_more_text(1 + mine.count());
        out.push(Note::new(w.at, NoteKind::WaitingTerm, more));
    }
    out
}

/// `notes`, and the notes of `waiting` on what they show, or a report's goals, obligations or refusal ([`notes_on_what_is_shown`]).
pub(in crate::session) fn with_what_is_shown(
    mut notes: Vec<Note>,
    waiting: &[crate::report::Waits],
    (goals, unsolved, refusal): (&[Goal], &[crate::elab::meta::Unsolved], Option<&ElabError>),
) -> Vec<Note> {
    use crate::report::{metavariables_shown, metavariables_shown_within};
    if !waiting.is_empty() {
        let mut shown = crate::hash::Set::default();
        metavariables_shown_within(&goals, &mut shown);
        metavariables_shown_within(&unsolved, &mut shown);
        metavariables_shown_within(&refusal, &mut shown);
        for n in &notes {
            metavariables_shown(&n.words(), &mut shown);
        }
        notes.extend(notes_on_what_is_shown(waiting, &shown));
    }
    notes
}

impl<T> Built<T> {
    /// A note at each open blank, with a term that serves each of its readings in a run that guessed. These notes come first.
    pub(in crate::session) fn say_what_would_fit(&mut self, fits: &[crate::elab::meta::Fit]) {
        let mut told = Vec::new();
        // (such a refusal lists no open blanks)
        let refused_for_a_blank = (self.result.as_ref()).is_err_and(|e| e.undetermined().is_some());
        // (beside a refusal in a `where` block: the written blanks, and the blank that the refusal names)
        let in_a_where_block = (self.result.as_ref().err())
            .filter(|e| e.is_of_a_blank_in_a_where_block())
            .map(|e| e.span);
        // (a part of a blank is reported where it was made, and decided where the blank stands)
        let decided_at = |open: &crate::report::Obligation, at| {
            open.span == at || open.decided_by.iter().any(|edit| edit.at == at)
        };
        for (k, (at, what, _, terms)) in fits.iter().enumerate() {
            let of_the_blank = || fits.iter().filter(|fit| (&fit.0, &fit.1) == (at, what));
            // (a text that is read twice leaves two: told once, by a term that both hold)
            let first = !fits[..k].iter().any(|fit| (&fit.0, &fit.1) == (at, what));
            let agreed = |term: &&String| of_the_blank().all(|fit| fit.3.contains(term));
            if first
                && let Some(term) = terms.iter().find(agreed)
                && (refused_for_a_blank
                    || in_a_where_block.is_some_and(|refused| refused == *at || what == "`_`")
                    || self.unsolved.iter().any(|open| decided_at(open, *at)))
            {
                let why = match told.is_empty() {
                    false => ". This is a guess too",
                    true => {
                        ": write it if it is what you mean, or in a proof try `search L`, with the lemma that you call as `L`. That term is a guess from a trial run, which passes over holes and may have guessed other blanks too. Another term may fit, so antt does not choose."
                    }
                };
                let words = match term.contains(' ') {
                    true => format!("`({term})` fits {what}{why}"),
                    false => format!("`{term}` fits {what}{why}"),
                };
                told.push(Note::new(*at, NoteKind::WhichRunIsTold, words));
            }
        }
        self.notes.splice(..0, told);
    }

    /// Keep, of the notes that say what a metavariable stands for, those whose `?N` this
    /// declaration's goals, error, obligations or other notes SHOW ([`notes_on_what_is_shown`]). To be
    /// called when every string of those has been made: after a goal's type has been printed
    /// again (which can bring in a number: a blank that the first print showed may since have
    /// been solved by a term that mentions such a metavariable) and the branches' goals have been
    /// merged; and before the goals get their ids, `f/?2`.
    ///
    /// What is shown is read off the strings themselves
    /// ([`crate::report::metavariables_shown_within`]). So no term is walked, and the work is linear
    /// in a report that has been made already.
    pub(in crate::session) fn keeps_the_notes_of_what_it_shows(&mut self) {
        let (waiting, notes) = (
            std::mem::take(&mut self.waiting),
            std::mem::take(&mut self.notes),
        );
        let told = match &self.result {
            // (a refused declaration's obligations are not reported)
            Err(e) => (&self.goals[..], &[][..], Some(e)),
            Ok(_) => (&self.goals[..], &self.unsolved[..], None),
        };
        self.notes = with_what_is_shown(notes, &waiting, told);
    }
}

impl<T: crate::evacuate::Handles> crate::evacuate::Handles for Built<T> {
    fn each_handle(&mut self, f: &mut dyn FnMut(&mut antt_terms::syntax::TmId)) {
        let Built {
            result,
            unsolved,
            metas,
            goals,
            nf_jobs,
            notes,
            waiting: _,
            info,
            filled,
            // (keys, which keep nothing alive: `rekey`)
            spans: _,
            auxiliary,
        } = self;
        result.each_handle(f);
        auxiliary.each_handle(f);
        unsolved.each_handle(f);
        metas.each_handle(f);
        goals.each_handle(f);
        nf_jobs.each_handle(f);
        notes.each_handle(f);
        info.each_handle(f);
        filled.each_handle(f);
    }
    fn rekey(
        &mut self,
        moved: &dyn Fn(antt_terms::syntax::TmId) -> Option<antt_terms::syntax::TmId>,
    ) {
        let Built {
            result,
            unsolved,
            metas,
            goals,
            nf_jobs,
            notes,
            waiting: _,
            info,
            filled,
            spans,
            auxiliary,
        } = self;
        *spans = std::mem::take(spans).rekeyed(moved);
        result.rekey(moved);
        unsolved.rekey(moved);
        metas.rekey(moved);
        goals.rekey(moved);
        nf_jobs.rekey(moved);
        notes.rekey(moved);
        info.rekey(moved);
        filled.rekey(moved);
        auxiliary.rekey(moved);
    }
}

crate::evacuate::each_field!(MemberOut {
    skeleton,
    determined
});
crate::evacuate::each_field!(AuxReport {
    name,
    what,
    ty,
    body
});

/// Pins a task closure's signature to the higher-ranked shape `Globals::in_task_with_cost`
/// wants (a closure bound to a variable first is not inferred as one).
pub(in crate::session) fn task_fn<T, F>(f: F) -> F
where
    F: for<'v> Fn(
        &antt_terms::eval::Ev<'_, 'v>,
        &mut antt_terms::value::Store<'v>,
        bool,
    ) -> Built<T>,
{
    f
}

/// What [`Goal::normal_note`] says of a goal that is shown beside a refusal at a resource limit ([`GiveupSink::goals_met`]). It is printed
/// after "normal form not shown: ".
const MET_BEFORE_THE_STOP: &str = "antt stopped checking this declaration early: its error and notes say why. This goal is as it stood when antt reached the hole, so a value found later still shows as `?N`";

/// The same of a hole inside a probe's contents, where the run that judged the probe stopped early.
pub(in crate::session) const MET_BEFORE_A_PROBES_STOP: &str = "antt stopped early while it judged the probe around this hole. This goal is as it stood when antt reached the hole, so a value found later still shows as `?N`";

/// `g`, with no form computed from it.
pub(in crate::session) fn met_before_the_stop(mut g: Goal) -> Goal {
    g.met_before_a_stop = true;
    if let Some(goal) = &mut g.goal {
        (goal.normal, g.computed, g.by_shape, g.unfolded_lines) = (None, None, None, None);
        g.normal_note = Some(MET_BEFORE_THE_STOP.into());
    }
    g
}

impl GiveupSink {
    /// The goals of the holes that the task had met when it stopped, taken out of the sink: to be shown beside the refusal, as those found
    /// before any other error are ([`Elaborating::reject`]). Each stands as it did when its hole was met, and says so. What is
    /// made of a goal after its task is not there: the normal form, the computed form, the display by shape.
    fn goals_met(&self) -> Vec<Goal> {
        dedup_goals(self.goals.take())
            .into_iter()
            .map(met_before_the_stop)
            .collect()
    }
}

impl Compared {
    /// The ways of telling of two calls that print as `a` and `b`; `say` makes the sentence around what names the two. Up to
    /// [`crate::report::CALLS_WORTH_SHOWING`] bytes together they are quoted, whatever else the message holds. Two longer ones are
    /// quoted if each is shown whole as a quoted span, or else their definition is named. `in_full` is the first call printed in
    /// full, operators prefix, so that its definition's name comes first.
    fn ways(
        a: &str,
        b: &str,
        in_full: impl Fn() -> String,
        say: impl Fn(String) -> Parts,
    ) -> Vec<(bool, Parts)> {
        let quoted = say(format!("`{a}` and `{b}`"));
        if a.len() + b.len() <= crate::report::CALLS_WORTH_SHOWING {
            return vec![(true, quoted)];
        }
        // (in full, each call prints as its definition's name and then a space: `an_attempt_failed` keeps only a definition applied
        // to arguments, and no name holds a space)
        let in_full = in_full();
        let definition = in_full.split_once(' ').map_or(&*in_full, |(d, _)| d);
        let named = say(format!(
            "two calls of `{definition}` that are too long to quote here (antt's JSON report lists them under `unfolded_first`, each cut at {} bytes)",
            crate::report::SHOWN_CAP
        ));
        let whole = crate::report::is_quoted_whole(a) && crate::report::is_quoted_whole(b);
        (whole.then_some((false, quoted)).into_iter())
            .chain([(false, named)])
            .collect()
    }

    /// The words that end a message beginning with `before`. Every surface cuts a long message at its end
    /// ([`crate::report::abridged`]), and the two types and their legend stand there. So of the ways to tell of the two calls the
    /// first is taken that is marked `true` or with which the message keeps its end; if there is none, nothing is said of them.
    /// Nothing is added to a limit's message after it is made.
    fn after(self, before: &Parts) -> Parts {
        if self.types.is_empty() {
            return Parts::default();
        }
        let with = |calls: &Parts| {
            crate::m![
                " — it stopped while comparing two types",
                calls,
                &self.types
            ]
        };
        let words =
            |said: &Parts| crate::message::antt_syntax::parts(crate::m![before, said].as_slice());
        (self.calls.iter())
            .map(|(always, calls)| (*always, with(calls)))
            .find(|(always, said)| *always || crate::report::keeps_its_end(&words(said)))
            .map_or_else(|| with(&Parts::default()), |(_, said)| said)
    }
}

#[cfg(test)]
mod compared_tests {
    use super::Compared;
    use crate::message::{Parts, antt_syntax};
    use crate::report::SHOWN_CAP;

    /// Of the ways to tell of the two calls the first is taken with which the message is at most [`SHOWN_CAP`] bytes long; one marked
    /// `true` is taken whatever the length; with none, the two types are said alone.
    #[test]
    fn the_fullest_way_that_leaves_the_message_its_end_is_taken() {
        let began = " — it stopped while comparing two types";
        let (quoted, named, types) = (", QUOTED".repeat(100), ", NAMED".to_string(), ": TYPES");
        let say = |always: bool, before: usize| {
            let calls = vec![
                (always, quoted.clone().into()),
                (false, named.clone().into()),
            ];
            let types = types.into();
            let said = Compared { calls, types }.after(&"x".repeat(before).into());
            antt_syntax::parts(said.as_slice())
        };
        let room = |calls: &str| SHOWN_CAP - began.len() - calls.len() - types.len();
        for (always, before, calls) in [
            (false, room(&quoted), &*quoted),
            (false, room(&quoted) + 1, &*named),
            (false, room(&named), &*named),
            (false, room(&named) + 1, ""),
            (true, room(&named) + 1, &*quoted),
        ] {
            assert_eq!(
                say(always, before),
                format!("{began}{calls}{types}"),
                "{always} {before}"
            );
        }
        assert_eq!(Compared::default().after(&"x".into()), Parts::default());
    }

    /// Two calls of up to 600 bytes together have one way, which is said whatever else the message holds. Two longer ones are quoted
    /// or named, neither at any price; where a quoted span would lose its middle, over 1,224 bytes, they are named alone. The name is
    /// the call's first word, whole.
    #[test]
    fn two_short_calls_are_quoted_at_any_price_and_two_long_ones_at_none() {
        let call = |bytes: usize| {
            format!(
                "lib.Bits.bit_or {}",
                "x".repeat(bytes - "lib.Bits.bit_or ".len())
            )
        };
        let named = "<two calls of `lib.Bits.bit_or` that are too long to quote here (antt's JSON report lists them under `unfolded_first`, each cut at 4096 bytes)>";
        for (a, b, ways) in [
            (300, 300, vec![(true, "quoted")]),
            (300, 301, vec![(false, "quoted"), (false, "named")]),
            (1_224, 1_224, vec![(false, "quoted"), (false, "named")]),
            (1_225, 20, vec![(false, "named")]),
            (20, 1_225, vec![(false, "named")]),
        ] {
            let (a, b) = (call(a), call(b));
            let expected: Vec<(bool, Parts)> = (ways.into_iter())
                .map(|(always, way)| match way {
                    "quoted" => (always, format!("<`{a}` and `{b}`>").into()),
                    _ => (always, named.into()),
                })
                .collect();
            assert_eq!(
                Compared::ways(
                    &a,
                    &b,
                    || a.clone(),
                    |the_two| format!("<{the_two}>").into()
                ),
                expected
            );
        }
    }
}

/// A declaration whose elaboration, or the wording of what it found, met a limit on memory, steps or the stack:
/// rejected with the kernel's resource-limit kind at the declaration's name, as a kernel rejection
/// of the finished term would be; what was elaborated so far is gone with the task, but for the goals of the holes that it had met,
/// which [`stopped_built`] puts in. A
/// refusal that the task had found, and was wording when the limit came, is given in the limit's place.
/// `steps`: how many the task had taken.
fn limit_built<T>(
    (e, met): (Refusal, crate::elab::error::LimitMet),
    span: Span,
    sink: &GiveupSink,
    tk: Toks<'_>,
    steps: u64,
) -> Built<T> {
    let src = tk.src();
    // A refusal whose kind and place were known, and whose words were being made when the limit was met, stands. What the limit
    // takes from it: the two types or values, and all that is said or listed with them (the solver's reason, the legend, the report's
    // `expected`, `actual` and `related`, what is made of the declaration's goals after the task, what a caller would have added; and in a block of functions the
    // report's `signature` says "rejected", as under the limit's own refusal).
    use crate::elab::Deciding;
    use crate::matter::{Matter, boundary_mismatch, type_mismatch};
    let cut_short =
        |failed_within| Box::new(crate::matter::clauses::PrintingMetALimit { failed_within, met });
    let known: Option<(Matter, Span)> = match &*sink.question.borrow() {
        Some(Deciding::PrintingTypes(f)) => Some((
            type_mismatch::Finding::PrintingTheTwoTypesMetALimit {
                cut_short: cut_short(f.steps),
            }
            .into(),
            f.at,
        )),
        Some(Deciding::Printing(f)) => Some((
            boundary_mismatch::Finding::PrintingTheTwoValuesMetALimit {
                face: crate::matter::ShownTerm::of(&f.face),
                compared: f.compared.clone(),
                cut_short: cut_short(f.steps),
            }
            .into(),
            f.at,
        )),
        _ => None,
    };
    let refused = |refusal: ElabError, notes: Vec<Note>| {
        // (A refusal that blames the text gives way to what the task had asked for in vain, as one that a task returns does.
        // The notes speak of the refusal that was written, so they go with it.)
        let (told, notes) = match sink.not_admitted.take() {
            Some(first) if refusal.blames_the_text() => (*first, Vec::new()),
            _ => (refusal, notes),
        };
        Built {
            result: Err(told.cut_short(CutShort::ByALimit)),
            unsolved: Vec::new(),
            metas: (0, 0),
            goals: Vec::new(),
            nf_jobs: Vec::new(),
            notes,
            waiting: Vec::new(),
            info: Vec::new(),
            filled: Vec::new(),
            spans: Default::default(),
            auxiliary: Vec::new(),
        }
    };
    // (a refusal that was finished, while one more sentence was being sought for it or the rest of a record value was read, is given as it
    // stood; what went with the task is said in a note)
    let noted = sink.question.borrow_mut().take();
    let finished = match noted {
        Some(Deciding::Finished(refusal)) if refusal.undetermined().is_none() => Some(*refusal),
        // (One that waits for a metavariable is no verdict yet: a check around it might have been put off, and passed later.)
        Some(Deciding::Finished(_)) => None,
        other => {
            *sink.question.borrow_mut() = other;
            None
        }
    };
    if let Some(refusal) = finished {
        let note = format!(
            "antt met a limit after it had written this refusal, while it looked for more to say of the declaration. What it would have added, the normal forms of the declaration's goals and its other notes are left out; a larger limit gives them. The limit: {}",
            e.message
        );
        let note = Note::new(refusal.span, NoteKind::WhichRunIsTold, note);
        return refused(refusal, vec![note]);
    }
    if let Some((finding, at)) = known {
        sink.question.borrow_mut().take();
        return refused(ElabError::of(at, finding), Vec::new());
    }
    // (a run that had a part of the limit tells of the limit that the run before it met)
    let met = match (sink.whole_limit.get(), met.limit()) {
        (Some((limit, steps)), crate::elab::error::Limit::Steps) => {
            let part = met.figures();
            antt_terms::store::ResourceLimitExceeded {
                limit,
                steps,
                ..part
            }
            .into()
        }
        _ => met,
    };
    // the comparison it stopped in, if the core has told of one
    // (a comparison is made inside a term, so there is a position whenever there is one). Said
    // last: the two types can be long, and what to do about the refusal should not stand behind them
    let mut sides_as_solved = false;
    let mut unfolded_first = None;
    let (compared, related, sides) = match sink.comparison.shown.borrow_mut().take() {
        Some(crate::elab::ShownComparison {
            expected,
            actual,
            legend,
        }) => {
            // Types that held blanks are shown with what was solved by the stop. If nothing in them is open any more they need
            // no legend, and the place of a comparison that was put off and being run again is told.
            let by_then = sink.comparison.by_then.borrow_mut().take();
            sides_as_solved = by_then.is_some();
            let when = match sides_as_solved {
                true => "each with what the comparison had solved before it stopped",
                false => "each as it stood when the comparison began",
            };
            let by_then = by_then
                .filter(|(own, expected, _)| {
                    !own.print().contains('?') && !expected.print().contains('?')
                })
                .filter(|(own, expected, again)| {
                    own.print() != expected.print() || again.is_some()
                });
            let (expected, actual, (whose, places)) = match by_then {
                Some((own, expected, again)) => {
                    let again = again.map_or_else(Parts::default, |at| {
                        let lines = tk.lines();
                        crate::m![
                            "; by then antt was running again a comparison that it had put off, about the text at ",
                            crate::message::Place::range(src, &lines, at),
                            ", and the steps may have gone there"
                        ]
                    });
                    (expected, own, (again, Vec::new()))
                }
                None => (expected, actual, legend.into_parts()),
            };
            // Two calls of one definition that the comparison went on to compute because it did not find their arguments equal, and whose
            // comparison was not finished. The data has both. Said before the two types,
            // which can be long: so the sentence quotes two long calls, or names their definition, only where the message keeps
            // its end ([`Compared::after`]).
            let failed = sink.comparison.failed.borrow_mut().take();
            let calls = failed.map_or_else(Vec::new, |failed| {
                let [a, b] = failed
                    .calls
                    .each_ref()
                    .map(crate::message::antt_syntax::term);
                let again = failed.again.map_or_else(Parts::default, |at| {
                    let lines = tk.lines();
                    crate::m![
                        ", in a comparison that it had put off and was running again, about the text at ",
                        crate::message::Place::range(src, &lines, at)
                    ]
                });
                // (A blank was not found different: it was open, and a lemma is no remedy for that. All that are open in the two calls are
                // named: nothing here tells which of them matters.)
                let blanks: std::collections::BTreeSet<u32> = (failed.calls.iter())
                    .flat_map(|call| call.nodes())
                    .filter_map(|node| match node {
                        antt_text::show::Node::Meta(m) => Some(*m),
                        _ => None,
                    })
                    .collect();
                let named: Vec<String> = blanks.iter().map(|m| format!("`?{m}`")).collect();
                let advice = match named.len() {
                    0 => "calls with different arguments can still be equal: if these two should be, a lemma can say so without computing them; if they should not, the mistake may be there".to_string(),
                    1 => format!(
                        "{} in them was still open: write it first, and antt can compare their arguments; if other arguments differ, the mistake may be there",
                        named[0]
                    ),
                    _ => format!(
                        "{} in them were still open: write them first, and antt can compare their arguments; if other arguments differ, the mistake may be there",
                        named.join(", ")
                    ),
                };
                let given = failed.given;
                let first = failed.calls[0].clone();
                let in_full = move || {
                    crate::message::antt_syntax::term(first.with_every_implicit_written().plain())
                };
                unfolded_first = Some(failed.calls.map(|t| crate::message::Part::Term(t.into())));
                Compared::ways(&a, &b, in_full, |the_two| {
                    crate::m![
                        format!(", and had gone on to compute {the_two}"),
                        &again,
                        format!(
                            ": the first two calls of one definition whose arguments it did not find equal and whose comparison a second run did not finish in {given} steps ({advice})"
                        )
                    ]
                })
            });
            let prints = (expected.print(), actual.print());
            let sides = (("expected", &*prints.0), ("that text's own", &*prints.1));
            let differ = crate::report::where_they_differ("types", sides.0, sides.1);
            let stop = if differ.is_empty() { ':' } else { ';' };
            let types = crate::m![
                format!("{stop} {differ}the type expected of that text is `"),
                &expected,
                "`, and that text's own type is `",
                &actual,
                format!("`, {when}, definitions not unfolded"),
                whose
            ];
            (Compared { calls, types }, places, Some((expected, actual)))
        }
        None => (Compared::default(), Vec::new(), None),
    };
    // what the task was deciding when it stopped, if anything (`Elab::deciding`)
    let asked = (sink.question.borrow_mut().take()).map(|q| crate::matter::at_a_limit::Question {
        doing: found::of_what_a_task_was_deciding(q.doing()),
        about: found::of_what_a_task_was_deciding(q.about()),
    });
    let lines = tk.lines();
    // (the comparison, its two types and its legend speak of "that text", the place: when no
    // position was kept they are not said, and the error carries none of them as data either)
    let (compared, related, (expected, actual)) = if sink.at.get().is_none() {
        (Compared::default(), Vec::new(), (None, None))
    } else {
        (compared, related, sides.unzip())
    };
    use crate::matter::Outstanding;
    let finding = |compared: Option<crate::matter::NotYet>| {
        crate::matter::kernel_rejected::Finding::ElaborationMetALimit {
            met,
            stopped: Box::new(crate::matter::at_a_limit::WhereATaskStopped {
                steps,
                at: sink.at.get().map(|at| found::stretch(src, &lines, at)),
                deciding: asked.clone(),
                phases: found::spent_on(sink.phases.get(), steps),
                compared,
            }),
        }
    };
    // (how the comparison is told goes by the length of all that stands before it: `Compared::after`)
    let mut so_far = Parts::default();
    for part in ElabError::of(span, finding(None)).message.found() {
        so_far.push(part);
    }
    let unfolded = sink.unfolded.take();
    let compared = compared.after(&crate::m![so_far, &*unfolded]);
    let compared = crate::m![unfolded, compared];
    let told = found::said_at_a_limit(Outstanding::TheComparisonThatALimitStopped, compared);
    let refusal = ElabError::of(span, finding(told))
        .limited_by(Some(met.limit()))
        .with_related(related)
        .with_sides_as_data(expected, actual)
        .with_sides_as_solved(sides_as_solved)
        .with_the_calls_unfolded_first(unfolded_first);
    Built {
        result: Err(refusal),
        unsolved: Vec::new(),
        metas: (0, 0),
        goals: Vec::new(),
        nf_jobs: Vec::new(),
        notes: Vec::new(),
        waiting: Vec::new(),
        info: Vec::new(),
        filled: Vec::new(),
        spans: Default::default(),
        auxiliary: Vec::new(),
    }
}

#[cfg(test)]
mod where_the_steps_went_tests {
    use crate::elab::PhaseSteps;
    use antt_terms::store::{Resource, ResourceLimitExceeded};

    /// What the refusal says after "in its elaboration: " and the limit's own sentence.
    fn said_after_the_limit(
        resource: Resource,
        steps: u64,
        stopped: crate::matter::at_a_limit::WhereATaskStopped,
    ) -> String {
        let figures = ResourceLimitExceeded {
            resource,
            bytes: 0,
            limit: 1000,
            steps,
        };
        let finding = crate::matter::kernel_rejected::Finding::ElaborationMetALimit {
            met: figures.into(),
            stopped: Box::new(stopped),
        };
        let said = super::ElabError::of(crate::span::Span::new(0, 0), finding)
            .message
            .finding();
        let begins = format!(
            "in its elaboration: {}",
            antt_text::words::in_words(&figures)
        );
        said.strip_prefix(&begins)
            .expect("it begins so")
            .to_string()
    }

    fn bare(steps: u64) -> crate::matter::at_a_limit::WhereATaskStopped {
        crate::matter::at_a_limit::WhereATaskStopped {
            steps,
            at: None,
            deciding: None,
            phases: Vec::new(),
            compared: None,
        }
    }

    /// The refusal that `limit_built` makes of what a task left in `sink`, which stopped at a limit of 1000 steps.
    fn refused(sink: &super::GiveupSink) -> super::ElabError {
        let met = ResourceLimitExceeded {
            resource: Resource::Steps,
            bytes: 0,
            limit: 1000,
            steps: 1000,
        };
        let mut limit = super::Refusal::new(
            antt_terms::ErrorKind::ResourceLimit,
            antt_text::words::in_words(&met).to_string(),
        );
        limit.limit = Some(met.resource);
        let built = super::limit_built::<()>(
            (limit, met.into()),
            crate::span::Span::new(0, 1),
            sink,
            crate::scope::Toks::new("abcdefgh\n", &Default::default()),
            1000,
        );
        built.result.expect_err("a refusal")
    }

    /// The error's data as the report writes them, with each place as its first byte.
    fn data_of(e: &super::ElabError) -> serde_json::Value {
        let mut o = serde_json::json!({});
        crate::report::matter_json(&mut o, &e.message, &|at| serde_json::json!(at.start));
        o["matter"].take()
    }

    /// The place, the question and the comparison that a task left go each into its own field and to its own place in the sentence; a field is null where the task left nothing for it.
    #[test]
    fn what_a_task_left_goes_into_its_own_field() {
        use crate::message::Part;
        use crate::span::Span;
        use serde_json::json;
        #[derive(Debug)]
        struct Asked;
        impl crate::tactic::Doing for Asked {
            fn what(&self) -> String {
                "WHAT".to_string()
            }
            fn about(&self) -> String {
                "ABOUT".to_string()
            }
        }
        let left = |at: Option<Span>| {
            let sink = super::GiveupSink::default();
            sink.at.set(at);
            *sink.question.borrow_mut() =
                Some(crate::elab::Deciding::Tactic(std::rc::Rc::new(Asked)));
            *sink.comparison.shown.borrow_mut() = Some(crate::elab::ShownComparison {
                expected: Part::Words("E".into()),
                actual: Part::Words("A".into()),
                legend: Default::default(),
            });
            refused(&sink)
        };
        let nothing = data_of(&refused(&super::GiveupSink::default()));
        for field in ["at", "deciding", "compared"] {
            assert_eq!(nothing["stopped"].get(field), Some(&json!(null)), "{field}");
        }
        let e = left(Some(Span::new(2, 5)));
        let said = e.message.finding();
        assert!(
            said.starts_with(
                "in its elaboration (it was elaborating the text at 1:3–1:6; it stopped while deciding WHAT): "
            ) && said.contains(
                " — about that question: ABOUT — it stopped while comparing two types"
            ),
            "{said}"
        );
        let stopped = data_of(&e)["stopped"].take();
        let question = json!({ "not_yet_data": "what-a-task-was-deciding" });
        assert_eq!(
            stopped["deciding"],
            json!({ "doing": question, "about": question })
        );
        assert_eq!(
            stopped["compared"],
            json!({ "not_yet_data": "the-comparison-that-a-limit-stopped" })
        );
        assert_eq!(stopped["at"], json!({ "from": 2, "to": 5 }));
        // (a host's ticket is one place, with no end)
        let stopped = data_of(&left(Span::ticket(0)))["stopped"].take();
        assert!(
            !stopped["at"]["from"].is_null() && stopped["at"]["to"].is_null(),
            "{stopped}"
        );
        // (the comparison speaks of "that text": with no place kept it is neither said nor held)
        let e = left(None);
        assert!(data_of(&e)["stopped"]["compared"].is_null());
        assert!(
            (e.message.finding())
                .ends_with(" — it stopped while deciding WHAT; about that question: ABOUT"),
            "{}",
            e.words()
        );
    }

    /// A mismatch whose two types were being made ready to print (`elab::FailedTypes`) stands at its own place, with the steps noted there and not the task's.
    #[test]
    fn a_mismatch_that_a_limit_cut_short_keeps_what_was_noted_of_it() {
        let sink = super::GiveupSink::default();
        let at = crate::span::Span::new(2, 5);
        *sink.question.borrow_mut() = Some(crate::elab::FailedTypes { at, steps: 7 }.into());
        let e = refused(&sink);
        assert_eq!(e.span, at);
        assert_eq!(data_of(&e)["cut_short"]["failed_within"], 7);
        assert!(e.words().contains("had failed within 7 steps"), "{e:?}");
    }

    /// A task that a check of antt's own stopped: the place that was kept is held and said. (The long sentence whole: `matter/tests.rs`.)
    #[test]
    fn a_task_that_an_internal_check_stopped_has_its_place() {
        use crate::span::Span;
        use serde_json::json;
        let stopped = |at: Option<Span>| {
            let sink = super::GiveupSink::default();
            sink.at.set(at);
            let none = Default::default();
            let text = crate::scope::Toks::new("abcdefgh\n", &none);
            let built = super::bug_built::<()>("w", Span::new(0, 1), &sink, text);
            let e = built.result.expect_err("a refusal");
            assert_eq!(e.kind, crate::elab::error::ElabErrorKind::Internal);
            assert_eq!(e.span, Span::new(0, 1));
            let data = data_of(&e);
            assert_eq!(data["code"], "elaboration-stopped-on-an-internal-check");
            assert_eq!(
                data["what"],
                json!({ "not_yet_data": "what-an-internal-check-said" })
            );
            (e.words().into_owned(), data.get("at").cloned())
        };
        let (said, at) = stopped(Some(Span::new(2, 5)));
        assert!(
            said.contains(
                "elaborated (w) (it was elaborating the text at 1:3–1:6); antt is at fault"
            ),
            "{said}"
        );
        assert_eq!(at, Some(json!({ "from": 2, "to": 5 })));
        let (said, at) = stopped(None);
        assert!(said.contains("elaborated (w); antt is at fault"), "{said}");
        assert_eq!(at, Some(json!(null)));
    }

    /// The limit's own sentence is a part of the message by itself, with words of the finding's on both sides of it.
    #[test]
    fn the_limits_own_sentence_is_a_part_by_itself() {
        let figures = ResourceLimitExceeded {
            resource: Resource::Toil,
            bytes: 0,
            limit: 1000,
            steps: 1000,
        };
        let finding = crate::matter::kernel_rejected::Finding::ElaborationMetALimit {
            met: figures.into(),
            stopped: Box::new(bare(1000)),
        };
        let e = super::ElabError::of(crate::span::Span::new(0, 0), finding);
        let parts: Vec<String> = (e.message.found().iter())
            .map(|part| crate::message::antt_syntax::parts(std::slice::from_ref(part)))
            .collect();
        let limit = antt_text::words::in_words(&figures).to_string();
        let at = parts.iter().position(|part| *part == limit);
        assert!(
            at.is_some_and(|at| 0 < at && at + 1 < parts.len()),
            "{parts:?}"
        );
    }

    /// (in `Phase::ALL`'s order: signature, terms, unification, clauses, confirmation, zonking)
    #[test]
    fn the_shares_are_listed_largest_first_and_one_kind_of_work_is_named() {
        let of = |by_phase: [u64; 6], steps: u64| crate::matter::at_a_limit::WhereATaskStopped {
            phases: super::found::spent_on(PhaseSteps(by_phase), steps),
            ..bare(steps)
        };
        let said =
            |by_phase: [u64; 6]| said_after_the_limit(Resource::Steps, 1000, of(by_phase, 1000));
        assert_eq!(
            said([4, 10, 6, 360, 610, 10]),
            " — of its 1000 steps, 61% went to confirming the compiled clauses, 36% to compiling the clauses, 1% to elaborating terms, 1% to putting solutions in place (zonking) (antt's JSON report has the figures, under `steps.phases`): that is work on this declaration's clauses: a match that is genuinely large, or a computation in an index of a type it matches on"
        );
        assert!(said([20, 30, 950, 0, 0, 0]).ends_with(
            "95% went to comparisons (unification), 3% to elaborating terms, 2% to the signature (antt's JSON report has the figures, under `steps.phases`): the cost is in comparing two terms or types, which is where a computation that blows up shows"
        ));
        assert!(said([100, 500, 400, 0, 0, 0]).ends_with("`steps.phases`)"));
        // (shares are rounded down)
        assert!(
            said([333, 333, 334, 0, 0, 0]).starts_with(
                " — of its 1000 steps, 33% went to comparisons (unification), 33% to the signature, 33% to elaborating terms ("
            )
        );
        // (a task that kept no phases; shares that do not add up to the steps)
        assert_eq!(said([0; 6]), "");
        assert_eq!(said([1, 1, 1, 1, 1, 1]), "");
        assert_eq!(said_after_the_limit(Resource::Steps, 0, of([0; 6], 0)), "");
        assert!(said([0, 0, 0, 1000, 0, 0]).ends_with("in an index of a type it matches on"));
        // (nine tenths exactly, and just under; the two kinds of work on the clauses count together)
        assert!(
            said([100, 0, 900, 0, 0, 0])
                .ends_with("which is where a computation that blows up shows")
        );
        assert!(said([101, 0, 899, 0, 0, 0]).ends_with("`steps.phases`)"));
        assert!(said([100, 0, 0, 450, 450, 0]).ends_with("in an index of a type it matches on"));
        // (at the limit on toil, what the elaborator counts beside the kernel's list comes first)
        assert_eq!(
            said_after_the_limit(Resource::Toil, 1000, bare(1000)),
            " — in an elaboration, this count also includes the entries of a long context: all of them, `let`s included, are gone over for each thing that antt leaves to be filled in beneath them (a `_`, an omitted implicit argument, a hole), for each `where` function, and in some rarer places"
        );
    }
}

/// A declaration whose elaboration task unwound on an internal invariant of antt's: rejected
/// with an `Internal` error at `span` (a declaration's or a block's first name, an `open`'s
/// value) that says so and, when a place was kept, where the
/// elaborator was, as [`limit_built`] does for a resource limit. What was elaborated is gone.
pub(in crate::session) fn bug_built<T>(
    what: &str,
    span: Span,
    sink: &GiveupSink,
    tk: Toks<'_>,
) -> Built<T> {
    let (src, lines) = (tk.src(), tk.lines());
    let at = (sink.at.get()).map(|at| found::stretch(src, &lines, at));
    let finding = crate::matter::internal::Finding::ElaborationStoppedOnAnInternalCheck {
        what: found::said_by_an_internal_check(what),
        at: at.map(Box::new),
    };
    let notes = Vec::new();
    Built {
        result: Err(ElabError::of(span, finding)),
        unsolved: Vec::new(),
        metas: (0, 0),
        goals: Vec::new(),
        nf_jobs: Vec::new(),
        notes,
        waiting: Vec::new(),
        info: Vec::new(),
        filled: Vec::new(),
        spans: Default::default(),
        auxiliary: Vec::new(),
    }
}

/// A goal for each of `sides`, for [`TaskCx::normal_forms`] to fill.
pub(in crate::session) fn stand_ins(sides: &[crate::elab::NfSide]) -> Vec<Goal> {
    (sides.iter())
        .map(|side| Goal {
            id: String::new(),
            name: None,
            span: side.at,
            context: Vec::new(),
            opened: Vec::new(),
            opened_left_out: 0,
            records: Vec::new(),
            unfolding: Vec::new(),
            cofibration: None,
            goal: Some(crate::report::Shown::text(side.quoted.clone())),
            boundary: Vec::new(),
            probe: None,
            unreachable: None,
            normal_note: None,
            computed: None,
            by_shape: None,
            stated_lines: None,
            unfolded_lines: None,
            waiting: Vec::new(),
            decides: Vec::new(),
            met_before_a_stop: false,
            left_blank: false,
            counted: false,
            parts: Default::default(),
            uses: Vec::new(),
            projections: None,
            stated_from: Vec::new(),
            shows: Vec::new(),
        })
        .collect()
}

/// Whether a clause would cut the side.
pub(in crate::session) fn is_long(side: &crate::elab::NfSide) -> bool {
    side.quoted.len() > crate::report::UNLIKE_CAP
}

/// The jobs that show a refusal of two sides computed, as a goal is: a second job for each side if one is long, and those of the other long terms, which are taken out of `jobs`. With the
/// jobs, the two sides if they have such jobs.
pub(in crate::session) fn long_sides(
    jobs: &mut Vec<crate::elab::NfJob>,
) -> (Vec<crate::elab::NfJob>, Vec<crate::elab::NfSide>) {
    let is_a_side = |job: &crate::elab::NfJob| job.side.as_ref().map(|side| !side.only_long);
    if jobs
        .iter()
        .filter(|job| is_a_side(job) == Some(true))
        .count()
        != 2
    {
        return Default::default();
    }
    let others: Vec<_> = (jobs.extract_if(.., |job| is_a_side(job) == Some(false))).collect();
    let sides = || jobs.iter().filter(|job| job.side.is_some());
    if !sides().any(|job| job.side.as_ref().is_some_and(is_long)) {
        return (others, Vec::new());
    }
    let alone = |job: &crate::elab::NfJob| {
        let side = job.side.clone()?;
        Some(crate::elab::NfJob {
            spec: Ok(job.spec.clone().ok().or_else(|| side.over.clone())?),
            side: Some(crate::elab::NfSide {
                only_long: true,
                ..side
            }),
            ..job.clone()
        })
    };
    let both = sides().filter_map(|job| job.side.clone());
    let jobs = sides().filter_map(alone).chain(others);
    (jobs.collect(), both.collect())
}

/// How many refusals after a declaration's first have their long terms computed.
pub(in crate::session) const MOST_LATER_REFUSALS: usize = 16;

/// If the run with `help`'s line was refused no more, the first refusal begins with that line: a reader may see no other. (Not in a host's group, which may stand in no text that one can write into.)
/// Whether it does.
pub(in crate::session) fn lead_with_the_line(
    help: &crate::report::UnfoldingHelp,
    errors: &mut [ElabError],
) -> bool {
    use crate::report::HelpOutcome::{Admitted, HolesLeft};
    if let (Admitted | HolesLeft, Some(_), false) = (&help.outcome, &help.line, help.as_declared)
        && let Some(first) = errors.first_mut()
        && !first.message.advises_an_unfolding_line()
    {
        let written = help
            .on_the_line
            .iter()
            .flatten()
            .cloned()
            .map(found::spelled);
        let line = written.chain(help.added.iter().map(found::asked_for));
        let told = crate::matter::Added::TheLineOfATrialThatPassed {
            line: line.collect(),
        };
        (first.message).adding(|| Some(told.clone()), |it| told.apply(it));
        return true;
    }
    false
}

/// The two sides `both` of `message`, those in `computed` shown so. `None`: the message does not quote both, they would read alike, or its other words would no longer be true. Those speak of
/// each blank that is shown, of each variable that `names` cannot write, and of two sides "as the solver recorded them".
pub(in crate::session) fn with_the_long_sides_computed(
    message: &crate::message::Message,
    both: &[crate::elab::NfSide],
    computed: &[(&crate::elab::NfSide, antt_text::show::Term)],
    names: &crate::elab::ContextNames,
) -> Option<crate::matter::Added> {
    use crate::matter::{Added, Compared, ShownComputed, ShownTerm, Side};
    let mut terms = Vec::new();
    let mut shown = |side: &crate::elab::NfSide| {
        let quotes = |part: &&crate::message::Part| {
            (part.quoted_whole()).is_some_and(|whole| *whole.print() == *side.quoted)
        };
        let stated = ShownTerm::of(message.found().iter().find(quotes)?);
        let term = match (&stated, computed.iter().find(|(of, _)| of.is == side.is)) {
            (ShownTerm::Term(it) | ShownTerm::Clipped(it, _), Some((_, copy))) => {
                let unnamed = names.not_in_scope_in(&stated.part(), &|_| None, &|_| None);
                unnamed.is_empty().then_some(())?;
                let computed = ShownTerm::Term(copy.clone().in_the_place_of(it).into());
                terms.push(ShownComputed {
                    stated,
                    computed: computed.clone(),
                });
                computed
            }
            _ => stated,
        };
        let (compared, is) = side.as_data.clone()?;
        Some((compared, Side { is, term }))
    };
    let [one, other] = both else { return None };
    // (two quotes that were cut to one text: which is whose cannot be told)
    if one.quoted == other.quoted {
        return None;
    }
    let ((compared, one), (_, other)) = (shown(one)?, shown(other)?);
    let [x, y] = [&one, &other]
        .map(|side| crate::message::antt_syntax::part(&side.term.part()).into_owned());
    let blanks = |text: &str| -> Set<String> {
        let words = text.split(|c: char| c.is_whitespace() || "(){}⦃⦄,.".contains(c));
        (words
            .filter(|word| word.starts_with('?'))
            .map(str::to_string))
        .collect()
    };
    let still = blanks(&format!("{x} {y}"));
    let keeps_its_blanks = |side: &crate::elab::NfSide| {
        (blanks(&side.quoted).into_sorted()).all(|blank| still.contains(&blank))
    };
    let serves = x != y && compared != Compared::Sides && both.iter().all(keeps_its_blanks);
    serves.then_some(Added::LongSidesAreShownComputed {
        compared,
        one,
        other,
        terms,
    })
}

/// A computed form, with the bodies that were read and the calls that stand for parts of it.
pub(in crate::session) type Computed = (
    antt_terms::syntax::TmId,
    crate::elab::BodiesRead,
    Vec<antt_text::readback::WrittenCall>,
);

/// Prints a term at a place, under the names of its context.
pub(in crate::session) type PrintAt<'a, T> =
    dyn Fn(&crate::elab::Place, &[antt_terms::syntax::Name], antt_terms::syntax::TmId) -> T + 'a;

/// Whether the print `short` of a type, in which long calls have given way, is shorter than its print `plain` and no worse to paste.
pub(in crate::session) fn reads_better(
    short: &str,
    plain: &str,
    stack: antt_terms::StackBudget,
) -> bool {
    short.len() < plain.len() && bound_text_is_no_worse(short, plain, stack)
}

/// The names of the variables that occur free in `t` and that no text at the hole can write. A function that is being defined is none of them: it is written by its name, applied, and has no line in `context`.
pub(in crate::session) fn out_of_scope_in<'n>(
    ts: &antt_terms::syntax::Terms,
    t: antt_terms::syntax::TmId,
    names: &'n crate::elab::ContextNames,
    context: &[crate::report::Entry],
) -> std::collections::BTreeSet<&'n str> {
    let cannot = |l: u32| names.unwritable.get(l as usize) == Some(&true);
    let (depth, mut free) = (names.names.len() as u32, std::collections::BTreeSet::new());
    let seen = &mut Default::default();
    crate::elab::derived::free_levels_once_shown(ts, seen, t, depth, &cannot, &mut |l| {
        let name = &*names.names[l as usize];
        let has_a_line = || context.iter().any(|line| line.name == name);
        if cannot(l) && (!names.written[l as usize] || has_a_line()) {
            free.insert(name);
        }
    });
    free
}

/// The sentence of an unwind that one declaration can answer for, on one line and cut to a
/// readable length, or the payload back when it must be raised again (a resource limit raised
/// outside the kernel's own catch).
pub(crate) fn bug_sentence(
    payload: Box<dyn std::any::Any + Send>,
) -> Result<String, Box<dyn std::any::Any + Send>> {
    if payload.is::<antt_terms::store::ResourceLimitExceeded>() {
        return Err(payload);
    }
    let what = payload
        .downcast_ref::<String>()
        .map(String::as_str)
        .or_else(|| payload.downcast_ref::<&str>().copied())
        .unwrap_or("a panic with no message");
    // (an `assert_eq!`'s text has several lines and may print a whole term)
    let mut line = what.split_whitespace().collect::<Vec<_>>().join(" ");
    if line.len() > BUG_SENTENCE_CAP {
        let mut cut = BUG_SENTENCE_CAP;
        while !line.is_char_boundary(cut) {
            cut -= 1;
        }
        line.truncate(cut);
        line.push('…');
    }
    Ok(line)
}

/// The most of a panic's own text that goes into a declaration's error ([`bug_sentence`]); the
/// whole of it is on stderr, printed by Rust when the panic happened.
const BUG_SENTENCE_CAP: usize = 600;

/// Whether `text` is no worse to paste than `plain`. `text` is the print of a term of a goal's record in which blanks are bound by `let`s (see
/// [`crate::elab::Bound`]), and `plain` the print of the term without the `let`s.
/// - `text` has no mark that `plain` lacks. The type of a `let` can name an item that cannot be named where the goal stands, or take the text past its cap.
/// - `text` parses, if `plain` does. The printer knows some forms by their shape, and writes the kernel's form, which antt does not read, where it does
///   not find the shape.
pub(crate) fn bound_text_is_no_worse(
    text: &str,
    plain: &str,
    stack: antt_terms::StackBudget,
) -> bool {
    let marks = |text: &str| ["‹", "…", "@", "(not shown"].map(|mark| text.matches(mark).count());
    let parses = |text: &str| {
        token::lex_stretch_for_spans(text, Span::new(0, text.len()), &[], token::Guests::NONE)
            .and_then(|toks| layout::layout_term(text, toks))
            .and_then(|toks| parse::parse_term(text, &toks, 0, stack).map(|_| ()))
            .is_ok()
    };
    (marks(text).iter().zip(marks(plain))).all(|(now, then)| *now <= then)
        && (parses(text) || !parses(plain))
}

/// The normal form shown for one of a declaration's holes stopped on an internal check of antt's. The verdict stands, and a note says so.
pub(in crate::session) fn normal_form_broke<T>(
    built: &mut Built<T>,
    what: &str,
    hole: Span,
    span: Span,
    tk: Toks<'_>,
) {
    let (src, lines) = (tk.src(), tk.lines());
    let hole = crate::message::Place::new(src, &lines, hole);
    // (a note is a string: it has the place as antt writes it)
    let said = format!(
        "an internal check of antt's failed while the normal form shown for the hole at {} was computed ({what}); that goal is shown without its normal form; please report this with the file",
        crate::message::antt_syntax::parts(crate::m![hole].as_slice())
    );
    (built.notes).push(Note::new(
        span,
        NoteKind::Internal,
        crate::report::internal_note(said),
    ));
}

/// [`limit_built`] or [`bug_built`], by how the task stopped. After a stop at a limit the goals of the holes that the task had
/// met are reported beside the refusal.
pub(in crate::session) fn stopped_built<T>(
    stopped: TaskStopped,
    span: Span,
    sink: &GiveupSink,
    tk: Toks<'_>,
    steps: u64,
) -> Built<T> {
    match stopped {
        TaskStopped::Limit(e, met) => {
            let built = limit_built((e, met), span, sink, tk, steps);
            Built {
                goals: sink.goals_met(),
                ..built
            }
        }
        TaskStopped::Bug(what) => bug_built(&what, span, sink, tk),
    }
}
