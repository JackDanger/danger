// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The sentences of `omega`.

use super::sentences::filled;
use super::{Fields, Maker, field};
use crate::elab::shows::ElabError;
use crate::elab::shows::forms::omega::WayStep;
use crate::matter::Part;

pub(super) fn added(
    by: &mut Maker<'_, '_, '_, '_, '_>,
    refusal: ElabError,
    code: &str,
    fields: &Fields,
) -> Result<ElabError, ElabError> {
    let (advice, end) = match code {
        "omega-gave-up-past-its-bounds" => (
            "`omega` then went on past its bounds, and gave up: for that it has {steps} steps in a call",
            "",
        ),
        "omega-write-the-levels" => (
            "`omega` finds an entry's levels only where it finds its arguments, and this type is shown with them at 0. If it has one of those forms, write the levels that the goal needs, as in ",
            "`lemma {1}`",
        ),
        "omega-did-not-enter" => (
            "if a function in `{field}` proves it, list that function: `omega` did not enter that record",
            "",
        ),
        "omega-reads-no-flag" => (
            "if `{equation}` is needed, list by its name a lemma from such an equation to `≤`, `<`, `≡` or `≢` between numbers: `omega` does not read the equation, and takes such a lemma as a rule",
            "",
        ),
        "omega-found-no-levels" => (
            "`{entry}` was not used: nothing that fits it shows its levels. If it is needed, write them, as in ",
            "`lemma {1}`",
        ),
        "omega-chooses-by-a-term" => (
            "`omega` takes `{atom}` for an unknown number, and does not try each value of `{on}`: call `grind` with the same list, which does",
            "",
        ),
        "searched-in-vain" => {
            let printed = std::mem::take(&mut by.printed);
            let quoted = match field(fields, "quoted") {
                Some(Part::List(all)) => all
                    .iter()
                    .filter_map(|it| Some(by.term(it)?.part()))
                    .min_by_key(|it| it.print().len()),
                _ => None,
            };
            by.printed = printed;
            if let (Some((cx, t)), Some(quoted)) =
                (field(fields, "goal").and_then(|it| by.placed(it)), quoted)
            {
                let goal = cx.k.eval(by.t.st, t);
                (by.t.el).look_later_for_what_it_is_stuck_on(
                    &cx,
                    by.t.st,
                    by.at,
                    &quoted.print(),
                    (goal, t),
                );
            }
            return Ok(refusal);
        }
        _ => return Err(refusal),
    };
    Ok(refusal.advise_perhaps(filled(by, advice, fields) + end))
}

pub(super) fn doing(by: &mut Maker<'_, '_, '_, '_, '_>, fields: &Fields) -> Option<[String; 2]> {
    let way: Vec<WayStep> = crate::matter::Datum::of_part(field(fields, "way")?, by)?;
    let (mut written, mut under) = (String::new(), false);
    let taken = |p: &str| {
        way.iter()
            .any(|it| matches!(it, WayStep::Under { binder } if binder.spelled() == p))
    };
    let proof = ["p", "q", "r", "s"]
        .into_iter()
        .find(|p| !taken(p))
        .unwrap_or("p");
    let closes = way
        .windows(2)
        .filter(|it| matches!(it, [WayStep::Under { .. }, WayStep::Field { .. }]))
        .count();
    if closes > 0 {
        written = "(".repeat(closes) + proof;
    }
    for step in &way {
        let (joint, name) = match step {
            WayStep::Field { name } => (if under { ")." } else { "." }, name),
            WayStep::Under { binder } => (if written.is_empty() { "" } else { " " }, binder),
        };
        (written, under) = (
            written + joint + name.spelled(),
            matches!(step, WayStep::Under { .. }),
        );
    }
    let what = if way.is_empty() {
        "the goal".into()
    } else {
        format!("the part `{written}` of the goal")
    };
    Some([
        format!("whether {what} follows from the hypotheses by linear arithmetic (`omega`)"),
        "`omega` brings the type of each hypothesis in reach to its head form, and compares the terms that it does not look into with one another. Ways round: list the hypotheses that the call needs after `only`, `omega only h`, or prove the fact as a lemma of its own, with fewer hypotheses in reach".into(),
    ])
}

/// What a part computes to is told only if it reads otherwise.
pub(super) fn as_it_reads(
    by: &mut Maker<'_, '_, '_, '_, '_>,
    fields: &Fields,
) -> Vec<(String, Part)> {
    let printed = std::mem::take(&mut by.printed);
    let [shown, computed] = ["shown", "computes_to"].map(|it| {
        Some(crate::message::antt_syntax::part(&by.term(field(fields, it)?)?.part()).into_owned())
    });
    by.printed = printed;
    fields
        .iter()
        .filter(|it| it.0 != "computes_to" || shown != computed)
        .cloned()
        .collect()
}
