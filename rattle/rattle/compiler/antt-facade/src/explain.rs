// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The words of an error.

use antt_elab::elab::error::ElabError;
use antt_elab::elab::forms::omega::Finding;
use antt_elab::elab::forms::omega::WayStep;
use antt_elab::matter::Added;
use antt_elab::matter::ShownTerm;
use antt_elab::message::Message;
use antt_elab::message::antt_syntax;
use antt_elab::report::Goal;

pub(crate) fn explain(error: &ElabError) -> String {
    failed_field(&error.message).unwrap_or_else(|| error.lines(0).join("\n"))
}

/// For a probe, `{! term !}`, it also says why the term doesn't fit.
pub(crate) fn explain_hole(goal: &Goal) -> String {
    let ty = goal.computed.clone().unwrap_or_else(|| goal.goal_text());
    let mut lines = vec![format!("this hole needs `{ty}`")];

    if let Some(error) = goal.probe_error() {
        lines.push(format!("the term in it doesn't fit: {error}"));
    } else if let Some(rest) = goal.probe.as_ref().and_then(|it| it.unchecked.as_ref()) {
        lines.push(format!("the term in it may fit; {rest}"));
    }
    lines.push(goal.context_text());
    lines.join("\n")
}

/// Says which field of a goal `omega` failed on, more briefly than antt does.
fn failed_field(message: &Message) -> Option<String> {
    let finding = message.matter()?.by_a_tactic()?.as_a()?;
    let Finding::GoalDoesNotFollow { fails_at, read, .. } = finding else {
        return None;
    };
    let goal = read.part.as_ref()?;

    let fields = Vec::from_iter(goal.way.iter().filter_map(|step| match step {
        WayStep::Field { name } => Some(name.spelled()),
        _ => None,
    }));
    let name = fields.iter().rfind(|name| name.parse::<usize>().is_err())?;
    let mut lines = vec![format!(
        "`omega` can't prove `{name}`: {}",
        show(message, &goal.shown)
    )];

    let values = fails_at
        .iter()
        .map(|it| format!("{} = {}", show(message, &it.atom), it.value));
    if !fails_at.is_empty() {
        lines.push(format!(
            "possible counterexample: {}",
            Vec::from_iter(values).join(", ")
        ));
    }

    lines.push(format!(
        "to prove it by hand, fill the field `{}`",
        fields.join(".")
    ));
    Some(lines.join("\n"))
}

/// Shows what `term` computes to, if the message has that.
fn show(message: &Message, term: &ShownTerm) -> String {
    let mut pairs = message.added().iter().flat_map(|added| match added {
        Added::LongTermsAreShownComputed { terms, .. }
        | Added::WhatShortTermsComputeTo { terms, .. } => terms.as_slice(),
        _ => &[],
    });

    let computed = pairs.find(|pair| pair.stated == *term);
    antt_syntax::part(&computed.map_or(term, |pair| &pair.computed).part()).into_owned()
}
