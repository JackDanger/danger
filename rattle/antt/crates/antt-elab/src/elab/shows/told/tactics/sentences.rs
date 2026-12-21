// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The sentences of tactics' notes, and of what they add to a refusal, by their codes.

use super::{Fields, Maker, field};
use crate::elab::shows::ElabError;
use crate::matter::{Outstanding, Part};
use crate::report::NoteKind;

/// `text` with the field of that name for each `{name}`; `{tactic}` is the call's, if there is no such field.
pub(super) fn filled(by: &mut Maker<'_, '_, '_, '_, '_>, text: &str, fields: &Fields) -> String {
    let (mut out, mut rest) = (String::new(), text);
    while let Some((before, after)) = rest.split_once('{') {
        if let Some((braced, after)) = after.strip_prefix('{').and_then(|it| it.split_once("}}")) {
            (out, rest) = (format!("{out}{before}{{{braced}}}"), after);
            continue;
        }
        let Some((name, after)) = after.split_once('}') else {
            break;
        };
        out += before;
        match fields.iter().find(|it| it.0 == name) {
            None if name == "tactic" => out += &by.tactic,
            None if name.contains(' ') => out += &format!("{{{name}}}"),
            part => out += &by.said(part.map_or(&Part::Absent, |it| &it.1)),
        }
        rest = after;
    }
    out + rest
}

pub(super) fn note(by: &mut Maker<'_, '_, '_, '_, '_>, code: &str, fields: &Fields) {
    use NoteKind::{
        Tactic as Plain, TacticIdleEntry as IdleEntry, TacticReadByOthers as ReadByOthers,
    };
    if by.note_of_grind_or_cc(code, fields) || super::simp::note(by, code, fields) {
        return;
    }
    if let ("went-by-what-is-known", Some(Part::List(open))) = (code, field(fields, "open")) {
        let one = |it: &Part| match it {
            Part::Row(it) => {
                let of = if field(it, "of").is_some() {
                    "the {part} of the hypothesis `{of}`"
                } else {
                    "the {part} of the listed term `{entry}`"
                };
                let said = filled(by, of, it);
                match field(it, "lacks") {
                    Some(&Part::Level(k)) => format!(
                        "{said} (it lacks {})",
                        by.t.el.level_legend(by.t.level_meta(k)).whose
                    ),
                    _ => said,
                }
            }
            _ => String::new(),
        };
        let all = Vec::from_iter(open.iter().take(4).map(one)).join(", ");
        let more = if open.len() > 4 {
            format!(" and {} more", open.len() - 4)
        } else {
            String::new()
        };
        let who = by.tactic.clone();
        let said = format!(
            "`{who}` was called while this was not yet determined: {all}{more}. It went by what is known, and passed over what hangs on the rest. With that written out the call may find another proof: write out what is meant to serve"
        );
        return by.note(Plain, said);
    }
    if let Some((kind, said)) = super::rewriting::note(by, code, fields) {
        return by.note(kind, said);
    }
    if super::search::note(by, code, fields) {
        return;
    }
    let (kind, text) = match code {
        "goes-by-spelling" => (
            Plain,
            "the goal is well typed only because any two proofs of `⊥` or of a negation are equal (also in the law fields of a record), which `{tactic}` does not use: state it with one such proof where it has two",
        ),
        "stands-where-others-read" => (
            ReadByOthers,
            "`{tactic}` stands in a signature or an `abbrev`, so the term that it found is part of what others read. To choose the term yourself, write it in place of the call",
        ),
        "stands-where-others-may-unfold" => (
            ReadByOthers,
            "`{tactic}` stands in the body of an `unfoldable` definition, so the term that it found is part of what others read where they unfold it. To choose the term yourself, write one in place of the call",
        ),
        "omega-does-not-read-this-entry" => (
            IdleEntry,
            "`omega` does not read this entry, and went on without it",
        ),
        "idle-entry" => (IdleEntry, "`{tactic}` made no use of {entries}"),
        _ => match field(fields, "@kind") {
            Some(Part::Word(kind)) if kind == "read-by-others" => (ReadByOthers, code),
            Some(Part::Word(_)) => (IdleEntry, code),
            _ => (Plain, code),
        },
    };
    let text = filled(by, text, fields);
    by.note(kind, text);
}

/// The refusal with what the field `@more` adds.
pub(super) fn added(
    by: &mut Maker<'_, '_, '_, '_, '_>,
    refusal: ElabError,
    code: &str,
    fields: &Fields,
) -> ElabError {
    by.t.st.m.meter.probe();
    if let Some(advice) = super::search::advice(by, code, fields) {
        return refusal.advise_perhaps(advice);
    }
    let refusal = match super::simp::added(by, refusal, code, fields) {
        Ok(added) => return added,
        Err(refusal) => refusal,
    };
    let advice = match code {
        "one-more" => {
            "if `n + 1` is to meet `suc n`: a native operation computes only at literals, so list the law `add-one : n + 1 ≡ suc n` of `native.Numerals` first"
        }
        _ if let Some(it) = super::grind_cc::advice(code) => it,
        _ => {
            let others = [super::rewriting::added, super::of_omega::added];
            return (others.into_iter().try_fold(refusal, |it, added| {
                added(by, it, code, fields).map_or_else(Ok, Err)
            }))
            .unwrap_or_else(|it| it);
        }
    };
    refusal.advise_perhaps(filled(by, advice, fields))
}

/// A field that is a sentence.
pub(super) fn not_yet(
    by: &mut Maker<'_, '_, '_, '_, '_>,
    code: &str,
    fields: &Fields,
) -> Option<(Outstanding, String)> {
    if let said @ Some(_) = super::rewriting::not_yet(by, code, fields) {
        return said;
    }
    if code == "about" {
        let (code, fields) = crate::matter::form_of(field(fields, "doing")?)?;
        let [_, about] = doing(by, code, fields)?;
        return Some((Outstanding::WhatATacticWasDeciding, about));
    }
    let [what, _] = doing(by, code, fields)?;
    Some((
        Outstanding::WhatATacticWasDeciding,
        format!("deciding {what}"),
    ))
}

/// What a call is deciding (the words after "it stopped while deciding"), and what that costs and the ways round it.
pub(super) fn doing(
    by: &mut Maker<'_, '_, '_, '_, '_>,
    code: &str,
    fields: &Fields,
) -> Option<[String; 2]> {
    match code {
        "in-words" => Some(["{what}", "{about}"].map(|it| filled(by, it, fields))),
        "handing" => Some([
            "what this call of `{tactic}` sees",
            "Each call is handed its goal and the variables in its reach, and the declaration pays for that at each of its calls. Prove a part as a lemma of its own, with fewer variables in scope, or list what a call needs after `only`",
        ].map(|it| filled(by, it, fields))),
        "rw" | "rw-reading" => Some(super::rewriting::doing(by, code, fields)),
        "omega-solving" => super::of_omega::doing(by, fields),
        "simp-rounds" | "reify-reading-off-values" => super::simp::doing(by, code, fields),
        _ if let Some(both) = super::grind_cc::doing(code) => Some(both.map(String::from)),
        _ => super::search::doing(by, code, fields),
    }
}

/// What an editor shows at the tactic's name.
pub(super) fn account(by: &mut Maker<'_, '_, '_, '_, '_>, code: &str, fields: &Fields) -> String {
    match code {
        "rw" => super::rewriting::account(by, fields),
        "cc-went" => by.went(fields),
        "simp" => super::simp::account(by, fields),
        _ => filled(by, code, fields),
    }
}
