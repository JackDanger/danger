// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The sentences of `search`, `assumption` and `hlevel`.

use super::sentences::filled;
use super::writable;
use super::{Fields, Maker, field};
use crate::elab::shows::error::PartLeft;
use crate::elab::shows::forms::simp;
use crate::elab::shows::{Cx, Printed};
use crate::matter::{self, Part};
use crate::report::NoteKind;
use antt_terms::syntax::{Ix, Tm as K, TmId};

type By<'x, 't, 'a, 'g, 'v> = Maker<'x, 't, 'a, 'g, 'v>;

/// What a refusal tells beside its finding: what was searched in vain, and the parts that are left.
pub(super) fn besides(by: &mut By<'_, '_, '_, '_, '_>, fields: &Fields) {
    if let Some(vain) = field(fields, "@vain") {
        let term = matter::form_of(vain)
            .and_then(|it| field(it.1, ""))
            .unwrap_or(vain);
        let had = (
            std::mem::take(&mut by.unnamed),
            std::mem::take(&mut by.printed),
        );
        if let (Some(shown), Some((cx, t))) = (by.term(vain), by.placed(term)) {
            let v = cx.k.eval(by.t.st, t);
            by.t.el.look_later_for_what_it_is_stuck_on(
                &cx,
                by.t.st,
                by.at,
                &shown.part().print(),
                (v, t),
            );
        }
        (by.unnamed, by.printed) = had;
    }
    let Some(Part::List(parts)) = field(fields, "@parts") else {
        return;
    };
    for part in parts {
        let Part::Row(it) = part else { continue };
        let number = |name| {
            if let Some(Part::Number(_, n)) = field(it, name) {
                Some(*n as u32)
            } else {
                None
            }
        };
        let within = number("outside").zip(
            field(it, "record")
                .and_then(|it| by.placed(it))
                .map(|it| it.1),
        );
        if let Some((cx, t)) = field(it, "part").and_then(|it| by.placed(it)) {
            a_part(by, cx, (t, number("binders").unwrap_or(0)), within);
        }
    }
}

fn a_part<'g, 'v>(
    by: &mut By<'_, '_, '_, 'g, 'v>,
    mut cx: Cx,
    (mut part, binders): (TmId, u32),
    within: Option<(u32, TmId)>,
) {
    let (el, st) = (&*by.t.el, &mut *by.t.st);
    let (ts, mut bound, mut record, mut around) = (el.terms(), vec![], None, Vec::new());
    for under in 0..=binders {
        if let Some((_, it)) = within.filter(|it| it.0 == under) {
            record = Some((under, el.shown_tm(&cx, st, it)));
        }
        if let (true, K::Pi(name, dom, rest)) = (under < binders, ts.get(part)) {
            let (shown, _, print) = el.shown_tm(&cx, st, dom);
            around.push(print);
            let dom = cx.k.eval(st, dom);
            cx = cx.bind_unwritten(st, name, dom);
            bound.push((el.shown_tm(&cx, st, ts.add(K::Var(Ix(0)))).2.quoted, shown));
            part = rest;
        }
    }
    let (stated, _, print) = el.shown_tm(&cx, st, part);
    let (within, its_print) = record.map(|(under, it)| ((under, it.0), it.2)).unzip();
    let left = |binders, stated, within| PartLeft {
        binders,
        stated,
        computed: None,
        normal: None,
        within,
    };
    for (print, which) in around
        .into_iter()
        .zip((0..).map(Some))
        .chain(its_print.map(|it| (it, None)))
    {
        let a_part = Some(Box::new((
            left(Vec::new(), crate::message::words(""), None),
            Some(which),
        )));
        by.printed.push(Printed { a_part, ..print });
    }
    by.printed.push(Printed {
        a_part: Some(Box::new((left(bound, stated, within), None))),
        ..print
    });
}

pub(super) fn doing(
    by: &mut By<'_, '_, '_, '_, '_>,
    code: &str,
    fields: &Fields,
) -> Option<[String; 2]> {
    let found = field(fields, "found")
        .and_then(|it| by.held(it))
        .map_or(String::new(), |it| it.message.finding());
    let [what, about] = match code {
        "search-proves" if fields.iter().any(|it| it.0 == "list") => [
            "whether the hypotheses and `search`'s list `{list}` prove the goal",
            "`search` compares the goal, and each premise that it comes to, with every hypothesis and every lemma of its list, by conversion, which unfolds what it must. Ways round it: list fewer lemmas, apply the first lemma by hand and leave its premises to `search`, or keep what grows large when unfolded abstract where the call stands",
        ],
        "search-proves" => [
            "whether the hypotheses prove the goal, for `search`",
            "`search` compares the goal, and each premise that it comes to, with every hypothesis, by conversion, which unfolds what it must. Ways round it: apply the first hypothesis by hand and leave its premises to `search`, or keep what grows large when unfolded abstract where the call stands",
        ],
        "search-asks-the-closure" => [
            "whether congruence closure joins the goal's two sides, for `search`",
            "when its searches have found nothing, `search` tries congruence closure at its own goal, which computes terms of the goal and of the equations. Ways round it: bind a hypothesis one side of which computes very long as `_`, prove the goal as a lemma without it, or make the definition that computes long abstract. What the searches had come to: ",
        ],
        "search-looks-for-an-empty-type" => [
            "whether something in reach proves an empty type, for `search`",
            "when all else has found nothing, `search` looks for a proof of an empty type that a hypothesis or a listed lemma ends in, and compares the premises of that hypothesis or lemma with what is in reach. Ways round it: bind a hypothesis that computes very long as `_`, prove the goal as a lemma without it, or make the definition that computes long abstract. What the searches had come to: ",
        ],
        "search-tries-a-part" => [
            "whether a part of the goal, searched for by itself, is proved, for `search`",
            "when it has found no proof of a goal that is a record or a pair, `search` searches for each part by itself. Ways round it: write the record or the pair out, with a call of `search` at each part, so that each has the steps of a call. What it had come to before: ",
        ],
        "assumption-looks" => [
            "whether `refl` or a term at hand proves the goal, for `assumption`",
            "`assumption` compares the ends of an equation first, and then the goal with the type of each term at hand, computing what it must. Ways round it: write the term that proves the goal in place of the call; or take `abbrev` off what computes long, or take it off the `unfolding` line",
        ],
        _ => return None,
    };
    Some([filled(by, what, fields), format!("{about}{found}")])
}

pub(super) fn advice(
    by: &mut By<'_, '_, '_, '_, '_>,
    code: &str,
    fields: &Fields,
) -> Option<String> {
    Some(match code {
        "search-looks-up" => super::simp::LOOKED_UP.into(),
        "hlevel-a-lemma-fits-as-written" => {
            let proof = by.term(field(fields, "proof")?)?.part().print().into_text();
            let or = if proof.len() <= 400 {
                format!(", or write `{proof}` in place of `hlevel`")
            } else {
                String::new()
            };
            format!(
                "a lemma fits a call in the goal as it is written, but `hlevel` goes by what the call computes to: list the lemma applied to its arguments{or}; if an `unfolding` line or `unfold … in` makes that call compute, move `hlevel` to a definition of its own, without it"
            )
        }
        _ => return None,
    })
}

/// Whether the note is one of theirs.
pub(super) fn note(by: &mut By<'_, '_, '_, '_, '_>, code: &str, fields: &Fields) -> bool {
    let (kind, text) = match code {
        "assumption-is-read-by-others" | "hlevel-is-read-by-others" => (
            NoteKind::TacticReadByOthers,
            format!(
                "`{}` stands in text that others read or unfold, so the term that it found is part of what others read. To choose the term yourself, write one in place of the call",
                code.split('-').next().unwrap_or_default()
            ),
        ),
        "assumption-names-the-first-alone" => (
            NoteKind::Tactic,
            "`assumption` ran out of steps while it looked for more parts of the goal that nothing at hand proves, so it names the first alone".into(),
        ),
        "search-a-rewriting-was-stopped" => {
            let stop = field(fields, "stop").and_then(|it| matter::Datum::of_part(it, by));
            let Some(stop): Option<simp::RewritingStopped> = stop else { return true };
            (NoteKind::Tactic, format!("`search`: {}", matter::Wording::of_a_clause_alone(&stop)))
        }
        "search-does-not-rewrite-by" => {
            let Some(Part::List(all)) = field(fields, "entries") else { return true };
            let one = |it: &Part| {
                let Part::Row(it) = it else { return None };
                let (why, its) = matter::form_of(field(it, "why")?)?;
                let argument = field(its, "argument").map_or(String::new(), |it| by.said(it));
                let why = match why {
                    "NoEnds" => "its type does not show both ends of the path".into(),
                    "LineVaries" => "its path lies over a line of types that varies".into(),
                    "BareVariable" => "the side that would be looked for is a bare variable, which everything fits".into(),
                    "FitsItsOwnResult" => "it fits its own result again, so rewriting by it would never end".into(),
                    _ if field(its, "under_a_binder") == Some(&Part::Flag(true)) => format!(
                        "the side that would be looked for shows its argument `{argument}` only under a binder, which `search` reads only in a later attempt; write that argument"
                    ),
                    _ => format!("the side that would be looked for does not show its argument `{argument}`, on which something after that depends"),
                };
                Some(format!("`{}`: {why}", by.said(field(it, "entry")?)))
            };
            let told = Vec::from_iter(all.iter().filter_map(one));
            let still = if told.len() == 1 { "It is still applied as a lemma" } else { "They are still applied as lemmas" };
            (NoteKind::Tactic, format!("`search` does not rewrite by {}. {still}", told.join("; nor by ")))
        }
        "search-proof-is-read-by-others" => {
            let [proof, of, over] = ["proof", "@goal", "over"].map(|it| field(fields, it).and_then(|it| by.placed(it)));
            let (Some((cx, proof)), Some((_, of)), Some((_, over)), Some(Part::Word(how))) = (proof, of, over, field(fields, "by")) else { return true };
            let list = |name| if let Some(Part::List(all)) = field(fields, name) { &all[..] } else { &[] };
            let one = |it: &Part| if let Part::List(it) = it { Some((by.placed(&it[0])?.1, by.said(&it[1]).into())) } else { None };
            let listed = Vec::from_iter(list("listed").iter().filter_map(one));
            let reach = list("reach").iter().filter_map(|it| if let Part::Number(_, l) = it { Some(*l as u32) } else { None }).collect();
            let at_the_end = match &**how {
                "Grind" => "; and last of all, where the list holds `arith`, `grind`, which found this proof",
                "Omega" => "; but before the fields, where the list holds `omega`'s set and the goal is one of arithmetic, `omega`, which found this proof",
                "ItsParts" => "; and at the very end, where no proof is found of a goal that is a record or a pair, each of its parts by itself, which gave this proof",
                "Closure" => "; and at the end, for a path, congruence closure, which found this proof",
                "AnEmptyType" => "; and at the very end a proof of an empty type, from which any goal follows: one was found here",
                _ => "",
            };
            let (of, signature) = (cx.k.eval(by.t.st, of), field(fields, "signature") == Some(&Part::Flag(true)));
            let on = writable::On { el: by.t.el, cx: &cx, reach };
            (NoteKind::TacticReadByOthers, writable::note(&on, by.t.st, (proof, &of), (over, &listed), (signature, at_the_end)))
        }
        _ => return false,
    };
    by.note(kind, text);
    true
}
