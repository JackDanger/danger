// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The words of `rw` that its pages' fields do not give by themselves.

use super::{Fields, Maker, field};
use crate::elab::shows::forms::{self, rw};
use crate::elab::shows::{Asker, ElabError, KernelRef};
use crate::matter::{self, Datum, NamedItem, NotYet, Outstanding, Part, ShownTerm};
use crate::names::shown;
use crate::report::NoteKind;
use crate::span::Span;
use crate::tactic::{At, KernelSaid};
use antt_terms::syntax::{ConRef, DataId, DefId, Tm as K};
use antt_tree::finding::Shown;

fn number(fields: &Fields, name: &str) -> u64 {
    if let Some(Part::Number(_, n)) = field(fields, name) {
        *n
    } else {
        0
    }
}

fn list<'f>(fields: &'f Fields, name: &str) -> &'f [Part] {
    if let Some(Part::List(all)) = field(fields, name) {
        all
    } else {
        &[]
    }
}

fn row(part: Option<&Part>) -> &Fields {
    if let Some(Part::Row(it) | Part::Form(_, it)) = part {
        it
    } else {
        &[]
    }
}

fn s(n: u64) -> &'static str {
    if n == 1 { "" } else { "s" }
}

fn ticked(by: &mut Maker<'_, '_, '_, '_, '_>, all: &[Part]) -> String {
    by.said(&Part::List(all.to_vec()))
}

/// A head's name, and the marks of its arguments.
fn head(
    by: &mut Maker<'_, '_, '_, '_, '_>,
    part: &Part,
) -> (String, Vec<Option<crate::ast::ImplicitBinder>>) {
    let el = &*by.t.el;
    let marks = |of: [KernelRef; 2]| {
        el.seen
            .row_of_kernel(&of)
            .map_or(Vec::new(), |row| row.telescope.to_vec())
    };
    let stated = |name: &str| {
        if name.contains('.') {
            el.said(name).to_string()
        } else {
            name.to_string()
        }
    };
    match part {
        Part::Ref(0, d) => (
            stated(&by.whole(0, *d).unwrap_or_default()),
            marks([KernelRef::Def(DefId(*d)), KernelRef::Sealed(DefId(*d))]),
        ),
        Part::Ref(table, id) => (
            stated(&by.whole(*table, *id).unwrap_or_default()),
            Vec::new(),
        ),
        Part::Form(form, it) => match (&**form, field(it, "of"), number(it, "at") as u32) {
            ("con", Some(Part::Ref(_, d)), con) => {
                let c = ConRef {
                    data: DataId(*d),
                    con,
                };
                (
                    stated(
                        &el.data_read(c.data)
                            .map_or(String::new(), |it| it.con(c).name.to_string()),
                    ),
                    marks([KernelRef::Con(c); 2]),
                )
            }
            ("local", Some(of), _) => (by.said(of), Vec::new()),
            (form, Some(Part::Ref(_, d)), sort) => {
                let name = stated(
                    &el.data_read(DataId(*d))
                        .map_or(String::new(), |it| it.sorts[sort as usize].name.to_string()),
                );
                (
                    if form == "elim" {
                        format!("elim {name}")
                    } else {
                        name
                    },
                    Vec::new(),
                )
            }
            _ => ("a stuck cubical operation".into(), Vec::new()),
        },
        _ => (by.said(part), Vec::new()),
    }
}

fn place(by: &mut Maker<'_, '_, '_, '_, '_>, whole: &str, it: &Part) -> String {
    let step = |it: &Part| {
        let Part::Form(form, it) = it else {
            return by.said(it);
        };
        let (of, n) = (
            field(it, "of").unwrap_or(&Part::Absent),
            number(it, "number"),
        );
        match &**form {
            "again" => format!("(a term met before, holding {n} occurrence{})", s(n)),
            "face" | "tube" => format!("{form} {n} {}", by.said(of)),
            "projection" => format!("projection .{}", by.said(of)),
            "applied" if n == 0 => format!("`{}`", shown(&head(by, of).0)),
            "applied" => format!(
                "`{}` applied to its first {n} argument{}",
                shown(&head(by, of).0),
                s(n)
            ),
            "argument" => {
                let (name, marks) = head(by, of);
                let marked = |k: u64| marks.get(k as usize).and_then(Option::as_ref);
                match marked(n - 1) {
                    Some(mark) => format!("implicit {} of `{}`", mark.shown(), shown(&name)),
                    None => format!(
                        "argument {} of `{}`",
                        (0..n).filter(|&k| marked(k).is_none()).count(),
                        shown(&name)
                    ),
                }
            }
            _ => format!("{form} `{}`", shown(&by.said(of))),
        }
    };
    let steps = Vec::from_iter(list(row(Some(it)), "way").iter().map(step));
    [vec![whole.to_string()], steps].concat().join(" › ")
}

fn stand(by: &mut Maker<'_, '_, '_, '_, '_>, it: &Fields) -> String {
    let (whole, places, all) = (
        by.said(field(it, "whole").unwrap_or(&Part::Absent)),
        list(it, "places"),
        number(it, "all"),
    );
    let one = |(it, k): (&Part, u32)| match (
        place(by, &whole, it),
        ticked(by, list(row(Some(it)), "through")),
    ) {
        (place, through) if through.is_empty() => format!("({k}) {place}"),
        (place, through) => format!("({k}) {place}, after unfolding {through}"),
    };
    let mut items = Vec::from_iter(places.iter().take(6).zip(1..).map(one));
    let more = all - items.len() as u64;
    items.extend((more > 0).then(|| format!("… and {more} more")));
    items.join("; ")
}

const A_BOX: &str = "the components of a box (formal composite introduction)";

fn aside(by: &mut Maker<'_, '_, '_, '_, '_>, it: &Fields) -> String {
    let (whole, places, untested) = (
        by.said(field(it, "whole").unwrap_or(&Part::Absent)),
        list(it, "places"),
        number(it, "untested"),
    );
    let told = Vec::from_iter(
        places
            .iter()
            .map(|it| format!("{A_BOX} (at {})", place(by, &whole, it))),
    )
    .join(", ");
    let left = format!(
        "{} position(s) of a shape this version does not search inside were left as they stand: {told}",
        places.len()
    );
    let untyped = format!(
        "{untested} position(s) whose type the search could not derive were searched inside but not tested themselves"
    );
    Vec::from_iter(
        [(!places.is_empty(), left), (untested > 0, untyped)]
            .into_iter()
            .filter(|it| it.0)
            .map(|it| it.1),
    )
    .join("; ")
}

pub(super) fn not_yet(
    by: &mut Maker<'_, '_, '_, '_, '_>,
    code: &str,
    fields: &Fields,
) -> Option<(Outstanding, String)> {
    match code {
        "where-occurrences-stand" => Some((Outstanding::WhereOccurrencesStand, stand(by, fields))),
        "left-unsearched" => Some((Outstanding::WhatASearchLeftUnsearched, aside(by, fields))),
        _ => None,
    }
}

fn ours(by: &mut Maker<'_, '_, '_, '_, '_>, part: Option<&Part>) -> Option<NotYet> {
    let (code, fields) = matter::form_of(part?)?;
    not_yet(by, code, fields).map(|(what, said)| NotYet::of_our_tactics(what, said.into()))
}

fn faces(by: &mut Maker<'_, '_, '_, '_, '_>) -> Vec<ShownTerm> {
    let (ts, here) = (by.t.el.terms(), by.cx.k.lvl().0);
    let last = |t| {
        if let K::CofAnd(_, last) = ts.get(t) {
            last
        } else {
            t
        }
    };
    let all = by
        .cx
        .assumed
        .clone()
        .into_iter()
        .filter(|it| !matches!(ts.get(last(it.0)), K::CofSym(_)));
    let one = |(t, depth): (_, u32)| {
        ShownTerm::of(
            &by.t
                .el
                .shown_tm(
                    &by.cx,
                    by.t.st,
                    crate::elab::termmap::shifted(ts, t, 0, here.saturating_sub(depth)),
                )
                .0,
        )
        .plain()
    };
    all.map(one).collect()
}

fn two(
    by: &mut Maker<'_, '_, '_, '_, '_>,
    fields: &Fields,
    names: [&str; 2],
) -> Option<[ShownTerm; 2]> {
    let [
        Some(Part::Term(a, _) | Part::Written(a, _)),
        Some(Part::Term(b, _) | Part::Written(b, _)),
    ] = names.map(|it| field(fields, it))
    else {
        return None;
    };
    let [a, b] = [a, b].map(|it| by.t.val(Shown(*it)));
    Some(
        by.t.el
            .shown_together(&by.cx, by.t.st, None, [&a, &b], false, false)
            .map(|(shown, metas)| {
                by.unnamed.extend(metas.not_in_scope);
                ShownTerm::of(&shown)
            }),
    )
}

fn of<T: Datum>(
    by: &mut Maker<'_, '_, '_, '_, '_>,
    fields: &Fields,
    name: &'static str,
) -> Option<T> {
    matter::field(fields, name, by)
}

/// The refusals that are not made of their fields alone.
pub(super) fn refusal(
    by: &mut Maker<'_, '_, '_, '_, '_>,
    code: &str,
    at: Span,
    fields: &Fields,
) -> Option<ElabError> {
    use rw::Finding as F;
    let back = |it: &Fields| matches!(field(it, "tactic"), Some(Part::Word(it)) if it == "rw⁻¹");
    let back = back(fields)
        || ["looks_like", "what", "motive"]
            .iter()
            .any(|it| back(row(field(fields, it))));
    let tactic = NamedItem::as_code_spells_it(if back { "rw⁻¹" } else { "rw" });
    Some(match code {
        "rw-equation-is-no-path"
        | "rw-equation-shows-not-both-ends"
        | "rw-equation-lies-over-a-line-that-varies" => {
            let (Part::Term(ty, _) | Part::Written(ty, _)) = field(fields, "its_type")? else {
                return None;
            };
            let ty = by.t.val(Shown(*ty));
            let (shown, metas, _) = by.t.el.shown_with_its_term(&by.cx, by.t.st, &ty, false);
            let (its_type, legend, it_is) = (
                ShownTerm::of(&shown),
                by.t.el.whose(&metas),
                field(fields, "it_is").and_then(|it| Datum::of_part(it, by)),
            );
            let it = At(at).found_with(legend, |whose| match it_is {
                Some(it_is) => F::EquationIsNoPath {
                    tactic,
                    its_type,
                    it_is,
                    whose,
                },
                None if code.ends_with("ends") => F::EquationShowsNotBothEnds {
                    tactic,
                    its_type,
                    whose,
                },
                None => F::EquationLiesOverALineThatVaries {
                    tactic,
                    its_type,
                    whose,
                },
            });
            it.with_sides(None, Some(shown))
        }
        "rw-equation-has-an-unknown-type" => {
            let (t, mut open) = (by.placed(field(fields, "its_type")?)?.1, Vec::new());
            by.t.el.metas.unsolved_in(by.t.el.terms(), t, &mut open);
            let (meta, el) = (*open.first()?, &*by.t.el);
            let unknown = crate::tactic::Unknown {
                meta,
                is: Box::new(el.undetermined_as_data(meta)),
                place: el.place_of(meta),
            };
            At(at).found_about(unknown, |its_type| F::EquationHasAnUnknownType {
                tactic,
                its_type,
            })
        }
        "rw-path-is-not-determined" | "rw-what-it-rewrites-is-not-determined" => {
            let (held, rewrites) = (
                by.held(field(fields, "refusal")?)?,
                of(by, fields, "rewrites")?,
            );
            let (part, an_end_is_open) = (
                field(fields, "part").and_then(|it| Datum::of_part(it, by)),
                of(by, fields, "an_end_is_open")?,
            );
            At::told_anew(held, |refusal| match part {
                Some(part) => F::PathIsNotDetermined {
                    tactic,
                    rewrites,
                    part,
                    refusal,
                },
                None => F::WhatItRewritesIsNotDetermined {
                    tactic,
                    rewrites,
                    an_end_is_open,
                    refusal,
                },
            })
        }
        "rw-no-part-is-an-instance" => {
            let ([whole, side], rewrites) = (
                two(by, fields, ["whole", "side"])?,
                of(by, fields, "rewrites")?,
            );
            At(at).found(F::NoPartIsAnInstance {
                tactic,
                rewrites,
                whole,
                side,
                the_other_side_fits: of(by, fields, "the_other_side_fits")?,
            })
        }
        "rw-part-cannot-be-checked-yet" | "rw-part-is-not-of-the-arguments-type" => {
            let it = row(field(fields, "looks_like"));
            let ([whole, side], rewrites) =
                (two(by, it, ["whole", "side"])?, of(by, it, "rewrites")?);
            let (stands_there, argument) = (of(by, it, "stands_there")?, of(by, it, "argument")?);
            let looks_like = Box::new(rw::LooksLikeAnInstance {
                tactic,
                rewrites,
                whole,
                side,
                stands_there,
                argument,
            });
            At(at).found(if code.ends_with("yet") {
                F::PartCannotBeCheckedYet { looks_like }
            } else {
                F::PartIsNotOfTheArgumentsType { looks_like }
            })
        }
        "rw-no-occurrence-of-the-endpoint" => {
            let it = row(field(fields, "what"));
            let [mut whole, mut endpoint] = two(by, it, ["whole", "endpoint"])?;
            ShownTerm::tell_apart(
                &mut whole,
                &mut endpoint,
                crate::message::antt_syntax::shows,
            );
            let (goal, printed) = (whole.part(), whole.part().print());
            let words = || printed.split(|c: char| c.is_whitespace() || "(){}⦃⦄,".contains(c));
            let heads = |w: &str, p: &str| w.strip_prefix(p).is_some_and(|it| it.starts_with('.'));
            let shut = list(fields, "@shut").iter().find_map(|it| {
                let Part::Ref(0, d) = it else { return None };
                let whole = by.whole(0, *d)?;
                let name = shown(by.t.el.can_write(&by.cx, &whole)?).into_owned();
                let stands =
                    antt_text::atoms::atoms(&name).all(|p| words().any(|w| w == p || heads(w, p)));
                stands.then(|| rw::ShutCall {
                    item: by.t.el.named_as_said(&whole),
                    to_write: by.t.el.quoted_as_kept(&name),
                })
            });
            let what = Box::new(rw::NoOccurrence {
                tactic,
                rewrites: of(by, it, "rewrites")?,
                side: of(by, it, "side")?,
                the_whole_shows_the_endpoint: crate::message::antt_syntax::shows(
                    &goal.plain(),
                    &endpoint.part().plain(),
                ),
                endpoint,
                whole,
                under: faces(by),
                looked_inside: of(by, it, "looked_inside")?,
                looked_inside_in_all: of(by, it, "looked_inside_in_all")?,
                left_as_they_stand: of(by, it, "left_as_they_stand")?,
                not_tested: of(by, it, "not_tested")?,
                said_of_those: ours(by, field(it, "said_of_those")),
                stands_inside_a_call_of: shut,
                the_other_endpoint_occurs: of(by, it, "the_other_endpoint_occurs")?,
            });
            At(at)
                .found(F::NoOccurrenceOfTheEndpoint { what })
                .with_sides(Some(goal), None)
        }
        "rw-motive-is-ill-typed" => {
            let it = row(field(fields, "motive"));
            let (kernel, x) = (field(it, "refusal")?, by.t.el.terms().name("x"));
            let (Part::Kernel(body, _), (_, no)) = (kernel, by.denied(kernel)?) else {
                return None;
            };
            let body = by.placed(body)?.1;
            let beside = [(1, by.t.el.as_shown(by.t.st, body))];
            let asker = Asker {
                bound: &[(x, false)],
                beside: &beside,
            };
            let (blamed, said, beside, bound, whose) =
                by.t.el
                    .said_by_the_kernel_in(&by.cx, by.t.st, &no, at, asker);
            let variable = bound.first().map(|name| by.t.el.named_bare(name, None));
            let shown = match variable {
                Some(_) => ShownTerm::of(&beside[0]),
                None => ShownTerm::of(
                    &by.t
                        .el
                        .shown_tm(&by.cx, by.t.st, by.t.el.terms().add(K::Lam(x, body)))
                        .0,
                )
                .of_a_term_that_failed_its_check(),
            };
            let (shown, under, rewrites) = (
                shown.plain().clipped(4_000),
                faces(by),
                of(by, it, "rewrites")?,
            );
            let (occurrences, gave_up) = (of(by, it, "occurrences")?, of(by, it, "gave_up")?);
            let (where_they_stand, left_unsearched) = (
                ours(by, field(it, "where_they_stand"))?,
                ours(by, field(it, "left_unsearched")),
            );
            let said = KernelSaid {
                at: At(blamed),
                said,
                whose,
            };
            said.found(|refusal| F::MotiveIsIllTyped {
                motive: Box::new(rw::IllTypedMotive {
                    tactic,
                    rewrites,
                    refusal,
                    variable,
                    shown,
                    occurrences,
                    gave_up,
                    where_they_stand,
                    left_unsearched,
                    under,
                }),
            })
        }
        "tactic-rewrites-into-a-pretype" => {
            let (whole, tactic): (ShownTerm, _) =
                (of(by, fields, "whole")?, of(by, fields, "tactic")?);
            let only_lines = crate::elab::shows::only_lines(
                by.t.el.terms(),
                by.placed(field(fields, "whole")?)?.1,
            );
            let (side, rewrites) = (whole.part(), of(by, fields, "rewrites")?);
            At(at)
                .found(forms::Finding::RewritesIntoAPretype {
                    tactic,
                    rewrites,
                    whole,
                    only_lines,
                })
                .with_sides(Some(side), None)
        }
        _ => return None,
    })
}

/// The note that stands first.
pub(super) const INTO_A_RECORD: &str = "rw-went-into-a-record";

const SIMP: &str = "`simp` with the same list (`simp (← e)` for `rw⁻¹ e`)";
const AN_IFF: &str = "`{entry}` states an `↔`, and `{tactic}` rewrites by paths alone";

pub(super) fn note(
    by: &mut Maker<'_, '_, '_, '_, '_>,
    code: &str,
    fields: &Fields,
) -> Option<(NoteKind, String)> {
    let (kw, filled) = (
        by.tactic.clone(),
        |by: &mut Maker<'_, '_, '_, '_, '_>, text| super::sentences::filled(by, text, fields),
    );
    let whole = field(fields, "whole").map_or(String::new(), |it| by.said(it));
    let said = match code {
        "shut-and-idle" => {
            return Some((
                NoteKind::TacticIdleEntry,
                format!(
                    "`{kw}` made no use of an entry: {}. It can be left out of the list",
                    by.held(field(fields, "refusal")?)?.message.finding()
                ),
            ));
        }
        "rw-made-no-use-of" => {
            let said = "`{tactic}` made no use of `{entry}`: it is no equation, and it has filled no argument and proved no side condition. It can be left out of the list";
            return Some((NoteKind::TacticIdleEntry, filled(by, said)));
        }
        "rw-takes-no-iff" => {
            let said = format!("`{kw}` made no use of an entry: {}", filled(by, AN_IFF));
            let said = format!("{said}; `simp` takes it. It can be left out of the list");
            return Some((NoteKind::TacticIdleEntry, said));
        }
        "tactic-kept-the-calls" => format!(
            "`{kw}` kept the calls as they are written, since the kernel refuses the rewrite with them opened. An occurrence that only a call's body shows is not rewritten"
        ),
        "rw-left-records-whole" => format!(
            "`{kw}` did not rewrite inside a record that is passed whole, because the kernel refuses that rewrite"
        ),
        "rw-left-some-occurrences" => filled(
            by,
            "`{tactic}` left {left} of the {all} occurrences: rewriting {it} would make {whole} ill typed, since the type of another term depends on {it}",
        ),
        "rw-took-the-first-instance" => filled(
            by,
            match field(fields, "passed_a_place") {
                Some(Part::Flag(true)) => {
                    "`{tactic}` took the first part that it could confirm to be an instance of this equation's side in {whole}, `{taken}`; {others} other part(s) of {whole} look like instances that differ from it"
                }
                _ => {
                    "`{tactic}` took the first instance of this equation's side in {whole}, `{taken}`; {others} other part(s) of {whole} are instances that differ from it"
                }
            },
        ),
        "rw-took-a-side-that-computes-away" => filled(
            by,
            "write this equation's argument: `{tactic}` took `{taken}`, at type `{its_type}`, where the equation's side computes to that argument and so fits any term",
        ),
        "rw-left-unsearched" => {
            let n = number(fields, "rewrote");
            let (mut said, mut places) = (
                format!("`{kw}` rewrote {n} occurrence{}.", s(n)),
                Vec::new(),
            );
            for it in list(fields, "places") {
                let it = format!("{A_BOX} at {}", place(by, &whole, it));
                places.extend((!places.contains(&it)).then_some(it));
            }
            if !places.is_empty() {
                said += &format!(
                    " Not searched inside: {}; any occurrence inside was left as it is.",
                    places.join(", ")
                );
            }
            if number(fields, "untested") > 0 {
                said += " At least one position was searched inside but not compared itself, because the search could not derive its type: if such a position is itself the rewritten term, it was left as it is.";
            }
            said + " Nothing else about the declaration changes; to rewrite there too, write the motive yourself with `subst`."
        }
        INTO_A_RECORD => {
            let at = place(by, &whole, field(fields, "place")?);
            format!(
                "`{kw}` looks inside a term of a record type, so it also rewrote its field at {at}. Rewrite the proof too, as in `{kw} L ({kw} L at t)`, or use {SIMP}, which leaves such a term whole"
            )
        }
        "rw-went-into-cases" => format!(
            "`{kw}` also rewrote in the cases of a stuck `elim`, or in what a call computes to. {SIMP} leaves those as they are"
        ),
        "rw-unfolded-a-call" => format!(
            "`{kw}` unfolds a call that has computed, and a clause may have taken the term apart. {SIMP} rewrites the calls as they are written"
        ),
        _ => return None,
    };
    Some((NoteKind::Tactic, said))
}

/// The refusal with what the code adds; `Err`: the code is none of these.
pub(super) fn added(
    by: &mut Maker<'_, '_, '_, '_, '_>,
    mut refusal: ElabError,
    code: &str,
    fields: &Fields,
) -> Result<ElabError, ElabError> {
    let (kw, filled) = (
        by.tactic.clone(),
        |by: &mut Maker<'_, '_, '_, '_, '_>, text| super::sentences::filled(by, text, fields),
    );
    let short = |by: &mut Maker<'_, '_, '_, '_, '_>| {
        field(fields, "taken")
            .map(|it| by.said(it))
            .filter(|it| it.len() <= 80)
    };
    Ok(match code {
        "besides" => match field(fields, "refusal").and_then(|it| by.held(it)) {
            Some(shut) => besides(refusal, &shut),
            None => refusal,
        },
        "rw-takes-no-iff" => refusal.advise(format!(
            "{}, use {SIMP}: {}",
            filled(by, "if `{entry}` is to rewrite, and not to fill an argument"),
            filled(by, AN_IFF)
        )),
        "to-compute-with" => {
            let Some(Part::Ref(0, d)) = field(fields, "definition") else { return Ok(refusal) };
            let how = match by.t.el.computes_under_a_line(&by.cx, DefId(*d)) {
                Some(true) => "name it instead on an `unfolding` line under this declaration's signature (in a `mutual` block: first inside the block)",
                Some(false) => "leave it out, since it computes here already",
                None => return Ok(refusal),
            };
            let name = filled(by, "{name}");
            refusal.advise_perhaps(format!("if `{name}` is listed so that it computes, {how}; if both sides then compute alike, write `refl` in place of the call"))
        }
        "rw-a-blank-is-not-sought" => {
            refusal.advise(format!("write out the blank that `{kw}` cannot look for here, because it is written under a `λ` or comes from outside the entry"))
        }
        "rw-a-walk-was-cut" => refusal.advise_perhaps(format!(
            "`{kw}` broke off a look into the cases of stuck matches, or into what calls compute to, so it may have missed a place there: state what the call computes to as a lemma, and rewrite by that first"
        )),
        "one-more-if" => {
            let [sum, other] = ["sum", "other"].map(|it| Some(by.placed(field(fields, it)?)?.1));
            let (el, mut plus, mut suc) = (&*by.t.el, None, false);
            let ts = el.terms();
            ts.for_each_reachable(sum.as_slice(), |_, node| {
                if let K::App(f, one) = node
                    && let (K::App(f, _), K::Lit(one)) = (ts.get(f), ts.get(one))
                    && let K::Def(f, _) = ts.get(f)
                    && el.seen.native_bindings().scalar(ts.get_lit(one).ext).is_some_and(|it| it.print(&ts.get_lit(one).bytes) == "1")
                {
                    plus = plus.or(el.def_read(f).filter(|it| &**it.name == "Prim.Native.Nat.◌+◌").map(|it| it.ty));
                }
            });
            let mut numbers = None;
            ts.for_each_reachable(plus.as_slice(), |_, node| numbers = if let K::DataTy(sort, _) = node { Some(sort.data) } else { numbers });
            ts.for_each_reachable(other.as_slice(), |_, node| suc |= matches!(node, K::Con(c, args) if Some(c.data) == numbers && !args.is_empty()));
            if suc { super::sentences::added(by, refusal, "one-more", &[]) } else { refusal }
        }
        "rw-list-it-once-more" if refusal.kind == crate::elab::shows::error::ElabErrorKind::TypeMismatch => {
            let or_else = short(by).map_or(String::new(), |taken| {
                format!("`{kw}` rewrote `{taken}`, one of several parts that fit. For another, write the equation's arguments; to go on with this one, ")
            });
            let advice = or_else + &filled(by, "list `{arrow}{entry}` once more: what `{tactic}` left of the goal computes to a term that holds the rewritten side again");
            if !refusal.words().contains(&advice) {
                refusal.message.advise(advice);
            }
            refusal
        }
        "rw-took-it-as-written" if refusal.undetermined().is_none() => {
            let advice = filled(by, "give `{entry}` a recursive call's arguments, to take it there: `{tactic}` took it at the call as the goal writes it");
            if refusal.words().contains(&advice) { refusal } else { refusal.advise_perhaps(advice) }
        }
        "rw-after-a-choice" => {
            let by_a_tactic = refusal.message.matter().and_then(|it| it.by_a_tactic());
            let no = by_a_tactic.is_some_and(|it| matches!(it.class(), matter::Class::NothingFound | matter::Class::BoundMet));
            match short(by).filter(|_| no) {
                Some(taken) => refusal.advise(format!(
                    "for another part, write the arguments of the equation around this call: `{kw}` took `{taken}`, one of several parts that fit, and this call's goal may come from it"
                )),
                None => refusal,
            }
        }
        "rw-found-for-a-recursive-call" if refusal.message.matter().is_some_and(|it| it.by_a_tactic().is_some()) => refusal.advise_perhaps(format!(
            "write the argument that a recursive call leaves to `{kw}`: the match has chosen it, and this call's goal may come from that choice"
        )),
        "rw-list-it-once-more" | "rw-took-it-as-written" | "rw-found-for-a-recursive-call" => refusal,
        _ => return Err(refusal),
    })
}

/// The refusal, which says besides that a definition of the list cannot be opened.
pub(super) fn besides(mut refusal: ElabError, shut: &ElabError) -> ElabError {
    let said = shut.message.finding();
    if refusal.message.finding().contains(&said) {
        return refusal;
    }
    refusal.message.append(format!(". Besides, {said}"));
    refusal.related.extend(shut.related.iter().cloned());
    if let Some(advice) = shut.message.advice() {
        let mut parts = crate::message::Parts::default();
        advice.iter().for_each(|part| parts.push(part));
        refusal.message.advise(parts);
    }
    refusal
}

pub(super) fn account(by: &mut Maker<'_, '_, '_, '_, '_>, fields: &Fields) -> String {
    let (all, left, looked) = (
        number(fields, "all"),
        number(fields, "left"),
        ticked(by, list(fields, "looked")),
    );
    let looked = if looked.is_empty() {
        looked
    } else {
        format!("; looked inside {looked}")
    };
    let left = if left == 0 {
        String::new()
    } else {
        format!("; {left} not rewritten")
    };
    let aside = field(fields, "aside")
        .filter(|it| **it != Part::Absent)
        .map_or(String::new(), |it| {
            format!(" [{}]", aside(by, row(Some(it))))
        });
    let (stand, start) = (
        stand(by, row(field(fields, "stand"))),
        super::sentences::filled(by, "`{tactic}`: motive `{motive}`", fields),
    );
    format!(
        "{start}; {all} occurrence{}: {stand}{left}{looked}; {} steps{aside}",
        s(all),
        number(fields, "steps")
    )
}

pub(super) fn doing(
    by: &mut Maker<'_, '_, '_, '_, '_>,
    code: &str,
    fields: &Fields,
) -> [String; 2] {
    let (what, why, wherein) = match code {
        "rw-reading" => (
            "whether the normal form of the {side} endpoint of `{tactic}`'s path `{path}` mentions a variable",
            "`{tactic}` leaves out the parts of the goal that lack a variable of the endpoint's normal form (with a dimension in scope, those that mention no variable). So it reads that normal form as far as its first variable, all of it if there is none, before it searches the goal, and again under each face that may change it, so the cost is the size of the part that it reads, not of the endpoint as written",
            "the endpoint",
        ),
        _ => (
            "where the {side} endpoint of `{tactic}`'s path `{path}` occurs in the goal",
            "`{tactic}` looks for that endpoint at every position of the goal once the goal has computed, the cases of a stuck `elim` too (`simp` enters those last), but in parts that cannot hold it: it opens every definition that unfolds here but a call whose own eliminator is stuck, so its cost is the size of what the goal unfolds to, not of the goal as written",
            "the goal or the endpoint",
        ),
    };
    let inside = match ticked(by, list(fields, "inside")) {
        none if none.is_empty() => none,
        names => format!(
            ". It was inside calls of {names}. To keep one from unfolding, take `abbrev` off it, or its name off the `unfolding` line, or move its use into a lemma"
        ),
    };
    let about = format!(
        "{why}{}. If one term in {wherein} is what grows large when unfolded, do the `{{tactic}}` in a function that takes that term as a parameter (a `where`-function will do), so that `{{tactic}}` meets only a variable there; or write the motive yourself with `subst`, which searches nothing",
        "{@inside}"
    );
    let fields = [fields, &[("@inside".into(), Part::Word(inside))]].concat();
    [what, &about].map(|it| super::sentences::filled(by, it, &fields))
}
