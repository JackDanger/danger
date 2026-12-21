// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes the parts of a certificate inside the function's lemma, while they are small. A definition costs
//! antt more than most of them do.

use super::{Builder, Declaration};
use crate::Role;
use crate::terms::expr::{Expr, Exprs, Node};
use base::{ItemId, ItemIndex};

/// The most nodes of the lemmas that join one definition, of the tables that their types cite, and of each
/// other part. The certificate's own fields aren't counted.
const MOST_NODES: u32 = 2000;

/// The same for each callee.
const SMALL_CALLEE: u32 = 200;

/// The same for a cut that is written in the table of cuts.
const SMALL_CUT: u32 = 600;

/// The most nodes that such cuts have together.
const MOST_IN_CUTS: u32 = 20_000;

/// What stands in for each citation of a definition that was merged.
#[derive(Drop)]
pub(crate) struct Merged<'a> {
    by_citation: ItemIndex,
    replacements: Vec<Expr<'a>>,
    certificate: Option<(Expr<'a>, Expr<'a>)>,
}

fn key_of(term: Expr<'_>) -> ItemId {
    ItemId::from_bits(term.number() as u64)
}

impl<'a> Merged<'a> {
    pub(crate) fn new() -> Self {
        Merged {
            by_citation: ItemIndex::new(),
            replacements: Vec::new(),
            certificate: None,
        }
    }

    pub(crate) fn add(&mut self, citation: Expr<'a>, replacement: Expr<'a>) {
        self.by_citation
            .insert(key_of(citation), self.replacements.len());
        self.replacements.push(replacement);
    }

    /// Its citation and what stands in for that.
    pub(crate) fn take_certificate(&mut self) -> Option<(Expr<'a>, Expr<'a>)> {
        self.certificate.take()
    }

    pub(crate) fn replacement(&self, citation: Expr<'a>) -> Option<Expr<'a>> {
        if self.replacements.is_empty() {
            return None;
        }
        let position = self.by_citation.get(key_of(citation))?;
        self.replacements.get(position).copied()
    }
}

#[derive(Clone, Copy, PartialEq)]
#[total]
enum Part {
    /// Only the certificate cites it.
    OfCertificate,
    /// The lemmas' types cite it too.
    OfLemmas,
    /// Only those do.
    Claims,
    /// Only the table of cuts cites it.
    Cut,
    Certificate,
    /// One that is large is better checked by itself.
    Callee,
    /// The lemma and the steps from the cut that has this number, its label.
    Lemma(usize),
    Steps(usize),
}

fn part_named(suffix: &str) -> Option<Part> {
    let label = |start: &str| suffix.strip_prefix(start)?.parse::<usize>().ok();
    Some(match suffix {
        "tables" | "steps" => Part::OfCertificate,
        "types" | "callees" | "cuts" => Part::OfLemmas,
        "claims" => Part::Claims,
        "certificate" => Part::Certificate,
        _ if label("cut-").is_some() => Part::Cut,
        _ if label("callee-").is_some() => Part::Callee,
        _ if let Some(it) = label("steps-") => Part::Steps(it),
        _ => Part::Lemma(label("from-")?),
    })
}

#[derive(Clone, Copy)]
struct Candidate<'a> {
    part: Part,
    global: Expr<'a>,
    citation: Expr<'a>,
    ty: Expr<'a>,
    body: Expr<'a>,
}

/// Its nodes, without those of what it cites. There is no count if it has too many.
fn count_nodes<'a>(x: &'a Exprs, whole: Expr<'a>) -> Option<u32> {
    let (mut left, mut pending) = (MOST_NODES, vec![whole]);
    while let Some(next) = pending.pop() {
        left = left.checked_sub(1)?;
        match x.node(next) {
            Node::Hole(hole) => pending.push(x.content(hole)?),
            node => {
                let (first, last) = node.parts();
                pending.extend(first);
                pending.extend(last);
            }
        }
    }
    MOST_NODES.checked_sub(left)
}

/// The labels of the lemmas that these answers cite.
fn labels_in<'a>(x: &'a Exprs, answers: Expr<'a>, lemmas: &ItemIndex) -> Vec<usize> {
    let (mut labels, mut pending) = (Vec::new(), vec![answers]);
    while let Some(next) = pending.pop() {
        match (lemmas.get(key_of(next)), x.node(next)) {
            (Some(label), _) => labels.push(label),
            (None, Node::Hole(hole)) => pending.extend(x.content(hole)),
            (None, Node::Pair(first, second)) => pending.extend([first, second]),
            _ => {}
        }
    }
    labels
}

/// Its type and body inside their first binders, and how it is cited there.
fn inside<'a>(x: &'a Exprs, global: Expr<'a>, it: &Declaration<'a>) -> [Expr<'a>; 3] {
    let (mut citation, mut ty, mut body) = (global, it.ty, it.body);
    while let Node::InstancePi(_, _, rest) = x.node(ty) {
        ty = rest;
    }
    while let (Node::Pi(binder, _, result), Node::Lambda(_, rest)) = (x.node(ty), x.node(body))
        && (binder == x.common("entry") || binder == x.common("needs"))
    {
        citation = x.apply(citation, &[x.bound(binder)]);
        (ty, body) = (result, rest);
    }
    [citation, ty, body]
}

impl<'a> Builder<'a> {
    /// Takes out the definitions that it merges.
    pub(super) fn merge_certificate(&mut self) {
        let Some((merged, kept)) = self.merged_certificate() else {
            return;
        };
        self.merged = merged;
        let all = std::mem::take(&mut self.declarations);
        for (it, is_kept) in all.into_iter().zip(kept) {
            if is_kept {
                self.declarations.push(it);
            }
        }
        // Like the certificate that it now has, which only changes how the exporter writes it.
        let lemma = self.own_name("lemma");
        for it in &mut self.declarations {
            it.is_unread |= it.name == lemma && it.role == Role::Lemma;
        }
    }

    fn merged_certificate(&self) -> Option<(Merged<'a>, Vec<bool>)> {
        let (x, answers, prefix) = (self.exprs, self.plain_answers?, self.own_name(""));
        let mut candidates = Vec::new();
        for it in &self.declarations {
            let Some(part) = it.name.strip_prefix(prefix.as_str()).and_then(part_named) else {
                candidates.push(None);
                continue;
            };

            // Its name may end in any word, since an author names loops.
            if it.role == Role::Given {
                candidates.push(None);
                continue;
            }
            // The exporter would rewrite the citations.
            if self.at_pick(it.body) != it.body || self.at_pick(it.ty) != it.ty {
                return None;
            }
            let global = x.global(&self.modules.needs, &it.name);
            let [citation, ty, body] = inside(x, global, it);
            candidates.push(Some(Candidate {
                part,
                global,
                citation,
                ty,
                body,
            }));
        }

        let are_written = self.written_lemmas(&candidates, answers);
        let mut left = MOST_NODES;
        let mut has_all = true;
        for it in candidates.iter().flatten() {
            match it.part {
                Part::Lemma(label) => has_all &= are_written.get(label) == Some(&true),
                Part::OfLemmas | Part::Cut => match count_nodes(x, it.body).and_then(
                    |it| left.checked_sub(it),
                ) {
                    Some(fewer) => left = fewer,
                    None => has_all = false,
                },
                _ => {}
            }
        }

        let (mut merged, mut kept, mut named) = (Merged::new(), Vec::new(), Vec::new());
        let (mut certificate, mut left_for_cuts) = (None, MOST_IN_CUTS);
        for candidate in &candidates {
            let is_merged = match candidate {
                Some(it) => match it.part {
                    Part::Lemma(label) | Part::Steps(label) => {
                        are_written.get(label) == Some(&true)
                    }
                    Part::OfCertificate => count_nodes(x, it.body).is_some(),
                    Part::OfLemmas | Part::Claims => has_all,
                    Part::Cut => {
                        let nodes = count_nodes(x, it.body).filter(|it| *it <= SMALL_CUT);
                        let fewer = nodes.and_then(|it| left_for_cuts.checked_sub(it));
                        left_for_cuts = fewer.unwrap_or(left_for_cuts);
                        has_all || fewer.is_some()
                    }
                    Part::Callee => {
                        has_all && count_nodes(x, it.body).is_some_and(|it| it <= SMALL_CALLEE)
                    }
                    Part::Certificate => true,
                },
                None => false,
            };
            kept.push(!is_merged);
            let (Some(it), true) = (candidate, is_merged) else {
                continue;
            };

            match it.part {
                Part::Lemma(_) | Part::Steps(_) | Part::Cut => merged.add(it.citation, it.body),
                Part::OfCertificate | Part::OfLemmas | Part::Callee => {
                    let binder = x.fresh("part");
                    merged.add(it.citation, x.bound(binder));
                    named.push((binder, x.call("as_typed", &[it.ty, it.body])));
                }
                Part::Claims => {}
                Part::Certificate => certificate = Some(*it),
            }
        }

        if self.cites_merged(&candidates, &kept, &merged) {
            return None;
        }
        let Candidate { global, body, .. } = certificate?;
        let mut whole = body;
        for &(binder, value) in named.iter().rev() {
            whole = x.add(Node::Let(binder, value, whole));
        }
        let needs = x.common("needs");
        let given = self.at_generics(x.bound(needs));
        let citation = x.apply(global, &[x.the("entry"), given]);
        let whole = x.add(Node::Let(needs, given, whole));
        merged.add(citation, whole);
        merged.certificate = Some((citation, whole));
        Some((merged, kept))
    }

    /// Whether a definition that stays, other than the lemma, names one that only the lemma will have.
    fn cites_merged(
        &self,
        candidates: &[Option<Candidate<'a>>],
        kept: &[bool],
        merged: &Merged<'a>,
    ) -> bool {
        let (x, lemma) = (self.exprs, self.own_name("lemma"));
        let (mut gone, mut seen, mut pending) = (ItemIndex::new(), ItemIndex::new(), Vec::new());
        for ((it, candidate), is_kept) in self.declarations.iter().zip(candidates).zip(kept) {
            if let (Some(candidate), false) = (candidate, *is_kept) {
                gone.insert(key_of(candidate.global), 0);
            } else if it.name != lemma || it.role != Role::Lemma {
                pending.extend([it.ty, it.body]);
            }
        }
        while let Some(next) = pending.pop() {
            if seen.get(key_of(next)).is_some() {
                continue;
            }
            seen.insert(key_of(next), 0);
            match (merged.replacement(next), x.node(next)) {
                (Some(it), _) if !matches!(x.node(it), Node::Bound(_)) => pending.push(it),
                _ if gone.get(key_of(next)).is_some() => return true,
                (_, Node::Hole(hole)) => pending.extend(x.content(hole)),
                (_, node) => {
                    let (first, last) = node.parts();
                    pending.extend(first);
                    pending.extend(last);
                }
            }
        }
        false
    }

    /// By label, whether a lemma is written where it is cited. One that isn't starts a group of its own.
    fn written_lemmas(&self, candidates: &[Option<Candidate<'a>>], answers: Expr<'a>) -> Vec<bool> {
        let (x, mut lemmas) = (self.exprs, ItemIndex::new());
        let mut parts = vec![(None, Some(0u32)); self.cuts.len()];
        for it in candidates.iter().flatten() {
            if let Part::Lemma(label) | Part::Steps(label) = it.part
                && let Some((rest, nodes)) = parts.get_mut(label)
            {
                *nodes = nodes.and_then(|sum| sum.checked_add(count_nodes(x, it.body)?));
                if let (Part::Lemma(_), Node::Pair(_, later)) = (it.part, x.node(it.body)) {
                    lemmas.insert(key_of(it.citation), label);
                    *rest = Some(later);
                }
            }
        }

        let (mut are_written, mut groups) = (vec![false; parts.len()], vec![MOST_NODES]);
        let mut pending = vec![(answers, 0usize)];
        for _ in 0..=parts.len() {
            let Some((cited, group)) = pending.pop() else {
                break;
            };
            for label in labels_in(x, cited, &lemmas) {
                let Some(&(Some(later), nodes)) = parts.get(label) else {
                    continue;
                };
                let mut own = groups.len();
                if let (Some(left), Some(flag)) = (
                    groups.get_mut(group),
                    are_written.get_mut(label),
                )
                    && let Some(fewer) = nodes.and_then(|it| left.checked_sub(it))
                {
                    (*left, *flag, own) = (fewer, true, group);
                } else {
                    groups.push(MOST_NODES.saturating_sub(nodes.unwrap_or(MOST_NODES)));
                }
                pending.push((later, own));
            }
        }
        are_written
    }
}
