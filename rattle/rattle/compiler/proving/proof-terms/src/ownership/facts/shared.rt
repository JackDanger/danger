// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A law of a type with no parameters is a lemma that the crate's functions share. It takes the type's
//! lifetimes, and what it needs of a function's uses.

use crate::Role;
use crate::builder::Builder;
use crate::certificate::rows::MOST_SHARED;
use crate::terms::expr::{Binder, Expr, Exprs, Node};
use crate::terms::findings::free_variables;
use crate::terms::rewrite::Rewrite;
use antt::{Fields, Subterms, Term};
use base::{ItemId, ItemIndex, hash_with};

/// The facade checks the definitions with such names before the functions that cite them.
const SHARED: &str = "crate-";

/// Its lifetimes are `regions 0`, `regions 1` and so on.
#[derive(Clone, Drop)]
pub(super) struct Lemma<'a> {
    name: Expr<'a>,
    /// The findings that it takes.
    needs: Vec<Expr<'a>>,
}

fn with_word(hash: u64, word: &str) -> u64 {
    hash_with(hash, word.as_bytes())
}

fn with_number(hash: u64, number: u64) -> u64 {
    hash_with(hash, &number.to_le_bytes())
}

fn with_fields(mut hash: u64, mut fields: &Fields) -> u64 {
    while let Fields::Field(name, _, rest) = fields {
        hash = with_word(hash, name.as_str());
        fields = &**rest;
    }
    hash
}

/// There is none if it has a form that laws of facts lack.
fn with_term(mut hash: u64, whole: &Term) -> Option<u64> {
    for term in Subterms::of(whole) {
        hash = match term {
            Term::Global(module, name) => {
                with_word(with_number(hash, module.id().to_bits()), name.as_str())
            }
            Term::Local(position) => with_number(with_word(hash, "local"), *position as u64),
            Term::Number(value) => with_number(with_word(hash, "number"), *value),
            Term::Universe(level) => with_number(with_word(hash, "Type"), *level as u64),
            Term::Apply(..) => with_word(hash, "apply"),
            Term::Lambda(..) => with_word(hash, "λ"),
            Term::Pi(..) => with_word(hash, "Π"),
            Term::InstancePi(..) => with_word(hash, "instance"),
            Term::Let(..) => with_word(hash, "let"),
            Term::Pair(..) => with_word(hash, "pair"),
            Term::Project(_, name) => with_word(with_word(hash, "field"), name.as_str()),
            Term::Record(fields) => with_fields(with_word(hash, "record"), fields),
            Term::RecordType(fields) => with_fields(with_word(hash, "product"), fields),
            Term::Cases(_, fields) => with_fields(with_word(hash, "cases"), fields),
            _ => return None,
        };
    }
    Some(hash)
}

fn nth<'a>(x: &'a Exprs, name: &str, position: usize) -> Binder<'a> {
    x.common(&format!("{name}-{position}"))
}

/// In every part of it. It binds no variable of what is replaced.
pub(crate) fn replaced<'a>(
    x: &'a Exprs,
    term: Expr<'a>,
    pairs: &[(Expr<'a>, Expr<'a>)],
) -> Expr<'a> {
    if pairs.is_empty() {
        return term;
    }
    let mut rewrite = Rewrite::of(x, term);
    while let Some(part) = rewrite.next() {
        match pairs.iter().find(|it| it.0 == part) {
            Some(pair) => rewrite.put(pair.1),
            None => rewrite.enter(),
        }
    }
    rewrite.result()
}

/// The variable for `regions i` or `lasts i`.
fn as_parameter<'a>(x: &'a Exprs, part: Expr<'a>) -> Option<Expr<'a>> {
    if let Node::Apply(function, position) = x.node(part)
        && let (Node::Bound(of), Node::Number(position)) = (x.node(function), x.node(position))
        && (of == x.common("regions") || of == x.common("lasts"))
    {
        return Some(x.bound(nth(x, of.name.as_str(), position as usize)));
    }
    None
}

impl<'a> Builder<'a> {
    pub(crate) fn can_share_laws(&self) -> bool {
        self.has_one_entry()
            && !self.has_openings()
            && self.asked.reading.is_none()
            && self.plan.opaque_below(self.planned.id()).is_empty()
    }

    /// Its name has a hash of all that it says. There is none if that depends on the function.
    pub(crate) fn share_by_hash(
        &mut self,
        kind: &str,
        role: Role,
        ty: Expr<'a>,
        body: Expr<'a>,
    ) -> Option<Expr<'a>> {
        let (ty, body) = (
            self.export_shared(self.with_builtins(ty))?,
            self.export_shared(body)?,
        );
        self.share_terms(kind, role, ty, body)
    }

    fn share_terms(&mut self, kind: &str, role: Role, ty: Term, body: Term) -> Option<Expr<'a>> {
        for term in Subterms::of(&ty).chain(Subterms::of(&body)) {
            if let Term::Global(module, name) = term
                && *module == self.modules.needs
                && !name.as_str().starts_with(SHARED)
            {
                return None;
            }
        }
        let hash = with_term(with_term(ItemId::root(kind).to_bits(), &ty)?, &body)?;
        let name = format!("{SHARED}{kind}-{hash}");
        Some(self.add_shared(&name, role, ty, body))
    }

    /// Both are under `λ regions during lasts.`, and `regions` has `count` lifetimes.
    pub(super) fn share_law(
        &mut self,
        claim: Expr<'a>,
        proof: Expr<'a>,
        count: usize,
    ) -> Option<Lemma<'a>> {
        let (x, mut needs) = (self.exprs, Vec::new());
        let mut body = self.over_parameters(proof, &mut needs)?;
        let mut ty = self.over_parameters(claim, &mut Vec::new())?;

        let (module, during) = ("RattleOwnership.Lifetime", x.common("during"));
        for position in (0..count).rev() {
            let lifetime = x.bound(nth(x, "regions", position));
            let lasts = self.logic(module, "◌⊑◌", &[x.bound(during), lifetime]);
            ty = x.pi(nth(x, "lasts", position), lasts, ty);
            body = x.lambda(nth(x, "lasts", position), body);
        }
        let lifetime = self.logic(module, "Lifetime", &[]);
        ty = x.pi(during, lifetime, ty);
        body = x.lambda(during, body);

        for (position, finding) in needs.iter().enumerate().rev() {
            let (needed, _) = x.as_finding(*finding)?;
            let needed = self.over_parameters(needed, &mut Vec::new())?;
            ty = x.pi(nth(x, "found", position), needed, ty);
            body = x.lambda(nth(x, "found", position), body);
        }
        let inside = (ty, body);
        for position in (0..count).rev() {
            ty = x.pi(nth(x, "regions", position), lifetime, ty);
            body = x.lambda(nth(x, "regions", position), body);
        }
        // A nested type's law takes a finding for each level, and each of those names the levels inside it.
        let name = if x.has_more_nodes(ty, MOST_SHARED) {
            let ty = self.export_shared_naming(self.with_builtins(ty), inside.0)?;
            let body = self.export_shared_naming(body, inside.1)?;
            self.share_terms("law", Role::Lemma, ty, body)?
        } else {
            self.share_by_hash("law", Role::Lemma, ty, body)?
        };
        Some(Lemma { name, needs })
    }

    /// With a variable for each lifetime and each finding, which it adds to `needs`.
    fn over_parameters(&self, term: Expr<'a>, needs: &mut Vec<Expr<'a>>) -> Option<Expr<'a>> {
        let (x, mut positions) = (self.exprs, ItemIndex::new());
        let mut rewrite = Rewrite::of(x, term);
        while let Some(part) = rewrite.next() {
            if let Some((claim, _)) = x.as_finding(part) {
                let key = ItemId::from_bits(claim.number() as u64);
                let position = positions.get(key).unwrap_or(needs.len());
                if position == needs.len() {
                    let outer = [x.common("regions"), x.common("declarations")];
                    let free = free_variables(x, &[claim])?;
                    if !free.iter().all(|it| outer.contains(it)) {
                        return None;
                    }
                    positions.insert(key, position);
                    needs.push(part);
                }
                rewrite.put(x.bound(nth(x, "found", position)));
            } else if let Some(variable) = as_parameter(x, part) {
                rewrite.put(variable);
            } else {
                rewrite.enter();
            }
        }
        Some(rewrite.result())
    }

    /// Each `regions i` and `lasts i` that differs at these lifetimes, with what it is there.
    pub(super) fn changed_positions(&self, lifetimes: &[Expr<'a>]) -> Vec<(Expr<'a>, Expr<'a>)> {
        let mut pairs = Vec::new();
        for (position, lifetime) in lifetimes.iter().enumerate() {
            let general = self.at_position("regions", position);
            if general != *lifetime {
                pairs.push((general, *lifetime));
                pairs.push((
                    self.at_position("lasts", position),
                    self.lasts_in_row(*lifetime),
                ));
            }
        }
        pairs
    }

    pub(super) fn by_lemma(&self, lemma: &Lemma<'a>, lifetimes: &[Expr<'a>]) -> Expr<'a> {
        let (x, pairs) = (self.exprs, self.changed_positions(lifetimes));
        let mut arguments = lifetimes.to_vec();
        for finding in &lemma.needs {
            arguments.push(replaced(x, *finding, &pairs));
        }
        arguments.push(x.the("during"));
        for lifetime in lifetimes {
            arguments.push(self.lasts_in_row(*lifetime));
        }
        x.apply(lemma.name, &arguments)
    }
}
