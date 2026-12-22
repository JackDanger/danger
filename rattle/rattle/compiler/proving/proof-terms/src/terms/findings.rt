// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Findings that a function's definitions share, such as that a callee is among its uses.
//!
//! To find a use, antt indexes all of them, and it does that again in each definition. So one lemma,
//! `NAME-found`, proves these findings, and the other definitions cite its fields. If only the function's
//! own lemma cites them, they are a hypothesis inside it.

use crate::builder::Builder;
use crate::callees::bounds::reused::Reused;
use crate::terms::expr::{Binder, Braces, Expr, Exprs, ModuleRef, Node};
use crate::terms::repeats::{Marks, SEEN, binder_of};
use crate::{Definition, Role, Unsupported};
use base::{ItemId, ItemIndex, ItemPath};

#[derive(Drop)]
pub(super) struct Finding<'a> {
    claim: Expr<'a>,
    proof: Expr<'a>,
    /// Those that occur in it, whether or not it binds them.
    pub(super) variables: Vec<Binder<'a>>,
    /// Whether it means the same wherever those do.
    pub(super) is_movable: bool,
    /// Whether its field is a function of `regions`. There is none until it is cited.
    takes_regions: Option<bool>,
}

#[derive(Drop)]
pub(crate) struct Findings<'a> {
    /// The lemma, at the function's entry, or the hypothesis that stands for it.
    pub(super) lemma: Expr<'a>,
    /// The module of the function's definitions. The lemma cites none, since they cite it.
    needs: ModuleRef<'a>,
    all: Vec<Finding<'a>>,
    by_claim: ItemIndex,
    /// Whether the definition that is being written cites one.
    is_cited: bool,
}

impl<'a> Finding<'a> {
    fn new(x: &'a Exprs, needs: ModuleRef<'a>, claim: Expr<'a>, proof: Expr<'a>) -> Self {
        let (mut seen, mut pending) = (Marks::new(), vec![claim, proof]);
        let (mut variables, mut is_movable) = (Vec::new(), true);
        while let Some(next) = pending.pop() {
            if seen.of(next) != 0 {
                continue;
            }
            seen.mark(next, SEEN);

            match x.node(next) {
                Node::Bound(binder) => variables.push(binder),
                Node::Global(module, _) | Node::GlobalAt(module, ..) if module == needs => {
                    is_movable = false
                }
                Node::Hole(_)
                | Node::Known(..)
                | Node::LemmaProof(..)
                | Node::Given(..)
                | Node::LetInstance(..)
                | Node::Snippet(..) => is_movable = false,
                node => {
                    let (first, last) = node.parts();
                    pending.extend(first);
                    pending.extend(last);
                }
            }
        }
        Finding {
            claim,
            proof,
            variables,
            is_movable,
            takes_regions: None,
        }
    }
}

impl<'a> Findings<'a> {
    /// The position of the first finding that has this claim.
    pub(super) fn position(&mut self, x: &'a Exprs, claim: Expr<'a>, proof: Expr<'a>) -> usize {
        let key = ItemId::from_bits(claim.number() as u64);
        if let Some(position) = self.by_claim.get(key) {
            return position;
        }
        let position = self.all.len();
        self.by_claim.insert(key, position);
        self.all.push(Finding::new(x, self.needs, claim, proof));
        position
    }

    pub(crate) fn take_cited(&mut self) -> bool {
        std::mem::replace(&mut self.is_cited, false)
    }

    pub(super) fn get(&self, position: usize) -> Option<&Finding<'a>> {
        self.all.get(position)
    }

    /// The field for it, unless that is a function of `regions` and shouldn't be, or the opposite.
    pub(super) fn cite(
        &mut self,
        x: &'a Exprs,
        position: usize,
        takes_regions: bool,
    ) -> Option<Expr<'a>> {
        let finding = self.all.get_mut(position)?;
        if finding.takes_regions == Some(!takes_regions) {
            return None;
        }
        finding.takes_regions = Some(takes_regions);
        self.is_cited = true;

        let field = field_at(x, self.lemma, position);
        Some(if takes_regions {
            x.apply(field, &[x.the("regions")])
        } else {
            field
        })
    }
}

/// There are none if the terms depend on where they are. A name that they bind anywhere counts as bound.
pub(crate) fn free_variables<'a>(x: &'a Exprs, terms: &[Expr<'a>]) -> Option<Vec<Binder<'a>>> {
    let (mut seen, mut pending) = (Marks::new(), terms.to_vec());
    let (mut all, mut bound) = (Vec::new(), Vec::new());
    while let Some(next) = pending.pop() {
        if seen.of(next) != 0 {
            continue;
        }
        seen.mark(next, SEEN);

        let node = x.node(next);
        bound.extend(binder_of(node));
        match node {
            Node::Bound(binder) => all.push(binder),
            Node::Hole(_)
            | Node::Known(..)
            | Node::LemmaProof(..)
            | Node::Given(..)
            | Node::LetInstance(..)
            | Node::Snippet(..) => return None,
            _ => {
                let (first, last) = node.parts();
                pending.extend(first);
                pending.extend(last);
            }
        }
    }
    all.retain(|it| !bound.contains(it));
    Some(all)
}

/// Whether it is `refl`, perhaps after the number of an instance, and needs no `regions`.
fn is_look_up<'a>(x: &'a Exprs, claim: Expr<'a>, proof: Expr<'a>) -> bool {
    let outer = [
        x.common("entry"),
        x.common("declarations"),
        x.common("generics"),
    ];
    let last = match x.node(proof) {
        Node::Pair(_, last) => last,
        _ => proof,
    };
    last == x.refl()
        && free_variables(x, &[claim, proof]).is_some_and(|all| all
            .iter()
            .all(|it| outer.contains(it)))
}

const FOUND: &str = "this-found";

const USED: &str = "this-used";

pub(super) fn is_hypothesis(binder: Binder<'_>) -> bool {
    [FOUND, USED].contains(&binder.name.as_str())
}

/// antt takes a field to be read by any that comes 63 or more after it, and then computes what it proves.
const FIELDS_PER_GROUP: usize = 32;

fn field_at<'a>(x: &'a Exprs, record: Expr<'a>, position: usize) -> Expr<'a> {
    let group = x.field(record, &format!("group-{}", position / FIELDS_PER_GROUP));
    x.field(group, &format!("finding-{position}"))
}

/// A record of records. Each field has its position, in order.
fn in_groups<'a>(x: &'a Exprs, braces: Braces, all: &[(usize, Expr<'a>)]) -> Expr<'a> {
    let (mut groups, mut fields, mut last) = (Vec::new(), Vec::new(), None);
    for &(position, it) in all {
        let group = position / FIELDS_PER_GROUP;
        if let Some(earlier) = last
            && earlier != group
        {
            groups.push((
                x.common(&format!("group-{earlier}")),
                x.record(braces, &fields),
            ));
            fields.clear();
        }
        last = Some(group);
        fields.push((x.common(&format!("finding-{position}")), it));
    }
    if let Some(group) = last {
        groups.push((
            x.common(&format!("group-{group}")),
            x.record(braces, &fields),
        ));
    }
    x.record(braces, &groups)
}

impl Exprs {
    /// `as_typed`, by the name that only findings use.
    fn finding_mark<'a>(&'a self) -> Expr<'a> {
        let module = ItemPath::root("RattleTyping").child("Proofs");
        self.global(&module.child("Citations"), FINDING_MARK)
    }

    /// `after_bounds`, by the name that it has where a lemma may replace the proof.
    pub(crate) fn after_reusable_bounds<'a>(&'a self) -> Expr<'a> {
        let module = ItemPath::root("RattleChecker").child("Generics");
        self.global(&module.child("Evidence"), AFTER_BOUNDS)
    }

    /// It takes a contract, its generics and a proof of their bounds, and is never written out.
    pub(crate) fn needs_mark<'a>(&'a self) -> Expr<'a> {
        let module = ItemPath::root("RattleChecker").child("Generics");
        self.global(&module.child("Evidence"), NEEDS)
    }

    /// If so, the lemma or else the proof.
    pub(super) fn as_needs<'a>(
        &'a self,
        expr: Expr<'a>,
        reused: Option<&Reused<'a>>,
    ) -> Option<Expr<'a>> {
        if expr.extent.mark == Mark::Needs
            && let Node::Apply(function, proof) = self.node(expr)
            && let Node::Apply(function, generics) = self.node(function)
            && let Node::Apply(_, contract) = self.node(function)
        {
            let lemma = reused.and_then(|it| it.lemma(self, contract, generics));
            return Some(lemma.unwrap_or(proof));
        }
        None
    }

    /// If so, the name for the bounds, the lemma and what cites them.
    pub(super) fn as_reused<'a>(
        &'a self,
        expr: Expr<'a>,
        reused: Option<&Reused<'a>>,
    ) -> Option<(Binder<'a>, Expr<'a>, Expr<'a>)> {
        if expr.extent.mark == Mark::Reusable
            && let Node::Apply(function, then) = self.node(expr)
            && let Node::Lambda(binder, rest) = self.node(then)
            && let Node::Apply(function, _) = self.node(function)
            && let Node::Apply(function, generics) = self.node(function)
            && let Node::Apply(_, contract) = self.node(function)
        {
            return Some((binder, reused?.lemma(self, contract, generics)?, rest));
        }
        None
    }

    /// Its claim and its proof, if it is a finding.
    pub(crate) fn as_finding<'a>(&'a self, expr: Expr<'a>) -> Option<(Expr<'a>, Expr<'a>)> {
        if expr.extent.mark == Mark::Finding
            && let Node::Apply(function, proof) = self.node(expr)
            && let Node::Apply(mark, claim) = self.node(function)
            && let Node::Global(..) = self.node(mark)
        {
            return Some((claim, proof));
        }
        None
    }
}

const FINDING_MARK: &str = "as_typed";

const AFTER_BOUNDS: &str = "after_bounds";

const NEEDS: &str = "needs_of_call";

/// What a definition's name says, if it isn't the one that `RattleChecker.Terms` has for it.
#[derive(Clone, Copy, PartialEq)]
#[total]
pub(super) enum Mark {
    Unmarked,
    Finding,
    Reusable,
    Needs,
}

impl Mark {
    pub(super) fn of(module: ModuleRef<'_>, name: &str) -> Mark {
        if module.path().names().len() != 3 {
            Mark::Unmarked
        } else if name == FINDING_MARK {
            Mark::Finding
        } else if name == AFTER_BOUNDS {
            Mark::Reusable
        } else if name == NEEDS {
            Mark::Needs
        } else {
            Mark::Unmarked
        }
    }
}

impl<'a> Builder<'a> {
    /// A proof of the logic's `name` at these arguments. A definition that has the function's entry cites
    /// it from the lemma.
    pub(crate) fn found_once(
        &self,
        (module, name): (&str, &str),
        arguments: &[Expr<'a>],
        proof: Expr<'a>,
    ) -> Expr<'a> {
        if !self.has_one_entry() {
            return proof;
        }
        self.found_as(self.logic(module, name, arguments), proof)
    }

    pub(crate) fn found_as(&self, claim: Expr<'a>, proof: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        if self.has_one_entry() {
            x.apply(x.finding_mark(), &[claim, proof])
        } else {
            proof
        }
    }

    /// Whether `entry` is the function's own in all of its definitions, and gives all that is assumed here.
    pub(crate) fn has_one_entry(&self) -> bool {
        let x = self.exprs;
        !self.keeps_numbers
            && self.future.is_none()
            && self.own.shared_default().is_none()
            && self.own_givens() == x.call("givens", &[x.the("entry")])
    }

    /// That the logic's `name`, at these arguments, is among the function's uses.
    pub(crate) fn is_used(&self, (module, name): (&str, &str), arguments: &[Expr<'a>]) -> Expr<'a> {
        let proof = self.exprs.refl();
        if !self.has_one_entry() {
            return proof;
        }
        let about = [self.own_givens(), self.logic(module, name, arguments)];
        self.found_once(("RattleTyping.Givens", "Uses"), &about, proof)
    }

    /// A definition of the logic that `RattleChecker.Terms` doesn't list, at these arguments.
    pub(crate) fn logic(&self, module: &str, name: &str, arguments: &[Expr<'a>]) -> Expr<'a> {
        let mut names = Vec::new();
        for part in module.split('.') {
            names.push(base::Name::new(part));
        }
        let x = self.exprs;
        x.apply(x.global(&ItemPath::new(names), name), arguments)
    }

    pub(crate) fn no_findings(&self) -> Findings<'a> {
        let x = self.exprs;
        let mut lemma = self.state.this_call.ty;
        if !self.keeps_numbers {
            let global = x.global(&self.modules.needs, &self.own_name("found"));
            lemma = x.apply(global, &[x.the("entry")]);
        }
        Findings {
            lemma,
            needs: x.module_at(&self.modules.needs),
            all: Vec::new(),
            by_claim: ItemIndex::new(),
            is_cited: false,
        }
    }

    /// Adds the lemma, unless only the function's own cites it. `citing` has the positions and bodies of
    /// the definitions that do.
    pub(crate) fn add_findings(
        &mut self,
        findings: &mut Findings<'a>,
        citing: &[(usize, Expr<'a>)],
        definitions: &mut Vec<Definition>,
    ) -> Result<(), Unsupported> {
        if let &[(position, body)] = citing
            && let Some(it) = definitions.get_mut(position)
            && it.role == Role::Lemma
            && it.name == self.own_name("lemma")
            && self.assume_in_certificate(findings)
        {
            it.body = self.export_body(body, true, Some(findings))?;
        } else if !citing.is_empty() {
            definitions.push(self.findings_lemma(findings)?);
        }
        Ok(())
    }

    /// Has the certificate take them as a hypothesis, so that antt leaves their proofs to its kernel.
    fn assume_in_certificate(&mut self, findings: &mut Findings<'a>) -> bool {
        let (x, (claims, proofs)) = (self.exprs, self.claims_and_proofs(findings));
        let Some(certificate) = self.merged.take_certificate() else {
            return false;
        };
        let (found, goal) = (x.fresh(FOUND), x.call("Certificate", &[x.the("entry")]));
        let under = x.lambda(found, certificate.1);
        // The exporter names what a replacement repeats.
        let shown = x.bound(x.fresh("proofs"));
        self.merged.add(shown, proofs);
        let whole = x.call("entailment", &[claims, goal, under, shown]);
        let whole = self.assuming_look_ups(proofs, goal, whole);
        self.merged.add(certificate.0, whole);
        findings.lemma = x.bound(found);
        true
    }

    /// The same for the look-ups inside `proofs`, since a rule may read what it is given.
    fn assuming_look_ups(&mut self, proofs: Expr<'a>, goal: Expr<'a>, whole: Expr<'a>) -> Expr<'a> {
        let (x, mut seen, mut pending) = (self.exprs, Marks::new(), vec![proofs]);
        let (found, mut claims, mut shown) = (x.fresh(USED), Vec::new(), Vec::new());
        while let Some(next) = pending.pop() {
            if seen.of(next) != 0 {
                continue;
            }
            seen.mark(next, SEEN);
            match x.as_finding(next) {
                Some((claim, proof)) if is_look_up(x, claim, proof) => {
                    let field = claims.len();
                    self.merged.add(next, field_at(x, x.bound(found), field));
                    claims.push((field, claim));
                    shown.push((field, proof));
                }
                Some((_, proof)) => pending.push(proof),
                None => {
                    let (first, last) = x.node(next).parts();
                    pending.extend(first);
                    pending.extend(last);
                }
            }
        }
        if claims.is_empty() {
            return whole;
        }
        let (claims, shown) = (
            in_groups(x, Braces::Product, &claims),
            in_groups(x, Braces::Value, &shown),
        );
        x.call("entailment", &[claims, goal, x.lambda(found, whole), shown])
    }

    fn claims_and_proofs(&self, findings: &Findings<'a>) -> (Expr<'a>, Expr<'a>) {
        let (x, mut claims, mut proofs) = (self.exprs, Vec::new(), Vec::new());
        let regions = x.common("regions");
        let all_regions = self.logic("RattleDescriptions.Callable", "Regions", &[]);
        for (field, it) in findings.all.iter().enumerate() {
            if it.takes_regions == Some(true) {
                claims.push((field, x.pi(regions, all_regions, it.claim)));
                proofs.push((field, x.lambda(regions, it.proof)));
            } else if it.takes_regions == Some(false) {
                claims.push((field, it.claim));
                proofs.push((field, it.proof));
            }
        }
        (
            in_groups(x, Braces::Product, &claims),
            in_groups(x, Braces::Value, &proofs),
        )
    }

    fn findings_lemma(&mut self, findings: &Findings<'a>) -> Result<Definition, Unsupported> {
        let (x, (claims, proofs)) = (self.exprs, self.claims_and_proofs(findings));
        let proofs = self.assuming_look_ups(proofs, claims, proofs);
        let (entry, its_type) = (x.common("entry"), x.call("Entry", &[self.subject()]));
        let (ty, body) = (x.pi(entry, its_type, claims), x.lambda(entry, proofs));
        Ok(Definition {
            name: self.own_name("found"),
            role: Role::Lemma,
            ty: self.export(self.with_builtins(ty))?,
            body: self.export_body(body, true, None)?,
        })
    }
}
