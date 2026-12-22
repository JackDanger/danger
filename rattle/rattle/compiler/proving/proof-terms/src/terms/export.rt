// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Turns finished terms into antt's, whose variables are numbers.

use crate::Unsupported;
use crate::builder::Builder;
use crate::builder::merging::Merged;
use crate::callees::bounds::reused::{OTHER_GIVENS, Reused};
use crate::certificate::known::{Entry, Parts};
use crate::terms::in_scope::InScope;
use crate::terms::expr::{Binder, Braces, Expr, Exprs, Field, ModuleRef, Node, Word, count};
use crate::terms::findings::{Finding, Findings, is_hypothesis};
use crate::terms::repeats::{Cited, Marks, NAMED, Reach, SEEN, binder_of, key_of, repeated_in};
use antt::{Fields, Location, Snippet, Term};
use base::{ItemIndex, ItemPath, Name, Span};
use stack::{Machine, Stack, Step};
use std::collections::HashSet;

#[derive(Drop)]
struct Exporter<'p, 'a> {
    exprs: &'a Exprs,
    parts: &'p Parts<'a>,
    scope: InScope<'a>,
    /// In a type, the record that has the earlier entries.
    opened: Binder<'a>,
    /// Those that a named term may mention.
    outer: [Binder<'a>; 3],
    given: Vec<(Binder<'a>, Expr<'a>)>,
    /// How many of those hold in every definition.
    always_given: usize,
    chosen: &'p [(Binder<'a>, Expr<'a>)],
    /// Inside a lemma's proof, the first entry that it makes.
    first_new: Option<u32>,
    named: Vec<Named<'a>>,
    /// The position of each term's last name.
    last_names: ItemIndex,
    /// What follows the binders that a definition's body starts with, until it is reached.
    start: Option<Expr<'a>>,
    /// In a term with no binder, whose repeated parts have names.
    is_in_named: bool,
    /// An application that takes more arguments, until it is reached. Under a `let`, antt would fill in no
    /// implicit one among those.
    partial: Option<Expr<'a>>,
    /// A proof of nested impls' bounds whose names are being bound, until it is reached.
    naming: Option<Expr<'a>>,
    /// Whether small terms get names too. No author reads such a definition.
    names_all: bool,
    /// Then, what follows a λ that binds `regions`, until it is reached.
    under_regions: Option<Expr<'a>>,
    findings: Option<&'p mut Findings<'a>>,
    reused: Option<&'p Reused<'a>>,
    merged: Option<&'p Merged<'a>>,
}

/// A term that a `let` binds, with the lengths of `scope` and `given` outside that.
#[derive(Clone, Copy)]
struct Named<'a> {
    term: Expr<'a>,
    binder: Binder<'a>,
    height: usize,
    given_count: usize,
    /// The position of its name before this one.
    earlier: Option<usize>,
}

/// How a definition's body is written.
#[derive(Drop)]
struct Style<'p, 'a> {
    start: Option<Expr<'a>>,
    names_all: bool,
    /// A part with names of its own.
    with_names: Option<Expr<'a>>,
    findings: Option<&'p mut Findings<'a>>,
    reused: Option<&'p Reused<'a>>,
    merged: Option<&'p Merged<'a>>,
}

impl Style<'_, '_> {
    fn plain() -> Self {
        Style {
            start: None,
            names_all: false,
            with_names: None,
            findings: None,
            reused: None,
            merged: None,
        }
    }
}

impl<'a> Builder<'a> {
    pub(crate) fn export(&self, expr: Expr<'a>) -> Result<Term, Unsupported> {
        self.export_from(self.at_pick(expr), Style::plain())
    }

    /// With no instance for what the function's own type hides.
    pub(crate) fn export_as_is(&self, expr: Expr<'a>) -> Result<Term, Unsupported> {
        self.export_from(expr, Style::plain())
    }

    /// A definition's body. Unless it is a record type, it may start with names for what it repeats.
    pub(crate) fn export_body(
        &self,
        expr: Expr<'a>,
        names_all: bool,
        findings: Option<&mut Findings<'a>>,
    ) -> Result<Term, Unsupported> {
        let whole = self.at_pick(expr);
        let mut start = whole;
        while let Node::Lambda(_, rest)
        | Node::LemmaProof(_, rest)
        | Node::LetInstance(_, rest)
        | Node::Given(_, _, rest) = self.exprs.node(start)
        {
            start = rest;
        }
        match self.exprs.node(start) {
            Node::Record(Braces::Product | Braces::Telescope | Braces::Declared, _) =>
                self.export_from(whole, Style::plain()),
            _ => self.export_from(
                whole,
                Style {
                    start: Some(start),
                    names_all,
                    with_names: None,
                    findings,
                    reused: names_all.then_some(&self.reused),
                    merged: Some(&self.merged),
                },
            ),
        }
    }

    fn export_from(&self, whole: Expr<'a>, style: Style<'_, 'a>) -> Result<Term, Unsupported> {
        let start = self.function.first_point();
        let exported = export(self.exprs, &self.asked.parts, &self.chosen(), whole, style);
        exported.ok_or(Unsupported::at(
            start,
            "a function whose proof comes out with a hole or a free variable",
        ))
    }

    /// There is none if it needs the function's entry or choices.
    pub(crate) fn export_shared(&self, expr: Expr<'a>) -> Option<Term> {
        export(self.exprs, &self.asked.parts, &[], expr, Style::plain())
    }

    /// The same, where this part of it starts with names for what it repeats.
    pub(crate) fn export_shared_naming(&self, expr: Expr<'a>, part: Expr<'a>) -> Option<Term> {
        let style = Style {
            names_all: true,
            with_names: Some(part),
            ..Style::plain()
        };
        export(self.exprs, &self.asked.parts, &[], expr, style)
    }
}

/// The constructor that this definition of the logic stands for. It learns the type of the items from
/// where it is, so antt has no implicit argument to solve for.
fn list_constructor(module: &ItemPath, name: &str) -> Option<&'static str> {
    let is_models = name == "nil" && module.names().first()?.as_str() != "RattleGenerated";
    match name {
        _ if !matches!(module.names().last()?.as_str(), "Terms" | "Logic") || is_models => None,
        "cons" => Some("◌∷◌"),
        "nil" | "empty_list" => Some("[]"),
        _ => None,
    }
}

/// There is none unless it is closed and has no hole.
fn export<'p, 'a>(
    exprs: &'a Exprs,
    parts: &'p Parts<'a>,
    chosen: &'p [(Binder<'a>, Expr<'a>)],
    expr: Expr<'a>,
    style: Style<'p, 'a>,
) -> Option<Term> {
    let (x, entry) = (exprs, exprs.the("entry"));
    let mut given = vec![
        (x.common("declarations"), x.library("program_declarations")),
        (x.common("generics"), x.field(entry, "generics")),
        (
            x.common("arguments"),
            x.field(x.field(entry, "arguments"), "models")
        ),
        (
            x.common("ghosts"),
            x.lowered(x.field(x.field(x.field(entry, "arguments"), "ghost"), "1"))
        ),
    ];
    given.extend_from_slice(chosen);

    let Style {
        start,
        names_all,
        with_names,
        findings,
        reused,
        merged,
    } = style;
    let mut exporter = Exporter {
        exprs,
        parts,
        scope: InScope::new(),
        opened: exprs.common("before"),
        outer: [
            x.common("declarations"),
            x.common("generics"),
            x.common("entry"),
        ],
        always_given: given.len(),
        chosen,
        given,
        first_new: None,
        named: Vec::new(),
        last_names: ItemIndex::new(),
        start,
        is_in_named: false,
        partial: None,
        naming: None,
        names_all,
        under_regions: with_names,
        findings,
        reused,
        merged,
    };
    stack::run(&mut exporter, expr)
}

/// What waits for a part's term.
#[derive(Drop)]
enum Frame<'a> {
    /// The second part comes next.
    First(Both<'a>, Expr<'a>),
    Second(Both<'a>, Term),
    LambdaBody(Binder<'a>),
    Projected(Word<'a>),
    Opened,
    GivenBody,
    LemmaProofBody,
    FieldValue(Record<'a>, Field<'a>),
    /// With how many terms had names outside it.
    WithNames(usize),
}

/// A form with two parts.
#[derive(Clone, Copy)]
enum Both<'a> {
    Apply,
    Pair,
    Pi(Binder<'a>),
    InstancePi(Binder<'a>),
    Let(Binder<'a>),
    LetInstance(Binder<'a>),
}

impl<'a> Both<'a> {
    /// It is in scope in the second part.
    fn binder(self) -> Option<Binder<'a>> {
        match self {
            Both::Apply | Both::Pair => None,
            Both::Pi(it) | Both::InstancePi(it) | Both::Let(it) | Both::LetInstance(it) => Some(it),
        }
    }
}

#[derive(Drop)]
struct Record<'a> {
    braces: Braces,
    /// If it is a function's cases, the module that has their constructors.
    constructors: Option<ModuleRef<'a>>,
    /// The scope's length outside it.
    height: usize,
    earlier: Vec<(Binder<'a>, Term)>,
}

type Next<'a> = Step<Expr<'a>, Frame<'a>, Option<Term>>;

impl<'a> Machine<Expr<'a>> for Exporter<'_, 'a> {
    type Frame = Frame<'a>;

    type Value = Option<Term>;

    fn start(&mut self, expr: Expr<'a>) -> Next<'a> {
        Step::or_none(self.term(expr))
    }

    fn resume(&mut self, frame: Frame<'a>, part: Option<Term>) -> Next<'a> {
        match part {
            Some(part) => self.after_part(frame, part),
            None => Step::Done(None),
        }
    }
}

impl<'p, 'a> Exporter<'p, 'a> {
    fn term(&mut self, expr: Expr<'a>) -> Option<Next<'a>> {
        let x = self.exprs;
        if (self.names_all || x.has_large_terms.get())
            && let Some(next) = self.by_names(expr)
        {
            return Some(next);
        }
        if let Some(it) = self.merged.and_then(|merged| merged.replacement(expr)) {
            if self.names_all && !matches!(x.node(it), Node::Bound(_)) {
                self.under_regions = Some(it);
            }
            return Some(Step::Tail(it));
        }
        if let Some((claim, proof)) = x.as_finding(expr) {
            return Some(self.finding(claim, proof));
        }
        if let Some(shown) = x.as_needs(expr, self.reused_here()) {
            return Some(Step::Tail(shown));
        }
        if let Some((binder, lemma, rest)) = x.as_reused(expr, self.reused_here()) {
            return Some(Step::Tail(x.add(Node::Let(binder, lemma, rest))));
        }

        let (part, frame) = match x.node(expr) {
            Node::Bound(_) | Node::Project(..) if let Some(other) = self.reduced_once(expr) => {
                return Some(Step::Tail(other));
            }
            Node::Project(record, name) if let Node::Known(entry, part) = x.node(record) => {
                return Some(Step::Tail(x.project(self.known(entry, part), name)));
            }
            Node::Hole(hole) => return Some(Step::Tail(x.content(hole)?)),
            Node::Known(entry, part) => return Some(Step::Tail(self.known(entry, part))),
            Node::Apply(function, argument) => {
                self.partial = matches!(x.node(function), Node::Apply(..)).then_some(function);
                (function, Frame::First(Both::Apply, argument))
            }
            Node::Pair(first, second) => (first, Frame::First(Both::Pair, second)),
            Node::Pi(binder, domain, body) => (domain, Frame::First(Both::Pi(binder), body)),
            Node::InstancePi(binder, domain, body) => {
                (domain, Frame::First(Both::InstancePi(binder), body))
            }
            Node::Let(binder, _, body) if !self.can_bind(binder) => return Some(Step::Tail(body)),
            Node::Let(binder, value, body) => (value, Frame::First(Both::Let(binder), body)),
            Node::LetInstance(value, body) => (
                value,
                Frame::First(Both::LetInstance(x.common("instance")), body),
            ),
            Node::Lambda(binder, body) => {
                self.scope.push(binder);
                if self.names_all && (binder.name.as_str() == "regions" || is_hypothesis(binder)) {
                    self.under_regions = Some(after_lambdas(x, body));
                }
                (body, Frame::LambdaBody(binder))
            }
            Node::Project(record, name) => (record, Frame::Projected(name)),
            Node::Opened(ty) => (ty, Frame::Opened),
            Node::Given(binder, value, body) => {
                self.given.push((binder, value));
                (body, Frame::GivenBody)
            }
            Node::LemmaProof(first_new, body) => {
                self.first_new = Some(first_new);
                (body, Frame::LemmaProofBody)
            }
            Node::Record(Braces::Value, first) if let Some(whole) = self.read_twice(first) => {
                return Some(Step::Tail(self.naming(whole, first)));
            }
            Node::Record(braces, first) => return Some(self.record(braces, None, first)),
            Node::Cases(module, each) => {
                return Some(self.record(Braces::Value, Some(module), x.first_field(each)));
            }
            leaf => return Some(Step::Done(self.leaf(leaf))),
        };
        Some(Step::Call(part, frame))
    }

    /// Cites its name, or names the parts that it repeats.
    fn by_names(&mut self, expr: Expr<'a>) -> Option<Next<'a>> {
        let x = self.exprs;
        if expr.extent.may_have_a_name(self.names_all)
            && let Some(last) = self.last_names.get(key_of(expr))
            && let Some(position) = self.position_of_name(*self.named.get(last)?)
        {
            return Some(Step::Done(Some(Term::Local(position))));
        }

        if self.start == Some(expr) {
            self.start = None;
            let reach = Reach {
                generics: self.position(x.common("generics")).is_some()
                    || self.position(x.common("entry")).is_some(),
                locals: false,
            };
            return Some(self.with_names(expr, reach));
        }
        if self.naming == Some(expr) {
            self.naming = None;
            return None;
        }

        let is_under_regions = self.under_regions == Some(expr);
        if is_under_regions {
            self.under_regions = None;
        }
        if is_under_regions || x.is_all_shown(expr) {
            self.naming = Some(expr);
        } else if !self.is_in_named && expr.extent.is_large() && self.partial != Some(expr) {
            self.is_in_named = true;
        } else {
            return None;
        }
        let reach = Reach {
            generics: true,
            locals: true,
        };
        Some(self.with_names(expr, reach))
    }

    fn with_names(&mut self, expr: Expr<'a>, reach: Reach) -> Next<'a> {
        let (x, outer, mut named) = (self.exprs, self.named.len(), Marks::new());
        for it in &self.named {
            if self.position_of_name(*it).is_some() {
                named.mark(it.term, NAMED);
            }
        }

        let mut whole = expr;
        let cited = Cited {
            findings: self.findings.is_some(),
            bounds: self.reused_here(),
        };
        for term in repeated_in(x, expr, named, reach, self.names_all, cited) {
            let binder = x.fresh("_");
            whole = x.add(Node::Let(binder, term, whole));
            let earlier = self.last_names.get(key_of(term));
            self.last_names.insert(key_of(term), self.named.len());
            self.named.push(Named {
                term,
                binder,
                height: self.scope.len(),
                given_count: self.given.len(),
                earlier,
            });
        }
        Step::Call(whole, Frame::WithNames(outer))
    }

    fn reused_here(&self) -> Option<&'p Reused<'a>> {
        if self.has_other_givens() {
            None
        } else {
            self.reused
        }
    }

    fn has_other_givens(&self) -> bool {
        let given_here = self.given_here();
        given_here
            .iter()
            .any(|it| it.0.name.as_str() == OTHER_GIVENS)
    }

    fn given_here(&self) -> &[(Binder<'a>, Expr<'a>)] {
        self.given.get(self.always_given..).unwrap_or(&[])
    }

    fn forget_names(&mut self, left: usize) {
        while self.named.len() > left
            && let Some(it) = self.named.pop()
        {
            match it.earlier {
                Some(position) => self.last_names.insert(key_of(it.term), position),
                None => {
                    self.last_names.remove(key_of(it.term));
                }
            }
        }
    }

    /// The lemma's field, or else the proof. The names around it leave out what the proof repeats.
    fn finding(&mut self, claim: Expr<'a>, proof: Expr<'a>) -> Next<'a> {
        let x = self.exprs;
        let Some(findings) = self.findings.take() else {
            return Step::Tail(proof);
        };
        if let Node::Bound(found) = x.node(findings.lemma)
            && self.position(found).is_none()
        {
            self.findings = Some(findings);
            return Step::Tail(proof);
        }
        let position = findings.position(x, claim, proof);
        let field = match findings.get(position).and_then(|it| self.needs_regions(it)) {
            Some(takes_regions) => findings.cite(x, position, takes_regions),
            None => None,
        };
        self.findings = Some(findings);

        match field {
            Some(field) => Step::Tail(field),
            None => {
                self.under_regions = Some(proof);
                Step::Tail(proof)
            }
        }
    }

    /// There is none unless it means here what it does in the lemma.
    fn needs_regions(&self, finding: &Finding<'a>) -> Option<bool> {
        let [_, _, entry] = self.outer;
        if !finding.is_movable || !self.scope.is_bound_once(entry) || self.has_other_givens() {
            return None;
        }

        let (regions, mut needs_them) = (self.exprs.common("regions"), false);
        for variable in &finding.variables {
            // What the author chose may depend on any of them.
            let is_chosen = self.chosen.iter().any(|it| it.0 == *variable);
            let given_here = self.given_here();
            if given_here.iter().any(|it| is_chosen || it.0 == *variable) {
                return None;
            } else if *variable != entry && self.position(*variable).is_some() {
                if *variable != regions {
                    return None;
                }
                needs_them = true;
            }
        }
        Some(needs_them)
    }

    /// There is none outside its `let`, or where its variables mean something else.
    fn position_of_name(&self, named: Named<'a>) -> Option<usize> {
        for binder in &self.outer {
            if matches!(self.position(*binder), Some(it) if it >= named.height) {
                return None;
            }
        }
        for (binder, _) in self.given.iter().skip(named.given_count) {
            if self.outer.contains(binder) {
                return None;
            }
        }
        self.position(named.binder)
    }

    fn leaf(&self, node: Node<'a>) -> Option<Term> {
        let x = self.exprs;
        Some(match node {
            Node::Global(module, name) => match list_constructor(module.path(), name.as_str()) {
                Some(it) if self.names_all => Term::global(
                    &ItemPath::root("std").child("List"),
                    it,
                ),
                _ => Term::global(module.path(), name.as_str()),
            },
            Node::GlobalAt(module, name, levels) => Term::global_at(
                module.path(),
                name.as_str(),
                levels.as_slice().iter().map(|it| quote(*it)).collect(),
            ),
            Node::UniverseAt(level) => Term::UniverseAt(quote(level)),
            Node::LevelNumber(level) => Term::LevelNumber(quote(level)),
            Node::Number(value) => Term::Number(value),
            Node::WideNumber(value) => Term::WideNumber(value.get()),
            Node::Universe(level) => Term::Universe(level),
            Node::UniverseAboveLevel(steps) => Term::UniverseAboveLevel(steps),
            Node::UniverseOfBody => Term::UniverseOfBody,
            Node::OwnUniverse => Term::OwnUniverse,
            Node::UniverseAboveBothLevels => Term::UniverseAboveBothLevels,
            Node::Bound(binder) => Term::Local(self.position(binder)?),
            Node::Snippet(word, file, start, level) => {
                let text = x.text(word);
                let location = Location::new(file, Span::new(start, count(text.len())));
                let level = x.text(level);
                Term::Snippet(Snippet::new(&text, 0, location).naming_level(Some(&level)))
            }
            _ => return None,
        })
    }

    fn after_part(&mut self, frame: Frame<'a>, part: Term) -> Next<'a> {
        let x = self.exprs;
        Step::Done(Some(match frame {
            Frame::First(form, second) => {
                if let Some(binder) = form.binder() {
                    self.scope.push(binder);
                }
                return Step::Call(second, Frame::Second(form, part));
            }
            Frame::Second(form, first) => {
                if form.binder().is_some() {
                    self.scope.pop();
                }
                self.both(form, Box::new(first), Box::new(part))
            }
            Frame::LambdaBody(binder) => {
                self.scope.pop();
                Term::lambda(binder.name.as_str(), part)
            }
            Frame::Projected(name) => Term::project(part, name.as_str()),
            Frame::Opened => Term::Opened(Box::new(part)),
            Frame::GivenBody => {
                self.given.pop();
                part
            }
            Frame::LemmaProofBody => {
                self.first_new = None;
                part
            }
            Frame::WithNames(outer) => {
                self.forget_names(outer);
                self.is_in_named = false;
                part
            }
            Frame::FieldValue(mut record, field) => {
                if matches!(record.braces, Braces::Telescope | Braces::Declared) {
                    self.scope.push(field.binder);
                }
                record.earlier.push((field.binder, part));
                return self.fields(record, x.first_field(field.rest));
            }
        }))
    }

    fn both(&self, form: Both<'a>, first: Box<Term>, second: Box<Term>) -> Term {
        match form {
            Both::Apply => Term::Apply(first, second),
            Both::Pair => Term::Pair(first, second),
            Both::Pi(binder) => Term::Pi(self.name(binder), first, second),
            Both::InstancePi(binder) => Term::InstancePi(self.name(binder), first, second),
            Both::Let(binder) => Term::Let(self.name(binder), first, second),
            Both::LetInstance(_) => Term::LetInstance(first, second),
        }
    }

    fn record(
        &mut self,
        braces: Braces,
        constructors: Option<ModuleRef<'a>>,
        first: Option<Field<'a>>,
    ) -> Next<'a> {
        let record = Record {
            braces,
            constructors,
            height: self.scope.len(),
            earlier: Vec::new(),
        };
        self.fields(record, first)
    }

    fn fields(&mut self, mut record: Record<'a>, next: Option<Field<'a>>) -> Next<'a> {
        if let Some(field) = next {
            if let Node::Opened(_) = self.exprs.node(field.value) {
                self.opened = field.binder;
            }
            return Step::Call(field.value, Frame::FieldValue(record, field));
        }

        self.scope.truncate(record.height);
        let mut all = Fields::Empty;
        while let Some((binder, value)) = record.earlier.pop() {
            all = Fields::cons(binder.name.as_str(), value, all);
        }
        let fields = Box::new(all);
        Step::Done(Some(match record.braces {
            Braces::Value if let Some(module) = record.constructors => Term::Cases(
                self.exprs.module(module),
                fields,
            ),
            Braces::Value => Term::Record(fields),
            Braces::Product => Term::RecordType(fields),
            Braces::Telescope => Term::Telescope(fields),
            Braces::Declared => Term::Declared(fields),
        }))
    }

    /// In a proof, a value with no name that two of these fields are fields of.
    fn read_twice(&self, mut next: Option<Field<'a>>) -> Option<Expr<'a>> {
        let (x, mut seen) = (self.exprs, HashSet::new());
        self.first_new?;
        while let Some(field) = next {
            if let Node::Project(whole, _) = x.node(self.reduced(field.value))
                && !matches!(x.node(whole), Node::Bound(_))
                && !seen.insert(whole.number)
            {
                return Some(whole);
            }
            next = x.first_field(field.rest);
        }
        None
    }

    /// The record under a `let` of that value. Then antt computes it once, and not once for each field.
    fn naming(&self, whole: Expr<'a>, mut next: Option<Field<'a>>) -> Expr<'a> {
        let (x, binder, mut fields) = (self.exprs, self.exprs.fresh("whole"), Vec::new());
        while let Some(field) = next {
            let value = match x.node(self.reduced(field.value)) {
                Node::Project(it, name) if it == whole => x.project(x.bound(binder), name),
                _ => field.value,
            };
            fields.push((field.binder, value));
            next = x.first_field(field.rest);
        }
        x.add(Node::Let(binder, whole, x.record(Braces::Value, &fields)))
    }

    /// Fills in a given binder, and takes any fields of its value.
    fn reduced(&self, expr: Expr<'a>) -> Expr<'a> {
        self.reduced_once(expr).unwrap_or(expr)
    }

    /// The same, if that changes it.
    fn reduced_once(&self, expr: Expr<'a>) -> Option<Expr<'a>> {
        let (x, mut whole) = (self.exprs, expr);
        while let Node::Project(record, _) = x.node(whole) {
            whole = record;
        }
        match x.node(whole) {
            Node::Bound(binder) if self.position(binder).is_none() => {
                let given = self.given.iter().rev().find(|it| it.0 == binder);
                whole = given
                    .map(|it| it.1)
                    .or_else(|| self.parts.record_named(binder))?;
            }
            Node::Pair(..) | Node::Record(..) => {}
            _ => return None,
        }

        let (mut outer, mut names) = (expr, Stack::new());
        while let Node::Project(record, name) = x.node(outer) {
            names.push(name);
            outer = record;
        }
        while let Some(name) = names.pop() {
            whole = x.project(whole, name);
        }
        Some(whole).filter(|it| *it != expr)
    }

    /// A record can't have a `let` outside a function that gives one of its parts.
    fn can_bind(&self, binder: Binder<'a>) -> bool {
        let Some(record) = self.parts.record_named(binder) else {
            return true;
        };
        let (x, mut seen, mut pending) = (self.exprs, Marks::new(), vec![record]);
        let (mut free, mut bound) = (Vec::new(), Vec::new());
        while let Some(next) = pending.pop() {
            if seen.of(next) != 0 {
                continue;
            }
            seen.mark(next, SEEN);
            let node = x.node(next);
            bound.extend(binder_of(node));
            match node {
                Node::Bound(it) if self.position(it).is_some() => {}
                Node::Bound(it) => match self.reduced_once(next) {
                    Some(value) => pending.push(value),
                    None => free.push(it),
                },
                Node::Known(entry, part) => pending.push(self.known(entry, part)),
                Node::Hole(hole) => pending.extend(x.content(hole)),
                _ => {
                    let (first, last) = node.parts();
                    pending.extend(first);
                    pending.extend(last);
                }
            }
        }
        free.iter().all(|it| bound.contains(it))
    }

    fn name(&self, binder: Binder<'a>) -> Name {
        Name::new(binder.name.as_str())
    }

    fn position(&self, binder: Binder<'a>) -> Option<usize> {
        self.scope.position(binder)
    }

    /// In a type, an entry is a field. In a proof, a new one has no field yet, and is its witness.
    fn known(&self, entry: Entry<'a>, part: Option<Binder<'a>>) -> Expr<'a> {
        let x = self.exprs;
        if let Some(binder) = part
            && self.position(binder).is_some()
        {
            return x.bound(binder);
        }

        if let Some(binder) = part
            && x.is_left_out(binder)
            && let Some(witness) = self.parts.witness_of(x, entry, binder)
        {
            return witness;
        }

        let name = entry.binder.name;
        let whole = match self.first_new {
            _ if x.is_left_out(entry.binder) => self.parts.witness(x, entry),
            Some(first) if entry.number >= first => self.parts.witness(x, entry),
            Some(_) => x.project(x.field(x.the("known"), "0"), name),
            None if self.position(entry.binder).is_some() => x.bound(entry.binder),
            None => x.project(x.bound(self.opened), name),
        };
        match part {
            Some(binder) => x.project(whole, binder.name),
            None => whole,
        }
    }
}

fn after_lambdas<'a>(x: &'a Exprs, mut body: Expr<'a>) -> Expr<'a> {
    while let Node::Lambda(_, rest) = x.node(body) {
        body = rest;
    }
    body
}

fn quote(level: types::Level) -> antt::Level {
    statements::quote_level(&statements::Level::own(level))
}
