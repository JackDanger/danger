// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads the terms that `statements` writes.

use crate::builder::Builder;
use crate::terms::expr::{Binder, Braces, Expr, Exprs, Field, Node, sum};
use antt::{Fields, Term};
use stack::{Machine, Step};
use types::Level;

#[derive(Drop)]
pub(crate) struct Importer<'t, 'a> {
    exprs: &'a Exprs,
    has_outer_ghosts: bool,
    variables: &'t [Expr<'a>],
    /// How many binders are around, without those of picked arguments, which go by name.
    depth: usize,
    /// All the variables that the term binds around here. They follow `variables`.
    opened: Vec<Binder<'a>>,
    /// The shared parts around here, the innermost last.
    shared: Vec<(&'t str, Expr<'a>)>,
    /// Whether it has met a form that it can't read.
    is_lost: bool,
}

#[derive(Clone, Copy)]
pub(crate) enum Part<'t> {
    Term(&'t Term),
    Record(&'t Fields),
    Telescope(&'t Fields),
}

/// What waits for a part.
#[derive(Clone, Copy)]
pub(crate) enum Frame<'t, 'a> {
    /// The second part comes next.
    First(Both<'a>, Part<'t>),
    Second(Both<'a>, Expr<'a>),
    /// With the depth outside.
    LambdaBody(Binder<'a>, usize),
    Projected(&'t str),
    /// With its name, and the term that uses it.
    Shared(&'t str, &'t Term),
    Sharing,
}

/// A form with two parts.
#[derive(Clone, Copy)]
pub(crate) enum Both<'a> {
    Apply,
    Pair,
    /// A field's value, and the record of the later fields.
    Field(Binder<'a>),
    /// These bind a variable in their second part.
    Let(Binder<'a>),
    FieldType(Binder<'a>),
}

fn read_levels(levels: &[antt::Level]) -> Option<Vec<Level>> {
    let mut all = Vec::new();
    for level in levels {
        all.push(read_level(level)?);
    }
    Some(all)
}

fn read_level(level: &antt::Level) -> Option<Level> {
    if level.is_blank() {
        return Some(Level::inferred(0));
    }
    let mut read = Level::number(level.constant())?;
    if let Some(steps) = level.above_logic() {
        read = read.max(Level::LOGIC.plus(steps)?);
    }
    for &(index, steps) in level.above_further() {
        read = read.max(Level::declared(index)?.plus(steps)?);
    }
    Some(read)
}

impl<'a> Builder<'a> {
    pub(crate) fn import(&self, term: &Term, variables: &[Expr<'a>]) -> Expr<'a> {
        let mut importer = Importer {
            exprs: self.exprs,
            has_outer_ghosts: self.has_outer_ghosts(),
            variables,
            depth: 0,
            opened: Vec::new(),
            shared: Vec::new(),
            is_lost: false,
        };
        let read = stack::run(&mut importer, Part::Term(term));
        if importer.is_lost {
            self.refuse("a statement of a form that a proof can't cite");
        }
        read
    }
}

impl<'t, 'a> Machine<Part<'t>> for Importer<'t, 'a> {
    type Frame = Frame<'t, 'a>;

    type Value = Expr<'a>;

    fn start(&mut self, part: Part<'t>) -> Step<Part<'t>, Frame<'t, 'a>, Expr<'a>> {
        let x = self.exprs;
        match part {
            Part::Term(term) => self.term(term),
            Part::Record(Fields::Empty) => Step::Done(x.unit()),
            Part::Record(Fields::Field(name, value, rest)) => Step::Call(
                Part::Term(value),
                Frame::First(Both::Field(x.common(name.as_str())), Part::Record(rest)),
            ),
            Part::Telescope(Fields::Empty) => Step::Done(x.record(Braces::Telescope, &[])),
            Part::Telescope(Fields::Field(name, ty, rest)) => {
                let field = Both::FieldType(x.common(name.as_str()));
                Step::Call(Part::Term(ty), Frame::First(field, Part::Telescope(rest)))
            }
        }
    }

    fn resume(
        &mut self,
        frame: Frame<'t, 'a>,
        part: Expr<'a>,
    ) -> Step<Part<'t>, Frame<'t, 'a>, Expr<'a>> {
        let x = self.exprs;
        Step::Done(match frame {
            Frame::First(form, second) => {
                if let Both::Let(binder) | Both::FieldType(binder) = form {
                    self.opened.push(binder);
                    self.depth = sum(self.depth, 1);
                }
                return Step::Call(second, Frame::Second(form, part));
            }
            Frame::Second(Both::Let(binder), value) => {
                self.close();
                x.add(Node::Let(binder, value, part))
            }
            Frame::Second(Both::FieldType(binder), value) => {
                self.close();
                let rest = part;
                let field = Field {
                    binder,
                    value,
                    rest,
                };
                x.add(Node::Record(Braces::Telescope, Some(field)))
            }
            Frame::Second(Both::Apply, function) => x.apply(function, &[part]),
            Frame::Second(Both::Pair, first) => x.pair(first, part),
            Frame::Second(Both::Field(binder), value) => x.add(Node::Record(
                Braces::Value,
                Some(Field {
                    binder,
                    value,
                    rest: part,
                }),
            )),
            Frame::LambdaBody(binder, outer) => {
                self.depth = outer;
                self.opened.pop();
                x.lambda(binder, part)
            }
            Frame::Projected(name) => x.field(part, name),
            Frame::Shared(name, body) => {
                self.shared.push((name, part));
                return Step::Call(Part::Term(body), Frame::Sharing);
            }
            Frame::Sharing => {
                self.shared.pop();
                part
            }
        })
    }
}

impl<'t, 'a> Importer<'t, 'a> {
    /// There is none for a field, which has its own name.
    fn innermost(&self, index: usize) -> Option<Binder<'a>> {
        let number = self.depth.checked_sub(index)?;
        let binder = self.exprs.common(&format!("bound-{number}"));
        self.opened.contains(&binder).then_some(binder)
    }

    fn shared_part(&self, name: &str) -> Option<Expr<'a>> {
        let found = self.shared.iter().rev().find(|it| it.0 == name)?;
        Some(found.1)
    }

    fn close(&mut self) {
        self.opened.pop();
        self.depth = self.depth.saturating_sub(1);
    }

    fn term(&mut self, term: &'t Term) -> Step<Part<'t>, Frame<'t, 'a>, Expr<'a>> {
        let (x, depth) = (self.exprs, self.depth);
        let (part, frame) = match term {
            Term::Lambda(name, body) if name.as_str().starts_with("this-picked") => {
                self.opened.push(x.common(name.as_str()));
                (body, Frame::LambdaBody(x.common(name.as_str()), depth))
            }
            Term::Lambda(_, body) => {
                self.depth = sum(depth, 1);
                let binder = x.common(&format!("bound-{}", self.depth));
                self.opened.push(binder);
                (body, Frame::LambdaBody(binder, depth))
            }
            Term::Let(name, value, body) if name.as_str().starts_with(statements::SHARED) => {
                (value, Frame::Shared(name.as_str(), body))
            }
            Term::Let(_, value, body) => {
                let binder = x.common(&format!("bound-{}", sum(depth, 1)));
                (value, Frame::First(Both::Let(binder), Part::Term(body)))
            }
            Term::Telescope(fields) => return Step::Tail(Part::Telescope(fields)),
            Term::Apply(function, argument) => {
                (function, Frame::First(Both::Apply, Part::Term(argument)))
            }
            // So a closure's goals needn't take its generics just for these.
            Term::Project(_, name) if name.as_str() == "outer-ghosts" && !self.has_outer_ghosts => {
                return Step::Done(x.unit());
            }
            Term::Project(record, name) => (record, Frame::Projected(name.as_str())),
            Term::Pair(first, second) => (first, Frame::First(Both::Pair, Part::Term(second))),
            Term::Record(fields) => return Step::Tail(Part::Record(fields)),
            _ => return Step::Done(self.leaf(term)),
        };
        Step::Call(Part::Term(part), frame)
    }

    fn leaf(&mut self, term: &Term) -> Expr<'a> {
        let x = self.exprs;
        match term {
            Term::Global(module, name) => x.global(module, name.as_str()),
            Term::GlobalAt(module, name, levels) if let Some(levels) = read_levels(levels) =>
                x.global_at(module, name.as_str(), &levels),
            Term::UniverseAt(level) if let Some(level) = read_level(level) => x.add(
                Node::UniverseAt(level),
            ),
            Term::LevelNumber(level) if let Some(level) = read_level(level) => x.add(
                Node::LevelNumber(level),
            ),
            Term::Local(level) if let Some(it) = self.variables.get(*level) => *it,
            Term::Local(level)
                if let Some(it) = self.opened.get(level.saturating_sub(self.variables.len())) =>
                x.bound(*it),
            Term::Innermost(index) if let Some(it) = self.innermost(*index) => x.bound(it),
            Term::Variable(name) if let Some(it) = self.shared_part(name.as_str()) => it,
            Term::Variable(name) => x.the(name.as_str()),
            Term::Number(value) => x.add(Node::Number(*value)),
            Term::WideNumber(value) => x.add(Node::WideNumber(types::WideBits::new(*value))),
            _ => {
                self.is_lost = true;
                x.at(x.hole())
            }
        }
    }
}
