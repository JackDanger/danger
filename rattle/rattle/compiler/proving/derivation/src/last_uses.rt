// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where each local is mentioned for the last time. A smaller context is faster to check.

ghost { from Rattle.body.specs.Ranges use HasPoint, HasVariable, variables_of };
ghost { from Rattle.body.specs.Reading use read };
ghost { from RattleLemmas.Quantifiers use All };

use crate::mentions::{Mention, push_mentions};
use crate::operators::is_checked_operator;
use crate::set::Set;
use base::{Id, IdVec};
use body::{Home, Note, Point, Ranged, Statement, Variable};

#[derive(Clone, Copy)]
struct Entry {
    /// How many loops are around its scope.
    loop_depth: usize,
    dead_from: u32,
    is_moved: bool,
    /// No `await` from here on keeps it.
    unsaved_from: u32,
}

#[derive(Drop)]
pub(crate) struct LastUses {
    variables: IdVec<Variable, Entry>,
    /// A `prove!` may mention any variable.
    after_clauses: u32,
    deaths: Set<Point>,

    // The state of the pass that finds them
    next_point: u32,
    operator_end: u32,
    loop_ends: Vec<u32>,
}

impl LastUses {
    pub(crate) fn new(function: Ranged<'_>) -> Self
        ensures { length result.variables ≡ variables_of (read function) }
    {
        let point_count = function.on_cancel().end().index();
        let unused = Entry {
            loop_depth: 0,
            dead_from: 0,
            is_moved: false,
            unsaved_from: 0,
        };
        let mut uses = LastUses {
            variables: IdVec::from_vec(vec![unused; function.variable_count() as usize]),
            after_clauses: 0,
            deaths: Set::new(),
            next_point: 0,
            operator_end: 0,
            loop_ends: Vec::new(),
        };

        let mut mentions = Vec::new();
        for index in 0..point_count {
            uses.visit(function, Point::from_index(index), &mut mentions);
        }
        for entry in uses.variables.as_slice() {
            if !entry.is_moved {
                uses.deaths.insert(Point::from_index(entry.dead_from));
            }
        }
        uses
    }

    /// Whether a variable that still has its value was last mentioned just before this point.
    #[inline]
    pub(crate) fn has_death(&self, point: Point) -> bool {
        self.deaths.contains(point)
    }

    /// Whether an `await` may still read a local, to save it in the frame.
    pub(crate) fn may_be_saved(&self, variable: Variable, point: Point) -> bool
        requires { variable.field-0 < length self.now.variables }
    {
        point.index() < self.entry(variable).unsaved_from
    }

    pub(crate) fn is_dead(&self, variable: Variable, point: Point) -> bool
        requires { variable.field-0 < length self.now.variables }
    {
        self.entry(variable).dead_from.max(self.after_clauses) <= point.index()
    }

    #[inline]
    fn entry(&self, variable: Variable) -> Entry
        requires { variable.field-0 < length self.now.variables }
    {
        *self.variables.at(Id::new(variable.index()))
    }

    #[inline]
    fn set(&mut self, variable: Variable, entry: Entry)
        requires { variable.field-0 < length self.old.variables }
        ensures { length self.new.variables ≡ length self.old.variables }
    {
        *self.variables.at_mut(Id::new(variable.index())) = entry;
    }

    fn visit(&mut self, function: Ranged<'_>, point: Point, mentions: &mut Vec<Mention>)
        requires count { length self.old.variables ≡ variables_of (read function) }
        requires point { HasPoint (read function) point }
        ensures { length self.new.variables ≡ length self.old.variables }
    {
        while matches!(self.loop_ends.last(), Some(end) if *end <= point.index()) {
            self.loop_ends.pop();
        }
        if is_checked_operator(function, point) {
            self.operator_end = function.end_of(point).index();
        }
        self.next_point = self.operator_end.max(point.index() + 1);

        match *function.statement(point) {
            Statement::Scope(variables, _) => {
                self.declare(function.variables(variables));
            }
            Statement::Loop(body) => self.loop_ends.push(body.end().index()),
            Statement::Note(Note::Prove(_)) => self.after_clauses = self.past_loops(0),
            Statement::Await(it, on_cancel) => {
                self.save(function, function.variables(it.kept));
                self.next_point = on_cancel.end().index();
            }
            _ => {}
        }

        mentions.clear();
        push_mentions(function, point, mentions);
        self.mention_all(mentions.as_slice());
    }

    fn declare(&mut self, variables: &[Variable])
        requires { All (λ it. it.field-0 < length self.old.variables) variables.now }
        ensures { length self.new.variables ≡ length self.old.variables }
    {
        for variable in variables {
            let entry = Entry {
                loop_depth: self.loop_ends.len(),
                ..self.entry(*variable)
            };
            self.set(*variable, entry);
        }
    }

    fn mention_all(&mut self, mentions: &[Mention])
        requires { All (λ it. it.variable.field-0 < length self.old.variables) mentions.now }
        ensures { length self.new.variables ≡ length self.old.variables }
    {
        for mention in mentions {
            self.mention(mention.variable, mention.is_moved);
        }
    }

    fn save(&mut self, function: Ranged<'_>, kept: &[Variable])
        requires count { length self.old.variables ≡ variables_of (read function) }
        requires kept { All (HasVariable (read function)) kept.now }
        ensures { length self.new.variables ≡ length self.old.variables }
    {
        for variable in kept {
            if function.declaration(*variable).home == Home::InLocal {
                let entry = self.entry(*variable);
                let unsaved_from = self.past_loops(entry.loop_depth);
                self.set(
                    *variable,
                    Entry {
                        unsaved_from,
                        ..entry
                    },
                );
            }
        }
    }

    #[inline]
    fn mention(&mut self, variable: Variable, is_moved: bool)
        requires { variable.field-0 < length self.old.variables }
        ensures { length self.new.variables ≡ length self.old.variables }
    {
        let entry = self.entry(variable);
        let dead_from = entry.dead_from.max(self.past_loops(entry.loop_depth));
        self.set(
            variable,
            Entry {
                dead_from,
                is_moved,
                ..entry
            },
        );
    }

    /// The first point that can't come back here, except by one of the outermost `depth` loops.
    #[inline]
    fn past_loops(&self, depth: usize) -> u32 {
        if depth < self.loop_ends.len() {
            self.loop_ends[depth]
        } else {
            self.next_point
        }
    }
}
