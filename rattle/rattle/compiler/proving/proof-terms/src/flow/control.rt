// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Scopes, blocks, exits and the arms of a branch.

use crate::Unsupported;
use crate::builder::{Binding, Builder, Holes, State};
use crate::certificate::cuts::Label;
use crate::certificate::known::Record;
use crate::flow::loops::Loop;
use crate::handles::steps::Step;
use crate::handles::{Home, Variable};
use crate::ownership::values::{Typed, Value};
use crate::terms::expr::{Expr, Hole, count};
use crate::terms::refusals::Flaw;
use std::sync::Arc;

/// A statement with bodies, after which the ways through them join.
pub(crate) struct Fork<'a> {
    pub(crate) label: Label,
    pub(crate) start: State<'a>,
    /// What is known at the start. Each way's record is or opens it.
    pub(crate) record: Arc<Record<'a>>,
    pub(crate) ends: Vec<State<'a>>,
    /// The steps after the join, and their lemma.
    pub(crate) steps: Hole,
    pub(crate) lemma: Hole,
}

/// It isn't derived, so that a proof sees one call and not each field's drop.
impl<'a> Drop for Fork<'a> {
    fn drop(&mut self);
}

/// Where an `exit` can go.
#[derive(Clone, Drop)]
pub(crate) enum Target<'a> {
    /// With the state at its start.
    Block(Label, Arc<State<'a>>),
    Loop(Arc<Loop<'a>>),
}

/// What a scope's end needs.
#[derive(Drop)]
pub(crate) struct Scope<'a> {
    variables: Vec<Variable<'a>>,
    end: body::Point,
    /// How many `dyn`s are open around it.
    depth: usize,
    storages: Vec<Fork<'a>>,
    /// How many variables were in scope before it.
    outer: usize,
}

impl<'a> Builder<'a> {
    // Arms

    /// The statement's step is `name` applied to `arguments`, then its label and the steps after it.
    pub(crate) fn fork(&mut self, name: &str, arguments: &[Expr<'a>], arms: &[Holes]) -> Fork<'a>
        requires { 0 < length arms.now }
    {
        self.name_retested();
        let (x, rest, label) = (self.exprs, self.state.rest, self.new_label());
        let record = self.record_now();
        let fork = Fork {
            label,
            record,
            start: self.state.copy(),
            ends: Vec::new(),
            steps: x.hole(),
            lemma: x.hole(),
        };

        let (last, earlier) = arms.split_last().unwrap();
        let proofs: Vec<Expr<'a>> = earlier.iter().map(|arm| x.at(arm.proof)).collect();
        let lemmas: Vec<Expr<'a>> = arms.iter().map(|arm| x.at(arm.lemmas)).collect();
        x.fill(
            rest.steps,
            x.apply(
                x.call(name, arguments),
                &[x.number(label.number), x.at(fork.steps)],
            ),
        );
        x.fill(rest.lemmas, x.nested(&lemmas, x.at(fork.lemma)));
        self.conclude(x.nested(&proofs, x.at(last.proof)));
        fork
    }

    pub(crate) fn begin_arm(&mut self, fork: &Fork<'a>, arm: Holes) {
        self.resume(fork.start.copy());
        self.state.rest = arm;
    }

    pub(crate) fn end_arm(&mut self, fork: &mut Fork<'a>) {
        if self.walk.is_reachable {
            let end = self.leave_for(fork.label, &fork.start, None);
            fork.ends.push(end);
        }
    }

    /// Gives this way into a join. With a depth, it ends in an `exit`.
    fn leave_for(&mut self, label: Label, start: &State<'a>, depth: Option<u32>) -> State<'a> {
        self.state.before_jump = std::mem::replace(&mut self.state.rest.steps, self.exprs.hole());
        self.jump("to_join", label.number, start.measures.len(), depth);
        self.walk.is_reachable = false;
        self.state.copy()
    }

    /// Ends the steps, and leaves all but the first `loop_count` loops.
    pub(crate) fn jump(&mut self, kind: &str, label: u32, loop_count: usize, depth: Option<u32>) {
        let x = self.exprs;
        let left = match self.state.measures.len().checked_sub(loop_count) {
            Some(left) => x.number(count(left)),
            None => self.no_term(Flaw::NoTarget),
        };
        let jump = x.call(kind, &[x.number(label), left]);
        self.note_label(label);
        self.state.measures.truncate(loop_count);
        match depth {
            Some(it) => self.last_step("exit", &[x.number(it), jump]),
            None => self.last_step("close", &[jump]),
        }
    }

    /// Takes the steps that end a body. A scope's body and the function's have none.
    pub(crate) fn close_body(&mut self) -> Result<(), Unsupported> {
        self.ghost_steps(None)?;
        self.take_mark(false)
    }

    // Scopes

    pub(crate) fn begin_scope(&mut self, variables: Vec<Variable<'a>>) -> Scope<'a> {
        let (end, mut storages) = (self.function.end_of(self.walk.point), Vec::new());
        let outer = self.walk.in_scope.len();
        for variable in &variables {
            self.walk.in_scope.push(*variable);
            match self.function.declaration(*variable).home {
                Home::InLocal => {}
                Home::OnStack => storages.push(self.begin_storage(*variable)),
                Home::InFrame(resident) => self.reside(*variable, resident),
            }
        }
        self.walk.to_vacate.extend(variables.iter().rev().copied());
        self.clear_flags(&variables);
        Scope {
            variables,
            end,
            depth: self.openings.depth(),
            storages,
            outer,
        }
    }

    pub(crate) fn end_scope(&mut self, scope: Scope<'a>) -> Result<(), Unsupported> {
        let Scope {
            variables,
            end,
            depth,
            mut storages,
            outer,
        } = scope;
        if self.walk.is_reachable {
            self.ghost_steps(Some(end))?;
            for variable in &variables {
                if !self.is_in_local(*variable) {
                    self.check_not_repinned(self.function.places().of(*variable))?;
                }
                if !self.walk.past_scope.contains(variable) {
                    self.discard(*variable);
                }
            }
            self.vacate(&variables);
        }
        self.walk.in_scope.truncate(outer);
        self.walk.to_vacate.truncate(outer);
        while let Some(mut fork) = storages.pop() {
            self.end_openings(depth)?;
            self.end_arm(&mut fork);
            self.join(fork, "scope")?;
        }

        // No join ends the scope of a variable that is in a future's frame.
        self.forget_inner_flags();
        Ok(())
    }

    fn begin_storage(&mut self, variable: Variable<'a>) -> Fork<'a> {
        let (x, ty, inside) = (
            self.exprs,
            self.variable_type(variable, &[]),
            Holes::new(self.exprs),
        );
        let kind = self.kind(&ty);
        let fork = self.fork(
            "scope",
            &[self.local(variable), kind, x.at(inside.steps)],
            &[inside],
        );
        self.begin_arm(&fork, inside);

        let value = Value {
            model: x.library("nil"),
            typed: Typed::fixed(self.decode(&ty, x.library("nil"))),
        };
        self.state.variables.push(Binding {
            variable,
            ty,
            value,
            has_value: false,
        });
        self.note_moved(self.function.places().of(variable));
        fork
    }

    // Blocks

    pub(crate) fn begin_block(&mut self) -> Fork<'a> {
        let inside = Holes::new(self.exprs);
        let fork = self.fork("block", &[self.exprs.at(inside.steps)], &[inside]);
        self.begin_arm(&fork, inside);
        self.walk
            .targets
            .push(Target::Block(fork.label, Arc::new(fork.start.copy())));
        fork
    }

    pub(crate) fn end_block(
        &mut self,
        mut fork: Fork<'a>,
        step: &Step<'a>,
    ) -> Result<(), Unsupported> {
        self.walk.targets.pop();
        for (label, end) in std::mem::take(&mut self.walk.exits) {
            if label == fork.label.number {
                fork.ends.push(end);
            } else {
                self.walk.exits.push((label, end));
            }
        }
        self.end_arm(&mut fork);
        self.join(fork, step.name().unwrap_or("block"))?;
        Ok(())
    }

    pub(crate) fn exit(&mut self, depth: u32) -> Result<(), Unsupported> {
        let left = self.walk.targets.iter().rev().nth(depth as usize);
        let target = self.found(left, Flaw::NoTarget)?.clone();
        match &target {
            Target::Block(label, start) => {
                self.check_none_left_repinned(Some(&**start))?;
                self.vacate_since(Some(&**start));
                let end = self.leave_for(*label, start, Some(depth));
                self.walk.exits.push((label.number, end));
            }
            Target::Loop(it) => {
                self.check_none_left_repinned(Some(&it.head))?;
                self.vacate_since(Some(&it.head));
                self.go_again(it, Some(depth))?;
            }
        }
        Ok(())
    }
}
