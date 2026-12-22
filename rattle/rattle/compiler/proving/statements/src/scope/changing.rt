// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copies a value, with other lifetimes in it.

use super::by_lifetimes::replaced;
use super::{Arguments, Form, Node, Region, Scope, Value};
use stack::{Machine, Step, run};
use types::{Access, TraitRef};

#[derive(Clone, Copy)]
enum Change<'v> {
    /// The value is under `inner` binders.
    Replace {
        old: &'v [Region],
        new: &'v [Region],
        inner: u32,
    },
    /// Outside those `inner` binders, it goes from being under `from` more to being under `to`.
    Move { from: u32, to: u32, inner: u32 },
    ToStatic,
}

impl Change<'_> {
    fn apply(self, regions: &[Region]) -> Vec<Region> {
        match self {
            Change::Replace { old, new, inner } => replaced(regions, old, new, inner),
            Change::Move { from, to, inner } => {
                moved_regions(
                    regions,
                    from.saturating_add(inner),
                    to.saturating_add(inner),
                )
            }
            Change::ToStatic => free_ones_at_static(regions),
        }
    }
}

#[derive(Clone, Copy)]
struct Task<'v, 'a>(&'v Value<'a>, Change<'v>);

/// A value whose arguments are being changed.
#[derive(Clone, Copy)]
struct Entered<'v, 'a> {
    value: &'v Value<'a>,
    inside: Change<'v>,
    /// `Scope::count` on the way in. If it is the same on the way out, nothing inside was copied.
    first: usize,
}

/// Each is named after the argument that it waits for.
#[derive(Drop)]
enum Frame<'v, 'a> {
    First(Entered<'v, 'a>, Holder<'v, 'a>),
    /// With the new element.
    Length(Entered<'v, 'a>, Value<'a>),
    /// With the new form, and the new others so far.
    Other(Entered<'v, 'a>, Form<'a>, Vec<Value<'a>>),
}

/// A form, without its first argument.
#[derive(Clone, Copy)]
enum Holder<'v, 'a> {
    BuiltIn(TraitRef<'a>),
    Reference(Access),
    Array(&'v Value<'a>),
    Tuple,
    Function { binds: u32, is_unsafe: bool },
    Binding(u32),
}

type Next<'v, 'a> = Step<Task<'v, 'a>, Frame<'v, 'a>, Value<'a>>;

impl<'v, 'a> Machine<Task<'v, 'a>> for Scope<'a> {
    type Frame = Frame<'v, 'a>;

    type Value = Value<'a>;

    fn start(&mut self, task: Task<'v, 'a>) -> Next<'v, 'a> {
        self.start_changing(task.0, task.1)
    }

    fn resume(&mut self, frame: Frame<'v, 'a>, changed: Value<'a>) -> Next<'v, 'a> {
        match frame {
            Frame::First(it, holder) => self.after_first_changed(it, holder, changed),
            Frame::Length(it, element) => self.change_next(
                it,
                Form::Array(element, changed),
                Vec::new(),
            ),
            Frame::Other(it, form, mut others) => {
                others.push(changed);
                self.change_next(it, form, others)
            }
        }
    }
}

impl<'a> Scope<'a> {
    /// A value that has none of `old` is returned as it is. It is under `inner` binders.
    pub(crate) fn substitute(
        &mut self,
        value: &Value<'a>,
        old: &[Region],
        new: &[Region],
        inner: u32,
    ) -> Value<'a> {
        run(self, Task(value, Change::Replace { old, new, inner }))
    }

    /// A value that is under `from` binders, as it reads under `to`.
    pub(super) fn moved(&mut self, value: &Value<'a>, from: u32, to: u32) -> Value<'a> {
        if from == to {
            return value.clone();
        }
        run(self, Task(value, Change::Move { from, to, inner: 0 }))
    }

    pub(crate) fn at_static(&mut self, ty: &Value<'a>) -> Value<'a> {
        run(self, Task(ty, Change::ToStatic))
    }

    fn start_changing<'v>(&mut self, value: &'v Value<'a>, change: Change<'v>) -> Next<'v, 'a> {
        let inside = match change {
            Change::Replace { old, new, inner } => Change::Replace {
                old,
                new,
                inner: value.binders_inside(inner),
            },
            Change::Move { from, to, inner } => Change::Move {
                from,
                to,
                inner: value.binders_inside(inner),
            },
            Change::ToStatic if value.has_lifetime() => change,
            Change::ToStatic => return Step::Done(value.clone()),
        };
        let it = Entered {
            value,
            inside,
            first: self.count,
        };

        let (first, holder) = match value.form() {
            Form::BuiltIn(of, subject) => (subject, Holder::BuiltIn(*of)),
            Form::Reference(access, target) => (target, Holder::Reference(*access)),
            Form::Array(element, length) => (element, Holder::Array(length)),
            Form::Tuple(first) => (first, Holder::Tuple),
            Form::Function {
                binds,
                is_unsafe,
                output,
            } => (
                output,
                Holder::Function {
                    binds: *binds,
                    is_unsafe: *is_unsafe,
                },
            ),
            Form::Binding(index, given) => (given, Holder::Binding(*index)),
            Form::Variable(_) | Form::Assumed(_) | Form::Impl(_) | Form::Other(_) => {
                return self.change_next(it, value.form().clone(), Vec::new());
            }
        };
        Step::Call(Task(first, inside), Frame::First(it, holder))
    }

    fn after_first_changed<'v>(
        &mut self,
        it: Entered<'v, 'a>,
        holder: Holder<'v, 'a>,
        first: Value<'a>,
    ) -> Next<'v, 'a> {
        let form = match holder {
            Holder::BuiltIn(of) => Form::BuiltIn(of, first),
            Holder::Reference(access) => Form::Reference(access, first),
            Holder::Array(length) => {
                return Step::Call(Task(length, it.inside), Frame::Length(it, first));
            }
            Holder::Tuple => Form::Tuple(first),
            Holder::Function { binds, is_unsafe } => Form::Function {
                binds,
                is_unsafe,
                output: first,
            },
            Holder::Binding(index) => Form::Binding(index, first),
        };
        self.change_next(it, form, Vec::new())
    }

    fn change_next<'v>(
        &mut self,
        it: Entered<'v, 'a>,
        form: Form<'a>,
        others: Vec<Value<'a>>,
    ) -> Next<'v, 'a> {
        match it.value.others().get(others.len()) {
            Some(next) => Step::Call(Task(next, it.inside), Frame::Other(it, form, others)),
            None => Step::Done(self.changed(it, form, others)),
        }
    }

    fn changed(
        &mut self,
        it: Entered<'_, 'a>,
        form: Form<'a>,
        others: Vec<Value<'a>>,
    ) -> Value<'a> {
        let value = it.value;
        let (regions, given) = (
            it.inside.apply(value.regions()),
            it.inside.apply(&value.given()),
        );
        if matches!(it.inside, Change::ToStatic) {
            let arguments = Arguments {
                values: others,
                regions,
                levels: value.levels().to_vec(),
            };
            if let Form::Assumed(_) = form {
                return self.add_copy(value, form, arguments, given);
            }
            return self.add_node(form, arguments, &[]);
        }

        if self.count == it.first
            && regions.as_slice() == value.regions()
            && given == value.given()
        {
            return value.clone();
        }

        let arguments = Arguments {
            values: others,
            regions,
            levels: value.levels().to_vec(),
        };
        self.add_copy(value, form, arguments, given)
    }

    /// The same value at other lifetimes, which has its slots and its parts.
    fn add_copy(
        &mut self,
        value: &Value<'a>,
        form: Form<'a>,
        arguments: Arguments<'a>,
        given: Vec<Region>,
    ) -> Value<'a> {
        let Arguments {
            values,
            regions,
            levels,
        } = arguments;
        let copy = Value::new(Node {
            number: self.next_number(),
            form,
            others: values,
            regions,
            levels,
            given,
            general: Some(value.general()),
            is_fitted: false,
        });
        for part in self.parts_of(value).to_vec() {
            self.add_part(&copy, part);
        }
        copy
    }
}

/// A lifetime that one of the `from` binders binds stays as it is.
pub(super) fn moved_regions(regions: &[Region], from: u32, to: u32) -> Vec<Region> {
    let mut all = Vec::new();
    for region in regions {
        all.push(match *region {
            Region::Bound { depth, index } if depth >= from => Region::Bound {
                depth: (depth - from).saturating_add(to),
                index,
            },
            other => other,
        });
    }
    all
}

fn free_ones_at_static(regions: &[Region]) -> Vec<Region> {
    let mut all = Vec::new();
    for region in regions {
        all.push(if let Region::Bound { .. } = *region {
            *region
        } else {
            Region::Static
        });
    }
    all
}
