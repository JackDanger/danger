// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The type that an `async fn` hides.

use super::{Items, reads_poll};
use crate::builder::{Builder, Holes};
use crate::handles::Coroutine;
use crate::ownership::values::{Typed, listed_at};
use crate::terms::expr::{Braces, Expr, count};
use crate::{Role, Unsupported};
use statements::{Selection, Slot, Sort};
use types::Scalar;

impl<'a> Builder<'a> {
    /// The arguments' type, how they decode, and the function's clauses on them.
    fn future_arguments(&mut self) -> (Expr<'a>, Expr<'a>, Expr<'a>) {
        let (x, mut fields, mut decoded, mut values) = (
            self.exprs,
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        for variable in self.function.parameters() {
            let (ty, name) = (
                self.variable_type(variable, &[]),
                format!("argument-{}", variable.index()),
            );
            fields.push((x.common(&name), self.value_type(&ty)));
            decoded.push((
                x.common(&name),
                self.decode(&ty, listed_at(x, x.the("arguments"), variable.index())),
            ));
            values.push(Typed::fixed(x.field(x.the("values"), &name)));
        }

        let decode = x.function(&["arguments"], x.record(Braces::Value, &decoded));
        (
            x.record(Braces::Product, &fields),
            decode,
            x.function(&["values"], self.async_clauses(&values).term),
        )
    }

    /// Declares its `AsyncFunction`, and gives the laws of its types.
    pub(super) fn declare_function(
        &mut self,
        coroutine: Coroutine<'a>,
        items: &Items<'a>,
        start: Holes,
        unstarted: Option<Holes>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, poll, output) = (
            self.exprs,
            self.plain_type(coroutine.poll()),
            self.plain_type(self.function.result()),
        );
        self.note_opened(&poll);
        let (unit, parameters, frame) = (
            self.scalar_type(Scalar::Unit),
            self.parameter_kinds(),
            self.frame_info(coroutine),
        );
        let (tables, types, type_laws) = self.declare_tables(&poll, frame)?;

        let drop_callees: Vec<Expr<'a>> = self
            .polling
            .other_callees
            .iter()
            .map(|row| row.info)
            .collect();
        let derivation = x.value(&[
            ("tables", tables),
            ("drop_callees", x.list(&drop_callees)),
            ("unit_type", x.number(self.type_number(&unit))),
            ("parameters", parameters),
            (
                "on_cancel",
                if let Some(rest) = unstarted {
                    x.at(rest.steps)
                } else {
                    x.library("unreachable")
                },
            ),
            ("steps", x.at(start.steps)),
            ("sending", self.choose_sent_types(items)?),
        ]);

        let (mut lifetimes, mut names) = (Vec::new(), Vec::new());
        for Slot { name, sort, .. } in self.own_slots() {
            let generic = x.field(x.the("generics"), name);
            match *sort {
                Sort::Lifetime => lifetimes.push(generic),
                Sort::Type => names.push(x.field(generic, "name")),
                _ => {}
            }
        }
        for slot in self.terms().scope.slots() {
            if slot.sort == Sort::HiddenLifetime {
                lifetimes.push(x.field(x.the("generics"), &slot.name));
            }
        }

        if reads_poll(self.written_function().summary(), "requires") {
            self.doubt = Some(
                "an `async fn` whose `requires` reads more of `this-call` than `ends`",
            );
        }
        let (mut terms, (arguments, decode, clauses)) = (self.terms(), self.future_arguments());
        let generic_args = self.stated(terms.generic_args(&terms.scope.own()))?;
        let id = self.import(&quote::quote_id(items.ty.id()), &[]);
        let function = x.value(&[
            (
                "id",
                self.import(&statements::instance_id(items.ty.item()), &[]),
            ),
            (
                "derivation",
                self.declare(
                    "derivation",
                    Role::Abbreviation,
                    x.library("AsyncDerivation"),
                    derivation,
                ),
            ),
            (
                "frame",
                x.call(
                    "frame_type",
                    &[id, self.import(&generic_args, &self.first_variables())],
                ),
            ),
            ("parameters", x.list(&names)),
            ("types", types),
            ("lifetimes", x.list(&lifetimes)),
            ("Arguments", arguments),
            ("Output", self.value_type(&output)),
            ("arguments", x.function(&["ends"], decode)),
            (
                "output",
                x.function(&["ends", "model"], self.decode(&output, x.the("model"))),
            ),
            ("clauses", clauses),
            (
                "Requires",
                x.function(&["ends", "arguments"], self.required()),
            ),
            ("cuts", x.function(&["arguments"], self.cut_table())),
            ("generics", self.future_naming()),
        ]);
        self.declare_carried(items, "function", x.library("AsyncFunction"), function);
        Ok(type_laws)
    }

    fn required(&self) -> Expr<'a> {
        let (x, own) = (self.exprs, self.itself());
        let mut clause = x.apply(
            self.cite_at(self.written_function(), "requires", &own.arguments),
            &[x.unit(), self.state.this_call.decoded],
        );
        for it in &self.state.parameters {
            clause = x.apply(clause, &[it.original.decoded]);
        }
        clause
    }

    /// Declares the record that the type's statement leaves open.
    pub(super) fn declare_hidden(&mut self, items: &Items<'a>) {
        let x = self.exprs;
        let hidden = match self.completed_outline(items) {
            Some(hidden) => hidden,
            None => {
                let carried = x.call("hidden_arguments", &[self.cite_carried("function")]);
                let definition = x.call("hidden_definition", &[self.cite("derivation")]);
                let earns = self.earns(
                    items.ty,
                    "future_earns",
                    &[self.cite("derivation"), x.refl()],
                );
                self.hidden_record(items, carried, definition, earns)
            }
        };
        let ty = self.import(&statements::hidden_record(items.ty), &[]);
        self.declare("hidden", Role::Abbreviation, ty, hidden);
    }

    /// That record, from what the type's name carries and from its definition.
    pub(super) fn hidden_record(
        &mut self,
        items: &Items<'a>,
        carried: Expr<'a>,
        definition: Expr<'a>,
        earns: Option<(&'static str, Expr<'a>)>,
    ) -> Expr<'a> {
        let (x, output, (arguments, _, clauses)) = (
            self.exprs,
            self.plain_type(self.function.result()),
            self.future_arguments(),
        );
        let about = [arguments, self.value_type(&output), clauses];
        let drop = x.call("future_drop", &about);

        // Unless it is late, a poll keeps the same guarantees as a drop.
        let (of_poll, old) = (["call", "self", "context"], x.field(x.the("self"), "old"));
        let ends = x.apply(x.field(drop, "drop-total_if"), &[x.the("call"), old]);
        let allowed = x.apply(x.field(drop, "drop-allows"), &[x.the("call"), old]);
        let future = x.value(&[
            (
                "reaches",
                x.apply(
                    x.call("future_reaches", &about),
                    &[self.logic_name("output_of")],
                ),
            ),
            ("finished", x.constantly(x.library("Truth"))),
            ("suspends", x.constantly(x.library("false"))),
            ("poll-total_if", x.function(&of_poll, ends)),
            (
                "poll-allows",
                x.function(&of_poll, self.poll_allows(old, allowed)),
            ),
            (
                "finish-total_if",
                x.constantly(x.constantly(x.library("Truth"))),
            ),
            (
                "finish-allows",
                x.constantly(x.constantly(x.call("panics_only_if", &[x.library("Never")]))),
            ),
            ("is-large", self.logic_name("large")),
        ]);

        let reader = self.future_reader(items, arguments);
        let mut fields = vec![
            (
                "Value",
                self.for_slots(Selection::Values, x.call("FutureValue", &[arguments]))
            ),
            (
                "read",
                x.function(&["declarations"], self.for_slots(Selection::Values, reader))
            ),
            (
                "arguments",
                x.function(&["declarations"], self.for_slots(Selection::All, carried))
            ),
            ("definition", definition),
            ("Future", self.for_slots(Selection::Plain, future)),
        ];
        if items.drop.is_some() {
            let mut members = vec![("is-large", self.logic_name("large"))];
            for name in ["dropped", "drop-total_if", "drop-allows"] {
                members.push((name, x.field(drop, name)));
            }
            fields.push(("Drop", self.for_slots(Selection::Plain, x.value(&members))));
        }
        fields.extend(earns);
        x.value(&fields)
    }

    /// It sees only its parameters' readers, so it can't cite a source, which may hold a contract.
    fn future_reader(&self, items: &Items<'a>, arguments: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        let (mut variables, mut binders) = (vec![x.the("declarations")], vec![x.common("ends")]);
        for Slot { name, sort, .. } in self.own_slots() {
            let generic = x.field(x.the("generics"), name);
            if *sort == Sort::Type {
                variables.push(x.field(generic, "Value"));
                binders.push(x.common(&format!("{name}-reader")));
            } else if Selection::Values.has(*sort) {
                variables.push(generic);
            }
        }
        for binder in &binders {
            variables.push(x.bound(*binder));
        }

        let mut decoded = Vec::new();
        for ty in items.function.declared.ty().children().skip(1) {
            let (index, summaries) = (decoded.len(), self.plan.summaries());
            let reader = statements::reader_in_future(summaries, items.ty, ty);
            let model = listed_at(x, x.the("arguments"), count(index));
            decoded.push((
                x.common(&format!("argument-{index}")),
                x.apply(self.import_stated(reader, &variables), &[model]),
            ));
        }

        let decode = x.function(&["arguments"], x.record(Braces::Value, &decoded));
        let mut reader = x.call("read_future", &[arguments, decode]);
        while let Some(binder) = binders.pop() {
            reader = x.lambda(binder, reader);
        }
        reader
    }

    /// Binds the selected slots. The body doesn't depend on the others, so they get stand-ins.
    fn for_slots(&self, selection: Selection, body: Expr<'a>) -> Expr<'a> {
        let (x, mut binders, mut fields) = (self.exprs, Vec::new(), Vec::new());
        for Slot { name, sort, .. } in self.own_slots() {
            let binder = match *sort {
                Sort::Decoder => x.common(name),
                _ => x.fresh(name),
            };
            if selection.has(*sort) {
                binders.push(binder);
            }
            if !Selection::All.has(*sort) {
                continue;
            }

            fields.push((
                x.common(name),
                match *sort {
                    Sort::Type | Sort::ByLifetimes if !selection.has_sources() =>
                        self.part_of_source(selection, name, x.bound(binder)),
                    _ if selection.has(*sort) => x.bound(binder),
                    Sort::Lifetime => x.list(&[]),
                    Sort::Witness => x.library("no_witness"),
                    _ => x.number(0),
                },
            ));
        }

        let mut function = x.given("generics", x.record(Braces::Value, &fields), body);
        while let Some(binder) = binders.pop() {
            function = x.lambda(binder, function);
        }
        function
    }

    /// As much of a type parameter's source as the selected slots give.
    fn part_of_source(&self, selection: Selection, name: &str, values: Expr<'a>) -> Expr<'a> {
        let (x, decoder) = (self.exprs, format!("{name}-decode"));
        for slot in self.own_slots() {
            if slot.name == decoder && selection.has(slot.sort) {
                return x.value(&[("Value", values), ("decode", x.the(&decoder))]);
            }
        }
        x.value(&[("Value", values)])
    }

    pub(super) fn logic_name(&self, name: &str) -> Expr<'a> {
        self.import(&statements::logic(name), &[])
    }
}
