// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The values that an item's recipe may work out. A recipe gets a step only for those that it needs.

ghost {
  from Rattle.recipes.specs.Graphs use
    AddsAnswer, AddsAsk, AddsTerm, Evaluates, IsGraphOf, Values, argument_of, call_on as call_on_,
    formula_of, gone_out, next_node, no_values, value_for, values_for, with_answer, with_argument,
    with_arguments, with_holder, with_node, with_outer, with_risky, with_term
};
ghost { from Rattle.recipes.specs.Loops use Repeats, times };
ghost { from RattleLanguage.Options use traverse };
ghost { from RattleLemmas.Results use IfOk, OnOk };
ghost { from native.List use get_elem? as get_elem__ };
ghost { from std.Option use some };

use crate::Error;
use crate::form::{Form, applied, form_for, form_of};
use crate::format::scalar_index;
use crate::nodes::{Node, Nodes};
use crate::slots::{Ask, Wanted, may_fail};
use crate::uses::{self, Use};
use base::ItemId;
use mir::{Generics, List, Term, TermIndex, Ty};
use std::marker::Model;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Value {
    Argument(u32),
    Scalar(u16),
    /// A type with no parameters.
    Plain(ItemId),
    Node(usize),
}

/// See `format::step`.
#[derive(Clone, Copy)]
pub enum Operation {
    Named(ItemId),
    Impl(ItemId),
    Function(ItemId),
    /// The function, and then the one whose code its descriptor gets.
    WithCode(ItemId, ItemId),
    MoreArguments,
    Array,
    Simd,
    MaybeUninit,
    Const(u64),
    Part(u32),
    ArgumentOf(u32),
    Constant(u32),
    Method(u32),
    Vtable,
    Offset,
    Field,
}

/// The table whose arguments to take.
#[derive(Clone, Copy)]
pub enum Holder {
    Own,
    Other(Value),
}

#[derive(Drop)]
pub struct Graph {
    nodes: Nodes,
    /// For each parameter and term.
    terms: Vec<Value>,
    /// The terms that may have no value.
    risky: Vec<Value>,
    /// For each slot.
    answers: Vec<Value>,
    holder: Holder,
    /// The tables around the recipe's own, as far out as it has gone. The nearest is first.
    outer: Vec<Value>,
    /// A buffer for the inputs of the next node.
    gathered: Vec<Value>,
}

impl Model for Graph {
    ghost Value = { Values };

    ghost Graph = {
        λ nodes terms risky answers holder outer gathered. record {
          nodes = nodes;
          terms = terms;
          risky = risky;
          answers = answers;
          holder = holder;
          outer = outer;
        }
    };
}

impl Graph {
    /// The generic arguments are those of the table this many levels out from the recipe's own.
    pub fn start(&mut self, generics: &Generics<'_>, levels: usize) -> Result<(), Error>
        ensures { OnOk result (IsGraphOf generics.now levels self.new) }
    {
        self.clear();
        self.add_arguments(levels, generics.parameter_count);
        self.add_terms(generics.terms.clone())
    }

    fn clear(&mut self)
        ensures { self.new ≡ no_values }
    {
        self.nodes.clear();
        self.terms.clear();
        self.risky.clear();
        self.answers.clear();
        self.holder = Holder::Own;
        self.outer.clear();
    }

    pub fn new() -> Graph
        ensures { result ≡ no_values }
    {
        Graph {
            nodes: Nodes::new(),
            terms: Vec::new(),
            risky: Vec::new(),
            answers: Vec::new(),
            holder: Holder::Own,
            outer: Vec::new(),
            gathered: Vec::new(),
        }
    }

    pub fn nodes(&self) -> &Nodes
        ensures { result.now ≡ self.now.nodes }
    {
        &self.nodes
    }

    pub fn risky(&self) -> &[Value]
        ensures { result.now ≡ self.now.risky }
    {
        &self.risky
    }

    pub fn answers(&self) -> &[Value]
        ensures { result.now ≡ self.now.answers }
    {
        &self.answers
    }

    #[inline(always)]
    pub fn term(&self, index: TermIndex) -> Result<Value, Error>
        ensures { IfOk result λ it. get_elem__ self.now.terms index ≡ some it }
    {
        value_at(&self.terms, index)
    }

    #[inline(always)]
    pub fn ty(&self, ty: Ty) -> Result<Value, Error>
        ensures { IfOk result λ it. value_for self.now ty ≡ some it }
    {
        match ty {
            Ty::Term(index) => self.term(index),
            _ => Ok(Value::Scalar(scalar_index(ty))),
        }
    }

    /// Replaces `out` by their values.
    pub fn terms(&self, indices: List<'_, TermIndex>, out: &mut Vec<Value>) -> Result<(), Error>
        ensures { OnOk result (values_for self.now indices ≡ some out.new) }
    {
        gather(out, &self.terms, indices)
    }

    /// Replaces `out` by their values.
    pub fn types(&self, types: &[Ty], out: &mut Vec<Value>) -> Result<(), Error>
        ensures { OnOk result (traverse (value_for self.now) types.now ≡ some out.new) }
    {
        out.clear();
        for item in types {
            out.push(self.ty(*item)?);
        }
        Ok(())
    }

    fn add_unary(&mut self, operation: Operation, subject: Value) -> Value
        ensures adds { self.new ≡ with_node self.old (call_on_ operation subject [] []) }
        ensures is_last { result ≡ next_node self.old }
    {
        self.nodes.add_unary(operation, subject)
    }

    #[inline(always)]
    fn push_term(&mut self, value: Value)
        ensures { self.new ≡ with_term self.old value }
    {
        self.terms.push(value);
    }

    fn push_risky(&mut self, value: Value)
        ensures { self.new ≡ with_risky self.old value }
    {
        self.risky.push(value);
    }

    fn push_answer(&mut self, value: Value)
        ensures { self.new ≡ with_answer self.old value }
    {
        self.answers.push(value);
    }

    fn set_holder(&mut self, holder: Holder)
        ensures { self.new ≡ with_holder self.old holder }
    {
        self.holder = holder;
    }

    // ## Parameters

    /// Makes terms of the first arguments of the table this many levels out.
    pub fn add_arguments(&mut self, levels: usize, count: u32)
        ensures { self.new ≡ with_arguments self.old levels count }
    {
        // A plain function has no table to go out to.
        if count > 0 {
            self.set_holder(Holder::Own);
            self.go_out(levels);
            self.take_arguments(count);
        }
    }

    fn go_out(&mut self, levels: usize)
        ensures { self.new ≡ times gone_out self.old levels }
    {
        for item in 0..levels {
            self.go_out_once(item);
        }
    }

    fn go_out_once(&mut self, level: usize)
        ensures { self.new ≡ gone_out self.old level }
    {
        if let Some(known) = self.outer_at(level) {
            return self.set_holder(Holder::Other(known));
        }

        let enclosing = self.argument(1);
        self.push_outer(enclosing);
        self.set_holder(Holder::Other(enclosing));
    }

    fn outer_at(&self, level: usize) -> Option<Value>
        ensures { result ≡ get_elem__ self.now.outer level }
    {
        self.outer.get(level).copied()
    }

    fn push_outer(&mut self, table: Value)
        ensures { self.new ≡ with_outer self.old table }
    {
        self.outer.push(table);
    }

    fn take_arguments(&mut self, count: u32)
        ensures { self.new ≡ times with_argument self.old count }
    {
        for item in 0..count {
            self.take_argument(item);
        }
    }

    fn take_argument(&mut self, index: u32)
        ensures { self.new ≡ with_argument self.old index }
    {
        let value = self.argument(index);
        self.push_term(value);
    }

    fn holder(&self) -> Holder
        ensures { result ≡ self.now.holder }
    {
        self.holder
    }

    fn argument(&mut self, index: u32) -> Value
        ensures adds { self.new ≡ (argument_of self.old self.old.holder index).0 }
        ensures gives { result ≡ (argument_of self.old self.old.holder index).1 }
    {
        match self.holder() {
            Holder::Own => Value::Argument(index),
            Holder::Other(table) => self.add_unary(Operation::ArgumentOf(index), table),
        }
    }

    // ## Terms

    pub fn add_terms(&mut self, terms: List<'_, Term<'_>>) -> Result<(), Error>
        ensures { OnOk result (Repeats AddsTerm self.old terms self.new) }
    {
        for item in terms {
            self.add_term(&item)?;
        }
        Ok(())
    }

    fn add_term(&mut self, term: &Term<'_>) -> Result<(), Error>
        ensures { OnOk result (AddsTerm self.old term.now self.new) }
    {
        let value = self.evaluate(form_of(term))?;
        if may_fail(term) {
            self.push_risky(value);
        }
        self.push_term(value);
        Ok(())
    }

    // ## Slots

    pub fn add_asks(&mut self, asks: &[Ask], uses: &[Use]) -> Result<(), Error>
        ensures { OnOk result (Repeats (AddsAsk uses.now) self.old asks.now self.new) }
    {
        for item in asks {
            self.add_ask(item, uses)?;
        }
        Ok(())
    }

    fn add_ask(&mut self, ask: &Ask, uses: &[Use]) -> Result<(), Error>
        ensures { OnOk result (AddsAsk uses.now self.old ask.now self.new) }
    {
        if let Wanted::Callee(callee) = ask.wanted
            && let Some(it) = uses::find(uses, callee, ask.arguments.as_slice())
        {
            let operation = Operation::WithCode(it.callee(), it.copy());
            return self.add_answer(applied(operation, Ty::Unit, List::new(it.terms())));
        }
        let is_free = self.is_free(ask.wanted);
        self.add_answer(form_for(ask, is_free))
    }

    /// Whether this is a term whose own step can fill the slot.
    fn is_free(&self, wanted: Wanted) -> bool {
        let Wanted::Term(term) = wanted else {
            return false;
        };
        let Ok(value) = self.term(term) else {
            return false;
        };
        matches!(value, Value::Node(_)) && !self.answers().contains(&value)
    }

    pub fn add_answer(&mut self, form: Form<'_>) -> Result<(), Error>
        ensures { OnOk result (AddsAnswer self.old (formula_of form) self.new) }
    {
        let value = self.evaluate(form)?;
        self.push_answer(value);
        Ok(())
    }

    // ## Forms

    #[inline(always)]
    fn evaluate(&mut self, form: Form<'_>) -> Result<Value, Error>
        ensures { IfOk result (Evaluates self.old (formula_of form) self.new) }
    {
        let subject = self.ty(form.subject)?;
        gather(&mut self.gathered, &self.terms, form.terms)?;
        let node = Node {
            operation: form.operation,
            subject,
            inputs: &self.gathered,
            path: form.path,
        };
        Ok(self.nodes.build(form.shape, node))
    }
}

/// Replaces `out` by the values of these terms.
#[inline(always)]
fn gather(out: &mut Vec<Value>, terms: &[Value], indices: List<'_, TermIndex>) -> Result<(), Error>
    ensures {
        OnOk result
          (traverse (λ index. get_elem__ terms.now index) indices ≡ some out.new)
    }
{
    out.clear();
    for item in indices {
        out.push(value_at(terms, item)?);
    }
    Ok(())
}

#[inline(always)]
fn value_at(terms: &[Value], index: TermIndex) -> Result<Value, Error>
    ensures { IfOk result λ it. get_elem__ terms.now index ≡ some it }
{
    if index as usize >= terms.len() {
        return Err(Error::TermOutOfScope);
    }
    Ok(terms[index as usize])
}
