// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The instances that a crate's own functions reach, and the calls between them.

ghost {
  from Rattle.mir_optimizer.specs.Waves.Calls use
    HasFunction, IsInstanceOf, IsLinked, LeadBelow, StartBelow
};
ghost { from Rattle.mir_optimizer.specs.Steps.Embedding use IsRightFor };
ghost {
  from Rattle.mir_optimizer.specs.Terms use AreBelow, IsAccepting, KeepsItems, MapsBelow, count_of
};
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from native.List use get_elem? as slice_get };

use super::Budget;
use super::allowance::Allowance;
use super::statics::{Pending, all_known, is_bytes, note_impls, note_witnesses};
use crate::table::{Span, Table};
use crate::terms::{
    Embeddings, Environment, Instance, TermId, Terms, exposed_by, handed_by, holds_too_many,
};
use crate::typing::{callee_is_in, rvalue_is_in};
use base::ItemId;
use limits::MAX_GROWING_INSTANCES;
use mir::{Constant, Declaration, FunctionRef, Generics, List, Rvalue, Statement};
use mir_library::{Defined, Hint, Lent, Source, has_terms_in_order};
use std::collections::{HashMap, HashSet};

pub type NodeId = u32;

/// Simplifying rarely shrinks a function by more than this.
pub const SHRINKING: u32 = 3;

#[derive(Clone, Copy)]
pub struct Node {
    pub instance: TermId,
    pub function: ItemId,
    /// It has generic arguments.
    pub is_instance: bool,
    pub size: u32,
    pub loop_depth: u32,
    pub hint: Hint,
    pub edges: Span,
    pub caller_count: u32,
    /// It calls through a pointer or a table, or calls code that has no node.
    pub calls_unknown: bool,
    /// The statements of other crates' unmarked functions, on the chain of calls that first led here.
    imported: u32,
    /// The node that first led here. The crate's own functions have none.
    pub parent: Option<NodeId>,
    /// The first instance on that chain, which code that isn't generic calls.
    entry: NodeId,
}

#[derive(Clone, Copy)]
pub struct Edge {
    pub callee: NodeId,
    /// The loops around it.
    pub loops: u32,
}

#[derive(Drop)]
pub struct Graph<'l> {
    pub terms: Terms<'l>,
    pub nodes: Table<Node>,
    pub edges: Table<Edge>,
    pub allowance: Allowance,
    /// The instances that a function pointer or a `dyn` leads to, and the functions that code with no
    /// node calls.
    pub exposed: HashSet<TermId>,

    /// Each node's function.
    sources: Table<&'l Source>,
    library: Lent<'l>,
    budget: Budget,
    found: HashMap<TermId, NodeId>,
    statics: Pending,
    /// The functions that are reached with no node, and the impls that those have.
    unseen: Pending,
    /// The terms that such functions are given.
    handed: HashSet<TermId>,

    ghost linked: { All (IsLinked (length nodes) (length edges)) nodes },
    ghost defined: { length sources ≡ length nodes },
    ghost called: { LeadBelow (length nodes) edges },
    ghost closed: { All (λ it. it.instance < count_of terms) nodes },
    ghost resolved: { All (HasFunction terms) nodes },
    ghost added: { MapsBelow (length nodes) found },
    ghost accepting: { IsAccepting terms },
}

impl<'l> Graph<'l> {
    pub fn new(own: &[Defined], library: Lent<'l>, budget: Budget) -> Self {
        let mut graph = Graph {
            terms: Terms::new(library.declarations()),
            nodes: Table::new(),
            edges: Table::new(),
            allowance: Allowance::new(budget, 0),
            exposed: HashSet::new(),
            sources: Table::new(),
            library,
            budget,
            found: HashMap::new(),
            statics: Pending::new(),
            unseen: Pending::new(),
            handed: HashSet::new(),
        };
        graph.explore(own);
        graph
    }

    fn explore(&mut self, own: &[Defined]) {
        let mut own_size = 0u64;
        'own: for function in own {
            own_size = own_size.saturating_add(self.add_own(function.id).unwrap_or(0) as u64);
        }
        self.allowance = Allowance::new(self.budget, own_size);

        let mut next = 0;
        'search: while next < self.nodes.len() {
            if self.is_too_large(next) {
                self.add_unread(next);
            } else {
                self.add_edges(next);
            }
            next += 1;
        }
    }

    pub fn node(&self, id: NodeId) -> Node
        requires { id < length self.now.nodes }
        ensures item { slice_get self.now.nodes id ≡ Some result }
        ensures linked { IsLinked (length self.now.nodes) (length self.now.edges) result }
        ensures resolved { HasFunction self.now.terms result }
        ensures closed { result.instance < count_of self.now.terms }
    {
        self.nodes.item(id)
    }

    pub fn edge(&self, index: u32) -> Edge
        requires { index < length self.now.edges }
        ensures { result.callee < length self.now.nodes }
    {
        self.edges.item(index)
    }

    fn set_node(&mut self, id: NodeId, node: Node)
        requires id { id < length self.old.nodes }
        requires node { IsLinked (length self.old.nodes) (length self.old.edges) node }
        requires resolved { HasFunction self.old.terms node }
        requires closed { node.instance < count_of self.old.terms }
        ensures nodes { length self.new.nodes ≡ length self.old.nodes }
        ensures edges { self.new.edges ≡ self.old.edges }
        ensures terms { self.new.terms ≡ self.old.terms }
    {
        self.nodes.put(id, node);
    }

    /// Gives the function's size. One that the optimizer leaves alone has none.
    fn add_own(&mut self, id: ItemId) -> Option<u32> {
        let source = self.library.find(id)?;
        if source.summary.references.get().generics.parameter_count == 0 {
            let instance = self.terms.function(id);
            self.add(instance, id, false, source, None, 0);
        }
        source.summary.size
    }

    /// Whether an instance that multiplies names a type with too many parts to lay out. Its callees
    /// may have nearly as many, and double at each call.
    fn is_too_large(&mut self, id: NodeId) -> bool
        requires { id < length self.old.nodes }
        ensures { self.new.nodes ≡ self.old.nodes }
    {
        let (node, source) = (self.node(id), self.sources.item(id));
        if !node.is_instance || !self.allowance.multiplies(node.function, node.entry) {
            return false;
        }
        let function = source.function.get();
        if !has_terms_in_order(&function.generics) {
            return false;
        }
        match self.terms.instantiate(&function.generics, node.instance) {
            Some(environment) => holds_too_many(&mut self.terms, &environment),
            None => false,
        }
    }

    fn add_edges(&mut self, caller: NodeId)
        requires { caller < length self.old.nodes }
    {
        let (node, source) = (self.node(caller), self.sources.item(caller));
        let references = source.summary.references.get();
        if !has_terms_in_order(&references.generics) {
            return self.add_unread(caller);
        }
        let Some(environment) = self.terms.instantiate(&references.generics, node.instance) else {
            return self.add_unread(caller);
        };

        let (start, mut calls_unknown) = (self.edges.len(), false);
        for reference in references.body.clone() {
            self.add_exposed(&reference, &environment, caller);
            self.add_static(&reference, caller);
            if let Statement::Call(loops, callee, _) = &reference
                && callee_is_in(callee, environment.len() as u64)
                && let Some(instance) = self.terms.callee(callee, &environment)
            {
                calls_unknown |= self.add_edge(instance, *loops, caller);
            } else {
                calls_unknown |= matches!(reference, Statement::Call(..));
                self.note_given(&reference, &environment);
            }
        }
        self.end_edges(caller, start, calls_unknown);
    }

    /// A node whose calls aren't followed counts as code with no node.
    fn add_unread(&mut self, caller: NodeId)
        requires { caller < length self.old.nodes }
    {
        let start = self.edges.len();
        self.unseen.note(self.node(caller).function);
        self.end_edges(caller, start, true);
    }

    fn end_edges(&mut self, caller: NodeId, start: u32, calls_unknown: bool)
        requires caller { caller < length self.old.nodes }
        requires start { start ≤ length self.old.edges }
    {
        self.add_unseen(caller);

        let (node, edges) = (self.node(caller), self.edges.since(start));
        let found = Node {
            edges,
            calls_unknown,
            ..node
        };
        self.set_node(caller, found);
    }

    /// A method that is called through a table may call what it is given.
    fn note_given(&mut self, reference: &Statement<'_>, environment: &Environment)
        requires { AreBelow (count_of self.old.terms) environment.now }
        ensures nodes { self.new.nodes ≡ self.old.nodes }
        ensures edges { self.new.edges ≡ self.old.edges }
        ensures terms { self.new.terms ≡ self.old.terms }
    {
        if let Statement::Call(_, callee, _) = reference
            && callee_is_in(callee, environment.len() as u64)
            && let Some(own) = handed_by(callee, environment)
        {
            let own = own.as_slice();
            note_witnesses(&self.terms, own, &mut self.handed, &mut self.unseen);
        }
    }

    /// A pointer counts as a call in one more loop.
    fn add_exposed(&mut self, reference: &Statement<'_>, environment: &Environment, caller: NodeId)
        requires caller { caller < length self.old.nodes }
        requires closed { AreBelow (count_of self.old.terms) environment.now }
        ensures more { length self.old.nodes ≤ length self.new.nodes }
        ensures edges { length self.old.edges ≤ length self.new.edges }
        ensures items { KeepsItems self.old.terms self.new.terms }
    {
        let Statement::Assign(loops, pointer) = reference else {
            return;
        };
        if !(self.budget.specializes_pointers && rvalue_is_in(pointer, environment.len() as u64)) {
            return;
        }

        let instances = exposed_by(&mut self.terms, pointer, environment);
        for instance in instances.as_slice() {
            self.exposed.insert(instance.term);
            self.add_edge(*instance, loops.saturating_add(1), caller);
        }
    }

    /// What a static holds counts as taken by the first function that names it.
    fn add_static(&mut self, reference: &Statement<'_>, caller: NodeId)
        requires { caller < length self.old.nodes }
        ensures more { length self.old.nodes ≤ length self.new.nodes }
        ensures edges { length self.old.edges ≤ length self.new.edges }
        ensures items { KeepsItems self.old.terms self.new.terms }
    {
        let Statement::Assign(loops, Rvalue::StaticPointer(first)) = reference else {
            return;
        };
        if !self.budget.specializes_pointers {
            return;
        }

        self.statics.note(*first);
        while let Some(id) = self.statics.next() {
            self.add_held(id, *loops, caller);
        }
    }

    fn add_held(&mut self, id: ItemId, loops: u32, caller: NodeId)
        requires { caller < length self.old.nodes }
        ensures more { length self.old.nodes ≤ length self.new.nodes }
        ensures edges { length self.old.edges ≤ length self.new.edges }
        ensures items { KeepsItems self.old.terms self.new.terms }
    {
        let Some(declared) = self.library.declaration(id) else {
            return;
        };
        let Declaration::Static(it) = declared.declaration.get() else {
            return;
        };
        if is_bytes(&it.initial) {
            return;
        }
        let generics = Generics {
            parameter_count: 0,
            terms: it.terms,
        };
        if !has_terms_in_order(&generics) {
            return;
        }
        let itself = self.terms.function(id);
        let Some(environment) = self.terms.instantiate(&generics, itself) else {
            return;
        };
        self.add_parts(&it.initial, loops, &environment, caller);
    }

    /// A table that comes again adds nothing.
    fn add_parts(
        &mut self,
        whole: &Constant<'_>,
        loops: u32,
        environment: &Environment,
        caller: NodeId,
    )
        requires caller { caller < length self.old.nodes }
        requires closed { AreBelow (count_of self.old.terms) environment.now }
        ensures more { length self.old.nodes ≤ length self.new.nodes }
        ensures edges { length self.old.edges ≤ length self.new.edges }
        ensures items { KeepsItems self.old.terms self.new.terms }
    {
        let mut tables = HashSet::new();
        for part in whole.parts() {
            if let Constant::Table(index) = &part
                && !tables.insert(*index)
            {
                continue;
            }
            self.add_part(part, loops, environment, caller);
        }
    }

    fn add_part(
        &mut self,
        part: Constant<'_>,
        loops: u32,
        environment: &Environment,
        caller: NodeId,
    )
        requires caller { caller < length self.old.nodes }
        requires closed { AreBelow (count_of self.old.terms) environment.now }
        ensures more { length self.old.nodes ≤ length self.new.nodes }
        ensures edges { length self.old.edges ≤ length self.new.edges }
        ensures items { KeepsItems self.old.terms self.new.terms }
    {
        match part {
            Constant::Function(id, indices) if indices.len() == 0 => self.expose_plain(id),
            Constant::Function(id, indices) => {
                let arguments = all_known(indices);
                let callee = FunctionRef::Function(id, List::new(&arguments));
                let taken = Statement::Assign(loops, Rvalue::FunctionPointer(callee));
                self.add_exposed(&taken, environment, caller);
            }
            Constant::Table(index) => {
                let taken = Statement::Assign(loops, Rvalue::TablePointer(index));
                self.add_exposed(&taken, environment, caller);
            }
            Constant::Static(id, _) => self.statics.note(id),
            _ => {}
        }
    }

    /// What code with no node names counts as taken by the first function that leads there.
    fn add_unseen(&mut self, caller: NodeId)
        requires { caller < length self.old.nodes }
        ensures more { length self.old.nodes ≤ length self.new.nodes }
        ensures edges { length self.old.edges ≤ length self.new.edges }
        ensures items { KeepsItems self.old.terms self.new.terms }
    {
        while let Some(id) = self.unseen.next() {
            if let Some(source) = self.library.find(id) {
                self.add_named(source, caller);
            } else {
                self.expose_methods(id);
            }
        }
    }

    fn expose_methods(&mut self, id: ItemId)
        ensures nodes { length self.new.nodes ≡ length self.old.nodes }
        ensures edges { self.new.edges ≡ self.old.edges }
        ensures items { KeepsItems self.old.terms self.new.terms }
    {
        let Some(declared) = self.library.declaration(id) else {
            return;
        };
        let Declaration::Impl(it) = declared.declaration.get() else {
            return;
        };
        note_impls(it.generics.terms, &mut self.unseen);
        for method in it.methods {
            self.expose_plain(method.function);
        }
    }

    /// A generic function that such code names stays shared, so it has no node either.
    fn add_named(&mut self, source: &Source, caller: NodeId)
        requires { caller < length self.old.nodes }
        ensures more { length self.old.nodes ≤ length self.new.nodes }
        ensures edges { length self.old.edges ≤ length self.new.edges }
        ensures items { KeepsItems self.old.terms self.new.terms }
    {
        let references = source.summary.references.get();
        note_impls(references.generics.terms, &mut self.unseen);
        for reference in references.body {
            self.add_static(&reference, caller);
            let (Statement::Call(_, FunctionRef::Function(id, arguments), _)
            | Statement::Assign(_, Rvalue::FunctionPointer(FunctionRef::Function(id, arguments)))) =
                &reference
            else {
                continue;
            };
            if arguments.len() > 0 {
                self.unseen.note(*id);
            } else {
                self.expose_plain(*id);
            }
        }
    }

    /// It gains a caller but no edge, since nothing is inlined this way.
    fn expose_plain(&mut self, function: ItemId)
        ensures nodes { length self.new.nodes ≡ length self.old.nodes }
        ensures edges { self.new.edges ≡ self.old.edges }
        ensures items { KeepsItems self.old.terms self.new.terms }
    {
        let instance = self.terms.function(function);
        self.exposed.insert(instance);
        self.note_unseen(function);
        if let Some(&found) = self.found.get(&instance) {
            self.count_caller(found);
        }
    }

    /// Whether a function with no node may call back. Another crate's plain one can't name ours.
    fn note_unseen(&mut self, function: ItemId) -> bool
        ensures { self.new ≡ record self.old { unseen = self.new.unseen } }
    {
        let Some(source) = self.library.find(function) else {
            return false;
        };
        let parameters = source.summary.references.get().generics.parameter_count;
        if parameters == 0 && source.summary.size.is_some() {
            return false;
        }
        self.unseen.note(function);
        true
    }

    fn note_handed(&mut self, instance: TermId)
        requires { instance < count_of self.old.terms }
        ensures nodes { self.new.nodes ≡ self.old.nodes }
        ensures edges { self.new.edges ≡ self.old.edges }
        ensures terms { self.new.terms ≡ self.old.terms }
    {
        let arguments = self.terms.arguments(instance);
        note_witnesses(&self.terms, arguments, &mut self.handed, &mut self.unseen);
    }

    /// There is none if the instance gets no node. Gives whether it may then call back.
    fn add_edge(&mut self, instance: Instance, loops: u32, caller: NodeId) -> bool
        requires caller { caller < length self.old.nodes }
        requires instance { instance.term < count_of self.old.terms }
        requires resolved { IsInstanceOf self.old.terms instance.term instance.function true }
        ensures terms { self.new.terms ≡ self.old.terms }
        ensures more { length self.old.nodes ≤ length self.new.nodes }
        ensures edges { length self.old.edges ≤ length self.new.edges }
    {
        let Some(callee) = self.find_or_add(instance, loops, caller) else {
            self.note_handed(instance.term);
            return self.note_unseen(instance.function);
        };
        self.count_caller(callee);
        self.edges.push(Edge { callee, loops });
        false
    }

    fn count_caller(&mut self, callee: NodeId)
        requires { callee < length self.old.nodes }
        ensures nodes { length self.new.nodes ≡ length self.old.nodes }
        ensures edges { self.new.edges ≡ self.old.edges }
        ensures terms { self.new.terms ≡ self.old.terms }
    {
        let node = self.node(callee);
        self.set_node(
            callee,
            Node {
                caller_count: node.caller_count.saturating_add(1),
                ..node
            },
        );
    }

    fn find_or_add(&mut self, callee: Instance, loops: u32, caller: NodeId) -> Option<NodeId>
        requires caller { caller < length self.old.nodes }
        requires instance { callee.term < count_of self.old.terms }
        requires resolved { IsInstanceOf self.old.terms callee.term callee.function true }
        ensures terms { self.new.terms ≡ self.old.terms }
        ensures more { length self.old.nodes ≤ length self.new.nodes }
        ensures edges { self.new.edges ≡ self.old.edges }
        ensures node { IfSome result λ id. id < length self.new.nodes }
    {
        let (function, instance) = (callee.function, callee.term);
        if let Some(found) = self.found.get(&instance) {
            return Some(*found);
        }
        let source = self.library.find(function)?;
        let size = source.summary.size?;
        if source.summary.references.get().generics.parameter_count as usize
            != self.terms.arguments(instance).len()
        {
            return None;
        }

        let mut imported = self.node(caller).imported;
        let is_instance = self.terms.has_arguments(instance);
        if !is_instance {
            imported = self.import(imported, size, source.summary.hint, loops)?;
        } else if self.is_growing(instance, function, caller) {
            return None;
        }

        let entry = is_instance.then_some(self.entry_below(caller));
        if !self.allowance.admits(function, size as u64, entry) {
            return None;
        }
        self.add(
            instance,
            function,
            is_instance,
            source,
            Some(caller),
            imported,
        )
    }

    /// The entry of the next node, which this one calls.
    fn entry_below(&self, caller: NodeId) -> NodeId
        requires { caller < length self.now.nodes }
    {
        let node = self.node(caller);
        if node.is_instance {
            node.entry
        } else {
            self.nodes.len()
        }
    }

    /// Another crate has already compiled a function that isn't generic, so it is only of use if it is
    /// inlined. Sizes add up along a chain of calls, which keeps a crate from importing all below it.
    fn import(&self, imported: u32, size: u32, hint: Hint, loops: u32) -> Option<u32> {
        if hint.is_inline {
            return Some(imported);
        }
        let limit = self.budget.hot_size.saturating_mul(SHRINKING) / if loops > 0 { 1 } else { 4 };
        let total = imported.saturating_add(size);
        if !hint.is_never() && total <= limit.max(self.budget.tiny_size.saturating_mul(SHRINKING)) {
            Some(total)
        } else {
            None
        }
    }

    /// Spots polymorphic recursion, which stays shared: the function's arguments keep growing around
    /// what they were. Deeper arguments of another shape come from nested data, which has an end.
    fn is_growing(&self, instance: TermId, function: ItemId, caller: NodeId) -> bool
        requires caller { caller < length self.now.nodes }
        requires instance { instance < count_of self.now.terms }
    {
        let (depth, mut embeddings) = (self.terms.depth(instance), Embeddings::new(&self.terms));
        let (mut ancestor, mut count) = (self.node(caller), 0u32);
        while let Some(parent) = ancestor.parent {
            if ancestor.function == function
                && self.terms.depth(ancestor.instance) < depth
                && are_inside(
                    self.terms.arguments(ancestor.instance),
                    instance,
                    &mut embeddings,
                )
            {
                count = count.saturating_add(1);
            }
            ancestor = self.node(parent);
        }
        count > MAX_GROWING_INSTANCES
    }

    fn add(
        &mut self,
        instance: TermId,
        function: ItemId,
        is_instance: bool,
        source: &'l Source,
        parent: Option<NodeId>,
        imported: u32,
    ) -> Option<NodeId>
        requires parent { IfSome parent λ id. id < length self.old.nodes }
        requires resolved { IsInstanceOf self.old.terms instance function is_instance }
        requires instance { instance < count_of self.old.terms }
        ensures terms { self.new.terms ≡ self.old.terms }
        ensures more { length self.old.nodes ≤ length self.new.nodes }
        ensures edges { self.new.edges ≡ self.old.edges }
        ensures node { IfSome result λ id. id < length self.new.nodes }
    {
        let entry = match parent {
            Some(caller) => self.entry_below(caller),
            None => 0,
        };
        let node = self.nodes.push(Node {
            instance,
            function,
            is_instance,
            size: source.summary.size?,
            loop_depth: source.summary.loop_depth,
            hint: source.summary.hint,
            edges: Span { start: 0, end: 0 },
            caller_count: 0,
            calls_unknown: false,
            imported,
            parent,
            entry,
        });
        self.sources.push(source);
        self.found.insert(instance, node);
        Some(node)
    }

    /// Every node after its callees, except around a cycle. Each comes with whether a cycle leads back to it.
    pub fn postorder(&self) -> Table<(NodeId, bool)>
        ensures { StartBelow (length self.now.nodes) result }
    {
        let mut states = Table::filled(self.nodes.len(), Visit::New);
        let mut order = Table::new();
        for root in 0..self.nodes.len() {
            if states.item(root) == Visit::New {
                self.search(root, &mut states, &mut order);
            }
        }
        order
    }

    fn search(&self, root: NodeId, states: &mut Table<Visit>, order: &mut Table<(NodeId, bool)>)
        requires root { root < length self.now.nodes }
        requires states { length states.old ≡ length self.now.nodes }
        requires order { StartBelow (length self.now.nodes) order.old }
        ensures states { length states.new ≡ length self.now.nodes }
        ensures order { StartBelow (length self.now.nodes) order.new }
    {
        // Each open node, and how many of its edges have been followed.
        let mut stack = Table::new();
        stack.push((root, 0u32));
        states.put(root, Visit::Open);

        while let Some((node, followed)) = stack.pop() {
            let Some(edge) = self.node(node).edges.nth(followed) else {
                order.push((node, states.item(node) == Visit::InCycle));
                states.put(node, Visit::Done);
                continue;
            };

            stack.push((node, followed + 1));
            let callee = self.edge(edge).callee;
            match states.item(callee) {
                Visit::New => {
                    states.put(callee, Visit::Open);
                    stack.push((callee, 0));
                }
                Visit::Open => states.put(callee, Visit::InCycle),
                Visit::InCycle | Visit::Done => {}
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Visit {
    New,
    Open,
    InCycle,
    Done,
}

/// Whether each is embedded somewhere in the instance. A recursion may pass them on in another order.
fn are_inside(earlier: &[TermId], instance: TermId, embeddings: &mut Embeddings<'_, '_>) -> bool
    requires right { IsRightFor embeddings.old.terms.now embeddings.old }
    requires earlier { AreBelow (count_of embeddings.old.terms.now) earlier.now }
    requires instance { instance < count_of embeddings.old.terms.now }
    ensures { IsRightFor embeddings.old.terms.now embeddings.new }
{
    for index in 0..earlier.len() {
        if !embeddings.is_embedded(earlier[index], instance) {
            return false;
        }
    }
    true
}

/// By its size before it is optimized.
pub fn may_be_inlined(size: u32, hint: Hint, budget: Budget) -> bool {
    hint.is_inline || (!hint.is_never() && size <= budget.hot_size.saturating_mul(SHRINKING))
}
