// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The call graph of a program's instances.

use crate::frames::{self, Frames};
use crate::owned;
use base::ItemId;
use codegen::{Named, Unit};
use layout::{Concrete, Environment, ItemMap, Types, View};
use limits::{CompilationConfig, MAX_INSTANCES};
use mir::{
    Body, Constant, Declaration, FunctionRef, GenericArg, Generics, List, PackedFunction, Rvalue,
    Statement, Static,
};
use std::collections::HashMap;

/// The module of `Scope::defer`. A pointer counts as called where this module makes it, and not
/// where it calls it.
const DEFERRED: &str = "std::thread::scoped::deferred::";

/// Added to that module's frames, for the calls that really lead to a deferred closure.
const DEFERRED_BYTES: u64 = 4096;

#[derive(Drop)]
pub struct Node<'a> {
    /// The function's name, which its instances share, or `(foreign)`, `(dyn)` or `(pointer)`.
    pub name: &'a str,
    pub frame_bytes: u64,
    /// Positions in the graph.
    pub callees: Vec<usize>,
}

#[derive(Clone, Copy)]
pub enum Error {
    MissingFunction,
    UnknownFrame,
    BadType(layout::Error),
    Unsupported,
    TooManyInstances,
}

impl From<layout::Error> for Error {
    fn from(error: layout::Error) -> Self {
        Error::BadType(error)
    }
}

/// Everything that `main` or a static leads to.
pub fn build<'a>(
    units: &'a [Unit],
    limits: CompilationConfig,
    frames: &Frames,
    main: ItemId,
) -> Result<Vec<Node<'a>>, Error> {
    let (mut functions, mut items) = (HashMap::new(), ItemMap::new(limits));
    for unit in units {
        for it in unit.functions() {
            functions.insert(it.id(), it);
        }
        for it in unit.declarations() {
            items.insert(it.id(), &it.item().get());
        }
    }

    let (mut search, mut types) = (Search::new(), Types::new(&items));
    search.node(Key::Instance(main, Vec::new()));
    for unit in units {
        for it in unit.declarations() {
            if let Declaration::Static(own) = it.item().get() {
                search.visit_static(own, &mut types)?;
            }
        }
    }

    while let Some((position, key)) = search.pending.pop() {
        if position >= MAX_INSTANCES as usize {
            return Err(Error::TooManyInstances);
        }
        match key {
            Key::Instance(id, arguments) => match functions.get(&id) {
                Some(it) => search.visit(position, *it, &arguments, frames, &mut types)?,
                None if frames.is_foreign(id) => search.visit_foreign(position),
                None => return Err(Error::MissingFunction),
            },
            Key::DynCall(call) => search.visit_dyn_call(position, call, &mut types)?,
            Key::Dyn(witness) => search.visit_dyn(witness, &mut types)?,
            Key::Pointed | Key::PointedForC => {}
        }
    }

    let Search { nodes, .. } = search;
    Ok(nodes)
}

#[derive(Clone, Drop, PartialEq, Eq, Hash)]
enum Key {
    Instance(ItemId, Vec<Concrete>),
    /// It calls this method of every `dyn` of the trait.
    DynCall(DynCall),
    /// A witness that a `dyn` has. It calls nothing.
    Dyn(Concrete),
    /// It calls every function whose address the program takes.
    Pointed,
    PointedForC,
}

#[derive(Clone, Drop, PartialEq, Eq, Hash)]
struct DynCall {
    trait_id: ItemId,
    index: u32,
    own_arguments: Vec<Concrete>,
}

#[derive(Drop)]
struct Search<'a> {
    nodes: Vec<Node<'a>>,
    positions: HashMap<Key, usize>,
    pending: Vec<(usize, Key)>,
    /// These two have what was visited so far. A witness comes with its trait.
    dyns: Vec<(ItemId, Concrete)>,
    dyn_calls: Vec<(usize, DynCall)>,
}

impl<'a> Search<'a> {
    fn new() -> Self {
        Search {
            nodes: Vec::new(),
            positions: HashMap::new(),
            pending: Vec::new(),
            dyns: Vec::new(),
            dyn_calls: Vec::new(),
        }
    }

    fn node(&mut self, key: Key) -> usize {
        if let Some(position) = self.positions.get(&key) {
            return *position;
        }
        let name = match &key {
            Key::Instance(..) => "(foreign)",
            Key::DynCall(_) | Key::Dyn(_) => "(dyn)",
            Key::Pointed | Key::PointedForC => "(pointer)",
        };
        let position = self.nodes.len();

        self.nodes.push(Node {
            name,
            frame_bytes: 0,
            callees: Vec::new(),
        });
        self.positions.insert(key.clone(), position);
        self.pending.push((position, key));
        position
    }

    fn call(&mut self, caller: usize, callee: Key) {
        let callee = self.node(callee);
        if let Some(node) = self.nodes.get_mut(caller) {
            node.callees.push(callee);
        }
    }

    fn point_to(&mut self, kind: Key, function: Key) {
        let caller = self.node(kind);
        self.call(caller, function);
    }

    fn visit(
        &mut self,
        position: usize,
        it: &'a Named<PackedFunction>,
        arguments: &[Concrete],
        frames: &Frames,
        types: &mut Types<'_>,
    ) -> Result<(), Error> {
        let function = it.item().get();
        let environment = owned::instantiate(types, &function.generics, arguments)?;

        let mut bytes = frames.fixed_bytes(it.id(), function.parameters.len())?;
        for ty in function.parameters.chain(function.variables) {
            bytes = bytes.saturating_add(frames::open_bytes(ty, &environment, types)?);
        }

        let defers = it.name().as_str().starts_with(DEFERRED);
        if defers {
            bytes = bytes.saturating_add(DEFERRED_BYTES);
        }

        let mut bodies = vec![function.body];
        while let Some(body) = bodies.pop() {
            for statement in body {
                if let Statement::WithStorage(_, ty, _) = &statement {
                    let own = frames::open_bytes(*ty, &environment, types)?;
                    bytes = bytes.saturating_add(own);
                }
                self.visit_statement(
                    position,
                    defers,
                    statement,
                    &environment,
                    types,
                    &mut bodies,
                )?;
            }
        }

        if let Some(node) = self.nodes.get_mut(position) {
            node.name = it.name().as_str();
            node.frame_bytes = bytes;
        }
        Ok(())
    }

    fn visit_statement<'b>(
        &mut self,
        position: usize,
        defers: bool,
        statement: Statement<'b>,
        environment: &Environment,
        types: &mut Types<'_>,
        inner: &mut Vec<Body<'b>>,
    ) -> Result<(), Error> {
        match statement {
            Statement::Call(_, callee, _) => {
                let callee = resolve(callee, environment, types)?;
                if !defers || callee != Key::Pointed {
                    self.call(position, callee);
                }
            }
            Statement::Assign(_, Rvalue::FunctionPointer(function)) => {
                let function = resolve(function, environment, types)?;
                if defers {
                    self.call(position, function);
                } else {
                    self.point_to(Key::Pointed, function);
                }
            }
            Statement::Assign(_, Rvalue::CFunctionPointer(id)) => {
                self.point_to(Key::PointedForC, Key::Instance(id, Vec::new()));
            }
            Statement::Assign(_, Rvalue::TablePointer(term)) => {
                self.node(Key::Dyn(environment.lookup(term)?));
            }
            Statement::WithStorage(_, _, body) | Statement::Block(body) | Statement::Loop(body) => {
                inner.push(body);
            }
            Statement::Cond(_, on_true, on_false) => {
                inner.push(on_true);
                inner.push(on_false);
            }
            Statement::Switch(_, arms, otherwise) => {
                for arm in arms {
                    inner.push(arm.body);
                }
                inner.push(otherwise);
            }
            Statement::WithWitness(..) => return Err(Error::Unsupported),
            _ => {}
        }
        Ok(())
    }

    fn visit_static(&mut self, own: Static<'_>, types: &mut Types<'_>) -> Result<(), Error> {
        let generics = Generics {
            parameter_count: 0,
            terms: own.terms,
        };
        let environment = owned::instantiate(types, &generics, &[])?;

        let mut constants = vec![own.initial];
        while let Some(constant) = constants.pop() {
            match constant {
                Constant::Aggregate(_, _, fields) => constants.extend(fields),
                Constant::Repeat(_, _, element) => constants.push(element.get()),
                Constant::Function(id, terms) => {
                    let mut arguments = Vec::new();
                    for term in terms {
                        arguments.push(environment.lookup(term)?);
                    }
                    // The link turns some of these into C pointers.
                    let function = Key::Instance(id, arguments);
                    self.point_to(Key::PointedForC, function.clone());
                    self.point_to(Key::Pointed, function);
                }
                Constant::Table(term) => {
                    self.node(Key::Dyn(environment.lookup(term)?));
                }
                Constant::Scalar(..) | Constant::Static(..) => {}
            }
        }
        Ok(())
    }

    /// Foreign code may call any function that has a C pointer.
    fn visit_foreign(&mut self, position: usize) {
        self.call(position, Key::PointedForC);
    }

    fn visit_dyn_call(
        &mut self,
        position: usize,
        call: DynCall,
        types: &mut Types<'_>,
    ) -> Result<(), Error> {
        for (trait_id, witness) in self.dyns.clone() {
            if trait_id == call.trait_id {
                self.call(position, method(witness, &call, types)?);
            }
        }
        self.dyn_calls.push((position, call));
        Ok(())
    }

    /// A `dyn`'s supertraits are among its parts, so those are visited too.
    fn visit_dyn(&mut self, value: Concrete, types: &mut Types<'_>) -> Result<(), Error> {
        let Some(View::Witness(id)) = types.try_view(value) else {
            return Ok(());
        };
        let Some(Declaration::Impl(it)) = types.declaration(id) else {
            return Err(Error::BadType(layout::Error::Missing(id)));
        };

        for index in 0..u32::try_from(it.parts.len()).unwrap_or(u32::MAX) {
            self.node(Key::Dyn(owned::part(types, value, index)?));
        }
        for (position, call) in self.dyn_calls.clone() {
            if call.trait_id == it.trait_id {
                self.call(position, method(value, &call, types)?);
            }
        }
        self.dyns.push((it.trait_id, value));
        Ok(())
    }
}

fn resolve(
    function: FunctionRef<'_>,
    environment: &Environment,
    types: &mut Types<'_>,
) -> Result<Key, Error> {
    match function {
        FunctionRef::Function(id, terms) => Ok(Key::Instance(id, values(terms, environment)?)),
        FunctionRef::Method(source, trait_id, index, terms) => {
            let call = DynCall {
                trait_id,
                index,
                own_arguments: values(terms, environment)?,
            };
            match source {
                GenericArg::Known(term) => method(environment.lookup(term)?, &call, types),
                GenericArg::FromTable(_) | GenericArg::TablePart(..) => Ok(Key::DynCall(call)),
            }
        }
        FunctionRef::Indirect(_) => Ok(Key::Pointed),
        FunctionRef::IndirectC(_) => Ok(Key::PointedForC),
    }
}

fn values(
    arguments: List<'_, GenericArg>,
    environment: &Environment,
) -> Result<Vec<Concrete>, Error> {
    let mut found = Vec::new();

    for argument in arguments {
        let GenericArg::Known(term) = argument else {
            return Err(Error::Unsupported);
        };
        found.push(environment.lookup(term)?);
    }
    Ok(found)
}

fn method(witness: Concrete, call: &DynCall, types: &mut Types<'_>) -> Result<Key, Error> {
    let (function, mut arguments) = owned::method(types, witness, call.trait_id, call.index)?;
    arguments.extend_from_slice(&call.own_arguments);
    Ok(Key::Instance(function, arguments))
}
