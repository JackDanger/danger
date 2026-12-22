// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiling part of one crate for an unproved or incremental build. No theorem relies on this.

ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfOk };

use crate::define::{can_define, define_declaration, define_function, laid_out_terms, own_term};
use crate::{Header, Named, Part, Scratch};
use base::ItemId;
use layout::{Item, Items, Layouts, Missing};
use limits::CompilationConfig;
use mir::{Function, Generics, PackedDeclaration, PackedFunction};
use object::{Declaration, Definition, Symbol};
use std::collections::HashMap;
use std::marker::PhantomData;
use x64_backend::{Refusal, Signature, Signatures};

/// All that an item's code may depend on, outside its own MIR.
pub trait Context<'a>: Items<'a> {
    /// The header of a generic function.
    fn header(&mut self, id: ItemId) -> Result<&'a Header, Missing>;

    /// The header of one of the item's own functions. A closure's method has none, since no other item
    /// can name it.
    fn own_header(&self, id: ItemId) -> Option<&'a PackedFunction>;
}

#[derive(Clone, Copy)]
enum Error {
    Missing(Missing),
    Refused(Refusal),
}

impl From<Missing> for Error {
    #[total]
    fn from(missing: Missing) -> Error {
        Error::Missing(missing)
    }
}

impl From<Refusal> for Error {
    #[total]
    fn from(refusal: Refusal) -> Error {
        Error::Refused(refusal)
    }
}

/// An object has all of its crate's functions first, and then its declarations.
#[derive(Drop)]
pub struct Definitions {
    functions: Vec<Definition>,
    declarations: Vec<Definition>,
}

impl Definitions {
    #[never_panics]
    pub fn new() -> Self {
        Definitions {
            functions: Vec::new(),
            declarations: Vec::new(),
        }
    }

    /// A function has its code, a thunk, a recipe and most often a descriptor.
    #[never_panics]
    fn make_room(&mut self, items: &[Part<'_>]) {
        let (mut functions, mut declarations) = (0usize, 0usize);
        for item in items {
            functions = functions.saturating_add(item.functions.len());
            declarations = declarations.saturating_add(item.declarations.len());
        }
        self.functions.reserve(functions.saturating_mul(4));
        self.declarations.reserve(declarations);
    }

    #[never_panics]
    pub fn into_parts(self) -> (Vec<Definition>, Vec<Definition>) {
        let Definitions {
            functions,
            declarations,
        } = self;
        (functions, declarations)
    }
}

/// Adds the items' definitions, and returns the position of each that it refuses.
/// `callees` has each generic function that they call directly.
#[never_panics]
pub fn compile<'a, C: Context<'a>>(
    items: &[Part<'_>],
    callees: &[ItemId],
    context: &mut C,
    scratch: &mut Scratch,
    out: &mut Definitions,
) -> Result<Vec<(usize, Refusal)>, Missing>
    ensures { IfOk result λ refused. All (λ it. it.0 < length items.now) refused }
{
    compile_alone(items, callees, context, scratch, out)
}

#[never_panics]
fn compile_alone<'a, C: Context<'a>>(
    items: &[Part<'_>],
    callees: &[ItemId],
    context: &mut C,
    scratch: &mut Scratch,
    out: &mut Definitions,
) -> Result<Vec<(usize, Refusal)>, Missing>
    ensures { IfOk result λ refused. All (λ it. it.0 < length items.now) refused }
{
    out.make_room(items);
    let own = own_declarations(items);
    let mut scope = Scope::new(&own, context.limits());
    let mut layouts = Layouts::with_capacity(0);
    compile_in(
        items,
        callees,
        context,
        &mut scope,
        &mut layouts,
        scratch,
        out,
    )
}

/// Compiles several lists of items in turn, and lays a type out once for them all. No declaration may
/// change meanwhile.
#[derive(Drop)]
pub struct Series<'b> {
    scope: Scope<'b>,
    layouts: Layouts<'b>,
    /// Near the limit on held types, the lists that are left are compiled alone.
    is_full: bool,
}

impl<'b> Series<'b> {
    /// `own` has the [`own_declarations`] of all the lists.
    #[never_panics]
    pub fn new(own: &'b [(ItemId, Item)], limits: CompilationConfig) -> Self {
        Series {
            scope: Scope::new(own, limits),
            layouts: Layouts::with_capacity(0),
            is_full: false,
        }
    }

    /// Gives what [`compile`] would add, or `None` if that might be an error.
    #[never_panics]
    pub fn compile<'a: 'b, C: Context<'a>>(
        &mut self,
        items: &[Part<'_>],
        callees: &[ItemId],
        context: &mut C,
        scratch: &mut Scratch,
    ) -> Option<Definitions> {
        if !self.is_full {
            let (mut out, limits) = (Definitions::new(), context.limits());
            let (scope, layouts) = (&mut self.scope, &mut self.layouts);
            let refused = compile_in(
                items, callees, context, scope, layouts, scratch, &mut out,
            ).ok()?;
            if refused.is_empty() && layouts.is_within_budget(limits) {
                return Some(out);
            }
            self.is_full = true;
        }
        let mut out = Definitions::new();
        let refused = compile_alone(items, callees, context, scratch, &mut out).ok()?;
        refused.is_empty().then_some(out)
    }
}

/// Those of items that have functions too.
#[never_panics]
pub fn own_declarations(items: &[Part<'_>]) -> Vec<(ItemId, Item)> {
    let mut own = Vec::new();
    for item in items {
        if !item.functions.is_empty() {
            for declaration in item.declarations {
                own.push((
                    declaration.id(),
                    Item::from_packed(declaration.id(), declaration.item().clone()),
                ));
            }
        }
    }
    own
}

#[never_panics]
fn compile_in<'a: 'b, 'b, C: Context<'a>>(
    items: &[Part<'_>],
    callees: &[ItemId],
    context: &mut C,
    scope: &mut Scope<'b>,
    layouts: &mut Layouts<'b>,
    scratch: &mut Scratch,
    out: &mut Definitions,
) -> Result<Vec<(usize, Refusal)>, Missing>
    ensures { IfOk result λ refused. All (λ it. it.0 < length items.now) refused }
{
    let closures = closure_signatures(items, callees, context, scope, layouts)?;
    let signatures = signatures_of(callees, &closures, context)?;
    let uncertain = uncertain_callees(callees, &closures, layouts.gave_up(), context)?;
    if layouts.gave_up() {
        layouts.clear();
    }

    let mut refused = Vec::new();
    'items: for index in 0..items.len() {
        let item = items[index];
        let mut refusal = None;

        for function in item.functions {
            if calls_any(function, &uncertain) {
                refusal = Some(Refusal::LargeType);
                continue;
            }
            match compile_function(
                function,
                &signatures,
                context,
                scope,
                layouts,
                scratch,
                &mut out.functions,
            ) {
                Ok(()) => {}
                Err(Error::Refused(reason)) => refusal = Some(reason),
                Err(Error::Missing(missing)) => return Err(missing),
            }
        }
        for declaration in item.declarations {
            let own = own_term(declaration.id());
            load(
                &laid_out_terms(&declaration.item().get(), own.as_slice()),
                context,
                scope,
                layouts,
            )?;
            if layouts.gave_up() || !can_define(&declaration.item().get(), &*layouts, scratch) {
                layouts.clear();
                refusal = Some(Refusal::LargeType);
                continue;
            }
            let outcome = compile_declaration(
                declaration,
                &*layouts,
                scratch,
                &mut out.declarations,
            );
            if let Err(reason) = outcome {
                layouts.clear();
                refusal = Some(reason);
            }
        }

        if let Some(reason) = refusal {
            refused.push((index, reason));
        }
    }
    Ok(refused)
}

#[never_panics]
fn compile_function<'a: 'b, 'b, C: Context<'a>>(
    named: &Named<PackedFunction>,
    signatures: &Signatures<'_>,
    context: &mut C,
    scope: &mut Scope<'b>,
    layouts: &mut Layouts<'b>,
    scratch: &mut Scratch,
    out: &mut Vec<Definition>,
) -> Result<(), Error> {
    let (id, function) = (named.id(), named.item().get());
    load(&function.generics, context, scope, layouts)?;
    if layouts.gave_up() {
        layouts.clear();
        return Err(Error::Refused(Refusal::LargeType));
    }

    let interface = context
        .own_header(id)
        .map_or(Vec::new(), |it| encoding::to_bytes(it));
    let declared = Declaration::new(Symbol::Function(id), named.name().clone(), interface);
    define_loaded(&declared, id, function, &*layouts, signatures, scratch, out)?;
    Ok(())
}

#[never_panics]
fn define_loaded(
    declared: &Declaration,
    id: ItemId,
    function: Function<'_>,
    layouts: &Layouts<'_>,
    signatures: &Signatures<'_>,
    scratch: &mut Scratch,
    out: &mut Vec<Definition>,
) -> Result<(), Refusal> {
    define_function(declared, id, &function, layouts, signatures, scratch, out)
}

/// The signatures of the callees that have no header.
#[never_panics]
fn closure_signatures<'a: 'b, 'b, C: Context<'a>>(
    items: &[Part<'_>],
    callees: &[ItemId],
    context: &mut C,
    scope: &mut Scope<'b>,
    layouts: &mut Layouts<'b>,
) -> Result<Vec<(ItemId, Signature)>, Missing> {
    let mut closures = Vec::new();
    for item in items {
        for own in item.functions {
            if callees.contains(&own.id()) && context.own_header(own.id()).is_none() {
                closures.push((own.id(), own_signature(own, context, scope, layouts)?));
            }
        }
    }
    Ok(closures)
}

#[never_panics]
fn signatures_of<'s, 'a: 's, C: Context<'a>>(
    callees: &[ItemId],
    closures: &'s [(ItemId, Signature)],
    context: &mut C,
) -> Result<Signatures<'s>, Missing> {
    let mut signatures = Signatures::new();
    for callee in callees {
        signatures.insert(*callee, signature_of(*callee, closures, context)?);
    }
    Ok(signatures)
}

#[never_panics]
fn signature_of<'s, 'a: 's, C: Context<'a>>(
    callee: ItemId,
    closures: &'s [(ItemId, Signature)],
    context: &mut C,
) -> Result<&'s Signature, Missing> {
    for closure in closures {
        if closure.0 == callee {
            return Ok(&closure.1);
        }
    }
    Ok(context.header(callee)?.signature())
}

/// The callees whose own code may expect another signature.
#[never_panics]
fn uncertain_callees<'a, C: Context<'a>>(
    callees: &[ItemId],
    closures: &[(ItemId, Signature)],
    closures_gave_up: bool,
    context: &mut C,
) -> Result<Vec<ItemId>, Missing> {
    let mut uncertain = Vec::new();
    for &callee in callees {
        let gave_up = if closures.iter().any(|it| it.0 == callee) {
            closures_gave_up
        } else {
            context.header(callee)?.certain_signature().is_none()
        };
        if gave_up {
            uncertain.push(callee);
        }
    }
    Ok(uncertain)
}

#[never_panics]
fn calls_any(function: &Named<PackedFunction>, callees: &[ItemId]) -> bool {
    if callees.is_empty() {
        return false;
    }
    for callee in x64_backend::generic_callees(&function.item().get()) {
        if callees.contains(&callee) {
            return true;
        }
    }
    false
}

#[never_panics]
fn own_signature<'a: 'b, 'b, C: Context<'a>>(
    named: &Named<PackedFunction>,
    context: &mut C,
    scope: &mut Scope<'b>,
    layouts: &mut Layouts<'b>,
) -> Result<Signature, Missing> {
    let function = named.item().get();
    load(&function.generics, context, scope, layouts)?;
    Ok(Signature::new(function.parameters.clone(), function.result, layouts))
}

#[never_panics]
fn compile_declaration(
    named: &Named<PackedDeclaration>,
    layouts: &Layouts<'_>,
    scratch: &mut Scratch,
    out: &mut Vec<Definition>,
) -> Result<(), Refusal> {
    let (id, declaration) = (named.id(), named.item().get());
    let declared = declare(Symbol::Recipe(id), named);
    define_declaration(&declared, id, &declaration, layouts, scratch, out)
}

/// The linker compares a declaration's bytes, so an object that relied on an old layout doesn't link.
#[never_panics]
pub fn declare(symbol: Symbol, declaration: &Named<PackedDeclaration>) -> Declaration {
    Declaration::new(
        symbol,
        declaration.name().clone(),
        encoding::to_bytes(declaration.item()),
    )
}

/// The declarations that have been read so far. It starts with the items' own closures.
#[derive(Drop)]
struct Scope<'b> {
    items: HashMap<u64, &'b Item>,
    limits: CompilationConfig,
}

impl<'b> Scope<'b> {
    #[never_panics]
    fn new(own: &'b [(ItemId, Item)], limits: CompilationConfig) -> Self {
        let mut items = HashMap::new();
        for closure in own {
            items.insert(closure.0.to_bits(), &closure.1);
        }
        Scope { items, limits }
    }
}

/// A scope that asks the context for each declaration that it lacks.
struct Asking<'s, 'a, 'b, C> {
    scope: &'s mut Scope<'b>,
    context: &'s mut C,
    given: PhantomData<&'a Item>,
}

/// A derive would bound every parameter.
impl<'s, 'a, 'b, C> Drop for Asking<'s, 'a, 'b, C> {
    fn drop(&mut self);
}

impl<'s, 'a: 'b, 'b, C: Context<'a>> Items<'b> for Asking<'s, 'a, 'b, C> {
    fn get(&mut self, id: ItemId) -> Option<&'b Item>
        total_if { (it : _) (id : _) → C-Items.get-total_if this-call it id }
        panics_only_if { bounds-panic }
    {
        if let Some(item) = self.scope.items.get(&id.to_bits()) {
            return Some(*item);
        }
        let item = self.context.get(id)?;
        self.scope.items.insert(id.to_bits(), item);
        Some(item)
    }

    fn limits(&self) -> CompilationConfig
        total_if { ⊤ }
        panics_only_if { bounds-panic }
    {
        self.scope.limits
    }
}

#[never_panics]
fn load<'a: 'b, 'b, C: Context<'a>>(
    generics: &Generics<'_>,
    context: &mut C,
    scope: &mut Scope<'b>,
    layouts: &mut Layouts<'b>,
) -> Result<(), Missing> {
    let mut asking = Asking {
        scope,
        context,
        given: PhantomData,
    };
    layouts.load(generics, &mut asking)
}
