// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiling some of one crate's items, with no other crate's bodies.

ghost { from Rattle.codegen.specs.Internal.Code use IsOtherThan };
ghost { from Rattle.codegen.specs.Internal.Definitions use HasEach, Puts };
ghost {
  from Rattle.codegen.specs.Internal.Index use
    AreLayoutsOf, AreRecorded, AreRightFor, AssumesMore, HasCodeOrNone, HasCompiled, HasCrate,
    HasDeclaration, IsKnownTo, StaysRight
};
ghost { from Rattle.codegen.specs.Internal.Pieces use IsDraft, IsPiece };
ghost { from Rattle.codegen.specs.Internal.Reading use ReadsMore, read_by };
ghost { from Rattle.mir.specs.Items use generics_of };
ghost { from RattleLemmas.Results use IfOk };

use crate::callees::{Neighbors, all_callees, own_headers};
use crate::code::compile_function;
use crate::code::optimize::{NoBackend, ProvedBackend};
use crate::code::uncompiled::record_uncompiled;
use crate::convention::{Callee, Convention, record_callees, record_own};
use crate::define::{can_compile, can_define, laid_out_terms, own_term};
use crate::draft::{Draft, Wanted};
use crate::output::{Output, put_declaration, put_function, put_missing};
use crate::reader::Reader;
use crate::{BuildError, Declarations, Named, Piece, Scratch, Unit};
use layout::Layouts;
use mir::{Function, Generics, PackedDeclaration, PackedFunction};
use object::{Declaration, Symbol};
use std::sync::Arc;
use x64_backend::{Refusal, Signatures};

/// The piece records whatever it takes from `neighbors`, so they needn't be trusted. Keep a unit to a few
/// hundred items, since lookups within it are linear.
///
/// A function that the backend's proof doesn't cover is an error, even if nothing calls it.
#[never_panics]
pub fn compile_piece<level l, N: Neighbors>(unit: &Unit, neighbors: &N) -> Result<Piece, BuildError>
where
    l >= 1,
    logic l
    ensures { IfOk result IsPiece }
{
    let copy = Unit::new(unit.functions().to_vec(), unit.declarations().to_vec());
    let (mut backend, mut scratch) = (NoBackend, Scratch::new());
    let piece = compile_piece_with(Arc::new(copy), neighbors, &mut backend, &mut scratch)?;
    if let Some(first) = piece.origin().uncompiled().first() {
        return Err(BuildError::refused(first.name(), *first.item()));
    }
    Ok(piece)
}

/// For a build with no verdict to find that a function has no code.
#[never_panics]
pub fn check_compiled(piece: &Piece) -> Result<(), BuildError> {
    match piece.origin().uncompiled().first() {
        Some(first) => Err(BuildError::refused(first.name(), *first.item())),
        None => Ok(()),
    }
}

/// Like [`compile_piece`], for optimized MIR. Each function is offered to `backend` first.
///
/// A function that no backend's proof covers gets no code, which is an error only if the program has it.
#[never_panics]
pub fn compile_piece_with<level l, N: Neighbors, B: ProvedBackend>(
    unit: Arc<Unit>,
    neighbors: &N,
    backend: &mut B,
    scratch: &mut Scratch,
) -> Result<Piece, BuildError>
where
    l >= 1,
    logic l
    ensures { IfOk result IsPiece }
{
    let draft = draft_piece(unit, neighbors, backend, scratch)?;
    Ok(draft.finish(&Wanted::all()))
}

/// The same, for a whole program, which needs only some of the thunks and recipes.
#[never_panics]
pub fn draft_piece<level l, N: Neighbors, B: ProvedBackend>(
    unit: Arc<Unit>,
    neighbors: &N,
    backend: &mut B,
    scratch: &mut Scratch,
) -> Result<Draft, BuildError>
where
    l >= 1,
    logic l
    ensures { IfOk result IsDraft }
{
    let (callees, declarations) = (neighbors.callees(&unit), neighbors.declarations());
    let own = own_headers(&unit, callees, declarations, neighbors)?;
    let all = all_callees(callees, own.as_slice(), neighbors);
    let draft = compile_unit(unit, all.as_slice(), declarations, backend, scratch)?;
    check_agreement(draft.conventions.as_slice(), all.len())?;
    Ok(draft)
}

/// The callees' conventions come first, and then those of the piece's own functions. One function's two
/// can differ if a type is at one of layout's limits.
#[never_panics]
fn check_agreement(conventions: &[Named<Convention>], callees: usize) -> Result<(), BuildError>
    requires { callees ≤ length conventions.now }
{
    let (assumed, own) = conventions.split_at(callees);
    for function in own {
        if contradicts(assumed, function) {
            return Err(BuildError::TypeTooLarge(function.name().clone()));
        }
    }
    Ok(())
}

#[never_panics]
fn contradicts(assumed: &[Named<Convention>], own: &Named<Convention>) -> bool {
    for callee in assumed {
        if callee.id() == own.id() && !callee.item().is_same(own.item()) {
            return true;
        }
    }
    false
}

#[never_panics]
fn compile_unit<B: ProvedBackend>(
    unit: Arc<Unit>,
    callees: &[Callee<'_>],
    declarations: &Declarations,
    backend: &mut B,
    scratch: &mut Scratch,
) -> Result<Draft, BuildError>
    ensures drafts { IfOk result IsDraft }
    ensures counted { IfOk result (λ it. length callees.now ≤ length it.conventions) }
{
    let mut reader = Reader::new(declarations);
    let mut conventions = Vec::with_capacity(callees.len());
    let mut uncompiled = Vec::new();
    let mut output = Output::with_capacity(unit.functions().len());
    define_unit(
        &unit,
        callees,
        backend,
        &mut reader,
        &mut conventions,
        &mut uncompiled,
        scratch,
        &mut output,
    )?;

    Ok(Draft {
        limits: reader.assumed_limits(),
        unit,
        declarations: reader.assumed(),
        conventions,
        uncompiled,
        output,
    })
}

#[never_panics]
fn define_unit<B: ProvedBackend>(
    unit: &Unit,
    callees: &[Callee<'_>],
    backend: &mut B,
    reader: &mut Reader<'_>,
    conventions: &mut Vec<Named<Convention>>,
    uncompiled: &mut Vec<Named<Refusal>>,
    scratch: &mut Scratch,
    out: &mut Output,
) -> Result<(), BuildError>
    ensures puts {
        IfOk result (λ _.
          Puts out.old out.new
            (HasCrate (read_by reader.new) conventions.new uncompiled.new unit.now))
    }
    ensures counted { IfOk result (λ _. length callees.now ≤ length conventions.new) }
{
    define_functions(
        unit.functions(),
        callees,
        backend,
        reader,
        conventions,
        uncompiled,
        scratch,
        out,
    )?;
    define_declarations(unit.declarations(), reader, scratch, out)?;
    Ok(())
}

#[never_panics]
fn define_functions<'a, B: ProvedBackend>(
    functions: &[Named<PackedFunction>],
    callees: &[Callee<'_>],
    backend: &mut B,
    reader: &mut Reader<'a>,
    conventions: &mut Vec<Named<Convention>>,
    uncompiled: &mut Vec<Named<Refusal>>,
    scratch: &mut Scratch,
    out: &mut Output,
) -> Result<(), BuildError>
    ensures puts {
        IfOk result (λ _. Puts out.old out.new (
          HasEach
            (HasCompiled (read_by reader.new) conventions.new uncompiled.new)
            functions.now))
    }
    ensures counted { IfOk result (λ _. length callees.now ≤ length conventions.new) }
{
    let signatures = record_callees(callees, conventions);
    let mut layouts: Layouts<'a> = Layouts::with_capacity(0);
    for named in functions {
        add_function(
            named,
            &signatures,
            backend,
            reader,
            &mut layouts,
            conventions,
            uncompiled,
            scratch,
            out,
        )?;
    }
    Ok(())
}

#[never_panics]
fn add_function<'a, B: ProvedBackend>(
    named: &Named<PackedFunction>,
    signatures: &Signatures<'_>,
    backend: &mut B,
    reader: &mut Reader<'a>,
    layouts: &mut Layouts<'a>,
    conventions: &mut Vec<Named<Convention>>,
    uncompiled: &mut Vec<Named<Refusal>>,
    scratch: &mut Scratch,
    out: &mut Output,
) -> Result<(), BuildError>
    requires recorded { AreRecorded conventions.old signatures.now }
    requires right { AreRightFor (read_by reader.old) layouts.old }
    ensures reads { IfOk result (λ _. ReadsMore reader.old reader.new) }
    ensures keeps {
        IfOk result (λ _. AssumesMore IsKnownTo conventions.old conventions.new)
    }
    ensures lists_more {
        IfOk result (λ _. AssumesMore IsOtherThan uncompiled.old uncompiled.new)
    }
    ensures right { IfOk result (λ _. AreRightFor (read_by reader.new) layouts.new) }
    ensures adds {
        IfOk result (λ _.
          Puts out.old out.new
            (HasCompiled (read_by reader.new) conventions.new uncompiled.new named.now))
    }
    ensures longer {
        IfOk result (λ _. length conventions.old ≤ length conventions.new)
    }
{
    let function = named.item().get();
    load(&function.generics, reader, layouts)?;
    add_code(
        named,
        &function,
        &*layouts,
        signatures,
        backend,
        conventions,
        uncompiled,
        scratch,
        out,
    )?;
    Ok(())
}

#[never_panics]
fn add_code<B: ProvedBackend>(
    named: &Named<PackedFunction>,
    function: &Function<'_>,
    layouts: &Layouts<'_>,
    signatures: &Signatures<'_>,
    backend: &mut B,
    conventions: &mut Vec<Named<Convention>>,
    uncompiled: &mut Vec<Named<Refusal>>,
    scratch: &mut Scratch,
    out: &mut Output,
) -> Result<(), BuildError>
    requires { AreRecorded conventions.old signatures.now }
    ensures keeps {
        IfOk result (λ _. AssumesMore IsKnownTo conventions.old conventions.new)
    }
    ensures lists_more {
        IfOk result (λ _. AssumesMore IsOtherThan uncompiled.old uncompiled.new)
    }
    ensures adds {
        IfOk result (λ _. Puts out.old out.new (
          HasCodeOrNone conventions.new uncompiled.new named.now.id function.now
            layouts.now))
    }
    ensures longer {
        IfOk result (λ _. length conventions.old ≤ length conventions.new)
    }
{
    if !can_compile(function, layouts) {
        return Err(BuildError::TypeTooLarge(named.name().clone()));
    }

    let id = named.id();
    record_own(named, function, layouts, conventions);
    let compiled = match compile_function(id, function, layouts, signatures, backend, scratch) {
        Ok(compiled) => compiled,
        Err(Refusal::IllTyped) => {
            return Err(BuildError::refused(named.name(), Refusal::IllTyped));
        }
        Err(Refusal::MissingSignature) => {
            return Err(BuildError::refused(named.name(), Refusal::MissingSignature));
        }
        Err(refusal) => {
            record_uncompiled(id, named.name(), refusal, uncompiled);
            put_missing(&without_interface(named), id, out);
            return Ok(());
        }
    };
    let put = put_function(
        &without_interface(named),
        id,
        function,
        layouts,
        compiled,
        scratch,
        out,
    );
    match put {
        Ok(()) => Ok(()),
        Err(refusal) => Err(BuildError::refused(named.name(), refusal)),
    }
}

#[never_panics]
fn define_declarations<'a>(
    declarations: &[Named<PackedDeclaration>],
    reader: &mut Reader<'a>,
    scratch: &mut Scratch,
    out: &mut Output,
) -> Result<(), BuildError>
    ensures reads { IfOk result (λ _. ReadsMore reader.old reader.new) }
    ensures adds {
        IfOk result (λ _.
          Puts out.old out.new (HasEach (HasDeclaration (read_by reader.new)) declarations.now))
    }
{
    let mut layouts: Layouts<'a> = Layouts::with_capacity(0);
    for named in declarations {
        add_declaration(named, reader, &mut layouts, scratch, out)?;
    }
    Ok(())
}

#[never_panics]
fn add_declaration<'a>(
    named: &Named<PackedDeclaration>,
    reader: &mut Reader<'a>,
    layouts: &mut Layouts<'a>,
    scratch: &mut Scratch,
    out: &mut Output,
) -> Result<(), BuildError>
    requires { AreRightFor (read_by reader.old) layouts.old }
    ensures reads { IfOk result (λ _. ReadsMore reader.old reader.new) }
    ensures right { IfOk result (λ _. AreRightFor (read_by reader.new) layouts.new) }
    ensures adds {
        IfOk result (λ _. Puts out.old out.new (HasDeclaration (read_by reader.new) named.now))
    }
{
    let id = named.id();
    let declaration = named.item().get();

    let own = own_term(id);
    load(
        &laid_out_terms(&declaration, own.as_slice()),
        reader,
        layouts,
    )?;
    if !can_define(&declaration, layouts, scratch) {
        return Err(BuildError::TypeTooLarge(named.name().clone()));
    }
    let declared = without_interface(named);
    let put = put_declaration(&declared, id, &declaration, &*layouts, scratch, out);
    match put {
        Ok(()) => Ok(()),
        Err(refusal) => Err(BuildError::refused(named.name(), refusal)),
    }
}

/// Moves on to another item, and keeps the types that are laid out.
#[never_panics]
fn load<'a>(
    generics: &Generics<'_>,
    reader: &mut Reader<'a>,
    layouts: &mut Layouts<'a>,
) -> Result<(), BuildError>
    requires { AreRightFor (read_by reader.old) layouts.old }
    ensures reads { IfOk result (λ _. ReadsMore reader.old reader.new) }
    ensures right { IfOk result (λ _. AreRightFor (read_by reader.new) layouts.new) }
    ensures terms {
        IfOk result (λ _. AreLayoutsOf (read_by reader.new) (generics_of generics.now) layouts.new)
    }
{
    restart_if_spent(layouts);

    match layouts.load(generics, reader) {
        Ok(()) => Ok(()),
        Err(missing) => Err(BuildError::Missing(missing.0)),
    }
}

/// What it laid out for a type that it gave up on is of little use to the next item.
#[never_panics]
fn restart_if_spent(layouts: &mut Layouts<'_>)
    ensures { StaysRight layouts.old layouts.new }
{
    if layouts.gave_up() {
        layouts.clear();
    }
}

/// An [`Origin`] says what the code assumes, so the linker has nothing to compare.
#[never_panics]
fn without_interface<T>(named: &Named<T>) -> Declaration {
    Declaration::new(
        Symbol::Function(named.id()),
        named.name().clone(),
        Vec::new(),
    )
}
