// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles a whole function: first its body, and then the prologue that the body turned out to need.

ghost { from Rattle.assembler.specs.Labels use IsComplete };
ghost { from Rattle.limits.specs.TheConstants use MAX_OFFSET };
ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.mir.specs.Items use enter };
ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost { from Rattle.recipes.specs.Slots use is_plain, slot_count };
ghost { from Rattle.x64_backend.specs.Compiled use CompilesEntry, HaveShapes, IsCompiled };
ghost { from Rattle.x64_backend.specs.Frames.Tables use Suit };
ghost { from Rattle.x64_refinement.specs.Internal.Layouts use shapes_of };
ghost { from RattleLanguage.Options use is_some };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Results use IfOk, OnOk };
ghost { from std.List use map };

use crate::codegen::{Codegen, Way};
use crate::generic::{OwnTable, needs};
use crate::refusal::Refusal;
use crate::scopes::Scopes;
use crate::scopes::table::{ScopeTables, room_for, with_scopes};
use crate::scratch::{Buffers, Scratch};
use crate::signature::Signatures;
use crate::statement::pairs::{are_all_small, placed_in};
use crate::statement::variants::{key_for, names_gaps};
use assembler::{Assembler, Instruction};
use base::ItemId;
use layout::Layouts;
use limits::MAX_OFFSET;
use mir::{Body, Entry, Function, List, Place, Ty};
use object::Code;
use recipes::Slots;

#[derive(Drop)]
pub struct Compiled {
    pub code: Code,
    /// What the code reads from the function's table. If that takes steps, it needs a recipe.
    pub slots: Slots,
}

/// Compiles one function, once for all its generic arguments.
///
/// With `proved_only`, this refuses any part of MIR that the backend's proof doesn't cover yet.
pub fn compile<'a>(
    id: ItemId,
    function: &'a Function<'a>,
    layouts: &'a Layouts<'a>,
    signatures: &'a Signatures<'a>,
    proved_only: bool,
    scratch: &mut Scratch,
) -> Result<Compiled, Refusal>
    ensures is_compiled {
        IfOk result λ it.
          proved_only ≡ true
          → IsCompiled id function.now layouts.now it.code it.slots signatures.now
    }
    ensures has_bytes { IfOk result λ it. 0 < length it.code.bytes }
{
    // Few functions need room, so only one that fails without is searched for it.
    let is_small = are_all_small(function, layouts);
    let placed = if is_small {
        Vec::new()
    } else {
        placed_in(function, layouts)
    };
    let mut way = Way {
        room: 0,
        key: None,
        placed: &placed,
        is_small,
    };
    if names_gaps(&function.generics, layouts) {
        way.key = key_for(function);
    }
    match compile_with(id, function, layouts, signatures, proved_only, way, scratch) {
        Err(Refusal::Unsupported) => way.room = room_for(function, layouts)?,
        other => return other,
    }

    way.placed = &[];
    if way.room > 0 && way.key.is_some() {
        match compile_with(id, function, layouts, signatures, proved_only, way, scratch) {
            Err(Refusal::Unsupported) => {}
            other => return other,
        }
    }
    way.key = None;
    compile_with(id, function, layouts, signatures, proved_only, way, scratch)
}

fn compile_with<'a>(
    id: ItemId,
    function: &'a Function<'a>,
    layouts: &'a Layouts<'a>,
    signatures: &'a Signatures<'a>,
    proved_only: bool,
    way: Way<'_>,
    scratch: &mut Scratch,
) -> Result<Compiled, Refusal>
    ensures is_compiled {
        IfOk result λ it.
          proved_only ≡ true
          → IsCompiled id function.now layouts.now it.code it.slots signatures.now
    }
    ensures has_bytes { IfOk result λ it. 0 < length it.code.bytes }
{
    let always_starts = can_start(function, layouts);
    let parameters = count_parameters(function, always_starts)?;

    let table = first_table(function, layouts, way, scratch)?;

    let Buffers {
        body,
        prologue,
        homes,
        mut scopes,
    } = scratch.take();
    let mut codegen = Codegen::new(
        id,
        function,
        layouts,
        signatures,
        proved_only,
        body,
        homes,
        way,
        table,
    )?;

    // This checks that the result's type has a `Repr`.
    codegen.repr(function.result);

    codegen.enter(&mut scopes, &function.entry, function.body.clone())?;
    codegen.emit(Instruction::Ud2);

    let has_steps = codegen.has_steps();
    let body = codegen.begin_prologue(prologue, always_starts);
    let instantiates = codegen.prologue(id, parameters)?;

    let Ok(code) = codegen.asm.finish_before(&body) else {
        return Err(Refusal::LargeCode);
    };

    // Its relocations are inside it, which the proof that it isn't empty needs.
    code.relocations();

    let last = keep_buffers(codegen, body, scopes, scratch);
    let slots = with_scopes(last)?;
    check_slots(function, layouts, &slots, instantiates, has_steps)?;
    Ok(Compiled { code, slots })
}

fn first_table(
    function: &Function<'_>,
    layouts: &Layouts<'_>,
    way: Way<'_>,
    scratch: &mut Scratch,
) -> Result<OwnTable, Refusal> {
    let mut slots = scratch.take_slots();
    slots.start(&function.generics)?;

    if !way.is_small {
        needs::request_locals(function, layouts, &mut slots)?;
    }

    // A generic function passes its table to each of its scopes.
    let is_read = way.room > 0 && function.generics.parameter_count > 0;
    Ok(OwnTable {
        is_read,
        slots,
        scoped: ScopeTables::new(),
    })
}

/// The prologue was written for slots like these.
fn check_slots(
    function: &Function<'_>,
    layouts: &Layouts<'_>,
    slots: &Slots,
    instantiates: bool,
    has_steps: bool,
) -> Result<(), Refusal>
    ensures suit { OnOk result (instantiates ≡ true → Suit function.now layouts.now slots.now) }
    ensures order {
        OnOk result (is_plain slots.now ≡ true → function.now.generics.parameter_count ≡ 0)
    }
    ensures steps { OnOk result (ltb 0 (slot_count slots.now) ≡ has_steps) }
{
    if slots.is_plain() && function.generics.parameter_count > 0 {
        return Err(Refusal::IllTyped);
    }
    if slots.has_steps() != has_steps {
        return Err(Refusal::IllTyped);
    }
    if instantiates && !needs::suit(function, layouts, slots) {
        return Err(Refusal::IllTyped);
    }
    Ok(())
}

fn count_parameters(function: &Function<'_>, always_starts: bool) -> Result<u32, Refusal>
    ensures count { IfOk result λ it. it ≡ length function.now.parameters }
    ensures fits { IfOk result λ it. 16 * it ≤ MAX_OFFSET }
    ensures starts {
        OnOk result (function.now.generics.parameter_count ≡ 0 → always_starts ≡ true)
    }
{
    if !always_starts && function.generics.parameter_count == 0 {
        return Err(Refusal::LargeType);
    }

    let count = function.parameters.len();
    if count > MAX_OFFSET as usize / 16 {
        return Err(Refusal::LargeFrame);
    }
    Ok(count as u32)
}

fn keep_buffers(
    codegen: Codegen<'_>,
    body: Assembler,
    scopes: Scopes,
    scratch: &mut Scratch,
) -> OwnTable
    ensures { result ≡ codegen.table }
{
    let Codegen {
        asm: prologue,
        frame,
        table,
        ..
    } = codegen;
    scratch.put_back(Buffers {
        body,
        prologue,
        homes: frame.into_homes(),
        scopes,
    });

    table
}

impl<'a> Codegen<'a> {
    fn enter(
        &mut self,
        scopes: &mut Scopes,
        entry: &Entry<'_>,
        body: Body<'_>,
    ) -> Result<(), Refusal>
        requires outermost { scopes.old ≡ ([], []) }
        requires no_label { IsComplete self.old.asm × (self.old.resume_points ≡ []) }
        ensures complete { OnOk result (IsComplete self.new.asm) }
        ensures compiles {
            OnOk result (
              (f : Mir.Function)
              → CompilesEntry
                  (enter entry.now (record f { body = body_of body }))
                  self.old self.new)
        }
    {
        match entry {
            Entry::Start => self.body(scopes, body)?,
            Entry::Resume(tag, local, labels) => {
                self.coroutine(scopes, copy_place(tag), *local, *labels, body)?
            }
        }
        Ok(())
    }

    fn has_steps(&self) -> bool
        ensures { result ≡ ltb 0 (slot_count self.now.table.slots) }
    {
        self.table.slots.has_steps()
    }

    /// Starts on a second assembler, and gives back the body's.
    fn begin_prologue(&mut self, asm: Assembler, always_starts: bool) -> Assembler
        ensures rest {
            self.new ≡ record self.old { asm = asm; table.is_read = self.new.table.is_read }
        }
        ensures body { result ≡ self.old.asm }
        ensures tables {
            self.new.table.is_read ≡ false
            → (self.old.table.is_read ≡ false) × (always_starts ≡ true)
        }
    {
        // Building the tables is how the code finds out whether it can start.
        self.table.is_read |= !always_starts;
        std::mem::replace(&mut self.asm, asm)
    }
}

pub(crate) fn copy_place<'a>(place: &Place<'a>) -> Place<'a>
    ensures { result ≡ place.now }
{
    Place {
        pointer: place.pointer,
        ty: place.ty,
        projections: place.projections.clone(),
    }
}

/// Whether every term has a value and every local a layout, whatever the generic arguments. A
/// function with no generic parameters has to pass this before it is compiled.
pub fn can_start(function: &Function<'_>, layouts: &Layouts<'_>) -> bool
    ensures {
        result ≡ true
        → ((shapes_of layouts.now).terms_have_values ≡ true)
          × (is_some ((shapes_of layouts.now).shape (ty_of function.now.result)) ≡ true)
          × HaveShapes (shapes_of layouts.now) (map ty_of function.now.parameters)
          × HaveShapes (shapes_of layouts.now) (map ty_of function.now.variables)
    }
{
    layouts.terms_have_values()
        && has_shape(function.result, layouts)
        && have_shapes(function.parameters.clone(), layouts)
        && have_shapes(function.variables.clone(), layouts)
}

fn have_shapes(mut types: List<'_, Ty>, layouts: &Layouts<'_>) -> bool
    ensures { result ≡ true → HaveShapes (shapes_of layouts.now) (map ty_of types) }
{
    while let Some(ty) = types.next() {
        if !has_shape(ty, layouts) {
            return false;
        }
    }
    true
}

#[inline(always)]
pub(crate) fn has_shape(ty: Ty, layouts: &Layouts<'_>) -> bool
    ensures { result ≡ true → is_some ((shapes_of layouts.now).shape (ty_of ty)) ≡ true }
{
    match ty {
        Ty::Term(_) => layouts.size(ty).is_some(),
        _ => true,
    }
}
