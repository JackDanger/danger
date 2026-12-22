// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lowers a generic function once, for all its generic arguments.
//!
//! A type is *open* if only a table knows its layout. A local of an open type lives in a buffer, which a
//! wrapper outside Mid sets aside. A statement that involves no open type is lowered as in any
//! other function.

mod access;
mod aggregate;
mod assign;
mod borrows;
mod buffers;
mod call;
mod chains;
mod closed;
mod copy;
mod frame;
mod fuse;
pub(crate) mod hints;
mod intrinsic;
pub(crate) mod leaves;
mod place;
mod receive;
mod returns;
mod room;
mod scalar;
mod slots;
pub(crate) mod spots;
mod tag;
mod taking;
pub(crate) mod wrapper;

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.types use Cond, Operand as Word, Test-Type as Test };
ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.mir.specs.Size use body_size };
ghost { from Rattle.o3_graph.specs.Halves use Lowers };
ghost { from Rattle.o3_graph.specs.Meaning use place_of };
ghost { from Rattle.o3_interface.specs.Names use stack_words };
ghost { from Rattle.recipes.specs.Slots use is_plain };
ghost { from Rattle.to_mid.specs.Internal.Asking use AreMore };
ghost { from Rattle.to_mid.specs.Internal.Calls use AreNumbered, IsInOrder };
ghost {
  from Rattle.to_mid.specs.Internal.Calls.Parameters use
    DeclaresShared, HasSharedRows, ReceivesOrLends, TakesFirst
};
ghost { from Rattle.to_mid.specs.Internal.Calls.Usable use CanGive, CanSend };
ghost { from Rattle.to_mid.specs.Internal.Code use Writes };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Calls, HasNoCode, HoldsFrame, IsSet as IsSet_, IsSound, Knows, OnlyMoves, Stays, named_by,
    unlisted
};
ghost { from Rattle.to_mid.specs.Internal.Shaped use AreSmall, HasLayout, HaveRoom, IsShaped };
ghost { from Rattle.to_mid.specs.Internal.Shared.Chains use IsOpenTerm, closed_type, is_open_at };
ghost { from Rattle.to_mid.specs.Internal.Shared.Entry use HasParts, SetsTable };
ghost { from Rattle.to_mid.specs.Internal.Shared.Frames use ListsOpenTerms };
ghost { from Rattle.to_mid.specs.Internal.Shared.Hints use HasHints };
ghost { from Rattle.to_mid.specs.Internal.Shared.Open use IsOpenOperand, is_fixed };
ghost { from Rattle.to_mid.specs.Internal.Shared.Routing use is_open };
ghost {
  from Rattle.to_mid.specs.Internal.Shared.Wrapping use
    AreLight, CanArrive, Wraps, sets_nothing_aside
};
ghost { from Rattle.to_mid.types use function-Lowered as Lowered };
ghost { from RattleLanguage.Options use is_some };
ghost { from RattleLemmas.Results use IfOk };
ghost { from RattleLemmas.Tests use IsFalse, IsTrue };
ghost { from native.List use get_elem? as slice_get };
ghost { from std.List use map };

use crate::builder::{Builder, Word, number, test, word};
use crate::call::arguments::Parameters;
use crate::call::convention::{DESCRIPTOR, Locations, RESULT_ADDRESS, Slots, result_locations};
use crate::call::{callees, parameters};
use crate::function::names::as_local;
use crate::function::{Lowered, Lowering, local_types};
use crate::loans::Loan;
use crate::place::pieces::Zone;
use crate::place::{pieces, unread};
use crate::{Declined, coroutine, generic};
use base::ItemId;
use buffers::Buffers;
use frame::Frame;
use hints::Hints;
use ids::{At, Class};
use layout::Layouts;
use machine::Width;
use mid::{Cond, Reg, Term};
use mir::{Function, Local, Operand, TermIndex, Ty};
use o3_graph::Target;
use object::Code;
pub(crate) use slots::slots_with_locals;
use slots::{offsets_of, offsets_of_chains};
use wrapper::{Chain, TABLE_OFFSET, Wrapper};
use x64_backend::{Passing, Signatures};

/// What the pass knows of open locals. To `Lowering`, each of them has the type `()`.
#[derive(Drop)]
pub struct Shared {
    /// Otherwise nothing is open, and the other fields mean nothing.
    pub(crate) is_generic: bool,
    types: Vec<Ty>,
    returns: Ty,
    frame: Frame,

    /// The loans from before the result was built in its place.
    returning: Option<Vec<Loan>>,
    /// The locals that are always in their buffers.
    fixed: Vec<bool>,
    /// Whether the local that this statement defines borrows.
    is_borrowing: bool,
}

/// Like `lower`, for a function with generic parameters.
pub fn lower_shared<'a, level l>(
    id: ItemId,
    function: &'a Function<'a>,
    layouts: &'a Layouts<'a>,
    signatures: &'a Signatures<'a>,
) -> Result<Lowered, Declined>
where
    l >= 1,
    logic l
    requires generic { 0 < function.now.generics.parameter_count }
    requires small { AreSmall layouts.now (function.now.parameters ++ function.now.variables) }
    requires few { length (function.now.parameters ++ function.now.variables) < 2 ^ 32 }
    ensures {
        (lowered : Lowered)
        → result ≡ Ok lowered
        → Lowers id function.now layouts.now signatures.now lowered.graph lowered.wrapper
            lowered.slots
    }
{
    hooks::lowering(&id, function);
    let types = local_types(function);
    let chains = chains::find(layouts, function);
    let Some(buffers) = Buffers::new(open_terms(layouts, &types)) else {
        return Err(Declined::ManyOpen);
    };
    if !chains::are_few(&chains) {
        return Err(Declined::ManyOpen);
    }
    let mut pass = Lowering {
        out: Builder::new(),
        layouts,
        signatures,
        generics: &function.generics,
        types: closed_types(layouts, &types),
        homes: Vec::new(),
        reserved: 0,
        exits: Vec::new(),
        resume_points: Vec::new(),
        result_address: None,
        table: None,
        slots: slots_with_locals(layouts, function, &types)?,
        owned: Vec::new(),
        loans: Vec::new(),
        given: Vec::new(),
        unread: unread::none(types.len()),
        lent: Vec::new(),
        roots: Vec::new(),
        mirrors: Vec::new(),
        zone: Zone::without_room(Reg { id: 0 }),
        ceding: Vec::new(),
    };
    let plan = o3_homes::plain(&pieces::cuts(layouts, &pass.types));
    pass.zone = Zone::without_room(pieces::reserve(&mut pass.out, layouts, &pass.types));
    pass.homes = pieces::new_locals(&mut pass.out, layouts, &pass.types, &plan.spots, pass.zone);
    let frame = Frame::new(pass.out.fresh(Class::Int), buffers, chains);
    pass.reserved = pass.out.next_register().id;
    let (mut hints, fixed) = borrows::find(function, &types, layouts);
    let mut shared = Shared {
        is_generic: true,
        frame,
        fixed,
        returning: None,
        is_borrowing: false,
        types,
        returns: function.result,
    };

    let parameters = shared.function(&mut pass, &mut hints, id, function);
    let Shared { frame, .. } = shared;
    let Lowering { out, mut slots, .. } = pass;
    if let Some(reason) = out.declined {
        return Err(reason);
    }

    if wrapper::stack_words(parameters.locations.as_slice()) >= u8::MAX as u64 {
        return Err(Declined::ManyWords);
    }
    if !wrapper::are_in_scope(frame.chains.as_slice(), &function.generics) {
        return Err(Declined::IllTyped);
    }
    let wrapper = wrap(id, parameters.locations.as_slice(), frame, &mut slots)?;
    let graph = out.finish(&parameters.registers);
    if callees::has_long_row(&graph) {
        return Err(Declined::ManyWords);
    }
    Ok(Lowered {
        graph,
        wrapper,
        slots,
        refused_plan: false,
    })
}

/// Nothing, if the body needs no room.
fn wrap(
    id: ItemId,
    locations: &[At],
    frame: Frame,
    slots: &mut tables::Slots,
) -> Result<Code, Declined>
    requires places {
        let places = map place_of locations.now in CanArrive places × (stack_words places < 256)
    }
    requires numbered { AreNumbered locations.now }
    requires chains { AreLight frame.chains }
    requires generic { is_plain slots.old ≡ false }
    ensures more { AreMore slots.old slots.new }
    ensures none { sets_nothing_aside frame ≡ true → slots.new ≡ slots.old }
    ensures value { IfOk result (Wraps id (map place_of locations.now) frame slots.new) }
{
    if frame.is_empty() {
        return Ok(Code::new(Vec::new(), Vec::new()));
    }

    let buffers = offsets_of(slots, &frame.buffers.terms)?;
    let chains = offsets_of_chains(slots, &frame.chains)?;
    let wrapper = Wrapper {
        id,
        has_steps: slots.has_steps(),
        saved: wrapper::saved(locations),
        stack_words: wrapper::stack_words(locations) as u32,
        buffers,
        chains,
    };
    Ok(wrapper::code(&wrapper))
}

fn add_rows(out: &mut Builder, parameters: &[At], results: &[At])
    requires first { out.old.graph.callees ≡ [] }
    requires sound { IsSound out.old }
    requires places { CanSend parameters.now × CanGive results.now }
    ensures value { Writes out.old out.new (HasSharedRows parameters.now results.now) }
    ensures exists { Calls out.old out.new }
{
    callees::callee(out, Target::Code, parameters, results);
}

fn open_term(layouts: &Layouts<'_>, ty: Ty) -> Option<TermIndex>
    ensures value { IsOpenTerm layouts.now ty result }
    ensures sized { result ≡ None → HasLayout layouts.now ty }
{
    let Ty::Term(term) = ty else {
        return None;
    };
    if layouts.shape(ty).is_none() {
        Some(term)
    } else {
        None
    }
}

fn open_terms(layouts: &Layouts<'_>, tys: &[Ty]) -> Vec<Option<TermIndex>>
    ensures value { ListsOpenTerms layouts.now tys.now result }
    ensures count { length result ≡ length tys.now }
    ensures listed { unlisted layouts.now tys.now result ≡ 0 }
{
    let mut terms = Vec::new();
    for &ty in tys {
        terms.push(open_term(layouts, ty));
    }
    terms
}

fn closed_types(layouts: &Layouts<'_>, tys: &[Ty]) -> Vec<Ty>
    ensures value { result ≡ map (closed_type layouts.now) tys.now }
    ensures sized { AreSmall layouts.now tys.now → HaveRoom layouts.now result }
{
    let mut closed = Vec::new();
    for &ty in tys {
        closed.push(closed_type(layouts, ty));
    }
    closed
}

fn closed_type(layouts: &Layouts<'_>, ty: Ty) -> Ty
    ensures value { result ≡ closed_type layouts.now ty }
    ensures sized { HasLayout layouts.now result }
{
    match open_term(layouts, ty) {
        Some(_) => Ty::Unit,
        None => ty,
    }
}

fn equals(value: Word, bits: u64) -> mid::Test
    ensures { result ≡ Test.Int Cond.Eq Width.W64 value (Word.Imm bits) }
{
    test(Cond::Eq, Width::W64, value, number(bits))
}

impl Shared {
    /// For a function with no generic parameters.
    pub(crate) fn none() -> Shared
        ensures { (result.is_generic ≡ false) × (result.returning ≡ None) }
    {
        Shared {
            is_generic: false,
            types: Vec::new(),
            returns: Ty::Unit,
            frame: Frame::new(Reg { id: 0 }, Buffers::none(), Vec::new()),
            returning: None,
            is_borrowing: false,
            fixed: Vec::new(),
        }
    }

    fn function<level l>(
        &mut self,
        pass: &mut Lowering<'_>,
        hints: &mut Hints,
        id: ItemId,
        function: &Function<'_>,
    ) -> Parameters
    where
        l >= 1,
        logic l
        requires {
            IsSet_ pass.old
            × HoldsFrame pass.old self.old
            × Knows pass.old (length function.now.parameters)
            × HasNoCode pass.old.out
            × (pass.old.table ≡ None)
            × (pass.old.resume_points ≡ [])
            × (length function.now.parameters < 2 ^ 32)
            × HasHints pass.old self.old hints.old
                (length function.now.parameters + body_size (body_of function.now.body))
        }
        ensures value { HasParts pass.old pass.new self.old self.new id function.now result }
        ensures exists { IsSound pass.new.out × (pass.new.out.block ≡ None) }
    {
        let entry = pass.out.new_label();
        let start = pass.out.new_label();

        pass.out.bind(start);
        let count = as_local(function.parameters.len());
        let mut parameters = self.receive_parameters(pass, count);
        self.declare(pass, &mut parameters, function.result);
        receive::copy_parameters(pass, self, hints, count);
        coroutine::enter_with(pass, self, hints, &function.entry, function.body.clone());
        pass.out.end(Term::Stuck);

        // Only the body says what the function needs.
        pass.out.bind(entry);
        self.find_own_table(pass, id);
        pass.out.jump(start);
        parameters
    }

    fn receive_parameters(&self, pass: &mut Lowering<'_>, count: u32) -> Parameters
        requires { IsSet_ pass.old × HoldsFrame pass.old self.now × Knows pass.old count }
        ensures value {
            TakesFirst
              (is_open_at pass.old.layouts.now self.now.types)
              pass.old count pass.new result
        }
        ensures exists { OnlyMoves pass.old pass.new }
    {
        let mut parameters = Parameters {
            slots: Slots::new(),
            locations: Locations::new(),
            registers: Vec::new(),
        };
        for local in 0..count {
            self.receive(pass, &mut parameters, local);
        }
        parameters
    }

    fn receive(&self, pass: &mut Lowering<'_>, parameters: &mut Parameters, local: Local)
        requires { IsSet_ pass.old × HoldsFrame pass.old self.now × Knows pass.old (suc local) }
        ensures value {
            ReceivesOrLends
              (is_open_at pass.old.layouts.now self.now.types)
              pass.old pass.new parameters.old parameters.new local
        }
        ensures exists { OnlyMoves pass.old pass.new }
    {
        if !self.is_open(pass, Operand::Copy(local)) {
            return parameters::receive(pass, parameters, local);
        }

        let _ = pass.local_type(local);
        parameters.add(Class::Int, Reg { id: local });
    }

    /// Makes the first callee. A recursive call is like any other, since it passes a descriptor.
    fn declare(&self, pass: &mut Lowering<'_>, parameters: &mut Parameters, returns: Ty)
        requires exist {
            IsSet_ pass.old × HoldsFrame pass.old self.now × (pass.old.out.graph.callees ≡ [])
        }
        requires order { IsInOrder parameters.old.slots parameters.old.locations }
        ensures value {
            DeclaresShared pass.old pass.new parameters.old parameters.new returns
              self.now.frame.pointer
        }
        ensures exists { Stays pass.old pass.new }
    {
        let passing = match open_term(pass.layouts, returns) {
            Some(_) => Passing::Address,
            None => parameters::own_result(pass, returns),
        };

        if let Passing::Address = passing {
            let address = pass.out.fresh(Class::Int);
            parameters.locations.push(RESULT_ADDRESS);
            parameters.registers.push(address);
            pass.result_address = Some(address);
        }
        parameters.locations.push(DESCRIPTOR);
        parameters.registers.push(self.frame.pointer);

        let results = result_locations(passing);
        add_rows(&mut pass.out, parameters.locations.as_slice(), &results);
    }

    /// Filling the slots is also how the code finds out whether it can start.
    fn find_own_table<level l>(&self, pass: &mut Lowering<'_>, id: ItemId)
    where
        l >= 1,
        logic l
        requires { IsSet_ pass.old × HoldsFrame pass.old self.now }
        ensures value { SetsTable pass.old pass.new id self.now.frame }
        ensures exists { Stays pass.old pass.new }
    {
        let table = generic::own_table(pass);
        let found = if self.frame.is_empty() {
            generic::fill_slots(pass, id, word(self.frame.pointer));
            word(self.frame.pointer)
        } else {
            frame::listed(&mut pass.out, &self.frame, TABLE_OFFSET)
        };
        pass.out.set(table, found);
    }

    fn open_type(&self, pass: &Lowering<'_>, operand: Operand) -> Option<TermIndex>
        requires { named_by operand ≤ length self.now.types }
        ensures value { IsOpenOperand pass.now.layouts.now self.now operand result }
        ensures sized { result ≡ None → IsShaped pass.now operand }
        ensures tells { is_some result ≡ is_open pass.now self.now operand }
    {
        let ty = match operand {
            Operand::Copy(local) => self.types[local as usize],
            Operand::Constant(ty, _) => ty,
            Operand::WideConstant(ty, _) => ty,
        };
        open_term(pass.layouts, ty)
    }

    fn is_fixed(&self, local: Local) -> bool
        requires { local < length self.now.fixed }
        ensures { result ≡ is_fixed self.now local }
    {
        self.fixed[local as usize]
    }

    fn may_be_result(&self, local: Local) -> bool
        requires { local < length self.now.types }
        ensures { IsTrue result → slice_get self.now.types local ≡ Some self.now.returns }
    {
        self.types[local as usize] == self.returns
    }

    fn is_open(&self, pass: &Lowering<'_>, operand: Operand) -> bool
        requires { named_by operand ≤ length self.now.types }
        ensures value {
            (term : Option ℕ) × IsOpenOperand pass.now.layouts.now self.now operand term
            × (result ≡ is_some term)
        }
        ensures sized { IsFalse result → IsShaped pass.now operand }
        ensures tells { result ≡ is_open pass.now self.now operand }
    {
        self.open_type(pass, operand).is_some()
    }
}
