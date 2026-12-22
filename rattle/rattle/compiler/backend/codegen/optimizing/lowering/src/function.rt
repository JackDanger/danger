// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lowers a whole function.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.layout.specs.Internal.Functions use answers_of };
ghost { from Rattle.mid.specs.Meaning use operand };
ghost { from Rattle.mid.types use Inst };
ghost { from Rattle.mir.specs.Meaning use operand_of, ty_of };
ghost { from Rattle.o3_graph.specs.Halves use Lowers, MayLower };
ghost { from Rattle.recipes.specs.Slots use IsFresh };
ghost { from Rattle.to_mid.specs.Internal.Assigning use HasKind };
ghost { from Rattle.to_mid.specs.Internal.Code use Instructions };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Has, HasLong, HasNoCode, HasValue, HasWords, IsAssignable, IsSet as IsSet_, IsSound, IsWhole,
    Knows, OnlyMoves, Stays, largest_value, named_by, needed_by
};
ghost { from Rattle.to_mid.specs.Internal.Functions use LowersFunction };
ghost {
  from Rattle.to_mid.specs.Internal.Operands use Denotes, HasShape, ReadsOperand, Sets, SetsWords
};
ghost {
  from Rattle.to_mid.specs.Internal.Shaped use HasLayout, HaveRoom, IsHeld, IsShaped, IsSized
};
ghost {
  from Rattle.to_mid.specs.Internal.Statements use
    Emits, IsWordFor, operand_type, register_of, shape_size, types_of, word_for
};
ghost {
  from Rattle.to_mid.specs.Internal.Words.Kinds use covers_local, is_number_kind, is_unit_type
};
ghost { from Rattle.to_mid.specs.Internal.Words.Scalars use IsKindOf, kind_of_shape };
ghost { from Rattle.to_mid.types use function-Lowered as Lowered };
ghost { from RattleLanguage.Options use is_some };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk };
ghost { from RattleLemmas.Tests use IsFalse };
ghost { from native.List use get_elem? as slice_get };

pub mod inputs;
pub mod names;

use crate::builder::{Builder, Word, number, word};
use crate::call::{callees, parameters};
use crate::function::names::as_local;
use crate::loans::Loan;
use crate::operator::long::{Long, long};
use crate::place::pieces::Zone;
use crate::place::{filled, pieces, roots, unread};
use crate::scalar::Scalar;
use crate::shared::spots::{self, Spot, ceded, laid};
use crate::typing::is_large;
use crate::value::{Source, Value, as_size};
use crate::{Declined, coroutine, generic, typing, value};
use base::ItemId;
use ids::Label;
use layout::{Kind, Layouts, ShapeId};
use mid::{Reg, Term};
use mir::{Function, Generics, IntTy, List, Local, Operand, TermIndex, Ty};
use o3_graph::Graph;
use o3_homes::{Cut, Plan, Storages};
use object::Code;
use tables::Slots;
use x64_backend::Signatures;

const WORD: u128 = 1 << 64;

#[derive(Drop)]
pub struct Lowered {
    pub graph: Graph,
    /// The code that goes in front of the graph's. It is empty unless the function is generic.
    pub wrapper: Code,
    /// What its code reads from its table.
    pub slots: Slots,
    /// The plan for its large locals would have lost a value, so they share nothing.
    pub refused_plan: bool,
}

/// An enclosing block or loop.
#[derive(Drop)]
pub struct Exit {
    /// Where it is exited to.
    pub(crate) target: Label,
    /// Where the values of open locals are at the target.
    pub(crate) loans: Vec<Loan>,
}

#[derive(Drop)]
pub struct Lowering<'a> {
    pub(crate) out: Builder,
    pub(crate) layouts: &'a Layouts<'a>,
    pub(crate) signatures: &'a Signatures<'a>,
    pub(crate) generics: &'a Generics<'a>,

    /// A local that is a word has the register with its own number.
    pub(crate) types: Vec<Ty>,
    pub(crate) homes: Vec<Value>,
    /// The registers below this are the locals'.
    pub(crate) reserved: u32,
    /// Innermost last.
    pub(crate) exits: Vec<Exit>,
    /// Where a coroutine resumes, for each of MIR's labels that is still to come.
    pub(crate) resume_points: Vec<Option<Label>>,
    pub(crate) result_address: Option<Reg>,
    /// The function's own table, if the code so far uses it.
    pub(crate) table: Option<Reg>,
    pub(crate) slots: Slots,
    /// The locals that point to storage in scope, which nothing may assign.
    pub(crate) owned: Vec<(Local, Ty)>,
    /// Where the values of open locals are.
    pub(crate) loans: Vec<Loan>,
    /// The types of the enclosing storages whose type is open, innermost first.
    pub(crate) given: Vec<TermIndex>,
    /// The locals that only point to storage, which then takes no stack.
    pub(crate) unread: Vec<bool>,
    /// The locals that the plan wants to point to their values.
    pub(crate) lent: Vec<bool>,
    /// The spare local that has the bytes of a pointer's storage, and the pointer of each such local.
    pub(crate) roots: Vec<Option<Local>>,
    pub(crate) mirrors: Vec<Option<Local>>,
    /// The locals whose homes lie here share them.
    pub(crate) zone: Zone,
    /// Where among them the storage lies that a local points to, if it takes a local's place.
    pub(crate) ceding: Vec<Option<Spot>>,
}

/// Declines a function that it doesn't cover.
pub fn lower<'a, level l>(
    id: ItemId,
    function: &'a Function<'a>,
    layouts: &'a Layouts<'a>,
    signatures: &'a Signatures<'a>,
) -> Result<Lowered, Declined>
where
    l >= 1,
    logic l
    requires { MayLower function.now layouts.now }
    ensures {
        (lowered : Lowered)
        → result ≡ Ok lowered
        → Lowers id function.now layouts.now signatures.now lowered.graph lowered.wrapper
            lowered.slots
    }
{
    if let Some(reason) = typing::objection(function, layouts, signatures) {
        return Err(reason);
    }
    if function.generics.parameter_count > 0 {
        return crate::shared::lower_shared(id, function, layouts, signatures);
    }

    let cuts = pieces::cuts(layouts, &local_types(function));
    let plan = plan_for(function, layouts, &cuts);
    if let Ok(lowered) = lower_by(id, function, layouts, signatures, plan) {
        return Ok(lowered);
    }
    let plain = plain_for(function, layouts, &cuts);
    let mut lowered = lower_by(id, function, layouts, signatures, plain)?;
    lowered.refused_plan = true;
    Ok(lowered)
}

fn plain_for(function: &Function<'_>, layouts: &Layouts<'_>, cuts: &[Cut]) -> Plan
    requires { length (function.now.parameters ++ function.now.variables) < 2 ^ 32 }
    ensures { length result.spots ≡ length cuts.now }
{
    let roots = roots::find(function, layouts, &local_types(function));
    o3_homes::plain_beside(cuts, &roots)
}

fn plan_for(function: &Function<'_>, layouts: &Layouts<'_>, cuts: &[Cut]) -> Plan
    requires { length (function.now.parameters ++ function.now.variables) < 2 ^ 32 }
    ensures { length result.spots ≡ length cuts.now }
{
    if !o3_homes::has_large(cuts) {
        return o3_homes::plain(cuts);
    }
    let unread = unread::find(function, layouts, cuts.len());
    let roots = roots::find(function, layouts, &local_types(function));
    let filled = filled::sizes(function, layouts, cuts.len());
    let storages = Storages {
        unread: &unread,
        roots: &roots,
        filled: &filled,
    };
    o3_homes::plan_knowing(function, layouts, cuts, &storages)
}

/// Declines a plan that would lose a value.
pub fn lower_by<'a, level l>(
    id: ItemId,
    function: &'a Function<'a>,
    layouts: &'a Layouts<'a>,
    signatures: &'a Signatures<'a>,
    plan: Plan,
) -> Result<Lowered, Declined>
where
    l >= 1,
    logic l
    requires {
        (function.now.generics.parameter_count ≡ 0)
        × HaveRoom layouts.now (function.now.parameters ++ function.now.variables)
        × HasLayout layouts.now function.now.result
        × MayLower function.now layouts.now
        × (length plan.spots ≡ length (function.now.parameters ++ function.now.variables))
        × (length plan.spots < 2 ^ 32)
    }
    ensures {
        (lowered : Lowered)
        → result ≡ Ok lowered
        → Lowers id function.now layouts.now signatures.now lowered.graph lowered.wrapper
            lowered.slots
    }
{
    hooks::lowering(&id, function);
    let types = local_types(function);
    let unread = unread::find(function, layouts, types.len());
    let slots = crate::shared::slots_with_locals(layouts, function, &types)?;
    let lent = spots::lent::wanted(layouts, &types, &plan.spots);
    let ceding = ceded::wanted(&plan.spots);
    let roots = laid::planned(function, layouts, &types, &plan.spots);
    let mirrors = laid::mirrors(&roots);
    let mut lowering = Lowering {
        out: Builder::new(),
        layouts,
        signatures,
        generics: &function.generics,
        types,
        homes: Vec::new(),
        reserved: 0,
        exits: Vec::new(),
        resume_points: Vec::new(),
        result_address: None,
        table: None,
        slots,
        owned: Vec::new(),
        loans: Vec::new(),
        given: Vec::new(),
        unread,
        lent,
        roots,
        mirrors,
        zone: Zone::without_room(Reg { id: 0 }),
        ceding,
    };
    let parameters = lowering.function(id, function, plan);
    if let Some(reason) = lowering.out.declined {
        return Err(reason);
    }

    let Lowering { out, slots, .. } = lowering;
    let graph = out.finish(&parameters);
    if callees::has_long_row(&graph) {
        return Err(Declined::ManyWords);
    }
    Ok(Lowered {
        graph,
        wrapper: Code::new(Vec::new(), Vec::new()),
        slots,
        refused_plan: false,
    })
}

pub(crate) fn slots_for(function: &Function<'_>) -> Result<Slots, Declined>
    ensures { IfOk result λ slots. IsFresh slots function.now.generics.parameter_count }
{
    let mut slots = Slots::new();
    match slots.start(&function.generics) {
        Ok(()) => Ok(slots),
        Err(error) => Err(generic::reason_for(error)),
    }
}

pub(crate) fn local_types(function: &Function<'_>) -> Vec<Ty>
    ensures { result ≡ function.now.parameters ++ function.now.variables }
{
    let mut types = Vec::new();
    add_types(&mut types, function.parameters.clone());
    add_types(&mut types, function.variables.clone());
    types
}

fn add_types(tys: &mut Vec<Ty>, mut more: List<'_, Ty>)
    ensures { tys.new ≡ tys.old ++ more }
{
    while let Some(ty) = more.next() {
        tys.push(ty);
    }
}

pub fn word_for(operand: Operand) -> Word
    ensures holds { IsWordFor (operand_of operand) result }
    ensures value { result ≡ word_for operand }
    ensures exists { needed_by result ≡ named_by operand }
{
    match operand {
        Operand::Copy(local) => word(Reg { id: local }),
        Operand::Constant(_, bits) => number(bits),
        Operand::WideConstant(_, bits) => number((bits % WORD) as u64),
    }
}

/// Whether it takes one general register, or none.
pub fn is_general(ty: Ty) -> bool
    ensures { result ≡ covers_local (ty_of ty) }
{
    !matches!(
        ty,
        Ty::Term(_) | Ty::Float(_) | Ty::MaybeNan(_) | Ty::Int(IntTy::U128 | IntTy::I128)
    )
}

pub fn is_unit(ty: Ty) -> bool
    ensures { result ≡ is_unit_type (ty_of ty) }
{
    matches!(ty, Ty::Unit)
}

impl<'a> Lowering<'a> {
    /// Gives the registers of its parameters.
    fn function<level l>(&mut self, id: ItemId, function: &Function<'_>, plan: Plan) -> Vec<Reg>
    where
        l >= 1,
        logic l
        requires {
            IsSound self.old.out
            × (self.old.table ≡ None)
            × (self.old.result_address ≡ None)
            × Knows self.old (length function.now.parameters)
            × HaveRoom self.old.layouts.now self.old.types
            × HasLayout self.old.layouts.now function.now.result
            × HasNoCode self.old.out
            × (self.old.exits ≡ [])
            × (self.old.resume_points ≡ [])
            × (self.old.loans ≡ [])
            × (length self.old.types ≤ length self.old.unread)
            × (length plan.spots ≡ length self.old.types)
            × (length plan.spots < 2 ^ 32)
        }
        ensures exists { IsSound self.new.out × (self.new.out.block ≡ None) }
        ensures value { LowersFunction self.old self.new id function.now result }
    {
        let entry = self.out.new_label();
        let set_up = self.out.new_label();
        let start = self.out.new_label();
        let Plan {
            spots,
            room,
            lasting,
        } = plan;
        let given = function.parameters.len();
        self.zone = Zone {
            end: pieces::take_zone(&mut self.out, room),
            parameters: given,
            anchor: pieces::reserve(&mut self.out, self.layouts, &self.types),
            room: pieces::room_for(self.layouts, function.result, &spots),
            lends: true,
        };
        self.homes = pieces::new_locals(
            &mut self.out,
            self.layouts,
            &self.types,
            &spots,
            self.zone,
        );
        self.reserved = self.out.next_register().id;

        self.out.bind(entry);
        let received = parameters::receive_parameters(self, as_local(given));
        let parameters = parameters::declare(self, id, received, function.result);
        self.out.jump(set_up);

        self.out.bind(start);
        spots::anchor(self);
        coroutine::enter(
            self,
            &function.entry,
            function.body.clone(),
            lasting,
            &spots,
        );
        self.out.end(Term::Stuck);

        // Only the body says whether the table is needed.
        self.out.bind(set_up);
        generic::find_own_table(self, id);
        self.out.jump(start);
        parameters
    }

    pub(crate) fn type_of(&self, operand: Operand) -> Ty
        requires { Knows self.now (named_by operand) }
        ensures value { operand_type (types_of self.now) (operand_of operand) ≡ ty_of result }
        ensures sized {
            IsSet_ self.now × IsShaped self.now operand → HasLayout self.now.layouts.now result
        }
    {
        match operand {
            Operand::Copy(local) => self.local_type(local),
            Operand::Constant(ty, _) | Operand::WideConstant(ty, _) => ty,
        }
    }

    pub(crate) fn local_type(&self, local: Local) -> Ty
        requires { Knows self.now (suc local) }
        ensures value { slice_get self.now.types local ≡ Some result }
        ensures sized { IsSet_ self.now → HasLayout self.now.layouts.now result }
    {
        self.types[local as usize]
    }

    /// The type is a local's or an operand's.
    pub(crate) fn shape(&self, ty: Ty) -> ShapeId
        requires { HasLayout self.now.layouts.now ty }
        ensures { (answers_of self.now.layouts.now).shape ty ≡ Some result }
    {
        self.layouts.shape(ty).unwrap()
    }

    pub(crate) fn size(&self, shape: ShapeId) -> u32
        requires { shape_size self.now.layouts.now (Some shape) ≤ largest_value }
        ensures value { result ≡ shape_size self.now.layouts.now (Some shape) }
        ensures small { result ≤ largest_value }
    {
        as_size(self.layouts.layout(shape).size())
    }

    pub(crate) fn as_scalar(&self, shape: ShapeId) -> Option<Scalar>
        ensures number {
            is_some result ≡ is_number_kind ((answers_of self.now.layouts.now).kind shape)
        }
        ensures kind { result ≡ kind_of_shape self.now.layouts.now shape }
    {
        match self.layouts.kind(shape) {
            Kind::Scalar(ty) => Scalar::of(ty),
            _ => None,
        }
    }

    pub(crate) fn scalar(&self, ty: Ty) -> Option<Scalar>
        ensures { IfSome result (IsKindOf self.now.layouts.now ty) }
    {
        if let Some(scalar) = Scalar::of(ty) {
            return Some(scalar);
        }
        self.as_scalar(self.layouts.shape(ty)?)
    }

    pub(crate) fn scalar_of(&self, operand: Operand) -> Option<Scalar>
        requires { Knows self.now (named_by operand) }
        ensures { IfSome result (HasKind self.now operand) }
    {
        self.scalar(self.type_of(operand))
    }

    pub(crate) fn home(&self, local: Local) -> Value
        requires { IsSet_ self.now × Knows self.now (suc local) }
        ensures value { slice_get self.now.homes local ≡ Some result }
        ensures exists { HasValue self.now.out result }
        ensures whole { IsWhole result }
        ensures assignable { IsAssignable result }
    {
        self.homes[local as usize]
    }

    pub(crate) fn shape_of(&self, operand: Operand) -> ShapeId
        requires { IsSet_ self.now × Knows self.now (named_by operand) × IsShaped self.now operand }
        ensures { HasShape self.now operand result }
    {
        self.shape(self.type_of(operand))
    }

    /// An uninitialized constant may have any size.
    pub(crate) fn is_too_large(&self, operand: Operand) -> bool
        ensures { IsFalse result → IsHeld self.now operand }
    {
        match operand {
            Operand::Copy(_) => false,
            Operand::Constant(ty, _) | Operand::WideConstant(ty, _) => is_large(self.layouts, ty),
        }
    }

    pub(crate) fn value(&mut self, operand: Operand) -> Value
        requires { IsSet_ self.old × Knows self.old (named_by operand) × IsSized self.old operand }
        ensures value { Denotes self.old self.new operand result }
        ensures exists { Stays self.old self.new × HasValue self.new.out result }
        ensures whole { IsWhole result }
    {
        match operand {
            Operand::Copy(local) => self.home(local),
            Operand::Constant(ty, bits) => {
                let shape = self.shape(ty);
                match self.as_scalar(shape) {
                    Some(_) => Value::new(Source::Bits(bits), self.size(shape)),
                    None => Value::uninit(self.size(shape)),
                }
            }
            Operand::WideConstant(ty, bits) => {
                let size = self.size(self.shape(ty));
                value::from_words(
                    &mut self.out,
                    &[number((bits % WORD) as u64), number((bits / WORD) as u64)],
                    size,
                )
            }
        }
    }

    /// A scalar, or the low word of one that has two.
    pub(crate) fn word(&mut self, operand: Operand) -> Word
        requires { IsSet_ self.old × Knows self.old (named_by operand) }
        ensures value {
            (self.new ≡ self.old)
            × IsWordFor (operand_of operand) result
            × (result ≡ word_for operand)
        }
        ensures exists { Stays self.old self.new × Has self.new.out result }
    {
        word_for(operand)
    }

    pub(crate) fn long(&mut self, operand: Operand) -> Long
        requires { IsSet_ self.old × Knows self.old (named_by operand) × IsSized self.old operand }
        ensures value { ReadsOperand self.old self.new operand result }
        ensures exists { Stays self.old self.new × HasLong self.new.out result }
    {
        if let Operand::WideConstant(ty, bits) = operand {
            if self.size(self.shape(ty)) == 16 {
                return long(number((bits % WORD) as u64), number((bits / WORD) as u64));
            }
        }
        let value = self.value(operand);
        value::read_long(&mut self.out, value)
    }

    pub(crate) fn set(&mut self, local: Local, value: Value)
        requires { IsSet_ self.old × HasValue self.old.out value × Knows self.old (suc local) }
        ensures value { Sets self.old self.new local value }
        ensures exists { OnlyMoves self.old self.new }
    {
        let home = self.home(local);
        value::assign(&mut self.out, home, value);
    }

    /// The word has no bits beyond the local's own.
    pub(crate) fn set_word(&mut self, local: Local, value: Word)
        requires { IsSet_ self.old × Has self.old.out value × Knows self.old (suc local) }
        ensures value {
            Emits self.old self.new (Instructions [ Inst.Move (register_of local) value ])
        }
        ensures exists { Stays self.old self.new }
    {
        self.out.set(Reg { id: local }, value);
    }

    /// Takes as many of the words' bytes as the local has.
    pub(crate) fn set_words(&mut self, local: Local, words: &[Word])
        requires {
            IsSet_ self.old
            × HasWords self.old.out words.now
            × Knows self.old (suc local)
            × (length words.now ≤ 7)
        }
        ensures value { SetsWords self.old self.new local words.now }
        ensures exists { Stays self.old self.new }
    {
        let size = self.home(local).size;
        let value = value::from_words(&mut self.out, words, size);
        self.set(local, value);
    }
}
