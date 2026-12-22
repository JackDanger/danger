// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A copy of what inference reads of a body, whose readers test each id.

ghost { from Rattle.body.specs.Ranges use CalleeIn, RvalueIn, StatementIn };
ghost { from Rattle.body.specs.Reading use read };

use base::checked::to_u32;
use base::{ItemId, Span};
use body::{Await, CalleeId, Note, Place, Point, Ranged, Rvalue, Statement, Step, Variable};
use types::{ClosedItems, HeadRef, Level, Lifetime, Table, Ty};

/// A constant is a scalar, so it has no level.
pub(crate) type Operand = Option<Variable>;

#[derive(Drop)]
pub(crate) enum Source {
    Operand(Operand),
    Place(Place),
    Pointer(Place),
    Static(ItemId),
    Cast(Operand),
    Construct(u32, Vec<Operand>),
    Repeat(Operand),
    ToSlice(Operand),
    Reborrow(Place),
    /// With the witness for the table.
    ToTable(Ty),
    ToPointer(CalleeId),
}

#[derive(Drop)]
pub(crate) enum Action {
    Assign(Variable, Source),
    Call(Variable, CalleeId, Vec<Operand>),
    /// It writes to the place, uses a witness for it, or both.
    Change(Place, Operand, Option<Ty>),
    Return(Operand),
    Await(Await),
    Ascribe(Place, Ty),
}

#[derive(Clone, Copy)]
pub(crate) enum Target {
    Function(ItemId),
    Method { witness: Ty, index: u32 },
    DynMethod { trait_id: ItemId, index: u32 },
    Indirect(Variable),
}

#[derive(Drop)]
pub(crate) struct Callee {
    pub(crate) target: Target,
    pub(crate) terms: Vec<Ty>,
    /// As far as they are written.
    pub(crate) levels: Vec<Option<Level>>,
}

#[derive(Clone, Copy)]
pub(crate) struct Located {
    pub(crate) root: Variable,
    pub(crate) ty: Ty,
    pub(crate) from: Option<(Place, Step)>,
}

#[derive(Drop)]
pub(crate) struct Body<'a> {
    table: &'a Table,
    pub(crate) result: Ty,
    pub(crate) parameter_count: u32,
    pub(crate) point_count: u32,
    pub(crate) variables: Vec<Ty>,
    pub(crate) places: Vec<Located>,
    pub(crate) callees: Vec<Callee>,
    pub(crate) actions: Vec<(Point, Span, Action)>,
}

/// The outermost layer of one of its types.
#[derive(Clone, Copy)]
pub(crate) struct Layer<'t, 'a> {
    pub(crate) head: HeadRef<'a>,
    pub(crate) lifetimes: &'t [Lifetime],
    pub(crate) levels: &'t [Option<Level>],
    pub(crate) children: &'t [Ty],
}

impl<'t, 'a> Layer<'t, 'a> {
    pub(crate) fn of(items: ClosedItems<'a>, table: &'t Table, ty: Ty) -> Option<Self> {
        if !table.has(ty) || !items.get().knows_head(table.head_at(ty)) {
            return None;
        }
        Some(Layer {
            head: items.head(table.head_at(ty)),
            lifetimes: table.lifetimes_at(ty),
            levels: table.levels(ty),
            children: table.children_at(ty),
        })
    }
}

impl<'a> Body<'a> {
    pub(crate) fn read(function: Ranged<'a>) -> Self {
        let mut it = Body {
            table: function.table(),
            result: function.result(),
            parameter_count: function.parameter_count(),
            point_count: function.on_cancel().end().index(),
            variables: Vec::new(),
            places: Vec::new(),
            callees: Vec::new(),
            actions: Vec::new(),
        };
        for index in 0..function.variable_count() {
            let declared = function.declaration(Variable::from_index(index));
            it.variables.push(declared.ty);
        }

        let places = function.places();
        for index in 0..places.len() {
            let place = Place::from_index(index);
            it.places.push(Located {
                root: places.root(place),
                ty: places.ty(place),
                from: places.split(place),
            });
        }

        for index in 0..function.callees().len() {
            let id = CalleeId::from_index(to_u32(index));
            let written = function.function().written_levels(id);
            it.callees
                .push(read_callee(function, function.callee(id), written));
        }

        for index in 0..function.on_cancel().end().index() {
            let point = Point::from_index(index);
            if let Some(action) = read_statement(function, *function.statement(point)) {
                it.actions
                    .push((point, function.site(point).span(), action));
            }
        }
        it
    }

    pub(crate) fn table(&self) -> &'a Table {
        self.table
    }
}

fn read_callee(function: Ranged<'_>, callee: body::Callee, written: &[Option<Level>]) -> Callee
    requires { CalleeIn (read function) callee }
{
    let (target, terms) = match callee {
        body::Callee::Function(id, given) => (Target::Function(id), function.terms(given).to_vec()),
        body::Callee::Method {
            witness,
            index,
            arguments,
            ..
        } => (
            Target::Method { witness, index },
            function.terms(arguments).to_vec(),
        ),
        body::Callee::DynMethod {
            trait_id,
            index,
            arguments,
            ..
        } => (
            Target::DynMethod { trait_id, index },
            function.terms(arguments).to_vec(),
        ),
        body::Callee::Indirect(pointer) => (Target::Indirect(pointer), Vec::new()),
    };
    Callee {
        target,
        terms,
        levels: written.to_vec(),
    }
}

fn read_statement(function: Ranged<'_>, statement: Statement) -> Option<Action>
    requires { StatementIn (read function) statement }
{
    Some(match statement {
        Statement::Assign(variable, value) => Action::Assign(
            variable,
            read_value(function, value)?,
        ),
        Statement::Call(variable, callee, given) => Action::Call(
            variable,
            callee,
            operands(function.operands(given)),
        ),
        Statement::Write(place, value) => Action::Change(place, operand(value), None),
        Statement::Replace(place, value, witness) => Action::Change(
            place,
            operand(value),
            Some(witness),
        ),
        Statement::Drop(place, witness) | Statement::Note(Note::Requires(place, witness)) =>
            Action::Change(place, None, Some(witness)),
        Statement::Return(value) => Action::Return(operand(value)),
        Statement::Await(it, _) => Action::Await(it),
        Statement::Note(Note::Ascribe(place, _, ty)) => Action::Ascribe(place, ty),
        _ => return None,
    })
}

fn read_value(function: Ranged<'_>, value: Rvalue) -> Option<Source>
    requires { RvalueIn (read function) value }
{
    Some(match value {
        Rvalue::Operand(it) => Source::Operand(operand(it)),
        Rvalue::Read(place) | Rvalue::Take(place) => Source::Place(place),
        Rvalue::Borrow(_, place) | Rvalue::Address(place) => Source::Pointer(place),
        Rvalue::BorrowStatic(id) | Rvalue::ThreadLocal(id) => Source::Static(id),
        Rvalue::Cast(it) => Source::Cast(operand(it)),
        Rvalue::Construct(variant, fields) => Source::Construct(
            variant,
            operands(function.operands(fields)),
        ),
        Rvalue::Repeat(it, _) => Source::Repeat(operand(it)),
        Rvalue::ToSlice(it, _) => Source::ToSlice(operand(it)),
        Rvalue::Reborrow(place) => Source::Reborrow(place),
        Rvalue::ToTable(witness, _) => Source::ToTable(witness),
        Rvalue::ToPointer(callee) => Source::ToPointer(callee),
        Rvalue::VariantOf(_)
        | Rvalue::ConstValue(_)
        | Rvalue::Unary(..)
        | Rvalue::Binary(..)
        | Rvalue::WideConstant(_) => return None,
    })
}

fn operand(it: body::Operand) -> Operand {
    match it {
        body::Operand::Copy(variable) | body::Operand::Move(variable) => Some(variable),
        body::Operand::Constant(..) => None,
    }
}

fn operands(all: &[body::Operand]) -> Vec<Operand> {
    all.iter().map(|it| operand(*it)).collect()
}
