// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What expressions mean. See `evaluate` in `Expressions.antt`.

ghost {
  from Rattle.interpreter.specs.Holding use
    Fits, Gives, Grows, HasCount, IsPlain, Names, Owns, Suits
};
ghost { from Rattle.layout.specs.Interpreting use Known };
ghost { from RattleLemmas.Results use IfOk, OnOk };

use crate::denotation::context::{Context, Evaluator, or_fault};
use crate::denotation::operands::TypedPointer;
use crate::language::floats::{Float, FloatTy};
use crate::language::integer::Integer;
use crate::language::value::{Symbol, Value};
use crate::language::{casts, operators};
use crate::outcome::{Fault, Outcome, require};
use base::ItemId;
use layout::{Concrete, Layout, View};
use mir::{
    AbortKind, BinaryOp, Declaration, Format, FunctionRef, GenericArg, IntTy, List, Mode, Operand,
    Place, Rvalue, Ty, UnaryOp,
};

/// The kinds of cast, which differ only in what they do to the value.
#[derive(Clone, Copy)]
enum Cast {
    Exact,
    Truncating,
    Saturating,
    Rounding(Mode),
    Bits,
}

/// Reads an aggregate without copying it. No constant operand is one.
fn in_place<level l>(context: &Context, source: Operand) -> Result<&Value, Fault>
    logic l
    ensures { (known : Known) → (Suits {l}) known context.now → IfOk result λ it. (Fits {l}) known it.now }
{
    match source {
        Operand::Copy(local) => context.local(local),
        _ => Err(Fault::WrongType),
    }
}

/// The usual operand of an operator, which needs no `Value` of its own.
#[inline(always)]
fn integer_of(context: &Context, ty: IntTy, source: Operand) -> Option<Integer> {
    match source {
        Operand::Copy(local) if context.lane.is_none() => match context.local(local) {
            Ok(&Value::Int(own, integer)) if own == ty => Some(integer),
            _ => None,
        },
        Operand::Constant(Ty::Int(own), bits)
            if own == ty && (bits as u128).unbounded_shr(ty.width()) == 0 => Some(
            Integer::from_bits(ty, bits as u128),
        ),
        _ => None,
    }
}

fn listed_field<level l>(value: &Value, variant: u32, index: u32) -> Result<Value, Fault>
    logic l
    ensures { (known : Known) → (Fits {l}) known value.now → IfOk result ((Fits {l}) known) }
{
    let Value::Aggregate(_, own, fields, repeats, _) = value else {
        return Err(Fault::WrongType);
    };
    require(*own == variant, Fault::WrongVariant)?;

    let position = (index as usize).min(fields.len().saturating_sub(1));
    require(
        index as u64 - position as u64 <= *repeats,
        Fault::IndexOutOfRange,
    )?;
    Ok(fields.get(position).ok_or(Fault::IndexOutOfRange)?.copy())
}

fn variant_of<level l>(value: &Value) -> Result<Value, Fault>
    logic l
    ensures { IfOk result (IsPlain {l}) }
{
    match value {
        Value::Aggregate(_, variant, ..) => Ok(Value::u32(*variant)),
        _ => Err(Fault::WrongType),
    }
}

impl Evaluator<'_> {
    pub(crate) fn evaluate<level l>(
        &mut self,
        context: &Context,
        rvalue: &Rvalue<'_>,
    ) -> Result<Value, Outcome>
        logic l
        requires { (Suits {l}) self.old.types context.now }
        ensures { (Gives {l}) self.old.types self.new.types (Fits {l}) result }
    {
        match *rvalue {
            Rvalue::Operand(source) => self.read(context, source),
            Rvalue::Unary(op, ty, source) => self.unary(context, op, ty, source),
            Rvalue::Binary(op, ty, left, right) => self.binary(context, op, ty, left, right),
            Rvalue::MulAdd(mode, ty, a, b, c) => self.mul_add(context, mode, ty, a, b, c),
            Rvalue::Cast(from, to, source) => self.cast(context, Cast::Exact, from, to, source),
            Rvalue::TruncatingCast(from, to, source) => self.cast(
                context,
                Cast::Truncating,
                from,
                to,
                source,
            ),
            Rvalue::SaturatingCast(from, to, source) => self.cast(
                context,
                Cast::Saturating,
                from,
                to,
                source,
            ),
            Rvalue::RoundingCast(mode, from, to, source) => self.cast(
                context,
                Cast::Rounding(mode),
                from,
                to,
                source,
            ),
            Rvalue::BitCast(from, to, source) => self.cast(context, Cast::Bits, from, to, source),
            Rvalue::ChooseBits(format, source) => self.choose_bits(context, format, source),
            Rvalue::Construct(ty, variant, ref sources) => self.construct_from(
                context, ty, variant, sources,
            ),
            Rvalue::Extract(source, variant, index) => self.extract(
                in_place(context, source)?,
                variant,
                index,
            ),
            Rvalue::VariantOf(source) => Ok(variant_of(in_place(context, source)?)?),
            Rvalue::Load(ref place) => self.load(context, place),
            Rvalue::AddressOf(ref place) => Ok(Value::Pointer(
                self.read_place(context, place)?.pointer,
            )),
            Rvalue::VariantAt(ref place) => self.variant_at(context, place),
            Rvalue::SizeOf(ty) => Ok(Value::usize(self.layout_of(context, ty)?.size())),
            Rvalue::AlignOf(ty) => Ok(Value::usize(self.layout_of(context, ty)?.align())),
            Rvalue::SizeFrom(source) => Ok(Value::usize(self.layout_from(context, source)?.size())),
            Rvalue::AlignFrom(source) => Ok(Value::usize(
                self.layout_from(context, source)?.align(),
            )),
            Rvalue::ConstValue(index) => Ok(self.const_value(context.lookup(index)?)?),
            Rvalue::IsSame(left, right) => self.is_same(context, left, right),
            Rvalue::FunctionPointer(ref target) => self.function_pointer(context, target),
            Rvalue::CFunctionPointer(id) => Ok(self.any_pointer(Symbol::CFunction(id))),
            Rvalue::TablePointer(index) => Ok(self.any_pointer(Symbol::Table(context.lookup(
                index,
            )?))),
            Rvalue::StaticPointer(id) => Ok(Value::Pointer(self.world.find_static(id)?)),
            Rvalue::ThreadLocalPointer(id) => self.thread_local_pointer(id),
            Rvalue::Intrinsic(ref name, ref sources) => self.intrinsic(context, name, sources),
        }
    }

    /// Turns a `maybe_nan` into a `float`.
    fn with_bits<level l>(&mut self, float: Float) -> Value
        logic l
        ensures { (self.new.types ≡ self.old.types) × (IsPlain {l}) result }
    {
        let bits = float.choose_bits(&mut self.world.choices);
        Value::Float(Float::from_bits(FloatTy::plain(float.ty().format), bits))
    }

    pub(crate) fn gives_in<level l>(&mut self, mode: Mode, value: Value) -> Result<Value, Outcome>
        logic l
        requires { (Fits {l}) self.old.types value }
        ensures { (Gives {l}) self.old.types self.new.types (Fits {l}) result }
    {
        if mode == Mode::AnyNan {
            Ok(self.with_bits(value.as_float()?))
        } else {
            Ok(value)
        }
    }

    fn unary<level l>(
        &mut self,
        context: &Context,
        op: UnaryOp,
        ty: Ty,
        source: Operand,
    ) -> Result<Value, Outcome>
        logic l
        requires { (Suits {l}) self.old.types context.now }
        ensures { (Gives {l}) self.old.types self.new.types (Fits {l}) result }
    {
        let value = self.read_as(context, ty, source)?;
        self.gives_in(
            operators::unary_mode(op),
            operators::unary_value(op, &value)?,
        )
    }

    #[inline(always)]
    fn binary<level l>(
        &mut self,
        context: &Context,
        op: BinaryOp,
        ty: Ty,
        left: Operand,
        right: Operand,
    ) -> Result<Value, Outcome>
        logic l
        requires { (Suits {l}) self.old.types context.now }
        ensures { (Gives {l}) self.old.types self.new.types (Fits {l}) result }
    {
        if let Ty::Int(own) = ty
            && let Some(a) = integer_of(context, own, left)
            && let Some(b) = integer_of(context, own, right)
        {
            return Ok(operators::int_binary(op, own, a, b)?);
        }

        let left = self.read_as(context, ty, left)?;
        let right = self.read(context, right)?;
        self.gives_in(
            operators::binary_mode(op),
            operators::binary_value(op, &left, &right)?,
        )
    }

    fn mul_add<level l>(
        &mut self,
        context: &Context,
        mode: Mode,
        ty: Ty,
        a: Operand,
        b: Operand,
        c: Operand,
    ) -> Result<Value, Outcome>
        logic l
        requires { (Suits {l}) self.old.types context.now }
        ensures { (Gives {l}) self.old.types self.new.types (Fits {l}) result }
    {
        let a = self.read_as(context, ty, a)?.as_float()?;
        let b = self.read(context, b)?.as_float()?;
        let c = self.read(context, c)?.as_float()?;
        self.gives_in(mode, operators::mul_add_value(mode, a, b, c)?)
    }

    fn cast<level l>(
        &mut self,
        context: &Context,
        kind: Cast,
        from: Ty,
        to: Ty,
        source: Operand,
    ) -> Result<Value, Outcome>
        logic l
        requires { (Suits {l}) self.old.types context.now }
        ensures { (Gives {l}) self.old.types self.new.types (Fits {l}) result }
    {
        let to = self.as_scalar(context.concrete(to)?)?;
        let value = self.read_as(context, from, source)?;
        match kind {
            Cast::Exact => Ok(casts::cast_value(to, &value)?),
            Cast::Truncating => Ok(casts::truncated_value(to, &value)?),
            Cast::Saturating => Ok(casts::saturated_value(to, &value)?),
            Cast::Rounding(mode) => self.gives_in(mode, casts::rounded_value(mode, to, &value)?),
            Cast::Bits => Ok(casts::reinterpreted_value(to, &value)?),
        }
    }

    fn choose_bits<level l>(
        &mut self,
        context: &Context,
        format: Format,
        source: Operand,
    ) -> Result<Value, Outcome>
        logic l
        requires { (Suits {l}) self.old.types context.now }
        ensures { (Gives {l}) self.old.types self.new.types (Fits {l}) result }
    {
        let float = self
            .read_as(context, Ty::MaybeNan(format), source)?
            .as_float()?;
        Ok(self.with_bits(float))
    }

    fn construct_from<level l>(
        &mut self,
        context: &Context,
        ty: Ty,
        variant: u32,
        sources: &List<'_, Operand>,
    ) -> Result<Value, Outcome>
        logic l
        requires { (Suits {l}) self.old.types context.now }
        ensures { (Gives {l}) self.old.types self.new.types (Fits {l}) result }
    {
        let ty = context.concrete(ty)?;
        let fields = self.read_all(context, sources)?;
        self.construct(ty, variant, fields)
    }

    fn extract<level l>(
        &mut self,
        value: &Value,
        variant: u32,
        index: u32,
    ) -> Result<Value, Outcome>
        logic l
        requires { (Fits {l}) self.old.types value.now }
        ensures { (Gives {l}) self.old.types self.new.types (Fits {l}) result }
    {
        if let Value::Aggregate(ty, own, fields, _, _) = value
            && fields.is_empty()
        {
            require(*own == variant, Fault::WrongVariant)?;
            return self.omitted_field(*ty, *own, index);
        }
        Ok(listed_field(value, variant, index)?)
    }

    /// Only a value of no size leaves out its fields, so each is read from no bytes.
    fn omitted_field<level l>(
        &mut self,
        ty: Concrete,
        variant: u32,
        index: u32,
    ) -> Result<Value, Outcome>
        logic l
        requires { (Owns {l}) self.old.types ty × (count : ℕ) × (HasCount {l}) self.old.types ty variant count }
        ensures { (Gives {l}) self.old.types self.new.types (Fits {l}) result }
    {
        require(self.layout(ty)?.size() == 0, Fault::IndexOutOfRange)?;
        self.types.has_shape(ty);

        let found = self.types.field(ty, variant, index as u64);
        let (_, field) = found.ok_or(Fault::IndexOutOfRange)?;
        self.decode(field, &[])
    }

    pub(crate) fn load_value<level l>(&mut self, place: TypedPointer) -> Result<Value, Outcome>
        logic l
        requires { (Owns {l}) self.old.types place.ty }
        ensures { (Gives {l}) self.old.types self.new.types (Fits {l}) result }
    {
        let layout = self.layout(place.ty)?;
        self.prepare_read(place.pointer, layout.size())?;
        let bytes = self.world.load(
            place.pointer,
            layout.size(),
            place.needed_align(layout.align()),
        )?;
        self.decode(place.ty, &bytes)
    }

    pub(crate) fn store_value<level l>(
        &mut self,
        place: TypedPointer,
        value: &Value,
    ) -> Result<(), Outcome>
        logic l
        requires { (Owns {l}) self.old.types place.ty × (Fits {l}) self.old.types value.now }
        ensures { OnOk result ((Grows {l}) self.old.types self.new.types) }
    {
        let layout = self.layout(place.ty)?;
        let bytes = self.encode(place.ty, value)?;
        Ok(
            self.world
                .store(place.pointer, place.needed_align(layout.align()), &bytes)?,
        )
    }

    fn load<level l>(&mut self, context: &Context, place: &Place<'_>) -> Result<Value, Outcome>
        logic l
        requires { (Suits {l}) self.old.types context.now }
        ensures { (Gives {l}) self.old.types self.new.types (Fits {l}) result }
    {
        let place = self.read_place(context, place)?;
        self.load_value(place)
    }

    /// A place with no layout aborts before the source is read.
    pub(crate) fn store<level l>(
        &mut self,
        context: &Context,
        place: &Place<'_>,
        source: Operand,
    ) -> Result<(), Outcome>
        logic l
        requires { (Suits {l}) self.old.types context.now }
        ensures { OnOk result ((Grows {l}) self.old.types self.new.types) }
    {
        let place = self.read_place(context, place)?;
        self.layout(place.ty)?;
        let value = self.read(context, source)?;
        self.store_value(place, &value)
    }

    /// This reads only the tag.
    fn variant_at<level l>(
        &mut self,
        context: &Context,
        place: &Place<'_>,
    ) -> Result<Value, Outcome>
        logic l
        requires { (Suits {l}) self.old.types context.now }
        ensures { (Gives {l}) self.old.types self.new.types (Fits {l}) result }
    {
        let place = self.read_place(context, place)?;
        self.layout(place.ty)?;
        self.check_has_shape(place.ty)?;

        let tag = self.types.tag(place.ty);
        self.prepare_read(place.pointer, tag.size())?;
        let align = place.needed_align(tag.size().clamp(1, 8));
        let bytes = self
            .world
            .load(place.pointer.offset_by(tag.offset())?, tag.size(), align)?;
        Ok(Value::u32(self.read_variant(place.ty, &bytes)?))
    }

    fn layout_of<level l>(&mut self, context: &Context, ty: Ty) -> Result<Layout, Outcome>
        logic l
        requires { (Suits {l}) self.old.types context.now }
        ensures { OnOk result ((Grows {l}) self.old.types self.new.types) }
    {
        self.layout(context.concrete(ty)?)
    }

    /// Unlike `layout_of`, this faults on a type with no layout.
    fn layout_from<level l>(
        &mut self,
        context: &Context,
        source: GenericArg,
    ) -> Result<Layout, Outcome>
        logic l
        requires { (Suits {l}) self.old.types context.now }
        ensures { OnOk result ((Grows {l}) self.old.types self.new.types) }
    {
        let ty = self.read_generic(context, source)?;
        or_fault(self.types.layout(ty), Fault::NoLayout)
    }

    pub(crate) fn const_value<level l>(&self, argument: Concrete) -> Result<Value, Fault>
        logic l
        requires { (Owns {l}) self.now.types argument }
        ensures { IfOk result (IsPlain {l}) }
    {
        match self.types.view(argument) {
            View::Const(number) => Ok(Value::usize(number)),
            _ => Err(Fault::InvalidGenericArgument),
        }
    }

    fn is_same<level l>(
        &mut self,
        context: &Context,
        left: GenericArg,
        right: GenericArg,
    ) -> Result<Value, Outcome>
        logic l
        requires { (Suits {l}) self.old.types context.now }
        ensures { (Gives {l}) self.old.types self.new.types (Fits {l}) result }
    {
        let left = self.read_any(context, left)?;
        let right = self.read_any(context, right)?;
        Ok(Value::Bool(left == right))
    }

    fn any_pointer<level l>(&mut self, symbol: Symbol) -> Value
        logic l
        requires { (Names {l}) self.old.types symbol }
        ensures { (self.new.types ≡ self.old.types) × (IsPlain {l}) result }
    {
        Value::Pointer(self.types.any_pointer(symbol, &mut self.world.choices))
    }

    /// A C pointer is a bare code address, so no Rattle pointer can be made from it.
    fn function_pointer<level l>(
        &mut self,
        context: &Context,
        target: &FunctionRef<'_>,
    ) -> Result<Value, Outcome>
        logic l
        requires { (Suits {l}) self.old.types context.now }
        ensures { (Gives {l}) self.old.types self.new.types (Fits {l}) result }
    {
        require(
            !matches!(target, FunctionRef::IndirectC(_)),
            Fault::InvalidFunctionPointer,
        )?;
        let callee = self.read_callee(context, target)?;
        Ok(self.any_pointer(Symbol::Function(callee)))
    }

    fn thread_local_pointer<level l>(&mut self, id: ItemId) -> Result<Value, Outcome>
        logic l
        ensures { (Gives {l}) self.old.types self.new.types (Fits {l}) result }
    {
        let Some(Declaration::ThreadLocal(item)) = self.types.declaration(id) else {
            return Err(Outcome::Faulted(Fault::UnknownItem(id)));
        };
        let context = self.item_context(item.terms.clone())?;
        let layout = or_fault(
            self.types.layout(context.concrete(item.ty)?),
            Fault::NoLayout,
        )?;

        match self
            .world
            .find_thread_local(id, layout.size(), layout.align())
        {
            Some(pointer) => Ok(Value::Pointer(pointer)),
            None => Err(Outcome::Aborted(AbortKind::StackOverflow)),
        }
    }
}
