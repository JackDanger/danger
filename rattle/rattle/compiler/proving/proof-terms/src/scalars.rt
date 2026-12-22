// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Scalar types, literals and constructors.

use crate::Unsupported;
use crate::builder::Builder;
use crate::handles::steps::Step;
use crate::handles::{Operand, Operands, Rvalue, Ty, Variable};
use crate::ownership::values::{Typed, Value};
use crate::terms::expr::{Expr, Node};
use crate::terms::instances::Type;
use types::{FloatTy, Head, IntTy, ProofView, Scalar, WideBits};

/// A word's size depends on the target, so it has none.
pub(crate) fn fixed_width(int: IntTy) -> Option<u32> {
    match int {
        IntTy::U8 | IntTy::I8 => Some(8),
        IntTy::U16 | IntTy::I16 => Some(16),
        IntTy::U32 | IntTy::I32 => Some(32),
        IntTy::U64 | IntTy::I64 => Some(64),
        IntTy::U128 | IntTy::I128 => Some(128),
        IntTy::Usize | IntTy::Isize => None,
    }
}

/// Whether it is a literal that only a 64-bit target has.
fn is_wide_word(scalar: Scalar, bits: u64) -> bool {
    match scalar {
        Scalar::Int(IntTy::Usize) => bits > u32::MAX as u64,
        Scalar::Int(IntTy::Isize) => bits > i32::MAX as u64,
        _ => false,
    }
}

const HOST_FACTS: &str = "RattleDescriptions.Linking.HostFacts";

impl<'a> Builder<'a> {
    // Types

    /// Gives goals the target, if they may need a word's range, a type's facts or a static's value.
    pub(crate) fn note_target(&mut self) {
        let (x, table) = (self.exprs, self.function.table());
        let is_needed = self.uses_a_static() || self.has_const_parameter();
        for ty in table.all() {
            if is_needed
                || self.slice_access(table.named(ty)).is_some()
                || matches!(table.head(ty), Head::Named(id) if self.plan.has_facts(id))
                || matches!(
                    table.head(ty),
                    Head::Scalar(Scalar::Int(IntTy::Usize | IntTy::Isize))
                )
            {
                let entry = self.begin_entry("target");
                let target = self.add_part(
                    entry,
                    "",
                    x.library("Target"),
                    x.field(x.the("declarations"), "target"),
                );
                self.note_lasting(entry);
                self.state.machine = Some(Typed::fixed(target));
                self.note_word_size(target);
                if self.knows_wide_words() {
                    self.note_wide_words(Typed::fixed(target));
                }
                return;
            }
        }
    }

    pub(crate) fn knows_wide_words(&self) -> bool {
        self.planned.has_wide_pointers() || self.plan.knows_word_size
    }

    fn note_word_size(&mut self, target: Expr<'a>) {
        let (x, entry) = (self.exprs, self.begin_entry("target-width"));
        let sides = [
            x.library("Natural"),
            x.call("address_space", &[target]),
            x.call("natural_power", &[x.number(2), x.library("usize_bits")]),
        ];
        let givens = self.own_givens();
        let used = self.is_used((HOST_FACTS, "on_this_target"), &[]);
        let proof = x.call("word_size", &[givens, used]);
        self.add_part(entry, "", x.call("Equal", &sides), proof);
    }

    /// The function's theorem assumes that pointers have 64 bits, so its goals may too.
    fn note_wide_words(&mut self, target: Typed<'a>) {
        let (x, entry) = (self.exprs, self.begin_entry("wide_words"));
        let size = self.equation(
            x.library("PointerSize"),
            target.field(x, "pointer_size"),
            Typed::fixed(x.library("bits64")),
        );
        let is_wide = self.wide_pointers();
        self.add_fact(entry, "pointer_size", size, is_wide);

        let space = self.equation(
            x.library("Natural"),
            Typed::apply(x, x.library("address_space"), &[target]),
            Typed::fixed(x.call("natural_power", &[x.number(2), x.number(64)])),
        );
        let computes = x.call("address_space", &[self.with_known_size(target).path]);
        self.add_fact(entry, "address_space", space, x.along(computes));
    }

    fn machine_target(&self) -> Typed<'a> {
        match self.state.machine {
            Some(it) => it,
            None => self.lost("a `usize` or an `isize` that the function's types don't show"),
        }
    }

    pub(crate) fn format(&self, format: FloatTy) -> Expr<'a> {
        match format {
            FloatTy::Binary32 => self.exprs.library("binary32"),
            FloatTy::Binary64 => self.exprs.library("binary64"),
        }
    }

    /// Of one whose width is the same on every target.
    pub(crate) fn int_name(&self, int: IntTy) -> Expr<'a> {
        self.fixed_int(int).unwrap_or(self.exprs.unit())
    }

    fn fixed_int(&self, int: IntTy) -> Option<Expr<'a>> {
        let x = self.exprs;
        match int {
            IntTy::U8 => Some(x.library("u8")),
            IntTy::U16 => Some(x.library("u16")),
            IntTy::U32 => Some(x.library("u32")),
            IntTy::U64 => Some(x.library("u64")),
            IntTy::I8 => Some(x.library("i8")),
            IntTy::I16 => Some(x.library("i16")),
            IntTy::I32 => Some(x.library("i32")),
            IntTy::I64 => Some(x.library("i64")),
            IntTy::U128 => Some(self.import(&quote::constructor("u128"), &[])),
            IntTy::I128 => Some(self.import(&quote::constructor("i128"), &[])),
            IntTy::Usize | IntTy::Isize => None,
        }
    }

    /// Its `IntTy`, as a goal names it.
    pub(crate) fn int_ty(&self, int: IntTy) -> Typed<'a> {
        let x = self.exprs;
        let word = match self.fixed_int(int) {
            Some(fixed) => return Typed::fixed(fixed),
            None if int.is_signed() => x.library("signed_word"),
            None => x.library("unsigned_word"),
        };
        Typed::apply(x, word, &[self.machine_target()])
    }

    /// Its type in MIR.
    pub(crate) fn scalar_ty(&self, scalar: Scalar) -> Expr<'a> {
        let x = self.exprs;
        match scalar {
            Scalar::Unit => x.library("ty_unit"),
            Scalar::Bool => x.library("ty_bool"),
            Scalar::Char => x.call("ty_int", &[x.library("u32")]),
            Scalar::Int(int) => match self.fixed_int(int) {
                Some(fixed) => x.call("ty_int", &[fixed]),
                None if int.is_signed() => x.library("ty_isize"),
                None => x.library("ty_usize"),
            },
            Scalar::Float(format) => x.call("ty_float", &[self.format(format)]),
            Scalar::MaybeNan(format) => x.call("ty_maybe_nan", &[self.format(format)]),
        }
    }

    /// Its `Sort`, as a goal names it.
    pub(crate) fn sort(&self, scalar: Scalar) -> Typed<'a> {
        let x = self.exprs;
        Typed::fixed(match scalar {
            Scalar::Unit => x.library("no_operators"),
            Scalar::Bool => x.library("booleans"),
            Scalar::Char => x.call("int_sort", &[x.library("u32")]),
            Scalar::Int(int) => match self.fixed_int(int) {
                Some(fixed) => x.call("int_sort", &[fixed]),
                None => {
                    return Typed::apply(
                        x,
                        x.library("sort_of"),
                        &[self.machine_target(), Typed::fixed(self.scalar_ty(scalar))],
                    );
                }
            },
            Scalar::Float(format) => x.call(
                "floats",
                &[x.call("plain_float", &[self.format(format)])],
            ),
            Scalar::MaybeNan(format) => x.call(
                "floats",
                &[x.call("float_or_nan", &[self.format(format)])],
            ),
        })
    }

    /// An operator sees a `char` as a `u32`.
    pub(crate) fn as_scalar(&self, head: Head) -> Result<Scalar, Unsupported> {
        match head {
            Head::Scalar(Scalar::Char) => Ok(Scalar::Int(IntTy::U32)),
            Head::Scalar(scalar) => Ok(scalar),
            _ => self.unsupported("a cast from a number to a pointer, or of a function pointer"),
        }
    }

    pub(crate) fn scalar_of(&self, operand: Operand<'a>) -> Result<Scalar, Unsupported> {
        self.as_scalar(
            self.function
                .table()
                .head(self.function.operand_type(operand)),
        )
    }

    // Ranges

    /// One more than the type's greatest value.
    pub(crate) fn unsigned_limit(&self, int: IntTy) -> Typed<'a> {
        let x = self.exprs;
        match fixed_width(int) {
            Some(width) => Typed::fixed(x.call("natural_power", &[x.number(2), x.number(width)])),
            None => Typed::apply(x, x.library("address_space"), &[self.machine_target()]),
        }
    }

    pub(crate) fn in_range(&self, scalar: Scalar, value: Typed<'a>) -> Typed<'a> {
        let x = self.exprs;
        if let Scalar::Int(int) = scalar
            && !int.is_signed()
        {
            let limit = self.unsigned_limit(int);
            return Typed::apply(x, x.library("NaturalLess"), &[value, limit]);
        }
        Typed::apply(x, x.library("InRange"), &[self.sort(scalar), value])
    }

    /// That a literal, which goals see as `term`, is in range.
    pub(crate) fn literal_range(&mut self, int: IntTy, bits: u64, term: Expr<'a>) -> Expr<'a> {
        let (x, scalar) = (self.exprs, Scalar::Int(int));
        let lemma = match (self.fixed_int(int), fixed_width(int)) {
            (Some(fixed), _) if int.is_signed() => x.call("literal_fits", &[fixed, term]),
            (_, Some(width)) => {
                let limit = x.call("natural_power", &[x.number(2), x.number(width)]);
                x.call("literal_below", &[term, limit])
            }
            _ if is_wide_word(scalar, bits) => {
                self.tables.has_wide_words = true;
                let target = x.field(x.the("declarations"), "target");
                let lemma = if int.is_signed() {
                    x.library("literal_is_wide_isize")
                } else {
                    x.library("literal_is_wide_usize")
                };
                let proof = x.apply(lemma, &[target, self.pointer_size(), term, x.refl()]);
                return self.in_range(scalar, Typed::fixed(term)).forward(x, proof);
            }
            _ if int.is_signed() => x.call("literal_is_isize", &[self.machine_target().term, term]),
            _ => x.call("literal_is_usize", &[self.machine_target().term, term]),
        };
        x.apply(lemma, &[x.refl()])
    }

    // Values

    pub(crate) fn literal(
        &mut self,
        ty: Ty<'a>,
        bits: u64,
    ) -> Result<(Expr<'a>, Value<'a>), Unsupported> {
        let head = self.function.table().head(ty);
        if let Head::Scalar(scalar) = head {
            self.check_bits(scalar, bits as u128)?;
        }
        let (x, scalar) = (self.exprs, self.as_scalar(head)?);
        self.tables.has_wide_words |= is_wide_word(scalar, bits);

        let arguments = [self.scalar_ty(scalar), x.add(Node::Number(bits))];
        Ok((
            x.call("literal", &arguments),
            Value {
                model: x.call("model_of_bits", &arguments),
                typed: self.literal_term(scalar, bits),
            },
        ))
    }

    pub(crate) fn wide_literal(
        &mut self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        bits: WideBits,
    ) -> Result<Value<'a>, Unsupported> {
        let (x, scalar) = (self.exprs, self.as_scalar(ty.head)?);
        let number = x.add(Node::WideNumber(bits));
        let arguments = [self.scalar_ty(scalar), number];
        self.setting_step("assign", variable, ty, &[x.call("literal", &arguments)]);

        let typed = if scalar == Scalar::Int(IntTy::U128) {
            Typed::fixed(number)
        } else if bits.get() <= u128::MAX / 2 {
            Typed::fixed(x.call("integer_of_natural", &[number]))
        } else {
            Typed::apply(
                x,
                x.library("key_value"),
                &[self.sort(scalar), Typed::fixed(number)],
            )
        };
        let model = x.call("model_of_bits", &arguments);
        Ok(Value { model, typed })
    }

    /// The sort at which goals read a switch's keys. A negative `isize` has all 64 bits.
    pub(crate) fn sort_of_keys(&mut self, scalar: Scalar, keys: &[u64]) -> Typed<'a> {
        if scalar != Scalar::Int(IntTy::Isize) || keys.iter().all(|key| *key <= i32::MAX as u64) {
            return self.sort(scalar);
        }

        self.tables.has_wide_words = true;
        let x = self.exprs;
        Typed {
            term: self.sort(Scalar::Int(IntTy::I64)).term,
            path: x.on(x.call("wide_sort", &[self.pointer_size()])),
        }
    }

    pub(crate) fn wide_pointers(&self) -> Expr<'a> {
        let (x, givens, mut used) = (self.exprs, self.own_givens(), self.exprs.refl());
        if self.has_one_entry() {
            let fact = [x.number(2), self.logic(HOST_FACTS, "Has64BitPointers", &[])];
            used = self.is_used(("RattleDescriptions.Use", "of_the_host"), &fact);
        }
        x.call("wide_pointers", &[givens, used])
    }

    /// Shows that pointers have 64 bits, if a literal or a key needs that.
    pub(crate) fn pointer_size(&self) -> Expr<'a> {
        let x = self.exprs;
        if self.tables.has_wide_words {
            self.wide_pointers()
        } else {
            x.unit()
        }
    }

    pub(crate) fn literal_term(&self, scalar: Scalar, bits: u64) -> Typed<'a> {
        let (x, number) = (self.exprs, self.exprs.add(Node::Number(bits)));
        Typed::fixed(match scalar {
            Scalar::Unit => x.unit(),
            Scalar::Bool => x.truth(bits == 1),
            Scalar::Char => number,
            Scalar::Int(int) if !int.is_signed() => number,
            Scalar::Int(IntTy::Isize) if bits > i32::MAX as u64 => {
                let decodes = x.call(
                    "as_wide",
                    &[
                        self.pointer_size(),
                        x.call("model_of_bits", &[self.scalar_ty(scalar), number]),
                    ],
                );
                return self.after_equation(
                    decodes,
                    Typed::fixed(self.signed_term(IntTy::I64, bits)),
                );
            }
            Scalar::Int(int) => self.signed_term(int, bits),
            Scalar::Float(format) | Scalar::MaybeNan(format) => x.call(
                "float_of_bits",
                &[self.format(format), number],
            ),
        })
    }

    pub(crate) fn signed_term(&self, int: IntTy, bits: u64) -> Expr<'a> {
        let x = self.exprs;
        if matches!(fixed_width(int), Some(width) if Some(bits.leading_zeros()) == 64u32.checked_sub(width))
        {
            let negated = 0u64.wrapping_sub(bits) & u64::MAX.wrapping_shr(bits.leading_zeros());
            let size = x.add(Node::Number(negated));
            return x.call("integer_neg", &[x.call("integer_of_natural", &[size])]);
        }
        x.call("integer_of_natural", &[x.add(Node::Number(bits))])
    }

    pub(crate) fn compute(
        &mut self,
        value: Rvalue<'a>,
        ty: &Type<'a>,
        variable: Variable<'a>,
        step: &Step<'a>,
    ) -> Result<Value<'a>, Unsupported> {
        match value {
            Rvalue::Construct(_, elements) if ty.head == Head::Array => self.list_values(
                elements, ty, variable,
            ),
            Rvalue::ToPointer(callee) => self.make_pointer(callee, ty, variable),
            Rvalue::BorrowStatic(id) => self.borrow_static(id, ty, variable),
            Rvalue::Address(place) => self.point_to_referent(
                place,
                ty,
                variable,
                self.name_of(step)?,
            ),
            Rvalue::ConstValue(constant) => self.read_constant(constant, ty, variable),
            Rvalue::Construct(variant, fields) => self.construct(
                variant, fields, ty, variable, step,
            ),
            _ => self.operator(value, ty, variable, step),
        }
    }

    fn read_constant(
        &mut self,
        constant: Ty<'a>,
        ty: &Type<'a>,
        variable: Variable<'a>,
    ) -> Result<Value<'a>, Unsupported> {
        let (x, argument) = (self.exprs, self.plain_type(constant));
        let number = self.constant(&argument);
        self.setting_step(
            "read_constant",
            variable,
            ty,
            &[x.number(self.term_of(constant)?)],
        );

        let fits = self.is_usize(&argument)?;
        for proof in [number, x.refl(), fits] {
            self.show(proof);
        }
        Ok(Value {
            model: x.call("number", &[number]),
            typed: Typed::fixed(number),
        })
    }

    fn list_values(
        &mut self,
        elements: Operands<'a>,
        ty: &Type<'a>,
        variable: Variable<'a>,
    ) -> Result<Value<'a>, Unsupported> {
        let (x, (arguments, values)) = (
            self.exprs,
            self.arguments(&self.function.operands(elements))?,
        );
        self.setting_step("list_values", variable, ty, &[arguments]);

        let mut all = Value {
            model: x.library("nil"),
            typed: Typed::fixed(x.list(&[])),
        };
        for value in values.iter().rev() {
            all = Value {
                model: x.call("pair", &[value.model, all.model]),
                typed: Typed::apply(x, x.library("cons"), &[value.typed, all.typed]),
            };
        }
        Ok(all)
    }

    fn construct(
        &mut self,
        variant: u32,
        fields: Operands<'a>,
        ty: &Type<'a>,
        variable: Variable<'a>,
        step: &Step<'a>,
    ) -> Result<Value<'a>, Unsupported> {
        let (x, operands, whole) = (
            self.exprs,
            &self.function.operands(fields),
            self.function.places().of(variable),
        );
        let has_constructor = match self.definition(self.named_at(whole)) {
            Some(_) if self.has_model(self.named_at(whole)) || self.hides_fields(whole) => true,
            Some(definition) if definition.proof_view() != ProofView::Custom => {
                definition.is_enum()
            }
            None if self.head_of(whole) == Head::Tuple => false,
            _ => return self.unsupported("a literal of this type"),
        };

        let (arguments, values) = self.arguments(operands)?;
        self.note_opened(ty);
        let has_goal = self.has_invariant(self.head_of(whole));
        if has_goal {
            self.setting_step(
                "construct_valid",
                variable,
                ty,
                &[x.number(variant), arguments],
            );
        } else {
            self.setting_step("construct", variable, ty, &[x.number(variant), arguments]);
        }

        let mut models = x.library("nil");
        for value in values.iter().rev() {
            models = x.call("pair", &[value.model, models]);
        }
        let fields: Vec<Typed<'a>> = values.iter().map(|it| it.typed).collect();
        let typed = if has_constructor {
            self.variant_of(ty, variant, models, &fields)
        } else {
            self.struct_of(whole, &fields)
        };
        if has_goal {
            let goal = match self.invariant_of(ty, typed, variant, &fields) {
                Some(claim)
                    if let Some(proof) = self.cloned_invariant(ty.head, variant, claim.term) =>
                    self.ask_answered(step.name().unwrap_or("invariant"), claim, proof),
                Some(claim) if let Some(proof) = self.invariant_of_literal(ty, &fields) =>
                    claim.backward(x, x.convert(claim.term, proof, true)),
                Some(claim) => self.ask_invariant(
                    step.name().unwrap_or("invariant"),
                    ty.named,
                    variant,
                    claim,
                ),
                None => x.unit(),
            };
            self.show(goal);
        }
        Ok(Value {
            model: x.call("pair", &[x.call("number", &[x.number(variant)]), models]),
            typed,
        })
    }
}
