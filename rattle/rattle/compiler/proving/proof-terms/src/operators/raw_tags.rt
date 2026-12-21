// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bytes of an enum that is just its tag. The checker takes the read as a call.

use crate::Unsupported;
use crate::builder::Builder;
use crate::certificate::tables::CalleeRow;
use crate::flow::variant_sums::{Numbered, TagRead};
use crate::handles::{Operand, Place, Variable};
use crate::ownership::values::Value;
use crate::terms::expr::{Expr, Node};
use crate::terms::instances::Type;
use types::{Head, IntTy, Scalar};

/// What the checker's rule is about, and what it gave.
#[derive(Clone, Copy)]
struct Read<'a> {
    int: IntTy,
    place: Place<'a>,
    counts: Expr<'a>,
    tags: Expr<'a>,
    made: Expr<'a>,
    /// The rule's `IsTagOf`.
    fact: Expr<'a>,
}

fn bits_in(int: IntTy, discriminant: i128) -> Option<u64> {
    let width = match int {
        IntTy::U8 | IntTy::I8 => 8,
        IntTy::U16 | IntTy::I16 => 16,
        IntTy::U32 | IntTy::I32 => 32,
        IntTy::U64 | IntTy::I64 => 64,
        _ => return None,
    };
    u64::try_from(discriminant.cast_unsigned() & u128::MAX.wrapping_shr(128 - width)).ok()
}

impl<'a> Builder<'a> {
    pub(super) fn read_raw_tag(
        &mut self,
        operand: Operand<'a>,
        ty: &Type<'a>,
        variable: Variable<'a>,
        name: &str,
    ) -> Result<Value<'a>, Unsupported> {
        let (Operand::Copy(source) | Operand::Move(source), Head::Scalar(Scalar::Int(int))) = (
            operand, ty.head,
        ) else {
            return self.unsupported("this read of a tag");
        };
        let (x, from) = (self.exprs, self.type_as_held(operand));
        let (mut bits, mut tags, mut counts) = (Vec::new(), Vec::new(), Vec::new());
        for discriminant in statements::discriminants(self.data(&from)?) {
            let Some(tag) = bits_in(int, discriminant) else {
                return self.unsupported("this read of a tag");
            };
            bits.push(tag);
            tags.push(x.add(Node::Number(tag)));
            counts.push(x.number(0));
        }
        let (counts, tags) = (self.name_if_long(&counts), self.name_if_long(&tags));

        // The facts below are about the operand, so it is forgotten after them.
        let way = if let Operand::Move(_) = operand {
            "move_of"
        } else {
            self.note_copied(&from);
            "copy_of"
        };
        let argument = x.call(way, &[self.local(source)]);
        self.call_for_tag(operand, argument, int, &from, ty, variable, [counts, tags])?;
        let read = Read {
            int,
            place: self.function.places().of(source),
            counts,
            tags,
            made: self.assume("result"),
            fact: x.lowered(self.assume("is")),
        };

        let value = if self.compares_tags() && !int.is_signed() {
            self.describe_position(read, ty, name)
        } else {
            self.describe_discriminant(read, ty, name, &bits)
        };
        if let Operand::Move(_) = operand {
            self.forget(source);
        }
        Ok(value)
    }

    fn call_for_tag(
        &mut self,
        operand: Operand<'a>,
        argument: Expr<'a>,
        int: IntTy,
        from: &Type<'a>,
        ty: &Type<'a>,
        variable: Variable<'a>,
        [counts, tags]: [Expr<'a>; 2],
    ) -> Result<(), Unsupported> {
        let (x, int) = (self.exprs, self.int_name(int));
        let Some(declared) = self.plan.declared(self.data(from)?.id()) else {
            return self.unsupported("this read of a tag");
        };
        if !self.lifetimes_in(from).is_empty() {
            return self.unsupported("the tag of an enum with a lifetime");
        }

        let parts = [
            self.own_givens(),
            self.givens_about(from),
            self.declared(from),
            self.import(&declared.mir(), &[]),
            int,
            counts,
            tags,
            x.nested(&[x.refl(); 4], x.refl()),
        ];
        let named = self.import(&self.generic_arg(self.function.operand_type(operand)), &[]);
        self.begin_callee();
        let info = x.call(
            "tag_info",
            &[int, named, self.scheme(from), self.scheme(ty)],
        );
        let meaning = x.call("tag_callee", &parts);
        let number = x.number(self.callee_number(CalleeRow { info, meaning }));
        self.setting_step(
            "call",
            variable,
            ty,
            &[number, x.list(&[]), x.list(&[argument])],
        );
        self.show_pointer_goals(x.unit());
        Ok(())
    }

    fn about_tag(&self, lemma: &str, read: Read<'a>) -> Expr<'a> {
        let whole = self.value_at(read.place).model;
        let parts = [
            self.int_name(read.int),
            read.counts,
            read.tags,
            whole,
            read.made,
        ];
        self.exprs.call(lemma, &parts)
    }

    /// A derived comparison's proof goes by positions.
    fn describe_position(&mut self, read: Read<'a>, ty: &Type<'a>, name: &str) -> Value<'a> {
        let (x, is_tagged) = (self.exprs, self.exprs.field(read.fact, "is_tagged"));
        let position = self
            .describe_variant(&self.tag_type(), read.place, name, read.counts, is_tagged)
            .typed
            .term;

        let entry = self.begin_entry(name);
        let value = self.add_unknown(entry, "value", ty, read.made);
        let tag = x.call("tag_at", &[read.tags, position]);
        let claim = x.call("Equal", &[x.library("Natural"), value.typed.term, tag]);
        let proof = x.apply(self.about_tag("unsigned_tag", read), &[x.refl(), read.fact]);
        self.add_part(entry, "is_tag", claim, proof);
        let tells = x.call("Tells", &[read.tags, position]);
        self.add_part(entry, "tells", tells, x.field(read.fact, "tells"));
        value
    }

    /// Goals get its `value`, and then what that is for each variant.
    fn describe_discriminant(
        &mut self,
        read: Read<'a>,
        ty: &Type<'a>,
        name: &str,
        bits: &[u64],
    ) -> Value<'a> {
        let (x, entry) = (self.exprs, self.begin_entry(name));
        let value = self.add_unknown(entry, "value", ty, read.made);
        let number = value.typed.term;
        let (lemma, integer) = match read.int {
            IntTy::U8 | IntTy::U16 => ("short_tag_fits", x.call("integer_of_natural", &[number])),
            _ => ("signed_tag_fits", number),
        };
        if !matches!(read.int, IntTy::U32 | IntTy::U64 | IntTy::I64) {
            let proof = x.apply(self.about_tag(lemma, read), &[read.fact, x.refl()]);
            self.add_part(entry, "fits", x.call("FitsWord", &[integer]), proof);
        }

        let mut each = Vec::new();
        for &tag in bits {
            each.push(self.literal_term(Scalar::Int(read.int), tag).term);
        }
        let numbered = Numbered {
            number,
            ty: self.value_type(ty),
            each: &each,
            tag: Some(TagRead {
                about: [self.int_name(read.int), read.counts, read.tags],
                reader: self.reader(ty),
                made: read.made,
                fact: read.fact,
            }),
        };
        let is_tagged = x.field(read.fact, "is_tagged");
        self.add_ways(entry, read.place, read.counts, is_tagged, numbered);
        value
    }
}
