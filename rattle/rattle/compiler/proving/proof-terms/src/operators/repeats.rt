// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `[CONSTANT; count]`, where the type isn't `Copy`. The checker's `Proofs/Repeating` has the rules.
//!
//! A proof doesn't know the constant's bytes. So each value of the type has to own nothing, unless the
//! constant is `None`.

use crate::Unsupported;
use crate::builder::Builder;
use crate::certificate::tables::CalleeRow;
use crate::handles::{Rvalue, Statement, Variable};
use crate::ownership::values::Value;
use crate::terms::expr::Expr;
use crate::terms::forms::{Form, lang_of};
use crate::terms::instances::Type;
use crate::walks::{Fold, Visit};
use base::ItemId;
use statements::Library;
use types::{Head, HeadRef, ItemRef, KindRef, LangItem};

const OWNS_SOMETHING: &str =
    "a repeat of a constant whose type may own something; use `array::from_fn`";

#[derive(Drop)]
enum Part<'a> {
    Type(Type<'a>),
    Variant(Vec<Type<'a>>),
}

#[derive(Clone, Copy)]
enum Whole<'a> {
    /// With its `IsDeclared`.
    Data(Expr<'a>),
    /// With its rule, which takes its element's law.
    Array(Expr<'a>),
    Variant,
}

type Walk<'a> = Fold<Part<'a>, Whole<'a>, Expr<'a>>;

impl<'a> Builder<'a> {
    /// Gives the array's model, and that it is the constant's so many times.
    pub(crate) fn repeat_constant(
        &mut self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        constant: Variable<'a>,
        (argument, value): (Expr<'a>, Value<'a>),
    ) -> Result<(Expr<'a>, Expr<'a>), Unsupported> {
        let (x, element) = (self.exprs, self.array(ty)?.0);
        let is_none = self.is_repeated_as_none(element, constant, value);
        let row = self.repeat_row(variable, ty, is_none)?;
        let (number, regions) = (x.number(self.callee_number(row)), self.lifetimes_in(ty));
        let call = [number, x.list(&regions), x.list(&[argument])];
        self.setting_step("call", variable, ty, &call);

        let mut required = x.unit();
        if is_none {
            let decode = x.function(&["model"], self.decode(element, x.the("model")));
            let shown = [decode, value.model, x.refl(), x.along(value.typed.path)];
            required = x.call("is_not_some", &shown);
        }
        self.show_pointer_goals(x.lifted(required));

        let model = self.assume("result");
        Ok((model, x.lowered(self.assume("is"))))
    }

    fn repeat_row(
        &mut self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        is_none: bool,
    ) -> Result<CalleeRow<'a>, Unsupported> {
        let (x, array) = (self.exprs, self.numbered(ty, &mut 0));
        let (element, length) = self.array(&array)?;
        let Some(mir) = self.mir_type(ty) else {
            return self.unsupported(OWNS_SOMETHING);
        };
        let place = [
            x.number(self.local_of(variable)),
            x.number(self.type_number(ty)),
            mir,
        ];

        self.begin_callee();
        let (holds, twice) = if is_none {
            ("IsNotSome", self.none_twice(element))
        } else {
            ("IsAnyModel", self.always_twice(element)?)
        };
        let rest = [
            self.constant(length),
            x.library(holds),
            self.has_slices(),
            x.function(&["regions"], self.type_name(element)),
            x.function(&["regions", "model", "holds"], twice),
        ];
        let rule = x.apply(x.call("repeat_callee", &[self.own_givens()]), &place);

        let (given, made) = (self.scheme(element), self.scheme(&array));
        let info = [x.call("to_copies", &place), x.list(&[given]), made];
        Ok(CalleeRow {
            info: x.call("operator_info", &info),
            meaning: x.apply(rule, &rest),
        })
    }

    // `None`

    fn is_repeated_as_none(&self, ty: &Type<'a>, constant: Variable<'a>, value: Value<'a>) -> bool {
        if lang_of(ty.named) != Some(LangItem::Option) {
            return false;
        }
        for (term, id) in &self.walk.constant_values {
            if *term == value.typed.term {
                return self.plan.first_variants.contains(&lower::value_id(*id));
            }
        }
        matches!(self.assigned_to(constant), Some(Rvalue::Construct(0, _)))
    }

    /// What makes a temporary, unless a call does.
    pub(crate) fn assigned_to(&self, temporary: Variable<'a>) -> Option<Rvalue<'a>> {
        for point in self.function.body().points() {
            if let Statement::Assign(variable, value) = self.function.statement(point)
                && variable == temporary
            {
                return Some(value);
            }
        }
        None
    }

    fn none_twice(&self, ty: &Type<'a>) -> Expr<'a> {
        let x = self.exprs;
        let variants = [
            x.constantly(x.unit()),
            x.call("never_some", &[x.the("model"), x.the("holds")]),
        ];
        let each = x.nested(&variants, x.unit());
        x.call("data_twice", &[self.declared(ty), x.the("model"), each])
    }

    // Any value

    /// The logic's `Twice`, at any `model`.
    fn always_twice(&mut self, ty: &Type<'a>) -> Result<Expr<'a>, Unsupported> {
        let (x, mut walk) = (self.exprs, Fold::new());
        let mut visit = Visit::Enter(Part::Type(ty.clone()));
        for _ in 0..self.plan.items().limits().max_goal_types() {
            visit = match visit {
                Visit::Enter(Part::Type(it)) => self.enter_twice(&mut walk, &it)?,
                Visit::Enter(Part::Variant(fields)) => walk.after(
                    fields.into_iter().map(Part::Type).collect(),
                    Whole::Variant,
                ),
                Visit::Leave(Whole::Variant, fields) => walk.value(self.fields_twice(&fields)),
                Visit::Leave(Whole::Data(declared), variants) => {
                    let shown = [declared, x.the("model"), x.nested(&variants, x.unit())];
                    walk.value(x.call("data_twice", &shown))
                }
                Visit::Leave(Whole::Array(rule), element) => {
                    let law = x.function(&["model"], element.first().copied().unwrap_or(x.unit()));
                    walk.value(x.apply(rule, &[law, x.the("model")]))
                }
                Visit::Done(proof) => return Ok(proof),
            };
        }
        self.unsupported("a copy of a type that is too large for `--search-depth`")
    }

    fn fields_twice(&self, fields: &[Expr<'a>]) -> Expr<'a> {
        let (x, mut each) = (self.exprs, Vec::new());
        for field in fields {
            each.push(x.function(&["model"], *field));
        }
        x.constantly(x.nested(&each, x.unit()))
    }

    fn enter_twice(
        &mut self,
        walk: &mut Walk<'a>,
        ty: &Type<'a>,
    ) -> Result<Visit<Part<'a>, Whole<'a>, Expr<'a>>, Unsupported> {
        let x = self.exprs;
        if let Some(law) = self.owns_nothing(ty) {
            return Ok(walk.value(x.call("nothing_twice", &[law, x.the("model")])));
        }
        if self.has_plain_fields_to_repeat(ty) {
            let variants = self
                .field_types(ty)
                .into_iter()
                .map(Part::Variant)
                .collect();
            return Ok(walk.after(variants, Whole::Data(self.declared(ty))));
        }
        if !self.may_be_copied(ty) {
            let Form::Array { element, length } = ty.form() else {
                return self.unsupported(OWNS_SOMETHING);
            };
            let array = [
                self.has_slices(),
                self.type_name(element),
                self.constant(length),
            ];
            let rule = Whole::Array(x.call("array_twice", &array));
            return Ok(walk.after(vec![Part::Type(element.clone())], rule));
        }

        let is_copy = self.is_copy(ty)?;
        let laws = x.call("copy_laws", &[self.own_givens(), is_copy]);
        Ok(walk.value(x.call("copy_twice", &[laws, x.the("model")])))
    }

    fn has_plain_fields_to_repeat(&self, ty: &Type<'a>) -> bool {
        self.is_declared_here(ty) && !self.has_hidden_fields(ty.named)
    }

    /// Whether each type that it names, other than behind a pointer, has an impl of `Copy`.
    fn may_be_copied(&self, ty: &Type<'a>) -> bool {
        let mut pending = vec![ty.clone()];
        while let Some(next) = pending.pop() {
            match next.head {
                Head::Named(id) if !self.has_copy_impl(id) => return false,
                Head::Named(_) if !next.lifetimes.is_empty() => {}
                Head::Named(_) | Head::Tuple | Head::Array => {
                    pending.extend_from_slice(&next.parts)
                }
                _ => {}
            }
        }
        true
    }

    fn has_copy_impl(&self, id: ItemId) -> bool {
        for marker in self.plan.markers_of(id) {
            if let KindRef::Impl(it) = &marker.kind()
                && let Some(of) = it.trait_of()
                && of.item().lang() == Some(LangItem::Copy)
            {
                return true;
            }
        }
        self.plan.hidden_copy(id).is_some()
    }

    /// The logic's `OwnsNothing`, if it is one of core's atomics.
    pub(crate) fn owns_nothing(&self, ty: &Type<'a>) -> Option<Expr<'a>> {
        let (x, HeadRef::Named(it)) = (self.exprs, ty.named) else {
            return None;
        };
        let item = it.item();
        if !self.is_atomic(item) {
            return None;
        }

        // Its law asks that its argument is a scalar.
        let is_met = x.lifted(x.refl());
        let ownership = self.import(&Library::Contracts.cite(item, "ownership"), &[]);
        let shown = [
            self.type_name(ty),
            self.import(&Library::Specs.cite(item, "first_values"), &[]),
            x.call("defined_by", &[self.own_givens(), ownership, x.refl()]),
            x.refl(),
            x.constantly(x.constantly(x.refl())),
            x.constantly(is_met),
        ];
        Some(x.call("owns_nothing", &shown))
    }

    fn is_atomic(&self, item: ItemRef<'a>) -> bool {
        let core = ItemId::root(item.krate());
        let (atomic, cell) = (core.child("sync").child("atomic"), core.child("cell"));
        self.plan.items().lang(LangItem::UnsafeCell) == Some(cell.child("UnsafeCell"))
            && item.id() == atomic.child("plain").child("Atomic")
    }
}
