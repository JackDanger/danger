// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types and witnesses that a static's MIR names.

use super::Readers;
use crate::Unsupported;
use crate::builder::Builder;
use crate::terms::expr::count;
use crate::terms::forms::{Form, Outline};
use crate::terms::instances::{Instance, Type, with_all_parts};
use crate::terms::refusals::Flaw;
use base::ItemId;
use goals::{PointerMethod, ReadOnly};
use mir::{Declaration, List, PackedDeclaration, Static, Term, TermIndex};
use types::{Head, HeadRef, IntTy, ItemRef, KindRef, LangItem, ParameterRef, Scalar};

pub(super) const NOT_NAMED: &str =
    "a constant or a static with a `dyn` or a function pointer, whose code is built in or is at a pointer, a float, a `char`, a `u32`, a `usize` or an `isize`";

impl<'a> Builder<'a> {
    /// The one that holds the current values.
    pub(super) fn static_within(&self, walk: &Readers<'a>) -> Result<&'a ReadOnly, Unsupported> {
        let plan = self.plan;
        let within = walk.above.last().and_then(|it| plan.read_only(*it));
        self.found(within, Flaw::IllTyped)
    }

    /// What each of its terms stands for, if MIR says all of it.
    pub(super) fn named_in(&mut self, within: &'a PackedDeclaration) -> Vec<Option<Type<'a>>> {
        let mut earlier = Vec::new();
        if let Declaration::Static(Static { terms, .. }) = within.get() {
            for term in terms {
                let named = self.type_of_term(term, &earlier);
                earlier.push(named);
            }
        }
        earlier
    }

    fn type_of_term(&mut self, term: Term<'a>, earlier: &[Option<Type<'a>>]) -> Option<Type<'a>> {
        match term {
            Term::Type(ty) => plain_or_earlier(ty, earlier),
            Term::Const(value) => Some(Instance::number(value)),
            Term::FixedArray(element, length) => Some(Instance::array(
                &plain_or_earlier(element, earlier)?,
                &Instance::number(length),
            )),
            Term::Array(element, length) => Some(Instance::array(
                earlier.get(element as usize)?.as_ref()?,
                earlier.get(length as usize)?.as_ref()?,
            )),
            Term::Named(id, arguments) | Term::Impl(id, arguments) => self.item_at(
                id,
                all_of(arguments, earlier)?,
            ),
            _ => None,
        }
    }

    fn item_at(&mut self, id: ItemId, mut parts: Vec<Type<'a>>) -> Option<Type<'a>> {
        let mut outline = plain(HeadRef::Plain(Head::Tuple));
        if id == statements::bundle_id(parts.len()) {
            outline.head = HeadRef::Plain(Head::DynTable);
            for part in std::mem::take(&mut parts) {
                parts.push(self.drop_by_impl(&part).unwrap_or(part));
            }
        } else if id != statements::tuple_id(parts.len()) {
            let item = self.plan.closed().find(id)?;
            parts = self.with_markers(item, parts)?;
            outline.lifetimes = vec![self.exprs.list(&[]); item.generics().lifetimes().len()];
            outline.head = match item.kind() {
                KindRef::Type(it) => HeadRef::Named(it),
                KindRef::Impl(_) if item.lang() == Some(LangItem::DropForCopy) => HeadRef::BuiltIn(
                    self.lang_method(LangItem::Drop, 0)?.0,
                ),
                KindRef::Impl(it) => HeadRef::Impl(it),
                _ => return None,
            };
        }
        Some(self.formed(outline, parts))
    }

    /// The table at this term, if it calls a function pointer. MIR doesn't say what type that has, so it
    /// gets the signature of the `dyn`'s bound.
    pub(super) fn table_of_pointer(
        &mut self,
        within: &'a ReadOnly,
        term: TermIndex,
        object: &Type<'a>,
    ) -> Option<Type<'a>> {
        let Declaration::Static(Static { terms, .. }) = within.mir().get() else {
            return None;
        };
        let terms: Vec<Term<'a>> = terms.collect();
        let (call, calling) = self.call_of_pointer(object)?;
        let (id, arguments) = impl_at(&terms, term)?;
        if id.child("method") == call {
            return Some(calling);
        }
        if id != statements::bundle_id(arguments.len()) {
            return None;
        }

        let (pointer, dropping) = (
            calling.parts.first()?.clone(),
            self.plan.closed().lang(LangItem::DropForCopy)?,
        );
        let (mut parts, mut is_called) = (vec![pointer.clone()], false);
        for witness in arguments.skip(1) {
            let (id, _) = impl_at(&terms, witness)?;
            if id.child("method") == call {
                parts.push(calling.clone());
                is_called = true;
            } else if id == dropping.id() {
                let built_in = self.item_at(id, vec![pointer.clone()])?;
                parts.push(self.drop_by_impl(&built_in)?);
            } else {
                return None;
            }
        }
        is_called.then(|| self.formed(plain(HeadRef::Plain(Head::DynTable)), parts))
    }

    /// The method by which a function pointer meets the `dyn`'s first `Fn` bound, and the witness.
    fn call_of_pointer(&mut self, object: &Type<'a>) -> Option<(ItemId, Type<'a>)> {
        for bound in &object.parts {
            if let HeadRef::Bound { of, binds, .. } = bound.named
                && let [arguments, output] = bound.parts.as_slice()
                && let Form::Binding(_, result) = output.form()
                && let Some(method) = PointerMethod::new(of.item(), count(arguments.parts.len()))
            {
                let mut signature = vec![result.clone()];
                signature.extend_from_slice(&arguments.parts);
                let head = Head::Function {
                    binds,
                    is_unsafe: false,
                };
                let pointer = self.formed(plain(HeadRef::Plain(head)), signature);
                if has_word(&pointer) {
                    return None;
                }

                let forever = vec![self.exprs.list(&[]); binds as usize];
                let mut outline = plain(HeadRef::BuiltIn(of));
                outline.levels = bound.levels.clone();
                let parts = vec![pointer, self.opened(arguments, 0, &forever)];
                return Some((method.id(), self.formed(outline, parts)));
            }
        }
        None
    }

    /// The library's impl for a `Drop` by copy that a static names, since only the impl has methods.
    pub(crate) fn drop_by_impl(&mut self, witness: &Type<'a>) -> Option<Type<'a>> {
        let (HeadRef::BuiltIn(of), [_, by]) = (witness.named, witness.parts.as_slice()) else {
            return None;
        };
        if of.item().lang() != Some(LangItem::Drop)
            || !matches!(by.named, HeadRef::BuiltIn(it) if it.item().lang() == Some(LangItem::Copy))
        {
            return None;
        }
        let KindRef::Impl(it) = self.plan.closed().lang(LangItem::DropForCopy)?.kind() else {
            return None;
        };
        Some(self.formed(plain(HeadRef::Impl(it)), witness.parts.clone()))
    }

    /// An item's arguments. MIR has no term for a marker's witness, and a proof goes by the type.
    pub(super) fn with_markers(
        &mut self,
        item: ItemRef<'a>,
        passed: Vec<Type<'a>>,
    ) -> Option<Vec<Type<'a>>> {
        let forever = vec![self.exprs.list(&[]); item.generics().lifetimes().len()];
        let (mut passed, mut all) = (passed.into_iter(), Vec::new());
        for parameter in item.parameters() {
            let argument = match parameter {
                ParameterRef::Witness(bound) if bound.of.get().is_marker() => {
                    let subject = self.item_type(bound.subject, &forever, &[], &all);
                    self.formed(plain(HeadRef::BuiltIn(bound.of)), vec![subject])
                }
                _ => passed.next()?,
            };
            all.push(argument);
        }
        if passed.next().is_some() {
            return None;
        }
        Some(all)
    }
}

fn impl_at<'a>(terms: &[Term<'a>], term: TermIndex) -> Option<(ItemId, List<'a, TermIndex>)> {
    match terms.get(term as usize)? {
        Term::Impl(id, arguments) => Some((*id, arguments.clone())),
        _ => None,
    }
}

fn has_word(ty: &Type<'_>) -> bool {
    with_all_parts(ty).iter().any(|part| {
        matches!(
            part.head,
            Head::Scalar(Scalar::Int(IntTy::Usize | IntTy::Isize))
        )
    })
}

fn plain(head: HeadRef<'_>) -> Outline<'_> {
    Outline {
        head,
        lifetimes: Vec::new(),
        levels: Vec::new(),
    }
}

pub(super) fn all_of<'a>(
    terms: List<'_, TermIndex>,
    earlier: &[Option<Type<'a>>],
) -> Option<Vec<Type<'a>>> {
    let mut all = Vec::new();
    for term in terms {
        all.push(earlier.get(term as usize)?.clone()?);
    }
    Some(all)
}

/// A `char` and a `u32` are alike in MIR, so neither is known. A word differs between targets.
fn plain_or_earlier<'a>(ty: mir::Ty, earlier: &[Option<Type<'a>>]) -> Option<Type<'a>> {
    Some(Instance::scalar(match ty {
        mir::Ty::Unit => Scalar::Unit,
        mir::Ty::Bool => Scalar::Bool,
        mir::Ty::Int(mir::IntTy::U8) => Scalar::Int(IntTy::U8),
        mir::Ty::Int(mir::IntTy::U16) => Scalar::Int(IntTy::U16),
        mir::Ty::Int(mir::IntTy::U64) => Scalar::Int(IntTy::U64),
        mir::Ty::Int(mir::IntTy::U128) => Scalar::Int(IntTy::U128),
        mir::Ty::Int(mir::IntTy::I8) => Scalar::Int(IntTy::I8),
        mir::Ty::Int(mir::IntTy::I16) => Scalar::Int(IntTy::I16),
        mir::Ty::Int(mir::IntTy::I32) => Scalar::Int(IntTy::I32),
        mir::Ty::Int(mir::IntTy::I64) => Scalar::Int(IntTy::I64),
        mir::Ty::Int(mir::IntTy::I128) => Scalar::Int(IntTy::I128),
        mir::Ty::Term(term) => return earlier.get(term as usize)?.clone(),
        _ => return None,
    }))
}
