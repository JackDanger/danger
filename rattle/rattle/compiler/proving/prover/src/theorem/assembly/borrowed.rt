// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The structs that a crate's `asm fn`s borrow.
//!
//! This isn't trusted. A stub's proof works out each layout again, so the checks here only explain a refusal.

use antt::{Module, Term};
use base::{ItemId, ItemPath};
use descriptions::{AsmType, struct_part};
use quote::cite;
use statements::{Library, Summaries};
use std::collections::BTreeMap;
use types::{DataRef, FloatTy, FunctionRef, Head, IntTy, ProofView, Scalar};

#[derive(Clone, Copy)]
struct Extent {
    size: u64,
    align: u64,
}

/// Why a struct can't be borrowed.
type Reason = &'static str;

const NOT_NUMBERS: Reason =
    "a field holds something other than `bool`s and numbers of up to 64 bits";

const PADDED: Reason = "it has padding; fill that with a field, or reorder the fields";

#[derive(Drop)]
pub struct Borrowed {
    library: ItemPath,
    extents: BTreeMap<ItemId, Extent>,
}

impl Borrowed {
    #[never_panics]
    pub fn new(library: ItemPath) -> Self {
        Borrowed {
            library,
            extents: BTreeMap::new(),
        }
    }

    #[never_panics]
    pub fn contains(&self, id: ItemId) -> bool {
        self.extents.contains_key(&id)
    }

    /// Defines the `kind` and the `view` of each struct in the parameters, after those in its fields.
    #[never_panics]
    pub fn add(
        &mut self,
        function: FunctionRef<'_>,
        summaries: &Summaries,
        goals: &mut Module,
    ) -> Result<(), String> {
        for parameter in function.signature().parameters() {
            if let Ok(whole) = AsmType::of_parameter(parameter)
                && let Some(ty) = whole.as_struct()
            {
                self.add_struct(ty, summaries, goals)?;
            }
        }
        Ok(())
    }

    /// This ends, since name resolution has refused a struct that holds itself.
    #[never_panics]
    fn add_struct(
        &mut self,
        whole: DataRef<'_>,
        summaries: &Summaries,
        goals: &mut Module,
    ) -> Result<(), String> {
        let mut pending = vec![(whole, false)];
        while let Some((ty, is_ready)) = pending.pop() {
            if let Err(reason) = self.visit(ty, is_ready, summaries, &mut pending, goals) {
                return Err(refusal(whole, ty, reason));
            }
        }
        Ok(())
    }

    #[never_panics]
    fn visit<'a>(
        &mut self,
        ty: DataRef<'a>,
        is_ready: bool,
        summaries: &Summaries,
        pending: &mut Vec<(DataRef<'a>, bool)>,
        goals: &mut Module,
    ) -> Result<(), Reason> {
        if self.contains(ty.id()) {
            return Ok(());
        }

        let fields = fields_of(ty, summaries)?;
        if is_ready {
            let extent = self.laid_out(ty, &fields)?;
            self.define(ty, &fields, goals)?;
            self.extents.insert(ty.id(), extent);
            return Ok(());
        }

        pending.push((ty, true));
        for field in &fields {
            if let Some(inner) = field.as_struct() {
                pending.push((inner, false));
            }
        }
        Ok(())
    }

    #[never_panics]
    fn laid_out(&self, ty: DataRef<'_>, fields: &[AsmType<'_>]) -> Result<Extent, Reason> {
        let (mut size, mut align) = (0u64, ty.get().align() as u64);
        for field in fields {
            let own = self.extent_of(field).ok_or(NOT_NUMBERS)?;
            if !size.is_multiple_of(own.align) {
                return Err(PADDED);
            }
            size = size.saturating_add(own.size);
            align = align.max(own.align);
        }

        if size.is_multiple_of(align) {
            Ok(Extent { size, align })
        } else {
            Err(PADDED)
        }
    }

    #[never_panics]
    fn extent_of(&self, ty: &AsmType<'_>) -> Option<Extent> {
        let Extent { mut size, align } = match ty.element.head() {
            Head::Named(id) => *self.extents.get(&id)?,
            Head::Scalar(it) => scalar_extent(it)?,
            _ => return None,
        };
        for length in &ty.lengths {
            size = size.saturating_mul(*length);
        }
        Some(Extent {
            size,
            align: align.saturating_mul(ty.lanes),
        })
    }

    #[never_panics]
    fn define(
        &self,
        ty: DataRef<'_>,
        fields: &[AsmType<'_>],
        goals: &mut Module,
    ) -> Result<(), Reason> {
        let mut later = None;
        for field in fields.iter().rev() {
            let kind = field.kind(&self.library).ok().ok_or(NOT_NUMBERS)?;
            let view = field.view(&self.library);
            later = Some(match later {
                Some((kinds, views)) => (
                    of_body("field").apply(kind).apply(kinds),
                    of_views("of_field").apply(view).apply(views),
                ),
                None => (
                    of_body("last_field").apply(kind),
                    of_views("of_last_field").apply(view),
                ),
            });
        }
        let (kind, views) = later.ok_or("it has no fields")?;

        let name = struct_part(ty, "kind");
        goals.define(&name, of_body("Kind"), kind, None);

        let view = of_views("of_struct")
            .apply(Term::global(&self.library, &name))
            .apply(views)
            .apply(Library::Contracts.cite(ty.item(), "Value"))
            .apply(from_tuple(ty, fields.len()));
        let sort = of_views("View").apply(Term::global(&self.library, &name));
        goals.define(&struct_part(ty, "view"), sort, view, None);
        Ok(())
    }
}

#[never_panics]
fn refusal(whole: DataRef<'_>, part: DataRef<'_>, reason: Reason) -> String {
    let (outer, inner) = (whole.item().name(), part.item().name());
    if whole.id() == part.id() {
        format!("an `asm fn` can't borrow `{outer}`, since {reason}")
    } else {
        format!("an `asm fn` can't borrow the `{inner}` in `{outer}`, since {reason}")
    }
}

#[never_panics]
fn fields_of<'a>(ty: DataRef<'a>, summaries: &Summaries) -> Result<Vec<AsmType<'a>>, Reason> {
    let (definition, generics) = (ty.get(), ty.item().generics());
    let Some((variant, types)) = ty.variants().pop() else {
        return Err("it isn't a struct");
    };

    if definition.is_enum() {
        return Err("it isn't a struct");
    }
    if !generics.parameters().is_empty()
        || !generics.lifetimes().is_empty()
        || !generics.levels().is_empty()
    {
        return Err("it is generic");
    }
    if variant.has_hidden_fields() {
        return Err("it has a field that is private to another crate");
    }
    if matches!(definition.proof_view(), ProofView::Custom) {
        return Err("it has an `impl Owns`");
    }
    if summaries.of_type(ty.id()).is_some() {
        return Err("it has a ghost field");
    }
    if types.len() > 1 && !definition.has_repr() && !definition.is_transparent() {
        return Err("its fields may lie in any order; add `#[repr(C)]`");
    }

    let mut fields = Vec::new();
    for field in &types {
        fields.push(AsmType::new(*field).ok().ok_or(NOT_NUMBERS)?);
    }
    Ok(fields)
}

/// `λ fields. make fields.0 fields.1.0 fields.1.1`
#[never_panics]
fn from_tuple(ty: DataRef<'_>, count: usize) -> Term {
    let mut made = Library::Contracts.cite(ty.item(), &format!("make-{}", ty.item().name()));
    for index in 0..count {
        let mut field = Term::Innermost(0);
        for _earlier in 0..index {
            field = Term::project(field, "1");
        }
        if index.saturating_add(1) < count {
            field = Term::project(field, "0");
        }
        made = made.apply(field);
    }
    Term::lambda("fields", made)
}

#[never_panics]
fn scalar_extent(scalar: Scalar) -> Option<Extent> {
    let size = match scalar {
        Scalar::Bool | Scalar::Int(IntTy::U8 | IntTy::I8) => 1,
        Scalar::Int(IntTy::U16 | IntTy::I16) => 2,
        Scalar::Int(IntTy::U32 | IntTy::I32) | Scalar::Float(FloatTy::Binary32) => 4,
        Scalar::Int(IntTy::U64 | IntTy::I64 | IntTy::Usize | IntTy::Isize)
        | Scalar::Float(FloatTy::Binary64) => 8,
        _ => return None,
    };
    Some(Extent { size, align: size })
}

#[never_panics]
fn of_body(name: &str) -> Term {
    cite("RattleAssembly", "Body", name)
}

#[never_panics]
fn of_views(name: &str) -> Term {
    cite("RattleSwapping", "Views", name)
}
