// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a task reads of other items: it goes through these, so the task's trace is complete (`trace.rs`).

use crate::data::DataDecl;
use crate::eval::Ev;
use crate::globals::ItemRef;
use crate::record::RecordDecl;
use crate::syntax::{Tm, TmId};
use crate::trace::ReadKind;
use crate::value::Store;

/// A definition's interface, as a walk may see it (`Ev::def_iface`).
#[derive(Clone, Copy, Debug)]
pub(crate) struct Iface<'g> {
    pub(crate) name: &'g std::sync::Arc<str>,
    pub(crate) level_params: u32,
    /// The type of a REFERENCE to it: the declared type. But a reference to a sealed constant
    /// `f : A [ψ ↦ u]` stands for `out_s f`, and this is `A`.
    pub(crate) ty: TmId,
    /// Of a sealed constant alone: its declared type `A [ψ ↦ u]`, then `ψ` and `u`.
    pub(crate) seal: Option<(TmId, TmId, TmId)>,
    /// Of a proposition symbol alone: its bound.
    pub(crate) bound: Option<TmId>,
}

impl<'g, 'v> Ev<'g, 'v> {
    // ---- existence: which ids a candidate may mention. Those below the task's bound (for a
    // front-door check the published tables' lengths, for an item of a load "below this item's own
    // id": `docs/parallelism.md`, stage two) that hold an item: an id whose item was refused,
    // abandoned or withdrawn holds none. Every existence test goes through these. ----

    /// Whether a candidate may refer to definition `d`.
    pub(crate) fn has_def(&self, d: crate::syntax::DefId) -> bool {
        self.items().def(d).is_some()
    }

    /// Likewise for data declarations.
    pub(crate) fn has_data(&self, x: crate::syntax::DataId) -> bool {
        self.items().data(x).is_some()
    }

    /// Likewise for record declarations.
    pub(crate) fn has_record(&self, r: crate::syntax::RecordId) -> bool {
        self.items().record(r).is_some()
    }

    /// Definition `d`'s interface (name, level arity, type) — and nothing else of it — recording
    /// the read.
    pub(crate) fn def_iface(&self, st: &mut Store<'v>, d: crate::syntax::DefId) -> Iface<'g> {
        let def = self.items().def(d).expect("an existing definition");
        st.task_mut().record(ItemRef::Def(d), ReadKind::Interface);
        let mut iface = Iface {
            name: &def.name,
            level_params: def.level_params,
            ty: def.ty,
            seal: None,
            bound: match def.body {
                crate::globals::DefBody::Symbol(bound) => Some(bound),
                _ => None,
            },
        };
        if def.body == crate::globals::DefBody::Sealed {
            let Tm::SubTy(a, psi, u) = self.terms().get(def.ty) else {
                unreachable!("the shape rule (`globals::seal_ok`)")
            };
            (iface.ty, iface.seal) = (a, Some((def.ty, psi, u)));
        }
        iface
    }

    /// [`Ev::data_iface`] of the declaration `x` of an extension's sort, recording as well that the task met
    /// one of its literals.
    pub(crate) fn literal_iface(
        &self,
        st: &mut Store<'v>,
        x: crate::syntax::DataId,
    ) -> &'g DataDecl {
        let decl = self.data_iface(st, x);
        st.task_mut().record(ItemRef::Data(x), ReadKind::Answer);
        decl
    }

    /// Data declaration `x` (its derived content is all interface), recording the read.
    pub(crate) fn data_iface(&self, st: &mut Store<'v>, x: crate::syntax::DataId) -> &'g DataDecl {
        let decl = self.items().data(x).expect("an existing data declaration");
        st.task_mut().record(ItemRef::Data(x), ReadKind::Interface);
        decl
    }

    /// Record declaration `r`, recording the read.
    pub(crate) fn record_iface(
        &self,
        st: &mut Store<'v>,
        r: crate::syntax::RecordId,
    ) -> &'g RecordDecl {
        let decl = self.items().record(r).expect("an existing record");
        st.task_mut()
            .record(ItemRef::Record(r), ReadKind::Interface);
        decl
    }
}
