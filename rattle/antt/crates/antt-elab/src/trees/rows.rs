// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The table's rows as the core reads them.

use crate::ast::{Fixity, GlobalId, ImplicitBinder, Passes};
use crate::elab::determined::{How, Told};
use crate::elab::{KernelRef, derived::SortDerived};
use crate::scope::GlobalKind;
use antt_terms::syntax::{ConRef, DataId, DefId, RecordId, SortRef};
use antt_tree::ids::{Con, Item, Level, Sort};
use antt_tree::rows as new;

pub(crate) fn level(it: &antt_terms::level::Level) -> Level {
    let (n, params) = it.summands();
    let params = params.iter().map(|&(p, k)| (p.0, k)).collect();
    Level { n, params }
}

pub(crate) fn sort(it: SortRef) -> Sort {
    let (data, sort) = (it.data.0, it.sort);
    Sort { data, sort }
}

pub(crate) fn con(it: ConRef) -> Con {
    let (data, con) = (it.data.0, it.con);
    Con { data, con }
}

pub(crate) fn old_sort(Sort { data, sort }: Sort) -> SortRef {
    let data = DataId(data);
    SortRef { data, sort }
}

pub(crate) fn fixity(it: Fixity) -> new::Fixity {
    let (assoc, level) = (it.assoc as u8, it.level);
    new::Fixity { assoc, level }
}

pub(crate) fn old_fixity(it: new::Fixity) -> Fixity {
    use crate::cst::Assoc::{Left, Non, Right};
    let (assoc, level) = ([Non, Left, Right][it.assoc as usize], it.level);
    Fixity { assoc, level }
}

/// A row that waits for its item has been noted as a miss, so the run counts for nothing.
pub(crate) fn kernel(it: KernelRef) -> new::Kernel {
    use new::Kernel as K;
    match it {
        KernelRef::Def(d) => K::Def(d.0),
        KernelRef::Sealed(d) => K::Sealed(d.0),
        KernelRef::Field(d) => K::Field(d.0),
        KernelRef::Sort(s) => K::Sort(sort(s)),
        KernelRef::Con(c) => K::Con(con(c)),
        KernelRef::Record(r) => K::Record(r.0),
        KernelRef::Set => K::Set,
        KernelRef::Tactic(n) => K::Tactic(n),
        KernelRef::Unadmitted | KernelRef::Waiting(_) => K::Unadmitted,
    }
}

pub(crate) fn old_kernel(it: new::Kernel) -> KernelRef {
    use new::Kernel as K;
    match it {
        K::Def(d) | K::Symbol(d) => KernelRef::Def(DefId(d)),
        K::Sealed(d) => KernelRef::Sealed(DefId(d)),
        K::Field(d) => KernelRef::Field(DefId(d)),
        K::Sort(s) => KernelRef::Sort(old_sort(s)),
        K::Con(Con { data, con }) => {
            let data = DataId(data);
            KernelRef::Con(ConRef { data, con })
        }
        K::Record(r) => KernelRef::Record(RecordId(r)),
        K::Set => KernelRef::Set,
        K::Tactic(n) => KernelRef::Tactic(n),
        K::Unadmitted => KernelRef::Unadmitted,
    }
}

pub(crate) fn block(&(id, levels, params): &(crate::elab::BlockId, u32, u32)) -> new::Block {
    new::Block {
        file: id.file.0,
        number: id.module.0,
        levels,
        params,
    }
}

pub(crate) fn blocks(it: &[(crate::elab::BlockId, u32, u32)]) -> Vec<new::Block> {
    it.iter().map(block).collect()
}

fn passes(it: &Passes) -> Vec<new::Pass> {
    use antt_text::show::Step;
    let step = |it: &Step| match it {
        Step::Levels(all) => {
            new::Pass::Levels(all.iter().map(|it| it.as_ref().map(level)).collect())
        }
        Step::Terms(line) => new::Pass::Terms(Item(*line)),
        Step::Same => new::Pass::Same,
        Step::Let(..) => unreachable!("no row has a variable in scope"),
    };
    it.steps().iter().map(step).collect()
}

pub(crate) fn old_telescope(it: Vec<Option<new::Implicit>>) -> Vec<Option<ImplicitBinder>> {
    let binder = |new::Implicit { name, instance }| ImplicitBinder { name, instance };
    it.into_iter().map(|it| it.map(binder)).collect()
}

pub(crate) fn old_determined(it: &[Option<new::How>]) -> Vec<Option<How>> {
    let how = |it| match it {
        new::How::ByArguments(bits) => How::ByArguments(Told::of_bits(bits)),
        new::How::ByResult => How::ByResult,
    };
    it.iter().map(|it| it.map(how)).collect()
}

/// Of the fields that the row's hash covers.
pub(crate) fn row(it: crate::incr::row::Row<'_>) -> new::Row {
    let item = |g: GlobalId| Item(g.0);
    let binder = |it: &ImplicitBinder| new::Implicit {
        name: it.name.clone(),
        instance: it.instance,
    };
    let how = |it| match it {
        How::ByArguments(told) => new::How::ByArguments(told.bits()),
        How::ByResult => new::How::ByResult,
    };
    let member = |it: &crate::elab::SetEntry| new::Member {
        member: item(it.member),
        back: it.back,
        passes: passes(&it.passes),
    };
    let listed = |it: &crate::elab::Listed| new::Listed {
        name: it.name.clone(),
        way: it.way.clone(),
        fixity: it.fixity.map(fixity),
    };
    new::Row {
        name: it.name.clone(),
        kind: match it.kind {
            GlobalKind::Def | GlobalKind::Bundle => new::Kind::Def,
            GlobalKind::Sort => new::Kind::Sort,
            GlobalKind::Con { sort } => new::Kind::Con { sort: item(sort) },
            GlobalKind::Record => new::Kind::Record,
            GlobalKind::Field {
                record,
                index,
                fixity: its,
                public,
                opened,
            } => new::Kind::Field {
                record: item(record),
                index,
                fixity: its.map(fixity),
                public,
                opened,
            },
            GlobalKind::Lifted => new::Kind::Lifted,
            GlobalKind::Set => new::Kind::Set,
            GlobalKind::Tactic(..) => new::Kind::Tactic,
        },
        kernel: match (it.kind, kernel(it.kernel)) {
            (GlobalKind::Bundle, new::Kernel::Def(d)) => new::Kernel::Symbol(d),
            (_, other) => other,
        },
        level_names: it.level_names.clone(),
        level_bounds: (it.level_bounds.iter().map(|(p, l)| (p.0, level(l)))).collect(),
        telescope: (it.telescope.iter().map(|it| it.as_ref().map(binder))).collect(),
        determined: it.determined.iter().map(|it| it.map(how)).collect(),
        blocks: it.module.for_the_core(),
        set: it.set.iter().map(member).collect(),
        unfoldable: it.unfoldable,
        private: it.private,
        axiom: it.axiom,
        pattern: it.pattern,
        instance: it.instance,
        lends: it.lends.iter().map(listed).collect(),
    }
}

pub(crate) fn derived(it: &SortDerived) -> new::Derived {
    let id = |d: Option<DefId>| d.map(|d| d.0);
    let tails = |its: &Vec<(usize, DefId)>| its.iter().map(|(p, d)| (*p as u32, d.0)).collect();
    new::Derived {
        ap: it.ap.iter().map(|(c, d)| (*c, d.0)).collect(),
        tails: it.tails.iter().map(|(c, its)| (*c, tails(its))).collect(),
        no_confusion: id(it.no_confusion),
        diag: id(it.diag),
        no_confusion_fn: id(it.no_confusion_fn),
        below_ty: id(it.below_ty),
        below: id(it.below),
        rec: id(it.rec),
        belows: id(it.belows),
        is_set: id(it.is_set),
        discrete: id(it.discrete),
        level_names: it.level_names.clone(),
        kappa: it.kappa.clone(),
    }
}

pub(crate) fn old_derived((sort, it): (Sort, new::Derived)) -> SortDerived {
    let id = |d: Option<u32>| d.map(DefId);
    let tails = |its: Vec<(u32, u32)>| its.into_iter().map(|(p, d)| (p as usize, DefId(d)));
    // (each constructor that has a congruence has an entry)
    let none = it.ap.iter().map(|(c, _)| (*c, Vec::new()));
    SortDerived {
        sort: old_sort(sort),
        tails: (none
            .chain(it.tails)
            .map(|(c, its)| (c, tails(its).collect())))
        .collect(),
        ap: it.ap.into_iter().map(|(c, d)| (c, DefId(d))).collect(),
        no_confusion: id(it.no_confusion),
        diag: id(it.diag),
        no_confusion_fn: id(it.no_confusion_fn),
        below_ty: id(it.below_ty),
        below: id(it.below),
        rec: id(it.rec),
        belows: id(it.belows),
        is_set: id(it.is_set),
        discrete: id(it.discrete),
        level_names: it.level_names,
        kappa: it.kappa,
    }
}

pub(crate) fn prim(it: &crate::session::Prim) -> antt_tree::looks::Prim {
    antt_tree::looks::Prim {
        id: sort(it.id),
        refl: con(it.refl),
        j: it.j.0,
        j_sym: it.j_sym.0,
        tr: it.tr.0,
        coerced: it.coerced.0,
        unit: it.unit.0,
        dec: sort(it.dec),
    }
}
