// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Handles on the items that a proof cites.

use crate::Unsupported;
use crate::builder::Builder;
use crate::handles::CalleeId;
use crate::terms::expr::{Expr, count};
use base::ItemId;
use derivation::Source;
use goals::Plan;
use levels::Solution;
use statements::{Summaries, Summary};
use types::{
    ClosedItems, DataRef, FunctionRef, ImplRef, Implementation, ItemRef, KindRef, LangItem, Level,
    OwnerRef, Signature, TraitRef,
};

/// Any other function or trait has a summary.
pub(crate) const UNSTATED: &str = "a function or a trait that has no statement";

/// A function, with what its contract says.
#[derive(Clone, Copy)]
pub(crate) struct Callable<'a> {
    pub(crate) declared: FunctionRef<'a>,
    /// The body's own copy, whose bounds may differ.
    pub(crate) seen: FunctionRef<'a>,
    /// Its further levels.
    pub(crate) levels: &'a [Level],
    summary: &'a Summary,
    clauses: &'a Summary,
}

impl<'a> Callable<'a> {
    /// As its own proof sees it.
    pub(crate) fn at_own_levels(self, solution: &'a Solution) -> Self {
        Callable {
            levels: solution.own(self.item().generics().levels().len()),
            ..self
        }
    }

    pub(crate) fn id(self) -> ItemId {
        self.declared.id()
    }

    pub(crate) fn item(self) -> ItemRef<'a> {
        self.declared.item()
    }

    pub(crate) fn signature(self) -> &'a Signature {
        self.declared.get()
    }

    pub(crate) fn summary(self) -> &'a Summary {
        self.summary
    }

    /// An impl's method has its trait's `requires` and `ensures`.
    pub(crate) fn clauses(self) -> &'a Summary {
        self.clauses
    }

    /// Whether it is `core`'s `drop` of a `Copy` value or of a `&mut`. Its spec gives all that `#[total]` would.
    pub(crate) fn is_empty_drop(self) -> bool {
        let OwnerRef::Impl(owner) = self.declared.owner() else {
            return false;
        };
        matches!(
            owner.item().lang(),
            Some(LangItem::DropForCopy | LangItem::DropForMut)
        )
    }

    /// If it is a method of a trait's impl, that trait.
    pub(crate) fn implemented(self) -> Option<TraitRef<'a>> {
        implemented_by(self.declared)
    }

    /// The trait's default body, if that is all the code that this method of an impl has.
    pub(crate) fn shared_default(self) -> Option<ItemId> {
        self.item().items().get().shared_default(self.id())
    }

    /// Whether an impl has it for a method that it leaves out, so that it calls the trait's default.
    pub(crate) fn calls_default(self) -> bool {
        if *self.signature().implementation() == Implementation::Derived
            && let Some(of) = self.implemented()
            && let Some(method) = self.item().items().find(of.id().child(self.item().name()))
            && let KindRef::Function(method) = method.kind()
        {
            let items = self.item().items().get();
            return method.get().has_body()
                && !(items.is_drop_test(method.item().id())
                    && items.inherited_default(self.id()).is_none());
        }
        false
    }
}

/// A trait's method, with its index there.
#[derive(Clone, Copy)]
pub(crate) struct Member<'a> {
    pub(crate) index: u32,
    pub(crate) declared: FunctionRef<'a>,
    /// The pairs that a bound gives it from each `T: 'a`, as `implied.rt` lists them. By default they are a `dyn`'s.
    pub(crate) assumes: Option<Expr<'a>>,
    /// The pairs under which a bound for all lifetimes asks for it, if there are any.
    pub(crate) provisos: Option<Expr<'a>>,
}

impl<'a> Member<'a> {
    pub(crate) fn new(index: u32, declared: FunctionRef<'a>) -> Self {
        Member {
            index,
            declared,
            assumes: None,
            provisos: None,
        }
    }

    /// The impl's function of that name.
    pub(crate) fn given_by(self, owner: ImplRef<'a>) -> Option<FunctionRef<'a>> {
        let name = self.declared.item().name();
        match owner.item().items().find(owner.id().child(name))?.kind() {
            KindRef::Function(it) if it.item().name() == name => Some(it),
            _ => None,
        }
    }

    /// With its trait's.
    pub(crate) fn lifetime_count(self) -> usize {
        self.declared.item().generics().lifetimes().len()
    }

    /// How many of those each call picks.
    pub(crate) fn late_count(self) -> usize {
        statements::late_lifetimes(self.declared.item()).len()
    }
}

pub(crate) fn members_of<'a>(of: TraitRef<'a>) -> Vec<Member<'a>> {
    let mut members = Vec::new();
    for declared in of.methods() {
        members.push(Member::new(count(members.len()), declared));
    }
    members
}

fn implemented_by<'a>(function: FunctionRef<'a>) -> Option<TraitRef<'a>> {
    match function.owner() {
        OwnerRef::Impl(owner) => owner.trait_of(),
        _ => None,
    }
}

/// The crate's items, and the body's own copies of some.
#[derive(Drop)]
pub(crate) struct Mentioned<'a> {
    items: ClosedItems<'a>,
    summaries: &'a Summaries,
    own_types: Vec<DataRef<'a>>,
    own_functions: Vec<FunctionRef<'a>>,
}

impl<'a> Mentioned<'a> {
    /// There is none if one of the body's own items mentions something that is missing.
    pub(crate) fn new(plan: &'a Plan<'a>, source: Source<'a>) -> Option<Self> {
        let (items, mut own_types, mut own_functions) = (plan.closed(), Vec::new(), Vec::new());
        for item in source.closures() {
            match items.check(item).ok()?.kind() {
                KindRef::Type(it) => own_types.push(it),
                // Only their statements have the bounds that the closure or the block assumes.
                KindRef::Function(_) if item.name() == body::CLOSURE_AS_FUNCTION => {}
                KindRef::Function(_) if statements::block_of(item.path()).is_some() => {}
                KindRef::Function(it) => own_functions.push(it),
                _ => {}
            }
        }
        Some(Mentioned {
            items,
            summaries: plan.summaries(),
            own_types,
            own_functions,
        })
    }

    pub(crate) fn callable(&self, declared: FunctionRef<'a>) -> Option<Callable<'a>> {
        let summary = self.summaries.find(declared.id())?;
        let clauses = match implemented_by(declared) {
            Some(of) => self.summaries.find(of.id().child(declared.item().name()))?,
            None => summary,
        };

        let mut seen = declared;
        for own in self.own_functions.iter().rev() {
            if own.id() == declared.id() {
                seen = *own;
            }
        }
        Some(Callable {
            declared,
            seen,
            levels: &[],
            summary,
            clauses,
        })
    }
}

impl<'a> Builder<'a> {
    /// The body's own copy.
    pub(crate) fn seen(&self, data: DataRef<'a>) -> DataRef<'a> {
        for own in &self.mentioned.own_types {
            if own.id() == data.id() {
                return *own;
            }
        }
        data
    }

    pub(crate) fn callable(&self, function: FunctionRef<'a>) -> Result<Callable<'a>, Unsupported> {
        self.callable_at(function, &[])
    }

    /// A level that is left out is the logic's.
    pub(crate) fn callable_at(
        &self,
        function: FunctionRef<'a>,
        levels: &[Level],
    ) -> Result<Callable<'a>, Unsupported> {
        let Some(found) = self.mentioned.callable(function) else {
            return Err(self.refuse(UNSTATED));
        };
        let mut all = levels.to_vec();
        all.resize(function.item().generics().levels().len(), Level::LOGIC);
        Ok(Callable {
            levels: self.exprs.level_list(&all).as_slice(),
            ..found
        })
    }

    /// The function that a statement names.
    pub(crate) fn called_function(
        &self,
        function: FunctionRef<'a>,
        callee: CalleeId<'a>,
    ) -> Result<Callable<'a>, Unsupported> {
        self.callable_at(function, self.function.levels_of(callee))
    }

    pub(crate) fn summary_of(&self, of: TraitRef<'a>) -> Result<&'a Summary, Unsupported> {
        match self.mentioned.summaries.find(of.id()) {
            Some(it) => Ok(it),
            None => Err(self.refuse(UNSTATED)),
        }
    }

    /// A method of one of core's traits. A core may lack it.
    pub(crate) fn lang_method(
        &self,
        lang: LangItem,
        index: u32,
    ) -> Option<(TraitRef<'a>, Member<'a>)> {
        let KindRef::Trait(of) = self.mentioned.items.lang(lang)?.kind() else {
            return None;
        };
        Some((of, *members_of(of).get(index as usize)?))
    }
}
