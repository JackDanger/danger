// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Function pointers and `dyn`, whose types hold the contracts of the code behind them.
//!
//! An item is generic over those in its header, as `scope/implicit.rt` says. By default a function pointer
//! promises nothing, and a `dyn` has its traits' default ghost members, or else can't be called. A call
//! through either may run forever or do anything, unless its `is_total` and `allows` rule that out.

mod definitions;
mod filling;
mod groups;
mod hiding;
mod inherited;
mod pointers;

use crate::callable::method_arguments;
use crate::names::{Library, Named, list, logic, quote_bool, quote_id, quote_index};
use crate::scope::implicit::{at_levels, dyn_drop_bound};
use crate::scope::related::related_in_dyn;
use crate::scope::{Arguments, Form, Level, Region, Shape, Sort, Value};
use crate::stating::{Stated, Written};
use crate::terms::built_in::listed_drop_levels;
use crate::terms::{Binding, Selection, Terms};
use crate::traits::object_traits::{may_be_dyn, mentions_itself, takes_types};
use crate::writing::{Draft, draft, draft_list};
use crate::{Error, Feature, Flaw};
use antt::Term;
use base::checked;
pub(crate) use definitions::define_returning_members;
use definitions::{define_defaults, define_partial_members, given_binders, slots_at_dyn};
use filling::Filling;
pub use hiding::{Promise, promises_of};
pub(crate) use hiding::{hidden_source, hiding_of};
use inherited::inherited_types;
use types::{FunctionRef, GhostMembers, Group, Head, LangItem, TraitRef};

/// What a `dyn`'s name is made of.
#[derive(Drop)]
struct Dyn<'a> {
    /// Which of `Send` and `Sync` it lists.
    listed: Term,
    calling: Term,
    has_drop: bool,
    /// All but `drop`. It ends with an error if a bound can't be stated.
    methods: Vec<Draft<'a>>,
}

/// One of a `dyn`'s bounds.
#[derive(Drop)]
struct Bound<'a> {
    of: TraitRef<'a>,
    /// How many lifetimes it binds.
    binds: u32,
    /// The trait's, without the witness. The bound itself stands for `Self`, which nothing reads.
    arguments: Arguments<'a>,
    /// Each associated type in order, after its index. One that takes lifetimes is its whole binding, and
    /// the bound itself stands for one that is left open.
    fixed: Vec<(u32, Value<'a>)>,
    /// Those of its supertraits, each after the index of its slot.
    inherited: Vec<(u32, Value<'a>)>,
    /// The bounds on its lifetimes that each call shows.
    related: Vec<(Region, Region)>,
}

impl<'a> Terms<'a> {
    pub(crate) fn draft_dyn_source(&self, ty: &Value<'a>) -> Result<Draft<'a>, Error> {
        if !matches!(ty.shape(), Shape::Variable(_)) {
            if let Some((is_seen, tag)) = self.sees_hidden
                && ty
                    .arguments()
                    .values
                    .iter()
                    .all(|it| it.as_bound().is_none())
            {
                // With no part it stands for `Self`, and only that has the `dyn`'s tag.
                let own = if ty.arguments().values.is_empty() {
                    Term::Local(tag)
                } else {
                    logic("no_model")
                };
                return Ok(draft(hidden_source(is_seen, own)));
            }

            let Dyn {
                listed,
                calling,
                has_drop,
                methods,
            } = self.parts_of_dyn(ty)?;
            if !has_drop {
                return Ok(draft_list(methods).pass_to(
                    draft(logic("dyn_hiding"))
                        .apply(self.draft_hiding(ty))
                        .apply(listed)
                        .apply(calling),
                ));
            }
        }

        let drop = self.scope.lang_item(LangItem::Drop);
        Ok(
            draft(logic("droppable_dyn"))
                .apply(self.draft_any_dyn(ty))
                .apply(drop.map(|it| quote_id(it.id())))
                .apply(self.drop_prototype(ty)),
        )
    }

    fn drop_prototype(&self, ty: &Value<'a>) -> Result<Term, Error> {
        Ok(
            self.of_drop("drop-dyn", ty)?
                .apply(Term::Local(self.declarations))
                .apply(self.dyn_drop_members(ty)?),
        )
    }

    /// The markers and the methods that its name lists.
    pub fn dyn_methods(&mut self, ty: &Value<'a>) -> Result<(Term, Term), Error> {
        let Dyn {
            listed,
            has_drop,
            methods,
            ..
        } = self.parts_of_dyn(ty)?;
        let (mut all, mut others) = (Vec::new(), Vec::new());
        for method in methods {
            others.push(self.write(method)?);
        }
        if has_drop {
            all.push(
                Named::new()
                    .with("part", Term::Number(1))
                    .with(
                        "trait",
                        quote_id(self.scope.lang_item(LangItem::Drop)?.id()),
                    )
                    .with("index", Term::Number(0))
                    .with("contract", self.drop_prototype(ty)?)
                    .into_record(),
            );
        }
        all.append(&mut others);
        Ok((listed, list(all)))
    }

    /// The logic's `AnyDyn`, for a `dyn` that lists `Drop`.
    pub(crate) fn draft_any_dyn(&self, ty: &Value<'a>) -> Result<Draft<'a>, Error> {
        if let Some(slot) = self.slot_beside(ty, Sort::AnyDyn) {
            return Ok(draft(slot));
        }

        let Dyn {
            listed,
            calling,
            methods,
            ..
        } = self.parts_of_dyn(ty)?;
        Ok(draft_list(methods).pass_to(
            draft(logic("any_dyn"))
                .apply(self.draft_hiding(ty))
                .apply(listed)
                .apply(calling),
        ))
    }

    pub(crate) fn draft_dyn_is_total(&self, ty: &Value<'a>) -> Draft<'a> {
        if self.has_sources() {
            return draft(self.draft_any_dyn(ty))
                .project("calling")
                .project("is_total");
        }
        draft(
            self.slot_beside(ty, Sort::DynIsTotal)
                .unwrap_or(quote_bool(false)),
        )
    }

    pub(crate) fn dyn_drop_members(&self, ty: &Value<'a>) -> Result<Term, Error> {
        match self.slot_beside(ty, Sort::DynDrop) {
            Some(members) => Ok(members),
            None => self.of_drop("dyn_members", ty),
        }
    }

    /// The members of one of a `dyn`'s bounds, unless it has the defaults. A `dyn` that lists
    /// `Unconditional` always does, whatever is chosen for another with the same bound.
    pub fn chosen_members(&self, bound: &Value<'a>, is_unconditional: bool) -> Option<Term> {
        if is_unconditional {
            return None;
        }
        self.choice_for(bound)
    }

    pub(crate) fn dyn_members_type(&mut self, bound: &Value<'a>) -> Result<Term, Error> {
        let (declared, _) = self.trait_of_bound(bound)?;
        self.at_bound(
            bound,
            Library::Contracts.cite(declared.item().path(), "Members"),
        )
    }

    /// Applies a definition to a bound's plain slots, up to its own members.
    fn at_bound(&mut self, bound: &Value<'a>, function: Term) -> Result<Term, Error> {
        let plain = Filling::at_bound(&self.parts_of_bound(bound)?, Selection::Plain)?;
        self.write(plain.apply_to_plain(at_levels(function, bound.levels())))
    }

    /// Applies a clause of one of a bound's methods to its generics.
    pub fn dyn_clause(
        &mut self,
        bound: &Value<'a>,
        is_unconditional: bool,
        clause: Term,
    ) -> Result<Term, Error> {
        let members = match self.chosen_members(bound, is_unconditional) {
            Some(chosen) => chosen,
            None => self.write(self.draft_default_dyn_members(bound)?)?,
        };
        Ok(self.at_bound(bound, clause)?.apply(members))
    }

    pub(crate) fn draft_default_dyn_members(&self, bound: &Value<'a>) -> Result<Draft<'a>, Error> {
        let parts = self.parts_of_bound(bound)?;
        if parts.of.ghosts() == GhostMembers::SomeLackDefaults {
            return Err(Error::Unsupported(Feature::Dyn));
        }
        let members = Library::Contracts.cite(parts.of.item().path(), "dyn_members");
        let members = at_levels(members, bound.levels());
        Ok(Filling::at_bound(&parts, Selection::Plain)?.apply_to_given(members))
    }

    /// At the level of the `Drop` that this `dyn` lists.
    pub(crate) fn of_drop(&self, part: &str, ty: &Value<'a>) -> Result<Term, Error> {
        let cited = Library::Contracts.cite(self.scope.lang_item(LangItem::Drop)?.path(), part);
        Ok(at_levels(cited, &self.levels_of_drop(ty)))
    }

    fn levels_of_drop(&self, ty: &Value<'a>) -> Vec<Level> {
        if let Form::Variable(slot) = ty.form()
            && let Some(index) = slot.path.first()
            && let Some(bound) = dyn_drop_bound(self.item, *index)
        {
            return self.scope.own().levels_of(bound);
        }
        listed_drop_levels(ty)
    }

    fn parts_of_dyn(&self, ty: &Value<'a>) -> Result<Dyn<'a>, Error> {
        let at = ty.arguments();
        let (mut is_send, mut is_sync) = (false, false);
        let (mut has_drop, mut is_unconditional) = (false, false);
        let mut bounds = Vec::new();

        for bound in &at.values {
            let (of, _) = self.trait_of_bound(bound)?;
            match of.item().lang() {
                Some(LangItem::Send) => is_send = true,
                Some(LangItem::Sync) => is_sync = true,
                Some(LangItem::Drop) => has_drop = true,
                Some(LangItem::Unconditional) => is_unconditional = true,
                _ if of.get().is_marker() => {}
                _ => bounds.push(bound.clone()),
            }
        }

        // The table of several traits has each as a part, after `Self`, and `Drop` is the first.
        let mut part: u32 = if has_drop {
            2
        } else if bounds.len() == 1 {
            0
        } else {
            1
        };
        let mut methods = Vec::new();
        for bound in bounds {
            if let Err(error) = self.add_methods(&bound, is_unconditional, part, &mut methods) {
                methods.push(Draft::Written(Err(error)));
                break;
            }
            part = part.saturating_add(1);
        }

        let calling = logic("partial_calls").apply(self.only_lifetime(ty)?);
        Ok(Dyn {
            listed: logic("listing")
                .apply(quote_bool(is_send))
                .apply(quote_bool(is_sync)),
            calling,
            has_drop,
            methods,
        })
    }

    fn add_methods(
        &self,
        bound: &Value<'a>,
        is_unconditional: bool,
        part: u32,
        methods: &mut Vec<Draft<'a>>,
    ) -> Result<(), Error> {
        let parts = self.parts_of_bound(bound)?;
        let mut binds = parts.binds;

        // The lifetimes that an associated type takes aren't a call's.
        if parts.fixed.iter().any(|it| is_generic_binding(&it.1)) {
            binds = 0;
            if self.uses_binder(&parts) {
                return Err(Error::Unsupported(Feature::FamilyBinding));
            }
        }

        let filling = Filling::at_bound(&parts, Selection::All)?;
        let (group, open, mut index) = (Group::of(parts.of), open_types_of(bound), 0u32);
        for method in parts.of.methods() {
            if !method.is_listed(&open) || !method.is_stated_by_a_dyn() {
                index = index.saturating_add(1);
                continue;
            }

            let contract = match &group {
                Some(group) => {
                    let whole = self.draft_group(group, &filling, bound.levels());
                    groups::method_in_group(false, whole, group.position, method, index)
                }
                None => self.draft_prototype(
                    &filling,
                    (parts.of, bound.levels()),
                    method,
                    self.chosen_members(bound, is_unconditional),
                ),
            };
            methods.push(
                draft(logic("dyn_method"))
                    .apply(quote_index(part))
                    .apply(quote_id(parts.of.id()))
                    .apply(quote_index(index))
                    .apply(quote_index(binds))
                    .apply(self.with_implied(&parts, contract).lambda("κ")),
            );
            index = index.saturating_add(1);
        }
        Ok(())
    }

    /// Adds what a bound's arguments imply of the lifetimes that it binds. It goes under their binder.
    fn with_implied(&self, bound: &Bound<'a>, prototype: Draft<'a>) -> Draft<'a> {
        if bound.related.is_empty() {
            return prototype;
        }
        draft(logic("implying"))
            .apply(self.draft_related(&bound.related))
            .apply(prototype)
    }

    /// It goes under the binder of the lifetimes that a call picks.
    fn draft_related(&self, related: &[(Region, Region)]) -> Draft<'a> {
        if related.is_empty() {
            return draft(list(Vec::new()));
        }
        let mut inside = self.clone();
        inside.function_types = inside.function_types.saturating_add(1);
        draft(inside.pairs_of(related))
    }

    fn pairs_of(&self, related: &[(Region, Region)]) -> Result<Term, Error> {
        let mut pairs = Vec::new();
        for (shorter, longer) in related {
            pairs.push(Term::pair(self.lifetime(*shorter)?, self.lifetime(*longer)?));
        }
        Ok(list(pairs))
    }

    /// With these members, or else the defaults.
    fn draft_prototype(
        &self,
        filling: &Filling<'a>,
        (of, levels): (TraitRef<'a>, &[Level]),
        method: FunctionRef<'a>,
        members: Option<Term>,
    ) -> Draft<'a> {
        let part = if members.is_some() {
            "dyn"
        } else {
            "dyn_default"
        };
        let own = at_levels(Library::Contracts.cite(method.item().path(), part), levels);
        let contract = filling.apply_to_given(own.apply(Term::Local(self.declarations)));
        match members {
            Some(members) => contract.apply(members),
            None => contract,
        }
    }

    /// Whether a lifetime that it binds is in anything but a generic associated type.
    fn uses_binder(&self, bound: &Bound<'a>) -> bool {
        let mut is_used = bound
            .arguments
            .regions
            .iter()
            .any(|it| matches!(*it, Region::Bound { .. }));
        for ty in bound.arguments.values.iter().skip(1) {
            is_used |= self.bound_outside(ty, 0) > 0;
        }
        for (_, ty) in &bound.fixed {
            is_used |= !is_generic_binding(ty) && self.bound_outside(ty, 0) > 0;
        }
        for (_, ty) in &bound.inherited {
            is_used |= self.bound_outside(ty, 0) > 0;
        }
        is_used
    }

    /// Its trait, and how many lifetimes it binds.
    fn trait_of_bound(&self, bound: &Value<'a>) -> Result<(TraitRef<'a>, u32), Error> {
        bound.as_bound().ok_or(Error::IllFormed(Flaw::TypeAsBound))
    }

    fn parts_of_bound(&self, bound: &Value<'a>) -> Result<Bound<'a>, Error> {
        let (of, binds) = self.trait_of_bound(bound)?;
        if takes_types(of) {
            return Err(Error::Unsupported(Feature::FamilyInDyn));
        }
        if !may_be_dyn(of)? {
            let feature = if mentions_itself(of) {
                Feature::RecursiveDyn
            } else {
                Feature::Dyn
            };
            return Err(Error::Unsupported(feature));
        }

        let (mut values, mut fixed) = (vec![bound.clone()], Vec::new());
        for value in bound.others() {
            match value.form() {
                Form::Binding(index, _) if of.family(*index).is_some() => {
                    fixed.push((*index, value.clone()))
                }
                Form::Binding(_, given) if matches!(given.form(), Form::Binding(..)) => {}
                Form::Binding(index, given) => fixed.push((*index, given.clone())),
                _ => values.push(value.clone()),
            }
        }

        for index in 0..checked::to_u32(of.get().parts().len()) {
            let has_type = of.family(index).is_some_and(|it| it.has_type());
            if has_type
                && of.awaited_at(index).is_none()
                && fixed.iter().filter(|it| it.0 == index).count() != 1
            {
                return Err(Error::Unsupported(Feature::FamilyBinding));
            }
        }

        for &index in &open_types_of(bound) {
            fixed.push((index, bound.clone()));
        }

        fixed.sort_by_key(|(index, _)| *index);
        let arguments = Arguments {
            values,
            regions: bound.regions().to_vec(),
            levels: bound.levels().to_vec(),
        };
        Ok(Bound {
            of,
            binds,
            arguments,
            fixed,
            inherited: inherited_types(of, bound)?,
            related: related_in_dyn(bound),
        })
    }
}

/// The associated types that one of a `dyn`'s bounds leaves open.
pub(crate) fn open_types_of(bound: &Value<'_>) -> Vec<u32> {
    let mut given = Vec::new();
    for value in bound.others() {
        if let Form::Binding(index, _) = value.form() {
            given.push(*index);
        }
    }
    match bound.as_bound() {
        Some((of, _)) => of.open_types(&given),
        None => Vec::new(),
    }
}

fn is_left_open(fixed: &Value<'_>) -> bool {
    fixed.as_bound().is_some()
}

fn is_generic_binding(fixed: &Value<'_>) -> bool {
    matches!(fixed.shape(), Shape::Built(Head::Binding(_)))
}

/// Defines what a `dyn` of a trait cites.
pub(crate) fn define_dyn_methods(
    written: &Written<'_>,
    declared: TraitRef<'_>,
    stated: &mut Stated,
) -> Result<(), Error> {
    if declared.get().is_marker() || !may_be_dyn(declared)? {
        return Ok(());
    }

    let mut terms = Terms::new(written.item)?;
    let ghosts = written.summaries.required(declared.id())?.ghosts.as_slice();
    let has_defaults = ghosts.iter().all(|member| member.has_default);
    define_defaults(written, declared, stated, &mut terms, has_defaults)?;
    if crate::scope::implicit::has_a_contract(declared) {
        define_partial_members(written, declared, stated, &mut terms)?;
    }
    for method in declared.methods() {
        define_prototypes(written, declared, stated, &mut terms, method, has_defaults)?;
    }
    if Group::of(declared).is_some() {
        groups::define_methods_in_group(written, declared, stated)?;
    }
    Ok(())
}

/// `m-dyn_at D T.. members self`, `m-dyn D T.. members` and `m-dyn_default D T..`.
fn define_prototypes<'a>(
    written: &Written<'a>,
    declared: TraitRef<'a>,
    stated: &mut Stated,
    terms: &mut Terms<'a>,
    method: FunctionRef<'a>,
    has_defaults: bool,
) -> Result<(), Error> {
    let name = method.item().name();
    let own = |part: &str| Library::Contracts.cite(written.item.path(), part);
    let binders = given_binders(declared, terms, Selection::All)?;
    let (count, plain) = (
        binders.len(),
        Filling::in_definition(declared, Selection::All)?,
    );

    let members = terms.write(plain.apply_to_plain(own("Members")))?;
    let body = prototype(written, declared, terms, method, count)?;
    written.define(
        stated,
        Library::Contracts,
        &format!("{name}-dyn_at"),
        binders
            .with("these-members", members)
            .with("this-self", logic("SelfSource")),
        logic("Prototype"),
        body,
    );

    let members = terms.write(plain.apply_to_plain(own("Members")))?;
    let mut general = own(&format!("{name}-dyn_at"));
    for variable in 0..count.saturating_add(1) {
        general = general.apply(Term::Local(variable));
    }
    written.define(
        stated,
        Library::Contracts,
        &format!("{name}-dyn"),
        given_binders(declared, terms, Selection::All)?.with("these-members", members),
        logic("Prototype"),
        general.apply(logic("self_in_calls")),
    );

    let mut default = own(&format!("{name}-dyn"));
    let is_future = declared.item().lang() == Some(LangItem::Future);
    for variable in 0..count {
        default = default.apply(if is_future && variable > 0 {
            with_unseen_values(variable)
        } else {
            Term::Local(variable)
        });
    }
    let body = if is_future {
        default.apply(own("dyn_members").apply(Term::project(with_unseen_values(1), "Value")))
    } else if has_defaults {
        default.apply(terms.write(plain.apply_to_given(own("dyn_members")))?)
    } else {
        logic("uncallable")
    };
    written.define(
        stated,
        Library::Contracts,
        &format!("{name}-dyn_default"),
        given_binders(declared, terms, Selection::All)?,
        logic("Prototype"),
        body,
    );
    Ok(())
}

/// A `dyn Future` always has the default members, which say nothing of its output. So its name needs only
/// the output's name, which is all that a type's description has.
fn with_unseen_values(source: usize) -> Term {
    logic("opened_source")
        .apply(Term::project(Term::Local(source), "name"))
        .apply(quote_bool(false))
        .apply(logic("no_model"))
}

/// The variable `members` follows the declarations and the slots that a `dyn` gives. The next
/// stands for `Self`.
fn prototype<'a>(
    written: &Written<'a>,
    declared: TraitRef<'a>,
    terms: &mut Terms<'a>,
    method: FunctionRef<'a>,
    members: usize,
) -> Result<Term, Error> {
    let summary = written.summaries.required(method.id())?;
    if !method.is_stated_by_a_dyn() {
        return Ok(logic("uncallable"));
    }

    let tag = members.saturating_add(2);
    let slots = slots_at_dyn(declared, terms, members)?;

    let first = tag.saturating_add(1);
    terms.binding = Binding::Curried(Selection::All, first);

    let at = method_arguments(method.item(), terms.scope.own());
    let callable = terms.callable(
        written.summaries,
        method,
        &at,
        first.saturating_add(slots.len()),
    )?;
    let lifetimes = at
        .regions
        .len()
        .saturating_sub(declared.item().generics().lifetimes().len());
    let no_ghosts = Term::lambda(
        "_",
        Term::lambda("κ", Term::pair(Term::Innermost(0), logic("no_ghosts"))),
    );
    let by_tag = Term::lambda("tag", slots.into_lets(callable));
    let plain = if summary.ghosts.is_empty() {
        logic("prototype")
            .apply(Term::Number(lifetimes as u64))
            .apply(by_tag)
            .apply(no_ghosts)
    } else {
        logic("with_ghosts")
            .apply(logic("uncallable"))
            .apply(by_tag)
    };
    let lent = Term::Number(method.outlived_by_self().len() as u64);
    Ok(logic("lending").apply(lent).apply(plain))
}
