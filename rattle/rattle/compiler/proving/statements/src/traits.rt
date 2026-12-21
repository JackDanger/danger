// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Traits and impls. A trait declares a record of members, and each impl is one of those.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

pub mod constants;
pub mod default_bodies;
pub(crate) mod exact_clones;
pub mod families;
pub mod generic_methods;
pub mod object_traits;
pub(crate) mod on_account;
mod owed;
mod picking;
pub mod total_defaults;
pub mod total_drops;
pub mod unconditional;

use crate::callable::{constantly, has_traits_spec, method_arguments, no_guarantee};
use crate::clauses::check_names;
use crate::data::debugs::{define_debug, shows_fields};
use crate::data::{define_clone, define_default, define_derived, goes_by_fields};
use crate::functions::allowances::define_effects;
use crate::names::{Library, Named, list, logic, sort_of};
use crate::scope::outlives::is_relied_on;
use crate::scope::{Slot, Sort, Value};
use crate::stating::{Stated, Written};
use crate::summary::Wording;
use crate::terms::{NO_PROMISES_BELOW, Selection, Terms};
use crate::traits::generic_methods::{
    add_marks, can_be_picked, counted_methods, is_generic_method, markable_methods,
};
use crate::traits::total_defaults::{is_among, unassumed_methods};
use crate::{Error, Feature, Flaw, Ghost, Summaries, Summary, closures};
use antt::Term;
use base::Name;
pub use owed::Owed;
use syntax::ItemKind;
use types::{FunctionRef, ItemRef, KindRef, LangItem, Origin, TraitImplRef, TraitRef};

/// `ghost name: { ty } = { value };`
#[derive(Clone, Copy)]
pub(crate) struct Member<'a> {
    pub(crate) name: &'a str,
    pub(crate) ty: Option<syntax::Term<'a>>,
    pub(crate) value: Option<syntax::Term<'a>>,
}

pub(crate) fn ghost_members<'a>(item: Option<syntax::Item<'a>>) -> Vec<Member<'a>> {
    let mut ghosts = Vec::new();
    let members = match item.map(|it| it.kind()) {
        Some(ItemKind::Trait(it)) => it.members(),
        Some(ItemKind::Impl(it)) => it.members(),
        _ => return ghosts,
    };

    for index in 0..members.len() {
        let member = members.element(index);
        if let ItemKind::Ghost { name, ty, value } = member.kind() {
            ghosts.push(Member {
                name: name.as_str(),
                ty,
                value,
            });
        }
    }
    ghosts
}

pub(crate) fn summarize<'a>(item: ItemRef<'a>, written: syntax::Item<'a>) -> Summary
    panics_only_if { AnttMayPanic }
{
    let (mut ghosts, mut wordings) = (Vec::new(), Vec::new());
    for member in constants::declared_members(item, Some(written)) {
        ghosts.push(Ghost {
            name: Name::new(member.name),
            has_default: member.value.is_some(),
        });
        if let Some(default) = member.value {
            wordings.push(Wording::of_term(member.name, default.as_str()));
        } else if let Some(ty) = member.ty {
            let part = format!("{}-type", member.name);
            wordings.push(Wording::unparsed(&part, ty.as_str().trim()));
        }
    }

    default_bodies::note_relied(written, &mut wordings);

    let mut summary = Summary::of_trait(ghosts);
    summary.wordings = wordings;
    summary
}

/// A written impl has a summary if it keeps the default of some ghost member, or gives a `pre`.
pub(crate) fn summarize_impl(
    summaries: &Summaries,
    item: ItemRef<'_>,
    written: syntax::Item<'_>,
) -> Option<Summary>
    panics_only_if { AnttMayPanic }
{
    let (KindRef::Impl(it), ItemKind::Impl(_)) = (item.kind(), written.kind()) else {
        return None;
    };
    let declared = summaries.find(it.trait_of()?.id())?;

    let (given, mut kept) = (ghost_members(Some(written)), Vec::new());
    for member in &declared.ghosts {
        if keeps_default(summaries, item, &given, member) {
            kept.push(member.clone());
        }
    }

    let mut summary = Summary::of_trait(kept);
    for member in &given {
        if member.name == "pre"
            && let Some(value) = member.value
        {
            let wording = Wording::of_term(member.name, value.as_str());
            summary.wordings.push(wording);
        }
    }
    if summary.ghosts.is_empty() && summary.wordings.is_empty() {
        None
    } else {
        Some(summary)
    }
}

pub(crate) fn state_trait<'a>(
    written: &Written<'a>,
    declared: TraitRef<'a>,
    stated: &mut Stated,
) -> Result<(), Error> {
    if declared.get().is_marker() {
        return Ok(());
    }

    // The last slot is the record that is being declared.
    let mut terms = Terms::new(written.item)?;
    let parameters = terms.scope.slots().len().saturating_sub(1);
    let ghosts = constants::declared_members(written.item, written.syntax);
    if is_relied_on(declared) && !declared.constants().is_empty() {
        return Err(Error::Unsupported(crate::Feature::TraitConstant));
    }
    check_member_names(terms.scope.slots(), &ghosts)?;
    terms.check_families(written.summaries)?;

    let fields = member_types(written, declared, &mut terms, &ghosts)?;
    let binders = terms.bind_some(Selection::Plain, 0, parameters)?;
    written.define(
        stated,
        Library::Contracts,
        "Members",
        binders,
        Term::UniverseAboveLevel(1),
        Term::Declared(Box::new(fields.into_fields())),
    );

    owed::define_types(written, &mut terms, &ghosts, parameters, stated)?;

    // A default may cite the members before it.
    for (index, declared_member) in ghosts.iter().enumerate() {
        if let (Some(ty), Some(value), Some(earlier)) = (
            declared_member.ty,
            declared_member.value,
            ghosts.get(..index),
        ) {
            let binders = ghost_binders(
                written,
                earlier,
                terms.bind_some(Selection::Plain, 0, parameters)?,
            )?;
            written.define(
                stated,
                Library::Contracts,
                &format!("default-{}", declared_member.name),
                binders,
                before_member(written, index, ty),
                before_member(written, index, value),
            );
        }
    }

    if is_relied_on(declared) {
        define_kept(written, declared, stated, &mut terms, &ghosts)?;
    }
    if ghosts.iter().all(|member| member.value.is_some()) {
        define_no_promises(written, declared, stated, &mut terms, parameters)?;
    }
    let has_defaults = ghosts.iter().all(|member| member.value.is_some());
    if can_be_picked(declared) && (has_defaults || generic_methods::has_picked_ghosts(declared)) {
        picking::define_parts(written, declared, stated, &mut terms, &ghosts)?;
    }
    if terms.scope.has_clone_bound()? {
        exact_clones::define_fields(written, declared, stated, &mut terms, &ghosts)?;
    }
    define_effects(written, declared, stated, &mut terms)?;
    define_summaries(written, declared, stated, &mut terms)
}

fn member_types<'a>(
    written: &Written<'a>,
    declared: TraitRef<'a>,
    terms: &mut Terms<'a>,
    ghosts: &[Member<'_>],
) -> Result<Named, Error> {
    let mut fields = ghost_binders(written, ghosts, Named::new())?;
    for method in plain_methods(declared) {
        for keyword in ["total_if", "allows"] {
            let binders = argument_binders(
                terms,
                method,
                Named::new().with("_", logic("ThisCall")),
            )?;
            fields.push(
                &format!("{}-{keyword}", method.item().name()),
                binders.into_pis(sort_of(keyword)),
            );
        }
    }
    add_marks(&mut fields, declared, "IfMarked");
    Ok(fields.with("is-large", logic("Large")))
}

fn define_summaries<'a>(
    written: &Written<'a>,
    declared: TraitRef<'a>,
    stated: &mut Stated,
    terms: &mut Terms<'a>,
) -> Result<(), Error> {
    let none = Vec::new();
    for is_termination in [true, false] {
        define_summary(written, declared, stated, terms, is_termination, &none)?;
        for method in declared.methods() {
            let left_out = unassumed_methods(method, written.summaries.required(method.id())?);
            if !left_out.is_empty() {
                define_summary(written, declared, stated, terms, is_termination, &left_out)?;
            }
        }
    }
    Ok(())
}

/// `Trait-kept` is the name that keeps the ghost members, and `Trait-kept_in` reads them back.
fn define_kept<'a>(
    written: &Written<'a>,
    declared: TraitRef<'a>,
    stated: &mut Stated,
    terms: &mut Terms<'a>,
    ghosts: &[Member<'_>],
) -> Result<(), Error> {
    let binders = terms.bind(Selection::Plain, 0)?;
    let last = binders.len().saturating_sub(1);

    let (mut names, mut members) = (Vec::new(), Named::new());
    for member in ghosts {
        let read = logic("kept_member")
            .apply(Term::Local(last))
            .apply(Term::Number(names.len() as u64));
        members.push(member.name, read);
        names.push(logic("as_name").apply(Term::project(Term::Local(last), member.name)));
    }
    for method in plain_methods(declared) {
        for (keyword, unsaid) in [("total_if", "Unsaid"), ("allows", "unsaid_effects")] {
            let id = Term::Number(method.id().child(keyword).to_bits());
            members.push(
                &format!("{}-{keyword}", method.item().name()),
                crate::callable::for_any_call(method, logic(unsaid).apply(id)),
            );
        }
    }

    written.define(
        stated,
        Library::Contracts,
        "kept",
        binders,
        logic("Name"),
        keeping(logic("kept_members").apply(list(names))),
    );

    let mut ty = Library::Contracts.cite(written.item, "Members");
    for variable in 0..last {
        ty = ty.apply(Term::Local(variable));
    }
    let parameters = terms.scope.slots().len().saturating_sub(1);
    written.define(
        stated,
        Library::Contracts,
        "kept_in",
        terms
            .bind_some(Selection::Plain, 0, parameters)?
            .with("_", logic("Name")),
        ty,
        keeping(members.with("is-large", logic("large")).into_record()),
    );
    Ok(())
}

fn keeping(mut body: Term) -> Term {
    for instance in ["keeps_name", "keeps_model", "keeps_function"] {
        body = Term::LetInstance(Box::new(logic(instance)), Box::new(body));
    }
    body
}

/// The default members, with methods that may run forever or do anything. It takes this many slots.
fn define_no_promises<'a>(
    written: &Written<'a>,
    declared: TraitRef<'a>,
    stated: &mut Stated,
    terms: &mut Terms<'a>,
    parameters: usize,
) -> Result<(), Error> {
    let binders = terms.bind_some(Selection::Plain, 0, parameters)?;
    let own = terms.scope.own();
    let witness = own
        .values
        .last()
        .cloned()
        .ok_or(Error::IllFormed(Flaw::MissingArgument))?;

    let summary = written.summaries.required(declared.id())?;
    let ghosts = summary.ghosts.as_slice();
    let given: Vec<Member<'_>> = Vec::new();
    let mut fields = Named::new();
    for index in 0..ghosts.len() {
        let value = ghost_value(written, terms, &witness, &given, ghosts, index)?;
        fields.push(ghosts[index].name.as_str(), value);
    }
    for method in plain_methods(declared) {
        for keyword in ["total_if", "allows"] {
            fields.push(
                &format!("{}-{keyword}", method.item().name()),
                no_guarantee(method, keyword),
            );
        }
    }
    add_marks(&mut fields, declared, "not_marked");

    let (ty, body) = (
        terms.cite_trait(&witness, "Members")?,
        fields.with("is-large", logic("large")),
    );
    written.define(
        stated,
        Library::Contracts,
        "promising_nothing",
        binders,
        ty,
        body.into_record(),
    );

    crate::code::define_returning_members(
        written,
        declared,
        stated,
        terms,
        (&witness, parameters),
    )?;
    if declared.has_defaults_below() {
        let (ty, body) = terms.no_promises_below(declared, &witness, parameters)?;
        written.define(
            stated,
            Library::Contracts,
            NO_PROMISES_BELOW,
            Named::new(),
            ty,
            body,
        );
    }
    Ok(())
}

fn check_member_names<'a>(slots: &'a [Slot], ghosts: &'a [Member<'a>]) -> Result<(), Error> {
    let mut names: Vec<&str> = ghosts.iter().map(|member| member.name).collect();
    for slot in slots {
        names.push(slot.name.as_str());
    }
    check_names(&names, &[])
}

/// That every method ends at all its arguments, or else that some method may panic at some. If it leaves
/// any out, it is named after the first of those.
fn define_summary<'a>(
    written: &Written<'a>,
    declared: TraitRef<'a>,
    stated: &mut Stated,
    terms: &mut Terms<'a>,
    is_termination: bool,
    left_out: &[FunctionRef<'a>],
) -> Result<(), Error> {
    let binders = terms.bind(Selection::Plain, 0)?;
    let this_call = binders.len();
    let (part, keyword, join) = if is_termination {
        ("AlwaysEnds", "total_if", "AllOf")
    } else {
        ("MayPanic", "allows", "AnyOf")
    };

    let mut each = Vec::new();
    for method in plain_methods(declared) {
        if is_among(left_out, method) {
            continue;
        }
        let arguments = argument_binders(terms, method, Named::new())?;
        let field = format!("{}-{keyword}", method.item().name());

        let mut claim = Term::project(Term::Local(this_call.saturating_sub(1)), &field);
        for offset in 0..=arguments.len() {
            claim = claim.apply(Term::Local(this_call.saturating_add(offset)));
        }
        if !is_termination {
            claim = claim.apply(logic("panic"));
        }
        if has_traits_spec(written.summaries, method)? {
            claim = logic(if is_termination { "Trivial" } else { "Never" });
        }
        each.push(if is_termination {
            arguments.into_pis(claim)
        } else {
            arguments.into_sigmas(claim)
        });
    }
    for method in &counted_methods(written.summaries, declared) {
        if is_among(left_out, *method) {
            continue;
        }
        let field = format!("{}-{keyword}", method.item().name());
        let claim = logic(if is_termination {
            "EndsWith"
        } else {
            "effects_with"
        })
        .apply(Term::project(Term::Local(this_call.saturating_sub(1)), &field))
        .apply(Term::Local(this_call))
        .apply(list(Vec::new()));
        each.push(if is_termination {
            claim
        } else {
            claim.apply(list(Vec::new())).apply(logic("panic"))
        });
    }

    written.define(
        stated,
        Library::Contracts,
        &summary_name(part, left_out),
        binders.with("this-call", logic("ThisCall")),
        Term::UniverseAboveLevel(0),
        logic(join).apply(list(each)),
    );
    Ok(())
}

pub(crate) fn summary_name(part: &str, left_out: &[FunctionRef<'_>]) -> String {
    match left_out.first() {
        Some(first) => format!("{part}-before-{}", first.item().name()),
        None => String::from(part),
    }
}

pub(crate) fn state_impl<'a>(
    written: &Written<'a>,
    it: TraitImplRef<'a>,
    stated: &mut Stated,
) -> Result<(), Error>
    panics_only_if { AnttMayPanic }
{
    let implementation = it.implementation;
    let mut terms = Terms::new(implementation.item())?;
    let own = terms.scope.own();
    let witness = terms.scope.witness_of(it, own);
    if terms.is_marker(&witness)? {
        return Ok(());
    }

    let (of, of_trait) = terms.scope.bound_of(&witness)?;
    let declared = written.summaries.required(of.id())?.ghosts.as_slice();
    let given = if implementation.get().origin() == Origin::Written {
        ghost_members(written.syntax)
    } else {
        Vec::new()
    };
    check_given(&given, of, declared)?;
    if let Some(location) = default_bodies::find_overridden(written, implementation, of, &given) {
        stated.errors.push((implementation.id(), location, Error::OverriddenUnderDefault));
    }

    let is_shown = shows_fields(written.summaries, implementation.id());
    let is_derived = is_shown || goes_by_fields(it) && !declared.is_empty();
    if is_derived && !terms.scope.slots_of(Sort::FamilyMembers).is_empty() {
        return Err(Error::Unsupported(Feature::FamilyMembersInDerive));
    }
    if is_shown {
        define_debug(written, it, stated)?;
    } else if is_derived && of.item().lang() == Some(LangItem::Clone) {
        define_clone(written, it, stated)?;
    } else if is_derived && of.item().lang() == Some(LangItem::Default) {
        define_default(written, it, stated)?;
    } else if is_derived {
        define_derived(written, it, stated)?;
    }
    crate::data::drops::define_by_fields(written, stated)?;
    let shows_fields = !written
        .summaries
        .by_fields(implementation.id())
        .shown
        .is_empty();

    let binders = terms.bind(Selection::Plain, 0)?;
    let depth = binders
        .len()
        .saturating_add(declared.len())
        .saturating_add(1);

    if implementation.get().origin() == Origin::Written {
        owed::note(written, of, terms.scope.slots(), &given, stated)?;
        owed::define_answers(written, &mut terms, &witness, &given, declared, stated)?;
    }

    let mut fields = Named::new();
    for index in 0..declared.len() {
        let name = declared[index].name.as_str();
        fields.push(
            name,
            match written.closure {
                Some(closure) if name == "pre" || name == "post" => closures::member(
                    written,
                    &mut terms,
                    closure,
                    &witness,
                    (of, &of_trait.levels),
                    name == "post",
                    depth,
                )?,
                _ if shows_fields => terms.cite(
                    Library::Contracts,
                    written.item,
                    "drop-shows",
                    &terms.scope.own(),
                    Selection::Plain,
                )?,
                _ if is_derived => Term::project(
                    terms.cite(
                        Library::Contracts,
                        written.item,
                        "derived",
                        &terms.scope.own(),
                        Selection::Plain,
                    )?,
                    name,
                ),
                _ => ghost_value(written, &mut terms, &witness, &given, declared, index)?,
            },
        );
    }

    for method in plain_methods(of) {
        let name = method.item().name();
        let found = implementation
            .item()
            .items()
            .find(implementation.id().child(name))
            .filter(|own| own.name() == name);
        for keyword in ["total_if", "allows"] {
            fields.push(
                &format!("{name}-{keyword}"),
                match &found {
                    // A spec says when its method ends, so nothing reads these two.
                    _ if has_traits_spec(written.summaries, method)? => constantly(
                        method,
                        if keyword == "total_if" {
                            "Trivial"
                        } else {
                            "no_effects"
                        },
                    ),
                    Some(own) => terms.cite(
                        Library::Contracts,
                        *own,
                        keyword,
                        &method_arguments(*own, terms.scope.own()),
                        Selection::Plain,
                    )?,
                    None => no_guarantee(method, keyword),
                },
            );
        }
    }
    for method in &markable_methods(of) {
        let name = method.item().name();
        let own = written.summaries.required(implementation.id().child(name))?;
        for (keyword, is_marked) in [
            ("total_if", own.is_marked_total),
            ("allows", own.never_panics),
        ] {
            let mut member = if is_marked && !own.has_guarantees {
                let each = terms.claims_of_bounds(keyword == "total_if", 0)?;
                logic("marked_with").apply(Term::lambda("this-call", each))
            } else {
                logic("not_marked")
            };
            if keyword == "allows" && crate::allowance_of(own).restricts() && !own.has_guarantees {
                let each = terms.part_of_bounds("MayDo", 0)?;
                member = logic("listed_with")
                    .apply(crate::functions::allowances::allowance_term(own))
                    .apply(Term::lambda("this-call", each))
                    .apply(member);
            }
            fields.push(&format!("{name}-{keyword}"), member);
        }
    }
    fields.push("is-large", logic("large"));

    let names = names_in_members(&mut terms, &witness, declared)?;
    let ty = terms.cite_trait(&witness, "Members")?;
    written.define(
        stated,
        Library::Contracts,
        "members",
        binders,
        ty,
        names.into_lets(fields.into_record()),
    );
    Ok(())
}

/// An impl's members can't cite each other, and mustn't get the prelude's item of that name instead.
fn names_in_members<'a>(
    terms: &mut Terms<'a>,
    witness: &Value<'a>,
    declared: &[Ghost],
) -> Result<Named, Error> {
    let self_type = terms.scope.part(witness, 0)?;
    let mut names = Named::new().with(&terms.binder_of_self(), terms.value_type(&self_type)?);
    for member in declared {
        names.push(member.name.as_str(), logic("large"));
    }
    Ok(names)
}

fn check_given(given: &[Member<'_>], of: TraitRef<'_>, declared: &[Ghost]) -> Result<(), Error> {
    let mut seen = Vec::new();
    for member in given {
        if member.ty.is_some()
            || seen.contains(&member.name)
            || constants::named(of.item(), member.name).is_some()
            || !declared.iter().any(|declared_member| declared_member.name.as_str() == member.name)
        {
            return Err(Error::UnknownGhostMember);
        }
        seen.push(member.name);
    }
    Ok(())
}

/// What the impl says, or else the trait's default at the earlier members, or else what it owes.
fn ghost_value<'a>(
    written: &Written<'a>,
    terms: &mut Terms<'a>,
    witness: &Value<'a>,
    given: &[Member<'_>],
    declared: &[Ghost],
    index: usize,
) -> Result<Term, Error>
    requires { index < length declared.now }
{
    // Each earlier default is bound once, since it takes all those before it in turn.
    let (summaries, item, mut defaults) = (written.summaries, written.item, Named::new());
    let is_default = keeps_default(summaries, item, given, &declared[index]);
    for position in 0..index {
        let member = &declared[position];
        if is_default && keeps_default(summaries, item, given, member) {
            let value = at_earlier(
                written,
                terms,
                witness,
                given,
                member,
                &declared[..position],
            )?;
            defaults.push(&default_variable(member), value);
        }
    }

    let (member, earlier) = (&declared[index], &declared[..index]);
    let value = at_earlier(written, terms, witness, given, member, earlier)?;
    Ok(defaults.into_lets(value))
}

fn keeps_default(
    summaries: &Summaries,
    implementation: ItemRef<'_>,
    given: &[Member<'_>],
    member: &Ghost,
) -> bool {
    for it in given {
        if it.name == member.name.as_str() {
            return false;
        }
    }
    member.has_default && !summaries.is_specified(implementation, member.name.as_str())
}

fn default_variable(member: &Ghost) -> String {
    format!("this-default-{}", member.name.as_str())
}

/// The same value, where each earlier default is a variable.
fn at_earlier<'a>(
    written: &Written<'a>,
    terms: &mut Terms<'a>,
    witness: &Value<'a>,
    given: &[Member<'_>],
    member: &Ghost,
    earlier: &[Ghost],
) -> Result<Term, Error> {
    if !keeps_default(written.summaries, written.item, given, member) {
        return said_or_owed(written, terms, given, member);
    }

    let mut value = terms.cite_trait(witness, &format!("default-{}", member.name.as_str()))?;
    for other in earlier {
        let argument = if keeps_default(written.summaries, written.item, given, other) {
            Term::Variable(Name::new(&default_variable(other)))
        } else {
            said_or_owed(written, terms, given, other)?
        };
        value = value.apply(argument);
    }
    Ok(value)
}

fn said_or_owed<'a>(
    written: &Written<'a>,
    terms: &mut Terms<'a>,
    given: &[Member<'_>],
    member: &Ghost,
) -> Result<Term, Error> {
    for it in given {
        if it.name == member.name.as_str() {
            return Ok(written.snippet(it.value.ok_or(Error::MissingGhostMember)?));
        }
    }
    if let KindRef::Impl(it) = written.item.kind()
        && let Some(constant) = constant_of_impl(written, member)
    {
        return constants::member_value(terms, it, constant);
    }
    owed::value(written, terms, member)
}

fn constant_of_impl<'a>(written: &Written<'a>, member: &Ghost) -> Option<types::ConstantRef<'a>> {
    let KindRef::Impl(it) = written.item.kind() else {
        return None;
    };
    constants::named(it.trait_of()?.item(), member.name.as_str())
}

fn ghost_binders(
    written: &Written<'_>,
    ghosts: &[Member<'_>],
    mut binders: Named,
) -> Result<Named, Error> {
    for (index, member) in ghosts.iter().enumerate() {
        let ty = match constants::named(written.item, member.name) {
            Some(constant) => constants::member_type(written.item, constant)?,
            None => before_member(written, index, member.ty.ok_or(Error::MissingGhostMember)?),
        };
        binders.push(member.name, ty);
    }
    Ok(binders)
}

/// Text that comes before a member can't cite it, and mustn't get the prelude's item of that name instead.
fn before_member(written: &Written<'_>, index: usize, text: syntax::Term<'_>) -> Term {
    let mut hidden = Named::new();
    let all = constants::declared_members(written.item, written.syntax);
    for member in all.into_iter().skip(index) {
        hidden.push(member.name, logic("large"));
    }
    hidden.into_lets(written.snippet(text))
}

/// Those that have the members `total_if` and `allows`.
pub(crate) fn plain_methods<'a>(declared: TraitRef<'a>) -> Vec<FunctionRef<'a>> {
    let mut methods = declared.methods();
    methods.retain(|method| !is_generic_method(*method) && !method.is_supplied());
    methods
}

/// Adds a binder for each of a method's parameters, in its trait's scope.
fn argument_binders<'a>(
    terms: &mut Terms<'a>,
    method: FunctionRef<'a>,
    mut binders: Named,
) -> Result<Named, Error> {
    let at = method_arguments(method.item(), terms.scope.own());
    for parameter in terms.signature(method, &at)?.into_iter().skip(1) {
        binders.push("_", terms.value_type(&parameter)?);
    }
    Ok(binders)
}
