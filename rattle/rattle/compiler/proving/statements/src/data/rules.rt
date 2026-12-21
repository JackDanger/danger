// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! When each struct, enum and closure is `Send` and `Sync` in the logic. That is its `rule`.
//!
//! A type with an `impl Owns` asks only what all of its impls do, and its crate has to prove
//! that. Any other has the weakest rule that its fields allow. A raw pointer owns nothing and so asks
//! nothing, which lets a wrapper with an `unsafe impl` hold a type that has none. A foreign type is such a
//! pointer, but stands for a value that proofs can't see, so it has only the markers that its declaration lists.
//!
//! The logic checks that a rule doesn't allow too much, and `impls.rt` that it allows what the impls do.

pub(crate) mod futures;
pub(crate) mod impls;

use crate::data::markers::is_its_fields;
use crate::data::{built_in, has_ownership, is_dyn_pointer, marked_type};
use crate::names::{Library, Named, list, logic, name_of};
use crate::opaque::{is_future, opaque_type_of};
use crate::scope::{Arguments, Scope, Shape, Value};
use crate::stating::{Law, LawKind, Stated, Written};
use crate::{Error, Flaw, Summaries};
use antt::Term;
use base::{ItemId, Name};
use futures::{Holding, asked_by, rule_asking, type_slots};
use impls::{given_by_fields, given_by_impl, has_derived_impl, marker_id};
use std::collections::{BTreeMap, BTreeSet};
use types::{Access, DataRef, Head, ItemRef, KindRef, LangItem};

/// What an impl asks: each is an index among a type's parameters and then its inner parts, and whether that
/// has to be `Sync` rather than `Send`.
pub type Asks = Vec<(usize, bool)>;

/// What a search for a rule fails with if the type just doesn't have the marker.
const NO_MARKER: Error = Error::FieldStaysOnThread;

/// A type has no marker whose entry is `None`.
#[derive(Clone, Drop)]
pub struct MarkerRule {
    pub for_send: Option<Asks>,
    pub for_sync: Option<Asks>,
}

impl MarkerRule {
    pub fn asks(&self, is_sync: bool) -> Option<&[(usize, bool)]> {
        let asks = if is_sync {
            &self.for_sync
        } else {
            &self.for_send
        };
        match asks {
            Some(each) => Some(each.as_slice()),
            None => None,
        }
    }

    /// A rule only ever asks for more, so this says whether it has changed.
    fn sizes(&self) -> (Option<usize>, Option<usize>) {
        (
            self.asks(false).map(|it| it.len()),
            self.asks(true).map(|it| it.len()),
        )
    }
}

/// Notes the rule of each type among these. They may hold each other, and types that have their rules.
pub fn find_rules<'a>(all: &[ItemRef<'a>], futures: &[Holding<'a>], summaries: &mut Summaries) {
    let mut given = BTreeMap::<(ItemId, ItemId), Asks>::new();
    for &item in all {
        if let KindRef::Impl(it) = &item.kind()
            && let Some(ty) = marked_type(item)
            && let Some(of) = it.trait_of()
            && !is_its_fields(ty)
        {
            let asks = given_by_impl(*it, ty, summaries);
            let mut common = summaries.unless_failed(item.id(), asks).unwrap_or_default();
            if let Some(earlier) = given.get(&(ty.id(), of.id())) {
                common.retain(|it| earlier.contains(it));
            }
            given.insert((ty.id(), of.id()), common);
        }
    }

    let mut plain = Vec::new();
    for &item in all {
        if let KindRef::Type(ty) = &item.kind()
            && has_ownership(item)
            && built_in(item.lang()).is_none()
            && opaque_type_of(item).is_none()
        {
            if is_its_fields(*ty) && !is_foreign(*ty) {
                plain.push(*ty);
            }
            summaries.insert_marker_rule(ty.id(), first_rule(*ty, &given));
        }
    }

    for it in futures {
        summaries.insert_marker_rule(it.opaque.id(), rule_asking(Some(Vec::new())));
    }

    let mut has_changed = true;
    while has_changed {
        has_changed = false;
        for &ty in &plain {
            let for_send = by_fields(ty, false, summaries);
            let for_sync = by_fields(ty, true, summaries);
            let rule = MarkerRule {
                for_send: summaries.unless_failed(ty.id(), for_send),
                for_sync: summaries.unless_failed(ty.id(), for_sync),
            };
            has_changed |= replace_rule(ty.id(), rule, summaries);
        }
        for it in futures {
            let asks = asked_by(it, summaries);
            let rule = rule_asking(summaries.unless_failed(it.opaque.id(), asks));
            has_changed |= replace_rule(it.opaque.id(), rule, summaries);
        }
    }
}

/// Says whether it differs from the last.
fn replace_rule(ty: ItemId, rule: MarkerRule, summaries: &mut Summaries) -> bool {
    let differs = matches!(summaries.marker_rule(ty), Some(last) if last.sizes() != rule.sizes());
    summaries.insert_marker_rule(ty, rule);
    differs
}

/// A type that is its fields starts by asking nothing. `given` goes by a type and a trait.
fn first_rule(ty: DataRef<'_>, given: &BTreeMap<(ItemId, ItemId), Asks>) -> MarkerRule {
    if is_foreign(ty) {
        return MarkerRule {
            for_send: has_derived_impl(ty, false).then_some(Vec::new()),
            for_sync: has_derived_impl(ty, true).then_some(Vec::new()),
        };
    }
    if is_its_fields(ty) {
        return MarkerRule {
            for_send: Some(Vec::new()),
            for_sync: Some(Vec::new()),
        };
    }

    // A `&UnsafeCell` gives no access by itself.
    let is_cell = ty.item().lang() == Some(LangItem::UnsafeCell);
    MarkerRule {
        for_send: by_impls(ty, false, given),
        for_sync: by_impls(ty, !is_cell, given),
    }
}

/// Each marker that its declaration lists is a derived impl.
fn is_foreign(ty: DataRef<'_>) -> bool {
    ty.get().rust_path().is_some()
}

fn by_impls(
    ty: DataRef<'_>,
    is_sync: bool,
    given: &BTreeMap<(ItemId, ItemId), Asks>,
) -> Option<Asks> {
    match given.get(&(ty.id(), marker_id(ty, is_sync)?)) {
        Some(common) => Some(common.clone()),
        None => given_by_fields(ty, is_sync),
    }
}

/// It follows the logic's test, in `Proofs/Rules.antt`.
fn by_fields<'a>(whole: DataRef<'a>, is_sync: bool, summaries: &Summaries) -> Result<Asks, Error> {
    let mut scope = Scope::new(whole.item())?;
    let (slots, own) = (argument_slots(&mut scope, whole)?, scope.own());

    let (mut asks, mut pending) = (BTreeSet::new(), Vec::new());
    for (_, fields) in whole.variants() {
        for field in fields {
            pending.push((scope.evaluate(field, &own)?, is_sync));
        }
    }

    while let Some((ty, is_sync)) = pending.pop() {
        if let Shape::Variable(slot) = ty.shape() {
            let index = slots.iter().position(|it| *it == Some(slot));
            asks.insert((index.ok_or(NO_MARKER)?, is_sync));
        } else {
            pending.append(&mut asked_within(&mut scope, &ty, is_sync, summaries)?);
        }
    }
    Ok(asks.into_iter().collect())
}

/// The parts of a type that its rule asks a marker of.
fn asked_within<'a>(
    scope: &mut Scope<'a>,
    ty: &Value<'a>,
    is_sync: bool,
    summaries: &Summaries,
) -> Result<Vec<(Value<'a>, bool)>, Error> {
    let asked = asked_of_parts(ty, is_sync, summaries).ok_or(NO_MARKER)?;
    let parts = match ty.as_data() {
        Some(it) if is_future(it) => {
            let mut all = Arguments::none();
            for slot in &type_slots(it)? {
                all.values.push(scope.follow(&slot.path, &ty.arguments())?);
            }
            all
        }
        Some(it) => scope.with_inner_parts(it, ty.arguments())?,
        None => ty.arguments(),
    };

    let mut each = Vec::new();
    for (index, is_sync) in asked {
        each.push((parts.value(index)?, is_sync));
    }
    Ok(each)
}

/// The slot of each of a type's parameters and inner parts, in its own scope.
fn argument_slots<'a>(scope: &mut Scope<'a>, ty: DataRef<'a>) -> Result<Vec<Option<usize>>, Error> {
    let own = scope.own();
    let all = scope.with_inner_parts(ty, own)?;

    let mut slots = Vec::new();
    for it in &all.values {
        slots.push(match it.shape() {
            Shape::Variable(slot) => Some(slot),
            _ => None,
        });
    }
    Ok(slots)
}

fn asked_of_parts(ty: &Value<'_>, is_sync: bool, summaries: &Summaries) -> Option<Asks> {
    let Shape::Built(head) = ty.shape() else {
        return None;
    };

    match head {
        Head::Scalar(_) | Head::Never | Head::Pointer { .. } | Head::Function { .. } => Some(
            Vec::new(),
        ),
        Head::Reference(Access::Shared) => Some(vec![(0, true)]),
        Head::Reference(_) | Head::Array => Some(vec![(0, is_sync)]),
        Head::Tuple => {
            let mut asks = Vec::new();
            for index in 0..ty.arguments().values.len() {
                asks.push((index, is_sync));
            }
            Some(asks)
        }
        Head::Dyn if lists_marker(ty, is_sync) => Some(Vec::new()),
        Head::Named(_) => marker_asks(summaries, ty.as_data()?, is_sync),
        _ => None,
    }
}

/// What a named type's rule asks, in the order in which it is stated.
pub fn marker_asks(summaries: &Summaries, ty: DataRef<'_>, is_sync: bool) -> Option<Asks> {
    match ty.item().lang() {
        Some(LangItem::NonNull | LangItem::MaybeNan) => Some(Vec::new()),
        Some(LangItem::RefSlice) => Some(vec![(0, true)]),
        Some(LangItem::MutSlice) => Some(vec![(0, is_sync)]),
        _ if ty.item().get().is_linked() => (!is_sync).then_some(Vec::new()),
        _ => Some(summaries.marker_rule(ty.id())?.asks(is_sync)?.to_vec()),
    }
}

fn lists_marker(object: &Value<'_>, is_sync: bool) -> bool {
    let marker = if is_sync {
        LangItem::Sync
    } else {
        LangItem::Send
    };
    let bounds = object.arguments();
    for bound in &bounds.values {
        if let Some((of, _)) = bound.as_bound()
            && of.item().lang() == Some(marker)
        {
            return true;
        }
    }
    false
}

/// The name of the goal of a type with an `impl Owns`.
pub fn rule_goal(ty: ItemRef<'_>) -> String {
    format!("{}-threads", name_of(ty.path()))
}

pub(crate) fn define_rule(
    written: &Written<'_>,
    ty: DataRef<'_>,
    stated: &mut Stated,
) -> Result<(), Error> {
    let item = ty.item();
    let Some(rule) = written.summaries.marker_rule(ty.id()) else {
        return Ok(());
    };

    let head = || Library::Contracts.cite(item, "head");
    let ways = match item.lang() {
        Some(LangItem::Table) => logic("within_table"),
        lang if is_dyn_pointer(lang) => logic("to_pointee"),
        _ => logic("to_parameter").apply(head()),
    };
    let fields = Named::new()
        .with("id", Term::project(head(), "id"))
        .with("ways", ways)
        .with("for_send", quote_asks(rule.asks(false), ty)?)
        .with("for_sync", quote_asks(rule.asks(true), ty)?);
    written.define(
        stated,
        Library::Contracts,
        "threads-rule",
        Named::new(),
        logic("StatedRule"),
        fields.into_record(),
    );

    if !is_its_fields(ty) {
        stated.laws.push(Law {
            subject: ty.id(),
            name: Name::new(&rule_goal(item)),
            kind: LawKind::Threads,
            location: written.location(),
        });
    }
    Ok(())
}

fn quote_asks(asks: Option<&[(usize, bool)]>, ty: DataRef<'_>) -> Result<Term, Error> {
    match asks {
        Some([]) => Ok(quote::some(list(Vec::new()))),
        Some(asks) => Ok(quote::some(list(needs_in_name(asks, ty)?))),
        None => Ok(quote::none()),
    }
}

/// The logic goes by positions in the type's name.
fn needs_in_name<'a>(asks: &[(usize, bool)], ty: DataRef<'a>) -> Result<Vec<Term>, Error> {
    let mut scope = Scope::new(ty.item())?;
    let (slots, mut needs) = (argument_slots(&mut scope, ty)?, Vec::new());
    for &(index, is_sync) in asks {
        let Some(Some(slot)) = slots.get(index) else {
            return Err(Error::IllFormed(Flaw::MissingSlot));
        };
        let earlier = scope.slots().iter().take(*slot);
        let position = Term::Number(earlier.filter(|it| it.is_in_name()).count() as u64);
        needs.push(logic(if is_sync { "needs_sync" } else { "needs_send" }).apply(position));
    }
    Ok(needs)
}
