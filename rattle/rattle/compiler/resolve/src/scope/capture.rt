// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reading an item's arguments off a written type.

ghost { from Rattle.resolve.specs.Terms use HasSeconds };
ghost { from Rattle.types.specs.Known use AddsNothing, AreEnough, IsImpl, IsItem };
ghost { from Rattle.types.specs.Ranges use HasAll, given };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from RattleLemmas.Options use IfSome };

use super::level::either;
use super::named_impl::header_of;
use super::witness::has_lifetimes_of;
use crate::scope::Fact;
use crate::terms::{
    Arguments, is_named_lifetime, names_level, names_lifetime, names_lifetime_or_level,
    trait_arguments, unshift, unshift_lifetime,
};
use base::{ItemId, SmallVec};
use traits::may_match;
use types::proved::Inference;
use types::{Head, Item, Level, Lifetime, Parameter, Table, Ty, UnknownKind};
use walk::Preorder;

/// A function's arguments as its path wrote them, as one `Head::Tuple`, if they name a lifetime or
/// a level. In `Type::function`, `self_ty` is that type, which has the impl's arguments.
pub(crate) fn written_instance(
    items: &types::Items,
    types: &mut Inference,
    function: ItemId,
    arguments: &[Ty],
    lifetimes: &[Lifetime],
    levels: &[Option<Level>],
    self_ty: Option<(ItemId, Ty)>,
) -> Option<Ty>
    requires arguments { HasAll types.old.table arguments.now }
    requires self_ty { IfSome self_ty (λ it. Has types.old.table it.1) }
    requires function { IsItem items.now function }
    requires is_impl { IfSome self_ty (λ it. IsImpl items.now it.0) }
    ensures keeps { AddsNothing types.old.table types.new.table }
    ensures has { HasAny types.new.table result }
{
    if lifetimes.is_empty() && levels.is_empty() && !names_any(types, arguments, self_ty) {
        return None;
    }

    let (captured, named) = captured_by_self(items, types, self_ty);
    captured.note_strays(types, items.known(function));
    named.note_strays(types, items.known(function));
    let terms = captured.over(types, arguments);
    let of_self = named.lifetimes_for(items.known(function));
    let all_lifetimes = named_or(lifetimes, of_self.as_slice());
    let count = items.known(function).generics().levels().len();
    let given = either(levels, &captured.levels);
    let all_levels = either(given.as_slice(), &vec![None; count]);
    Some(types.make_with_levels(Head::Tuple, &all_lifetimes, all_levels.as_slice(), &terms))
}

/// `others`, with each named one of `written` in its place.
fn named_or(written: &[Lifetime], others: &[Lifetime]) -> Vec<Lifetime> {
    let mut all = Vec::new();
    for index in 0..others.len() {
        all.push(match written.get(index) {
            Some(&it) if is_named_lifetime(it) => it,
            _ => others[index],
        });
    }
    all
}

fn names_any(types: &Inference, arguments: &[Ty], self_ty: Option<(ItemId, Ty)>) -> bool
    requires arguments { HasAll types.now.table arguments.now }
    requires self_ty { IfSome self_ty (λ it. Has types.now.table it.1) }
{
    let mut is_named = match self_ty {
        Some((_, ty)) => names_lifetime_or_level(types, ty),
        None => false,
    };
    for &argument in arguments {
        is_named |= names_lifetime_or_level(types, argument);
    }
    is_named
}

/// The same for `value.method::<..>()`, if it gives a lifetime or names a level. What the method
/// inherits isn't written.
pub(crate) fn written_method(
    types: &mut Inference,
    method: &Item,
    arguments: &[Ty],
    mut written: &[Ty],
    lifetimes: &[Lifetime],
    levels: &[Option<Level>],
) -> Option<Ty>
    requires arguments { HasAll types.old.table arguments.now }
    requires written { HasAll types.old.table written.now }
    ensures keeps { AddsNothing types.old.table types.new.table }
    ensures has { HasAny types.new.table result }
{
    let generics = method.generics();
    if lifetimes.is_empty()
        && levels.is_empty()
        && !any_names_level(types, arguments)
        && !any_names_level(types, written)
    {
        return None;
    }

    let mut terms = Arguments::new();
    for index in 0..arguments.len() {
        let mut term = arguments[index];
        if index < generics.inherited() as usize {
            term = types.fresh(UnknownKind::Any);
            types.unify(term, arguments[index]);
        } else if is_writable(generics.parameters().get(index))
            && let [first, rest @ ..] = written
        {
            term = *first;
            written = rest;
        }
        terms.push(term);
    }
    let all = named_or(
        lifetimes,
        &vec![Lifetime::Inferred; generics.lifetimes().len()],
    );
    Some(types.make_with_levels(Head::Tuple, &all, levels, terms.terms.as_slice()))
}

fn is_writable(parameter: Option<&Parameter>) -> bool {
    matches!(parameter, Some(it) if !it.is_impl_trait() && !matches!(it, Parameter::Witness(_)))
}

fn any_names_level(types: &Inference, list: &[Ty]) -> bool
    requires { HasAll types.now.table list.now }
{
    for &ty in list {
        if names_level(types, ty) {
            return true;
        }
    }
    false
}

/// Whether the impl is for the lifetimes that a written type names.
pub(crate) fn fits_named_lifetimes(
    items: &types::Items,
    types: &Inference,
    id: ItemId,
    ty: Ty,
) -> bool
    requires has { Has types.now.table ty }
    requires is_impl { IsImpl items.now id }
{
    if !names_lifetime(types, ty) {
        return true;
    }

    let (item, mut captured) = (items.known(id), Captured::new());
    let fits = capture_named(
        item.own_table(),
        items.known_impl(id).self_ty(),
        types,
        ty,
        &mut captured,
    );
    captured.note_strays(types, item);
    fits
}

/// Sets each lifetime parameter in `pattern` to the one that `ty` names there, unless two disagree.
fn capture_named(
    table: &Table,
    pattern: Ty,
    types: &Inference,
    ty: Ty,
    captured: &mut Captured,
) -> bool
    requires has { Has types.now.table ty }
    requires own { Has table.now pattern }
    ensures { captured.new.terms ≡ captured.old.terms }
{
    let mut walk = Preorder::new((pattern, ty));
    while let Some((expected, part)) = walk.next() {
        if matches!(table.head_at(expected), Head::Parameter(_) | Head::Part(_))
            || types.resolve(part) != part
        {
            continue;
        }

        let (declared, written) = (table.lifetimes_at(expected), types.lifetimes(part));
        for position in 0..declared.len().min(written.len()) {
            if !capture_one(declared[position], written[position], captured) {
                return false;
            }
        }
        walk.enter_pairs(table.children_at(expected), types.children(part));
    }
    true
}

/// The second has only the lifetimes that the type names.
fn captured_by_self(
    items: &types::Items,
    types: &mut Inference,
    self_ty: Option<(ItemId, Ty)>,
) -> (Captured, Captured)
    requires has { IfSome self_ty (λ it. Has types.old.table it.1) }
    requires is_impl { IfSome self_ty (λ it. IsImpl items.now it.0) }
    ensures keeps { AddsNothing types.old.table types.new.table }
    ensures has { HasSeconds types.new.table result.0.terms }
{
    let (mut captured, mut named) = (Captured::new(), Captured::new());
    let Some((id, ty)) = self_ty else {
        return (captured, named);
    };

    let (table, header) = (items.known(id).own_table(), items.known_impl(id).self_ty());
    captured.levels = vec![None; items.known(id).generics().levels().len()];
    capture(table, header, types, ty, &mut captured);
    capture_named(table, header, types, ty, &mut named);
    (captured, named)
}

fn capture_one(declared: Lifetime, written: Lifetime, captured: &mut Captured) -> bool
    ensures { captured.new.terms ≡ captured.old.terms }
{
    if !is_named_lifetime(written) {
        return true;
    }
    let Lifetime::Declared(index) = declared else {
        return declared == written;
    };

    let earlier = captured.lifetime(index as usize);
    captured.lifetimes.push((index, written));
    earlier.is_none() || earlier == Some(written)
}

/// Arguments, each after its parameter's index. The first term stays.
#[derive(Drop)]
pub(crate) struct Captured {
    lifetimes: SmallVec<(u32, Lifetime)>,
    /// By the parameter's index.
    pub(super) levels: Vec<Option<Level>>,
    terms: SmallVec<(u32, Ty)>,
    /// Whether a parameter would have to name a lifetime that the type itself binds, as the `T` of
    /// `fn(T)` would for `fn(&u8)`, or stand for one type at two lifetimes.
    misfits: bool,
}

impl Captured {
    /// It is a flaw if the pattern named a parameter that the item lacks.
    fn note_strays(&self, types: &Inference, item: &Item) {
        let generics = item.generics();
        if has_stray(self.terms.as_slice(), generics.parameters().len())
            || has_stray(self.lifetimes.as_slice(), generics.lifetimes().len())
        {
            types.note_flaw();
        }
    }

    fn new() -> Self
        ensures { length result.terms ≡ 0 }
    {
        Captured {
            lifetimes: SmallVec::new(),
            levels: Vec::new(),
            terms: SmallVec::new(),
            misfits: false,
        }
    }

    /// It is `None` for a parameter that the pattern doesn't name.
    pub(super) fn term(&self, index: usize) -> Option<Ty>
        ensures { (table : _) → HasSeconds table self.now.terms → HasAny table result }
    {
        let all = self.terms.as_slice();
        for back in 0..all.len() {
            let (own, term) = all[all.len() - 1 - back];
            if own as usize == index {
                return Some(term);
            }
        }
        None
    }

    /// These arguments, with its own in their places.
    fn over(&self, _types: &Inference, arguments: &[Ty]) -> Vec<Ty>
        requires {
            HasSeconds _types.now.table self.now.terms × HasAll _types.now.table arguments.now
        }
        ensures { HasAll _types.now.table result }
    {
        let mut terms = Vec::new();
        for index in 0..arguments.len() {
            match self.term(index) {
                Some(term) => terms.push(term),
                None => terms.push(arguments[index]),
            }
        }
        terms
    }

    /// It is `None` if nothing gave one, or two places disagree.
    fn lifetime(&self, index: usize) -> Option<Lifetime> {
        let mut found = None;
        for &(own, lifetime) in self.lifetimes.as_slice() {
            if own as usize == index && lifetime != Lifetime::Inferred {
                if found.is_some() && found != Some(lifetime) {
                    return None;
                }
                found = Some(lifetime);
            }
        }
        found
    }

    fn was_given(&self, lifetime: u32) -> bool {
        self.lifetimes.as_slice().iter().any(|it| it.0 == lifetime)
    }

    /// One for each of the item's. Any that isn't decided is inferred, which a header allows only in a witness.
    pub(super) fn lifetimes_for(&self, item: &Item) -> SmallVec<Lifetime> {
        let mut all = SmallVec::new();
        for index in 0..item.generics().lifetimes().len() {
            all.push(self.lifetime(index).unwrap_or(Lifetime::Inferred));
        }
        all
    }

    /// The first term that a parameter gets stays.
    pub(super) fn set(&mut self, index: usize, term: Ty)
        ensures {
            (table : _)
            → Has table term
            → HasSeconds table self.old.terms
            → HasSeconds table self.new.terms
        }
    {
        if self.lacks(index) {
            self.terms.push((base::checked::to_u32(index), term));
        }
    }

    /// Whether the term has the lifetimes of any that the parameter has already.
    fn allows(&self, types: &Inference, index: usize, term: Ty) -> bool
        requires { HasSeconds types.now.table self.now.terms × Has types.now.table term }
    {
        match self.term(index) {
            Some(first) => has_lifetimes_of(types, first, term)
                || has_lifetimes_of(types, term, first),
            None => true,
        }
    }

    fn lacks(&self, index: usize) -> bool {
        self.term(index).is_none()
    }

    pub(super) fn is_complete(&self, item: &Item) -> bool {
        for index in 0..item.generics().parameters().len() {
            if self.lacks(index) {
                return false;
            }
        }
        !self.misfits
    }

    /// With `!` for each that isn't known yet.
    pub(super) fn arguments(&self, item: &Item, types: &mut Inference) -> Arguments
        requires { HasSeconds types.old.table self.now.terms }
        ensures keeps { AddsNothing types.old.table types.new.table }
        ensures has { HasAll types.new.table result.terms }
        ensures enough { AreEnough item.now result.terms }
    {
        let mut arguments = Arguments {
            lifetimes: self.lifetimes_for(item),
            levels: SmallVec::from_slice(&self.levels),
            terms: SmallVec::new(),
        };
        let unknown = types.leaf(Head::Never);
        for index in 0..item.generics().parameters().len() {
            arguments.terms.push(self.term(index).unwrap_or(unknown));
        }
        arguments
    }

    /// The first witness that is missing though its bound's types are known. One whose lifetimes aren't
    /// comes last, since another's binding may give those.
    pub(super) fn next_condition(&self, item: &Item) -> Option<usize> {
        let (parameters, mut undecided) = (item.generics().parameters(), None);
        for index in 0..parameters.len() {
            if let Parameter::Witness(bound) = parameters[index]
                && self.lacks(index)
                && self.has_arguments_of(item.own_table(), bound)
            {
                if self.decides_lifetimes(item.own_table(), bound) {
                    return Some(index);
                }
                undecided = undecided.or(Some(index));
            }
        }
        undecided
    }

    fn decides_lifetimes(&self, table: &Table, bound: Ty) -> bool
        requires { Has table.now bound }
    {
        let mut walk = Preorder::new(bound);
        while let Some(part) = walk.next() {
            if matches!(table.head_at(part), Head::Binding(_)) {
                continue;
            }
            if self.lacks_any(table.lifetimes_at(part)) {
                return false;
            }
            walk.enter(table.children_at(part));
        }
        true
    }

    fn lacks_any(&self, lifetimes: &[Lifetime]) -> bool {
        lifetimes.iter().any(|it| match *it {
            Lifetime::Declared(index) => self.lifetime(index as usize).is_none(),
            _ => false,
        })
    }

    fn has_arguments_of(&self, table: &Table, bound: Ty) -> bool
        requires { Has table.now bound }
    {
        for &argument in table.children_at(bound) {
            if !matches!(table.head_at(argument), Head::Binding(_))
                && !self.decides(table, argument)
            {
                return false;
            }
        }
        true
    }

    fn decides(&self, table: &Table, ty: Ty) -> bool
        requires { Has table.now ty }
    {
        let mut walk = Preorder::new(ty);
        while let Some(part) = walk.next() {
            if matches!(table.head_at(part), Head::Parameter(index) if self.lacks(index as usize)) {
                return false;
            }
            walk.enter(table.children_at(part));
        }
        true
    }
}

/// The arguments that an impl's header takes from a bound, if it may match.
pub(super) fn captured_by(item: &Item, types: &mut Inference, bound: Ty) -> Option<Captured>
    requires { Has types.old.table bound }
    ensures keeps { AddsNothing types.old.table types.new.table }
    ensures has { IfSome result (λ it. HasSeconds types.new.table it.terms) }
{
    let (table, declared) = (item.own_table(), header_of(item)?);
    let mut captured = Captured::new();
    captured.levels = vec![None; item.generics().levels().len()];
    capture_lifetimes(
        table.lifetimes_at(declared),
        types.lifetimes(bound),
        0,
        &mut captured,
    );
    capture_levels(table, declared, types, bound, &mut captured.levels);

    let arguments = SmallVec::from_slice(trait_arguments(types, bound));
    let (wanted, patterns) = (arguments.as_slice(), table.children_at(declared));
    if wanted.len() > patterns.len() {
        types.note_flaw();
        return None;
    }
    for index in 0..wanted.len() {
        let pattern = patterns[index];
        if !may_match(table, pattern, types, wanted[index]) {
            return None;
        }
        capture(table, pattern, types, wanted[index], &mut captured);
    }
    settle_free_lifetimes(item, &mut captured);
    Some(captured)
}

/// No associated type can have a lifetime that is in neither the header nor a binding, so `'static` will do.
fn settle_free_lifetimes(item: &Item, captured: &mut Captured)
    ensures { captured.new.terms ≡ captured.old.terms }
{
    for index in 0..item.generics().lifetime_count() {
        if !captured.was_given(index) && !is_in_a_binding(item, Lifetime::Declared(index)) {
            captured.lifetimes.push((index, Lifetime::Static));
        }
    }
}

fn is_in_a_binding(item: &Item, lifetime: Lifetime) -> bool {
    let table = item.own_table();
    for index in 0..table.len() {
        let ty = Ty::from_index(index);
        if matches!(table.head_at(ty), Head::Binding(_)) && mentions(table, ty, lifetime) {
            return true;
        }
    }
    false
}

fn mentions(table: &Table, ty: Ty, lifetime: Lifetime) -> bool
    requires { Has table.now ty }
{
    table.any_part(ty, |part| table.lifetimes_at(part).contains(&lifetime))
}

/// The value of each binding in a parameter's bound, and the projection that its fact has there.
/// Under a `for<..>` there are none, since a value may have a lifetime that has no name here.
pub(super) fn bindings_of(
    item: &Item,
    parameter: usize,
    types: &mut Inference,
    fact: Fact,
) -> (SmallVec<Ty>, SmallVec<Ty>)
    requires { Has types.old.table fact.bound × Has types.old.table fact.witness }
    ensures keeps { AddsNothing types.old.table types.new.table }
    ensures has { HasAll item.now.table result.0 × HasAll types.new.table result.1 }
{
    let (table, mut walk) = (item.own_table(), Preorder::empty());
    if let Some(&Parameter::Witness(bound)) = item.generics().parameters().get(parameter)
        && matches!(table.head_at(bound), Head::Bound { binds: 0, .. })
        && matches!(types.head(fact.bound), Head::Bound { binds: 0, .. })
    {
        walk.enter_with(table.children_at(bound), fact.witness);
    }

    let (mut patterns, mut values) = (SmallVec::new(), SmallVec::new());
    while let Some((pattern, whole)) = walk.next() {
        if let Head::Binding(index) = table.head_at(pattern) {
            if !table.is_generic_binding_at(pattern) {
                let part = types.make(Head::Part(index), &[], &[whole]);
                walk.enter_with(table.children_at(pattern), part);
            }
        } else if whole != fact.witness {
            patterns.push(pattern);
            values.push(whole);
        }
    }
    (patterns, values)
}

/// Takes the lifetimes that `shown` names in its bindings. Those are the same under any `for<..>`, so this
/// serves where [`bindings_of`] has nothing.
pub(super) fn capture_from_bindings(
    table: &Table,
    condition: Ty,
    types: &Inference,
    shown: Ty,
    captured: &mut Captured,
)
    requires has { Has types.now.table shown }
    requires own { Has table.now condition }
    ensures { captured.new.terms ≡ captured.old.terms }
{
    let (patterns, given) = (table.children_at(condition), types.children(shown));
    for index in 0..patterns.len() {
        let pattern = patterns[index];
        if !matches!(table.head_at(pattern), Head::Binding(_)) {
            continue;
        }
        for other in 0..given.len() {
            if may_match(table, pattern, types, given[other]) {
                capture_named(table, pattern, types, given[other], captured);
            }
        }
    }
}

/// It passes over a pattern that doesn't fit its type.
pub(super) fn capture_each(
    table: &Table,
    patterns: &[Ty],
    types: &mut Inference,
    given: &[Ty],
    captured: &mut Captured,
)
    requires captured { HasSeconds types.old.table captured.old.terms }
    requires has { HasAll types.old.table given.now }
    requires own { HasAll table.now patterns.now }
    ensures keeps { AddsNothing types.old.table types.new.table }
    ensures captured { HasSeconds types.new.table captured.new.terms }
{
    for index in 0..patterns.len().min(given.len()) {
        if may_match(table, patterns[index], types, given[index]) {
            capture(table, patterns[index], types, given[index], captured);
        }
    }
}

/// Sets each parameter in `pattern` to the part of `ty` at its position, as that reads outside `ty`.
fn capture(table: &Table, pattern: Ty, types: &mut Inference, ty: Ty, captured: &mut Captured)
    requires captured { HasSeconds types.old.table captured.old.terms }
    requires has { Has types.old.table ty }
    requires own { Has table.now pattern }
    ensures keeps { AddsNothing types.old.table types.new.table }
    ensures captured { HasSeconds types.new.table captured.new.terms }
{
    // Each part has the number of binders around it, and whether it is in a witness.
    let mut walk = Preorder::new((pattern, ty, 0u32, false));
    while let Some((expected, part, outside, is_in_witness)) = walk.next() {
        match table.head_at(expected) {
            Head::Parameter(index) if is_in_witness && !captured.lacks(index as usize) => {}
            Head::Parameter(index) => match unshift(types, part, outside) {
                Some(term) if captured.allows(types, index as usize, term) => captured.set(
                    index as usize,
                    term,
                ),
                _ => captured.misfits = true,
            },
            Head::Part(_) => {}
            head => {
                let inside = outside.saturating_add(head.binds_lifetimes() as u32);
                // A witness only repeats lifetimes, and may be under its own bound's `for<..>`.
                let is_witness = is_in_witness || matches!(head, Head::Impl(_) | Head::BuiltIn(_));
                if !is_witness {
                    let lifetimes = types.lifetimes(part);
                    capture_lifetimes(table.lifetimes_at(expected), lifetimes, inside, captured);
                }
                capture_levels(table, expected, types, part, &mut captured.levels);

                let (patterns, parts) = (table.children_at(expected), types.children(part));
                let mut index = patterns.len().min(parts.len());
                while index > 0 {
                    index -= 1;
                    walk.push((patterns[index], parts[index], inside, is_witness));
                }
            }
        }
    }
}

/// Both lists are under this many binders.
fn capture_lifetimes(
    written: &[Lifetime],
    actual: &[Lifetime],
    binders: u32,
    captured: &mut Captured,
)
    ensures { captured.new.terms ≡ captured.old.terms }
{
    for position in 0..written.len().min(actual.len()) {
        if let Lifetime::Declared(index) = written[position] {
            match unshift_lifetime(actual[position], binders) {
                Some(lifetime) => captured.lifetimes.push((index, lifetime)),
                None => captured.misfits = true,
            }
        }
    }
}

/// Sets each level parameter that an argument of `pattern`'s head decides, unless it has a value.
pub(super) fn capture_levels(
    table: &Table,
    pattern: Ty,
    types: &Inference,
    ty: Ty,
    captured: &mut Vec<Option<Level>>,
)
    requires { Has types.now.table ty }
{
    let (declared, actual) = (table.levels(pattern), types.levels(ty));
    for position in 0..declared.len() {
        if let Some(level) = declared[position]
            && let Some((index, added)) = level.as_raised()
            && let Some(slot) = captured.get_mut(index as usize)
            && slot.is_none()
        {
            let given = actual.get(position).copied().unwrap_or(types.bare_level());
            *slot = given.and_then(|it| it.minus(added));
        }
    }
}

fn has_stray<T: Copy>(all: &[(u32, T)], count: usize) -> bool {
    for &(index, _) in all {
        if index as usize >= count {
            return true;
        }
    }
    false
}
