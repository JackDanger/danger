// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types with all of their lifetimes and arguments filled in.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::handles::{Place, Ty, Variable};
use crate::ownership::ancestors::{Climb, Link};
use crate::ownership::values::field_of;
use crate::terms::expr::{Expr, count, plus};
use crate::terms::forms::lang_of;
pub(crate) use crate::terms::forms::{Instance, Outline, Type};
use crate::terms::refusals::Flaw;
use crate::upcasts::listing_of;
use crate::walks::{Fold, Visit};
use borrowck::Atom;
use types::{
    Access, DataRef, Definition, Form, Head, HeadRef, Hiding, LangItem, Level, Lifetime, TypeRef,
    Variant,
};

/// The type, and each one inside it.
pub(crate) fn with_all_parts<'a>(ty: &Type<'a>) -> Vec<Type<'a>> {
    let (mut all, mut pending) = (Vec::new(), vec![ty.clone()]);
    while let Some(next) = pending.pop() {
        pending.append(&mut next.parts.clone());
        all.push(next);
    }
    all
}

/// Whether it has a `dyn Future` that can be opened, and whose output names a type parameter.
fn opens_future_at_a_parameter(field: TypeRef<'_>) -> bool {
    let mut walk = field.parts();
    while let Some(pointer) = walk.next() {
        let traits = pointer.dyn_bounds();
        if traits
            .iter()
            .any(|it| it.item().lang() == Some(LangItem::Future))
            && names_a_parameter(pointer)
            && Hiding::of(&traits, listing_of(pointer)).is_some()
        {
            return true;
        }
    }
    false
}

fn names_a_parameter(ty: TypeRef<'_>) -> bool {
    let mut walk = ty.parts();
    while let Some(part) = walk.next() {
        if let Head::Parameter(_) = part.head() {
            return true;
        }
    }
    false
}

/// The lifetimes that are still to be handed out, in order.
#[derive(Drop)]
pub(crate) struct Supply<'a> {
    remaining: Vec<Expr<'a>>,
    tied: Vec<(u32, Expr<'a>)>,
    /// A variable also has one where the real type of an `impl Trait` has `'static`.
    is_of_variable: bool,
}

/// Those that an item's header has, at these arguments for the item's own.
pub(crate) fn levels_at(written: &[Option<Level>], arguments: &[Level]) -> Vec<Option<Level>> {
    let given: Vec<Option<Level>> = arguments.iter().map(|it| Some(*it)).collect();
    types::levels_at(written, &given, Some(Level::LOGIC))
        .as_slice()
        .to_vec()
}

/// A late lifetime's position among a call's regions. Any other has 0.
fn position_in_call(late: &[usize], index: usize) -> usize {
    late.iter().position(|it| *it == index).unwrap_or(0)
}

impl<'a> Builder<'a> {
    fn hides_clauses_at_a_parameter(&self, field: TypeRef<'a>) -> bool {
        let mut walk = field.parts();
        while let Some(part) = walk.next() {
            if let HeadRef::Bound { of, .. } = part.head_ref()
                && of.item().lang() != Some(LangItem::Future)
                && names_a_parameter(part)
            {
                for method in &of.methods() {
                    let summary = self.plan.summaries().find(method.item().id());
                    if summary.is_some_and(|it| !it.ghosts.is_empty()
                        || it.has_requires
                        || it.has_ensures)
                    {
                        return true;
                    }
                }
            }
        }
        false
    }

    pub(crate) fn key(&self, atom: Option<Atom>) -> Expr<'a> {
        self.exprs.number(self.key_number(atom))
    }

    /// Key 0 is `'static`, and the lifetime parameters come before the loans.
    pub(crate) fn key_number(&self, atom: Option<Atom>) -> u32 {
        match atom {
            None | Some(Atom::Call | Atom::Reaches(_)) => 0,
            Some(Atom::Parameter(index)) => self.stated_key(plus(index, 1)),
            Some(Atom::Local(local)) => plus(self.first_local_key(), local.index()),
        }
    }

    /// A closure's contract may state one of its lifetimes as another.
    pub(crate) fn stated_key(&self, position: u32) -> u32 {
        let Some(index) = position.checked_sub(1) else {
            return 0;
        };
        match statements::stated_lifetime(self.own.item().get(), index) {
            Lifetime::Declared(stated) => self.parameter_key(plus(stated, 1)),
            _ => 0,
        }
    }

    /// An early lifetime is among the function's generics, so its key follows those that each call picks.
    pub(crate) fn parameter_key(&self, position: u32) -> u32 {
        let Some(index) = (position as usize).checked_sub(1) else {
            return 0;
        };

        let Ok(is_early) = self.found(self.is_early.get(index).copied(), Flaw::NoArgument) else {
            return 0;
        };

        let (dangling, late) = (
            self.own.item().dangling_lifetimes(),
            statements::late_lifetimes(self.own.seen.item()),
        );
        let order = |it: usize| {
            (
                dangling.contains(&count(it)),
                position_in_call(&late, it),
                it,
            )
        };

        let mut key = 1u32;
        for (other, other_is_early) in self.is_early.iter().enumerate() {
            let comes_first = if *other_is_early == is_early {
                order(other) < order(index)
            } else {
                is_early
            };
            key = plus(key, comes_first as u32);
        }
        if dangling.contains(&count(index)) {
            key = plus(key, count(self.unnamed_key_count()));
        }
        key
    }

    /// The index and key of each lifetime parameter that may have ended.
    pub(crate) fn dangling_parameters(&self) -> Vec<(u32, Expr<'a>)> {
        let mut all = Vec::new();
        for index in &self.own.item().dangling_lifetimes() {
            all.push((*index, self.key(Some(Atom::Parameter(*index)))));
        }
        all
    }

    /// Of the lifetime parameters and the hidden lifetimes.
    pub(crate) fn lifetime_key_count(&self) -> u32 {
        plus(count(self.is_early.len()), count(self.unnamed_key_count()))
    }

    pub(crate) fn first_local_key(&self) -> u32 {
        plus(self.lifetime_key_count(), 1)
    }

    pub(crate) fn region(&self, lifetime: &[Atom]) -> Expr<'a> {
        let (mut keys, mut reached) = (Vec::new(), Vec::new());
        for &atom in lifetime {
            let key = self.key(Some(atom));
            match atom {
                Atom::Reaches(Lifetime::Declared(index)) | Atom::Parameter(index)
                    if self.has_shortened && self.own.declared.has_once(index) => {
                    if matches!(atom, Atom::Parameter(_)) {
                        keys.push(key);
                    }
                    self.add_call_keys(&mut keys);
                    if self.has_bounds_key {
                        keys.push(self.exprs.number(self.bounds_key()));
                    }
                }
                Atom::Call => {
                    self.add_call_keys(&mut keys);
                    if self.has_bounds_key {
                        keys.push(self.exprs.number(self.bounds_key()));
                    }
                }
                Atom::Reaches(Lifetime::Declared(index)) => {
                    reached.push(self.key(Some(Atom::Parameter(index))))
                }
                Atom::Reaches(_) => reached.push(self.key(None)),
                _ if key != self.key(None) && !keys.contains(&key) => keys.push(key),
                _ => {}
            }
        }
        if !reached.is_empty() {
            self.add_keys_outliving(&reached, &mut keys);
        }

        for (shorter, longer) in &self.implied_keys {
            if *shorter == self.key(None) || keys.contains(shorter) {
                keys.retain(|key| key != longer);
            }
        }
        self.exprs.list(&keys)
    }

    /// From here on, a reference ends with the call if the header has its lifetime just once.
    pub(crate) fn shorten_parameters(&mut self) {
        self.has_shortened = true;
        for variable in self.function.parameters() {
            let ty = self.binding(variable).ty.clone();
            if self.lone_lifetime(variable, &ty).is_some() {
                let regions = self.lifetimes_in(&ty);
                self.shorten(variable, &regions);
            }
        }
    }

    pub(crate) fn as_shortened(&self, variable: Variable<'a>, ty: Type<'a>) -> Type<'a> {
        let Some(index) = self.lone_lifetime(variable, &ty) else {
            return ty;
        };
        let mut draft = ty.draft();
        draft.lifetimes = vec![self.region(&[Atom::Parameter(index)])];
        self.instance(draft)
    }

    /// A slice has to be shortened only if it may be assigned.
    fn lone_lifetime(&self, variable: Variable<'a>, ty: &Type<'a>) -> Option<u32> {
        let shortens = match lang_of(ty.named) {
            Some(LangItem::RefSlice | LangItem::MutSlice) => self
                .function
                .declaration(variable)
                .is_mutable,
            _ => matches!(ty.head, types::Head::Reference(_)),
        };
        if !self.has_shortened || !shortens {
            return None;
        }
        for index in 0..count(self.is_early.len()) {
            let own = self.exprs.list(&[self.key(Some(Atom::Parameter(index)))]);
            if ty.lifetimes.first() == Some(&own) && self.own.declared.has_once(index) {
                return Some(index);
            }
        }
        None
    }

    pub(crate) fn regions(&self, lifetimes: &[derivation::Atoms]) -> Vec<Expr<'a>> {
        let mut regions = Vec::new();
        for lifetime in lifetimes {
            regions.push(self.region(lifetime));
        }
        regions
    }

    pub(crate) fn supply(&self, regions: &[Expr<'a>]) -> Supply<'a> {
        let mut remaining = regions.to_vec();
        remaining.reverse();
        Supply {
            remaining,
            tied: Vec::new(),
            is_of_variable: false,
        }
    }

    /// A type of this function's. Once the supply is used up, an inferred lifetime is `'static`.
    pub(crate) fn own_type(&mut self, ty: Ty<'a>, supply: &mut Supply<'a>) -> Type<'a> {
        let (table, mut none) = (self.function.table(), self.supply(&[]));
        let (mut fold, mut visit) = (Fold::new(), Visit::Enter((ty, false)));
        loop {
            visit = match visit {
                Visit::Enter((ty, is_in_witness)) => {
                    let head = table.named(ty);
                    let outer = self.enter_type(head.get());
                    let (mut lifetimes, mut parts) = (Vec::new(), Vec::new());
                    for lifetime in table.lifetimes(ty) {
                        if is_in_witness {
                            lifetimes.push(self.own_lifetime(*lifetime, &mut none));
                        } else {
                            lifetimes.push(self.own_lifetime(*lifetime, supply));
                        }
                    }
                    for (index, part) in table.children(ty).iter().enumerate() {
                        parts.push((*part, is_in_witness || self.bound_at(head, index).is_some()));
                    }
                    let outline = Outline {
                        head,
                        lifetimes,
                        levels: table.levels(ty),
                    };
                    fold.after(parts, (outline, outer))
                }
                Visit::Leave(waiting, parts) => {
                    let (outline, outer) = waiting;
                    self.function_depth = outer;
                    fold.value(self.formed(outline, parts))
                }
                Visit::Done(whole) => return whole,
            };
        }
    }

    fn own_lifetime(&self, lifetime: Lifetime, supply: &mut Supply<'a>) -> Expr<'a> {
        let forever = self.exprs.list(&[]);
        match lifetime {
            Lifetime::Static if supply.is_of_variable => supply.remaining.pop().unwrap_or(forever),
            Lifetime::Static => forever,
            Lifetime::HigherRanked { depth, index } => self
                .bound_lifetime(depth, index)
                .unwrap_or(forever),
            Lifetime::Declared(index) => match self.key(Some(Atom::Parameter(index))) {
                key if key == self.key(None) => forever,
                key => self.exprs.list(&[key]),
            },
            Lifetime::Inferred => supply.remaining.pop().unwrap_or(forever),
            Lifetime::InferredTogether(number) => {
                for (other, found) in &supply.tied {
                    if *other == number {
                        return *found;
                    }
                }
                let next = supply.remaining.pop().unwrap_or(forever);
                supply.tied.push((number, next));
                next
            }
        }
    }

    /// A type of another item's, at these arguments.
    pub(crate) fn item_type(
        &mut self,
        ty: TypeRef<'a>,
        regions: &[Expr<'a>],
        levels: &[Level],
        arguments: &[Type<'a>],
    ) -> Type<'a> {
        let (mut fold, mut visit) = (Fold::new(), Visit::Enter(ty));
        loop {
            visit = match visit {
                Visit::Enter(ty) if let Head::Parameter(index) = ty.head() => fold.value(
                    self.argument_at(arguments, index),
                ),
                Visit::Enter(ty) => {
                    let (head, outer) = (ty.head_ref(), self.enter_type(ty.head()));
                    let mut lifetimes = Vec::new();
                    for lifetime in ty.lifetimes() {
                        lifetimes.push(match *lifetime {
                            Lifetime::Declared(index) => self.lifetime_at(regions, index as usize),
                            Lifetime::HigherRanked { depth, index }
                                if let Some(bound) = self.bound_lifetime(depth, index) => bound,
                            _ => self.exprs.list(&[]),
                        });
                    }
                    let outline = Outline {
                        head,
                        lifetimes,
                        levels: levels_at(ty.levels(), levels),
                    };
                    fold.after(ty.children().collect(), (outline, outer))
                }
                Visit::Leave(waiting, parts) => {
                    let (outline, outer) = waiting;
                    self.function_depth = outer;
                    fold.value(self.formed(outline, parts))
                }
                Visit::Done(whole) => return whole,
            };
        }
    }

    /// A type of a function's header, as it is called.
    pub(crate) fn type_of_callee(&mut self, ty: TypeRef<'a>, called: &Called<'a>) -> Type<'a> {
        let levels = called.function.levels;
        self.item_type(ty, &called.lifetimes, levels, &called.arguments)
    }

    /// A type of a struct's or an enum's, at the arguments that this one has.
    pub(crate) fn type_in(&mut self, ty: TypeRef<'a>, whole: &Type<'a>) -> Type<'a> {
        self.item_type(ty, &whole.lifetimes, &whole.decided_levels(), &whole.parts)
    }

    /// What stands for an item's parameter.
    pub(crate) fn argument_at(&self, arguments: &[Type<'a>], index: u32) -> Type<'a> {
        match arguments.get(index as usize) {
            Some(it) => it.clone(),
            None => self.no_type(Flaw::NoArgument),
        }
    }

    /// What stands for a lifetime that an item declares, a type binds or a term mentions.
    pub(crate) fn lifetime_at(&self, lifetimes: &[Expr<'a>], index: usize) -> Expr<'a> {
        match lifetimes.get(index) {
            Some(it) => *it,
            None => self.no_term(Flaw::NoArgument),
        }
    }

    /// With `'static` for each inferred lifetime.
    pub(crate) fn plain_type(&mut self, ty: Ty<'a>) -> Type<'a> {
        let mut supply = self.supply(&[]);
        self.own_type(ty, &mut supply)
    }

    pub(crate) fn variable_type(
        &mut self,
        variable: Variable<'a>,
        regions: &[Expr<'a>],
    ) -> Type<'a> {
        let mut supply = self.supply(regions);
        supply.is_of_variable = true;
        let declared = self.own_type(self.type_in_body(variable), &mut supply);
        let declared = self.as_shortened(variable, declared);
        self.as_held(variable, &declared)
    }

    /// A closure's type never varies. So a variable that it moves itself to has its lifetimes, even if two are equal.
    /// One that captures a closure, a future or a returned type keeps those that were inferred.
    fn type_in_body(&self, variable: Variable<'a>) -> Ty<'a> {
        let (table, ty) = (
            self.function.table(),
            self.function.declaration(variable).ty,
        );
        if self.own.declared.is_of_closure()
            && let Head::Named(_) = table.head(ty)
            && let Some(receiver) = self.function.parameters().into_iter().next()
            && table.head(self.function.declaration(receiver).ty) == table.head(ty)
            && !self.captures_an_unwritten_type(ty)
        {
            return self.function.declaration(receiver).ty;
        }
        ty
    }

    /// A closure's captures are among its type's arguments.
    fn captures_an_unwritten_type(&self, closure: Ty<'a>) -> bool {
        let table = self.function.table();
        let mut pending = table.children(closure);
        while let Some(next) = pending.pop() {
            if let HeadRef::Named(it) = table.named(next)
                && it.get().origin() != types::Origin::Written
            {
                return true;
            }
            pending.append(&mut table.children(next));
        }
        false
    }

    pub(crate) fn type_of(&mut self, place: Place<'a>) -> Type<'a> {
        let places = self.function.places();
        let climb = Climb::to_variable(places, place);
        let mut ty = self.binding(places.root(climb.top())).ty;
        for link in climb.links().iter().rev() {
            ty = self.part_type(&ty, *link);
        }
        ty
    }

    /// The type of the link's place, from its parent's.
    pub(crate) fn part_type(&mut self, whole: &Type<'a>, link: Link<'a>) -> Type<'a> {
        match field_of(link.step) {
            Some((variant, index)) => self.field_type(whole, variant, index),
            None if self.is_receiver(link.parent) => whole.clone(),
            None => self.inside(whole, 0),
        }
    }

    /// What a place's step leads to, in a pointer, an array, a slice or a tuple.
    pub(crate) fn inside(&self, whole: &Type<'a>, index: u32) -> Type<'a> {
        match whole.parts.get(index as usize) {
            Some(part) => part.clone(),
            None => self.no_type(Flaw::IllTyped),
        }
    }

    pub(crate) fn shared_type(&self, lifetime: Expr<'a>, referent: &Type<'a>) -> Type<'a> {
        Instance::reference(Access::Shared, lifetime, referent)
    }

    pub(crate) fn field_type(&mut self, whole: &Type<'a>, variant: u32, index: u32) -> Type<'a> {
        let HeadRef::Named(it) = whole.named else {
            return self.inside(whole, index);
        };
        let variants = self.seen(it).variants();
        let fields = variants.get(variant as usize);
        match fields.and_then(|it| it.1.get(index as usize)) {
            Some(field) => {
                let declared = self.declared_field(it, whole, *field);
                self.with_fixed_keys(declared)
            }
            None => self.no_type(Flaw::NoField),
        }
    }

    /// An associated type in it gets its lifetimes from the whole type's arguments.
    fn declared_field(
        &mut self,
        data: DataRef<'a>,
        whole: &Type<'a>,
        field: TypeRef<'a>,
    ) -> Type<'a> {
        if self.doubt.is_none() && self.hides_clauses_at_a_parameter(field) {
            self.doubt = Some(
                "a field with a `dyn` at a type parameter, whose method has ghosts or clauses",
            );
        }
        if self.doubt.is_none() && opens_future_at_a_parameter(field) {
            self.doubt = Some("a field with a `dyn Future` at a type parameter that can be opened");
        }
        if self.seen(data).inner_parts().is_empty() {
            return self.type_in(field, whole);
        }

        let (item, levels) = (self.seen(data).item(), whole.decided_levels());
        let mut arguments = whole.parts.clone();
        self.fit_witnesses(item, &whole.lifetimes, &levels, &mut arguments);
        let written = self.item_type(field, &whole.lifetimes, &levels, &arguments);
        self.normalized_part(&written)
    }

    /// Those of each variant.
    pub(crate) fn declared_fields(
        &mut self,
        data: DataRef<'a>,
        whole: &Type<'a>,
    ) -> Vec<Vec<Type<'a>>> {
        let mut variants = Vec::new();
        for (_, fields) in &self.seen(data).variants() {
            let mut types = Vec::new();
            for field in fields {
                types.push(self.declared_field(data, whole, *field));
            }
            variants.push(types);
        }
        variants
    }

    pub(crate) fn definition(&self, head: HeadRef<'a>) -> Option<&'a Definition> {
        match head {
            HeadRef::Named(it) => Some(self.seen(it).get()),
            _ => None,
        }
    }

    pub(crate) fn has_hidden_fields(&self, head: HeadRef<'a>) -> bool {
        matches!(self.definition(head).map(|it| it.variants()), Some([only]) if only.has_hidden_fields())
    }

    pub(crate) fn variant_count(&self, place: Place<'a>) -> usize {
        match self.definition(self.named_at(place)) {
            Some(definition) => definition.variants().len(),
            None => 1,
        }
    }

    pub(crate) fn field_count(&self, place: Place<'a>, variant: u32) -> usize {
        match self.definition(self.named_at(place)) {
            Some(definition) => self
                .variant_in(definition, variant)
                .map_or(0, |it| it.fields().len()),
            None => self
                .function
                .table()
                .children(self.function.places().ty(place))
                .len(),
        }
    }

    pub(crate) fn variant_in(
        &self,
        definition: &'a Definition,
        variant: u32,
    ) -> Result<&'a Variant, Unsupported> {
        self.found(definition.variants().get(variant as usize), Flaw::NoField)
    }

    /// As a goal has it.
    pub(crate) fn field_name(&self, place: Place<'a>, variant: u32, index: u32) -> String {
        match self
            .definition(self.named_at(place))
            .and_then(|definition| definition.variants().get(variant as usize))
        {
            Some(it) => self.field_name_in(it, index as usize),
            None => format!("field-{index}"),
        }
    }

    /// Of a struct.
    pub(crate) fn own_field_name(&self, definition: &'a Definition, index: usize) -> String {
        match self.variant_in(definition, 0) {
            Ok(only) => self.field_name_in(only, index),
            Err(_) => String::new(),
        }
    }

    fn field_name_in(&self, variant: &Variant, index: usize) -> String {
        match self.found(variant.fields().get(index), Flaw::NoField) {
            Ok(field) if variant.form() == Form::Braces => String::from(field.name()),
            Ok(field) => format!("field-{}", field.name()),
            Err(_) => String::new(),
        }
    }
}
