// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The part of a coercion that lets the `dyn` be opened.
//!
//! The goal `as_hidden-METHOD` is like `as_dyn-METHOD`, but it takes a model for each argument or result
//! whose type mentions `Self`, or an associated type that the `dyn` leaves open.

mod supplied;

use super::tags::Tag;
use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::{Called, Need};
use crate::callees::coercions::object_limits::has_isize;
use crate::callees::objects::{Listed, open_types_of};
use crate::callees::relaxed::Span;
use crate::callees::showing::Goal;
use crate::items::Callable;
use crate::ownership::values::listed_at;
use crate::terms::expr::{Braces, Expr, count};
use crate::terms::forms::Outline;
use crate::terms::instances::{Instance, Type, levels_at, with_all_parts};
use statements::{Promise, promises_of};
use types::{Bundle, Head, HeadRef, HiddenBound, Hiding, Level, Listing, PartRef, Route, Subject};

/// How many the logic's `as_awaited` puts after a method's.
const FUTURE_PROMISES: usize = 7;

/// One of the hidden type's bounds, at this coercion.
#[derive(Drop)]
struct Met<'a> {
    hidden: HiddenBound<'a>,
    bound: Type<'a>,
    subject: Type<'a>,
    /// Whether its clauses can tell the subject's values apart.
    is_seen: bool,
    has_defaults: bool,
    witness: Type<'a>,
}

/// An argument or a result of a goal.
#[derive(Clone, Copy)]
struct Seen<'a> {
    domain: Expr<'a>,
    /// As the hidden type's clause sees it, and as the `dyn`'s does.
    inner: Expr<'a>,
    outer: Expr<'a>,
    /// What the goal is applied to.
    given: Expr<'a>,
    /// Whether `inner` mentions the goal's `any-target`.
    needs_target: bool,
}

impl<'a> Met<'a> {
    fn method(&self, index: usize, method: Callable<'a>) -> Listed<'a> {
        Listed {
            bound: self.bound.clone(),
            of: self.hidden.of,
            is_unconditional: self.has_defaults,
            binds: match self.bound.head {
                Head::Bound { binds, .. } => binds,
                _ => 0,
            },
            part: 0,
            index: count(index),
            method,
        }
    }
}

impl<'a> Builder<'a> {
    pub(crate) fn hiding_of(&self, object: &Type<'a>) -> Option<Hiding<'a>> {
        let (mut traits, mut has_open_type, mut binds_lifetimes) = (Vec::new(), false, false);
        for bound in &object.parts {
            if let HeadRef::Bound { of, binds, .. } = bound.named {
                traits.push(of);
                has_open_type |= !open_types_of(bound).is_empty();
                binds_lifetimes |= binds > 0;
            }
        }
        Hiding::of(
            &traits,
            Listing {
                has_open_type,
                binds_lifetimes,
            },
        )
    }

    fn bounds_met(
        &mut self,
        hiding: &Hiding<'a>,
        (own, object): (&Type<'a>, &Type<'a>),
        table: &Type<'a>,
    ) -> Result<Vec<Met<'a>>, Unsupported> {
        let mut all: Vec<Met<'a>> = Vec::new();
        for &hidden in &hiding.bounds {
            let Some((bound, written)) = route_to(hidden, object, table, &all) else {
                return self.unsupported("a table that lacks one of its `dyn`'s bounds");
            };
            let (subject, is_given) = self.met_subject(hidden.subject, own, &all)?;
            let met = Met {
                hidden,
                bound,
                subject,
                is_seen: hidden.is_seen && !is_given,
                has_defaults: !matches!(hidden.route, Route::Listed(_))
                    || self.lists_unconditional(object),
                witness: self.normalized(&written),
            };
            all.push(met);
        }
        Ok(all)
    }

    /// With whether the `dyn` gives it.
    fn met_subject(
        &mut self,
        subject: Subject,
        hidden: &Type<'a>,
        earlier: &[Met<'a>],
    ) -> Result<(Type<'a>, bool), Unsupported> {
        let Some(owner) = earlier
            .iter()
            .find(|it| Some(it.hidden.witness) == subject.owner())
        else {
            return Ok((hidden.clone(), false));
        };
        match (given_type(&owner.bound, subject), subject) {
            (Some(ty), _) => Ok((ty, true)),
            (None, Subject::Associated { index, .. }) => Ok((self.open_type(owner, index), false)),
            _ => self.unsupported("a table that lacks one of its `dyn`'s bounds"),
        }
    }

    /// What the hidden type has for an associated type that the `dyn` leaves open.
    fn open_type(&mut self, met: &Met<'a>, index: u32) -> Type<'a> {
        let witness = self.fitted_witness(met);
        self.resolved_part(&witness, index)
    }

    fn fitted_witness(&mut self, met: &Met<'a>) -> Type<'a> {
        let mut arguments = vec![met.subject.clone()];
        for part in &met.bound.parts {
            if !matches!(part.head, Head::Binding(_)) {
                arguments.push(part.clone());
            }
        }
        self.fitted_at(&met.witness, &[], &arguments)
    }

    /// Those that the `dyn`'s last promises say to outlive it.
    fn living_types(&mut self, hidden: &Type<'a>, all: &[Met<'a>]) -> Vec<Type<'a>> {
        let mut types = vec![hidden.clone()];
        for met in all {
            if let Route::Listed(_) = met.hidden.route {
                for &index in &open_types_of(&met.bound) {
                    types.push(self.open_type(met, index));
                }
            }
        }
        types
    }

    /// The names of a witness's parts, as far as the last that is left open. No other is read.
    fn open_names(&mut self, met: &Met<'a>) -> Expr<'a> {
        let mut names = Vec::new();
        for &index in &open_types_of(&met.bound) {
            names.resize(index as usize, self.exprs.library("no_name"));
            let ty = self.open_type(met, index);
            names.push(self.type_name(&ty));
        }
        for &it in &met.hidden.of.awaited() {
            names.resize(it.family.index() as usize, self.exprs.library("no_name"));
            let witness = self.fitted_witness(met);
            names.push(self.future_name(&witness, it));
        }
        self.exprs.list(&names)
    }

    /// The method, in a bound that gives each open type. Those are `stand_in`, or else what they really are.
    fn with_open_types(
        &mut self,
        met: &Met<'a>,
        listed: &Listed<'a>,
        stand_in: Option<&Type<'a>>,
    ) -> Listed<'a> {
        let mut whole = met.bound.draft();
        for &index in &open_types_of(&met.bound) {
            let ty = match stand_in {
                Some(ty) => ty.clone(),
                None => self.open_type(met, index),
            };
            let binding = Outline {
                head: HeadRef::Plain(Head::Binding(index)),
                lifetimes: Vec::new(),
                levels: Vec::new(),
            };
            whole.parts.push(self.formed(binding, vec![ty]));
        }
        let mut completed = met.method(listed.index as usize, listed.method);
        completed.bound = self.instance(whole);
        completed
    }

    /// Gives the `Coercion` its last goals, and proves its `Hides`.
    pub(super) fn with_promises(
        &mut self,
        (coercion, tag): (Expr<'a>, Option<Tag<'a>>),
        (hidden, object): (&Type<'a>, &Type<'a>),
        table: &Type<'a>,
    ) -> Result<(Expr<'a>, Expr<'a>), Unsupported> {
        let x = self.exprs;
        let (tagged, returns) = match tag {
            Some(it) => (
                x.call(
                    "with_promises",
                    &[
                        self.own_givens(),
                        x.truth(it.calls),
                        x.truth(it.drop),
                        coercion,
                    ],
                ),
                it.when_opened,
            ),
            None => (coercion, x.unit()),
        };
        let Some(hiding) = self.hiding_of(object) else {
            let parts = self.show_bundle(
                (tagged, matches!(tag, Some(it) if it.calls)),
                object,
                table,
            )?;
            return Ok((coercion, x.constantly(parts)));
        };

        let (lifetime, id) = (
            self.outer_lifetime(object)?,
            self.import(&quote::quote_id(hiding.table_trait), &[]),
        );
        let mut has_trait = x.call(
            "trait_by_impl",
            &[self.own_givens(), id, self.concrete(table), x.refl()],
        );
        let (mut others, mut parts, mut codes, mut needs) = (
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        let (mut alike, mut open_types, mut of_futures) = (Vec::new(), Vec::new(), Vec::new());

        let all = self.bounds_met(&hiding, (hidden, object), table)?;
        for met in &all {
            open_types.resize(met.hidden.witness, x.list(&[]));
            open_types.push(self.open_names(met));
            if met.hidden.witness > 0 {
                others.push(self.concrete(&met.witness));
            }
            if parts.len() < hiding.bundled {
                parts.push(self.is_bundled(table, met.hidden.witness, &met.witness));
            }

            for &promise in &promises_of(&hiding, met.hidden) {
                let (code, shown) = self.show_promise(met, promise, lifetime)?;
                codes.push(code);
                needs.push(shown);

                let Promise::Method(index, _) = promise else {
                    alike.push(x.unit());
                    continue;
                };
                alike.push(x.constantly(x.refl()));
                if let Some(future) = hiding.future_of(met.hidden.witness, index) {
                    let witness = self.fitted_witness(met);
                    of_futures.extend_from_slice(&self.future_witnesses(&witness, future.it));
                    for proof in self.show_future(&witness, future.it, lifetime)? {
                        codes.push(x.library("no_code"));
                        needs.push(proof);
                        alike.push(x.unit());
                    }
                }
                if met.hidden.witness == 0 {
                    has_trait = x.call(
                        "trait_by_method",
                        &[
                            self.own_givens(),
                            lifetime,
                            id,
                            x.number(count(index)),
                            code,
                            shown,
                        ],
                    );
                }
            }
        }

        for ty in self.living_types(hidden, &all) {
            codes.push(x.library("no_code"));
            needs.push(self.show_goal(Goal::Relaxed(
                Need::TypeLives(ty),
                Span::Throughout(lifetime),
            ))?);
            alike.push(x.unit());
        }

        parts.reverse();
        others.append(&mut of_futures);
        let hides = x.call(
            "hides_bounds",
            &[
                self.own_givens(),
                tagged,
                x.list(&open_types),
                x.list(&others),
                x.list(&codes),
                x.refl(),
                x.nested(&alike, x.unit()),
                has_trait,
                self.all_in_turn(&parts),
                self.all_in_turn(&needs),
                returns,
            ],
        );
        Ok((
            x.call("keeping", &[x.list(&open_types), x.list(&codes), coercion]),
            hides,
        ))
    }

    /// All that a `dyn` promises if it can't be opened. The logic takes a bundle's parts from the last.
    fn show_bundle(
        &mut self,
        (coercion, promises_calls): (Expr<'a>, bool),
        object: &Type<'a>,
        table: &Type<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, mut traits) = (self.exprs, Vec::new());
        for bound in &object.parts {
            if let HeadRef::Bound { of, .. } = bound.named {
                traits.push(of);
            }
        }
        let Some(bundle) = Bundle::of(&traits) else {
            return Ok(x.unit());
        };

        let (mut others, mut parts, mut needs, mut units) = (
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        for index in (1..table.parts.len()).rev() {
            let written = self.witness_in_table(table, count(index))?;
            let witness = self.normalized(written);
            others.push(self.concrete(&witness));
            parts.push(self.is_bundled(table, index, &witness));
            needs.push(self.show_goal(Goal::Need(Need::Part(witness, 0)))?);
            units.push(x.unit());
        }
        others.reverse();

        let (givens, id) = (
            self.own_givens(),
            self.import(&quote::quote_id(bundle.table_trait), &[]),
        );
        let trivial = x.nested(&units, x.unit());
        Ok(x.call(
            "hides_bounds",
            &[
                givens,
                coercion,
                x.list(&[]),
                x.list(&others),
                x.list(&[]),
                x.refl(),
                trivial,
                x.call(
                    "trait_by_impl",
                    &[givens, id, self.concrete(table), x.refl()],
                ),
                self.all_in_turn(&parts),
                self.all_in_turn(&needs),
                if promises_calls { trivial } else { x.unit() },
                trivial,
            ],
        ))
    }

    fn is_bundled(&mut self, table: &Type<'a>, index: usize, witness: &Type<'a>) -> Expr<'a> {
        let (x, whole, part) = (self.exprs, self.concrete(table), self.concrete(witness));
        x.call(
            "part_by_impl",
            &[
                self.own_givens(),
                whole,
                x.number(count(index)),
                part,
                x.refl(),
            ],
        )
    }

    /// Whether a tag's promise would say all of what its hidden type's methods may do.
    pub(crate) fn may_always_return(&self, object: &Type<'a>) -> bool {
        let Some(hiding) = &self.hiding_of(object) else {
            return false;
        };
        for bound in &hiding.bounds {
            for method in &bound.of.methods() {
                if self
                    .plan
                    .summaries()
                    .find(method.id())
                    .is_some_and(|it| it.has_limit)
                {
                    return false;
                }
            }
        }
        hiding.futures().is_empty() && self.has_only_default_members(object)
    }

    /// The checker's `AllReturn`, if each of the hidden type's methods does.
    pub(super) fn all_return(
        &mut self,
        types: (&Type<'a>, &Type<'a>),
        table: &Type<'a>,
    ) -> Result<Option<Expr<'a>>, Unsupported> {
        let (x, whole, mut each) = (self.exprs, self.normalized(table), Vec::new());
        let (Some(hiding), true) = (self.hiding_of(types.1), self.may_always_return(types.1)) else {
            return Ok(None);
        };
        let all = self.bounds_met(&hiding, types, &whole)?;
        for met in &all {
            for &promise in &promises_of(&hiding, met.hidden) {
                let Some(proof) = self.one_returns(met, promise, types.1)? else {
                    return Ok(None);
                };
                each.push(proof);
            }
        }
        for _ in &self.living_types(types.0, &all) {
            each.push(x.unit());
        }
        Ok(Some(x.nested(&each, x.unit())))
    }

    fn one_returns(
        &mut self,
        met: &Met<'a>,
        promise: Promise<'a>,
        object: &Type<'a>,
    ) -> Result<Option<Expr<'a>>, Unsupported> {
        let Promise::Method(index, method) = promise else {
            return Ok(Some(self.exprs.unit()));
        };
        let listed = met.method(
            index,
            self.callable_at(method, &met.bound.decided_levels())?,
        );
        // A written clause might read more of the call than the promise keeps. `clone`'s doesn't.
        if !self.says_nothing(&listed) && listed.of.item().lang() != Some(types::LangItem::Clone) {
            return Ok(None);
        }
        self.always_returns("returns_by", &listed, (&met.subject, object), &met.witness)
    }

    fn show_promise(
        &mut self,
        met: &Met<'a>,
        promise: Promise<'a>,
        lifetime: Expr<'a>,
    ) -> Result<(Expr<'a>, Expr<'a>), Unsupported> {
        match promise {
            Promise::Method(index, method) => self.promised_code(
                &met.method(
                    index,
                    self.callable_at(method, &met.bound.decided_levels())?,
                ),
                &met.subject,
                &met.witness,
                Span::Throughout(lifetime),
            ),
            Promise::Type(index) | Promise::Supertrait(index, _) => {
                let part = Need::Part(met.witness.clone(), count(index));
                let shown = self.show_goal(Goal::Need(part))?;
                Ok((self.exprs.library("no_code"), shown))
            }
        }
    }

    /// Those last goals. `proofs` has one for each of `methods`, which a promise can often reuse.
    pub(super) fn keeps_promises(
        &mut self,
        (hidden, object): (&Type<'a>, &Type<'a>),
        table: &Type<'a>,
        methods: &[Listed<'a>],
        proofs: &[Expr<'a>],
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, mut each) = (self.exprs, Vec::new());
        let Some(hiding) = self.hiding_of(object) else {
            return Ok(x.unit());
        };

        let all = self.bounds_met(&hiding, (hidden, object), table)?;
        for met in &all {
            for &promise in &promises_of(&hiding, met.hidden) {
                if let Promise::Method(index, method) = promise
                    && hiding.future_of(met.hidden.witness, index).is_some()
                {
                    each.push(self.keeps_nothing(self.callable_at(
                        method,
                        &met.bound.decided_levels(),
                    )?));
                    each.extend_from_slice(&[x.unit(); FUTURE_PROMISES]);
                    continue;
                }
                each.push(match promise {
                    Promise::Method(index, method) => match same_proof(
                        met,
                        method.id(),
                        methods,
                        proofs,
                    ) {
                        Some(proof) => proof,
                        None => {
                            let method = self.callable_at(method, &met.bound.decided_levels())?;
                            let listed = met.method(index, method);
                            self.keeps_promise(met, &listed)?
                        }
                    },
                    _ => x.unit(),
                });
            }
        }
        for _ in &self.living_types(hidden, &all) {
            each.push(x.unit());
        }
        Ok(x.nested(&each, x.unit()))
    }

    fn keeps_promise(
        &mut self,
        met: &Met<'a>,
        listed: &Listed<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, (_, called)) = (
            self.exprs,
            self.hidden_method(listed, &met.subject, &met.witness)?,
        );
        let forever = self.lifetimes_picked(listed, None);
        let real = self.with_open_types(met, listed, None);
        let types = self.method_types(&real, &met.subject, &forever)?;

        if self.says_nothing(listed) && !self.limits_method(listed) {
            return Ok(self.keeps_nothing(listed.method));
        }

        // A `dyn` of nothing stands for the hidden type, and a `dyn` of that for any of its other types.
        let own = Instance::object_of_nothing(x.list(&[]));
        let mut around = own.draft();
        around.parts.push(own.clone());
        let other = self.instance(around);
        let opaque = self.with_open_types(met, listed, Some(&other));
        let stand_in = if met.hidden.subject == Subject::Hidden {
            own
        } else {
            other
        };
        let (general, mut seen) = (self.method_types(&opaque, &stand_in, &forever)?, Vec::new());
        for (own, shown) in types.iter().zip(general.iter()) {
            let mentioned = if has_stand_in(shown) {
                Some(shown)
            } else {
                None
            };
            let next = self.seen_at(seen.len(), own, mentioned, met.is_seen)?;
            seen.push(next);
        }
        let shown = self.shown_by_shape(met, listed, &stand_in)?;
        self.ask_promise(listed, &called, &seen, shown)
    }

    /// The result is at position 0. `shown` is its type as the `dyn` has it, if that mentions `Self`.
    fn seen_at(
        &self,
        position: usize,
        own: &Type<'a>,
        shown: Option<&Type<'a>>,
        is_seen: bool,
    ) -> Result<Seen<'a>, Unsupported> {
        let (x, bound) = (self.exprs, self.exprs.the(&binder_name(position)));
        let model = match position.checked_sub(1) {
            Some(number) => listed_at(x, x.the("arguments"), count(number)),
            None => x.the("model"),
        };
        let Some(general) = shown else {
            return Ok(Seen {
                domain: self.value_type(own),
                inner: bound,
                outer: bound,
                given: self.decode(own, model),
                needs_target: false,
            });
        };

        let read = [x.field(x.the("outer-call"), "ends"), bound];
        let target = if has_isize(own) {
            Some(x.the("any-target"))
        } else {
            None
        };
        Ok(Seen {
            domain: x.library("HiddenModel"),
            inner: x.apply(self.goal_decoder(own, target)?, &read),
            outer: x.apply(self.decoder_seeing(general, Some(is_seen), None)?, &read),
            given: model,
            needs_target: target.is_some(),
        })
    }

    fn ask_promise(
        &mut self,
        listed: &Listed<'a>,
        called: &Called<'a>,
        seen: &[Seen<'a>],
        shown: Option<Expr<'a>>,
    ) -> Result<Expr<'a>, Unsupported> {
        let x = self.exprs;
        let [result, parameters @ ..] = seen else {
            return self.unsupported("a method with no result");
        };

        let mut outer = vec![x.the("outer-call")];
        let mut inner = vec![x.call(
            "a_call",
            &[x.field(x.the("outer-call"), "ends"), x.the("lock-limit")]
        )];
        let mut given = vec![
            x.the("own-tag"),
            x.call("a_call", &[x.ends(), x.the("outer-limit")]),
            x.the("lock-limit"),
        ];
        let mut binders = vec![
            (x.common("own-tag"), x.library("Model")),
            (x.common("outer-call"), x.library("ThisCall")),
            (x.common("lock-limit"), x.library("LockLimit")),
        ];
        if seen.iter().any(|it| it.needs_target) {
            binders.push((x.common("any-target"), x.library("Target")));
            given.push(x.field(x.the("declarations"), "target"));
        }
        for (position, parameter) in parameters.iter().enumerate() {
            binders.push((x.common(&binder_name(position + 1)), parameter.domain));
            outer.push(parameter.outer);
            inner.push(parameter.inner);
            given.push(parameter.given);
        }

        let keeps = x.arrow(
            x.apply(self.code_clause(called, "ensures", &inner), &[result.inner]),
            x.apply(
                x.apply(self.object_clause(listed, "ensures")?, &outer),
                &[result.outer],
            ),
        );
        let mut parts = vec![
            (
                x.fresh("requires"),
                self.code_clause(called, "requires", &inner),
            ),
            (
                x.fresh("ensures"),
                x.pi(x.common("returned"), result.domain, keeps),
            ),
        ];
        parts.extend(self.limit_to_keep(listed, called, &inner, &outer)?);
        let assumed = x.apply(self.object_clause(listed, "requires")?, &outer);
        let mut claim = x.arrow(assumed, x.record(Braces::Telescope, &parts));
        let mut shown = shown.map(|it| self.as_claimed(listed, called, it));
        while let Some((binder, ty)) = binders.pop() {
            claim = x.pi(binder, ty, claim);
            shown = shown.map(|it| x.lambda(binder, it));
        }

        let kept = x.apply(x.apply(x.the("keeps"), &given), &[x.the("pre")]);
        let ensured = x.apply(x.field(kept, "ensures"), &[result.given]);
        let (answer, follows) = match shown {
            Some(it) => {
                let nothing = self.for_each_operation(x.the("does"));
                (
                    it,
                    self.follows_within(x.field(kept, "requires"), ensured, nothing),
                )
            }
            None => (
                self.answer(&format!("as_hidden-{}", listed.method.item().name()), claim),
                self.follows_by(listed, kept, ensured),
            ),
        };
        let answer = x.call("as_typed", &[claim, answer]);
        Ok(x.call("with_answer", &[answer, x.function(&["keeps"], follows)]))
    }
}

/// Those of a supertrait, where the trait has the levels of this bound.
fn levels_of_part(outer: &Met<'_>, index: usize) -> Vec<Option<Level>> {
    let (mut levels, given) = (Vec::new(), outer.bound.decided_levels());
    if let Some(PartRef::Witness(bound)) = outer.hidden.of.parts().get(index) {
        levels = levels_at(bound.ty.levels(), &given);
        levels.resize(
            bound.of.item().generics().levels().len(),
            Some(Level::LOGIC),
        );
    }
    levels
}

/// A bound as the `dyn` would list it, and its witness.
fn route_to<'a>(
    hidden: HiddenBound<'a>,
    object: &Type<'a>,
    table: &Type<'a>,
    earlier: &[Met<'a>],
) -> Option<(Type<'a>, Type<'a>)> {
    match hidden.route {
        Route::Listed(position) if hidden.witness == 0 => Some((
            object.parts.get(position)?.clone(),
            table.clone(),
        )),
        Route::Listed(position) => Some((
            object.parts.get(position)?.clone(),
            table.parts.get(hidden.witness)?.clone(),
        )),
        Route::Supertrait { witness, index } => {
            let outer = earlier.iter().find(|it| it.hidden.witness == witness)?;
            Some((
                Instance::plain_bound(hidden.of, levels_of_part(outer, index)),
                Instance::part_of(&outer.witness, count(index)),
            ))
        }
    }
}

/// That of the same method in the `dyn`'s list, if the promise has the same clauses.
fn same_proof<'a>(
    met: &Met<'a>,
    id: base::ItemId,
    methods: &[Listed<'a>],
    proofs: &[Expr<'a>],
) -> Option<Expr<'a>> {
    let has_members = met.hidden.of.ghosts() != types::GhostMembers::Absent;
    if met.hidden.subject != Subject::Hidden
        || has_members && !matches!(met.hidden.route, Route::Listed(_))
    {
        return None;
    }
    proofs
        .get(methods.iter().position(|it| it.method.id() == id)?)
        .copied()
}

fn given_type<'a>(owner: &Type<'a>, subject: Subject) -> Option<Type<'a>> {
    match subject {
        Subject::Hidden => None,
        Subject::Argument { position, .. } => owner.parts.get(position).cloned(),
        Subject::Associated { index, .. } => owner
            .parts
            .iter()
            .find(|it| it.head == Head::Binding(index))?
            .parts
            .first()
            .cloned(),
    }
}

fn binder_name(position: usize) -> String {
    match position.checked_sub(1) {
        Some(number) => format!("argument-{number}"),
        None => String::from("returned"),
    }
}

fn has_stand_in(ty: &Type<'_>) -> bool {
    with_all_parts(ty)
        .iter()
        .any(|it| it.head == Head::Dyn && it.parts.is_empty())
}
