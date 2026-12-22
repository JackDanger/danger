// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Making a `dyn`'s table.
//!
//! The function may choose the `dyn`'s ghost members, as `dyn-Trait`. Its goal `as_dyn-METHOD` is that the
//! hidden type's method keeps the contract that they give.

mod futures;
mod hiding;
mod lifetimes;
pub(crate) mod object_limits;
mod stored;
mod tags;

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::{Called, Need};
use crate::callees::coercions::object_limits::has_isize;
use crate::callees::coercions::tags::Tag;
use crate::callees::objects::{Listed, Method};
use crate::callees::pointer_methods::as_closure;
use crate::callees::relaxed::{CallLifetimes, Span};
use crate::callees::showing::Goal;
use crate::certificate::tables::CalleeRow;
use crate::futures::awaits::polled;
use crate::handles::{Ty, Variable};
use crate::items::Callable;
use crate::ownership::values::{Typed, Value, listed_at};
use crate::terms::expr::{Binder, Braces, Expr, count, plus};
use crate::terms::instances::Type;
use crate::terms::refusals::Flaw;
use statements::Region;
use types::{Access, Head, HeadRef, LangItem};

/// The checker's `Coercion`, and what its rules take besides the goals.
#[derive(Clone, Copy)]
pub(crate) struct Coerced<'a> {
    pub(crate) coercion: Expr<'a>,
    pub(crate) alike: Expr<'a>,
    pub(crate) shown: Expr<'a>,
    tag: Option<Tag<'a>>,
}

impl<'a> Builder<'a> {
    /// `ty` is the table's.
    pub(crate) fn make_table(
        &mut self,
        in_table: Ty<'a>,
        ty: &Type<'a>,
        variable: Variable<'a>,
        name: &str,
    ) -> Result<Value<'a>, Unsupported> {
        let (x, mut regions) = (self.exprs, self.lifetimes_in(ty));
        self.calling.described = CallLifetimes::new(&regions);
        self.calling.described.are_alive = false;
        self.begin_callee();
        self.fix_bound_lifetimes(&[in_table]);
        let (general, table) = (
            self.at_next_positions(ty, &mut 0),
            self.plain_type(in_table),
        );
        let ((own_hidden, own_object), mut used) = (self.table(ty)?, 0);
        let parts = (
            self.at_next_positions(own_hidden, &mut used),
            self.at_next_positions(own_object, &mut used),
        );

        let (meaning, tag) = self.table_meaning(&general, &parts, &table)?;
        let carried = self.carried_claims((&parts.0, &parts.1), &table)?;
        let named = self.import(&self.generic_arg(in_table), &[]);
        let unbounded = x.call("table_info", &[named, self.scheme_in_call(&general)]);
        let info = x.call(
            "with_bounds",
            &[x.list(&self.calling.described.bounds), unbounded],
        );
        let row = CalleeRow {
            info: self.with_own_lifetimes(info, &mut regions),
            meaning,
        };
        let number = self.callee_number(row);
        self.setting_step(
            "call",
            variable,
            ty,
            &[x.number(number), x.list(&regions), x.list(&[])],
        );

        let hidden = &self.at_static(own_hidden);
        let kept = self.keeps_all((hidden, &self.at_static(own_object)), &table, &carried)?;
        let trivial = x.constantly(x.unit());
        let goals = [
            ("requires", kept),
            ("is_total", x.constantly(trivial)),
            ("allowed", self.nothing_done()),
            ("smaller", trivial),
        ];
        self.show_with_debts(name, x.value(&goals));
        let (model, made) = (self.assume("table"), self.assume("made"));

        // Only a promise or a ghost member can say anything of what a `dyn` hides.
        let entry = self.begin_entry(name);
        if tag.is_none() && self.has_only_default_members(own_object) {
            return Ok(self.add_unknown(entry, "table", ty, model));
        }

        let mut target = None;
        if has_isize(hidden) {
            let own = x.field(x.the("declarations"), "target");
            target = Some(self.add_part(entry, "target", x.library("Target"), own));
        }
        let unknown = self.add_part(entry, "tag", x.library("Model"), model);
        if let Some(tag) = tag {
            self.note_promises(entry, tag, unknown, x.lowered(made));
        }
        Ok(self.known_table(self.goal_decoder(hidden, target)?, model, unknown))
    }

    /// For each method with starred clauses: its position, its name, and that a `dyn` can carry them.
    pub(crate) fn carried_claims(
        &mut self,
        (hidden, object): (&Type<'a>, &Type<'a>),
        table: &Type<'a>,
    ) -> Result<Vec<(usize, &'a str, Expr<'a>)>, Unsupported> {
        let (x, mut claims) = (self.exprs, Vec::new());
        for (position, listed) in self.listed_methods(object)?.iter().enumerate() {
            if listed.method.summary().has_starred {
                if listed.binds != 0 || self.hiding_of(object).is_some() {
                    return self.unsupported(
                        "a coercion to a `dyn` with starred clauses that is higher-ranked or can be opened",
                    );
                }
                let (_, called) = self.hidden_method(listed, hidden, table)?;
                self.check_signature(called.function, listed.member())?;
                let generics = self.limited_generics(&called);
                let general = x.function(&["declarations", "regions"], generics);
                let claim = x.call("CanBeCarried", &[self.contract(called.function), general]);
                claims.push((position, listed.method.seen.item().name(), claim));
            }
        }
        Ok(claims)
    }

    /// The proof of the checker's `IsKept`.
    pub(crate) fn keeps_all(
        &mut self,
        (hidden, object): (&Type<'a>, &Type<'a>),
        table: &Type<'a>,
        carried: &[(usize, &'a str, Expr<'a>)],
    ) -> Result<Expr<'a>, Unsupported> {
        self.name_tags(hidden);
        if self.doubt.is_none() && self.has_invariant_about_self(object) {
            self.doubt = Some(
                "a coercion to a `dyn` whose method takes a type with an invariant about `Self`",
            );
        }
        let (methods, mut each) = (self.listed_methods(object)?, Vec::new());
        for listed in &methods {
            let (_, called) = self.hidden_method(listed, hidden, table)?;
            each.push(self.keeps_contract(listed, &called, hidden)?);
        }
        let kept = self.keeps_promises((hidden, object), table, &methods, &each)?;
        let x = self.exprs;
        for &(position, method, claim) in carried {
            let answer = self.answer(&format!("as_dyn-{method}-carried"), claim);
            let here = x.apply(
                x.call("as_typed", &[claim, answer]),
                &[x.the("declarations")],
            );
            if let Some(plain) = each.get_mut(position) {
                *plain = x.pair(*plain, here);
            }
        }
        Ok(x.nested(&each, kept))
    }

    fn has_only_default_members(&self, object: &Type<'a>) -> bool {
        let is_unconditional = self.lists_unconditional(object);
        for bound in &object.parts {
            if !self.has_default_members(bound, is_unconditional) {
                return false;
            }
        }
        true
    }

    fn known_table(&self, decoder: Expr<'a>, model: Expr<'a>, tag: Expr<'a>) -> Value<'a> {
        let x = self.exprs;

        // A table reads models at the `ends` that it is itself read at.
        let ends = vec![self.state.this_call.typed.field(x, "ends")];
        let shown = x.library("as_shown");
        let fields = [
            (String::from("tag"), Typed::fixed(tag)),
            (
                String::from("hidden"),
                Typed::apply(x, x.call("only_at", &[decoder]), &ends),
            ),
            (
                String::from("shown"),
                Typed::apply(x, x.call("only_at", &[shown]), &ends),
            ),
        ];
        Value {
            model,
            typed: Typed::record(x, &fields),
        }
    }

    /// The logic's `HasMarkers`: the hidden type is `Send` and `Sync` if the `dyn` says so.
    fn listed_markers(
        &mut self,
        hidden: &Type<'a>,
        object: &Type<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let x = self.exprs;
        let (mut sends, mut syncs) = (x.unit(), x.unit());
        for bound in &object.parts {
            if let HeadRef::Bound { of, .. } = bound.named {
                match of.item().lang() {
                    Some(LangItem::Send) => sends = self.has_marker(false, hidden)?,
                    Some(LangItem::Sync) => syncs = self.has_marker(true, hidden)?,
                    _ => {}
                }
            }
        }
        Ok(x.pair(sends, syncs))
    }

    /// Its `CalleeMeaning`. `table` is the witness, or a bundle of them.
    fn table_meaning(
        &mut self,
        ty: &Type<'a>,
        (hidden, object): &(Type<'a>, Type<'a>),
        table: &Type<'a>,
    ) -> Result<(Expr<'a>, Option<Tag<'a>>), Unsupported> {
        let (x, coerced) = (
            self.exprs,
            self.coerce((ty, true), (hidden, object), table)?,
        );
        let fits = x.pair(x.nested(&[x.refl(), x.refl()], x.refl()), coerced.alike);
        let coercion = x.function(&["regions"], self.at_bound_lifetimes(coerced.coercion));
        let (fixed, bounds) = (
            self.fixed_lifetimes(),
            x.list(&self.calling.described.bounds),
        );
        let rule = match coerced.tag {
            None => x.call(
                "table_callee",
                &[self.own_givens(), coercion, fixed, bounds],
            ),
            Some(it) => x.call(
                "promising_callee",
                &[
                    self.own_givens(),
                    x.truth(it.calls),
                    x.truth(it.drop),
                    coercion,
                    x.refl(),
                    fixed,
                    bounds,
                    x.function(&["regions", "outlive"], self.at_bound_lifetimes(it.kept)),
                ],
            ),
        };
        let meaning = x.apply(
            rule,
            &[
                x.constantly(fits),
                x.function(
                    &["regions", "outlive"],
                    self.at_bound_lifetimes(coerced.shown),
                ),
            ],
        );
        Ok((meaning, coerced.tag))
    }

    /// A table in a static has no tag that promises anything.
    pub(crate) fn coerce(
        &mut self,
        (ty, may_promise): (&Type<'a>, bool),
        (hidden, object): (&Type<'a>, &Type<'a>),
        table: &Type<'a>,
    ) -> Result<Coerced<'a>, Unsupported> {
        let x = self.exprs;
        let (span, mut codes, mut alike) = (
            Span::Throughout(self.outer_lifetime(object)?),
            Vec::new(),
            Vec::new(),
        );
        let whole = self.normalized(table);
        let mut needs = vec![self.show_goal(Goal::Need(Need::Part(whole.clone(), 0)))?];

        for listed in self.listed_methods(object)? {
            self.check_sized(&whole, listed.method)?;
            let (witness, code, goal) = self.hidden_code(&listed, hidden, table, span)?;
            let (lifetime, lasts) = self.lent_for(&listed, &witness)?;
            needs.push(self.show_goal(goal)?);
            needs.push(self.show_goal(Goal::Relaxed(lasts, span))?);
            let mut whole_code = self.as_code(&witness, code);
            if listed.method.summary().has_starred {
                let general = x.function(&["regions"], whole_code);
                whole_code = x.call("starred_code", &[general, x.the("regions")]);
            }
            codes.push(x.call("lending_for", &[lifetime, whole_code]));
            alike.push(x.constantly(x.refl()));
        }

        let shown = self.all_in_turn(&needs);
        let plain = x.call(
            "a_coercion",
            &[
                self.type_name(ty),
                self.type_name(hidden),
                self.object_term(object)?,
                self.concrete(&whole),
                x.list(&codes),
            ],
        );
        let tag = if may_promise {
            self.tag_for((hidden, object), table)?
        } else {
            None
        };
        let (coercion, hides) = self.with_promises((plain, tag), (hidden, object), &whole)?;
        let markers = self.listed_markers(hidden, object)?;
        self.check_impls_last()?;
        Ok(Coerced {
            coercion,
            alike: x.nested(&alike, x.unit()),
            shown: x.nested(&[shown, hides], markers),
            tag,
        })
    }

    /// A method's witness, its `Callable`, and the goal that it has that.
    fn hidden_code(
        &mut self,
        listed: &Listed<'a>,
        hidden: &Type<'a>,
        table: &Type<'a>,
        span: Span<'a>,
    ) -> Result<(Type<'a>, Expr<'a>, Goal<'a>), Unsupported> {
        if self.varies_in_mir(hidden) {
            return self.unsupported("a `dyn` that hides a generic associated type with a lifetime");
        }
        let (found, called) = self.hidden_method(listed, hidden, table)?;
        let witness = self.witness_for_listed(listed, hidden, &found);
        let member = self.as_listed(listed, &witness)?;
        if as_closure(&witness).is_none()
            && let Some(ranked) = self.ranked_method(listed, hidden, &witness)?
        {
            let code = self.ranked_callable(&ranked)?;
            let code = self.as_a_dyn_has_it(code, &witness, member)?;
            return Ok((witness, code, Goal::Ranked(ranked, span)));
        }

        let goal = Goal::Method(witness.clone(), member, span);
        let code = self.plain_callable(&witness, &called, listed)?;
        let code = self.as_a_dyn_has_it(code, &witness, member)?;
        Ok((witness, code, goal))
    }

    /// For a method that isn't higher-ranked.
    fn plain_callable(
        &mut self,
        witness: &Type<'a>,
        called: &Called<'a>,
        listed: &Listed<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        match self.position_of_need(&Need::Method(witness.clone(), listed.member())) {
            Some(own) => self.needed_code(own, (witness, called), listed),
            None if let Some(pointer) = &as_closure(witness) => Ok(self.pointer_code(
                pointer,
                listed.member(),
                listed.binds,
            )),
            None => self.declared_callable(called, listed.member()),
        }
    }

    /// For a method that the function itself needs, at this position.
    fn needed_code(
        &mut self,
        own: Expr<'a>,
        (witness, called): (&Type<'a>, &Called<'a>),
        listed: &Listed<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, need) = (self.exprs, Need::Method(witness.clone(), listed.member()));
        if self.is_of_opened_future(witness) {
            let (givens, lifetimes) = (self.own_givens(), self.lifetimes_given(witness));
            Ok(x.call("future_code", &[givens, own, x.list(&lifetimes)]))
        } else if self.is_restated(witness, listed.member()) {
            self.declared_callable(called, listed.member())
        } else if self.own_instance(own, &need).is_some() {
            Ok(self.own_callable(own, &need))
        } else {
            Ok(x.call("own_code", &[self.own_givens(), own]))
        }
    }

    /// The checker's `Code`.
    pub(crate) fn as_code(&self, witness: &Type<'a>, callable: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        let pick = x.function(&["picked"], x.pair(x.the("picked"), x.unit()));
        x.call("code_of", &[self.concrete(witness), callable, pick])
    }

    /// That for a method that a table promises, and a proof that the witness has it.
    fn promised_code(
        &mut self,
        listed: &Listed<'a>,
        hidden: &Type<'a>,
        table: &Type<'a>,
        span: Span<'a>,
    ) -> Result<(Expr<'a>, Expr<'a>), Unsupported> {
        let (witness, mut code, goal) = self.hidden_code(listed, hidden, table, span)?;
        let (x, mut shown) = (self.exprs, self.show_goal(goal)?);
        if let Some((lifetime, is_static)) = self.unknown_hidden_lifetime(listed, &witness)? {
            let lent = x.number(count(listed.method.declared.outlived_by_self().len()));
            shown = x.call(
                "hidden_forever",
                &[lent, lifetime, code, is_static, x.refl(), shown],
            );
            code = x.call("at_hidden", &[lent, x.list(&[]), code]);
        }

        Ok((self.as_code(&witness, code), shown))
    }

    /// A promise's hidden lifetime is `'static`. If the witness's is another, this gives it with a proof that it lasts
    /// as long, which a `T: 'static` in the function's header provides.
    fn unknown_hidden_lifetime(
        &self,
        listed: &Listed<'a>,
        witness: &Type<'a>,
    ) -> Result<Option<(Expr<'a>, Expr<'a>)>, Unsupported> {
        let x = self.exprs;
        if !statements::has_hidden_lifetime(listed.of) {
            return Ok(None);
        }

        let (parts, mut proofs) = (self.hidden_parts(witness)?, Vec::new());
        if self.are_static(&parts) {
            return Ok(None);
        }

        let (terms, bounds) = (self.terms(), self.own_bounds()?);
        for part in &parts {
            let keys = (0, self.key_of(&terms, part.region));
            proofs.push(match bounds.iter().find(|it| it.keys == keys) {
                _ if self.are_static(&[*part]) => x.library("within_static"),
                Some(bound) if matches!(part.region, Region::Slot(_)) => bound.proof,
                _ => {
                    return self.unsupported(
                        "a coercion to a `dyn` that lends from `self`, of a type not known to be `'static`; add a bound like `T: 'static`",
                    );
                }
            });
        }
        Ok(Some(self.by_parts(&parts, proofs, "within_both", &[])))
    }

    /// The witness's hidden lifetime if the method lends from `self`, and the need that it outlives the `dyn`.
    fn lent_for(
        &mut self,
        listed: &Listed<'a>,
        witness: &Type<'a>,
    ) -> Result<(Expr<'a>, Need<'a>), Unsupported> {
        if listed.method.declared.outlived_by_self().len() == 0 {
            let forever = self.exprs.list(&[]);
            return Ok((forever, Need::Lasts(forever)));
        }

        let lifetime = self.hidden_life(witness, listed.member())?;
        Ok((lifetime, Need::Lasts(lifetime)))
    }

    fn witness_in_table<'t>(
        &self,
        table: &'t Type<'a>,
        part: u32,
    ) -> Result<&'t Type<'a>, Unsupported> {
        if table.head != Head::DynTable {
            return Ok(table);
        }
        self.found(table.parts.get(part as usize), Flaw::IllTyped)
    }

    /// With its witness.
    fn hidden_method(
        &mut self,
        listed: &Listed<'a>,
        hidden: &Type<'a>,
        table: &Type<'a>,
    ) -> Result<(Type<'a>, Called<'a>), Unsupported> {
        let written = self.witness_in_table(table, listed.part)?;
        let forever = self.lifetimes_picked(listed, None);
        let (found, (arguments, _)) = (
            self.normalized(written),
            self.bound_arguments(listed, hidden, &forever),
        );
        let lifetimes = self.trait_lifetimes(listed, &forever);
        let witness = self.fitted_at(&found, &lifetimes, &arguments);

        match self.method_of(&witness, listed.member()) {
            Some(called) if self.is_in_cycle(&called) => self.unsupported(
                "a coercion to a `dyn`, by a method in the same cycle of total calls",
            ),
            Some(called) => Ok((witness, called)),
            None if as_closure(&witness).is_some() => {
                let called = self.declared_method(listed, &witness);
                Ok((witness, called))
            }
            None => self.unsupported(
                "a coercion to a `dyn`, by a method that is generic or built in",
            ),
        }
    }

    /// There is no goal if the `dyn` promises nothing, and the hidden type's method requires nothing.
    fn keeps_contract(
        &mut self,
        listed: &Listed<'a>,
        called: &Called<'a>,
        hidden: &Type<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, forever) = (self.exprs, self.lifetimes_picked(listed, None));
        if listed.of.item().lang() == Some(LangItem::Drop) {
            let dropped = x.lifted(x.unit());
            return Ok(self.follows(x.unit(), x.constantly(dropped)));
        }

        let method = self.object_method(listed, hidden, &forever)?;
        if self.says_nothing(listed) && !self.limits_method(listed) {
            let decoded = self.decoded_arguments(listed, hidden)?;
            let has_requires = listed.method.summary().has_requires
                && !self.closure_lacks(called.function, "requires");
            let required = if has_requires {
                self.unconditional_call(called, &decoded)
            } else {
                Some(x.unit())
            };
            if let Some(proof) = required {
                let required = self.at_level(listed.method, "requires", proof);
                let ensured = self.at_level(listed.method, "ensures", self.empty_promise(listed));
                return Ok(self.follows(required, x.constantly(ensured)));
            }
        }
        self.ask_method(listed, &method, called, hidden)
    }

    fn has_invariant_about_self(&self, object: &Type<'a>) -> bool {
        for bound in &object.parts {
            let HeadRef::Bound { of, .. } = bound.named else {
                continue;
            };
            for method in &of.methods() {
                let mut walk = method.ty().parts();
                while let Some(part) = walk.next() {
                    if self.has_invariant(part.head()) && part.names_self() {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// What the clauses of the hidden type's method see of `arguments`.
    fn decoded_arguments(
        &mut self,
        listed: &Listed<'a>,
        hidden: &Type<'a>,
    ) -> Result<Vec<Expr<'a>>, Unsupported> {
        let x = self.exprs;
        let forever = self.lifetimes_picked(listed, None);
        let types = self.method_types(listed, hidden, &forever)?;

        // The first is the result's.
        let mut decoded = Vec::new();
        for ty in types.iter().skip(1) {
            let seen = match ty.head {
                Head::Reference(Access::Owning | Access::OwningPinned) => hidden,
                _ => ty,
            };
            let model = listed_at(x, x.the("arguments"), count(decoded.len()));
            decoded.push(self.decode(seen, model));
        }
        Ok(decoded)
    }

    /// The proof of an `ensures` that says nothing. A `dyn Future` may have started from any value.
    fn empty_promise(&self, listed: &Listed<'a>) -> Expr<'a> {
        let x = self.exprs;
        if listed.of.item().lang() != Some(LangItem::Future) {
            return x.unit();
        }
        let start = x.pair(x.ends(), x.the("arguments"));
        polled(
            x,
            x.constantly(x.constantly(x.unit())),
            x.pair(start, x.unit()),
        )
    }

    /// Asks that the hidden type's method keeps the `dyn`'s contract.
    fn ask_method(
        &mut self,
        listed: &Listed<'a>,
        method: &Method<'a>,
        called: &Called<'a>,
        hidden: &Type<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let x = self.exprs;
        let (domain, unhide, show) = match method.access {
            Access::Shared => ("RefObjectValue", "unhidden_ref", "shown_ref"),
            Access::Unique | Access::Pinned => ("MutObjectValue", "unhidden_mut", "shown_mut"),
            _ => ("ObjectValue", "unhidden", "shown_value"),
        };

        let (receiver, target) = (x.common("receiver"), x.common("any-target"));
        let any_target = if has_isize(hidden) {
            Some(x.bound(target))
        } else {
            None
        };
        let mut binders = vec![
            (x.common("outer-call"), x.library("ThisCall")),
            (x.common("lock-limit"), x.library("LockLimit")),
            (receiver, x.library(domain)),
        ];
        let mut outer = vec![x.the("outer-call"), x.bound(receiver)];
        let mut inner = vec![
            x.call(
                "a_call",
                &[x.field(x.the("outer-call"), "ends"), x.the("lock-limit")]
            ),
            x.call(
                unhide,
                &[self.goal_decoder(hidden, any_target)?, x.bound(receiver)]
            ),
        ];
        let mut decoded = vec![
            x.call("a_call", &[x.ends(), x.the("outer-limit")]),
            x.the("lock-limit"),
            x.call(
                show,
                &[
                    x.the("own-tag"),
                    x.ends(),
                    listed_at(x, x.the("arguments"), 0)
                ]
            ),
        ];
        for (position, parameter) in method.others.iter().enumerate() {
            let number = plus(count(position), 1);
            let binder = x.common(&format!("argument-{number}"));
            binders.push((binder, self.value_type(parameter)));
            outer.push(x.bound(binder));
            inner.push(x.bound(binder));
            decoded.push(self.decode(parameter, listed_at(x, x.the("arguments"), number)));
        }

        if any_target.is_some() {
            binders.push((target, x.library("Target")));
            decoded.push(x.field(x.the("declarations"), "target"));
        }

        let (needed, given) = (
            self.code_clause(called, "requires", &inner),
            self.code_clause(called, "ensures", &inner),
        );
        let promised = x.apply(self.object_clause(listed, "ensures")?, &outer);
        let keeps = x.arrow(
            x.apply(given, &[x.the("returned")]),
            x.apply(promised, &[x.the("returned")]),
        );
        let mut parts = vec![
            (x.fresh("requires"), needed),
            (
                x.fresh("ensures"),
                x.pi(x.common("returned"), self.value_type(&method.result), keeps),
            ),
        ];
        parts.extend(self.limit_to_keep(listed, called, &inner, &outer)?);
        let assumed = x.apply(self.object_clause(listed, "requires")?, &outer);
        let mut claim = x.arrow(assumed, x.record(Braces::Telescope, &parts));
        while let Some((binder, ty)) = binders.pop() {
            claim = x.pi(binder, ty, claim);
        }

        let answer = self.answer(
            &format!("as_dyn-{}", listed.method.seen.item().name()),
            claim,
        );
        let kept = x.apply(x.apply(x.the("keeps"), &decoded), &[x.the("pre")]);
        let ensured = x.apply(
            x.field(kept, "ensures"),
            &[self.decode(&method.result, x.the("model"))],
        );

        // The answer is at this call's `ends`, and the `dyn`'s calls have their own.
        let follows = self.follows_by(listed, kept, ensured);
        let answer = x.call("as_typed", &[claim, answer]);
        Ok(x.call("with_answer", &[answer, x.function(&["keeps"], follows)]))
    }

    /// Whether the `dyn` may ban something that its method could do. By default it bans nothing.
    fn limits_method(&self, listed: &Listed<'a>) -> bool {
        listed.method.summary().has_limit
            || !self.has_default_members(&listed.bound, listed.is_unconditional)
    }

    /// The goal's field `allowed`, if it has one.
    fn limit_to_keep(
        &self,
        listed: &Listed<'a>,
        called: &Called<'a>,
        inner: &[Expr<'a>],
        outer: &[Expr<'a>],
    ) -> Result<Vec<(Binder<'a>, Expr<'a>)>, Unsupported> {
        if !self.limits_method(listed) {
            return Ok(Vec::new());
        }

        let x = self.exprs;
        let sides = [
            x.apply(
                self.cite_at(called.function, "allows", &called.arguments),
                inner,
            ),
            x.apply(self.object_clause(listed, "allows")?, outer),
        ];
        Ok(vec![(x.fresh("allowed"), x.call("DoesNoMore", &sides))])
    }

    fn follows_by(&self, listed: &Listed<'a>, kept: Expr<'a>, ensured: Expr<'a>) -> Expr<'a> {
        let allowed = if self.limits_method(listed) {
            self.exprs.field(kept, "allowed")
        } else {
            self.anything_allowed()
        };
        self.follows_within(self.exprs.field(kept, "requires"), ensured, allowed)
    }

    fn follows(&self, required: Expr<'a>, ensured: Expr<'a>) -> Expr<'a> {
        self.follows_within(required, ensured, self.anything_allowed())
    }

    /// For a method that the library supplies, which does nothing.
    fn follows_plainly(&self, method: Callable<'a>) -> Expr<'a> {
        let x = self.exprs;
        let ensured = if method.declared.is_drop_test() {
            x.library("shows_nothing")
        } else {
            self.at_level(method, "ensures", x.unit())
        };
        self.follows_within(
            self.at_level(method, "requires", x.unit()),
            x.constantly(ensured),
            self.for_each_operation(x.the("does")),
        )
    }

    /// The checker's `Follows`, at any call.
    fn follows_within(&self, required: Expr<'a>, ensured: Expr<'a>, allowed: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        let follows = x.value(&[
            ("requires", required),
            ("ensures", x.function(&["model"], ensured)),
            (
                "is_total",
                x.function(&["never"], x.call("from_never", &[x.the("never")])),
            ),
            ("allowed", allowed),
        ]);
        x.function(
            &[
                "own-tag",
                "picked",
                "ends",
                "outer-limit",
                "lock-limit",
                "arguments",
                "pre",
            ],
            follows,
        )
    }

    fn code_clause(&self, called: &Called<'a>, keyword: &str, arguments: &[Expr<'a>]) -> Expr<'a> {
        let x = self.exprs;
        let clause = x.apply(
            self.cite_at(called.function, keyword, &called.arguments),
            &[x.unit()],
        );
        self.note_clause(clause, called.function, keyword);
        x.apply(clause, arguments)
    }
}
