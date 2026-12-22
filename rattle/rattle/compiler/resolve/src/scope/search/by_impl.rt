// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finding the impl that meets a bound in a header. `None` means that no impl does.

ghost { from Rattle.resolve.specs.Scopes use IsReady, items_of };
ghost { from Rattle.resolve.specs.Steps.Search use KeepsTypes };
ghost { from Rattle.resolve.specs.Terms use Adds, HasImpl, HasTrait, IsBound, IsFact, IsOneOf };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk };

use crate::Error;
use crate::definitions::index::ANY_TYPE;
use crate::scope::capture::{
    Captured, bindings_of, capture_each, capture_from_bindings, capture_levels, captured_by,
};
use crate::scope::level::either;
use crate::scope::search::by_rule::is_call;
use crate::scope::search::{Frame, Next, Task, Wanted, met_by};
use crate::scope::witness::is_same_bound;
use crate::scope::{Fact, Scope};
use crate::terms::{arguments_outside, may_be_at_levels_of, subject_outside};
use base::{ItemId, SmallVec};
use stack::Step;
use traits::{ByHead, rule_for_head};
use types::proved::Inference;
use types::{Head, Item, ItemKind, LangItem, Origin, Parameter, Sort, Ty};

/// The impls to try: those for the subject's head, and then those for any type.
#[derive(Drop)]
pub(crate) struct Candidates {
    wanted: Wanted,
    impls: SmallVec<ItemId>,
    next: usize,
    are_for_any_type: bool,
}

/// An unfinished built-in witness. Each of the subject's first `count` children needs one of `needed`.
#[derive(Drop)]
pub(crate) struct Contents {
    wanted: Wanted,
    subject: Ty,
    needed: ItemId,
    next: usize,
    count: usize,
    /// The subject, and then the witnesses found so far.
    parts: SmallVec<Ty>,
}

/// An unfinished witness of a marker. `left` has the traits that the subject's arguments still need.
#[derive(Drop)]
pub(crate) struct Conditions<'a> {
    wanted: Wanted,
    left: &'a [(u32, ItemId)],
    /// The subject, and then the witnesses found so far.
    parts: SmallVec<Ty>,
}

/// An impl with the arguments found so far.
#[derive(Drop)]
pub(crate) struct Matching<'a> {
    item: &'a Item,
    wanted: Wanted,
    captured: Captured,
    /// The witness parameter that is being found.
    waiting: usize,
    /// The value of each binding in its bound, in the impl's table.
    patterns: SmallVec<Ty>,
}

impl Matching<'_> {
    /// The header may leave a level or a lifetime to the bound that is next, which `shown` meets.
    fn take_from(&mut self, types: &Inference, shown: Ty)
        requires { Has types.now.table shown }
        ensures { KeepsTypes self.old self.new }
    {
        let parameters = self.item.generics().parameters();
        if let Some(Parameter::Witness(condition)) = parameters.get(self.waiting) {
            let table = self.item.own_table();
            capture_levels(table, *condition, types, shown, &mut self.captured.levels);
            capture_from_bindings(table, *condition, types, shown, &mut self.captured);
        }
    }

    /// Those that nothing gave are bare.
    fn settle_levels(&mut self, types: &Inference)
        ensures { KeepsTypes self.old self.new }
    {
        let bare = vec![types.bare_level(); self.captured.levels.len()];
        self.captured.levels = either(&self.captured.levels, &bare).as_slice().to_vec();
    }
}

impl<'a> Scope<'a> {
    ghost {
      from Rattle.resolve.specs.Steps.Search use
        AreCandidates, AreConditions, AreContents, IsMatching, IsNext, IsTask
    };

    pub(crate) fn find_impl(&self, types: &Inference, wanted: Wanted) -> Result<Next<'a>, Error>
        requires ready { IsReady self.now types.now }
        requires bound { IsBound (items_of self.now) types.now.table wanted.bound }
        ensures { IfOk result (IsNext (items_of self.now) types.now.table) }
    {
        match self.import_for(types, wanted.bound.ty)? {
            Some(imported) => Ok(Step::Tail(Task::Match(imported, wanted))),
            None => Ok(Step::Tail(Task::Default(wanted))),
        }
    }

    pub(crate) fn find_default(&self, types: &mut Inference, wanted: Wanted) -> Option<Next<'a>>
        requires ready { IsReady self.now types.old }
        requires bound { IsBound (items_of self.now) types.old.table wanted.bound }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (IsNext (items_of self.now) types.new.table) }
    {
        let bound = wanted.bound;
        let (subject, trait_id) = (types.child(bound.ty, 0), bound.trait_id);
        if self.has_marker_outright(types, bound) {
            let outside = subject_outside(types, bound.ty);
            let witness = types.make(Head::BuiltIn(trait_id), &[], &[outside]);
            return Some(met_by(Fact::new(bound, witness)));
        }

        match types.head(subject) {
            Head::Named(_) => Some(Step::Call(Task::Marker(wanted), Frame::Marker(wanted))),
            _ => self.after_marker(types, wanted, None),
        }
    }

    pub(crate) fn after_marker(
        &self,
        types: &mut Inference,
        wanted: Wanted,
        found: Option<Fact>,
    ) -> Option<Next<'a>>
        requires ready { IsReady self.now types.old }
        requires bound { IsBound (items_of self.now) types.old.table wanted.bound }
        requires found { IfSome found (IsFact (items_of self.now) types.old.table) }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (IsNext (items_of self.now) types.new.table) }
    {
        if let Some(fact) = found {
            return Some(met_by(fact));
        }
        let (own_head, trait_id) = (
            types.head(types.child(wanted.bound.ty, 0)),
            wanted.trait_id(),
        );
        let lang = self.items().present(trait_id).lang();
        if let Some(known) = lang
            && let Some(rule) = rule_for_head(known, own_head)
        {
            return self.find_built_in(types, rule, wanted);
        }
        if is_call(lang) && matches!(own_head, Head::Function { .. }) {
            return Some(met_by(self.call_of_pointer(types, wanted.bound)?));
        }

        let candidates = Candidates {
            wanted,
            impls: self.definitions.impls(Some(trait_id), own_head),
            next: 0,
            are_for_any_type: false,
        };
        self.next_candidate(types, candidates)
    }

    pub(crate) fn after_candidate(
        &self,
        types: &Inference,
        others: Candidates,
        found: Option<Fact>,
    ) -> Option<Next<'a>>
        requires others { AreCandidates (items_of self.now) types.now.table others }
        requires found { IfSome found (IsFact (items_of self.now) types.now.table) }
        ensures { IfSome result (IsNext (items_of self.now) types.now.table) }
    {
        match found {
            Some(fact) => Some(met_by(fact)),
            None => self.next_candidate(types, others),
        }
    }

    fn next_candidate(&self, types: &Inference, mut candidates: Candidates) -> Option<Next<'a>>
        requires { AreCandidates (items_of self.now) types.now.table candidates }
        ensures { IfSome result (IsNext (items_of self.now) types.now.table) }
    {
        let task = self.choose_candidate(types, &mut candidates)?;
        Some(Step::Call(task, Frame::Candidate(candidates)))
    }

    fn choose_candidate(&self, types: &Inference, candidates: &mut Candidates) -> Option<Task<'a>>
        requires { AreCandidates (items_of self.now) types.now.table candidates.old }
        ensures keeps { AreCandidates (items_of self.now) types.now.table candidates.new }
        ensures has { IfSome result (IsTask (items_of self.now) types.now.table) }
    {
        let own_head = types.head(types.child(candidates.wanted.bound.ty, 0));
        loop {
            let id = self.take_candidate(types, candidates)?;
            let item = self.items().present(id);
            let is_for_copy = matches!(
                item.lang(),
                Some(LangItem::CloneForCopy | LangItem::DropForCopy)
            );
            if is_for_copy && !self.definitions.may_use_impl_for_copy(own_head) {
                continue;
            }
            if !self.comes_late(id, candidates.wanted.trait_id()) {
                return Some(Task::Match(item, candidates.wanted));
            }
        }
    }

    fn take_candidate(&self, types: &Inference, candidates: &mut Candidates) -> Option<ItemId>
        requires { AreCandidates (items_of self.now) types.now.table candidates.old }
        ensures keeps { AreCandidates (items_of self.now) types.now.table candidates.new }
        ensures is_impl { IfSome result (HasImpl (items_of self.now)) }
    {
        if candidates.next >= candidates.impls.len() && !candidates.are_for_any_type {
            let trait_id = candidates.wanted.bound.trait_id;
            candidates.impls = self.definitions.impls(Some(trait_id), ANY_TYPE);
            candidates.next = 0;
            candidates.are_for_any_type = true;
        }
        let impls = candidates.impls.as_slice();
        if candidates.next >= impls.len() {
            return None;
        }
        let id = impls[candidates.next];
        candidates.next += 1;
        Some(id)
    }

    /// The crate's own inferred impls follow its fields. Only an update in place could see one early.
    fn comes_late(&self, impl_id: ItemId, trait_id: ItemId) -> bool
        requires is_trait { HasTrait (items_of self.now) trait_id }
        requires is_impl { HasImpl (items_of self.now) impl_id }
    {
        self.definitions.hides_markers()
            && self.definitions.is_local(impl_id)
            && !crate::steps::is_derivable(self.items().present(trait_id).lang())
            && self.items().present_impl(impl_id).origin() != Origin::Written
            && self.items().present(impl_id).self_head() != Some(Head::Dyn)
    }

    fn find_built_in(&self, types: &mut Inference, rule: ByHead, wanted: Wanted) -> Option<Next<'a>>
        requires ready { IsReady self.now types.old }
        requires bound { IsBound (items_of self.now) types.old.table wanted.bound }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (IsNext (items_of self.now) types.new.table) }
    {
        let subject = *types.children(wanted.bound.ty).first()?;
        let count = match (rule, types.head(subject)) {
            (ByHead::Always, _) => 0,
            (_, Head::Tuple) => types.children(subject).len(),
            _ => 1,
        };
        let needed = match rule {
            ByHead::SyncContents => self.items().lang(LangItem::Sync)?,
            _ => wanted.trait_id(),
        };

        let parts = SmallVec::from_slice(&[subject_outside(types, wanted.bound.ty)]);
        self.next_content(
            types,
            Contents {
                wanted,
                subject,
                needed,
                next: 0,
                count,
                parts,
            },
        )
    }

    pub(crate) fn after_content(
        &self,
        types: &mut Inference,
        mut contents: Contents,
        found: Option<Fact>,
    ) -> Option<Next<'a>>
        requires ready { IsReady self.now types.old }
        requires contents { AreContents (items_of self.now) types.old.table contents }
        requires found { IfSome found (IsFact (items_of self.now) types.old.table) }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (IsNext (items_of self.now) types.new.table) }
    {
        contents.parts.push(found?.witness);
        self.next_content(types, contents)
    }

    fn next_content(&self, types: &mut Inference, mut contents: Contents) -> Option<Next<'a>>
        requires ready { IsReady self.now types.old }
        requires contents { AreContents (items_of self.now) types.old.table contents }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (IsNext (items_of self.now) types.new.table) }
    {
        let &wanted = &contents.wanted;
        let bound = wanted.bound;
        if contents.next >= contents.count {
            let head = Head::BuiltIn(bound.trait_id);
            let witness = types.make(head, &[], contents.parts.as_slice());
            return Some(met_by(Fact::new(bound, witness)));
        }

        let content = *types.children(contents.subject).get(contents.next)?;
        contents.next += 1;
        if !self.items().has(contents.needed, Sort::Trait) {
            return None;
        }
        let plain = self.plain_bound(types, content, contents.needed).ok()?;
        let bound = plain.at_levels_of(types, bound.ty);
        Some(Step::Call(
            Task::Any(wanted.needing(types, bound)),
            Frame::Content(contents),
        ))
    }

    /// By the rule that a type's fields gave it.
    pub(crate) fn find_marker(&self, types: &mut Inference, wanted: Wanted) -> Option<Next<'a>>
        requires ready { IsReady self.now types.old }
        requires bound { IsBound (items_of self.now) types.old.table wanted.bound }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (IsNext (items_of self.now) types.new.table) }
    {
        let subject = types.child(wanted.bound.ty, 0);
        let Head::Named(id) = types.head(subject) else {
            return None;
        };
        if self.definitions.hides_markers() && self.definitions.is_local(id) {
            return None;
        }

        // While one file resolves again, another's alias may name a type of its that isn't back yet.
        let ItemKind::Type(definition) = self.items().find(id)?.kind() else {
            return None;
        };
        let rule = Conditions {
            wanted,
            left: definition.marker_conditions(wanted.bound.trait_id)?,
            parts: SmallVec::from_slice(&[subject_outside(types, wanted.bound.ty)]),
        };
        self.next_condition(types, rule)
    }

    pub(crate) fn after_condition(
        &self,
        types: &mut Inference,
        mut rule: Conditions<'a>,
        found: Option<Fact>,
    ) -> Option<Next<'a>>
        requires ready { IsReady self.now types.old }
        requires rule { AreConditions (items_of self.now) types.old.table rule }
        requires found { IfSome found (IsFact (items_of self.now) types.old.table) }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (IsNext (items_of self.now) types.new.table) }
    {
        rule.parts.push(found?.witness);
        self.next_condition(types, rule)
    }

    fn next_condition(&self, types: &mut Inference, mut rule: Conditions<'a>) -> Option<Next<'a>>
        requires ready { IsReady self.now types.old }
        requires rule { AreConditions (items_of self.now) types.old.table rule }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (IsNext (items_of self.now) types.new.table) }
    {
        let &wanted = &rule.wanted;
        let bound = wanted.bound;
        let Some((&(index, needed), later)) = rule.left.split_first() else {
            let witness = types.make(Head::BuiltIn(bound.trait_id), &[], rule.parts.as_slice());
            return Some(met_by(Fact::new(bound, witness)));
        };
        rule.left = later;

        let argument = types.child(types.child(bound.ty, 0), index as usize);
        let bound = self.plain_bound(types, argument, needed).ok()?;
        Some(Step::Call(
            Task::Any(wanted.needing(types, bound)),
            Frame::Condition(rule),
        ))
    }

    pub(crate) fn match_impl(
        &self,
        types: &mut Inference,
        item: &'a Item,
        wanted: Wanted,
    ) -> Option<Next<'a>>
        requires ready { IsReady self.now types.old }
        requires item { IsOneOf (items_of self.now) item.now }
        requires bound { IsBound (items_of self.now) types.old.table wanted.bound }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (IsNext (items_of self.now) types.new.table) }
    {
        let outside = arguments_outside(types, wanted.bound.ty);
        let captured = captured_by(item, types, outside)?;
        self.next_argument(
            types,
            Matching {
                item,
                wanted,
                captured,
                waiting: 0,
                patterns: SmallVec::new(),
            },
        )
    }

    pub(crate) fn after_argument(
        &self,
        types: &mut Inference,
        mut matching: Matching<'a>,
        found: Option<Fact>,
    ) -> Option<Next<'a>>
        requires ready { IsReady self.now types.old }
        requires matching { IsMatching (items_of self.now) types.old.table matching }
        requires found { IfSome found (IsFact (items_of self.now) types.old.table) }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (IsNext (items_of self.now) types.new.table) }
    {
        let fact = found?;
        matching.take_from(types, fact.bound);
        matching.captured.set(matching.waiting, fact.witness);

        let (patterns, values) = bindings_of(matching.item, matching.waiting, types, fact);
        if values.is_empty() {
            return self.next_argument(types, matching);
        }

        // The values are reduced together, as if they were a bound's arguments.
        matching.patterns = patterns;
        // Reducing reads only the children. This head is a binder too, and takes any number of them.
        let head = Head::Function {
            binds: 0,
            is_unsafe: false,
        };
        let all = fact.shown().like(types.make(head, &[], values.as_slice()));
        Some(Step::Call(self.reducing(all), Frame::Values(Box::new(matching))))
    }

    /// A binding such as `Item = T` gives the impl's `T`.
    pub(crate) fn after_values(
        &self,
        types: &mut Inference,
        mut matching: Matching<'a>,
        found: Option<Fact>,
    ) -> Option<Next<'a>>
        requires ready { IsReady self.now types.old }
        requires matching { IsMatching (items_of self.now) types.old.table matching }
        requires found { IfSome found (IsFact (items_of self.now) types.old.table) }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (IsNext (items_of self.now) types.new.table) }
    {
        let values = SmallVec::from_slice(types.children(found?.bound));
        capture_each(
            matching.item.own_table(),
            matching.patterns.as_slice(),
            types,
            values.as_slice(),
            &mut matching.captured,
        );
        self.next_argument(types, matching)
    }

    /// A condition waits until its arguments are known.
    fn next_argument(&self, types: &mut Inference, mut matching: Matching<'a>) -> Option<Next<'a>>
        requires ready { IsReady self.now types.old }
        requires matching { IsMatching (items_of self.now) types.old.table matching }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (IsNext (items_of self.now) types.new.table) }
    {
        let item = matching.item;
        let Some(index) = matching.captured.next_condition(item) else {
            matching.settle_levels(types);
            return Some(met_by(self.matched(types, &matching)?));
        };

        let condition = self.items().parameter_bound(item, index)?;
        let arguments = matching.captured.arguments(item, types);
        let bound = arguments.apply_bound(types, item.own_table(), condition);
        matching.waiting = index;
        let needed = Task::Any(matching.wanted.needing(types, bound));
        Some(Step::Call(needed, Frame::Argument(Box::new(matching))))
    }

    fn matched(&self, types: &mut Inference, matching: &Matching<'a>) -> Option<Fact>
        requires { IsMatching (items_of self.now) types.old.table matching.now }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (IsFact (items_of self.now) types.new.table) }
    {
        if !matching.captured.is_complete(matching.item) {
            return None;
        }
        let (item, bound) = (matching.item, matching.wanted.bound);
        let arguments = matching.captured.arguments(item, types);
        if !self.allows_levels(types, item.generics(), arguments.levels.as_slice()) {
            return None;
        }

        // A parameter that occurs twice has to match the same type twice.
        let declared = self.items().header_bound(item)?;
        let shown = if matching.wanted.uses_bindings(types) {
            arguments.apply_bound(types, item.table(), declared)
        } else {
            self.bound_on_trait(types, &arguments, item, declared)
        };
        if !is_same_bound(types, shown, bound) || !may_be_at_levels_of(types, shown.ty, bound.ty) {
            return None;
        }
        // The solver has a rule in place of this impl, and a type has to get one witness from both.
        let head = match item.lang() {
            Some(LangItem::DropForCopy) => Head::BuiltIn(bound.trait_id),
            _ => Head::Impl(item.id()),
        };
        Some(Fact::new(shown, arguments.make(types, head)))
    }
}
