// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Joins. Later goals get a new value for each place that differs, and a sum that says which way ran.

use crate::Unsupported;
use crate::builder::{Builder, State};
use crate::certificate::cuts::{AfterCut, Label};
use crate::certificate::known::{Entry, NamedRecord, Part, Record, is_parameter};
use crate::flow::broken::field_on;
use crate::flow::control::Fork;
use crate::flow::flags::flag_in;
use crate::flow::ways::Form;
use crate::futures::turns::has_suspended;
use crate::handles::{Place, Step, Variable};
use crate::ownership::values::{KnownVariant, Typed};
use crate::resources::held::{JoinedLock, debt_on};
use crate::resources::io::events_on;
use crate::resources::own_account::account_on;
use crate::terms::expr::{Binder, Braces, Expr, count, plus};
use crate::walks::Pending;
use std::sync::Arc;
use types::{Head, ProofView};

/// Something that the ways into a join or a loop may differ in.
#[derive(Clone, Drop)]
pub(crate) enum Varying<'a> {
    Value(Place<'a>),
    /// Of a `&mut [T]`.
    Elements(Place<'a>),
    /// Of a struct whose value hides it.
    Field(Place<'a>, u32),
    Events,
    Flag(Place<'a>),
    /// Whether the innermost loop's turn has.
    Suspended,
    /// By the lock's position among those that are held.
    Debt(usize),
    Account,
}

/// How the ways into a join differ.
#[derive(Default, Drop)]
struct Differences<'a> {
    /// The smallest places that account for it.
    changed: Vec<Place<'a>>,
    /// The structs with a model that were compared field by field.
    open: Vec<Place<'a>>,
}

impl<'a> Builder<'a> {
    pub(crate) fn join(&mut self, mut fork: Fork<'a>, name: &str) -> Result<(), Unsupported> {
        self.leave_refuted(&mut fork.ends);
        self.open_for_join(&mut fork.ends)?;
        self.make_agree(&mut fork.ends)?;
        let matched = self.match_locks(&fork.start, &fork.ends);
        self.note_reordered(&matched);
        let locks = self.line_up_locks(matched, &mut fork.ends);
        let after_cut = match fork.ends.split_first() {
            Some((first, others)) => {
                self.resume(first.copy());
                self.forget_inner_variables();
                match others.last() {
                    Some(last) => self.join_ways(&fork, last, &locks, name)?,
                    None => self.pass_label(fork.label),
                }
            }
            None => self.unreached(fork.label),
        };
        self.exprs.fill(fork.steps, after_cut.steps);
        self.exprs.fill(fork.lemma, after_cut.lemma);
        Ok(())
    }

    /// Just before its jump, each way gives up the `&mut`s that the join lacks, and takes the others' guards.
    fn make_agree(&mut self, ends: &mut Vec<State<'a>>) -> Result<(), Unsupported> {
        let (mut others, lost) = (Vec::new(), self.losing_fields(ends));
        for end in ends.iter() {
            let mut other = end.copy();
            other.broken = self.outside_all(&other.broken, &lost);
            others.push(other);
        }

        for end in ends.iter_mut() {
            std::mem::swap(&mut self.state, end);
            let jump = std::mem::replace(&mut self.state.rest.steps, self.state.before_jump);
            for it in &self.state.variables.clone() {
                let is_kept = others
                    .iter()
                    .all(|other| other.binding(it.variable).is_some());
                if !is_kept && self.is_mut(self.function.places().of(it.variable)) {
                    self.restore_inside(self.function.places().of(it.variable), None)?;
                    self.discard(it.variable);
                }
            }
            self.restore_before_cut(&lost)?;
            self.retire_for_join(&others)?;
            for other in &others {
                self.guard_like(other)?;
            }
            self.forget_lost_guards(&others);
            self.exprs.fill(self.state.rest.steps, self.exprs.at(jump));
            std::mem::swap(&mut self.state, end);
        }
        Ok(())
    }

    fn outside_all(&self, places: &[Place<'a>], wholes: &[Place<'a>]) -> Vec<Place<'a>> {
        let mut outside = Vec::new();
        for place in places {
            if !self.is_in_one_of(wholes, *place) {
                outside.push(*place);
            }
        }
        outside
    }

    pub(crate) fn is_in_one_of(&self, wholes: &[Place<'a>], place: Place<'a>) -> bool {
        for whole in wholes {
            if self.contains(*whole, place) {
                return true;
            }
        }
        false
    }

    /// The places with a broken invariant whose fields the ways don't agree on.
    fn losing_fields(&self, ends: &[State<'a>]) -> Vec<Place<'a>> {
        let mut lost = Vec::new();
        for end in ends {
            for place in &end.broken {
                for other in ends {
                    if self.differ_in_elements(*place, end, other) {
                        lost.push(*place);
                        break;
                    }
                }
                for opened in &self.opened_for(*place) {
                    if !self.all_bring_fields(ends, *place)
                        && !self.stays_open(*opened, end, ends)
                    {
                        lost.push(*place);
                    }
                }
            }
        }
        lost
    }

    /// Whether goals still have its fields after the join. `end` is one of the ways in.
    fn stays_open(&self, place: Place<'a>, end: &State<'a>, ends: &[State<'a>]) -> bool {
        let mut is_same = true;
        for other in ends {
            match (end.variant_at(place), other.variant_at(place)) {
                (Some(own), Some(theirs)) => is_same &= is_same_variant(own, theirs),
                _ => return false,
            }
        }

        let (places, mut found) = (self.function.places(), Differences::default());
        self.find_differences(places.of(places.root(place)), ends, &mut found);
        is_same || found.open.contains(&place)
    }

    fn forget_inner_variables(&mut self) {
        self.forget_inner_flags();
        for it in &self.state.variables.clone() {
            if !self.is_in_scope(it.variable) && !self.walk.past_scope.contains(&it.variable) {
                self.forget(it.variable);
            }
        }
    }

    pub(crate) fn is_in_scope(&self, variable: Variable<'a>) -> bool {
        variable.index() < self.function.parameter_count() || self.walk.in_scope.contains(&variable)
    }

    fn unreached(&mut self, label: Label) -> AfterCut<'a> {
        let x = self.exprs;
        let after_cut = self.begin_lemma(
            label,
            x.call(
                "a_cut",
                &[x.function(&["sizes", "ends", "models"], x.library("Never"))],
            ),
        );
        self.last_step("unreachable", &[]);
        self.conclude(x.the("known"));
        after_cut
    }

    /// If every way has `⊥`, as after a panic in each arm, so has the join. Gives that fact's name.
    fn keep_absurdity(&mut self, entry: Entry<'a>, ways: &[State<'a>]) -> Option<Binder<'a>> {
        if self.known_absurdity().is_some() {
            return None;
        }
        for way in ways {
            self.asked.parts.absurd_one(&way.path)?;
        }

        let (x, name) = (
            self.exprs,
            unused_name("never", &mut self.part_names(entry)),
        );
        self.add_part(entry, &name, x.library("Empty"), x.unit());
        Some(x.common(&name))
    }

    fn show_absurdity(&self, kept: Option<Binder<'a>>, facts: &mut Vec<(Binder<'a>, Expr<'a>)>) {
        if let (Some(name), Some(never)) = (kept, self.known_absurdity()) {
            facts.push((name, self.exprs.call("from_empty", &[never])));
        }
    }

    /// Where the ways part. All that they learned before that stays outside the sum.
    fn last_shared_record(&self, fork: &Fork<'a>, last: &State<'a>) -> Arc<Record<'a>> {
        let mut shared = fork.record.clone();
        for record in &last.records_after(fork.record.number) {
            if !fork.ends.iter().all(|end| end.knows(record)) {
                break;
            }
            shared = record.clone();
        }
        shared
    }

    fn join_ways(
        &mut self,
        fork: &Fork<'a>,
        last: &State<'a>,
        locks: &[JoinedLock<'a>],
        name: &str,
    ) -> Result<AfterCut<'a>, Unsupported> {
        let before = self.name_record(&self.last_shared_record(fork, last), "before");
        let (x, ends) = (self.exprs, fork.ends.as_slice());
        let found = self.widen_to_all(ends);

        let slices = self.ending_alike(&found.changed, ends);
        let has_io = self.differ_in_io(ends);
        let entry = self.begin_join_entry(&before, name, &found.changed, &slices, has_io);
        self.name_debts(entry, locks);
        self.join_accounts(entry, ends);
        self.join_suspensions(entry, ends);
        let built = self.name_lost_fields(entry, ends);
        let kept = self.keep_lengths(entry, &self.reached_slices(), ends);
        let least = self.keep_least(entry, &before.record, ends);
        let never = self.keep_absurdity(entry, ends);
        self.add_sum(entry, &before, last, ends);

        let record = self.record_now();
        let known = self.restate(&record);
        let (after_cut, joined) = (
            self.begin_lemma(fork.label, x.call("a_cut", &[known])),
            self.state.copy(),
        );

        for (position, end) in ends.iter().enumerate() {
            self.resume(end.copy());
            let mut way = self.way(Form::Value, &before, end, entry);
            if position + 1 < ends.len() {
                way = x.call("inl", &[way]);
            }
            for _ in 0..position {
                way = x.call("inr", &[way]);
            }
            let mut facts = self.show_built(&built)?;
            facts.extend_from_slice(&self.show_lengths(&kept)?);
            self.show_least(&least, &mut facts);
            self.show_absurdity(never, &mut facts);
            facts.push((x.common("branch"), way));
            let witness = self.join_witness(&before, entry, &facts);
            self.rebuild_all(&found.open);
            let arrived = self.arrival(&joined, witness);
            self.conclude(arrived);
        }
        self.resume(joined);
        self.note_new_facts(name, &found.changed)?;
        Ok(after_cut)
    }

    /// Starts the entry of a join or a loop, right after `before`, with a part for each changed place.
    /// Of `slices`, only the elements have changed.
    pub(crate) fn begin_join_entry(
        &mut self,
        before: &NamedRecord<'a>,
        name: &str,
        changed: &[Place<'a>],
        slices: &[Place<'a>],
        has_io: bool,
    ) -> Entry<'a> {
        self.state.go_back_to(&before.record);
        let (entry, mut names) = (
            self.begin_entry(name),
            vec![
                String::from("branch"),
                String::from("invariant"),
                String::from("io"),
            ],
        );
        for place in changed {
            let name = unused_name(&self.place_name(*place), &mut names);
            self.name_changed(entry, &name, *place, slices.contains(place));
        }
        if has_io {
            self.add_io_part(entry);
        }
        for (flag, value) in self.state.flags.clone() {
            if value == self.open_flag() {
                let name = unused_name(
                    &format!("{}-is_full", self.place_name(flag.place)),
                    &mut names,
                );
                let ty = self.exprs.library("Boolean");
                let part = self.add_varying(entry, &name, ty, Varying::Flag(flag.place));
                self.note_flag(flag, Typed::fixed(part));
            }
        }
        entry
    }

    fn name_changed(&mut self, entry: Entry<'a>, name: &str, place: Place<'a>, is_elements: bool) {
        let (x, ty, mut value) = (self.exprs, self.type_of(place), self.value_at(place));
        if is_elements
            && let Some(elements) = ty.borrowed()
        {
            let list = x.call("ListOf", &[self.value_type(&elements.target)]);
            let now = self.add_varying(entry, name, list, Varying::Elements(place));
            value.typed = Typed::of_mut(x, Typed::fixed(now), value.typed.field(x, "new"));
        } else {
            let now = self.add_varying(entry, name, self.value_type(&ty), Varying::Value(place));
            value.typed = Typed::fixed(now);
        }
        self.set_value(place, value);
    }

    /// What a way in has for a part of such an entry. There is nothing for a fact.
    pub(super) fn brought_by(&self, way: &State<'a>, part: &Part<'a>) -> Option<Expr<'a>> {
        Some(match part.stands_for.as_ref()? {
            Varying::Value(place) => self.value_in(way, *place).typed.term,
            Varying::Elements(place) => self
                .exprs
                .field(self.value_in(way, *place).typed.term, "old"),
            Varying::Field(place, index) => field_on(way, *place, *index)?,
            Varying::Events => events_on(way)?,
            Varying::Flag(place) => self.flag_on(way, *place).term,
            Varying::Suspended => has_suspended(way).unwrap_or(self.exprs.library("false")),
            Varying::Debt(position) => debt_on(way, *position)?,
            Varying::Account => account_on(way)?,
        })
    }

    /// A value of the record that ends with such an entry, from this way in. `facts` are its last parts.
    pub(crate) fn join_witness(
        &self,
        before: &NamedRecord<'a>,
        entry: Entry<'a>,
        facts: &[(Binder<'a>, Expr<'a>)],
    ) -> Expr<'a> {
        let (x, mut parts) = (self.exprs, Vec::new());
        for part in self.asked.parts.of(entry) {
            if let Some(value) = self.brought_by(&self.state, part) {
                parts.push((part.binder, value));
            }
        }
        for &(binder, value) in facts {
            let mut own = self.asked.parts.of(entry).iter();
            match own.find(|it| it.binder.name == binder.name) {
                Some(part) if !self.ties.keeps_all => parts.push((part.binder, value)),
                _ => parts.push((binder, value)),
            }
        }
        x.record(
            Braces::Value,
            &[
                (before.binder, self.witness(&before.record)),
                (entry.binder, x.record(Braces::Value, &parts)),
            ],
        )
    }

    /// Makes this state allow all that the ways in do, apart from the values that differ.
    fn widen_to_all(&mut self, ends: &[State<'a>]) -> Differences<'a> {
        for other in ends {
            self.widen(other);
        }
        let (places, mut found) = (self.function.places(), Differences::default());
        for binding in &self.state.variables {
            if binding.has_value {
                self.find_differences(places.of(binding.variable), ends, &mut found);
            }
        }

        for other in ends {
            self.widen_variants(other, &found.open);
        }
        self.rebuild_all(&found.open);
        found
    }

    fn widen(&mut self, other: &State<'a>) {
        self.state.widen_retested(other);
        self.widen_passed(other);
        self.widen_matched(other);
        self.state.widen_checked(other);
        self.state.widen_tags(other);
        self.state.widen_unused(other);
        for loan in &other.loans {
            self.note_loan(*loan);
        }
        for place in &other.partly_spent {
            self.note_partly_spent(*place);
        }
        for place in &other.maybe_moved {
            self.note_moved(*place);
        }
        self.widen_taken_apart(other);
        let mut flags = Vec::new();
        for (flag, own) in &self.state.flags {
            match flag_in(&other.flags, flag.place) {
                Some(theirs) if theirs.term == own.term => flags.push((*flag, *own)),
                Some(_) => flags.push((*flag, self.open_flag())),
                None => {}
            }
        }
        self.state.flags = flags;

        let mut kept = Vec::new();
        for own in &self.state.variables.clone() {
            let Some(theirs) = other.binding(own.variable) else {
                self.forget(own.variable);
                continue;
            };
            let mut binding = if own.has_value {
                own.clone()
            } else {
                theirs.clone()
            };

            // A way that has moved it doesn't retire its keys.
            if self.retired_count(&theirs.ty) > self.retired_count(&binding.ty) {
                binding.ty = theirs.ty.clone();
            }
            kept.push(binding);
        }
        self.state.variables = kept;
    }

    /// A field's variant is of no use once its enum's is lost.
    fn widen_variants(&mut self, other: &State<'a>, open: &[Place<'a>]) {
        let (mut lost, mut kept) = (Vec::new(), Vec::new());
        for own in &self.state.variants {
            if !open.contains(&own.place)
                && !matches!(other.variant_at(own.place), Some(it) if is_same_variant(own, it))
            {
                lost.push(own.place);
            }
        }
        for own in &self.state.variants {
            if !self.state.indices.is_in_one_of(&lost, own.place) {
                kept.push(own.clone());
            }
        }
        self.state.variants = kept;
    }

    fn find_differences(&self, whole: Place<'a>, ends: &[State<'a>], found: &mut Differences<'a>) {
        let mut pending = Pending::of(whole);
        while let Some(place) = pending.next() {
            match self.parts_to_compare(place, ends) {
                Some(parts) => {
                    if !parts.is_empty() && self.hides_fields(place) {
                        found.open.push(place);
                    }
                    pending.enter(parts);
                }
                None => found.changed.push(place),
            }
        }
    }

    /// There are none if the ways agree. It is `None` if the place itself counts as a difference.
    fn parts_to_compare(&self, place: Place<'a>, ends: &[State<'a>]) -> Option<Vec<Place<'a>>> {
        let (mut values, mut is_whole) = (Vec::new(), false);
        for end in ends {
            values.push(self.value_in(end, place).typed);
            is_whole |=
                !matches!(end.binding(self.function.places().root(place)), Some(it) if it.has_value);
        }
        if all_equal(&values) {
            return Some(Vec::new());
        }

        if self.is_receiver(place)
            && let Some(contents) = self.function.places().find(place, Step::Deref)
        {
            return Some(vec![contents]);
        }

        let is_closed = self.hides_fields(place) && !self.is_open_on_all(place, ends);
        if is_closed || self.differ_in_private(place, &values) {
            return None;
        }

        let (components, mut children) = (self.components(place), Vec::new());
        for (index, component) in components.iter().enumerate() {
            let mut parts = Vec::new();
            for end in ends {
                parts.push(self.component_in(end, place, count(index)));
            }
            match *component {
                Some(child) => children.push(child),
                None => is_whole |= !all_equal(&parts),
            }
        }
        if is_whole || children.is_empty() {
            return None;
        }
        Some(children)
    }

    fn component_in(&self, way: &State<'a>, place: Place<'a>, index: u32) -> Typed<'a> {
        let whole = self.value_in(way, place);
        if self.is_mut(place) || self.is_pinning(place) {
            let name = if index == 0 { "old" } else { "new" };
            return whole.typed.field(self.exprs, name);
        }
        self.part_of(way, whole, place, Step::Field(index)).typed
    }

    /// If a goal sees the value as its parts, the place that the function has for each.
    fn components(&self, place: Place<'a>) -> Vec<Option<Place<'a>>> {
        let (head, mut all) = (self.head_of(place), Vec::new());
        if self.is_mut(place) || self.is_pinning(place) {
            all = vec![self.function.places().find(place, Step::Deref), None];
        } else if head == Head::Tuple
            || self.can_stay_open(place)
            || matches!(self.definition(self.named_at(place)), Some(it) if !it.is_enum() && (it.proof_view() == ProofView::Plain || self.has_invariant(head)))
        {
            for index in 0..count(self.field_count(place, 0)) {
                all.push(self.field_place(place, 0, index));
            }
        }
        all
    }
}

fn is_same_variant<'a>(one: &KnownVariant<'a>, other: &KnownVariant<'a>) -> bool {
    let mut is_same = one.variant == other.variant;
    for (index, own) in one.fields.iter().enumerate() {
        is_same &= matches!(other.fields.get(index), Some(field) if field.term == own.term);
    }
    is_same
}

fn all_equal<'a>(values: &[Typed<'a>]) -> bool {
    match values {
        [first, others @ ..] => others.iter().all(|it| it.term == first.term),
        [] => true,
    }
}

/// A repeated name gets a count.
pub(crate) fn unused_name(name: &str, used: &mut Vec<String>) -> String {
    let (mut unique, mut repeats) = (String::from(name), 1u32);
    while used.contains(&unique) || is_parameter(&unique) {
        repeats = plus(repeats, 1);
        unique = format!("{name}-{repeats}");
    }
    used.push(unique.clone());
    unique
}
