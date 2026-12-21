// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Resolving all that another header can depend on, apart from what follows from fields.

ghost {
  from Rattle.resolve.specs.Presence use
    Advances, AreDefined, AreDefinedIf, AreMade, CanJoin, HaveItems, HaveNoOutlines, IsLocated,
    IsTurn, KeepsItems, has_outline
};
ghost { from Rattle.resolve.specs.Terms use HasItem };
ghost { from Rattle.types.specs.Closure.Closed use HasTraits };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfOk, OnOk };
ghost { from RattleLemmas.Tests use IsTrue };

use super::waiting::Waiting;
use super::{Resolver, in_cuts, keep_give_ups, of_kind, traits_where};
use crate::collect::{Declared, FileId, Kind};
use crate::error::{Outcome, at};
use crate::resolver::stages::own_type_and_trait;
use crate::{Definitions, Error, ImplError, steps};
use base::Span;
use limits::Limit;
use pool::Pool;
use syntax::ItemKind;
use types::{Item, LangItem};

impl<'s> Resolver<'s> {
    pub(super) fn resolve_outlines(&mut self, pool: &Pool, declared: &[(Kind, &Declared<'s>)])
        requires given { IsLocated self.old }
        requires traits { HasTraits self.old.definitions.items }
        ensures advances { Advances self.old self.new }
        ensures complete {
            length self.new.errors ≡ 0 → AreDefined self.new.definitions.items declared.now
        }
    {
        let mut done = functions_among(declared);
        let mut underived = of_kind(declared, Kind::Type);
        self.start_outlines(pool, declared, &mut done, &mut underived);
        self.finish_outlines(pool, declared, &mut done, &mut underived);
    }

    /// A derive copies its trait's methods, and an outline that is stuck may need a derive.
    fn start_outlines(
        &mut self,
        pool: &Pool,
        declared: &[(Kind, &Declared<'s>)],
        done: &mut Vec<bool>,
        underived: &mut Vec<&Declared<'s>>,
    )
        requires located { IsLocated self.old }
        requires traits { HasTraits self.old.definitions.items }
        requires done { AreDefinedIf self.old.definitions.items declared.now done.old }
        ensures advances { Advances self.old self.new }
        ensures done { AreDefinedIf self.new.definitions.items declared.now done.new }
    {
        self.exhaust_quietly(pool, declared, done);
        self.resolve_derivable(pool, declared);
        self.alternate(pool, declared, done, underived);
    }

    fn alternate(
        &mut self,
        pool: &Pool,
        declared: &[(Kind, &Declared<'s>)],
        done: &mut Vec<bool>,
        underived: &mut Vec<&Declared<'s>>,
    )
        requires located { IsLocated self.old }
        requires traits { HasTraits self.old.definitions.items }
        requires done { AreDefinedIf self.old.definitions.items declared.now done.old }
        ensures advances { Advances self.old self.new }
        ensures done { AreDefinedIf self.new.definitions.items declared.now done.new }
    {
        loop {
            if !self.errors.is_empty() {
                return;
            }
            if !self.try_derives(pool, underived) || !self.errors.is_empty() {
                return;
            }
            self.exhaust_quietly(pool, declared, done);
        }
    }

    fn exhaust_quietly(
        &mut self,
        pool: &Pool,
        declared: &[(Kind, &Declared<'s>)],
        done: &mut Vec<bool>,
    )
        requires located { IsLocated self.old }
        requires traits { HasTraits self.old.definitions.items }
        requires done { AreDefinedIf self.old.definitions.items declared.now done.old }
        ensures advances { Advances self.old self.new }
        ensures done { AreDefinedIf self.new.definitions.items declared.now done.new }
    {
        self.exhaust_outlines(pool, declared, done);
        self.forget_early_errors();
    }

    fn finish_outlines(
        &mut self,
        pool: &Pool,
        declared: &[(Kind, &Declared<'s>)],
        done: &mut Vec<bool>,
        underived: &mut Vec<&Declared<'s>>,
    )
        requires located { IsLocated self.old }
        requires done { AreDefinedIf self.old.definitions.items declared.now done.old }
        requires traits { HasTraits self.old.definitions.items }
        ensures advances { Advances self.old self.new }
        ensures complete {
            length self.new.errors ≡ 0 → AreDefined self.new.definitions.items declared.now
        }
    {
        if !self.errors.is_empty() {
            return self.prefer_causes();
        }
        self.definitions.allow_impls_for_copy();
        self.exhaust_outlines(pool, declared, done);
        if !self.errors.is_empty() {
            return self.prefer_causes();
        }
        self.try_derives(pool, underived);
        self.prefer_causes();
    }

    /// No derive mends a trait with too many supertraits, and later errors may follow from it.
    fn forget_early_errors(&mut self)
        ensures { KeepsItems self.old self.new }
    {
        keep_give_ups(&self.errors, &mut self.late_errors);
        self.errors.retain(|it| {
            matches!(
                it.error,
                Error::Internal | Error::Reached(Limit::ImpliedBounds)
            )
        });
    }

    fn prefer_causes(&mut self)
        ensures keeps { KeepsItems self.old self.new }
        ensures errors { length self.new.errors ≡ 0 → length self.old.errors ≡ 0 }
    {
        let mut causes = self.errors.clone();
        causes.retain(|it| it.error != Error::Unavailable);
        if !causes.is_empty() {
            self.errors = causes;
        }
    }

    fn resolve_derivable(&mut self, pool: &Pool, declared: &[(Kind, &Declared<'s>)])
        requires given { IsLocated self.old }
        requires traits { HasTraits self.old.definitions.items }
        ensures { Advances self.old self.new }
    {
        let ready = take_defined(&self.definitions, &mut traits_where(declared, true));
        self.resolve_members(pool, &ready);
    }

    /// An item whose turn comes too early fails, so this goes round until none makes progress. The
    /// errors are then those of the items that are left.
    fn exhaust_outlines(
        &mut self,
        pool: &Pool,
        declared: &[(Kind, &Declared<'s>)],
        done: &mut Vec<bool>,
    )
        requires located { IsLocated self.old }
        requires done { AreDefinedIf self.old.definitions.items declared.now done.old }
        requires traits { HasTraits self.old.definitions.items }
        ensures advances { Advances self.old self.new }
        ensures done { AreDefinedIf self.new.definitions.items declared.now done.new }
        ensures complete {
            length self.new.errors ≡ 0 → AreDefined self.new.definitions.items declared.now
        }
    {
        let (mut ignores_errors, mut waiting) = (true, Waiting::new());
        loop {
            if !self.go_round(pool, declared, done, &mut waiting, ignores_errors) {
                if !ignores_errors || !any_waits(&self.definitions, declared) {
                    return;
                }
                // Further rounds replace the stand-in errors.
                ignores_errors = false;
            }
        }
    }

    fn go_round(
        &mut self,
        pool: &Pool,
        declared: &[(Kind, &Declared<'s>)],
        done: &mut Vec<bool>,
        waiting: &mut Waiting,
        ignores_errors: bool,
    ) -> bool
        requires located { IsLocated self.old }
        requires done { AreDefinedIf self.old.definitions.items declared.now done.old }
        requires traits { HasTraits self.old.definitions.items }
        ensures advances { Advances self.old self.new }
        ensures done { AreDefinedIf self.new.definitions.items declared.now done.new }
        ensures complete {
            result ≡ false
            → length self.new.errors ≡ 0
            → AreDefined self.new.definitions.items declared.now
        }
    {
        self.forget_errors();
        let woken = waiting.take_woken(declared.len());
        if self.try_outlines(pool, declared, &woken, done, waiting, ignores_errors) {
            return true;
        }

        self.forget_errors();
        waiting.clear();
        let (named, impls) = pending(declared, done);
        if self.try_outlines(pool, declared, &named, done, waiting, ignores_errors) {
            return true;
        }
        // No impl is woken, since each waits until the others are stuck.
        self.try_outlines(pool, declared, &impls, done, &mut Waiting::new(), false)
    }

    /// Derives for the types that have an outline, and says whether there were any.
    fn try_derives(&mut self, pool: &Pool, pending: &mut Vec<&Declared<'s>>) -> bool
        requires given { IsLocated self.old }
        requires traits { HasTraits self.old.definitions.items }
        ensures { Advances self.old self.new }
    {
        let definitions = &self.definitions;
        let taken = take_defined(definitions, pending);
        let ready = taken.as_slice();
        let batches = pool.map(
            &in_cuts(pool, ready.len()),
            |cut|
                requires {
                    (cut.now.end ≤ length ready.now)
                    × HaveItems definitions.now.items ready.now
                    × HasTraits definitions.now.items
                }
                ensures { AreMade definitions.now.items result.made }
            { steps::derives(definitions, ready, *cut) },
        );
        self.add_all(pool, batches);
        !ready.is_empty()
    }

    /// Says whether any of those at these positions made progress.
    fn try_outlines(
        &mut self,
        pool: &Pool,
        declared: &[(Kind, &Declared<'s>)],
        positions: &[usize],
        done: &mut Vec<bool>,
        waiting: &mut Waiting,
        ignores_errors: bool,
    ) -> bool
        requires located { IsLocated self.old }
        requires done { AreDefinedIf self.old.definitions.items declared.now done.old }
        requires positions { All (λ it. it < length declared.now) positions.now }
        requires traits { HasTraits self.old.definitions.items }
        ensures advances { Advances self.old self.new }
        ensures done { AreDefinedIf self.new.definitions.items declared.now done.new }
        ensures stuck {
            result ≡ false
            → (done.new ≡ done.old)
              × (length self.old.errors + length positions.now ≤ length self.new.errors)
        }
    {
        let definitions = &self.definitions;
        let outlines = pool.map(
            positions,
            |position|
                requires { (position.now < length declared.now) × HasTraits definitions.now.items }
                ensures {
                    IsTurn declared.now result
                    × IfOk result.1 (CanJoin definitions.now.items)
                }
            { take_turn(definitions, declared, *position, ignores_errors) },
        );
        waiting.note(&outlines);
        self.end_turns(declared, outlines.as_slice(), done)
    }

    fn end_turns(
        &mut self,
        declared: &[(Kind, &Declared<'s>)],
        turns: &[Turn],
        done: &mut Vec<bool>,
    ) -> bool
        requires located { IsLocated self.old }
        requires done { AreDefinedIf self.old.definitions.items declared.now done.old }
        requires turns { All (IsTurn declared.now) turns.now }
        requires joins { All (λ it. IfOk it.1 (CanJoin self.old.definitions.items)) turns.now }
        ensures advances { Advances self.old self.new }
        ensures done { AreDefinedIf self.new.definitions.items declared.now done.new }
        ensures stuck {
            result ≡ false
            → (done.new ≡ done.old)
              × (length self.old.errors + length turns.now ≤ length self.new.errors)
        }
    {
        let mut has_changed = false;
        for index in 0..turns.len() {
            has_changed |= self.end_turn(declared, &turns[index], done);
        }
        has_changed
    }

    fn end_turn(
        &mut self,
        declared: &[(Kind, &Declared<'s>)],
        turn: &Turn,
        done: &mut Vec<bool>,
    ) -> bool
        requires located { IsLocated self.old }
        requires done { AreDefinedIf self.old.definitions.items declared.now done.old }
        requires turn { IsTurn declared.now turn.now }
        requires joins { IfOk turn.now.1 (CanJoin self.old.definitions.items) }
        ensures advances { Advances self.old self.new }
        ensures done { AreDefinedIf self.new.definitions.items declared.now done.new }
        ensures stuck {
            result ≡ false
            → (done.new ≡ done.old)
              × (length self.old.errors < length self.new.errors)
        }
    {
        let (position, outline) = (turn.0, &turn.1);
        let (kind, entry) = declared[position];
        match self.take_outline(kind, entry, outline) {
            Ok(is_done) => {
                done[position] = is_done;
                true
            }
            Err(error) => {
                self.report(entry.file, Err(error));
                false
            }
        }
    }

    /// Says whether that was its last turn. A trait has two.
    fn take_outline(
        &mut self,
        kind: Kind,
        entry: &Declared<'s>,
        outline: &Outcome<Item>,
    ) -> Outcome<bool>
        requires located { IsLocated self.old }
        requires id { IfOk outline.now (λ it. it.path.id ≡ entry.now.path.id) }
        requires joins { IfOk outline.now (CanJoin self.old.definitions.items) }
        ensures advances { Advances self.old self.new }
        ensures defined {
            OnOk result
              (IsTrue (has_outline kind) → HasItem self.new.definitions.items entry.now.path.id)
        }
        ensures errors { self.new.errors ≡ self.old.errors }
    {
        let item = match outline {
            Ok(item) => item,
            Err(error) => return Err(*error),
        };
        if let Kind::NegativeImpl = kind {
            check_empty(entry.item)?;
            let span = subject_span(entry.item);
            at(span, self.withhold(entry.file, span, item))?;
            return Ok(true);
        }

        let is_last = kind != Kind::Trait || self.definitions.is_local(entry.path.id());
        self.define(entry.file, item.clone(), entry.home, entry.origin)?;
        self.definitions.set_finished(entry.path.id(), is_last);
        Ok(is_last)
    }

    fn withhold(&mut self, file: FileId, span: Span, item: &Item) -> Result<(), Error>
        ensures keeps { KeepsItems self.old self.new }
        ensures errors { self.new.errors ≡ self.old.errors }
    {
        match own_type_and_trait(&self.definitions, item) {
            Some((id, trait_id, Some(LangItem::Send | LangItem::Sync | LangItem::Unpin))) => {
                self.withheld.insert((id, trait_id));
                self.negative_impls
                    .push((file, span, id, trait_id, item.clone()));
                Ok(())
            }
            _ => Err(Error::Impl(ImplError::InvalidNegativeImpl)),
        }
    }
}

/// An entry's position, and its outline.
type Turn = (usize, Outcome<Item>);

fn take_turn(
    definitions: &Definitions,
    declared: &[(Kind, &Declared<'_>)],
    position: usize,
    ignores_errors: bool,
) -> Turn
    requires given { position < length declared.now }
    requires traits { HasTraits definitions.now.items }
    ensures keeps { IsTurn declared.now result }
    ensures joins { IfOk result.1 (CanJoin definitions.now.items) }
{
    let (_kind, entry) = declared[position];
    // A waiting trait isn't tried, and gets a stand-in error.
    if ignores_errors && steps::is_waiting_trait(definitions, entry) {
        return (position, Err((entry.item.span(), Error::Unavailable)));
    }
    (position, allowed_outline(definitions, entry))
}

fn allowed_outline(definitions: &Definitions, entry: &Declared<'_>) -> Outcome<Item>
    requires { HasTraits definitions.now.items }
    ensures id { IfOk result (λ it. it.path.id ≡ entry.now.path.id) }
    ensures joins { IfOk result (CanJoin definitions.now.items) }
{
    let item = steps::outline(definitions, entry)?;
    super::check_allowed(definitions, &item, entry.item)?;
    Ok(item)
}

fn check_empty(item: syntax::Item<'_>) -> Outcome<()> {
    if let ItemKind::Impl(it) = item.kind()
        && let Some(member) = it.members().get(0)
    {
        return Err((member.span(), Error::MisplacedItem));
    }
    Ok(())
}

fn any_waits(definitions: &Definitions, declared: &[(Kind, &Declared<'_>)]) -> bool
    requires { HasTraits definitions.now.items }
{
    for &(kind, entry) in declared {
        if kind == Kind::Trait && steps::is_waiting_trait(definitions, entry) {
            return true;
        }
    }
    false
}

fn subject_span(item: syntax::Item<'_>) -> Span {
    match item.kind() {
        ItemKind::Impl(it) => it.self_type().span(),
        _ => item.span(),
    }
}

/// These need no turn.
fn functions_among(declared: &[(Kind, &Declared<'_>)]) -> Vec<bool>
    ensures length { length result ≡ length declared.now }
    ensures functions { HaveNoOutlines declared.now result }
{
    let mut done = Vec::with_capacity(declared.len());
    for index in 0..declared.len() {
        let (kind, _entry) = declared[index];
        done.push(matches!(kind, Kind::Function));
    }
    done
}

/// The positions of those that need a turn. The second list has the impls.
fn pending(declared: &[(Kind, &Declared<'_>)], done: &[bool]) -> (Vec<usize>, Vec<usize>)
    requires { length done.now ≡ length declared.now }
    ensures named { All (λ it. it < length declared.now) result.0 }
    ensures impls { All (λ it. it < length declared.now) result.1 }
    ensures none { length result.0 + length result.1 ≡ 0 → All IsTrue done.now }
{
    let (mut named, mut impls) = (Vec::new(), Vec::new());
    for position in 0..declared.len() {
        if done[position] {
            continue;
        }
        let (kind, _entry) = declared[position];
        match kind {
            Kind::Impl | Kind::NegativeImpl => impls.push(position),
            _ => named.push(position),
        }
    }
    (named, impls)
}

fn take_defined<'d, 's>(
    definitions: &Definitions,
    pending: &mut Vec<&'d Declared<'s>>,
) -> Vec<&'d Declared<'s>>
    ensures { HaveItems definitions.now.items result }
{
    let entries = std::mem::replace(pending, Vec::new());
    let mut defined = Vec::new();
    for &entry in &entries {
        if definitions.has_own(entry.path.id()) {
            defined.push(entry);
        } else {
            pending.push(entry);
        }
    }
    defined
}
