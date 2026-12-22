// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the locals that nothing needs, and those that only pass a value on.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use IsTyped, StatementIn };
ghost {
  from Rattle.mir_optimizer.specs.Locals.Census use
    AssignedAs, IsLive, JoinBelow, fate_in, is_needed
};
ghost { from Rattle.mir_optimizer.specs.Copies use measured_in };
ghost { from Rattle.mir_optimizer.specs.Propagating.Facts use Every };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Scoping use IsScoped, Lists, NamesOnly, ReadsOnly, below
};
ghost {
  from Rattle.mir_optimizer.specs.Locals.Sweeping use
    CanGo, CanReceive, Counted, CountedInside, IsAlone, IsCopiedBy, IsCounted, IsPair, MustStay,
    Narrows, result_of
};
ghost { from Rattle.mir_optimizer.specs.Terms use IsTypeBelow, KeepsItems, Learns, count_of };
ghost {
  from Rattle.mir_optimizer.types use
    passes-sweep-usages-Assigned as Assigned, passes-sweep-usages-Fate as Fate
};
ghost { from RattleLanguage.Syntax use ◌⨾◌ };
ghost { from RattleLemmas.Options use IfSome, MatchOption };
ghost { from RattleLemmas.Tests use IsFalse, IsTrue };

use super::usages::{Assigned, Fate, Usages};
use crate::passes::common::is_same_type;
use crate::reads::{add_passed, add_reads};
use crate::table::Table;
use crate::terms::Terms;
use crate::uses::{is_late, is_removable, is_removable_vector};
use crate::walk::holds_bodies;
use mir::{Body, BodyList, Local, Operand, Rvalue, Statement, Ty};
use std::mem::swap;

pub fn fates(body: Body<'_>, tys: &Table<Ty>, terms: &mut Terms<'_>) -> Table<Fate>
    requires names { IsScoped (length tys.now) (body_of body) }
    requires typed { IsTyped (count_of terms.old) (body_of body) }
    ensures learns {
        Learns terms.old terms.new λ c.
          Counted
            (record { context = c; types = tys.now; fate = fate_in result })
            (body_of body)
    }
    ensures items { KeepsItems terms.old terms.new }
    ensures count { length result ≡ length tys.now }
    ensures below { Every (JoinBelow (length result)) result }
{
    let mut census = Census {
        terms: terms.blank(),
        tys,
        usages: Usages::new(tys.len()),
        reads: Table::new(),
    };
    swap(&mut census.terms, terms);
    census.count_body(body);
    swap(&mut census.terms, terms);
    census.usages.fates()
}

#[derive(Drop)]
pub struct Census<'a, 'd> {
    terms: Terms<'a>,
    tys: &'d Table<Ty>,
    usages: Usages,
    /// Room for the locals that one statement reads.
    reads: Table<Local>,
    ghost count: { length usages.locals ≡ length tys.now },
}

impl<'a, 'd> Census<'a, 'd> {
    ghost { from Rattle.mir_optimizer.specs.Steps.Counting use Counts };

    fn count_body(&mut self, body: Body<'_>)
        requires names { IsScoped (length self.old.tys.now) (body_of body) }
        requires typed { IsTyped (count_of self.old.terms) (body_of body) }
        ensures counts { Counts self.old self.new λ w. Counted w (body_of body) }
        ensures items { KeepsItems self.old.terms self.new.terms }
        ensures types { self.new.tys.now ≡ self.old.tys.now }
    {
        let mut later = BodyList::new();
        later.push(body, ());
        while let Some((mut next, ())) = later.pop() {
            if let Some(statement) = &self.count_leaves(&mut next) {
                later.push(next, ());
                later.enter(statement, ());
            }
        }
    }

    /// Counts the reads and assignments of locals up to the first statement that holds bodies, and
    /// gives it. Its own are counted, but not those in its bodies.
    fn count_leaves<'b>(&mut self, body: &mut Body<'b>) -> Option<Statement<'b>>
        requires names { IsScoped (length self.old.tys.now) (body_of body.old) }
        requires typed { IsTyped (count_of self.old.terms) (body_of body.old) }
        ensures counts {
            Counts self.old self.new λ w.
              IfSome result (λ it. CountedInside w (statement_of it) × Counted w (body_of body.new))
              → Counted w (body_of body.old)
        }
        ensures left {
            IfSome result λ it.
              IsScoped (length self.old.tys.now) (statement_of it ⨾ body_of body.new)
              × ((count : ℕ)
                  → IsTyped count (body_of body.old)
                  → IsTyped count (statement_of it ⨾ body_of body.new))
        }
        ensures items { KeepsItems self.old.terms self.new.terms }
        ensures types { self.new.tys.now ≡ self.old.tys.now }
    {
        let mut next = body.next();
        while let Some(first) = &next {
            if holds_bodies(first) {
                self.count_alone(first);
                return next;
            }

            let after = body.next();
            if let Some(second) = &after
                && let Some((temporary, target)) = copied_by(first, second)
            {
                self.count_pair(first, second, temporary, target);
                next = body.next();
            } else {
                self.count_alone(first);
                next = after;
            }
        }
        None
    }

    /// Its result can't be joined.
    #[inline]
    fn count_alone(&mut self, statement: &Statement<'_>)
        requires names {
            NamesOnly (below (length self.old.tys.now)) (statement_of statement.now)
        }
        requires typed { StatementIn (count_of self.old.terms) (statement_of statement.now) }
        ensures counts { Counts self.old self.new λ w. IsAlone w (statement_of statement.now) }
        ensures items { KeepsItems self.old.terms self.new.terms }
        ensures types { self.new.tys.now ≡ self.old.tys.now }
    {
        self.count_reads(statement);
        if let Some(result) = result_of(statement) {
            self.usages.assign(result, Assigned::Otherwise);
        }
    }

    /// The copy isn't also joined with the statement after it.
    fn count_pair(
        &mut self,
        first: &Statement<'_>,
        second: &Statement<'_>,
        temporary: Local,
        target: Local,
    )
        requires first { NamesOnly (below (length self.old.tys.now)) (statement_of first.now) }
        requires second { NamesOnly (below (length self.old.tys.now)) (statement_of second.now) }
        requires typed { StatementIn (count_of self.old.terms) (statement_of first.now) }
        requires copied {
            IsCopiedBy (statement_of first.now) (statement_of second.now) temporary target
        }
        ensures counts {
            Counts self.old self.new
              λ w. IsPair w (statement_of first.now) (statement_of second.now)
        }
        ensures items { KeepsItems self.old.terms self.new.terms }
        ensures types { self.new.tys.now ≡ self.old.tys.now }
    {
        self.count_reads(first);
        self.usages.need_for(target, temporary, true);
        let how = assigned_before(first, target, self.tys);
        self.usages.assign(temporary, how);
        self.usages.assign(target, Assigned::Otherwise);
    }

    #[inline]
    fn count_reads(&mut self, statement: &Statement<'_>)
        requires names {
            NamesOnly (below (length self.old.tys.now)) (statement_of statement.now)
        }
        requires typed { StatementIn (count_of self.old.terms) (statement_of statement.now) }
        ensures counts { Counts self.old self.new λ w. IsCounted w (statement_of statement.now) }
        ensures items { KeepsItems self.old.terms self.new.terms }
        ensures types { self.new.tys.now ≡ self.old.tys.now }
    {
        list_reads(statement, &mut self.reads);
        let Some((target, ty)) = removable(statement) else {
            return need_all(&mut self.reads, &mut self.usages);
        };
        // It aborts if the type has no layout, so then it has to stay.
        let has_layout = self.terms.has_layout(ty);
        need_unless(has_layout, target, &mut self.usages);
        need_all_for(target, &mut self.reads, &mut self.usages);
    }
}

fn list_reads(statement: &Statement<'_>, reads: &mut Table<Local>)
    ensures each {
        (count : ℕ)
        → NamesOnly (below count) (statement_of statement.now)
        → Lists (below count) reads.new
    }
    ensures all {
        (fate : ℕ → Fate)
        → Lists (IsLive fate) reads.new
        → ReadsOnly (IsLive fate) (statement_of statement.now)
    }
{
    reads.truncate(0);
    add_reads(statement, reads);
    add_passed(statement, reads);
}

fn need_all(reads: &mut Table<Local>, usages: &mut Usages)
    requires { Lists (below (length usages.old.locals)) reads.old }
    ensures narrows { Narrows usages.old usages.new λ fate. Lists (IsLive fate) reads.old }
    ensures count { length usages.new.locals ≡ length usages.old.locals }
{
    while let Some(local) = reads.pop() {
        usages.need(local, false);
    }
}

#[inline]
fn need_unless(can_go: bool, local: Local, usages: &mut Usages)
    requires { local < length usages.old.locals }
    ensures narrows { Narrows usages.old usages.new λ fate. IsFalse can_go → IsLive fate local }
    ensures count { length usages.new.locals ≡ length usages.old.locals }
{
    if !can_go {
        usages.need(local, false);
    }
}

fn need_all_for(target: Local, reads: &mut Table<Local>, usages: &mut Usages)
    requires target { target < length usages.old.locals }
    requires reads { Lists (below (length usages.old.locals)) reads.old }
    ensures narrows {
        Narrows usages.old usages.new
          λ fate. is_needed (fate target) ≡ true → Lists (IsLive fate) reads.old
    }
    ensures count { length usages.new.locals ≡ length usages.old.locals }
{
    while let Some(local) = reads.pop() {
        usages.need_for(target, local, false);
    }
}

#[inline]
fn result_of(statement: &Statement<'_>) -> Option<Local>
    ensures { result ≡ result_of (statement_of statement.now) }
{
    match statement {
        Statement::Assign(result, _)
        | Statement::Vector(result, _)
        | Statement::Call(result, _, _) => Some(*result),
        _ => None,
    }
}

/// The result of the first, and where the second copies it to. A statement that builds a table
/// isn't joined.
#[inline]
fn copied_by(first: &Statement<'_>, second: &Statement<'_>) -> Option<(Local, Local)>
    ensures {
        IfSome result λ it. IsCopiedBy (statement_of first.now) (statement_of second.now) it.0 it.1
    }
{
    let Statement::Assign(target, Rvalue::Operand(Operand::Copy(source))) = second else {
        return None;
    };
    let temporary = result_of(first)?;
    if temporary == *source && !is_late(first) {
        Some((temporary, *target))
    } else {
        None
    }
}

/// How the statement assigns its result, which is then copied to `target`.
fn assigned_before(statement: &Statement<'_>, target: Local, tys: &Table<Ty>) -> Assigned
    requires names { NamesOnly (below (length tys.now)) (statement_of statement.now) }
    requires target { target < length tys.now }
    ensures copy { (copy : ℕ) → result ≡ Assigned.ThenCopied copy → copy ≡ target }
    ensures joins {
        (it : Fate) (other : ℕ)
        → AssignedAs result it
        → it ≡ Fate.Joined other
        → (other ≡ target) × CanReceive tys.now (statement_of statement.now) other
    }
{
    if can_receive(statement, target, tys) {
        Assigned::ThenCopied(target)
    } else {
        Assigned::Otherwise
    }
}

/// A call states its result's type, so that can't become the other kind of pointer. A vector
/// statement reads it.
fn can_receive(statement: &Statement<'_>, other: Local, tys: &Table<Ty>) -> bool
    requires names { NamesOnly (below (length tys.now)) (statement_of statement.now) }
    requires other { other < length tys.now }
    ensures { IsTrue result → CanReceive tys.now (statement_of statement.now) other }
{
    match statement {
        Statement::Call(result, _, _) | Statement::Vector(result, _) => {
            is_same_type(tys.item(*result), tys.item(other))
        }
        _ => true,
    }
}

/// The target of an assignment that can be dropped if this type has a layout.
#[inline]
fn removable(statement: &Statement<'_>) -> Option<(Local, Ty)>
    ensures can_go {
        MatchOption result
          (MustStay (statement_of statement.now))
          λ it. CanGo (statement_of statement.now) it.0 it.1
    }
    ensures names {
        IfSome result
          λ it. (count : ℕ) → NamesOnly (below count) (statement_of statement.now) → it.0 < count
    }
    ensures typed {
        IfSome result λ it.
          (count : ℕ) → StatementIn count (statement_of statement.now) → IsTypeBelow count it.1
    }
{
    match statement {
        Statement::Assign(target, rvalue) if is_removable(rvalue) => {
            Some((*target, measured(rvalue)))
        }
        Statement::Vector(target, operation) if is_removable_vector(operation) => {
            Some((*target, Ty::Unit))
        }
        _ => None,
    }
}

fn measured(rvalue: &Rvalue<'_>) -> Ty
    ensures { result ≡ measured_in rvalue.now }
{
    match rvalue {
        Rvalue::Load(place) => place.ty,
        Rvalue::AddressOf(place) => place.ty,
        Rvalue::VariantAt(place) => place.ty,
        Rvalue::SizeOf(ty) => *ty,
        Rvalue::AlignOf(ty) => *ty,
        _ => Ty::Unit,
    }
}
