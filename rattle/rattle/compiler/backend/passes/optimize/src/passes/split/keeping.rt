// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Leaves out the locals that some statement needs whole, where they can't be gathered first.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Meaning use function_ref_of, rvalue_of };
ghost { from Rattle.mir.types use ty-Ty as Ty };
ghost { from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use IsTyped, StatementIn };
ghost {
  from Rattle.mir_optimizer.specs.Locals.Keeping use
    AllWait, CanWait, EndsAs, Findings, IsListed, IsPassedOver, IsStored, IsSurveyed, OpenBelow,
    OpensOnly, StillPasses, StoreBelow, StoreIn, StoresOnly, kept_by, opens, waits
};
ghost { from Rattle.mir_optimizer.specs.Promote.Reading use AddsReads };
ghost { from Rattle.mir_optimizer.specs.Traversal.Scoping use IsScoped, Lists, NamesOnly, below };
ghost { from Rattle.mir_optimizer.specs.Terms use KeepsItems, Learns, count_of };
ghost { from Rattle.mir_optimizer.specs.Traversal.Walking use Everywhere };
ghost { from RattleLemmas.Tests use IsFalse };
ghost { use RattleMirOptimizer.Split };

use super::plan::Opening;
use crate::reads::{add_all, add_callee, add_mentions, add_passed, add_place, add_rvalue};
use crate::table::Table;
use crate::terms::Terms;
use crate::walk::{Visitor, visit};
use mir::{Body, FunctionRef, Local, Operand, Rvalue, Statement, Ty};
use std::mem::replace;

/// Also gives the fields that the body extracts.
pub fn keep_whole(
    body: Body<'_>,
    wanted: Table<bool>,
    terms: &mut Terms<'_>,
) -> (Table<bool>, Table<Opening>)
    requires names { IsScoped (length wanted) (body_of body) }
    requires typed { IsTyped (count_of terms.old) (body_of body) }
    ensures count { length result.0 ≡ length wanted }
    ensures opened { OpenBelow (length wanted) result.1 }
    ensures seen { Everywhere (IsSurveyed result) (body_of body) }
    ensures stores {
        Learns terms.old terms.new
          λ c. Everywhere (StoresOnly (CanWait c result.0)) (body_of body)
    }
    ensures items { KeepsItems terms.old terms.new }
{
    let mut keeper = Keeper {
        wanted,
        opened: Table::new(),
        stored: Table::new(),
        kept: Table::new(),
    };
    visit(body, &mut keeper);
    measure_places(&mut keeper.stored, &mut keeper.wanted, terms);
    (
        replace(&mut keeper.wanted, Table::new()),
        replace(&mut keeper.opened, Table::new()),
    )
}

#[derive(Drop)]
struct Keeper {
    wanted: Table<bool>,
    opened: Table<Opening>,
    /// Each local that is stored, and the type of the place.
    stored: Table<(Local, Ty)>,
    kept: Table<Local>,
}

impl Visitor for Keeper {
    ghost visits = {
        record {
          worlds = record {
            World = Findings × List (ℕ × Ty);
            Fits = λ last it.
                EndsAs it.wanted it.opened last.0
                × ((x : ℕ) (ty : _) → IsStored it.stored x ty → IsStored last.1 x ty);
          };
          Seen = λ last it. IsSurveyed last.0 it × StoresOnly (IsStored last.1) it;
        }
    };

    ghost needs = {
        record {
          IsSound = λ it.
              OpenBelow (length it.wanted) it.opened × StoreBelow (length it.wanted) it.stored;
          Allows = λ it. below (length it.wanted);
        }
    };

    ghost carries = {
        record {
          worlds = record { World = ℕ; Fits = λ count it. StoreIn count it.stored };
          Given = StatementIn;
        }
    };

    fn statement(&mut self, statement: &Statement<'_>) {
        add_opening(statement, &mut self.opened);
        add_store(statement, &mut self.stored);
        self.kept.truncate(0);
        add_kept(statement, &mut self.kept);
        add_passed(statement, &mut self.kept);
        pass_over(&mut self.kept, &mut self.wanted);
    }
}

fn add_opening(statement: &Statement<'_>, opened: &mut Table<Opening>)
    ensures keeps { (it : _) → IsListed opened.old it → IsListed opened.new it }
    ensures lists { OpensOnly (IsListed opened.new) (statement_of statement.now) }
    ensures scoped {
        (count : ℕ)
        → NamesOnly (below count) (statement_of statement.now)
        → OpenBelow count opened.old
        → OpenBelow count opened.new
    }
{
    let Statement::Assign(_, rvalue) = statement else {
        return;
    };
    let Rvalue::Extract(source, variant, index) = rvalue else {
        return;
    };
    let Operand::Copy(local) = source else {
        return;
    };
    opened.push(Opening {
        local: *local,
        variant: *variant,
        index: *index,
    });
}

fn add_store(statement: &Statement<'_>, stored: &mut Table<(Local, Ty)>)
    ensures keeps { (x : ℕ) (ty : _) → IsStored stored.old x ty → IsStored stored.new x ty }
    ensures lists { StoresOnly (IsStored stored.new) (statement_of statement.now) }
    ensures scoped {
        (count : ℕ)
        → NamesOnly (below count) (statement_of statement.now)
        → StoreBelow count stored.old
        → StoreBelow count stored.new
    }
    ensures typed {
        (count : ℕ)
        → StatementIn count (statement_of statement.now)
        → StoreIn count stored.old
        → StoreIn count stored.new
    }
{
    let Statement::Store(place, value) = statement else {
        return;
    };
    let Operand::Copy(local) = value else {
        return;
    };
    stored.push((*local, place.ty));
}

/// A store to a place with no layout aborts before it reads its value.
fn measure_places(stored: &mut Table<(Local, Ty)>, wanted: &mut Table<bool>, terms: &mut Terms<'_>)
    requires locals { StoreBelow (length wanted.old) stored.old }
    requires types { StoreIn (count_of terms.old) stored.old }
    ensures count { length wanted.new ≡ length wanted.old }
    ensures keeps { StillPasses wanted.old wanted.new }
    ensures learns { Learns terms.old terms.new λ c. AllWait c wanted.new stored.old }
    ensures items { KeepsItems terms.old terms.new }
{
    while let Some((local, ty)) = stored.pop() {
        let has_layout = terms.has_layout(ty);
        pass_over_unless(has_layout, local, wanted);
    }
}

fn pass_over_unless(can_wait: bool, local: Local, wanted: &mut Table<bool>)
    requires { local < length wanted.old }
    ensures count { length wanted.new ≡ length wanted.old }
    ensures keeps { StillPasses wanted.old wanted.new }
    ensures passes { IsFalse can_wait → IsPassedOver wanted.new local }
{
    if !can_wait {
        wanted.put(local, false);
    }
}

fn add_kept(statement: &Statement<'_>, locals: &mut Table<Local>)
    ensures { AddsReads locals.old locals.new (kept_by (statement_of statement.now)) }
{
    match statement {
        Statement::Assign(target, rvalue) => {
            if !can_wait(rvalue) && !is_opening(*target, rvalue) {
                add_rvalue(rvalue, locals);
            }
        }
        Statement::Store(place, _) => add_place(place, locals),
        Statement::Return(_) => {}
        Statement::Call(_, callee, arguments) => {
            add_callee(callee, locals);
            if is_method(callee) {
                add_all(arguments, locals);
            }
        }
        _ => add_mentions(statement, locals),
    }
}

fn pass_over(kept: &mut Table<Local>, wanted: &mut Table<bool>)
    requires { Lists (below (length wanted.old)) kept.old }
    ensures count { length wanted.new ≡ length wanted.old }
    ensures keeps { StillPasses wanted.old wanted.new }
    ensures passes { Lists (IsPassedOver wanted.new) kept.old }
{
    while let Some(local) = kept.pop() {
        wanted.put(local, false);
    }
}

fn can_wait(rvalue: &Rvalue<'_>) -> bool
    ensures { result ≡ waits (rvalue_of rvalue.now) }
{
    matches!(
        rvalue,
        Rvalue::Operand(_) | Rvalue::Construct(..) | Rvalue::Intrinsic(..)
    )
}

fn is_opening(target: Local, rvalue: &Rvalue<'_>) -> bool
    ensures { result ≡ opens target (rvalue_of rvalue.now) }
{
    match rvalue {
        Rvalue::Extract(Operand::Copy(local), _, _) => target != *local,
        Rvalue::VariantOf(Operand::Copy(local)) => target != *local,
        Rvalue::Extract(..) | Rvalue::VariantOf(_) => true,
        _ => false,
    }
}

/// A call through a table may abort before it reads its arguments.
pub fn is_method(callee: &FunctionRef<'_>) -> bool
    ensures { result ≡ Split.is_method (function_ref_of callee.now) }
{
    matches!(callee, FunctionRef::Method(..))
}
