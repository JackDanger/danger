// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Drop flags, as in `Moves.antt`.

ghost { use Rattle.body.specs.Lowering as Lower };
ghost { use Rattle.body.specs.Meaning as body };
ghost { from Rattle.body.specs.Ranges use HasPlace, StatementIn };
ghost { from Rattle.body.specs.Structure use IsStored, ShowsLang };
ghost { use Rattle.body.specs.Syntax as Typed };
ghost { from Rattle.lower.specs.Internal.Calling use AreFlagsOf, IsWitness };
ghost { from Rattle.lower.specs.Internal.Causes use LacksIn };
ghost {
  from Rattle.lower.specs.Internal.Emitting use
    Emits, Keeps, MayName, Uses, Writes, flags_after, flags_before, reached
};
ghost { from Rattle.lower.specs.Internal.Flagging use AddsInOrder, TestsReach };
ghost {
  from Rattle.lower.specs.Internal.Ready use
    HasLocal, IsReady, IsStarted, body_in, flags_in, lang_in_use, world_in
};
ghost {
  from Rattle.lower.specs.Internal.Scene use
    Fits, Scene, lang, lang as lang_in, number, place as at, tables, typed
};
ghost { from Rattle.types.types use lang-LangItem as LangItem };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfErr, OnOk };

use super::{Emitter, calls};
use crate::Error;
use crate::checked::{nth, put, to_u32};
use body::{Place, Ranged, RangedPlaces, Rvalue, Statement, Step, Variable};
use mir::Operand;
use types::{Access, Ty};

/// Each variable's flags, as a linked list in increasing order.
#[derive(Drop)]
pub(super) struct Flags {
    first: Vec<Option<u32>>,
    next: Vec<Option<u32>>,
}

impl Flags {
    ghost { from Rattle.body.specs.Storage use stored };
    ghost { from Rattle.body.specs.Structure use is_indexed };
    ghost { from Rattle.lower.specs.Internal.Ready use AreLinked };
    ghost { from Rattle.lower.specs.Internal.Scene use FlagsNoElement, LinksFlags };
    ghost { from native.List use get_or };
    ghost { from Rattle.types.specs.Checks.Kinds use World };

    pub(super) fn new() -> Self {
        Flags {
            first: Vec::new(),
            next: Vec::new(),
        }
    }

    pub(super) fn fill(&mut self, function: Ranged<'_>)
        requires {
            (world : World) × (lang : LangItem → Option ℕ) × All
              (λ at. is_indexed world lang function.function.now at ≡ false)
              function.function.now.tables.flagged
        }
        ensures linked { AreLinked function.function.now self.new }
        ensures links { LinksFlags (stored function.function.now.tables) self.new }
        ensures no_element {
            (number : _) → FlagsNoElement number (stored function.function.now.tables)
        }
    {
        self.first.clear();
        self.next.clear();

        let flagged = function.flagged();
        for place in flagged {
            self.next.push(None);
        }

        let mut flag = flagged.len();
        while flag > 0 {
            flag -= 1;
            let root = function.places().root(nth(flagged, flag)).index() as usize;
            while self.first.len() <= root {
                self.first.push(None);
            }
            put(&mut self.next, flag, nth(&self.first, root));
            put(&mut self.first, root, Some(to_u32(flag)));
        }
    }

    pub(super) fn first_of(&self, variable: Variable) -> Option<u32>
        ensures { result ≡ get_or self.now.first variable.field-0 None }
    {
        *self.first.get(variable.index() as usize)?
    }
}

/// Which places a statement fills or empties.
#[derive(Clone, Copy)]
enum Reach {
    Exactly,
    WithParts,
    FieldsOf { variant: u32 },
}

/// This comes first, so that nothing lies between an owning borrow and the call that takes it.
#[inline]
pub(super) fn clear_lent_flags(emitter: &mut Emitter<'_, '_, '_>, statement: &Statement)
    requires started { IsStarted emitter.old }
    requires statement { StatementIn (body_in emitter.old) statement.now }
    ensures {
        Writes emitter.old emitter.new
          (λ s. flags_before s (body.statement_of (number s) (tables s) statement.now))
    }
{
    if let Statement::Assign(
        _,
        Rvalue::Borrow(Access::Owning | Access::OwningPinned, place),
    ) = *statement
    {
        set_flags(emitter, place, Reach::WithParts, false);
    }
}

#[inline]
pub(super) fn update_flags(emitter: &mut Emitter<'_, '_, '_>, statement: &Statement)
    requires started { IsStarted emitter.old }
    requires statement { StatementIn (body_in emitter.old) statement.now }
    ensures {
        Writes emitter.old emitter.new
          (λ s. flags_after s (body.statement_of (number s) (tables s) statement.now))
    }
{
    match *statement {
        Statement::Assign(_, Rvalue::Take(place)) => {
            set_flags(emitter, place, Reach::WithParts, false)
        }
        Statement::Await(it, _) => set_flags(
            emitter,
            emitter.function.places().of(it.future),
            Reach::WithParts,
            false,
        ),
        Statement::Drop(place, _) => set_flags(emitter, place, Reach::Exactly, false),
        Statement::Write(place, _) => set_flags(emitter, place, Reach::WithParts, true),
        Statement::Unpack(place, variant) => {
            set_flags(emitter, place, Reach::Exactly, false);
            set_flags(emitter, place, Reach::FieldsOf { variant }, true);
        }
        _ => {}
    }
}

pub(super) fn flags_of(emitter: &Emitter<'_, '_, '_>, variables: &[Variable]) -> Vec<Variable>
    requires started { IsStarted emitter.now }
    ensures has { All (HasLocal (body_in emitter.now)) result }
    ensures members { AreFlagsOf emitter.now variables.now (body.numbers result) }
    ensures value {
        (s : Scene)
        → Fits s emitter.now
        → body.numbers result
          ≡ Lower.flags_of (lang_in s) (typed s) s.convention (body.numbers variables.now)
    }
{
    let mut flags: Vec<Variable> = Vec::new();
    for &variable in variables {
        let mut next = emitter.work.flags.first_of(variable);
        while let Some(flag) = next {
            insert_in_order(&mut flags, as_variable(emitter, flag));
            next = nth(&emitter.work.flags.next, flag as usize);
        }
    }
    flags
}

/// A parameter's flags start as if it had just been written.
pub(super) fn start_flags(emitter: &mut Emitter<'_, '_, '_>)
    requires started { IsStarted emitter.old }
    ensures {
        Writes emitter.old emitter.new (λ s. Lower.start_flags (lang_in s) (typed s) s.convention)
    }
{
    let function = emitter.function;
    for flag in 0..function.flagged().len() {
        let place = nth(function.flagged(), flag);
        let root = function.places().root(place);
        if root.index() < function.parameter_count() {
            let is_full = reaches(
                function.places(),
                function.places().of(root),
                Reach::WithParts,
                place,
            );
            set_flag(emitter, as_variable(emitter, to_u32(flag)), is_full);
        }
    }
}

pub(super) fn clear_flags(emitter: &mut Emitter<'_, '_, '_>, variables: &[Variable])
    requires started { IsStarted emitter.old }
    ensures {
        Writes emitter.old emitter.new (λ s.
          Lower.set_flags
            (lang_in s)
            (typed s)
            s.convention 0
            (Lower.flags_of (lang_in s) (typed s) s.convention (body.numbers variables.now)))
    }
{
    for &flag in &flags_of(emitter, variables) {
        set_flag(emitter, flag, false);
    }
}

pub(super) fn drop_if_full(
    emitter: &mut Emitter<'_, '_, '_>,
    place: Place,
    witness: Ty,
) -> Result<(), Error>
    requires ready { IsReady emitter.old }
    requires place { HasPlace (body_in emitter.old) place }
    requires stored {
        IsStored (world_in emitter.old) (lang_in_use emitter.old) (body_in emitter.old) place
    }
    requires witness { IsWitness emitter.old witness }
    requires drops {
        ShowsLang
          (world_in emitter.old)
          (lang_in_use emitter.old)
          (body_in emitter.old)
          LangItem.Drop 1 witness
    }
    ensures keeps { OnOk result (Keeps emitter.old emitter.new) }
    ensures emits {
        MayName emitter.old LangItem.Drop
        → Uses emitter.old [ witness ]
        → Emits emitter.old emitter.new result (λ s.
          Lower.lower_statement
            (lang_in s)
            (typed s)
            s.convention
            (Typed.drop (at s place) (number s witness)))
    }
    ensures cause { IfErr result (LacksIn emitter.old LangItem.Drop) }
{
    let Some(flag) = emitter.function.places().flag(place) else {
        return calls::call_drop(emitter, place, witness);
    };

    let outer = emitter.open();
    calls::call_drop(emitter, place, witness)?;
    let inner = emitter.close(outer);

    let is_full = Operand::Copy(emitter.local(as_variable(emitter, flag)));
    emitter.work.out.push(&mir::Statement::Cond(is_full, inner.as_body(), mir::Body::empty()));
    emitter.work.spare.push(inner);
    Ok(())
}

fn as_variable(emitter: &Emitter<'_, '_, '_>, flag: u32) -> Variable
    requires started { IsStarted emitter.now }
    requires flag { flag < flags_in (body_in emitter.now) }
    ensures { result.field-0 ≡ length emitter.now.function.function.now.tables.declarations + flag }
{
    Variable::from_index(emitter.function.variable_count() + flag)
}

fn set_flag(emitter: &mut Emitter<'_, '_, '_>, flag: Variable, is_full: bool)
    requires started { IsStarted emitter.old }
    requires flag { HasLocal (body_in emitter.old) flag }
    ensures {
        Writes emitter.old emitter.new
          (λ s. Lower.set_flags (lang_in s) (typed s) s.convention (cond is_full 1 0) [ flag.field-0 ])
    }
{
    emitter.set(
        emitter.local(flag),
        mir::Rvalue::Operand(Operand::Constant(mir::Ty::Bool, is_full as u64)),
    );
}

fn set_flags(emitter: &mut Emitter<'_, '_, '_>, place: Place, reach: Reach, is_full: bool)
    requires started { IsStarted emitter.old }
    requires place { HasPlace (body_in emitter.old) place }
    ensures {
        Writes emitter.old emitter.new (λ s.
          Lower.set_flags
            (lang_in s)
            (typed s)
            s.convention
            (cond is_full 1 0)
            (Lower.flags (lang_in s) (typed s) s.convention (reached reach (at s place))))
    }
{
    let function = emitter.function;
    let mut next = emitter.work.flags.first_of(function.places().root(place));
    while let Some(flag) = next {
        if reaches(
            function.places(),
            place,
            reach,
            nth(function.flagged(), flag as usize),
        ) {
            set_flag(emitter, as_variable(emitter, flag), is_full);
        }
        next = nth(&emitter.work.flags.next, flag as usize);
    }
}

/// The fields of a packed value aren't parts of it, since they are empty until it is unpacked.
fn reaches(places: RangedPlaces<'_>, place: Place, reach: Reach, flagged: Place) -> bool
    requires { HasPlace places.of.function.now flagged }
    ensures { TestsReach places.of.function.now.tables.places place reach flagged result }
{
    let mut current = flagged;
    loop {
        match (reach, places.split(current)) {
            (Reach::Exactly, _) => return current == place,
            (Reach::WithParts, _) if current == place => return true,
            (Reach::FieldsOf { variant }, Some((whole, Step::Payload { variant: its, .. }))) => {
                return whole == place && its == variant;
            }
            (_, Some((whole, Step::Field(_) | Step::Deref))) => current = whole,
            _ => return false,
        }
    }
}

/// It does nothing if the flag is there already.
fn insert_in_order(flags: &mut Vec<Variable>, flag: Variable)
    ensures each {
        (limit : _)
        → All (λ it. it.field-0 < limit) flags.old
        → flag.field-0 < limit
        → All (λ it. it.field-0 < limit) flags.new
    }
    ensures adds {
        AddsInOrder (body.numbers flags.old) (body.numbers flags.new) flag.field-0
    }
{
    let mut position = flags.len();
    while position > 0 && nth(flags, position - 1).index() > flag.index() {
        position -= 1;
    }
    if position > 0 && nth(flags, position - 1) == flag {
        return;
    }

    flags.insert(position, flag);
}
