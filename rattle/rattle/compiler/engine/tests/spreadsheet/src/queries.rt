// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from Rattle.engine.specs.Reader use Extends };
ghost { from Rattle.engine.specs.Table use Has };
ghost {
  from Rattle.spreadsheet.specs.Rules use CanSet, Computes, Evaluates, Mentions, Needs, Shows
};
ghost { from Rattle.spreadsheet.types use cells-Key as Key, cells-Value as Value };
ghost { from RattleLemmas.Results use IfErr, IfOk };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::cells::{Formula, Key, Value};
use engine::{Pending, Queries, Reader, Rules};

#[derive(Drop)]
pub struct Sheet;

impl Rules for Sheet {
    type Key = Key;

    type Value = Value;

    ghost can_set = { CanSet };

    ghost computes = { Computes };

    ghost needs = { Needs };

    ghost presumes = { λ _ _. ⊥ };

    ghost names = { λ _ _ _. ⊥ };

    #[total]
    fn is_unchanged(_key: Key, old: &Value, new: &Value) -> bool {
        same_number(old, new)
    }
}

impl Queries<Sheet> for Sheet {
    ghost uses = { λ _ _. ⊥ };

    fn run(queries: &Sheet, key: Key, reader: &mut Reader<'_, Sheet>) -> Result<Value, Pending<Key>>
        panics_only_if { ⊥ }
    {
        match key {
            // Nothing has been typed here.
            Key::Typed(_) => Ok(Value::Text(Formula::Constant(0))),
            Key::Shown(cell) => {
                let formula = typed(reader, cell)?;
                let number = evaluate(reader, formula)?;
                Ok(Value::Number(number))
            }
        }
    }
}

#[total]
fn same_number(a: &Value, b: &Value) -> bool
    ensures { IsTrue result → a.now ≡ b.now }
{
    match (*a, *b) {
        (Value::Number(a), Value::Number(b)) => a == b,
        _ => false,
    }
}

fn evaluate(reader: &mut Reader<'_, Sheet>, formula: Formula) -> Result<u32, Pending<Key>>
    ensures reader { Extends reader.old reader.new }
    ensures ok { IfOk result (Evaluates reader.new.reads formula) }
    ensures pending { IfErr result (Mentions reader.new.reads formula) }
    panics_only_if { ⊥ }
{
    match formula {
        Formula::Constant(number) => Ok(number),
        Formula::Max(left, right) => {
            reader.prefetch(Key::Shown(right));
            let a = shown(reader, left)?;
            let b = shown(reader, right)?;
            Ok(a.max(b))
        }
        Formula::Indirect(pointer) => {
            let target = shown(reader, pointer)?;
            let number = shown(reader, target)?;
            Ok(number)
        }
    }
}

fn typed(reader: &mut Reader<'_, Sheet>, cell: u32) -> Result<Formula, Pending<Key>>
    ensures reader { Extends reader.old reader.new }
    ensures ok {
        IfOk result (λ formula. Has reader.new.reads (Key.Typed cell) (Value.Text formula))
    }
    ensures pending { IfErr result (λ key. key ≡ Key.Typed cell) }
    panics_only_if { ⊥ }
{
    match reader.get(Key::Typed(cell))? {
        Value::Text(formula) => Ok(*formula),
        Value::Number(_) => unreachable!(),
    }
}

fn shown(reader: &mut Reader<'_, Sheet>, cell: u32) -> Result<u32, Pending<Key>>
    ensures reader { Extends reader.old reader.new }
    ensures ok { IfOk result (Shows reader.new.reads cell) }
    ensures pending { IfErr result (λ key. key ≡ Key.Shown cell) }
    panics_only_if { ⊥ }
{
    match reader.get(Key::Shown(cell))? {
        Value::Number(number) => Ok(*number),
        Value::Text(_) => unreachable!(),
    }
}
