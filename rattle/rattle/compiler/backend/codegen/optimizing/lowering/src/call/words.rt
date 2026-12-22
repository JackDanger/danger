// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls on words.

ghost { from Rattle.mid.types use Operand as Word };
ghost { from Rattle.o3_graph.types use Target };
ghost { from Rattle.object.types use symbol-Symbol as Symbol };
ghost {
  from Rattle.to_mid.specs.Internal.Builtins.Acting use
    CallsForWord, CallsPlainly, DividesByCall, is_wide
};
ghost {
  from Rattle.to_mid.specs.Internal.Calls use
    CallsRowAs, CallsWithWords, Converts, ListsOperands, MakesCall, TakesRegisters
};
ghost { from Rattle.to_mid.specs.Internal.Calls.Usable use CanGive, CanSend };
ghost { from Rattle.to_mid.specs.Internal.Code use Writes };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Calls, CallsFor, Grows, Has, HasRegisters, HasWords, IsSound, MakesWords
};
ghost { from std.List use map };

use crate::builder::{Builder, Word, number, word};
use crate::call::arguments::Arguments;
use crate::call::callees;
use crate::call::convention::{FIRST_RESULT, class_at, passing_in, result_locations};
use crate::call::handing::plain_arguments;
use base::ItemId;
use ids::{At, Class, Run};
use machine::Float;
use mid::{Inst, Reg};
use o3_graph::Target;
use object::{Runtime, Symbol};

pub(crate) fn call_runtime(out: &mut Builder, routine: Runtime, words: &[Word]) -> Word
    requires { HasWords out.old words.now × IsSound out.old }
    ensures value {
        CallsForWord out.old out.new (Target.Symbol (Symbol.Runtime routine)) words.now result
    }
    ensures exists { CallsFor out.old out.new result }
{
    call_with_words(out, Target::Symbol(Symbol::Runtime(routine)), words)
}

/// No instruction gives the remainder of floats.
pub(crate) fn float_remainder(out: &mut Builder, format: Float, left: Word, right: Word) -> Word
    requires { Has out.old left × Has out.old right × IsSound out.old }
    ensures value { DividesByCall out.old out.new format left right result }
    ensures exists { CallsFor out.old out.new result }
{
    let first = out.in_class(Class::Int, left);
    let second = out.in_class(Class::Int, right);
    let which = number(is_wide(format));
    call_runtime(out, Runtime::Remainder, &[first, second, which])
}

fn is_wide(format: Float) -> u64
    ensures { result ≡ is_wide format }
{
    match format {
        Float::F32 => 0,
        Float::F64 => 1,
    }
}

/// The words are in general registers.
pub(crate) fn call_with_words(out: &mut Builder, target: Target, words: &[Word]) -> Word
    requires { HasWords out.old words.now × IsSound out.old }
    ensures value { CallsForWord out.old out.new target words.now result }
    ensures exists { CallsFor out.old out.new result }
{
    let arguments = plain_arguments(words);
    let answer = out.fresh(Class::Int);
    call_row(
        out,
        target,
        arguments.locations.as_slice(),
        &[FIRST_RESULT],
        words,
        &[answer],
        false,
    );
    word(answer)
}

pub(crate) fn call_for_effect(out: &mut Builder, target: Target, words: &[Word])
    requires { HasWords out.old words.now × IsSound out.old }
    ensures value { Writes out.old out.new (CallsPlainly target words.now [] []) }
    ensures exists { Calls out.old out.new }
{
    let arguments = plain_arguments(words);
    let locations = arguments.locations.as_slice();
    call_row(out, target, locations, &[], words, &[], false);
}

/// Gives the words that come back, each in a new register.
pub(crate) fn call(
    out: &mut Builder,
    target: Target,
    arguments: &Arguments,
    returned: &[At],
) -> Vec<Word>
    requires exist { HasWords out.old arguments.now.words × IsSound out.old }
    requires places { CanSend arguments.now.locations × CanGive returned.now }
    ensures value {
        MakesCall out.old out.new target arguments.now.locations returned.now
          arguments.now.words result
    }
    ensures count { length result ≡ length returned.now }
    ensures exists { Calls out.old out.new × HasWords out.new result }
{
    let operands = in_classes(out, arguments.locations.as_slice(), &arguments.words);
    let registers = fresh_for(out, returned);
    call_row(
        out,
        target,
        arguments.locations.as_slice(),
        returned,
        &operands,
        &registers,
        false,
    );
    words_of(&registers)
}

fn call_row(
    out: &mut Builder,
    target: Target,
    parameters: &[At],
    returned: &[At],
    operands: &[Word],
    registers: &[Reg],
    leaves: bool,
)
    requires exist { HasWords out.old operands.now × IsSound out.old }
    requires places { CanSend parameters.now × CanGive returned.now }
    ensures value {
        Writes out.old out.new
          (CallsRowAs leaves target parameters.now returned.now operands.now registers.now)
    }
    ensures exists { Calls out.old out.new }
{
    let callee = callees::callee_as(out, target, parameters, returned, leaves);
    let args = out.list_words(operands);
    let results = out.list_registers(registers);
    out.push(Inst::Call {
        callee,
        args,
        results,
    });
}

/// Puts each word in a register of its location's class.
pub(crate) fn in_classes(out: &mut Builder, locations: &[At], words: &[Word]) -> Vec<Word>
    requires { HasWords out.old words.now × (length locations.now ≡ length words.now) }
    ensures converts { Converts out.old out.new words.now result }
    ensures count { length result ≡ length locations.now }
    ensures exists { MakesWords out.old out.new result }
{
    let mut operands = Vec::new();
    for index in 0..words.len() {
        operands.push(out.in_class(class_at(locations[index]), words[index]));
    }
    operands
}

pub(crate) fn list_operands(out: &mut Builder, locations: &[At], words: &[Word]) -> Run
    requires { HasWords out.old words.now × (length locations.now ≡ length words.now) }
    ensures value { ListsOperands out.old out.new words.now (length locations.now) result }
    ensures exists { Grows out.old out.new }
{
    let operands = in_classes(out, locations, words);
    out.list_words(&operands)
}

fn fresh_for(out: &mut Builder, locations: &[At]) -> Vec<Reg>
    ensures value { TakesRegisters out.old out.new (length locations.now) result }
    ensures exists { Grows out.old out.new × HasRegisters out.new result }
{
    let mut registers = Vec::new();
    for &location in locations {
        registers.push(out.fresh(class_at(location)));
    }
    registers
}

pub(crate) fn words_of(registers: &[Reg]) -> Vec<Word>
    ensures { result ≡ map Word.Reg registers.now }
{
    let mut words = Vec::new();
    for &each in registers {
        words.push(word(each));
    }
    words
}

/// Calls a function whose words all travel in general registers, or on the stack.
pub(crate) fn call_function(
    out: &mut Builder,
    id: ItemId,
    words: &[Word],
    returned: &[Reg],
    leaves: bool,
)
    requires { HasWords out.old words.now × IsSound out.old }
    ensures value { Writes out.old out.new (CallsWithWords leaves id words.now returned.now) }
    ensures exists { Calls out.old out.new }
{
    let arguments = plain_arguments(words);
    let results = result_locations(passing_in(returned.len() as u64));
    let target = Target::Symbol(Symbol::Function(id));
    let locations = arguments.locations.as_slice();
    call_row(out, target, locations, &results, words, returned, leaves);
}
