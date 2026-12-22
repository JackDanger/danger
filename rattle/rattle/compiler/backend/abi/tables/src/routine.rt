// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The runtime, as compiled code and the linker see it.

ghost { from Rattle.object.specs.Object use symbol_of };
ghost { from Rattle.object.types use symbol-Runtime as Runtime, symbol-Symbol as Symbol };
ghost { from Rattle.tables.specs.Labels use IsLabeled };
ghost {
  from Rattle.tables.specs.Object use
    DefinesRuntime, HasProcedures, IsBuiltIn, IsGroup, IsListingAt, IsRoutine, routine_index
};
ghost { from RattleTableAssembly.Listings use listings };
ghost { use RattleTables.BuiltIn as spec };
ghost { from std.List use map };

use crate::line::assemble;
use crate::stubs;
use base::Name;
use limits::CompilationConfig;
use object::{Contents, Data, Declaration, Definition, Object, Runtime, Symbol};
use table_listings::{BUILT_IN, BUILT_IN_BYTES, COUNT, GROUP_0, GROUP_1, GROUP_2, GROUP_3, Line};

/// What compiled code calls. A routine takes `rdi`, `rsi`, `rdx` and `rcx` and gives `rax`. It may
/// change those, `r8` to `r11` and the flags.
#[derive(Clone, Copy)]
pub enum Routine {
    /// Takes a function's recipe, and its descriptor or a plain function's slots. It fills the
    /// slots, and gives the second argument back.
    Start = 0,
    /// From a vtable, an index, and the address and count of more generic arguments, to that
    /// method's descriptor. It aborts if the method has no value.
    Method = 1,
    /// From a vtable and an index, to that constant's address.
    Constant = 2,
    /// From a scope's recipe, the enclosing table and a vtable, to the scope's filled table. A scope
    /// directly in a plain function ignores the second.
    EnterScope = 3,
    /// From a laid-out type and a value's address, to the value's variant.
    ReadVariant = 254,
    /// Takes a laid-out type, a value's address and a variant.
    WriteTag = 255,
}

impl Routine {
    pub fn symbol(self) -> Symbol
        ensures { result ≡ Symbol.Runtime (Runtime.Table (routine_index self)) }
    {
        Symbol::Runtime(Runtime::Table(self as u8))
    }
}

/// The routines that build witness tables. Every program is linked with this.
pub fn object(config: CompilationConfig) -> Object
    ensures defines { DefinesRuntime config result.definitions }
    ensures imports { result.imports ≡ [] }
{
    let mut definitions = procedures(config);
    definitions.push(built_in());
    definitions.push(routine(
        Routine::ReadVariant as u8,
        "_table_read_variant",
        stubs::READ_VARIANT,
        config,
    ));
    definitions.push(routine(
        Routine::WriteTag as u8,
        "_table_write_tag",
        stubs::WRITE_TAG,
        config,
    ));
    Object::new(definitions, Vec::new())
}

fn built_in() -> Definition
    ensures { IsBuiltIn result }
{
    let data = Data::new(built_in_bytes().to_vec(), Vec::new(), 8);
    define(
        Runtime::Table(BUILT_IN),
        "_table_built_in",
        Contents::Constant(data),
    )
}

fn built_in_bytes() -> &'static [u8]
    ensures { result.now ≡ spec.built_in_bytes }
{
    BUILT_IN_BYTES
}

fn procedures(config: CompilationConfig) -> Vec<Definition>
    ensures { HasProcedures config result }
{
    let mut definitions = Vec::new();
    for index in 0..COUNT {
        definitions.push(procedure(index, config));
    }
    definitions
}

fn procedure(index: u8, config: CompilationConfig) -> Definition
    requires { index < length listings }
    ensures { (lines : _) × IsListingAt index lines × IsRoutine config result index lines }
{
    routine(index, &name_of(index), listing(index), config)
}

fn name_of(index: u8) -> String {
    format!("_table_{index}")
}

fn listing(index: u8) -> &'static [Line]
    requires { index < length listings }
    ensures { IsListingAt index result.now }
{
    let all = group(index / 32);
    all[index as usize % 32]
}

fn group(number: u8) -> &'static [&'static [Line]]
    requires { number < 4 }
    ensures { IsGroup number (map (λ it. it.now) result.now) }
{
    match number {
        0 => group_0(),
        1 => group_1(),
        2 => group_2(),
        _ => group_3(),
    }
}

fn group_0() -> &'static [&'static [Line]]
    ensures { IsGroup 0 (map (λ it. it.now) result.now) }
{
    GROUP_0
}

fn group_1() -> &'static [&'static [Line]]
    ensures { IsGroup 1 (map (λ it. it.now) result.now) }
{
    GROUP_1
}

fn group_2() -> &'static [&'static [Line]]
    ensures { IsGroup 2 (map (λ it. it.now) result.now) }
{
    GROUP_2
}

fn group_3() -> &'static [&'static [Line]]
    ensures { IsGroup 3 (map (λ it. it.now) result.now) }
{
    GROUP_3
}

fn routine(index: u8, name: &str, lines: &[Line], config: CompilationConfig) -> Definition
    requires { IsLabeled lines.now }
    ensures { IsRoutine config result index lines.now }
{
    define(
        Runtime::Table(index),
        name,
        Contents::Code(assemble(lines, config)),
    )
}

fn define(symbol: Runtime, name: &str, contents: Contents) -> Definition
    ensures symbol { symbol_of result ≡ Symbol.Runtime symbol }
    ensures contents { result.contents ≡ contents }
{
    let declaration = Declaration::new(Symbol::Runtime(symbol), Name::new(name), Vec::new());
    Definition::new(declaration, contents)
}
