// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Names that compete: globs, re-exports, `extern crate`, and macros in their order.

pub const RULES: &str = "
part:
    $item-~*3 $module-a*1 $item-~*2 $module-b*1 $item-~*2 $module-c*1 $item-~*2 pub fn all() { $statement*9 }
run:
    all(); $nothing*0 a::all(); $nothing*0 b::all(); $nothing*0 c::all(); $statement*4
module:
    $macro_use pub mod ~ { use support::show; $inner_item*6 pub fn all() { $statement*4 } }
macro_use: $nothing #[macro_use]
favorite_kind: macros macros globs globs crates
item: $definition $definition $import-self $special_@favorite_kind
inner_item: $definition $definition $import-super $import-super $special_@favorite_kind
visibility: $nothing pub pub pub pub(crate) pub(super)
module_name: a b c
value_name: f f g
macro_name: m m n

definition: $definition_@favorite_kind
definition_macros: $macro $macro $macro $function
    macro_rules! leaf { () => { $N }; }
    $macro_name!{$value_name}
    $macro_name!{= $macro_name}
definition_crates: $function
definition_globs: $function $function $macro
    $visibility struct S; impl S { pub fn f() -> u32 { $N } }
    $visibility enum E { f = $N, g = $N }
    $visibility const K: u32 = $N;
    $visibility mod S { pub fn f() -> u32 { $N } }
    $visibility trait T { fn t(&self) -> u32 { $N } } impl T for u8 {}
function:
    $visibility fn $value_name() -> u32 { $N }
macro:
    macro_rules! $macro_name { () => { $expansion }; (`name:ident) => { pub fn `name() -> u32 { $expansion } }; (= `name:ident) => { macro_rules! `name { () => { $N }; } }; }
expansion: $N $N $N $N+leaf!()
import:
    $visibility use ~::$module_name::*;
    $visibility use ~::$module_name::*;
    $visibility use super::*;
    $visibility use ~::$module_name::$imported;
    $visibility use ~::$module_name::{$imported as $imported, self as $module_name};
imported: $value_name $value_name $macro_name S K T
special_macros: $macro
    pub(crate) use $macro_name;
    pub(crate) use $macro_name as $macro_name;
special_globs: $nothing
    $visibility use self::E::*;
    $visibility use self::T as _;
special_crates:
    $visibility extern crate $crate_name as $alias;
    $visibility extern crate $crate_name;
    $visibility mod $alias { pub mod cmp { pub fn max(_: u32, _: u32) -> u32 { $N } } }
    $visibility use $root$crate_name as $alias;
crate_name: core std support
alias: core std support x x
root: $nothing ::

statement: show(&$use); show(&$use); show(&$use); show(&$use); show(&$use); $macro
    { $inner_item*1 show(&$use); }
    { show(&$use); $inner_item*1 }
prefix: $nothing $nothing $nothing self:: super:: $module_name:: $module_name:: super::$module_name::
use: $use_@favorite_kind $use_@favorite_kind $prefix$value_name()
use_macros: $macro_name!() $macro_name!() $prefix$macro_name!()
use_globs: $prefix$value_name() $use_macros 1u8.t() $prefix$typed_use
    matches!($prefix$value_name, E::f)
    match 0 { K => 1, _ => 2 }
typed_use: S::f() K
use_crates: $root$alias::cmp::max(1,2) $prefix$alias::cmp::max(1,2) $prefix$alias::note(1,2)
";
