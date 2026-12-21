// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

macro_rules! reads_x {
    () => { x };
}

macro_rules! leaves {
    () => { break 'outer };
}

macro_rules! endless {
    () => { endless!() };
}

macro_rules! same {
    ($($token:tt)*) => { $($token)* };
}

fn a_macro_cannot_see_its_callers_variable(x: u8) -> u8 {
    reads_x!()
}

fn nor_its_label() {
    'outer: loop {
        leaves!();
    }
}

fn an_expansion_has_to_end() {
    endless!()
}

fn a_macro_writes_no_contract() {
    claims!();
}

fn an_error_after_a_call_keeps_its_place() -> u8 {
    same!(1) + true
}

macro_rules! claims {
    () => { prove! { true }; };
}

macro_rules! discards {
    ($($token:tt)*) => {};
}

fn a_macro_takes_no_claim() {
    discards! { prove! { true }; }
}

fn a_variable_may_have_such_a_name(always: bool) -> u8 {
    same!(if always { 1 } else { 0 })
}

macro_rules! rest {
    () => { .. };
}

fn a_macro_writes_a_rest_and_no_tuple() -> bool {
    let (rest!(), last) = (1u8, 2u8, true);
    last
}

macro_rules! fits {
    ($value:expr, $pattern:pat) => { match $value { $pattern => true, _ => false } };
}

macro_rules! equals {
    ($value:expr, $constant:path) => { fits!($value, $constant) };
}

fn a_path_is_never_a_binding() -> bool {
    equals!(1u8, MISSPELLED)
}

macro_rules! applies {
    ($function:ident, $argument:expr) => { $function $argument };
}

fn a_fragment_is_no_list_of_arguments() -> u8 {
    applies!(a_variable_may_have_such_a_name, 1 < 2)
}

macro_rules! returns {
    ($type:ty) => { fits!(return $type, _) };
}

fn a_type_is_no_operand(x: bool) -> bool {
    returns!(x)
}

macro_rules! joins {
    ($($dollar:tt)*) => { discards!($($dollar)* crate); };
}

fn a_dollar_crate_is_written_whole() {
    joins!($);
}

macro_rules! type_or_tokens {
    ($type:ty) => { 0 };
    ($($other:tt)*) => { 1 };
}

fn a_type_may_end_at_its_angle_bracket() -> u8 {
    type_or_tokens!(Option<u8>(x))
}

macro_rules! is_value {
    ($value:expr, $other:expr) => { fits!($value, $other) };
}

fn an_expression_binds_nothing() -> bool {
    is_value!(Some(1u8), Some(misspelled))
}

macro_rules! statement_or_tokens {
    ($statement:stmt) => { 0 };
    ($($other:tt)*) => { 1 };
}

macro_rules! builds {
    ($name:path) => { statement_or_tokens!($name { x: 1 }) };
}

fn a_path_may_name_a_struct() -> u8 {
    builds!(a::B)
}
