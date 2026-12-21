// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The stack budget, the four types through which a session is opened, and two lesser types that hold a budget have no
//! `Default`. Under `StackBudget::UNLIMITED` input nested deep enough aborts the process, so whoever
//! wants that writes it.
//!
//! The compiler enforces this: this file does not compile if one of the seven gets a `Default`.

/// `<T as NoDefault<_>>::holds` names one implementation if `T` has no `Default`, and is ambiguous if it has.
trait NoDefault<Which> {
    fn holds() {}
}
impl<T> NoDefault<()> for T {}
impl<T: Default> NoDefault<u8> for T {}

#[test]
fn none_of_them_has_a_default() {
    <antt_terms::StackBudget as NoDefault<_>>::holds();
    <antt_terms::store::Limits as NoDefault<_>>::holds();
    <antt_terms::Globals as NoDefault<_>>::holds();
    <antt_elab::session::CheckOptions as NoDefault<_>>::holds();
    <antt_text::Session as NoDefault<_>>::holds();
    <antt_elab::token::Guests<'static> as NoDefault<_>>::holds();
    <antt_elab::session::entry::testing::RecordingSession as NoDefault<_>>::holds();
}
