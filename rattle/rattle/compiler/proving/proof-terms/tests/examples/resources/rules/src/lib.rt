// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Headers with `OnAccount`. The crate's theorem checks each contract against its description.

use core::marker::OnAccount;

trait Two {
    fn first(&self) -> u8;
    fn generic<T: Drop>(&self, value: T);
    fn second(&mut self, by: u8);
}

/// It names a rule.
pub fn names_it<F: FnOnce(u8) -> bool + OnAccount>(work: F) -> F
    requires { F-FnOnce-call_once-rule.is_given ≡ true }
{
    work
}

/// The marker comes first, another bound follows, and a generic method lies between two others.
fn several<T: OnAccount + Two + Drop + 'static, U: Two>(value: T, _other: &U) -> T
    requires { T-Two-second-rule.is_given ≡ T-Drop-drop-rule.is_given }
{
    value
}

/// Each call picks a lifetime, and the bound has supertraits.
pub fn higher_ranked<F: Fn(&u8) -> u8 + OnAccount>(work: F) -> F
    requires { F-Fn-call-rule.is_given ≡ false }
{
    work
}

pub struct Holder<F>(F);

impl<F: FnOnce(u8) + OnAccount> Holder<F> {
    /// The bound is its impl's, and a spec names the rule.
    pub fn into_inner(self) -> F
        spec {
            λ run. total_triple (λ _ _ _. no_effects)
                (λ _ _ self. F-FnOnce-call_once-rule.is_given ≡ true) run
                λ account _ self _ after. account ≡ after
        }
    {
        let Holder(work) = self;
        work
    }
}
