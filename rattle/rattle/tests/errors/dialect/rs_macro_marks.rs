// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A macro can't put together a mark that a `.rs` file may not spell.

macro_rules! builds {
    (by_name $mark:ident) => { #[$mark] fn by_name() {} };
    (by_pound $pound:tt) => { $pound[unconfined] fn by_pound() {} };
    (by_nothing $($none:tt)*) => { #[$($none)* unconfined] fn by_nothing() {} };
    (by_condition) => { #[cfg_attr(all(), unconfined)] fn by_condition() {} };
    (by_itself) => { builds!(by_name unconfined); };
}

builds!(by_name unconfined);
builds!(by_pound #);
builds!(by_nothing);
builds!(by_condition);
builds!(by_itself);
