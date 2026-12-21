// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

macro_rules! after_arguments {
    () => { #[allow(unused), never_panics] fn first() {} };
}

macro_rules! after_value {
    () => { #[doc = "text", total] fn second() {} };
}

macro_rules! after_path {
    () => { #[tool::skip, never_panics] fn third() {} };
}

macro_rules! after_fragment {
    ($first:meta) => { #[$first never_panics] fn fourth() {} };
}

macro_rules! as_value {
    () => { #[doc = total] fn sixth() {} };
}

macro_rules! same {
    ($($token:tt)*) => { $($token)* };
}

after_arguments!();
after_value!();
after_path!();
after_fragment!(allow(unused));
as_value!();
same!(#[allow(unused), never_panics] struct Fifth;);
