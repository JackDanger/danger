// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A macro can't write into this file what the file itself can't have.

macro_rules! marks {
    () => { #[cfg_attr(all(), partial)] fn f() {} };
}

macro_rules! picks {
    ($attribute:meta) => { mod inner { #![$attribute] } };
}

marks!();

picks!(dialect(Rattle));
