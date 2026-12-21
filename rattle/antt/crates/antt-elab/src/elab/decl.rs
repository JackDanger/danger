// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The implicit places of a type former.

use crate::ast::ImplicitBinder;

/// A type former's implicit structure as a global: its skeleton (parameters, then a data type's
/// indices — `Some` at an implicit position) and, per position, how an implicit one is
/// determined (spec §4.11).
pub(crate) type FormerSkeleton = (
    Vec<Option<ImplicitBinder>>,
    Vec<Option<super::determined::How>>,
);
