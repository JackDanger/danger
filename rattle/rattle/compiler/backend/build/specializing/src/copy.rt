// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copies of named items.

use codegen::Named;
use mir::{PackedDeclaration, PackedFunction};

pub(crate) fn function(named: &Named<PackedFunction>) -> Named<PackedFunction>
    ensures { result ≡ named.now }
{
    Named::new(named.id(), named.name().clone(), named.item().clone())
}

pub(crate) fn declaration(named: &Named<PackedDeclaration>) -> Named<PackedDeclaration>
    ensures { result ≡ named.now }
{
    Named::new(named.id(), named.name().clone(), named.item().clone())
}
