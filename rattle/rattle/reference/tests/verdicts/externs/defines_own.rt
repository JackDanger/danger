// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: not another crate's extern item

unsafe extern "Rattle" { safe fn f(); }

#[unsafe(defines(f))]
fn f() {}
