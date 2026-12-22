// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: not a thread local

unsafe extern "Rattle" { safe fn f(); }

#[uses(f)]
struct A;
