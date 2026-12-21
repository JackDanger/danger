// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// An impl's parameter can't stand for a lifetime that the type itself binds.

trait Second { type Out; }
trait Returned { type Out; }

impl<'a> Second for for<'x> fn(&'x u8, &'a u8) { type Out = &'a u8; }
impl<T> Returned for fn(&u8) -> T { type Out = T; }

fn bad_lifetime(x: &u8) -> <for<'x> fn(&'x u8, &'x u8) as Second>::Out { x }
fn bad_type(x: &u8) -> <fn(&u8) -> &u8 as Returned>::Out { x }
