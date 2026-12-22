// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// `Extra` and `Further` rest on the default impl of `Base`, which the name replaces.

struct Point;

trait Base {}
trait Other {}
trait Extra {}
trait Further {}

impl<T: Base> Extra for T {}
impl<T: Extra> Further for T {}

impl Base for Point {}
impl Base for Point as Name {}
impl Other for Point as Name {}

fn needs_extra<T: Extra + Other>() {}
fn needs_further<T: Further + Other>() {}

fn through_one() {
    needs_extra::<Name>();
}

fn through_two() {
    needs_further::<Name>();
}
