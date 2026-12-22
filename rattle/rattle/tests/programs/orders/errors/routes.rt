// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The set's order is reached only by the second route to `Base`.

trait Base {}
trait Middle: Base {}
trait Other: Middle {}
trait Key: Middle {}

impl Base for u8 {}

impl Base for u8 as Second {}
impl Middle for u8 as Second {}
impl Other for u8 as Second {}
impl Key for u8 as Second {}

#[keyed_by(Key)]
struct Set<T: Key>(T);

fn get<T: Other + Key, Q: Base>(_set: &Set<T>, _key: &Q) {}

fn with_default_key(set: &Set<Second>) {
    get::<Second, u8>(set, &0)
}
