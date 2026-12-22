// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Each impl would get `Sync` from the other.

struct Counter(core::cell::Cell<u8>);

trait Shared: Sync {}
trait Special: Shared {}

impl Special for Counter {}
impl<T: Special> Shared for T {}

trait First: Sync {}
trait Second: Sync {}
trait Third: Second {}

impl Third for Counter {}
impl<T: First> Second for T {}
impl<T: Third> First for T {}
