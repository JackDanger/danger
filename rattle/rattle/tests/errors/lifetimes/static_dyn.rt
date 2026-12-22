// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

trait Lasting: 'static {}

trait Inherits: Lasting {}

trait Plain {}

fn accepted(it: &dyn Inherits) -> &(dyn Inherits + 'static) {
    it
}

fn refused(it: &dyn Plain) -> &(dyn Plain + 'static) {
    it
}
