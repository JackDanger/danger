// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::marker::PhantomPinned;
use std::pin::Pin;

fn each(one: &mut PhantomPinned, many: &mut [PhantomPinned]) {
    let _ = Pin::new(&mut *one);
    let _ = Pin::new(&*one);
    let _ = Pin::new(&mut *many);
    let _ = Pin::new(&*many);
    let _ = Pin::new(Box::new(PhantomPinned));
}
