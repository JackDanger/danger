// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Callers of `NonNull`'s casts to references. What the reference owns shows that the pointer is in a block.

#![total]

use core::ptr::NonNull;

pub unsafe fn shared<'a>(pointer: &NonNull<u32>) -> &'a u32
    ghost model: { specs.Model }
    requires* { specs.shared_at lifetime-a specs.word pointer.now model }
    ensures* { specs.fact (result-model ≡ model) }
{
    unsafe { pointer.as_ref() }
}

pub unsafe fn borrowed<'a>(pointer: &mut NonNull<u32>) -> &'a mut u32
    ghost model: { specs.Model }
    requires* { specs.borrowed_at lifetime-a specs.word (specs.pointer_behind pointer-model) model }
    ensures { pointer.new ≡ pointer.old }
    ensures* { specs.fact (result-model ≡ model) }
{
    unsafe { pointer.as_mut() }
}
