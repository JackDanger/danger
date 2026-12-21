// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop that calls back, and ends if the callback does.

use vec::Vec;

#[total]
pub fn drain<T, F: FnMut(T)>(v: &mut Vec<T>, f: &mut F)
    requires { (it : F) (x : T) → F-FnMut.pre it x }
    ensures { v.new ≡ [] }
{
    while let Some(x) = v.pop() {
        f(x)
    }
}
