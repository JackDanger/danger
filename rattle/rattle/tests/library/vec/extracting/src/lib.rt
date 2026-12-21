// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A caller that relies on what `extract_if` gives and leaves.

pub fn take_first(all: &mut Vec<u8>) -> Option<u8>
    requires { all.old ≡ [ 1, 2 ] }
    ensures { (result ≡ Some 1) × (all.new ≡ [ 2 ]) }
{
    let always = |item: &mut u8| -> bool
        ensures { (result ≡ true) × (item.new ≡ item.old) }
    {
        true
    };
    all.extract_if(0..2, always).next()
}
