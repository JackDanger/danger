// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pointer's methods reach the place after the first, and move its value out.

#![total]

pub unsafe fn second<level l>(start: *const u32) -> u32
    logic l
    ghost model: { specs.Model }
    requires* { specs.fact (specs.IsAddressable (specs.element (specs.word {l}) start 1)) }
    requires* { specs.value_at specs.word (specs.element (specs.word {l}) start 1) model }
    ensures* { specs.fact (result-model ≡ model) }
    ensures* { specs.room_at specs.word (specs.element (specs.word {l}) start 1) }
{
    unsafe { start.add(1).read() }
}

pub unsafe fn clear<level l>(target: *mut u32, count: usize)
    logic l
    requires* { specs.fact (specs.IsSize (count * specs.size_of (specs.word {l}))) }
    requires* { specs.bytes_at target (count * specs.size_of (specs.word {l})) }
    ensures* { specs.filled_at target (count * specs.size_of (specs.word {l})) 0 }
{
    unsafe { target.write_bytes(0, count) }
}

pub unsafe fn borrowed<'a>(place: *const u32) -> Option<&'a u32>
    ghost model: { specs.Model }
    requires* { specs.fact (0 < place.address) }
    requires* { specs.shared_at lifetime-a specs.word place model }
    ensures* { specs.fact (result-model ≡ specs.model_unless_null place model) }
{
    unsafe { place.as_ref() }
}
