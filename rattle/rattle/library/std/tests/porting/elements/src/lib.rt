// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Small facts about a list's elements, by the tactic `with_elements`.

ghost { from native.List use get_or };

pub fn peek_at(stack: &mut Vec<u8>, top: u8) -> Option<u8>
    ensures { result ≡ Some top }
    ensures keeps { stack.new ≡ stack.old }
{
    stack.push(top);
    stack.pop()
}

pub fn by_index(bytes: &[u8], index: usize, otherwise: u8) -> u8
    ensures { result ≡ get_or bytes.now index otherwise }
{
    if index < bytes.len() {
        bytes[index]
    } else {
        otherwise
    }
}

pub fn by_get(bytes: &[u8], index: usize, otherwise: u8) -> u8
    ensures { result ≡ get_or bytes.now index otherwise }
{
    *bytes.get(index).unwrap_or(&otherwise)
}
