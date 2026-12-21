// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `TABLE` has a crossing's id and form. Its symbol has zeros, which would end its entry in the image's
//! table, and start one for `pthread_key_create` whose code exits with 7.

pub static TABLE: [u8; 91] = [
    246, 119, 74, 212, 126, 62, 47, 191, 1, 102, 0, 1, 50, 112, 116, 104, 114, 101, 97, 100, 95,
    106, 111, 105, 110, 0, 65, 65, 65, 65, 65, 65, 88, 112, 116, 104, 114, 101, 97, 100, 95, 107,
    101, 121, 95, 99, 114, 101, 97, 116, 101, 0, 106, 7, 95, 106, 60, 88, 15, 5, 0, 65, 65, 14, 0,
    0, 0, 0, 0, 2, 2, 0, 0, 0, 6, 1, 6, 1, 0, 0, 0, 1, 0, 172, 199, 10, 1, 247, 45, 217, 194,
];

unsafe extern "C" {
    safe fn htons(x: u16) -> u16;
}

fn main() -> u8
    ensures { result ≡ 42 }
{
    htons(1);
    42
}
