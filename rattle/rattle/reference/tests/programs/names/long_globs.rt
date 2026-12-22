// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 2

mod a { pub use super::b::*; }
mod b { pub use super::c::*; }
mod c { pub use super::d::*; }
mod d { pub use super::e::*; }
mod e { pub use super::f::*; }
mod f { pub use super::g::*; }
mod g { pub use super::a::*; pub const N: u8 = 7; }
use self::a::*;

fn main() -> u8 { match 3u8 { N => 1, _ => 2 } }
