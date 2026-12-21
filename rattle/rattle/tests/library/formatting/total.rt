// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! In a confined crate, an impl can be total.

#![total]

use std::fmt::{self, Display, Formatter};

#[derive(Drop)]
pub struct Tagged<T>(T);

impl<T: Display> Display for Tagged<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("<")?;
        self.0.fmt(f)?;
        f.write_str(">")
    }
}
