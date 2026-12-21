// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Impls of `Display` that write several times, or in a loop, and still say that they cause no error.

use std::fmt::{self, Display, Formatter};

ghost { from Rattle.std.specs.Fmt use exactly, message };

#[derive(Drop)]
pub struct Path {
    names: Vec<String>,
}

impl Display for Path {
    ghost shows = { λ _. Some message };

    #[total]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        for (i, name) in self.names.iter().enumerate() {
            if i > 0 {
                f.write_str("::")?;
            }
            f.write_str(name.as_str())?;
        }
        Ok(())
    }
}

#[derive(Drop)]
pub struct ExactPath {
    names: Vec<String>,
}

impl Display for ExactPath {
    ghost shows = { λ it. Some (exactly (specs.path it.names)) };

    #[total]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        for (i, name) in self.names.iter().enumerate() {
            if i > 0 {
                f.write_str("::")?;
            }
            f.write_str(name.as_str())?;
        }
        Ok(())
    }
}

#[derive(Drop)]
pub struct Line {
    thread: usize,
    function: String,
    path: Vec<usize>,
    statement: &'static str,
}

#[derive(Drop)]
pub struct Run {
    outcome: Path,
    reached: Option<&'static str>,
    backtrace: Vec<Line>,
}

impl Display for Run {
    ghost shows = { λ _. Some message };

    #[never_panics]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.outcome)?;
        if let Some(limit) = self.reached {
            write!(f, "\n  {}", limit)?;
        }
        for at in self.backtrace.iter() {
            write!(f, "\n  thread {}, in {} at {:?}: {}", at.thread, at.function, at.path, at.statement)?;
        }
        Ok(())
    }
}

#[never_panics]
pub fn described(path: &Path, run: &Run) -> String {
    format!("{path}: {run}")
}

#[total]
pub fn spelled(path: &ExactPath) -> String
    ensures { result ≡ specs.path path.now.names }
{
    path.to_string()
}
