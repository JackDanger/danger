// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a `Display` writes to any writer, and two claims that follow from it.

use std::fmt::{self, Display, Formatter, Write};
use std::io::{self, Write as _};

#[derive(Drop)]
struct Id {
    number: u32,
}

impl Display for Id {
    ghost shows = { λ id. Some λ bytes. bytes ≡ specs.id_text id.number };

    #[total]
    fn fmt_to<W: Write>(&self, f: &mut Formatter<'_, W>) -> fmt::Result {
        write!(f, "#{}", self.number)
    }

    #[total]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        self.fmt_to(f)
    }
}

#[derive(Drop)]
struct Edge {
    from: Id,
    to: Id,
}

impl Display for Edge {
    ghost shows = { λ edge. Some λ bytes. bytes ≡ specs.edge_text edge.from.number edge.to.number };

    #[total]
    fn fmt_to<W: Write>(&self, f: &mut Formatter<'_, W>) -> fmt::Result {
        write!(f, "{}>{}", self.from, self.to)
    }

    #[total]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        self.fmt_to(f)
    }
}

fn spell(edge: &Edge) -> String
    ensures { result ≡ specs.edge_text edge.now.from.number edge.now.to.number }
{
    edge.to_string()
}

/// Its one call writes `#7>#12`.
fn main() -> u8
    always io { specs.io.Own (specs.io.Writes 1 [ 35, 55, 62, 35, 49, 50 ] io.old) io.log }
{
    let edge = Edge { from: Id { number: 7 }, to: Id { number: 12 } };
    let mut line = String::new();
    if let Err(_) = write!(line, "{edge}") {
        return 1;
    }
    let _ = io::write(1, line.as_str().as_bytes());
    0
}

/// Its text is known only by a property.
#[derive(Drop)]
struct Short(u8);

impl Display for Short {
    ghost shows = { λ _. Some λ bytes. length bytes ≤ 2 };

    #[total]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.pad(if self.0 < 10 { "x" } else { "xx" })
    }
}

#[total]
fn both(short: &Short) -> String
    ensures { length result ≤ 5 }
{
    format!("{short} {short}")
}

#[total]
pub fn label(number: u32, word: &str) -> String {
    format!("{word} #{number:04}")
}

#[total]
pub fn spelled(number: i64, word: &str, is_set: bool) -> (String, String, String)
    ensures { result.1 ≡ word.now }
{
    (number.to_string(), word.to_string(), is_set.to_string())
}

#[total]
fn append(line: &mut String, bytes: &mut Vec<u8>, edge: &Edge) -> String {
    let _ = write!(bytes, "{edge:>9}");
    let _ = write!(line, "{edge}: {:>4} {:?}", 7u8, 'x');
    edge.to_string()
}
