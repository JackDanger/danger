// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Prints an expansion for a reader. Nothing parses the result.

use crate::Origins;
use crate::contracts::is_clause_keyword;
use syntax::Input;

impl Origins {
    /// Each antt text is followed by what its `$name`s stand for.
    pub fn print(&self, expansion: Input<'_>) -> String {
        let (mut out, mut start, mut depth, mut last) = (String::new(), 0usize, 0usize, "");
        for piece in expansion.texts() {
            let text = piece.trim();
            if text == "}" {
                depth = depth.saturating_sub(1);
            }
            if !text.is_empty() {
                separate(last, text, depth, &mut out);
                out.push_str(text);
                last = text;
            }
            if text == "{" {
                depth = depth.saturating_add(1);
            }

            for binding in self.bindings() {
                if binding.span.start() as usize == start {
                    out.push_str(&format!(
                        " /* {} = {} */",
                        binding.name.as_str(),
                        binding.value.print()
                    ));
                }
            }
            start = start.saturating_add(piece.len());
        }
        out
    }
}

fn separate(last: &str, next: &str, depth: usize, out: &mut String) {
    let is_clause = is_clause_keyword(next) && next != "for";
    if is_clause
        || next == "}"
        || matches!(last, "{" | ";")
        || last == "}" && !matches!(next, "else" | "," | ";" | ")")
    {
        out.push('\n');
        for _ in 0..depth.saturating_add(is_clause as usize) {
            out.push_str("    ");
        }
    } else if !matches!(last, "" | "(" | "[" | "." | "::" | "#")
        && !matches!(next, ")" | "]" | "." | "::" | "," | ";" | ":")
    {
        out.push(' ');
    }
}
