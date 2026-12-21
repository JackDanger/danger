// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Names in the prose of messages: a message states a name as antt's terms write
//! it, escaped where it would not read back bare (`names::shown`). Held over the fixtures: every plain
//! identifier that a reject or report fixture introduces is renamed to one that must be written
//! escaped, `x` to `«--x-0»`, the file is checked, and nothing antt then says may hold `--x-0` bare.
//!
//! A message of yours fails here? State the name through `crate::names::shown(&name)`.

use crate::session::{CheckOptions, check_file_with};

fn delimiter(c: char) -> bool {
    c.is_whitespace() || "(){}⦃⦄.;,@\"«»".contains(c)
}

/// The runs of a line as antt's lexer cuts them, up to a line comment: (start, end) in bytes.
fn runs(line: &str) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut at = None;
    for (i, c) in line.char_indices().chain([(line.len(), ' ')]) {
        match (delimiter(c), at) {
            (false, None) => at = Some(i),
            (true, Some(s)) => {
                if line[s..i].starts_with("--") {
                    return out;
                }
                out.push((s, i));
                at = None;
            }
            _ => {}
        }
    }
    out
}

/// A plain word: letters first, then letters, digits, primes and hyphens; not reserved.
fn plain(w: &str) -> bool {
    let mut cs = w.chars();
    cs.next().is_some_and(|c| c.is_alphabetic() && c != 'λ')
        && cs.all(|c| c.is_alphanumeric() || "''-".contains(c))
        && crate::token::Rw::lookup(w).is_none()
}

/// The plain words a text introduces: before the colon of a signature, constructor or field line,
/// after `data` or `record`, in a `(x y : A)` or `{x : A}` group, between a `λ` and its dot.
fn introduced(lines: &[&str]) -> crate::hash::TextSet<String> {
    let mut names = crate::hash::TextSet::default();
    for line in lines {
        let words: Vec<&str> = runs(line).iter().map(|&(a, b)| &line[a..b]).collect();
        if let Some(k) = words.iter().position(|w| *w == ":") {
            let head = match words.first() {
                Some(&("data" | "record")) => &words[1..2.min(k)],
                _ => &words[..k],
            };
            names.extend(head.iter().filter(|w| plain(w)).map(|w| w.to_string()));
        }
        for (open, _) in line.match_indices(['(', '{']) {
            let group = &line[open + 1..];
            if let Some(colon) = group.find([':', '(', ')', '{', '}'])
                && group[colon..].starts_with(':')
            {
                let words = group[..colon].split_whitespace();
                names.extend(words.filter(|w| plain(w)).map(str::to_string));
            }
        }
        for (lambda, _) in line.match_indices('λ') {
            let rest = &line[lambda + 'λ'.len_utf8()..];
            if let Some(dot) = rest.find(". ").filter(|&d| !rest[..d].contains('λ')) {
                let words = rest[..dot].split_whitespace();
                names.extend(words.filter(|w| plain(w)).map(str::to_string));
            }
        }
    }
    names
}

/// `lines` with each whole run in `names` written `«--run-0»`, but in a dotted name whose first run is none of them: a module's path.
fn renamed(lines: &[&str], names: &crate::hash::TextSet<String>) -> String {
    let mut out = String::new();
    for line in lines {
        let (mut at, mut ours) = (0, true);
        for (a, b) in runs(line) {
            if &line[at..a] != "." {
                ours = names.contains(&line[a..b]) || line[..a].ends_with(").");
            }
            out.push_str(&line[at..a]);
            at = b;
            match names.contains(&line[a..b]) && ours {
                true => out.push_str(&format!("«--{}-0»", &line[a..b])),
                false => out.push_str(&line[a..b]),
            }
        }
        out.push_str(&line[at..]);
        out.push('\n');
    }
    out
}

/// The first run of `said` that is such a name and stands bare: not between `«` and `»`, and no segment of
/// a qualified name (whose segments are written bare by the rule).
fn bare(said: &str) -> Option<&str> {
    said.lines().find(|line| {
        let mut at = None;
        for (i, c) in line.char_indices().chain([(line.len(), ' ')]) {
            // (a backtick, a colon or a bracket of the prose may touch a name)
            let ends = delimiter(c) || "`:[]⟨⟩=↦|".contains(c);
            match (ends, at) {
                (false, None) => at = Some(i),
                (true, Some(s)) => {
                    let escaped = line[..s].ends_with('«');
                    let qualified = line[..s].ends_with('.') || c == '.';
                    let ours = (line[s..i].strip_prefix("--")).and_then(|it| it.strip_suffix("-0"));
                    if ours.is_some_and(plain) && !escaped && !qualified {
                        return true;
                    }
                    at = None;
                }
                _ => {}
            }
        }
        false
    })
}

#[test]
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
fn a_message_states_a_name_as_terms_write_it() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut files: Vec<std::path::PathBuf> = Vec::new();
    let mut dirs = vec![
        root.join("fixtures/surface/reject"),
        root.join("fixtures/surface/report"),
    ];
    while let Some(d) = dirs.pop() {
        for e in std::fs::read_dir(&d).unwrap_or_else(|e| panic!("{}: {e}", d.display())) {
            let p = e.expect("entry").path();
            if p.is_dir() {
                dirs.push(p);
            } else if p.extension().is_some_and(|x| x == "antt") {
                files.push(p);
            }
        }
    }
    files.sort();
    let (mut run, mut lines_said, mut escaped) = (0, 0, 0);
    let mut found: Vec<String> = Vec::new();
    for f in &files {
        let src = std::fs::read_to_string(f).expect("readable");
        let lines: Vec<&str> = src.lines().collect();
        let names = introduced(&lines);
        if names.is_empty() {
            continue;
        }
        let text = renamed(&lines, &names);
        let holes = lines
            .iter()
            .take(6)
            .any(|l| l.contains("-- flags: --allow-holes"));
        let file = f.clone();
        let said: Vec<String> = antt_terms::with_large_stack(move |_| {
            let opts = CheckOptions {
                allow_holes: holes,
                ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
            };
            let c = super::internal::none_in(&file, check_file_with(&text, opts));
            let stopped = c.stopped.iter().map(|e| e.words().into_owned());
            let of_decls = c.decls.iter().flat_map(|d| {
                // (what the KERNEL says of a name it states directly is not ours to write)
                let errors = (d.errors.iter())
                    .filter(|e| {
                        !matches!(e.kind, crate::elab::error::ElabErrorKind::KernelRejected(_))
                    })
                    .map(|e| e.words().into_owned());
                let notes = d.notes.iter().map(|(_, n)| n.clone());
                let goals = d.goals.iter().map(crate::report::goal_text);
                let open = d.obligations.iter().map(crate::report::obligation_text);
                errors
                    .chain(notes)
                    .chain(goals)
                    .chain(open)
                    .collect::<Vec<_>>()
            });
            stopped.chain(of_decls).collect()
        });
        run += 1;
        lines_said += said.len();
        escaped += said.iter().filter(|s| s.contains("-0»")).count();
        let name = f.file_name().unwrap().to_string_lossy().to_string();
        found.extend(
            said.iter()
                .filter_map(|s| bare(s))
                .map(|l| format!("{name}: {l}")),
        );
    }
    assert!(
        run > 200 && lines_said > 300 && escaped > 300,
        "{run} files, {lines_said} messages, {escaped} of them with a renamed name in them: too few to mean much"
    );
    assert!(
        found.is_empty(),
        "in copies of these fixtures with every identifier `x` they introduce renamed `«--x-0»`, {} message(s) state such a name bare, `--x-0`, where it must be written escaped; state a name through `crate::names::shown(&name)`:\n{}",
        found.len(),
        found.join("\n")
    );
}

/// The instruments of the test above.
#[test]
fn the_renaming_and_the_search_do_what_they_say() {
    let lines = [
        "data N : Type 0 where",
        "  z s : N -- z",
        "f : (a b : N) → M.z → N",
        "f a = λ x y. a.z",
    ];
    let names = introduced(&lines);
    let sorted: Vec<&str> = names.sorted().map(String::as_str).collect();
    assert_eq!(sorted, ["N", "a", "b", "f", "s", "x", "y", "z"]);
    assert_eq!(
        renamed(&lines, &names),
        "data «--N-0» : Type 0 where\n  «--z-0» «--s-0» : «--N-0» -- z\n«--f-0» : («--a-0» «--b-0» : «--N-0») → M.z → «--N-0»\n«--f-0» «--a-0» = λ «--x-0» «--y-0». «--a-0».«--z-0»\n"
    );
    assert!(bare("`--x-0` is not in scope").is_some());
    assert!(bare("the case --x-0 ↦ ?").is_some());
    for fine in [
        "`«--x-0»` is not in scope",
        "`M.«--x-0»`",
        "`«--x-0'»`",
        "pass `--allow-holes`",
    ] {
        assert_eq!(bare(fine), None, "{fine}");
    }
}
