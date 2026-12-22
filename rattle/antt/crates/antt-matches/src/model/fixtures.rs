// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The runner over the fixtures of `harness/terms/fx`: each is a folder with `Prelude.antt`, `src.antt`
//! (an author's clauses), `hand.antt` (the term written by hand by the rules, `f·hand`), `stated.antt`
//! (each clause stated of `f`, by `refl`) and `agree.antt` (`f ≡ f·hand` at open arguments).
//!
//! For each fixture the whole crate is run on the model: `src` is compiled by [`crate::tree::compile`],
//! its calls served by [`crate::rec::serve`]; then `stated`, `hand` and `agree` are read, and their
//! statements held by the model's own conversion. One line is printed for each fixture, and counts
//! last. With `ANTT_MATCHES_OUT` set, a copy of the fixture is written there in which `src.antt`'s
//! clauses are replaced by the emitted term in surface text: a project that antt's kernel can judge.
//!
//! It runs only where `ANTT_MATCHES_FX` names the folder of fixtures; otherwise it passes at once. It
//! asserts nothing of the counts: it is a measure, and whoever runs it reads the lines.

use std::fs;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::Path;
use std::rc::Rc;

use super::read::{Program, Serve};
use super::{M, Model};
use crate::text::Function;
use crate::why::{Ended, Why};

/// What became of one file of a fixture.
enum File {
    /// Read, with how many of its statements hold and how many it has.
    Read(usize, usize),
    /// The reader, the compiler or the model said no: the first words of why.
    No(String),
    /// Something panicked: a `todo!()`, or a level that the model holds. The message's own fixed words.
    Panicked(String),
    Absent,
}

impl File {
    fn word(&self) -> String {
        match self {
            File::Read(_, 0) => "read".to_owned(),
            File::Read(holds, all) => format!("{holds}/{all}"),
            File::No(why) => format!("NO({why})"),
            File::Panicked(why) => format!("PANIC({why})"),
            File::Absent => "-".to_owned(),
        }
    }

    fn good(&self) -> bool {
        matches!(self, File::Read(holds, all) if holds == all)
    }
}

/// The value of a key of `meta.json` whose value is a string: the first place where the key stands.
fn meta(text: &str, key: &str) -> Option<String> {
    let after = text.split(&format!("\"{key}\":")).nth(1)?;
    Some(after.split('"').nth(1)?.to_owned())
}

/// How what the crate did with `src` stands to what the specification says of it (`meta.json`'s
/// `verdict_by_the_specification`, and at a refusal its `variant`).
fn held_to_the_specification(src: &File, verdict: &str, variant: Option<&str>) -> &'static str {
    match (src, verdict) {
        // what the model cannot show: no derived definition is ever refused in it
        (_, "skipped" | "could not tell") => "NOT-HELD",
        (File::Read(..), "admitted") => "RIGHT-YES",
        (File::Read(..), _) => "WRONG-YES",
        (File::No(why), "refused") if why.starts_with("refused: ") => {
            let said = why.trim_start_matches("refused: ");
            let said = said.split('.').next().unwrap_or(said);
            if variant.is_none_or(|v| v.starts_with(said)) {
                "RIGHT-NO"
            } else {
                "OTHER-NO"
            }
        }
        (File::No(why), _) if why.starts_with("refused: ") => "WRONG-NO",
        (File::Panicked(_), _) => "PANIC",
        _ => "UNREAD",
    }
}

/// Writes a file of a project from the reader's echo. `use` lines stand first. `the` (8.1's ascription
/// has no surface form) is defined where the text uses it and brings none in.
fn write_emitted(to: &Path, emitted: &str) {
    let (uses, rest): (Vec<&str>, Vec<&str>) = emitted.lines().partition(|l| {
        ["use ", "from "]
            .iter()
            .any(|it| l.trim_start().starts_with(it))
    });
    let has_one = uses
        .iter()
        .any(|l| l.split([' ', ',', '{', '}']).any(|it| it == "the"))
        || rest.iter().any(|l| l.contains(" the : "));
    let the = if emitted.contains("(the ") && !has_one {
        super::print::THE
    } else {
        ""
    };
    fs::write(
        to,
        format!("{}\n{the}{}\n", uses.join("\n"), rest.join("\n")),
    )
    .expect("the emitted text");
}

/// An emitted definition names no binder of the crate's that nothing above the occurrence binds: a panic
/// otherwise, which the table tells as one.
fn closed(m: &Model, term: &super::Term) {
    assert!(
        m.unbound(term).is_empty(),
        "an emitted term names a binder that nothing above it binds"
    );
}

fn read_file(p: &mut Program, folder: &Path, name: &str) -> File {
    let Ok(text) = fs::read_to_string(folder.join(name)) else {
        return File::Absent;
    };
    let serve: Serve = Rc::new(crate::rec::serve::<Model>);
    let mut compile = |m: &mut Model, f: &Function<M>| {
        crate::tree::compile(m, f)
            .map_err(|ended| match ended {
                Ended::Stopped(_) => {
                    format!("stopped: {}", m.said_outside.take().unwrap_or_default())
                }
                Ended::Refused(failed) => match (failed.into_parts().0, m.refused_call.take()) {
                    // a call's refusal leaves the body by this road (reading 3): it is the one to tell
                    (Why::RefusedOutside, Some(call)) => {
                        format!("refused: {}", call.into_parts().0.name())
                    }
                    (Why::RefusedOutside, None) => {
                        format!("a body: {}", m.said_outside.take().unwrap_or_default())
                    }
                    (why, _) => format!("refused: {}", why.name()),
                },
            })
            .inspect(|term| closed(m, term))
    };
    p.compile_block = Some(Rc::new(|m, block| {
        crate::tree::compile_block(m, block)
            .map_err(|ended| match ended {
                Ended::Stopped(_) => {
                    format!("stopped: {}", m.said_outside.take().unwrap_or_default())
                }
                Ended::Refused(failed) => format!("refused: {}", failed.into_parts().0.name()),
            })
            .inspect(|terms| terms.iter().for_each(|term| closed(m, term)))
    }));
    let before = p.statements.len();
    p.echo.clear();
    match catch_unwind(AssertUnwindSafe(|| p.read(&text, &serve, &mut compile))) {
        Ok(Ok(())) => {
            let new = &p.statements[before..];
            File::Read(new.iter().filter(|s| s.1).count(), new.len())
        }
        // the reader's own fixed words alone: what it quotes of the text is left out
        Ok(Err(why)) => {
            let fixed: String = why.split('`').step_by(2).collect::<Vec<_>>().join("…");
            File::No(
                fixed
                    .chars()
                    .take(60)
                    .collect::<String>()
                    .replace('\n', " "),
            )
        }
        Err(payload) => {
            let said = payload
                .downcast_ref::<String>()
                .map(String::as_str)
                .or_else(|| payload.downcast_ref::<&str>().copied())
                .unwrap_or("");
            // up to where the message begins to quote a term
            let first = said.lines().next().unwrap_or("");
            let first = first.trim_start_matches("assertion `left == right` failed: ");
            let fixed = first.split(", which is").next().unwrap_or("");
            // (an `assert_eq!` says its two numbers on the last two lines)
            let sides: Vec<&str> = said
                .lines()
                .filter(|l| l.contains("left:") || l.contains("right:"))
                .map(str::trim)
                .collect();
            File::Panicked(format!(
                "{} {}",
                fixed.chars().take(60).collect::<String>(),
                sides.join(" ")
            ))
        }
    }
}

#[test]
fn the_fixtures() {
    let Ok(fx) = std::env::var("ANTT_MATCHES_FX") else {
        return;
    };
    let out = std::env::var("ANTT_MATCHES_OUT").ok();
    let only = std::env::var("ANTT_MATCHES_ONLY").ok();
    std::panic::set_hook(Box::new(|_| {}));
    let mut folders: Vec<_> = fs::read_dir(&fx)
        .expect("the folder of fixtures")
        .filter_map(|e| Some(e.ok()?.path()))
        .collect();
    folders.sort();
    let (mut all, mut compiled, mut stated_good, mut agree_good) = (0, 0, 0, 0);
    let mut held: Vec<(&'static str, usize)> = Vec::new();
    for folder in folders.iter().filter(|f| f.join("src.antt").exists()) {
        let name = folder
            .file_name()
            .unwrap_or_default()
            .to_string_lossy()
            .into_owned();
        if only
            .as_ref()
            .is_some_and(|o| !o.split(',').any(|n| n == name))
        {
            continue;
        }
        all += 1;
        let mut p = Program::new();
        let prelude = read_file(&mut p, folder, "Prelude.antt");
        let prelude_emitted = p.echo.clone();
        let prelude_names = p.declared_names().join(", ");
        let src = if prelude.good() {
            read_file(&mut p, folder, "src.antt")
        } else {
            File::Absent
        };
        let emitted = p.echo.clone();
        let (mut stated, mut hand, mut agree) = (File::Absent, File::Absent, File::Absent);
        if src.good() {
            compiled += 1;
            stated = read_file(&mut p, folder, "stated.antt");
            hand = read_file(&mut p, folder, "hand.antt");
            if hand.good() {
                agree = read_file(&mut p, folder, "agree.antt");
            }
            if let Some(out) = &out {
                let to = Path::new(out).join(&name);
                fs::create_dir_all(&to).expect("a folder to write to");
                for entry in fs::read_dir(folder).expect("the fixture").flatten() {
                    fs::copy(entry.path(), to.join(entry.file_name())).expect("a copy");
                }
                // The Prelude's own functions by clauses are written as their emitted terms too: a body
                // that names one is printed with that function's VALUE in its place, and `stated` names
                // the function, so the two must be one term to antt's kernel.
                write_emitted(&to.join("Prelude.antt"), &prelude_emitted);
                // (and `src` brings in every name of the Prelude's: its term can name what its clauses
                // did not)
                let emitted: Vec<String> = emitted
                    .lines()
                    .map(|l| {
                        if ["use Prelude.", "from Prelude "]
                            .iter()
                            .any(|it| l.trim_start().starts_with(it))
                        {
                            format!("from Prelude use {prelude_names}")
                        } else {
                            l.to_owned()
                        }
                    })
                    .collect();
                write_emitted(&to.join("src.antt"), &emitted.join("\n"));
                if let (Some((a, b)), false) = (p.differed, agree.good() && stated.good()) {
                    p.m.numbered = true;
                    let sides = format!("{}\n\n{}\n", p.m.show(a), p.m.show(b));
                    fs::write(to.join("DIFFERED.txt"), sides).expect("the two sides");
                }
            }
        }
        stated_good +=
            usize::from(src.good() && stated.good() && !matches!(stated, File::Read(_, 0)));
        agree_good += usize::from(agree.good() && !matches!(agree, File::Read(_, 0)));
        let about = fs::read_to_string(folder.join("meta.json")).unwrap_or_default();
        let verdict = meta(&about, "verdict_by_the_specification").unwrap_or_default();
        let variant = meta(&about, "variant");
        let word = held_to_the_specification(&src, &verdict, variant.as_deref());
        match held.iter_mut().find(|h| h.0 == word) {
            Some(h) => h.1 += 1,
            None => held.push((word, 1)),
        }
        println!(
            "FX {name} | {word} (the specification: {verdict} {}) | prelude {} | src {} | stated {} | hand {} | agree {}",
            variant.unwrap_or_default(),
            prelude.word(),
            src.word(),
            stated.word(),
            hand.word(),
            agree.word()
        );
    }
    let _ = std::panic::take_hook();
    held.sort();
    println!("FX-COUNTS fixtures {all} | {held:?}");
    println!(
        "FX-COUNTS compiled {compiled} | every clause by refl {stated_good} | agrees with the hand's term {agree_good}"
    );
}
