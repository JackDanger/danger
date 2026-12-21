// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds, in what a run hands back, a fault of antt's own. The session catches a panic in one declaration, lists it
//! (`report::Caught`) and goes on (`TaskCx::task_or_bug` in `src/session/words/runs.rs`), so two compared runs can meet the same fault
//! and the test still pass. Ask this of committed texts, renamed or not, or of made-up text with no blanks: other
//! ill-typed text that a test makes up can meet such a fault.
#![allow(dead_code)] // (each test program uses some of these)

use antt_elab::elab::error::{ElabError, ElabErrorKind};
use antt_elab::report::{
    Caught, HelpOutcome, INTERNAL_NOTE, Note, NoteKind, is_a_warning, note_kind,
};
use antt_elab::session::{Checked, DeclReport, LibraryChecked, ModuleReport};
use antt_elab::span::Span;

/// Whether `words`, of an error or a note, put the blame on antt. Some errors do that and are not of the kind
/// `Internal`, and some notes do that and do not begin `internal:`.
fn blame_antt(words: &str) -> bool {
    words.contains("internal error") || words.contains("bug in antt")
}

fn is_antts_own(e: &&ElabError) -> bool {
    e.kind.name() == ElabErrorKind::Internal.name() || blame_antt(&e.words())
}

/// One line for each of `caught`, the panics that the session caught while it elaborated the module or file `of`. Only what
/// that run elaborated is listed: a module loaded from the cache has none.
pub fn in_caught(of: &str, caught: &[Caught]) -> Vec<String> {
    (caught.iter())
        .map(|c| {
            format!(
                "{of}: `{}`: panic caught during {:?}: {}",
                c.declaration, c.during, c.what
            )
        })
        .collect()
}

/// One line for each of `noted`, the notes on `declaration` in the module or file `of`, that reports a fault of antt's own. And, since that would be such a
/// fault, one line if `notes`, the same notes as strings, are not `noted` spelled, and one for each note whose kind is not the kind that its first words are fixed for.
pub fn in_notes(
    of: &str,
    declaration: &str,
    notes: &[(Span, String)],
    noted: &[Note],
) -> Vec<String> {
    let mut told: Vec<String> = (noted.iter().map(|note| (note.kind, note.words())))
        .filter(|(kind, words)| *kind == NoteKind::Internal || blame_antt(words))
        .map(|(_, words)| format!("{of}: `{declaration}`: {words}"))
        .collect();
    if notes != noted.iter().map(Note::spelled).collect::<Vec<_>>() {
        told.push(format!(
            "{of}: `{declaration}`: its notes as strings are not its notes spelled: {notes:?}, {noted:?}"
        ));
    }
    for note in noted {
        let words = note.words();
        let by_the_words = (note_kind(&words), is_a_warning(&words));
        if by_the_words != (note.kind.name(), note.kind.is_a_warning()) {
            told.push(format!(
                "{of}: `{declaration}`: a note of the kind {:?} whose words are those of another kind: {words}",
                note.kind
            ));
        }
    }
    told
}

/// One line for each error, note and outcome of the help on unfolding, in the reports `decls` of the module or file
/// `of`, that reports a fault of antt's own.
pub fn in_decls<'a>(of: &str, decls: impl IntoIterator<Item = &'a DeclReport>) -> Vec<String> {
    let mut told = Vec::new();
    for d in decls {
        let mut tell = |what: &str| told.push(format!("{of}: `{}`: {what}", d.name));
        for e in d.errors.iter().filter(is_antts_own) {
            tell(&e.words());
        }
        if let Some(HelpOutcome::NotKnown(why)) = d.unfolding_help.as_ref().map(|h| &h.outcome)
            && blame_antt(why)
        {
            tell(&format!("the help on unfolding: {why}"));
        }
        told.extend(in_notes(of, &d.name, &d.notes, &d.noted));
    }
    told
}

/// [`in_caught`] and [`in_decls`] for each of `modules`, [`in_notes`] for the notes that a module loaded from the cache brings,
/// and a line for each module that stopped on such an error.
pub fn in_modules<'a>(modules: impl IntoIterator<Item = &'a ModuleReport>) -> Vec<String> {
    let mut told = Vec::new();
    for m in modules {
        if let Some(e) = m.stopped.as_ref().filter(is_antts_own) {
            told.push(format!("{}: it stopped: {}", m.name, e.words()));
        }
        told.extend(in_caught(&m.name, &m.caught));
        told.extend(in_decls(&m.name, &m.decls));
        if let Some((_, _, notes)) = m.origin.taken_from_its_file() {
            for d in notes {
                told.extend(in_notes(&m.name, &d.name, &d.notes, &d.noted));
            }
        }
    }
    told
}

/// [`in_modules`] for the modules that the file `of` imports, then the same for the file itself.
pub fn in_checked(of: &str, checked: &Checked) -> Vec<String> {
    let mut told = in_modules(&checked.modules);
    if let Some(e) = checked.stopped.as_ref().filter(is_antts_own) {
        told.push(format!("{of}: it stopped: {}", e.words()));
    }
    told.extend(in_caught(of, &checked.caught));
    told.extend(in_decls(of, &checked.decls));
    told
}

/// What a first attempt caught, if the check started over, then [`in_modules`] for every module of the session.
pub fn in_library(checked: &LibraryChecked) -> Vec<String> {
    let first = checked.first_attempt.iter().flat_map(|f| &f.modules);
    let mut told: Vec<String> = first.flat_map(|m| in_caught(&m.name, &m.caught)).collect();
    told.extend(in_modules(&checked.modules));
    told
}

/// Fails the test if `told`, which one of the functions above returned, is not empty.
#[track_caller]
pub fn none(told: Vec<String>) {
    assert!(
        told.is_empty(),
        "antt reported a fault of its own:\n{}",
        told.join("\n")
    );
}

/// `checked`, after failing the test if [`in_checked`] finds anything in it. `of`: the file that was checked.
#[track_caller]
pub fn none_in(of: &std::path::Path, checked: Checked) -> Checked {
    none(in_checked(&of.display().to_string(), &checked));
    checked
}

/// The lines of `printed`, which the command `antt` printed, that report a fault of antt's own:
/// - the line that Rust prints when a panic is raised, caught or not (` panicked at `);
/// - an error of the kind `Internal`, and a note that begins `internal:`;
/// - any line whose words put the blame on antt.
pub fn in_printed(printed: &str) -> Vec<String> {
    let (error, note) = (
        format!("{}: ", ElabErrorKind::Internal.name()),
        format!("note: {INTERNAL_NOTE}"),
    );
    let reports = |l: &&str| {
        l.contains(" panicked at ") || l.contains(&error) || l.contains(&note) || blame_antt(l)
    };
    printed
        .lines()
        .filter(reports)
        .map(str::to_string)
        .collect()
}
