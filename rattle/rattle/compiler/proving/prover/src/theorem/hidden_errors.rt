// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rewords antt's errors about hidden parts.

use crate::headers::Headers;
use crate::hiding::Hiding;
use crate::{Crate, Error};
use goals::{Library, Plan, Planned};

/// Says once that a definition takes a part which generated text can't pass to it.
#[never_panics]
pub fn explain_needless(errors: Vec<Error>, source: &Crate<'_>) -> Vec<Error> {
    let (mut explained, mut told) = (Vec::new(), Vec::new());
    for error in errors {
        if let Error::Antt(antt::Error::Rejected { location, message }) = &error
            && location.file() < source.file_count()
            && let Some((name, part)) = lacking_in(message.as_str())
        {
            let advice = format!(
                "the antt definition `{name}` takes `{part}`, which nothing here can pass to it, so remove that binder"
            );
            if !told.contains(&advice) {
                told.push(advice.clone());
                explained.push(Error::NoRule(*location, advice));
            }
        } else {
            explained.push(error);
        }
    }
    explained
}

/// Says which instances a proof by hand has to take, since antt names just one at a time.
#[never_panics]
pub fn explain(errors: Vec<Error>, plan: &Plan<'_>, hiding: &Hiding) -> Vec<Error> {
    let mut explained = Vec::new();
    for error in errors {
        if let Error::Antt(antt::Error::Rejected { location, message }) = &error
            && let Some((name, _)) = lacking_in(message.as_str())
            && let Some(advice) = advice_for(name, &taken_by(plan, hiding, name))
        {
            explained.push(Error::NoRule(*location, advice));
        } else {
            explained.push(error);
        }
    }
    explained
}

/// The definition whose hidden part antt couldn't fill in, and that part's type.
#[never_panics]
fn lacking_in(message: &str) -> Option<(&str, &str)> {
    let line = message
        .lines()
        .find(|it| it.contains("-Hidden") && it.contains("is left out"))?;

    let (_, rest) = line.split_once("⦄` of ")?;
    let (name, rest) = rest.split_once(",")?;
    let part = rest
        .split(|c: char| c == '`' || c == ' ' || c == '.')
        .find(|it| it.ends_with("-Hidden"))?;
    Some((last_word(name)?, part))
}

#[never_panics]
fn last_word(path: &str) -> Option<&str> {
    let mut last = None;
    for word in path.split(|c: char| c == '`' || c == '.') {
        if !word.is_empty() {
            last = Some(word);
        }
    }
    last
}

/// Each one's crate, and its name without `-Hidden`.
#[never_panics]
pub fn taken_by(plan: &Plan<'_>, hiding: &Hiding, name: &str) -> Vec<(String, String)> {
    let mut taken = Vec::new();
    for library in [Library::Given, Library::Needs, Library::Goals] {
        if taken.is_empty() {
            taken = hiding.taken_by(&library.path(plan.krate()), name);
        }
    }

    if let Some(function) = function_of(plan, name) {
        for opaque in &plan.opaque_below(function.id()) {
            if let Some(item) = plan.items().find(opaque.id()) {
                taken.push((String::from(item.krate()), opaque.name()));
            }
        }
    }
    taken
}

/// The one with the longest name that starts this definition's.
#[never_panics]
fn function_of<'p>(plan: &'p Plan<'_>, name: &str) -> Option<&'p Planned> {
    let mut found: Option<&'p Planned> = None;
    for function in plan.functions().values() {
        if let Some(rest) = name.strip_prefix(function.name())
            && (rest.is_empty() || rest.starts_with('-'))
            && !matches!(found, Some(it) if it.name().len() > function.name().len())
        {
            found = Some(function);
        }
    }
    found
}

#[never_panics]
fn advice_for(name: &str, taken: &[(String, String)]) -> Option<String> {
    let (mut imports, mut binders) = (String::new(), String::new());
    for (krate, part) in taken {
        imports.push_str(&format!(
            "\n  from Rattle.{krate}.contracts use {part}-Hidden"
        ));
        binders.push_str(&format!("⦃the-{part} : {part}-Hidden {{𝓁}}⦄ "));
    }

    if taken.is_empty() {
        return None;
    }
    Some(format!(
        "`{name}` is for whatever some types hide, so a definition that cites it has to take those too:{imports}\n  .. {{𝓁}} : {binders}→ ..\nEach of those crates has to be a direct dependency, unless it is in the standard library."
    ))
}

/// A hidden type is read at `no_ends`, and its description isn't.
#[never_panics]
pub fn explain_ends(errors: &[Error], headers: &Headers) -> Vec<Error> {
    let mut explained = Vec::new();
    for error in errors {
        if let Error::Antt(antt::Error::Rejected { location, message }) = error
            && message.contains("no_ends")
            && is_at_type(headers, *location)
        {
            explained.push(Error::Statement(*location, statements::Error::HiddenReadsEnds));
        }
    }
    explained
}

#[never_panics]
fn is_at_type(headers: &Headers, location: antt::Location) -> bool {
    for (id, start) in &headers.locations {
        if *start == location
            && let Some(item) = headers.definitions.items().find(*id)
            && let types::ItemKind::Type(_) = item.kind()
        {
            return true;
        }
    }
    false
}
