// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Adds the likely cure to antt's errors about some common slips in `proofs/`.

use crate::{Crate, Error};

const LEMMAS_LEVEL: &str =
    "everything in a `mod MODULE {𝓁}` takes that level, so cite it as `NAME {𝓁}`, or import it by `from MODULE {𝓁} use NAME`";

const ANSWERS_LEVEL: &str =
    "an answer has to hold at each level that its function does, so move it out of a module with a bound like `{𝓁 ≥ 1}`";

const MEASURES_VIEW: &str =
    "in a loop's measure, a reference stands for what it points to now, with no `.old` or `.now`";

#[never_panics]
pub fn add(errors: &mut [Error], source: &Crate<'_>) {
    for error in errors {
        if let Error::Antt(antt::Error::Rejected { location, message }) = error
            && let Some(note) = note_for(message.as_str(), location.file() < source.file_count())
        {
            message.push_str(&format!("\n{note}"));
        }
    }
}

#[never_panics]
fn note_for(message: &str, is_in_source: bool) -> Option<&'static str> {
    if is_in_source {
        return message.contains("⊔ 𝓁` (found)").then_some(ANSWERS_LEVEL);
    }
    if message.contains("can't infer the level argument {𝓁}") {
        return Some(LEMMAS_LEVEL);
    }
    for words in [
        "`.old` projects from",
        "`.now` projects from",
        "no field `old`",
        "no field `now`",
    ] {
        if message.contains(words) {
            return Some(MEASURES_VIEW);
        }
    }
    None
}
