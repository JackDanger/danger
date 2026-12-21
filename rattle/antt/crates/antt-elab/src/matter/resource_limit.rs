// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `ResourceLimit`: a limit was met, and antt could not tell whether the text is right. So far: a refusal after a try that a limit cut short; what the session finds where it takes in what a lower step of the build wrote of a module, and on a first reading of a file; the reader's and the operator parser's limit, the stack; the formatter's own; and two fixed counts.
//!
//! Which limit it was is the error's own (`ElabError::limit`), and a field here too where it can be one of several, so that the matter says it by itself: the limit that the WORDS are of. (The
//! error's may be set anew afterward, where a module stops for want of an import: `session::for_want_of_an_import`.) Where the words speak of raising a limit that whoever runs
//! antt may set, the wording notes which (`Wording::speaks_of_raising`).

use super::{Matter, NamedItem, NamedModule, NotYet, Worded, Wording};
use crate::elab::error::Limit;
use crate::message::{Message, RunLimit};

shaped! {
/// What is found.
pub enum Finding in ResourceLimit {
    /// The formatter would indent a line by more columns than it may (`fmt::MAX_INDENT`). It says nothing of whether the text type-checks. The error's place is the line's first token or comment.
    FormattingWouldIndentTooFar = "formatting-would-indent-too-far" {
        /// by so many columns the line would be indented
        columns: usize,
        /// the most that the formatter indents a line by
        most: usize,
    },
    /// A front end's builder has no number left for a `mod _` block.
    NoNumberLeftForABlock = "no-number-left-for-a-block",
    /// The operators of an expression nest deeper than the stack lets the operator parser follow. The error's place is the item at which it gave out, or the whole expression.
    OperatorsNestTooDeep = "operators-nest-too-deep" {
        /// the stack that the checker runs with, in whole MiB
        stack_mib: u64,
    },
    /// A set in a tactic's list stands for more entries than antt writes out. The error's place is the set's name.
    SetStandsForTooManyEntries = "set-stands-for-too-many-entries" {
        set: Box<NamedItem>,
        /// the most entries that a name may stand for
        most: usize,
    },
    /// The checker's stack ran out where a file was read with nothing elaborated, to find which modules it names. The error's place is the start of the text.
    StackRanOutOnAFirstReadingOfAFile = "stack-ran-out-on-a-first-reading-of-a-file",
    /// Taking in what a lower step of the build wrote of a module went over one of this run's limits. There is no text to check in its place.
    TakingInTheWorkOfALowerStepMetALimit = "taking-in-the-work-of-a-lower-step-met-a-limit" {
        module: Box<NamedModule>,
        limit: Option<Limit>,
        why: Box<NotYet>,
    },
    /// The text is nested deeper than the stack lets the reader follow: the lexer where plug-ins' syntaxes nest, the parser, the formatter, or the walk that lists a term's names.
    TextNestsTooDeepToRead = "text-nests-too-deep-to-read" {
        /// the stack that the checker runs with, in whole MiB
        stack_mib: u64,
    },
    /// What a lower step of the build wrote of a module was made under another step limit than this run's, with more memory or arena, or for one memory limit alone (which may be lower than this run's), and there is no text to check again under these.
    WorkOfALowerStepMadeUnderHigherLimits = "work-of-a-lower-step-made-under-higher-limits" {
        module: Box<NamedModule>,
        /// the limit that does not fit: of steps, of memory, or of the arena
        limit: Limit,
        why: Box<NotYet>,
    },
}
}

/// The limit that a refusal from before the elaboration has met.
pub(crate) fn met_by(refusal: &Message) -> Limit {
    match refusal.matter() {
        Some(Matter::ResourceLimit(found)) => match **found {
            Finding::NoNumberLeftForABlock => Limit::Ids,
            Finding::SetStandsForTooManyEntries { .. } => Limit::Rows,
            _ => Limit::Stack,
        },
        _ => Limit::Stack,
    }
}

/// The words quote the sentence of `limit`, which calls the limit by its name: so they speak of raising it, if it is one that whoever runs antt may set.
pub(super) fn quotes_the_sentence_of(to: &mut Wording, limit: Option<Limit>) {
    match limit {
        Some(Limit::Steps | Limit::Toil) => to.speaks_of_raising(RunLimit::Steps),
        Some(Limit::Bytes) => to.speaks_of_raising(RunLimit::Memory),
        _ => to,
    };
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::FormattingWouldIndentTooFar { columns, most } => {
                to.english(|to| {
                    to.words("deep nesting: formatting would indent the line that holds this by ")
                        .number(*columns as u64)
                        .words(" columns, past the formatter's limit of ")
                        .number(*most as u64)
                        .words(" (which says nothing about whether the text type-checks)");
                })
                .advice()
                .english(|to| {
                    to.words("nest what stands around it less deeply");
                });
            }
            Finding::NoNumberLeftForABlock => {
                to.words("the front end's builder has no number left for a `mod _` block (a fixed limit of antt, not a judgment about the input): ")
                    .words(crate::build::NUMBERS_FOR_BLOCKS);
            }
            Finding::SetStandsForTooManyEntries { set, most } => {
                to.words("`")
                    .name(set)
                    .words("` stands for more than ")
                    .number(*most as u64)
                    .words(" entries, with the sets that it lists written out (a fixed limit of antt, not a judgment about the input)")
                    .advice()
                    .words("name smaller sets in this list");
            }
            Finding::OperatorsNestTooDeep { stack_mib } => {
                to.words("deep nesting: resolving the operators in this needs more than the ")
                    .number(*stack_mib)
                    .words(" MiB of stack the checker runs with — they nest deeper than the reader can follow (a limit of this build of the checker, not a judgment about the input; inputs close to it may pass on one build and not another)");
            }
            Finding::StackRanOutOnAFirstReadingOfAFile => {
                to.words("deep nesting: the checker's stack ran out on a first reading of this file, so antt cannot tell which modules the file names (a limit of this build of the checker, not a judgment about the input)");
            }
            Finding::TakingInTheWorkOfALowerStepMetALimit { module, limit, why } => {
                to.words("module `")
                    .name(&module.0)
                    .words("`: taking in what a lower step of the build wrote of it went over one of this run's limits: ")
                    .not_yet(why);
                quotes_the_sentence_of(to, *limit);
            }
            Finding::TextNestsTooDeepToRead { stack_mib } => {
                to.words("deep nesting: reading this needs more than the ")
                    .number(*stack_mib)
                    .words(" MiB of stack the checker runs with — it is nested deeper than the reader can follow (a limit of this build of the checker, not a judgment about the input; inputs close to it may pass on one build and not another)");
            }
            Finding::WorkOfALowerStepMadeUnderHigherLimits { module, limit, why } => {
                to.words("module `")
                    .name(&module.0)
                    .words("`: what a lower step of the build wrote of it was made under other limits than this run's, and the module cannot be checked again here: ")
                    .not_yet(why)
                    .words(". Give this run those limits, or run the lower steps under this run's");
                quotes_the_sentence_of(to, Some(*limit));
            }
        }
    }
}
