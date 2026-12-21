// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The first step, which edits only attributes.

use super::attribute::{Sifted, sift, tokens_of};
use super::find::{Attributes, Flat};
use super::{Edit, Errors, Filler, Stretch, Text, find};
use crate::Error;
use crate::conditions::{Conditions, Tests};

#[derive(Drop)]
pub(super) struct Plan {
    pub(super) edits: Vec<Edit>,
    pub(super) marks: Vec<Mark>,
    /// Whether the text is a file that starts with a false `#![cfg(..)]`. Then the edits erase the rest.
    pub(super) is_left_out: bool,
    /// Where the next token is, after the `#![..]`s so far that the text starts with.
    header_end: usize,
    /// As [`Attributes`] has it.
    of_members: Vec<usize>,
    /// The same holds here.
    pub(super) file: Option<Flat>,
}

/// Something for the second step to erase.
#[derive(Clone, Copy)]
pub(super) struct Mark {
    /// The edit that erases its first attribute.
    pub(super) edit: usize,
    pub(super) cause: Cause,
    /// The attribute to blame.
    pub(super) attribute: Stretch,
}

#[derive(Clone, Copy)]
pub(super) enum Cause {
    Condition,
    InnerCondition,
    Test,
}

impl Plan {
    pub(super) fn new(conditions: Conditions<'_>, text: Text<'_>) -> Result<Plan, Errors> {
        let Attributes {
            all,
            of_members,
            misread,
            file,
        } = find::attributes(text);
        let mut plan = Plan {
            edits: Vec::new(),
            marks: Vec::new(),
            is_left_out: false,
            header_end: text.next_token(0),
            of_members,
            file,
        };
        let mut errors = Vec::new();
        for run in &runs(text, &all) {
            if !plan.is_left_out
                && let Err((attribute, error)) = plan.add_run(conditions, text, run)
            {
                errors.push((attribute.span(), error));
            }
        }

        // From there on, the lexer could be wrong about where anything ends.
        if !plan.is_left_out
            && let Some(position) = misread
        {
            errors.push((
                Stretch::one(position).span(),
                Error::Syntax(syntax::Error::UnknownCharacter),
            ));
        }
        if errors.is_empty() {
            Ok(plan)
        } else {
            Err(errors)
        }
    }

    fn add_run(
        &mut self,
        conditions: Conditions<'_>,
        text: Text<'_>,
        run: &[Stretch],
    ) -> Result<(), (Stretch, Error)> {
        let edit = self.edits.len();
        for &attribute in run {
            match self.add(conditions, text, attribute) {
                Ok(None) => {}
                Ok(Some(cause)) => {
                    return self.mark(
                        conditions,
                        text,
                        Mark {
                            edit,
                            cause,
                            attribute,
                        },
                        run,
                    );
                }
                Err(error) => return Err((attribute, error)),
            }
        }
        Ok(())
    }

    /// Gives why its owner is erased, if it is.
    fn add(
        &mut self,
        conditions: Conditions<'_>,
        text: Text<'_>,
        attribute: Stretch,
    ) -> Result<Option<Cause>, Error> {
        let keeps_docs = self.of_members.binary_search(&attribute.start).is_ok();
        let Some(sifted) = sift(conditions, text.part(attribute)?, keeps_docs)? else {
            return Ok(None);
        };
        if sifted.is_inner
            && text.is_file
            && text.allows_any
            && attribute.start == self.header_end
        {
            self.header_end = text.next_token(attribute.end);
            self.is_left_out = sifted.is_false;
        }
        if self.is_left_out {
            self.erase(
                Stretch {
                    end: text.len(),
                    ..attribute
                },
                Filler::Nothing,
            );
            return Ok(None);
        }

        if sifted.is_false {
            return Ok(Some(if sifted.is_inner {
                Cause::InnerCondition
            } else {
                Cause::Condition
            }));
        }
        if sifted.is_test && conditions.configuration.tests != Tests::Kept {
            return Ok(Some(Cause::Test));
        }
        self.keep(attribute, &sifted);
        Ok(None)
    }

    fn mark(
        &mut self,
        conditions: Conditions<'_>,
        text: Text<'_>,
        mark: Mark,
        run: &[Stretch],
    ) -> Result<(), (Stretch, Error)> {
        self.edits.truncate(mark.edit);
        for &attribute in run {
            if text.may_have_antt() && !is_tokens(conditions, text, attribute) {
                return Err((attribute, Error::MisplacedCondition));
            }
            self.edits.push(Edit::erasing(attribute));
        }
        self.marks.push(mark);
        Ok(())
    }

    /// Erases all of an attribute but what a later pass reads.
    fn keep(&mut self, attribute: Stretch, sifted: &Sifted) {
        if sifted.kept.is_empty() {
            return self.edits.push(Edit::erasing(attribute));
        }

        let (mut start, mut filler) = (sifted.inside.start, Filler::Nothing);
        for &part in &sifted.kept {
            self.erase(
                Stretch {
                    start,
                    end: part.start,
                }
                .shifted(attribute.start),
                filler,
            );
            start = part.end;
            filler = Filler::Between {
                is_inner: sifted.is_inner,
            };
        }
        self.erase(
            Stretch {
                start,
                end: sifted.inside.end,
            }
            .shifted(attribute.start),
            Filler::Nothing,
        );
    }

    fn erase(&mut self, erased: Stretch, filler: Filler) {
        if erased.start < erased.end {
            self.edits.push(Edit { erased, filler });
        }
    }
}

/// Otherwise the parser may have been wrong about where it ends.
fn is_tokens(conditions: Conditions<'_>, text: Text<'_>, attribute: Stretch) -> bool {
    match text.part(attribute) {
        Ok(input) => tokens_of(conditions, input).is_some(),
        Err(_) => false,
    }
}

/// The attributes of each owner. A `#![..]` stands alone, and is left to be refused if it follows a `#[..]`.
fn runs(text: Text<'_>, attributes: &[Stretch]) -> Vec<Vec<Stretch>> {
    let (mut runs, mut run, mut next) = (Vec::new(), Vec::new(), usize::MAX);
    for &attribute in attributes {
        let is_inner = text.is_inner(attribute);
        let follows = attribute.start == next;
        if is_inner || !follows {
            runs.push(std::mem::replace(&mut run, Vec::new()));
        }
        if !is_inner || !follows {
            run.push(attribute);
        }
        if !is_inner {
            next = text.next_token(attribute.end);
        }
    }
    runs.push(run);
    runs
}
