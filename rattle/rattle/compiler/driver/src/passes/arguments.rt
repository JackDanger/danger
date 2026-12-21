// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The const arguments in a body, which need values before the body can be checked.

use crate::checked::Output;
use crate::error::{Error, Failure};
use crate::evaluate::last_bits;
use base::{ItemId, Span};
use resolve::Numbers;
use syntax::{Input, Nonterminal, ParsedFile};
use types::{Head, Scalar, Written};

/// A const argument or a discriminant that is written in the item `id`.
#[derive(Clone, Copy)]
pub struct Number {
    pub id: ItemId,
    pub span: Span,
    pub ty: Scalar,
    /// The module or block around it, if it is in a body.
    pub within: Option<ItemId>,
}

impl Number {
    /// It is `None` unless this is a stand-in with text, which is in `file`.
    pub fn of(
        stand_in: Head,
        file: &ParsedFile,
        within: Option<ItemId>,
    ) -> Result<Option<Number>, Failure> {
        let Head::Uncomputed(ty, written, start, id) = stand_in else {
            return Ok(None);
        };
        let form = match written {
            Written::Elsewhere => return Ok(None),
            Written::Expression => Nonterminal::Expression,
            Written::Block => Nonterminal::Block,
            Written::Literal => Nonterminal::Alternative,
            Written::Type => Nonterminal::Type,
        };
        let Some(len) = length_of(form, file.file().input(), start) else {
            return Err(Failure::at_item(id, Error::Resolve(resolve::Error::Internal)));
        };
        Ok(Some(Number {
            id,
            span: Span::new(start, len),
            ty,
            within,
        }))
    }

    /// `computed` is the output of computing this number.
    pub(super) fn value(self, mut computed: Output) -> Result<u64, Failure> {
        if let Some(failure) = computed.failures.pop() {
            return Err(failure);
        }
        last_bits(&computed.lowered)
            .and_then(|bits| bits.narrow())
            .ok_or(Failure::new(
                self.id,
                self.span,
                Error::Resolve(resolve::Error::Uncomputed),
            ))
    }
}

/// It was parsed before, within its item, so this fails only by a flaw.
fn length_of(form: Nonterminal, input: Input<'_>, start: u32) -> Option<u32> {
    let left = u32::try_from(input.as_str().len())
        .ok()?
        .checked_sub(start)?;
    let rest = input.part(Span::new(start, left))?;
    Some(syntax::parse_piece(form, rest).ok()?.end())
}

#[derive(Drop)]
pub(super) enum Progress<T> {
    Checked(T),
    Needs(Needed),
}

/// An argument that has no value yet.
#[derive(Clone, Copy)]
pub(super) struct Needed {
    pub(super) number: Number,
    stand_in: Head,
    within: ItemId,
}

#[derive(Drop)]
pub(super) struct Arguments {
    done: Numbers,
    /// In reverse order.
    left: Numbers,
}

impl Arguments {
    pub(super) fn new() -> Self {
        Arguments::of(Vec::new())
    }

    pub(super) fn of(mut found: Numbers) -> Self {
        found.reverse();
        Arguments {
            done: Vec::new(),
            left: found,
        }
    }

    /// Takes out the first that is left to compute, which `add` puts back.
    pub(super) fn needed(&mut self, file: &ParsedFile) -> Result<Option<Needed>, Failure> {
        while let Some((stand_in, known, within)) = self.left.pop() {
            if known.is_none()
                && let Some(number) = Number::of(stand_in, file, Some(within))?
            {
                return Ok(Some(Needed {
                    number,
                    stand_in,
                    within,
                }));
            }
            self.done.push((stand_in, known, within));
        }
        Ok(None)
    }

    /// `computed` is the output of computing the needed number.
    pub(super) fn add(&mut self, needed: Needed, computed: Output) -> Result<(), Failure> {
        let value = needed.number.value(computed)?;
        self.done
            .push((needed.stand_in, Some(value), needed.within));
        Ok(())
    }

    pub(super) fn take(&mut self) -> Numbers {
        std::mem::replace(&mut self.done, Vec::new())
    }
}
