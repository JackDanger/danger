// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A walk over a constant, which keeps its place on the heap and so goes to any depth.

ghost { from Rattle.mir.specs.Constants use constant_of, constants_of };
ghost {
  from Rattle.mir.specs.Parts use
    TakesField, TakesPart, fields_before, fields_left, parts_left, parts_of
};
ghost { from RattleLanguage.Syntax use no_constants };

use crate::constant::{Constant, Constants};
use stack::Stack;

impl<'a> Constant<'a> {
    /// Itself and every constant inside it, each before its fields. A repeat's element comes once.
    pub fn parts(&self) -> Parts<'a>
        ensures { parts_left result ≡ parts_of (constant_of self.now) }
    {
        Parts {
            first: Some(self.copy()),
            fields: Fields::new(),
        }
    }
}

/// The iterator of [`Constant::parts`].
#[derive(Drop)]
pub struct Parts<'a> {
    first: Option<Constant<'a>>,
    fields: Fields<'a>,
}

impl<'a, level l> Iterator<l> for Parts<'a> {
    type Item = Constant<'a>;

    ghost next_gives = {
        λ before item after. Lift {0, l} (TakesPart before item after)
    };

    ghost { use Rattle.mir.specs.Bounds as bounds };
    ghost { use Rattle.mir.specs.Parts as counting };

    ghost remaining = { record { at_most = λ it. counting.count (counting.parts_left it); shrinks = λ _ _ _ step _. bounds.fewer_constants step.lower } };

    fn next(&mut self) -> Option<Constant<'a>> {
        let part = match self.first.take() {
            Some(first) => first,
            None => self.fields.take()?,
        };
        match &part {
            Constant::Aggregate(_, _, fields) => self.fields.enter(fields.copy()),
            Constant::Repeat(_, _, element) => self.first = Some(element.get()),
            _ => {}
        }
        Some(part)
    }
}

/// The fields still to come, of each aggregate that the walk is in.
#[derive(Drop)]
struct Fields<'a> {
    innermost: Constants<'a>,
    outer: Stack<Constants<'a>>,
}

impl<'a> Fields<'a> {
    fn new() -> Self
        ensures { fields_left result ≡ no_constants }
    {
        Fields {
            innermost: Constants::empty(),
            outer: Stack::new(),
        }
    }

    fn enter(&mut self, fields: Constants<'a>)
        ensures {
            fields_left self.new ≡ fields_before (constants_of fields) (fields_left self.old)
        }
    {
        let rest = std::mem::replace(&mut self.innermost, fields);
        if rest.len() > 0 {
            self.outer.push(rest);
        }
    }

    fn take(&mut self) -> Option<Constant<'a>>
        ensures { TakesField (fields_left self.old) result (fields_left self.new) }
    {
        'levels: loop {
            if let Some(field) = self.innermost.next() {
                return Some(field);
            }
            self.innermost = self.outer.pop()?;
        }
    }
}
