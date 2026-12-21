// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The variables for the generics that source doesn't declare.

ghost { from Rattle.descriptions.specs.Internal.Binders use Grows };

use crate::Error;
use crate::generics::{Binder, Generics};
use crate::implicit::Mention;
use crate::terms::word;
use crate::values::{Node, Value};

impl<'a> Generics<'a> {
    pub(super) fn bind_last_choices(&mut self, subjects: Vec<Mention<'a>>) -> Result<(), Error>
        ensures { Grows self.old self.new }
    {
        if !self.bind_choices(subjects)?.is_empty() {
            return Err(Error::NotDescribedYet);
        }
        // A pointer that is `Unconditional` would take any choice that its impl or a like type has.
        for subject in &self.unconditional {
            if matches!(self.values.node(subject), Node::Pointer(..))
                && self.values.choice_for(subject).is_some()
            {
                return Err(Error::NoPlace);
            }
        }
        Ok(())
    }

    /// Binds a variable for each of these types, and returns those that mention a parameter still to come.
    pub(super) fn bind_choices(
        &mut self,
        subjects: Vec<Mention<'a>>,
    ) -> Result<Vec<Mention<'a>>, Error>
        ensures { Grows self.old self.new }
    {
        let mut later = Vec::new();
        for mention in subjects {
            let Ok(subject) = self.values.subject_at(mention, &self.own) else {
                later.push(mention);
                continue;
            };

            for chosen in &self.values.chosen_for(&subject)? {
                self.bind_choice(chosen)?;
            }
        }
        Ok(later)
    }

    fn bind_choice(&mut self, subject: &Value<'a>) -> Result<(), Error>
        ensures { Grows self.old self.new }
    {
        let (stem, domain) = self.values.new_choice(subject)?;
        if self.values.choice_for(subject).is_some() {
            self.binders
                .push((String::from("_"), Binder::Passed(domain)));
            self.bind_calling(subject, None);
        } else {
            let name = self.unused_name(stem);
            self.values.chosen.push((subject.clone(), name.clone()));
            self.binders.push((name.clone(), Binder::Any(domain)));
            self.bind_calling(subject, Some(&name));
        }
        Ok(())
    }

    /// Binds the two variables that follow a function pointer's contract.
    fn bind_calling(&mut self, subject: &Value<'a>, contract: Option<&str>)
        ensures { Grows self.old self.new }
    {
        if !matches!(self.values.node(subject), Node::Pointer(..)) {
            return;
        }
        for (part, ty) in [("is_total", "Totality"), ("measure", "PointerMeasure")] {
            self.binders.push(match contract {
                Some(name) => (format!("{name}-{part}"), Binder::Small(word(ty))),
                None => (String::from("_"), Binder::Passed(word(ty))),
            });
        }
    }
}
