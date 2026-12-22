// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Associated types that take types. Each is described as a `TyFamily`.

use super::{Node, Value, Values};
use crate::Error;
use crate::terms::{call, lambdas, variable, word};
use crate::writing::{Draft, description, draft};
use antt::Term;
use types::{FAMILY_TYPE, HeadRef};

impl<'a> Values<'a> {
    /// A family's witness at its own arguments. An assumed one has only its type as a part.
    pub fn root(&mut self, table: &Value<'a>, own: &[Value<'a>]) -> Result<Value<'a>, Error> {
        let node = match self.node(table) {
            Node::Built(HeadRef::Impl(it), mut arguments) => {
                arguments.values.extend_from_slice(own);
                Node::Built(HeadRef::Impl(it), arguments)
            }
            Node::Bound(name, of, mut parts) => {
                if let Some(ty) = parts.get_mut(FAMILY_TYPE as usize)
                    && let Node::Type(family) = self.node(ty)
                {
                    *ty = self.add(Node::Family(family, own.to_vec()));
                }
                Node::Bound(name, of, parts)
            }
            _ => return Err(Error::NotDescribedYet),
        };
        Ok(self.add(node))
    }

    /// The variable for the type of the family that is this part of a witness.
    pub fn name_of_family(&mut self, witness: &Value<'a>, index: usize) -> Option<String> {
        let table = self.part(witness, index).ok()?;
        let Node::Bound(_, _, parts) = self.node(&table) else {
            return None;
        };
        match self.node(parts.get(FAMILY_TYPE as usize)?) {
            Node::Type(name) => Some(name),
            _ => None,
        }
    }

    /// `count` is how many types it takes.
    pub fn draft_family(&mut self, table: &Value<'a>, count: usize) -> Result<Draft<'a>, Error>
        requires { 0 < count }
    {
        let (mut names, mut own) = (Vec::new(), Vec::new());
        let others = (count - 1) as u64;
        for index in 0..count {
            names.push((
                format!("this-{index}-type"),
                call(
                    word("nth_type"),
                    vec![
                        Term::Number(others),
                        variable("this-types"),
                        Term::Number(index as u64),
                    ],
                ),
            ));
            own.push(self.add(Node::Type(format!("this-{index}"))));
        }

        let root = self.root(table, &own)?;
        let mut at = description(&self.part(&root, FAMILY_TYPE as usize)?);
        for (name, ty) in names.into_iter().rev() {
            at = draft(ty).let_in(&name, at);
        }
        Ok(
            draft(word("written_family").apply(Term::Number(others)))
                .apply(at.lambda("this-types"))
                .apply(lambdas(&["_", "_"], word("refl")))
                .apply(lambdas(&["_", "it"], variable("it"))),
        )
    }
}

/// As nested pairs.
pub(super) fn draft_many<'a>(others: &[Value<'a>], last: &Value<'a>) -> Draft<'a> {
    let mut all = description(last);
    for ty in others.iter().rev() {
        all = description(ty).pair(all);
    }
    all
}
