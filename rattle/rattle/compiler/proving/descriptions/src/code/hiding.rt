// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bounds that a `dyn`'s hidden type meets, if a call has to open it.

use super::{DYN_CONTEXT, PART_TYPE, Subject, left_open};
use crate::Error;
use crate::terms::{list, record, variable, word};
use crate::values::{Arguments, Node, Value, Values};
use crate::writing::{Draft, description, draft, draft_list};
use antt::Term;
use base::ItemId;
use types::{Bundle, HeadRef, HiddenBound, Hiding, Listing, PartRef, Route};

impl<'a> Values<'a> {
    pub(super) fn draft_hiding(
        &mut self,
        listed: &[Value<'a>],
        is_unconditional: bool,
    ) -> Result<Draft<'a>, Error> {
        let (mut traits, mut has_open_type, mut binds_lifetimes) = (Vec::new(), false, false);
        for bound in listed {
            let (of, binds) = self.listed_trait(bound)?;
            traits.push(of);
            has_open_type |= !self.open_in(bound).is_empty();
            binds_lifetimes |= binds > 0;
        }
        let Some(hiding) = Hiding::of(
            &traits,
            Listing {
                has_open_type,
                binds_lifetimes,
            },
        ) else {
            return Ok(match Bundle::of(&traits) {
                Some(it) => draft_promises(
                    it.table_trait,
                    it.count,
                    Vec::new(),
                    draft_list(Vec::new()),
                ),
                None => draft(word("none")),
            });
        };

        let (mut bounds, mut earlier) = (Vec::new(), Vec::new());
        for &hidden in &hiding.bounds {
            let (bound, may_choose) = match hidden.route {
                Route::Listed(position) => (listed[position].clone(), !is_unconditional),
                Route::Supertrait { witness, index } => {
                    let head = HeadRef::Bound {
                        of: hidden.of,
                        binds: 0,
                        has_self: false,
                    };
                    let at = self.of_supertrait(&earlier, witness, index)?;
                    (self.add(Node::Built(head, at)), false)
                }
            };
            earlier.push((hidden.witness, bound.clone()));
            let members = if may_choose {
                self.choice_for(&bound)
            } else {
                None
            };

            bounds.push(Draft::record(vec![
                (
                    String::from("witness"),
                    draft(Term::Number(hidden.witness as u64))
                ),
                (
                    String::from("listed"),
                    draft(self.draft_hidden(hidden, &bound, members, &earlier))
                ),
                (
                    String::from("supertraits"),
                    draft(supertraits_of(&hiding, hidden.witness))
                ),
            ]));
        }

        Ok(draft_promises(
            hiding.table_trait,
            hiding.bundled,
            bounds,
            draft(awaited(&hiding)),
        ))
    }

    fn draft_hidden(
        &mut self,
        hidden: HiddenBound<'a>,
        bound: &Value<'a>,
        members: Option<Term>,
        earlier: &[(usize, Value<'a>)],
    ) -> Result<Draft<'a>, Error> {
        let Some((owner, value)) = self.subject_among(hidden.subject, earlier)? else {
            return self.draft_listed(
                bound,
                members,
                Subject::Hidden {
                    witness: hidden.witness,
                    is_seen: hidden.is_seen,
                },
            );
        };
        let (ty, is_seen) = match self.as_open(&value) {
            Some(index) => (draft(left_open(owner, index, false)), hidden.is_seen),
            None => {
                let here = draft(word("type_at").apply(variable(DYN_CONTEXT))).apply(description(
                    &value,
                ));
                (draft(word("quoted")).apply(here), false)
            }
        };
        Ok(ty.let_in(
            PART_TYPE,
            self.draft_listed(bound, members, Subject::Part { is_seen })?,
        ))
    }

    /// Any but the hidden type, after the number of the witness that has it.
    fn subject_among(
        &self,
        subject: types::Subject,
        earlier: &[(usize, Value<'a>)],
    ) -> Result<Option<(usize, Value<'a>)>, Error> {
        let Some(owner) = subject.owner() else {
            return Ok(None);
        };
        for (number, bound) in earlier {
            if *number == owner
                && let Node::Built(HeadRef::Bound { of, .. }, given) = self.node(bound)
                && let Some(value) = given.values.get(subject.position_in(of))
            {
                return Ok(Some((owner, value.clone())));
            }
        }
        Err(Error::NoPlace)
    }

    /// It has only levels. `earlier` has each bound before it, with its witness's number.
    fn of_supertrait(
        &self,
        earlier: &[(usize, Value<'a>)],
        witness: usize,
        index: usize,
    ) -> Result<Arguments<'a>, Error> {
        for (number, bound) in earlier {
            if *number == witness
                && let Node::Built(HeadRef::Bound { of, .. }, given) = self.node(bound)
                && let Some(PartRef::Witness(it)) = of.parts().get(index)
            {
                let mut at = Arguments::none();
                at.levels = given.levels_of(it.ty);
                return Ok(at);
            }
        }
        Err(Error::NoPlace)
    }
}

fn draft_promises<'a>(
    table_trait: ItemId,
    bundled: usize,
    bounds: Vec<Draft<'a>>,
    futures: Draft<'a>,
) -> Draft<'a> {
    draft(word("some")).apply(Draft::record(vec![
        (
            String::from("trait"),
            draft(Term::Number(table_trait.to_bits()))
        ),
        (String::from("bundled"), draft(Term::Number(bundled as u64))),
        (String::from("bounds"), draft_list(bounds)),
        (String::from("awaited"), futures),
    ]))
}

fn supertraits_of(hiding: &Hiding<'_>, outer: usize) -> Term {
    let mut parts = Vec::new();
    for bound in &hiding.bounds {
        if let Route::Supertrait { witness, index } = bound.route
            && witness == outer
        {
            parts.push(Term::pair(
                Term::Number(index as u64),
                Term::Number(bound.witness as u64),
            ));
        }
    }
    for future in &hiding.futures() {
        if future.witness == outer {
            let (index, first) = (future.it.family.index() as u64, future.first as u64);
            parts.push(Term::pair(Term::Number(index), Term::Number(first)));
            parts.push(Term::pair(
                Term::Number(future.it.bounds.index() as u64),
                Term::Number(first.saturating_add(1)),
            ));
        }
    }
    list(parts)
}

fn awaited(hiding: &Hiding<'_>) -> Term {
    let mut all = Vec::new();
    for future in &hiding.futures() {
        let mut fields = Vec::new();
        for (name, value) in future.numbers() {
            fields.push((name, Term::Number(value)));
        }
        all.push(record(fields));
    }
    list(all)
}
