// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reading a `&dyn`. A function that borrows the static shows that each hidden type meets the `dyn`'s
//! bounds, as if it had made the table.

use super::named::NOT_NAMED;
use super::{NOT_WHOLE, Next, Reader, Readers, Reading, Values, parts_of, unzipped};
use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::relaxed::CallLifetimes;
use crate::terms::expr::{Expr, Exprs, Node};
use crate::terms::instances::{Instance, Type};
use base::ItemId;
use goals::Declared;
use mir::{Constant, TermIndex};
use types::Head;

const NOT_FOREVER: &str =
    "a constant or a static with a `dyn`, by an impl with a bound between lifetimes";

const STARRED: &str = "a constant or a static with a `dyn` whose method has starred clauses";

/// Values of a `&dyn`, which are read one after another.
#[derive(Drop)]
pub(super) struct Objects<'a> {
    ty: Type<'a>,
    object: Type<'a>,
    unread: Vec<Constant<'a>>,
    seen: Vec<(ItemId, TermIndex)>,
    /// The checker's `Hider` for each, with its law.
    hiders: Vec<Reading<'a>>,
}

impl<'a> Objects<'a> {
    pub(super) fn new(ty: &Type<'a>, object: &Type<'a>, unread: Vec<Constant<'a>>) -> Self {
        Objects {
            ty: ty.clone(),
            object: object.clone(),
            unread,
            seen: Vec::new(),
            hiders: Vec::new(),
        }
    }
}

/// The static that is being read.
#[derive(Drop)]
pub(super) struct Hiding<'a> {
    target: &'a Declared,
    hidden: Type<'a>,
    /// The witness, or a bundle of them, and its term.
    table: Type<'a>,
    term: TermIndex,
}

impl<'a> Builder<'a> {
    /// Goes on with the next target, if there is one.
    pub(super) fn read_objects(
        &mut self,
        walk: &mut Readers<'a>,
        mut objects: Objects<'a>,
    ) -> Result<Next<'a>, Unsupported> {
        walk.is_particular = true;
        let within = self.static_within(walk)?;
        let named = self.named_in(within.mir());
        while let Some(constant) = objects.unread.pop() {
            let Some((id, term)) = target_and_table(constant) else {
                return self.unsupported(NOT_WHOLE);
            };
            if objects.seen.contains(&(id, term)) {
                continue;
            }
            objects.seen.push((id, term));

            let Some(table) = named
                .get(term as usize)
                .cloned()
                .flatten()
                .or_else(|| self.table_of_pointer(within, term, &objects.object))
            else {
                return self.unsupported(NOT_NAMED);
            };
            let hidden = self.hidden_by(&table);
            let (target, initial) = self.enter_static(id, &mut walk.above)?;
            let value = Values::InTarget(target, hidden.clone(), vec![initial]);
            let hiding = Hiding {
                target,
                hidden,
                table,
                term,
            };
            return Ok(
                walk.fold
                    .after(vec![value], Reader::Objects(objects, hiding)),
            );
        }

        let (x, (hiders, laws)) = (self.exprs, unzipped(&objects.hiders));
        let named = [
            self.own_givens(),
            self.import(&within.declared().mir(), &[]),
            self.type_name(&objects.ty),
            x.call("object_name", &[self.object_term(&objects.object)?]),
            x.list(&hiders),
        ];
        Ok(
            walk.fold.value(Reading {
                reader: x.call("object_reader", &[x.list(&hiders)]),
                law: x.apply(
                    x.call("reads_object", &named),
                    &[x.pair(x.refl(), x.refl()), x.nested(&laws, x.unit())],
                ),
            }),
        )
    }

    fn hidden_by(&mut self, table: &Type<'a>) -> Type<'a> {
        match table.parts.first() {
            Some(first) if table.head == Head::DynTable => first.clone(),
            _ => self.normalized(&Instance::part_of(table, 0)),
        }
    }

    /// `read` has the one reading of the target.
    pub(super) fn add_hider(
        &mut self,
        walk: &mut Readers<'a>,
        objects: &mut Objects<'a>,
        it: &Hiding<'a>,
        read: &[Reading<'a>],
    ) -> Result<(), Unsupported> {
        walk.has_targets = true;
        walk.above.pop();
        self.calling.described = CallLifetimes::new(&[]);
        self.calling.described.are_alive = false;
        self.begin_callee();

        let (x, parts) = (self.exprs, (&it.hidden, &objects.object));
        let coerced = self.coerce((&it.hidden, false), parts, &it.table)?;
        if !self.calling.described.bounds.is_empty() || self.fixed_lifetimes() != x.list(&[]) {
            return self.unsupported(NOT_FOREVER);
        }
        if !self.carried_claims(parts, &it.table)?.is_empty() {
            return self.unsupported(STARRED);
        }
        self.calling.described = CallLifetimes::new(&[]);
        let kept = self.keeps_all(parts, &it.table, &[])?;
        walk.claims.has_tables = true;
        let (coercion, kept) = (forever(x, coerced.coercion), forever(x, kept));
        let claim = x.call("IsKept", &[coercion]);
        let meets = x.call(
            "is_coerced",
            &[
                self.own_givens(),
                coercion,
                x.nested(&[x.refl(), x.refl()], x.refl()),
                coerced.alike,
                forever(x, coerced.shown),
                walk.claims.add_shown(x, claim, kept),
            ],
        );

        let (mir, term) = (
            self.import(&it.target.mir(), &[]),
            x.add(Node::Number(it.term as u64)),
        );
        let within = self.import(&self.static_within(walk)?.declared().mir(), &[]);
        for reading in read {
            objects.hiders.push(Reading {
                reader: x.call("hider", &[within, mir, reading.reader, term]),
                law: x.value(&[
                    ("hidden", self.type_name(&it.hidden)),
                    ("is_available", x.refl()),
                    ("reads", reading.law),
                    ("is_witness", x.refl()),
                    ("meets", meets),
                ]),
            });
        }
        Ok(())
    }
}

/// A static's table is made outside any call, where each position is `'static`.
fn forever<'a>(x: &'a Exprs, term: Expr<'a>) -> Expr<'a> {
    x.given("regions", x.library("no_regions"), term)
}

fn target_and_table(pointer: Constant<'_>) -> Option<(ItemId, TermIndex)> {
    let (_, mut words) = parts_of(pointer)?;
    match (words.pop()?, words.pop()?) {
        (Constant::Table(term), Constant::Static(id, 0)) => Some((id, term)),
        _ => None,
    }
}
