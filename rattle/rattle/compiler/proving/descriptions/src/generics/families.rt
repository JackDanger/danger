// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a bound binds and asks for the bounds of an associated type that takes types. Each variable is a
//! function of the type's arguments. Nothing is asked of a marker or of a generic method.

ghost { from Rattle.descriptions.specs.Internal.Binders use AreAt, Grows, Reaches };
ghost { from RattleLemmas.Results use IfOk };

use super::assuming::{Job, Opened};
use super::{Assumed, Binder, Generics, ListLengths};
use crate::Error;
use crate::generics::picked::{is_generic_method, over_picked};
use crate::terms::{call, record, variable, word};
use crate::values::{Arguments, Node, Value};
use antt::Term;
use std::sync::Arc;
use types::{FamilyRef, ParameterRef, PartRef};

/// A family of the trait of `outer`, whose parameters are being bound.
#[derive(Drop)]
pub(super) struct Picking<'a> {
    outer: Arc<Opened<'a>>,
    family: FamilyRef<'a>,
    table: Value<'a>,
    /// How many types it takes, after the first.
    others: usize,
    /// How many binders there were before, and likewise for the lists.
    first: usize,
    lists: ListLengths,
    /// Those still to bind. The last is next.
    parameters: Vec<ParameterRef<'a>>,
    /// A value for each that is bound.
    own: Vec<Value<'a>>,
}

impl<'a> Picking<'a> {
    /// The trait's arguments, its witness, and then the parameters that are bound.
    fn at(&self) -> Arguments<'a> {
        let mut at = self.outer.inside.clone();
        at.values.extend_from_slice(&self.own);
        at
    }
}

/// A family at picked arguments.
#[derive(Drop)]
pub(super) struct AtPicked<'a> {
    /// How many types it takes, after the first.
    others: u64,
    own: Vec<(String, Binder<'a>)>,
    /// Its witness.
    root: Value<'a>,
    /// Each bound that has its variables already.
    earlier: Vec<String>,
}

impl<'a> Generics<'a> {
    pub(super) fn start_type_family(
        &mut self,
        outer: Arc<Opened<'a>>,
        family: FamilyRef<'a>,
        table: Value<'a>,
        others: usize,
    ) -> Result<Vec<Job<'a>>, Error>
        ensures {
            IfOk result
              λ it. Grows self.old self.new × AreAt (length self.old.binders) it
        }
    {
        let mut parameters = family.parameters();
        parameters.reverse();
        let lists = self.start_lists();
        self.pick_parameters(Picking {
            own: Vec::new(),
            first: self.binders.len(),
            lists,
            outer,
            family,
            table,
            others,
            parameters,
        })
    }

    pub(super) fn pick_parameters(
        &mut self,
        mut picking: Picking<'a>,
    ) -> Result<Vec<Job<'a>>, Error>
        requires { Reaches picking.first self.old }
        ensures jobs {
            IfOk result
              λ it. Reaches picking.first self.new × AreAt picking.first it
        }
        ensures inherited { self.new.inherited ≡ self.old.inherited }
    {
        while let Some(parameter) = picking.parameters.pop() {
            match parameter {
                ParameterRef::Type(name) => {
                    let ty = self.bind_type(format!("this-{name}"), true);
                    picking.own.push(ty);
                }
                ParameterRef::Witness(bound) => {
                    let (witness, mut jobs) = self.open(
                        bound,
                        &picking.at(),
                        &[],
                        picking.outer.deeper.unrelated(),
                    )?;
                    picking.own.push(witness);
                    jobs.push(Job::PickParameters(picking));
                    return Ok(jobs);
                }
                ParameterRef::Const(_) => return Err(Error::NotDescribedYet),
            }
        }
        self.assume_type_family_bounds(picking)
    }

    fn assume_type_family_bounds(&mut self, picking: Picking<'a>) -> Result<Vec<Job<'a>>, Error>
        requires { Reaches picking.first self.old }
        ensures jobs {
            IfOk result
              λ it. Reaches picking.first self.new × AreAt picking.first it
        }
        ensures inherited { self.new.inherited ≡ self.old.inherited }
    {
        let (family, outer) = (picking.family, &picking.outer);
        let own = self.binders.split_off(picking.first);
        let root = self.values.root(&picking.table, &picking.own)?;
        let mut at = picking.at();
        at.values.push(root.clone());

        // The family with the type comes just before the one with its bounds.
        let (before, name) = (family.index().saturating_sub(1), family.get().item().name());
        let if_fixed = format!(
            "{}-{}",
            self.name_for(&outer.subject),
            name.strip_suffix("-bounds").unwrap_or(name)
        );
        let open = self.values.name_of_family(&outer.witness, before as usize);
        self.family_name = Some(open.unwrap_or(if_fixed));
        let mut jobs = Vec::new();
        for part in family.as_trait().parts() {
            if let PartRef::Witness(bound) = part {
                jobs.push(Job::AddBound(root.clone(), bound, at.clone(), outer.deeper));
            }
        }

        let picked = AtPicked {
            others: picking.others as u64,
            own,
            root,
            earlier: Vec::new(),
        };
        jobs.push(Job::AskTypeFamily(picking, picked));
        Ok(jobs)
    }

    pub(super) fn ask_type_family(
        &mut self,
        picking: &Picking<'a>,
        mut picked: AtPicked<'a>,
    ) -> Result<(), Error>
        requires { Reaches picking.now.first self.old }
        ensures reaches { Reaches picking.now.first self.new }
        ensures inherited { self.new.inherited ≡ self.old.inherited }
    {
        let (first, table, outer) = (picking.first, &picking.table, &picking.outer.witness);
        self.family_name = None;
        if self.passed_over.iter().any(|position| *position >= first) {
            return Err(Error::NotDescribedYet);
        }

        for (name, binder) in self.binders.split_off(first) {
            match binder {
                Binder::Bound {
                    binds: 0,
                    assumed,
                    ..
                } => self.ask_bound(&mut picked, name, &assumed, outer)?,
                Binder::Life | Binder::Fixed | Binder::Marked(..) | Binder::ForAnyPicked(..) => {}
                _ => return Err(Error::NotDescribedYet),
            }
        }

        let is_family = word("being_a_family").apply(self.values.in_mir(table)?);
        self.add_where(word("where_met").apply(is_family));

        let applied = call(
            word("table_for"),
            vec![self.values.in_mir(table)?, self.passed(&picking.own)?],
        );
        let parts = self.values.parts_in_mir(&picked.root)?;
        self.ask_parts(&picked, applied, parts)?;
        self.ask_token(picked.others, table, outer);
        self.truncate_lists(picking.lists);
        Ok(())
    }

    /// A family of witnesses has no type, and so no token.
    fn ask_token(&mut self, others: u64, table: &Value<'a>, outer: &Value<'a>)
        ensures { Grows self.old self.new }
    {
        if let Node::Bound(_, _, parts) = table.as_added()
            && let Some(ty) = parts.get(1)
            && let Node::Type(name) = ty.as_added()
        {
            let chosen = format!("{name}-chosen");
            let of_it = |rule: &str| call(
                word(rule),
                vec![Term::Number(others), variable(&chosen)],
            );
            self.binders.push((
                String::from("_"),
                Binder::ForAnyPicked(outer.clone(), of_it("being_a_live_family")),
            ));
            self.add_where(word("where_met").apply(of_it("living_with_arguments")));
        }
    }

    fn ask_bound(
        &mut self,
        picked: &mut AtPicked<'a>,
        name: String,
        assumed: &Assumed<'a>,
        outer: &Value<'a>,
    ) -> Result<(), Error>
        ensures { Grows self.old self.new }
    {
        let (of, witness) = (assumed.of, &assumed.witness);

        let members = Term::project(assumed.cite(&mut self.values, "")?, "Members");
        let members = call(
            word("FamilyMembers"),
            vec![
                Term::Number(picked.others),
                self.at_picked(picked, members)?,
            ],
        );
        self.binders.push((
            format!("{name}-witness"),
            Binder::InHeader(word("FamilyWitness")),
        ));
        self.binders.push((name.clone(), Binder::InHeader(members)));
        picked.earlier.push(name.clone());

        let (in_mir, parts) = (
            self.values.in_mir(witness)?,
            self.values.parts_in_mir(witness)?,
        );
        self.ask_parts(picked, in_mir, parts)?;

        for (index, it) in of.methods().iter().enumerate() {
            if is_generic_method(it.item()) {
                continue;
            }
            let method = record(vec![
                ("given", self.given(&picked.own, false, true)?),
                ("witness", self.values.in_mir(witness)?),
                (
                    "method",
                    call(
                        word("method_of"),
                        vec![
                            assumed.cite(&mut self.values, "")?,
                            self.values.members(witness)?,
                            Term::Number(index as u64)
                        ]
                    )
                ),
            ]);
            let ty = call(
                word("MayBeGiven"),
                vec![
                    Term::Number(of.item().id().to_bits()),
                    Term::Number(index as u64),
                    self.at_picked(picked, method)?,
                ],
            );

            let law = format!("{name}-{}-given", it.item().name());
            let asked = word("having_method").apply(variable(&law));
            self.binders.push((law, Binder::InHeader(ty)));
            self.binders.push((
                String::from("_"),
                Binder::ForAnyPicked(outer.clone(), asked),
            ));
        }
        Ok(())
    }

    fn ask_parts(&mut self, picked: &AtPicked<'a>, witness: Term, parts: Term) -> Result<(), Error>
        ensures { Grows self.old self.new }
    {
        let asked = record(vec![
            ("given", self.given(&picked.own, false, false)?),
            ("witness", witness),
            ("parts", parts),
        ]);
        let has_them = word("having_parts").apply(self.at_picked(picked, asked)?);
        self.add_where(word("where_met").apply(has_them));
        Ok(())
    }

    /// In the body, the earlier bounds' variables are at the picked arguments. No such bound has a hidden lifetime.
    fn at_picked(&mut self, picked: &AtPicked<'a>, body: Term) -> Result<Term, Error>
        ensures { Grows self.old self.new }
    {
        let mut names = self.picked_names(&picked.own)?;
        let witnesses = picked
            .own
            .iter()
            .filter(|it| matches!(it.1, Binder::Bound { .. }))
            .count();

        for name in &picked.earlier {
            let (witness, others) = (format!("{name}-witness"), picked.others);
            let in_mir = call(
                word("witness_for"),
                vec![
                    variable(&witness),
                    Term::Number(others),
                    Term::Number(witnesses as u64),
                    variable("this-picked"),
                ],
            );
            let mut members = Term::project(variable(name), "at");
            for part in ["values_in", "decoders_in"] {
                let types = call(
                    word("first_types"),
                    vec![Term::Number(others), variable("this-picked")],
                );
                members = members.apply(call(word(part), vec![Term::Number(others), types]));
            }

            names.push((witness, in_mir));
            names.push((name.clone(), members));
        }
        Ok(over_picked(names, body))
    }
}
