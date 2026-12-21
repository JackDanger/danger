// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Associated types that take types: using what a bound says of one, and showing that of an impl.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::{Called, Need};
use crate::callees::generic::GivenTo;
use crate::callees::relaxed::Span;
use crate::callees::showing::{Goal, Next, Showing};
use crate::handles::Ty;
use crate::items::Member;
use crate::terms::expr::{Expr, count};
use crate::terms::forms::{Form, lang_of};
use crate::terms::instances::{Instance, Type};
use crate::terms::refusals::Flaw;
use crate::walks::Preorder;
use statements::{Constraint, OfFamily, Terms, Value};
use types::{FAMILY_TYPE, Head, LangItem};

const WRAPS_A_BOUNDS: &str = "passing on an impl whose generic associated type wraps a bound's";

/// An `OfFamily`, at some arguments.
#[derive(Clone, Drop)]
enum Holds<'a> {
    TakesArguments,
    Parts(Type<'a>),
    Method(Type<'a>, Member<'a>),
    Lasts,
    LivesWithArguments,
}

/// A family at some arguments.
#[derive(Drop)]
struct Root<'a> {
    family_index: u32,
    witness: Type<'a>,
    /// The witness that has the family.
    outer: Type<'a>,
    given: Vec<(Need<'a>, Span<'a>)>,
    /// Those of its type arguments, which a method is given too.
    tokens: Vec<Need<'a>>,
    holds: Vec<Holds<'a>>,
}

impl<'a> Root<'a> {
    fn given_to_method(&self, span: Span<'a>) -> Vec<(Need<'a>, Span<'a>)> {
        let mut all = Vec::new();
        for (need, _) in &self.given {
            all.push((need.clone(), span));
        }
        for need in &self.tokens {
            all.push((need.clone(), span));
        }
        all
    }
}

/// A part of a witness that comes from a root, which waits for the parts that the root is given.
#[derive(Drop)]
pub(crate) struct PartOfRoot<'a> {
    root: Root<'a>,
    witness: Type<'a>,
    index: u32,
    in_mir: Expr<'a>,
}

/// A method of a witness that comes from a root.
#[derive(Clone, Copy)]
pub(crate) struct MethodOfRoot<'a> {
    /// It takes the proof of the goal that comes with it.
    pub(crate) rule: Expr<'a>,
    /// The logic's `IsGiven`.
    pub(crate) law: Expr<'a>,
    pub(crate) picked: Expr<'a>,
}

impl<'a> Builder<'a> {
    /// The `Head::Apply` with types that this is or comes from.
    pub(crate) fn root_of(&self, mut ty: &Type<'a>) -> Option<Type<'a>> {
        while let Form::Part(_, whole) = ty.form() {
            ty = whole;
        }
        if matches!(ty.head, Head::Apply(_)) && ty.parts.len() > 1 {
            Some(ty.clone())
        } else {
            None
        }
    }

    fn root(&mut self, witness: &Type<'a>) -> Option<Root<'a>> {
        let (own, Form::Apply(_, outer_type)) = (self.itself(), witness.form()) else {
            return None;
        };
        let (mut terms, value, variables) = self.in_own_scope(witness).ok()?;
        let (family, outer, mut types) = self.tried(terms.scope.arguments_of_root(&value))?;
        let mut root = Root {
            family_index: family.index(),
            witness: witness.clone(),
            outer: outer_type.clone(),
            given: Vec::new(),
            tokens: Vec::new(),
            holds: Vec::new(),
        };

        for argument in statements::take_from(&mut types, family.type_count()) {
            let subject = self.tried(terms.scope.part(&argument, 0))?;
            for constraint in self.tried(terms.given_by(&argument))? {
                let need = match constraint {
                    Constraint::IsCopy(it, _) => Need::IsCopy(self.translate(
                        &mut terms, &it, &own, &variables,
                    )),
                    Constraint::IsUnpin(it, _) => Need::IsUnpin(self.translate(
                        &mut terms, &it, &own, &variables,
                    )),
                    Constraint::IsMarked(is_sync, it, _) => Need::IsMarked(
                        is_sync,
                        self.translate(&mut terms, &it, &own, &variables),
                    ),
                    Constraint::Part(it, index) => Need::Part(
                        self.translate(&mut terms, &it, &own, &variables),
                        index,
                    ),
                    Constraint::Constant(it, constant) => Need::Constant(
                        self.translate(&mut terms, &it, &own, &variables),
                        constant,
                    ),
                    Constraint::Method(it, index, method) => Need::Method(
                        self.fitted_value(&mut terms, &it, &subject, &variables)?,
                        Member::new(index, method),
                    ),
                    _ => return None,
                };
                root.given.push((need, Span::TheCall));
            }
        }

        for argument in &types {
            root.tokens.push(Need::TypeLives(self.translate(
                &mut terms, argument, &own, &variables,
            )));
        }

        // A family of witnesses follows that of the types.
        let index = family.index().checked_sub(!family.has_type() as u32);
        let of_type = terms
            .scope
            .type_family(&outer, self.found(index, Flaw::NoSlot).ok()?)?;
        let with_type = self.tried(terms.scope.root(&of_type, &types))?;
        let ty = self.tried(terms.scope.part(&with_type, FAMILY_TYPE))?;
        for holds in self.tried(terms.of_family(&value))? {
            root.holds.push(match holds {
                OfFamily::TakesArguments => Holds::TakesArguments,
                OfFamily::Lasts => Holds::Lasts,
                OfFamily::LivesWithArguments => Holds::LivesWithArguments,
                OfFamily::Parts(it) => Holds::Parts(self.translate(
                    &mut terms, &it, &own, &variables,
                )),
                OfFamily::Method(it, index, method) => Holds::Method(
                    self.fitted_value(&mut terms, &it, &ty, &variables)?,
                    Member::new(index, method),
                ),
            });
        }
        Some(root)
    }

    /// The root that this is or comes from.
    fn root_under(&mut self, witness: &Type<'a>) -> Option<Root<'a>> {
        let applied = self.root_of(witness)?;
        self.root(&applied)
    }

    /// The trait solver's witnesses have no lifetimes. This gives one those of `ty`, if that is its `Self`.
    fn fitted_value(
        &mut self,
        terms: &mut Terms<'a>,
        value: &Value<'a>,
        ty: &Value<'a>,
        variables: &[Expr<'a>],
    ) -> Option<Type<'a>> {
        let (own, subject) = (self.itself(), self.tried(terms.scope.part(value, 0))?);
        let (witness, self_type) = (
            self.translate(terms, value, &own, variables),
            self.translate(terms, ty, &own, variables),
        );
        Some(if subject.is_same_type(ty) {
            self.fitted(&witness, &[self_type])
        } else {
            witness
        })
    }

    // Using one

    /// The function's own constraint that says this of a root, with its position.
    fn constraint_in_family(
        &mut self,
        root: &Root<'a>,
        wanted: &Holds<'a>,
    ) -> Option<(Expr<'a>, Constraint<'a>)> {
        let position = count(self.position_in_family(root, wanted)?);

        let (outer, index) = (&root.outer, root.family_index);
        self.own_constraint(&match wanted {
            Holds::Method(..) | Holds::Lasts => Need::FamilyMethod(outer.clone(), index, position),
            _ => Need::FamilyFact(outer.clone(), index, position),
        })
    }

    /// For a type that comes from a root: the logic's `LivesWithArguments`, and the tokens that it takes.
    pub(crate) fn tokens_of_family(&mut self, ty: &Type<'a>) -> Option<(Expr<'a>, Vec<Need<'a>>)> {
        let (x, root) = (self.exprs, self.root_under(ty)?);
        let (fact, _) = self.constraint_in_family(&root, &Holds::LivesWithArguments)?;
        let position = count(self.position_in_family(&root, &Holds::Lasts)?);

        let mut needs = vec![Need::FamilyMethod(
            root.outer.clone(),
            root.family_index,
            position
        )];
        let taken = self.in_own_scope(ty).ok()?.1.others().len();
        for argument in root.witness.after_first_part().iter().take(taken) {
            needs.push(Need::TypeLives(argument.clone()));
        }
        let premises = x.field(x.the("entry"), "premises");
        Some((x.lowered(x.call("own_fact", &[premises, fact])), needs))
    }

    fn position_in_family(&self, root: &Root<'a>, wanted: &Holds<'a>) -> Option<usize> {
        for (position, holds) in root.holds.iter().enumerate() {
            let is_same = match (holds, wanted) {
                (Holds::TakesArguments, Holds::TakesArguments)
                | (Holds::Lasts, Holds::Lasts)
                | (Holds::LivesWithArguments, Holds::LivesWithArguments) => true,
                (Holds::Parts(one), Holds::Parts(other)) => self.is_same_type(one, other),
                (Holds::Method(one, i), Holds::Method(other, j)) => {
                    i.index == j.index && self.is_same_type(one, other)
                }
                _ => false,
            };
            if is_same {
                return Some(position);
            }
        }
        None
    }

    /// The logic's `Picked` for a root, and the `IsGiven` of a method if one is named.
    fn picked_for(
        &self,
        root: &Type<'a>,
        method: Option<(Type<'a>, u32)>,
    ) -> Option<(Expr<'a>, Option<Expr<'a>>)> {
        let (mut terms, value, mut variables) = self.in_own_scope(root).ok()?;
        let picked = self.import(&self.tried(terms.picking_root(&value))?, &variables);

        let Some((witness, index)) = method else {
            return Some((picked, None));
        };
        let value = self.evaluate(&mut terms, &witness, &mut variables).ok()?;
        Some((
            picked,
            Some(self.import(&self.tried(terms.law_of(&value, index))?, &variables)),
        ))
    }

    /// Adds the MIR terms that a root or one of its parts has, each with its value and the proof of that from `premises`.
    pub(crate) fn add_family_terms(
        &mut self,
        in_table: Ty<'a>,
        ty: &Type<'a>,
        found: &mut Vec<(u32, Expr<'a>, Expr<'a>)>,
    ) -> Option<()> {
        if !in_table.can_be_named() {
            return None;
        }
        let (term, premises) = (self.term_of(in_table).ok()?, self.exprs.the("premises"));
        let proof = match ty.form() {
            Form::Part(index, whole) => self.show_part(whole, *index, premises).ok()?,
            Form::Apply(index, whole) => {
                let table = self.part_of_witness(whole, *index);
                found.push((
                    in_table.family_of(term)?,
                    self.concrete(&table),
                    self.show_part(whole, *index, premises).ok()?,
                ));
                self.takes_arguments(ty, premises)?
            }
            _ => return None,
        };
        Some(found.push((term, self.concrete(ty), proof)))
    }

    fn takes_arguments(&mut self, witness: &Type<'a>, premises: Expr<'a>) -> Option<Expr<'a>> {
        let root = self.root(witness)?;
        let (position, _) = self.constraint_in_family(&root, &Holds::TakesArguments)?;

        let (mut terms, mut variables) = (self.terms(), self.first_variables());
        let own = self
            .evaluate_all(
                &mut terms,
                &[],
                &[],
                witness.after_first_part(),
                &mut variables,
            )
            .ok()?;
        let fact = self.exprs.call("own_fact", &[premises, position]);
        Some(
            self.exprs.apply(
                self.exprs.lowered(fact),
                &[self.import(&self.tried(terms.generic_args(&own))?, &variables)],
            ),
        )
    }

    /// With the parts that it waits for.
    pub(crate) fn part_of_root(
        &mut self,
        witness: &Type<'a>,
        index: u32,
        in_mir: Expr<'a>,
    ) -> Option<(PartOfRoot<'a>, Vec<(Type<'a>, u32)>)> {
        let (root, mut given) = (self.root_under(witness)?, Vec::new());
        for (need, _) in &root.given {
            if let Need::Part(inner, part) = need {
                given.push((inner.clone(), *part));
            }
        }
        let part = PartOfRoot {
            root,
            witness: witness.clone(),
            index,
            in_mir,
        };
        Some((part, given))
    }

    /// The logic's `PartIs`, from the proofs of those.
    pub(crate) fn show_part_of_root(
        &mut self,
        of: &PartOfRoot<'a>,
        given: &[Expr<'a>],
        premises: Expr<'a>,
    ) -> Option<Expr<'a>> {
        let (x, witness, index, applied) = (self.exprs, &of.witness, of.index, &of.root.witness);
        let (position, picked) = (
            self.constraint_in_family(&of.root, &Holds::Parts(witness.clone()))?
                .0,
            self.picked_for(applied, None)?.0,
        );
        let all = x.apply(
            x.lowered(x.call("own_fact", &[premises, position])),
            &[x.call("in_mir", &[picked]), x.nested(given, x.unit())],
        );
        let proof = self.nth_part(
            all,
            self.stated_parts(witness)?
                .iter()
                .position(|it| *it == index)?,
        );

        // That is about stand-ins for the arguments.
        let written = self.part_of_witness(witness, index);
        let part = self.normalized(&written);
        let (mut terms, value, mut variables) = self.in_own_scope(&part).ok()?;
        let at = self.evaluate(&mut terms, applied, &mut variables).ok()?;
        Some(match &self.tried(terms.from_stand_ins(&value, &at))? {
            Some(path) => x.call(
                "part_is_also",
                &[
                    self.concrete(witness),
                    of.in_mir,
                    self.import(path, &variables),
                    proof,
                ],
            ),
            None => proof,
        })
    }

    fn stated_parts(&self, witness: &Type<'a>) -> Option<Vec<u32>> {
        let (mut terms, value, _) = self.in_own_scope(witness).ok()?;
        self.tried(terms.stated_parts(&value))
    }

    /// From the logic's `PartsHold` or `AllOf`.
    pub(crate) fn nth_part(&self, mut all: Expr<'a>, position: usize) -> Expr<'a> {
        for _ in 0..position {
            all = self.exprs.field(all, "1");
        }
        self.exprs.field(all, "0")
    }

    pub(crate) fn method_of_family(
        &mut self,
        witness: &Type<'a>,
        member: Member<'a>,
        span: Span<'a>,
    ) -> Result<(Goal<'a>, MethodOfRoot<'a>), Unsupported> {
        if self.is_total() {
            return self.unsupported(
                "a method of a generic associated type's bound, in a function that has to end",
            );
        }
        self.rule_out_debts();
        let x = self.exprs;
        let Some(root) = self.root_under(witness) else {
            return self.unsupported("these arguments of a generic associated type");
        };
        let (Some((position, constraint)), Some((picked, Some(law)))) = (
            self.constraint_in_family(&root, &Holds::Method(witness.clone(), member)),
            self.picked_for(&root.witness, Some((witness.clone(), member.index))),
        ) else {
            return self.unsupported("this method of a generic associated type's bound");
        };

        self.check_erased(&root.witness.parts)?;

        let rule = self.family_rule(&[law, picked, self.never_total(), x.refl()], span)?;
        let own = self.show_own(position, &constraint, span)?;

        Ok((
            Goal::WithGiven(
                own,
                GivenTo::Family,
                root.given_to_method(span),
                Vec::new(),
                Vec::new(),
            ),
            MethodOfRoot { rule, law, picked },
        ))
    }

    fn family_rule(
        &mut self,
        arguments: &[Expr<'a>],
        span: Span<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, Span::Throughout(shorter)) = (self.exprs, span) else {
            return Ok(self.exprs.call("method_of_family", arguments));
        };
        if self.openings.current().is_some() {
            return self.unsupported(
                "lending a generic associated type's bound in a call that opens a `dyn`",
            );
        }
        let Ok(within) = self.span_bound(shorter, self.bounds_lifetime()) else {
            return self.unsupported(
                "a generic associated type's bound that has to outlast the call",
            );
        };
        Ok(x.apply(x.call("family_throughout", arguments), &[within]))
    }

    /// Its `CalleeMeaning`.
    pub(crate) fn family_meaning(
        &mut self,
        called: &Called<'a>,
        witness: &Type<'a>,
        member: Member<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, (goal, method)) = (
            self.exprs,
            self.method_of_family(witness, member, Span::TheCall)?,
        );
        let shown = x.apply(method.rule, &[self.show_goal(goal)?]);
        Ok(x.call(
            "family_callee",
            &[
                self.own_givens(),
                method.law,
                x.function(&["regions"], method.picked),
                self.picked(called),
                self.positions(called),
                self.fixed_lifetimes(),
                x.list(&self.calling.described.bounds),
                x.function(&["regions", "during", "lasts", "outlive"], shown),
            ],
        ))
    }

    // Showing one

    /// What is at this position among all that holds of an impl's family.
    pub(crate) fn show_family(
        &mut self,
        outer: &Type<'a>,
        index: u32,
        position: u32,
        span: Span<'a>,
    ) -> Showing<'a> {
        let (x, (mut terms, value, _)) = (self.exprs, self.in_own_scope(outer)?);
        let Some(of) = terms.scope.type_family(&value, index) else {
            return self.unsupported("this generic associated type");
        };

        let (variable, own) = self.begin_picking(of.family.item(), outer);
        let applied = Instance::applied(outer, index, &[], &own);
        let Some(root) = self.root(&applied) else {
            return self.unsupported("this generic associated type");
        };

        let holds = self.found(
            root.holds.get(position as usize).cloned(),
            Flaw::NoConstraint,
        )?;
        let proof = match &holds {
            Holds::TakesArguments => x.call("has_that_fact", &[x.constantly(x.refl())]),
            Holds::Lasts | Holds::LivesWithArguments => {
                let ty = self.normalized(&self.part_of_witness(&applied, FAMILY_TYPE));
                if self.mentions_root(&ty) {
                    return self.unsupported(WRAPS_A_BOUNDS);
                }
                let (marked, picked) = (self.with_marks(&ty, &own)?, x.text(variable.name));
                self.calling.picking.pop();
                return Ok(match holds {
                    Holds::Lasts => self.lasts_without_arguments(&picked, &marked, span),
                    _ => Next::Shown(self.lives_with_arguments(
                        &picked,
                        &marked,
                        of.family.type_count(),
                    )),
                });
            }
            Holds::Parts(witness) => {
                let each = self.parts_of_impl(&root, witness)?;
                let at_stand_ins = x.given(
                    &x.text(variable.name),
                    x.call("stand_ins", &[x.the("mir")]),
                    each,
                );
                x.call(
                    "has_that_fact",
                    &[x.function(&["mir", "given"], at_stand_ins)],
                )
            }
            Holds::Method(witness, method) if self.is_given(&root, witness, *method) => x.call(
                "method_is_given",
                &[x.unit(), x.refl()],
            ),
            Holds::Method(witness, method) => {
                let (Some(found), false) = (
                    self.method_of(witness, *method),
                    self.is_assumed(witness) || self.has_own_lifetime(witness),
                ) else {
                    return self.unsupported(
                        "a generic associated type whose bound comes from the impl's own, or has a lifetime",
                    );
                };
                self.check_signature(found.function, *method)?;
                let how = (GivenTo::Family, self.exprs.refl());
                return self.by_impl_method(
                    &found,
                    (variable, self.exprs.library("none")),
                    root.given_to_method(Span::TheCall),
                    span,
                    how,
                    None,
                );
            }
        };
        self.calling.picking.pop();
        Ok(Next::Shown(proof))
    }

    fn is_given(&self, root: &Root<'a>, witness: &Type<'a>, method: Member<'a>) -> bool {
        let need = Need::Method(witness.clone(), method);
        for (given, _) in &root.given {
            if self.is_same_need(given, &need) {
                return true;
            }
        }
        false
    }

    fn has_own_lifetime(&self, witness: &Type<'a>) -> bool {
        let Ok((mut terms, value, _)) = self.in_own_scope(witness) else {
            return false;
        };
        matches!(self.stated(terms.lends(&value)), Ok(true))
            && !matches!(&self.hidden_parts(witness), Ok(parts) if self.are_static(parts))
    }

    /// From `given`.
    fn parts_of_impl(
        &mut self,
        root: &Root<'a>,
        witness: &Type<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, mut given, mut each) = (self.exprs, Vec::new(), Vec::new());
        for (need, _) in &root.given {
            if let Need::Part(..) = need {
                given.push((need.clone(), self.nth_part(x.the("given"), given.len())));
            }
        }

        for index in self.stated_parts(witness).unwrap_or(Vec::new()) {
            let part = self.resolved_part(witness, index);
            if self.mentions_root(&part) || self.holds_family_at_lifetimes(&part) {
                return self.unsupported(WRAPS_A_BOUNDS);
            }
            each.push(self.show_part_given(witness, index, self.premises(), &given)?);
        }
        Ok(x.nested(&each, x.unit()))
    }

    /// Whether its MIR form has a bound's type at a lifetime, where an impl has it at `'static`.
    fn holds_family_at_lifetimes(&self, ty: &Type<'a>) -> bool {
        let mut walk = Preorder::of(ty);
        while let Some(it) = walk.next() {
            if self.is_assumed(it) && self.varies_in_mir(it) {
                return true;
            }
            // MIR doesn't say what a pointer points to, or what a `dyn`'s bounds are.
            if !matches!(
                it.head,
                Head::Reference(_) | Head::Pointer { .. } | Head::Function { .. } | Head::Dyn
            ) && !matches!(lang_of(it.named), Some(LangItem::NonNull | LangItem::Table))
            {
                walk.enter(&it.parts);
            }
        }
        false
    }

    fn mentions_root(&self, ty: &Type<'a>) -> bool {
        let mut walk = Preorder::of(ty);
        while let Some(it) = walk.next() {
            if self.root_of(it).is_some() {
                return true;
            }
            walk.enter(&it.parts);
        }
        false
    }
}
