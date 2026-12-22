// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The goals of proofs by hand, and their place in the certificate.

use super::Hand;
use crate::Role;
use crate::builder::Builder;
use crate::ownership::values::listed_at;
use crate::terms::expr::{Braces, Expr, Node, count};

impl<'a> Builder<'a> {
    /// Gives the tables' `starring`.
    pub(crate) fn add_rest_rows(
        &self,
        infos: &mut Vec<Expr<'a>>,
        types: &mut Vec<Expr<'a>>,
        laws: &mut Vec<Expr<'a>>,
    ) -> Expr<'a> {
        let x = self.exprs;
        for (number, formula) in &self.resources.hands.rests {
            x.fill(*number, x.number(count(infos.len())));
            infos.push(x.call("unnamed_type", &[x.list(&[])]));
            types.push(x.call("resource_meaning", &[*formula]));
            laws.push(x.call("rest_laws", &[*formula]));
        }
        let Some((on_entry, on_return)) = self.resources.hands.own_rests else {
            return self.import(&quote::none(), &[]);
        };
        x.call(
            "some",
            &[x.value(&[
                ("variable", self.rest_variable()),
                ("on_entry", x.at(on_entry)),
                ("on_return", x.at(on_return)),
                ("is_debts", x.truth(false)),
            ])],
        )
    }

    /// Declares the claims and each goal. Gives the certificate's `hands` and `hand_proofs`.
    pub(crate) fn declare_hands(
        &mut self,
        tables: Expr<'a>,
        types: Expr<'a>,
        callees: Expr<'a>,
    ) -> (Expr<'a>, Expr<'a>) {
        let x = self.exprs;
        let (clauses, calls) = (self.declare_hand_list(), self.declare_starred_calls());
        let mut scene = x.call("scene_of", &[x.the("entry"), tables, types, callees]);
        self.declare_starred_goals(scene);
        if !calls.is_empty() {
            let listed = x.call("all_starred_clauses", &[x.list(&calls)]);
            scene = x.call("with_ghost_calls", &[scene, listed]);
        }

        let scene = self.declare_scene(x.call("with_hands", &[scene, clauses]));
        (clauses, self.declare_hand_goals(scene))
    }

    pub(super) fn declare_hand_list(&mut self) -> Expr<'a> {
        let x = self.exprs;
        self.declare_inner(
            "hands",
            Role::Abbreviation,
            x.library("HandClauses"),
            x.list(&self.resources.hands.clauses),
        )
    }

    pub(super) fn declare_scene(&mut self, scene: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        let scene = self.declare_inner("scene", Role::Abbreviation, x.library("Scene"), scene);
        self.declare_claims_of(scene);
        scene
    }

    pub(super) fn declare_claims_of(&mut self, scene: Expr<'a>) {
        let x = self.exprs;
        self.declare_inner(
            "claims",
            Role::Abbreviation,
            x.library("Claims"),
            x.field(scene, "claims"),
        );
    }

    pub(crate) fn declare_hand_goal(&mut self, name: &str, claim: Expr<'a>) {
        let (goal, _) = self.over_openings("goal", claim, claim);
        self.declare_at_entry(
            self.written_name(&format!("{name}-goal")),
            Role::Abbreviation,
            self.exprs.library("HandClaim"),
            goal,
        );
    }

    /// Gives their proofs.
    pub(super) fn declare_hand_goals(&mut self, scene: Expr<'a>) -> Expr<'a> {
        let (x, entry, mut proofs) = (self.exprs, self.exprs.the("entry"), Vec::new());
        for hand in &self.resources.hands.all.clone() {
            if hand.site != self.openings.here() {
                continue;
            } else if let Some(proof) = hand.proof {
                proofs.push(proof);
                continue;
            }

            let (mut goal, mut proof) = (
                x.call("HandLaw", &[scene, x.number(count(proofs.len()))]),
                self.hand_proof(&hand.name),
            );
            if self.is_starred() {
                goal = x.arrow(x.call("PassedScalars", &[entry]), goal);
                proof = x.apply(proof, &[x.the("scalars")]);
            }
            self.declare_hand_goal(&hand.name, goal);
            self.declare_views(hand, x.call("Handed", &[scene]));
            proofs.push(proof);
        }
        x.nested(&proofs, x.unit())
    }

    fn declare_views(&mut self, hand: &Hand<'a>, handed_type: Expr<'a>) {
        let (x, handed) = (self.exprs, self.exprs.the("handed"));
        let (old, mut types, mut values) = (x.field(handed, "models"), Vec::new(), Vec::new());
        for (position, it) in hand.inputs.iter().enumerate() {
            types.push((x.fresh(&it.name), x.library("HandedVariable")));
            values.push((
                x.common(&it.name),
                x.call(
                    "handed_variable",
                    &[
                        handed,
                        self.local(it.variable),
                        listed_at(x, old, count(position)),
                    ],
                ),
            ));
        }
        let ty = x.arrow(handed_type, x.record(Braces::Product, &types));
        self.declare_view(
            &format!("{}-before", hand.name),
            ty,
            x.function(&["handed"], x.record(Braces::Value, &values)),
        );

        let (mut changed, mut models, mut locals) = (
            Vec::new(),
            Vec::new(),
            x.field(handed, "values"),
        );
        for it in &hand.outputs {
            let given = x.field(x.the("changed"), &it.name);
            if let Some(input) = it.same_as {
                models.push(listed_at(x, old, input));
            } else if !it.is_full {
                models.push(self.models_of(&[]));
            } else if self.is_in_local(it.variable) {
                changed.push((x.fresh(&it.name), x.library("ModelAndValue")));
                models.push(x.field(given, "0"));
                locals = x.call(
                    "with_handed",
                    &[self.local(it.variable), x.field(given, "1"), locals],
                );
            } else {
                changed.push((x.fresh(&it.name), x.library("Model")));
                models.push(given);
            }
        }
        if self.has_rest() {
            models.push(x.given("old", old, hand.rest_model));
        }

        let ty = x.arrow(
            handed_type,
            x.arrow(x.record(Braces::Product, &changed), x.library("HandedBack")),
        );
        self.declare_view(
            &format!("{}-after", hand.name),
            ty,
            x.function(
                &["handed", "changed"],
                x.pair(self.models_of(&models), locals),
            ),
        );
    }

    fn declare_view(&mut self, suffix: &str, own_type: Expr<'a>, own: Expr<'a>) {
        let (ty, body) = self.over_openings("view", own_type, own);
        self.declare_at_entry(self.written_name(suffix), Role::Abbreviation, ty, body);
    }

    /// Of every proof that the author writes in the logic.
    pub(crate) fn hand_names(&self) -> Vec<String> {
        let mut names: Vec<String> = self
            .resources
            .hands
            .all
            .iter()
            .filter(|it| it.proof.is_none())
            .map(|it| it.name.clone())
            .collect();
        names.extend(self.resources.starred_calls.names());
        names
    }

    /// Those that this function's lemma takes.
    fn own_hand_names(&self) -> Vec<String> {
        if self.has_the_body() {
            self.hand_names()
        } else {
            Vec::new()
        }
    }

    /// Makes a definition under the entry also take the author's proofs.
    pub(crate) fn over_hand_proofs(
        &self,
        mut ty: Expr<'a>,
        mut body: Expr<'a>,
        is_closed: bool,
    ) -> (Expr<'a>, Expr<'a>) {
        let x = self.exprs;
        if self.is_starred() && !is_closed {
            ty = x.pi(
                x.common("scalars"),
                x.call("PassedScalars", &[x.the("entry")]),
                ty,
            );
            body = x.function(&["scalars"], body);
        }
        for hand in self.own_hand_names().iter().rev() {
            let (proof, goal) = (
                x.common(&format!("{hand}-proof")),
                x.apply(self.cite(&format!("{hand}-goal")), &[x.the("entry")]),
            );
            ty = x.pi(
                proof,
                if is_closed {
                    self.at_any_entry(goal)
                } else {
                    goal
                },
                ty,
            );
            body = x.lambda(proof, body);
        }
        (ty, body)
    }

    /// The variables that `over_hand_proofs` binds.
    pub(crate) fn hand_proofs_given(&self) -> Vec<Expr<'a>> {
        let mut all = Vec::new();
        for hand in &self.own_hand_names() {
            all.push(self.exprs.the(&format!("{hand}-proof")));
        }
        if self.is_starred() {
            all.push(self.exprs.the("scalars"));
        }
        all
    }

    pub(crate) fn hand_proofs_here(&self) -> Vec<Expr<'a>> {
        let x = self.exprs;
        self.own_hand_names()
            .iter()
            .map(|hand| {
                x.apply(
                    x.the(&format!("{hand}-proof")),
                    &[x.library("these_builtins"), x.the("entry")],
                )
            })
            .collect()
    }

    fn at_any_entry(&self, goal: Expr<'a>) -> Expr<'a> {
        let (x, builtins) = (self.exprs, self.exprs.fresh("builtins"));
        let each = x.pi(x.common("entry"), x.call("Entry", &[self.subject()]), goal);
        x.pi(
            builtins,
            x.library("HasBuiltins"),
            x.add(Node::LetInstance(x.bound(builtins), each)),
        )
    }

    pub(crate) fn hands_text(&self) -> String {
        let mut text = String::new();
        let with_body = match self.future {
            Some(it) => self.plan.function(it.items.poll.id()),
            None => None,
        };
        for hand in &self.hand_names() {
            let name = self.written_name(hand);
            text.push_str(&format!(
                "by hand {name} : (e : Entry {}-subject) → {name}-goal e\n",
                with_body.unwrap_or(self.planned).name()
            ));
        }
        text
    }
}
