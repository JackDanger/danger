// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The certificate of each opening's body. Types have one numbering, but each body has its own callees.

use crate::builder::Builder;
use crate::callees::relaxed::{OwnLifetime, Span};
use crate::flow::openings::{Reveals, Site};
use crate::handles::Ty;
use crate::terms::expr::{Binder, Expr, Node, count, plus};
use crate::terms::refusals::Flaw;
use crate::{Role, Unsupported};
use statements::{Constraint, Library, opened_variable};
use types::HeadRef;

/// Which openings a declaration depends on.
#[derive(Clone, Copy, PartialEq)]
#[total]
enum Reach {
    /// The table of cuts takes a type for each in the function.
    Every,
    /// A cut takes one for each around it.
    Types,
    /// Anything else takes their promises too.
    Promises,
}

fn reach_of(suffix: &str) -> Reach {
    match suffix {
        "cuts" => Reach::Every,
        _ if suffix.starts_with("cut-") => Reach::Types,
        _ => Reach::Promises,
    }
}

fn promises_variable(site: &Site<'_>) -> String {
    format!("this-promised-{}", site.hidden.parameter)
}

fn suffix_within(sites: &[Site<'_>], suffix: &str) -> String {
    match sites.last() {
        Some(it) if reach_of(suffix) == Reach::Promises => format!("{suffix}-in-{}", it.number),
        _ => String::from(suffix),
    }
}

impl<'a> Builder<'a> {
    // Declarations inside an opening

    pub(crate) fn suffix_here(&self, suffix: &str) -> String {
        suffix_within(&self.openings.around(), suffix)
    }

    /// Makes a definition also take each hidden type that it depends on.
    pub(crate) fn over_openings(
        &self,
        suffix: &str,
        mut ty: Expr<'a>,
        mut body: Expr<'a>,
    ) -> (Expr<'a>, Expr<'a>) {
        let mut opened = self.opened_binders(suffix);
        while let Some((binder, domain)) = opened.pop() {
            ty = self.exprs.pi(binder, domain, ty);
            body = self.exprs.lambda(binder, body);
        }
        (ty, body)
    }

    /// The author's proof of a goal in this scope, which holds for any hidden types.
    pub(crate) fn hand_proof(&self, name: &str) -> Expr<'a> {
        let (x, mut arguments) = (self.exprs, Vec::new());
        for site in &self.openings.around() {
            arguments.push(x.the(&opened_variable(site.hidden.parameter)));
            arguments.push(x.the(&promises_variable(site)));
        }
        x.apply(x.the(&format!("{name}-proof")), &arguments)
    }

    /// With their types.
    fn opened_binders(&self, suffix: &str) -> Vec<(Binder<'a>, Expr<'a>)> {
        let (x, mut binders, mut outer) = (self.exprs, Vec::new(), Vec::new());
        if reach_of(suffix) == Reach::Every {
            for it in &self.openings.hidden {
                binders.push((
                    x.common(&opened_variable(it.parameter)),
                    x.library("OpenedType"),
                ));
            }
            return binders;
        }

        for site in self.openings.around() {
            binders.push((
                x.common(&opened_variable(site.hidden.parameter)),
                x.library("OpenedType"),
            ));
            if reach_of(suffix) == Reach::Promises {
                binders.push((
                    x.common(&promises_variable(&site)),
                    x.call("KeepsPromises", &self.promised(&outer, &site)),
                ));
            }
            outer.push(site);
        }
        binders
    }

    fn promised(&self, outer: &[Site<'a>], site: &Site<'a>) -> [Expr<'a>; 3] {
        let object = self.cite_within(outer, &format!("object-{}", site.number));
        [
            self.givens_within(outer),
            object,
            self.exprs.the(&opened_variable(site.hidden.parameter)),
        ]
    }

    pub(crate) fn givens_within(&self, sites: &[Site<'a>]) -> Expr<'a> {
        if !sites.is_empty() {
            self.cite_within(sites, "givens")
        } else if self.takes_locks() {
            self.exprs.call("own_givens", &[self.own_triple()])
        } else {
            self.exprs.call("givens", &[self.exprs.the("entry")])
        }
    }

    pub(crate) fn cite_within(&self, sites: &[Site<'a>], suffix: &str) -> Expr<'a> {
        let (x, mut arguments) = (self.exprs, vec![self.exprs.the("entry")]);
        if self.binds_account() {
            arguments.push(x.the("settling"));
        }
        if self.takes_locks() {
            arguments.push(x.the("tracker"));
        }

        if reach_of(suffix) == Reach::Every {
            for it in &self.openings.hidden {
                let is_open = sites
                    .iter()
                    .any(|site| site.hidden.parameter == it.parameter);
                arguments.push(if is_open {
                    x.the(&opened_variable(it.parameter))
                } else {
                    x.library("not_opened")
                });
            }
        } else {
            for site in sites {
                arguments.push(x.the(&opened_variable(site.hidden.parameter)));
                if reach_of(suffix) == Reach::Promises {
                    arguments.push(x.the(&promises_variable(site)));
                }
            }
        }
        x.apply(
            x.global(
                &self.modules.needs,
                &self.own_name(&suffix_within(sites, suffix)),
            ),
            &arguments,
        )
    }

    /// A hidden type's method holds while its `dyn`'s lifetime lasts. This is `None` for any other constraint.
    pub(crate) fn show_promised(
        &mut self,
        position: Expr<'a>,
        constraint: &Constraint<'a>,
        span: Span<'a>,
    ) -> Result<Option<Expr<'a>>, Unsupported> {
        let (x, Some(within)) = (self.exprs, self.within_promised(constraint, span)?) else {
            return Ok(None);
        };
        Ok(Some(x.call("relaxed_own", &[position, x.refl(), within])))
    }

    /// That it lasts as long as the span.
    pub(crate) fn within_promised(
        &mut self,
        constraint: &Constraint<'a>,
        span: Span<'a>,
    ) -> Result<Option<Expr<'a>>, Unsupported> {
        let (x, Some((site, outer))) = (self.exprs, self.promiser_of(constraint)) else {
            return Ok(None);
        };

        let (promised, mut each) = (self.promised(&outer, &site), Vec::new());
        for &key in &self.keys_of_dyn(&site) {
            each.push(match span {
                Span::Throughout(shorter) => self.span_bound(shorter, self.lifetime_with_key(key))?,
                Span::TheCall if key >= self.first_local_key() => self.alive_in_call(key),
                Span::TheCall => {
                    let promises = x.the(&promises_variable(&site));
                    x.apply(
                        x.call("until_it_returns", &promised),
                        &[promises, x.number(key), x.refl()],
                    )
                }
            });
        }
        Ok(Some(x.apply(
            x.call("within_promise", &promised),
            &[x.nested(&each, x.unit())],
        )))
    }

    /// With the openings around it.
    fn promiser_of(&self, constraint: &Constraint<'a>) -> Option<(Site<'a>, Vec<Site<'a>>)> {
        let parameter = match constraint {
            Constraint::Method(witness, ..) => self.own_scope.opened_by(witness)?,
            Constraint::TypeLives(it, _) => self.own_scope.opening_of(it.slot.index)?,
            _ => return None,
        };
        let mut outer = self.openings.around();
        while let Some(site) = outer.pop() {
            if site.hidden.parameter == parameter {
                return Some((site, outer));
            }
        }
        None
    }

    fn alive_in_call(&mut self, key: u32) -> Expr<'a> {
        let (x, fixed) = (self.exprs, self.position_in_own(OwnLifetime::WithKey(key)));
        let alive = self.position_in_own(OwnLifetime::Alive(key));
        let lasts = match x.node(alive) {
            Node::Apply(_, position) => x.apply(x.the("lasts"), &[position]),
            _ => self.no_term(Flaw::NoSlot),
        };
        x.call("in_this_call", &[lasts, self.witness_bound(alive, fixed)])
    }

    // After the walk

    /// Describing one body's types may add rows that the others share, so this comes before any table.
    pub(crate) fn settle_types(&mut self) -> Result<(), Unsupported> {
        for number in 0..self.openings.all.len() {
            self.go_outside(number);
            self.enter_opening(number);
            self.local_uses();
            self.describe_types()?;
        }
        self.go_outside(self.openings.all.len());
        Ok(())
    }

    /// Openings are numbered as they begin, so the one around the next is among those that are open.
    fn go_outside(&mut self, number: usize) {
        let outer = self.openings.all.get(number).and_then(|it| it.site.outer);
        while matches!(self.openings.current(), Some(it) if Some(it.site.number) != outer) {
            self.leave_opening();
        }
    }

    /// Makes an `OpeningCertificate` of a plain one.
    pub(crate) fn with_openings(&mut self, plain: Expr<'a>) -> Result<Expr<'a>, Unsupported> {
        let x = self.exprs;
        let calls = self.starred_calls_here();
        let hands = if !self.has_rest() && self.resources.hands.infos.is_empty() {
            x.list(&[])
        } else {
            self.cite_inner("hands")
        };
        let parts = [
            x.the("entry"),
            self.dangling_lifetimes(),
            self.cite("tables"),
            self.cite_inner("types"),
            self.cite_inner("callees"),
            x.value(&[("statements", hands), ("calls", x.list(&calls))]),
        ];
        let openings = self.certify_openings(x.call("whole_scene", &parts))?;
        Ok(x.value(&[
            ("calls", x.list(&calls)),
            ("plain", plain),
            ("proofs", self.starred_proofs()),
            ("openings", openings),
        ]))
    }

    /// The checker's `Keeping`, for a function that does IO or takes locks.
    pub(crate) fn keeping(&mut self, scene: Expr<'a>) -> Result<Expr<'a>, Unsupported> {
        if self.openings.all.is_empty() {
            return Ok(self.exprs.library("no_openings"));
        }
        let each = self.certify_openings(scene)?;
        let parts = [
            self.cite_inner("whole_scene"),
            self.cite_inner("cuts"),
            self.cite("steps"),
            each,
        ];
        Ok(self.exprs.call("past_openings", &parts))
    }

    fn certify_openings(&mut self, scene: Expr<'a>) -> Result<Expr<'a>, Unsupported> {
        let ty = self.exprs.library("Scene");
        self.declare_inner("whole_scene", Role::Abbreviation, ty, scene);

        let sites: Vec<Site<'a>> = self.openings.all.iter().map(|it| it.site).collect();
        for site in &sites {
            self.go_outside(site.number);
            self.certify_opening(site)?;
            self.enter_opening(site.number);
        }
        self.go_outside(sites.len());
        Ok(self.openings_are_sound())
    }

    /// Those directly inside the innermost.
    fn openings_are_sound(&self) -> Expr<'a> {
        let (x, here, mut each) = (
            self.exprs,
            self.openings.current().map(|it| it.site.number),
            Vec::new(),
        );
        for it in &self.openings.all {
            if it.site.outer == here {
                let lemma = self.cite_inner(&format!("opens-{}", it.site.number));
                let given = x.apply(x.apply(lemma, &[x.the("needs")]), &self.hand_proofs_given());
                each.push(x.apply(given, &[x.the("laws")]));
            }
        }
        x.function(&["laws"], x.constantly(x.nested(&each, x.unit())))
    }

    fn certify_opening(&mut self, site: &Site<'a>) -> Result<(), Unsupported> {
        let (x, number) = (self.exprs, site.number);
        let (scene, cuts) = (self.cite_inner("whole_scene"), self.cite_inner("cuts"));
        let (opening, body) = (
            self.cite(&format!("opening-{number}")),
            self.cite(&format!("body-{number}")),
        );
        let (object, is_dyn) = (self.declare_object(site)?, self.dyn_opening(site));

        let mut shared = self.ghost_types();
        for row in &self.tables.types {
            if self.is_visible(&row.general) {
                shared.push(x.number(row.number));
            }
        }
        let first_term = self.openings.numbering().map_or(0, |it| it.term_count());
        self.enter_opening(number);
        let entered = self.certify_body(site, [scene, cuts, opening, body], &shared, first_term)?;
        self.leave_opening();

        let each = x.function(
            &[
                opened_variable(site.hidden.parameter).as_str(),
                promises_variable(site).as_str(),
            ],
            entered,
        );
        let (rule, how) = match site.reveals {
            Reveals::Reference { is_mut } => ("opens_dyn", vec![x.truth(is_mut)]),
            Reveals::Box(ty, boxing) => {
                let hidden = opened_variable(site.hidden.parameter);
                let (name, is_box) = (self.box_name(ty), self.is_box_of(ty));
                (
                    "opens_box",
                    vec![
                        boxing,
                        x.function(&[hidden.as_str()], name),
                        x.function(&[hidden.as_str()], is_box)
                    ],
                )
            }
        };
        let rule = x.call(
            rule,
            &[scene, opening, self.own_givens(), object, cuts, body],
        );
        let proof = x.apply(x.apply(rule, &how), &[is_dyn, each]);
        let claim = x.pi(
            x.common("laws"),
            x.call("Laws", &[scene]),
            x.call("OpeningIsSound", &[x.the("laws"), cuts, opening, body]),
        );
        let (claim, proof) = self.over_hand_proofs(claim, proof, false);
        self.declare_inner(
            &format!("opens-{number}"),
            Role::Lemma,
            x.pi(x.common("needs"), self.needs_type(), claim),
            x.function(&["needs"], proof),
        );
        Ok(())
    }

    fn declare_object(&mut self, site: &Site<'a>) -> Result<Expr<'a>, Unsupported> {
        let (x, mut draft) = (self.exprs, self.plain_type(site.hidden.object).draft());
        draft.lifetimes = vec![x.list(&[])];
        let object = self.object_term(&self.instance(draft))?;
        Ok(self.declare_inner(
            &format!("object-{}", site.number),
            Role::Abbreviation,
            x.library("LocalDyn"),
            x.call(
                "local_dyn",
                &[
                    self.cite_inner("whole_scene"),
                    x.truth(self.is_total()),
                    site.region,
                    object,
                ],
            ),
        ))
    }

    fn box_name(&mut self, ty: Ty<'a>) -> Expr<'a> {
        let written = self.plain_type(ty);
        self.type_name(&written)
    }

    /// From the library that declares the box.
    fn box_lemma(&mut self, ty: Ty<'a>, name: &str) -> Expr<'a> {
        let HeadRef::Named(it) = self.plain_type(ty).named else {
            return self.no_term(Flaw::NoInstance);
        };
        let library = Library::Specs.path(it.item().path().first());
        self.exprs
            .global(&library.child("Lemmas").child("Objects"), name)
    }

    fn is_box_of(&mut self, ty: Ty<'a>) -> Expr<'a> {
        let (x, HeadRef::Named(it)) = (self.exprs, self.plain_type(ty).named) else {
            return self.no_term(Flaw::NoInstance);
        };
        let ownership = self.import(&Library::Contracts.cite(it.item(), "ownership"), &[]);
        let defined = x.call("defined_by", &[self.own_givens(), ownership, x.refl()]);
        x.apply(self.box_lemma(ty, "opened_box"), &[defined, x.refl()])
    }

    fn dyn_opening(&mut self, site: &Site<'a>) -> Expr<'a> {
        let (x, written) = (self.exprs, self.plain_type(site.pointer));
        let name = self.type_name(&self.at_static(&written));
        let owns = match site.reveals {
            Reveals::Reference { is_mut } => x.call(
                "is_pointer_to_dyn",
                &[self.own_givens(), name, x.truth(is_mut), x.refl()],
            ),
            Reveals::Box(ty, _) => x.call(
                "is_boxed_dyn",
                &[
                    self.own_givens(),
                    name,
                    self.box_lemma(ty, "boxes"),
                    x.refl(),
                ],
            ),
        };
        x.value(&[
            ("id", x.call("id_in", &[name])),
            ("owns", owns),
            ("may_open", site.may_open),
            ("weakens", if self.is_total() { x.refl() } else { x.unit() }),
            ("uses", x.refl()),
            ("has_words", x.refl()),
            ("lasts", x.refl()),
            ("is_source", x.constantly(x.refl())),
        ])
    }

    /// `outer` has the scene and cuts around it, and then its `Opening` and steps. Its table is the term `first_term`.
    fn certify_body(
        &mut self,
        site: &Site<'a>,
        outer: [Expr<'a>; 4],
        shared: &[Expr<'a>],
        first_term: u32,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, [outer_scene, outer_cuts, opening, body], mut sites) = (
            self.exprs,
            outer,
            self.openings.around(),
        );
        let (hidden, promises) = (
            x.the(&opened_variable(site.hidden.parameter)),
            x.the(&promises_variable(site)),
        );
        sites.pop();
        let promised = self.promised(&sites, site);
        let givens = x.apply(x.call("givens_inside", &promised), &[promises]);
        let givens = self.declare_inner("givens", Role::Abbreviation, x.library("Givens"), givens);

        let returned = self.own_result()?;
        let (tables, types, type_laws) = self.declare_tables(&returned, x.library("no_frame"))?;
        let types = self.declare_inner(
            "types",
            Role::Abbreviation,
            x.library("TypeMeanings"),
            types,
        );
        let ((callees, described), (terms, are_stated)) = (
            self.declare_callees(),
            self.opened_terms(site, first_term),
        );
        let terms = self.declare_inner(
            "terms",
            Role::Abbreviation,
            x.library("StatedTerms"),
            terms,
        );
        let calls = self.inner_calls(callees, described);
        self.declare_opening(tables, shared);

        let pointer = match site.reveals {
            Reveals::Reference { is_mut } => x.call(
                "reference_to",
                &[outer_scene, opening, x.truth(is_mut), hidden],
            ),
            Reveals::Box(ty, _) => self.box_name(ty),
        };
        let (revealed, atoms) = (
            x.call("revealed_as", &[pointer, hidden]),
            x.field(hidden, "atoms"),
        );
        let parts = x.call(
            "inner_parts",
            &[
                outer_scene,
                opening,
                x.field(revealed, "witness"),
                terms,
                types,
                calls.clauses,
            ],
        );
        let scene = self.declare_inner(
            "whole_scene",
            Role::Abbreviation,
            x.library("Scene"),
            x.call("scene_inside", &[outer_scene, opening, atoms, parts]),
        );

        let mut fields = vec![
            ("cuts", self.cite_inner("cuts")),
            ("are_stated", are_stated),
            ("has_trait", x.field(promises, "has_trait")),
            ("type_laws", type_laws),
            ("calls", self.inner_laws(calls, scene)),
            ("start", site.start),
            ("answers", x.at(site.inside.lemmas)),
            ("openings", self.openings_are_sound()),
        ];
        for name in [
            "is_pointer",
            "fits_pointer",
            "fits",
            "same_types",
            "same_cuts",
            "same_measures",
        ] {
            fields.push((name, x.refl()));
        }
        Ok(x.call(
            "entered_by",
            &[
                outer_scene,
                outer_cuts,
                opening,
                body,
                atoms,
                revealed,
                terms,
                types,
                calls.clauses,
                x.value(&fields),
            ],
        ))
    }

    fn declare_opening(&mut self, tables: Expr<'a>, shared: &[Expr<'a>]) {
        let (x, Some(it)) = (self.exprs, self.openings.current()) else {
            return;
        };
        let (name, mut fields) = (format!("opening-{}", it.site.number), it.fields.clone());
        fields.extend_from_slice(&[
            (
                "terms",
                self.import(&quote::quote_terms(it.code.terms.as_list()), &[]),
            ),
            (
                "variables",
                self.import(&quote::quote_types(mir::List::new(&it.code.variables)), &[]),
            ),
            ("tables", tables),
            ("types", x.list(shared)),
            ("labels", x.list(&it.labels)),
        ]);
        self.declare(
            &name,
            Role::Abbreviation,
            x.library("Opening"),
            x.value(&fields),
        );
    }

    /// The table's parts come first.
    fn opened_terms(&mut self, site: &Site<'a>, table: u32) -> (Expr<'a>, Expr<'a>) {
        let (x, ty, first) = (self.exprs, self.plain_type(site.hidden.ty), plus(table, 1));
        let (hidden, promises) = (
            x.the(&opened_variable(site.hidden.parameter)),
            x.the(&promises_variable(site)),
        );
        let witness = |number: u32| x.apply(x.field(hidden, "witnesses"), &[x.number(number)]);
        let part = |index: u32, value: Expr<'a>, proof: Expr<'a>| {
            (
                plus(first, index),
                value,
                x.call("has_the_part", &[witness(0), x.number(index), value, proof]),
            )
        };

        let (mut parts, mut bundles) = (
            vec![(first, self.concrete(&ty), x.field(promises, "has_type"))],
            x.field(promises, "bundles"),
        );
        for earlier in (0..count(site.bundled)).rev() {
            let number = plus(earlier, 1);
            parts.push(part(number, witness(number), x.field(bundles, "0")));
            bundles = x.field(bundles, "1");
        }
        self.parts_from(first, parts)
    }
}
