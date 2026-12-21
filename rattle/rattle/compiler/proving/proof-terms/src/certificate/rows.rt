// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The laws of the usual kinds of type come from lemmas that the crate's functions share. Most fields of
//! `TypeLaws` ask nothing of such a type, and antt then works that out once.

use crate::Role;
use crate::builder::Builder;
use crate::certificate::laws::Described;
use crate::terms::expr::{Expr, Node};

const MEANING: &str = "RattleChecker.Meaning";

const TABLES: &str = "RattleChecker.Tables";

const RANGES: &str = "RattleGenerated.Ranges";

/// A shared lemma is written with no names for what it repeats, so it has to be small.
pub(crate) const MOST_SHARED: u32 = 2000;

/// Those of `TypeLaws`, but for `is_valid`.
const FIELDS: [&str; 14] = [
    "lengthens",
    "as_shared",
    "as_sequence",
    "facts",
    "releases",
    "erases",
    "is_mir",
    "subtypes",
    "copies",
    "is_scalar",
    "is_char",
    "is_mut",
    "as_data",
    "pins",
];

/// What the table says of such a type.
#[derive(Clone, Copy)]
pub(crate) enum Usual<'a> {
    /// With its MIR type.
    Opaque(Expr<'a>),
    /// The same, with the positions that are entered, its variants and perhaps its invariant.
    Data([Expr<'a>; 3], Option<Expr<'a>>),
    /// The same, with the other arguments of `sequence_type`.
    Sequence([Expr<'a>; 5]),
    /// With its referent's scheme.
    Shared(Expr<'a>),
    /// With the positions that are entered, and its referent's scheme.
    Unique(Expr<'a>, Expr<'a>),
}

type Parameters<'a> = Vec<(&'static str, Expr<'a>)>;

impl<'a> Usual<'a> {
    fn name(self) -> &'static str {
        match self {
            Usual::Opaque(_) => "opaque",
            Usual::Data(_, None) => "data",
            Usual::Data(_, Some(_)) => "valid",
            Usual::Sequence(_) => "sequence",
            Usual::Shared(_) => "shared",
            Usual::Unique(..) => "unique",
        }
    }

    fn arguments(self) -> Vec<Expr<'a>> {
        match self {
            Usual::Opaque(only) | Usual::Shared(only) => vec![only],
            Usual::Data(first, invariant) => {
                let mut all = first.to_vec();
                all.extend(invariant);
                all
            }
            Usual::Sequence(all) => all.to_vec(),
            Usual::Unique(entered, referent) => vec![entered, referent],
        }
    }

    /// The field of `TypeLaws` that only it has to show.
    fn own_law(self) -> Option<&'static str> {
        match self {
            Usual::Opaque(_) => None,
            Usual::Data(..) => Some("as_data"),
            Usual::Sequence(_) => Some("as_sequence"),
            Usual::Shared(_) => Some("as_shared"),
            Usual::Unique(..) => Some("is_mut"),
        }
    }
}

impl<'a> Builder<'a> {
    /// As the logic's `Certificate` has it.
    pub(crate) fn plain_scene(&self, [tables, types, callees]: [Expr<'a>; 3]) -> Expr<'a> {
        let x = self.exprs;
        let scene = x.call("scene_of", &[x.the("entry"), tables, types, callees]);
        let fixed = [self.dangling_lifetimes(), scene];
        let scene = self.logic(MEANING, "with_lifetimes", &fixed);
        let scene = x.call("with_ghost_calls", &[scene, x.list(&[])]);
        x.call("with_hands", &[scene, x.list(&[])])
    }

    /// Those of a scalar, or of a type that the MIR doesn't name, which are shared unless they name the function.
    pub(crate) fn laws_in_any_scene(&mut self, row: Described<'a>) -> Expr<'a> {
        let (x, scene) = (self.exprs, self.exprs.common("scene"));
        let claim = self.logic(
            MEANING,
            "TypeLaws",
            &[x.bound(scene), row.info, row.meaning],
        );
        if x.has_more_nodes(claim, MOST_SHARED) || x.has_more_nodes(row.laws, MOST_SHARED) {
            return row.laws;
        }
        let ty = x.pi(scene, x.library("Scene"), claim);
        match self.share_by_hash("row", Role::Lemma, ty, x.lambda(scene, row.laws)) {
            Some(lemma) => x.apply(lemma, &[x.bound(scene)]),
            None => row.laws,
        }
    }

    /// `about` has its variances, name and facts.
    pub(crate) fn usual_laws(
        &mut self,
        (kind, is_copied): (Usual<'a>, bool),
        about: [Expr<'a>; 3],
        laws: Expr<'a>,
    ) -> Expr<'a> {
        let copied = if is_copied { "copied-" } else { "" };
        let (x, name) = (self.exprs, format!("crate-{copied}{}-laws", kind.name()));
        let lemma = match self.find_shared(&name) {
            Some(it) => Some(it),
            None => self.declare_usual_laws(&name, kind, is_copied),
        };
        let Some(lemma) = lemma else {
            return laws;
        };

        let mut arguments = kind.arguments();
        arguments.extend_from_slice(&about);
        for field in ["erases", "is_mir", "subtypes", "facts"] {
            arguments.push(x.field(laws, field));
        }
        if is_copied {
            arguments.push(x.field(laws, "copies"));
        }
        if let Some(field) = kind.own_law() {
            arguments.push(x.field(laws, field));
        }
        x.apply(x.apply(lemma, &[x.the("scene")]), &arguments)
    }

    fn declare_usual_laws(
        &mut self,
        name: &str,
        kind: Usual<'a>,
        is_copied: bool,
    ) -> Option<Expr<'a>> {
        let (x, mut parameters) = (self.exprs, Vec::new());
        parameters.push(("scene", x.library("Scene")));
        let info = self.usual_info(kind, is_copied, &mut parameters);
        self.add_usual_parameters(info, &mut parameters);

        let mut meaning = x.call("type_meaning", &[x.the("name")]);
        if let Usual::Data(_, Some(_)) = kind {
            meaning = x.call("meaning_with_invariant", &[x.the("invariant"), meaning]);
        }
        meaning = x.call("meaning_with_facts", &[x.the("known"), meaning]);
        let named = x.apply(x.the("name"), &[x.the("regions")]);
        if is_copied {
            let laws = self.logic("RattleSpecs.Markers", "CopyLaws", &[named]);
            parameters.push(("copies", self.for_any_regions("regions", laws)));
        }
        let about = [x.the("scene"), info, meaning];
        match kind {
            Usual::Opaque(_) => {}
            Usual::Data(..) => parameters.push((
                "as_data",
                self.logic(MEANING, "DataLaws", &about),
            )),
            Usual::Sequence(_) => {
                let laws = self.logic(MEANING, "SequenceLaws", &about);
                parameters.push(("as_sequence", x.apply(laws, &[x.the("sequence")])));
            }
            Usual::Shared(_) => parameters.push((
                "as_shared",
                self.logic(MEANING, "SharedLaws", &about),
            )),
            Usual::Unique(..) => parameters.push(("is_mut", self.is_mut_claim(named))),
        }

        let mut fields = Vec::new();
        for field in FIELDS {
            let is_given = parameters.iter().any(|it| it.0 == field);
            fields.push((field, if is_given { x.the(field) } else { x.unit() }));
        }
        let mut is_valid = x.unit();
        if !matches!(kind, Usual::Data(_, Some(_))) {
            is_valid = x.constantly(x.constantly(is_valid));
        }
        fields.push(("is_valid", is_valid));

        let (mut ty, mut body) = (self.logic(MEANING, "TypeLaws", &about), x.value(&fields));
        for (parameter, domain) in parameters.into_iter().rev() {
            ty = x.pi(x.common(parameter), domain, ty);
            body = x.lambda(x.common(parameter), body);
        }
        self.declare_shared(name, Role::Lemma, self.with_builtins(ty), body)
    }

    /// Adds the parameters that only this kind has.
    fn usual_info(&self, kind: Usual<'a>, is_copied: bool, all: &mut Parameters<'a>) -> Expr<'a> {
        let x = self.exprs;
        let (variances, referent, entered) = (
            x.the("variances"),
            x.the("referent"),
            x.the("entered"),
        );
        let scheme = self.logic(TABLES, "Scheme", &[]);
        let positions = self.list_type(x.library("Natural"));
        let opaque = x.call(
            "opaque_type",
            &[x.the("mir"), variances, x.truth(is_copied)],
        );
        if let Usual::Opaque(_) | Usual::Data(..) | Usual::Sequence(_) = kind {
            all.push(("mir", self.logic("RattleLanguage.Syntax", "Ty", &[])));
        }
        match kind {
            Usual::Opaque(_) => opaque,
            Usual::Data(_, invariant) => {
                all.push(("entered", positions));
                all.push(("variants", self.list_type(self.list_type(scheme))));
                if invariant.is_some() {
                    all.push(("invariant", self.logic(RANGES, "TypeFacts", &[])));
                }
                let has_invariant = x.truth(invariant.is_some());
                x.call(
                    "data_type",
                    &[opaque, entered, x.the("variants"), has_invariant],
                )
            }
            Usual::Sequence(_) => {
                let term = self.logic("std.Option", "Option", &[x.library("Natural")]);
                all.push(("sequence", self.logic(TABLES, "Sequence", &[])));
                all.push(("referent", scheme));
                all.push(("term", term));
                all.push(("entered", positions));
                let about = [x.the("sequence"), referent, x.the("term"), entered, opaque];
                x.call("sequence_type", &about)
            }
            Usual::Shared(_) => {
                all.push(("referent", scheme));
                x.call("shared_type", &[variances, referent])
            }
            Usual::Unique(..) => {
                all.push(("entered", positions));
                all.push(("referent", scheme));
                x.call("mut_type", &[variances, entered, referent])
            }
        }
    }

    fn is_mut_claim(&self, named: Expr<'a>) -> Expr<'a> {
        let (x, regions) = (self.exprs, self.exprs.the("regions"));
        let types = x.field(x.the("scene"), "types");
        let target = self.logic(MEANING, "scheme_name", &[types, regions, x.the("referent")]);
        let at_first = [x.apply(regions, &[x.number(0)]), target];
        let reference = self.logic("RattleOwnership.Builtin", "Mut", &at_first);
        self.for_any_regions("regions", self.path_type(named, reference))
    }

    fn add_usual_parameters(&self, info: Expr<'a>, all: &mut Parameters<'a>) {
        let (x, regions) = (self.exprs, self.exprs.the("regions"));
        let name_at = |at: Expr<'a>| x.apply(x.the("name"), &[at]);
        let variance = self.logic("RattleDescriptions.Heads", "Variance", &[]);
        let name = self.logic("RattleOwnership.Name", "Name", &[]);
        all.push(("variances", self.list_type(variance)));
        all.push(("name", self.for_any_regions("regions", name)));
        all.push(("known", self.logic(RANGES, "TypeFacts", &[])));

        let erased = x.call("concrete_of", &[name_at(x.constantly(x.list(&[])))]);
        let erases = self.path_type(x.call("concrete_of", &[name_at(regions)]), erased);
        all.push(("erases", self.for_any_regions("regions", erases)));

        let frame = x.field(x.field(x.the("scene"), "typing"), "frame");
        let mir = x.add(Node::Project(info, x.word("mir")));
        let found = self.logic("RattleSep.Statements.Symbolic", "type_in", &[frame, mir]);
        let found = x.add(Node::LetInstance(x.the("declarations"), found));
        all.push(("is_mir", self.path_type(found, x.call("some", &[erased]))));

        let (from, to) = (x.the("from"), x.the("to"));
        let varies = self.logic(MEANING, "Varies", &[x.the("variances"), from, to]);
        let subtype = x.arrow(varies, x.call("Subtype", &[name_at(from), name_at(to)]));
        let subtypes = self.for_any_regions("to", subtype);
        all.push(("subtypes", self.for_any_regions("from", subtypes)));

        let (module, during) = ("RattleOwnership.Lifetime", x.the("during"));
        let each = x.apply(regions, &[x.the("position")]);
        let lasts = self.logic(module, "◌⊑◌", &[during, each]);
        let lasts = x.pi(x.common("position"), x.library("Natural"), lasts);
        let about = [during, name_at(regions), x.the("known")];
        let owned = self.logic(RANGES, "OwnedIn", &about);
        let lifetime = self.logic(module, "Lifetime", &[]);
        let facts = x.pi(x.common("during"), lifetime, x.arrow(lasts, owned));
        all.push(("facts", self.for_any_regions("regions", facts)));
    }

    fn for_any_regions(&self, name: &str, ty: Expr<'a>) -> Expr<'a> {
        let regions = self.logic("RattleDescriptions.Callable", "Regions", &[]);
        self.exprs.pi(self.exprs.common(name), regions, ty)
    }

    fn list_type(&self, element: Expr<'a>) -> Expr<'a> {
        self.logic("std.List", "List", &[element])
    }

    fn path_type(&self, left: Expr<'a>, right: Expr<'a>) -> Expr<'a> {
        self.logic("std.Path", "◌≡◌", &[left, right])
    }
}
