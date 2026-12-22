// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the checker's tables say of each type, and the laws that make that true.

use crate::Unsupported;
use crate::builder::Builder;
use crate::certificate::rows::Usual;
use crate::certificate::tables::TypeRow;
use crate::ownership::pins::Pinning;
use crate::terms::expr::{Expr, Exprs, Node};
use crate::terms::forms::{Borrowed, Form};
use crate::terms::instances::{Type, with_all_parts};
use crate::terms::refusals::Flaw;
use crate::walks::{Fold, Visit};
use types::{Access, Head, HeadRef, ProofView, Scalar, Variance};

/// One row of the table of types.
#[derive(Clone, Copy)]
pub(crate) struct Described<'a> {
    pub(crate) info: Expr<'a>,
    pub(crate) meaning: Expr<'a>,
    pub(crate) laws: Expr<'a>,
}

/// That the first type is a subtype of the second, or the same of their arguments at a position.
#[derive(Clone, Copy)]
enum Varied<'t, 'a> {
    Whole(&'t Type<'a>, &'t Type<'a>),
    Argument(&'t Type<'a>, &'t Type<'a>, usize),
}

/// How the proofs for a type's parts give its own.
#[derive(Clone, Copy)]
enum ByParts<'t, 'a> {
    Rule(Expr<'a>),
    /// With its length.
    Array(&'t Type<'a>),
    /// The last argument's proof comes first.
    Declared(&'t Type<'a>, &'t Type<'a>),
}

pub(crate) fn variance_term<'a>(x: &'a Exprs, variance: Variance) -> Expr<'a> {
    match variance {
        Variance::Covariant => x.library("covariant"),
        Variance::Contravariant => x.library("contravariant"),
        Variance::Invariant => x.library("unvarying"),
    }
}

impl<'a> Builder<'a> {
    /// Describing a type may add rows for its parts.
    pub(crate) fn describe_types(&mut self) -> Result<Vec<Described<'a>>, Unsupported> {
        self.tables.repeated.may_share = self.can_share_laws();
        let mut described = Vec::new();
        while let Some(row) = self.tables.types.get(described.len()).cloned() {
            self.check_stated()?;
            described.push(if self.is_visible(&row.general) {
                match row.private_field {
                    Some(index) => self.describe_private(&row.general, index),
                    None => self.describe(&row)?,
                }
            } else {
                let x = self.exprs;
                Described {
                    info: x.call("unnamed_type", &[x.list(&[])]),
                    meaning: x.library("no_meaning"),
                    laws: x.library("no_laws"),
                }
            });
        }
        Ok(described)
    }

    fn describe(&mut self, row: &TypeRow<'a>) -> Result<Described<'a>, Unsupported> {
        let x = self.exprs;
        let is_char = row.general.head == Head::Scalar(Scalar::Char);
        let is_scalar = matches!(row.general.head, Head::Scalar(_)) && !is_char;
        let is_shared = row.general.head == Head::Reference(Access::Shared);
        // A pinned variable's paths are noted in its type's ordinary row.
        let plain = self.row(&row.general).clone();
        let paths = if plain.pinning == Pinning::ShowsPins {
            plain
        } else {
            row.clone()
        };
        let (ty, is_copied, is_opened, entered) = (
            row.general.clone(),
            row.is_copied || is_scalar || is_char || is_shared,
            paths.is_opened,
            x.list(&paths.entered),
        );
        let (mut variances, mut listed) = (Vec::new(), Vec::new());
        self.variances_in(&ty, Variance::Covariant, &mut variances);
        for lifetime in self.further_lifetimes(&ty) {
            variances.push((lifetime, Variance::Invariant));
        }
        for (_, variance) in &variances {
            listed.push(variance_term(x, *variance));
        }

        let is_mut = ty.head == Head::Reference(Access::Unique);
        let plain_info = self.plain_info(&ty, &listed, (is_copied, is_opened), entered)?;
        let (mut info, pins) = self.describe_pins(
            &ty,
            row.pinning,
            plain_info,
            x.list(&listed),
            entered,
        );
        let (has_invariant, releases) = (self.has_invariant(ty.head), self.release_laws(&ty));
        let name = x.function(&["regions"], self.type_name(&ty));
        let mut meaning = x.call("type_meaning", &[name]);
        let mut invariant = None;
        if has_invariant && is_opened {
            let holds = self.invariant_of_models(&ty);
            meaning = x.call("meaning_with_invariant", &[holds, meaning]);
            invariant = Some(holds);
        }
        if !releases.laws.is_empty() {
            info = x.call("with_releases", &[x.list(&releases.positions), info]);
            meaning = x.call(
                "meaning_with_releases",
                &[x.list(&releases.claims), meaning],
            );
        }

        let (facts, facts_law) = if row.opened_inside.is_empty() {
            self.describe_facts(&ty, row.has_facts)
        } else {
            self.describe_opened_facts(&ty, row.opened_inside.clone())
        };
        let shown = row.opened_inside.is_empty().then_some(facts);
        self.prove_recalled(row.number, &ty, shown);
        meaning = x.call("meaning_with_facts", &[facts, meaning]);
        let is_usual = info == plain_info && !row.is_lengthened;
        let (info, as_sequence) = self.describe_sequence(&ty, entered, info)?;
        let (info, lengthens) = if row.is_lengthened {
            self.describe_lengthening(&ty, info)
        } else {
            (info, x.unit())
        };

        let laws = x.value(&[
            ("lengthens", lengthens),
            (
                "as_shared",
                match ty.form() {
                    Form::Reference(Access::Shared, _) => x.value(&[(
                        "is_reference",
                        x.constantly(x.refl()),
                    )]),
                    _ => x.unit(),
                },
            ),
            ("as_sequence", as_sequence),
            ("facts", facts_law),
            ("releases", x.nested(&releases.laws, x.unit())),
            ("erases", self.erases(&ty)),
            (
                "is_mir",
                if self.mir_type(&ty).is_some() {
                    x.refl()
                } else {
                    x.unit()
                },
            ),
            ("subtypes", self.subtyping(&ty, &variances)?),
            (
                "copies",
                if is_copied {
                    x.function(&["regions"], self.copies(&ty)?)
                } else {
                    x.unit()
                },
            ),
            ("is_scalar", refl_if(x, is_scalar)),
            ("is_char", refl_if(x, is_char)),
            ("is_mut", refl_if(x, is_mut)),
            (
                "as_data",
                if is_opened {
                    x.value(&[
                        ("is_instance", x.unit()),
                        ("declared", x.function(&["regions"], self.declared(&ty))),
                        ("is_known", self.has_its_fields(self.own_givens(), &ty)),
                    ])
                } else {
                    x.unit()
                },
            ),
            ("pins", pins),
            (
                "is_valid",
                if has_invariant && is_opened {
                    x.unit()
                } else {
                    x.constantly(x.constantly(x.unit()))
                },
            ),
        ]);
        let mut described = Described {
            info,
            meaning,
            laws,
        };
        if self.tables.has_plain_scene && is_usual {
            let about = [x.list(&listed), name, facts];
            let is_unnamed = x.spine(info).0 == x.library("unnamed_type") && self.can_share_laws();
            if is_scalar || is_char || is_unnamed {
                described.laws = self.laws_in_any_scene(described);
            } else if let Some(kind) = self.usual_kind(&ty, info, invariant) {
                described.laws = self.usual_laws((kind, is_copied), about, laws);
            }
        }
        Ok(described)
    }

    /// There is none if it has no MIR type.
    fn usual_kind(
        &self,
        ty: &Type<'a>,
        info: Expr<'a>,
        invariant: Option<Expr<'a>>,
    ) -> Option<Usual<'a>> {
        let (rule, arguments) = self.exprs.spine(info);
        let Node::Global(_, name) = self.exprs.node(rule) else {
            return None;
        };
        Some(match (name.as_str(), arguments.as_slice()) {
            ("shared_type", &[_, referent]) => Usual::Shared(referent),
            ("mut_type", &[_, entered, referent]) => Usual::Unique(entered, referent),
            ("opaque_type", &[mir, ..]) => Usual::Opaque(mir),
            ("data_type", &[_, entered, variants, _]) => Usual::Data(
                [self.mir_type(ty)?, entered, variants],
                invariant,
            ),
            ("sequence_type", &[sequence, element, term, entered, inner])
                if self.exprs.spine(inner).0 == self.exprs.library("opaque_type") =>
                Usual::Sequence([self.mir_type(ty)?, sequence, element, term, entered]),
            _ => return None,
        })
    }

    /// Its `TypeInfo`, before pins, releases and sequences are added.
    fn plain_info(
        &mut self,
        ty: &Type<'a>,
        listed: &[Expr<'a>],
        (is_copied, is_opened): (bool, bool),
        entered: Expr<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let x = self.exprs;
        let mut info = match self.mir_type(ty) {
            Some(_) if ty.head == Head::Scalar(Scalar::Char) => x.library("char_info"),
            Some(mir) if matches!(ty.head, Head::Scalar(_)) => x.call("scalar_info", &[mir]),
            Some(mir) => x.call("opaque_type", &[mir, x.list(listed), x.truth(is_copied)]),
            None => x.call("unnamed_type", &[x.list(listed)]),
        };
        if let Form::Reference(Access::Unique, it) = ty.form() {
            info = x.call(
                "mut_type",
                &[x.list(listed), entered, self.scheme(&it.target)],
            );
        } else if let Form::Reference(Access::Shared, it) = ty.form() {
            info = x.call("shared_type", &[x.list(listed), self.scheme(&it.target)]);
        } else if is_opened {
            info = x.call(
                "data_type",
                &[
                    info,
                    entered,
                    self.variant_schemes(ty)?,
                    x.truth(self.has_invariant(ty.head)),
                ],
            );
        }
        Ok(info)
    }

    fn variant_schemes(&mut self, ty: &Type<'a>) -> Result<Expr<'a>, Unsupported> {
        if self.slice_access(ty.named).is_some() {
            return self.unsupported("a slice's own fields");
        }

        let types = match ty.named {
            HeadRef::Named(it) if self.seen(it).get().proof_view() == ProofView::Custom => {
                return self.unsupported("the fields of a type with its own ownership");
            }
            HeadRef::Named(it) => {
                self.check_field_contracts(it, ty)?;
                self.declared_fields(it, ty)
            }
            _ => vec![ty.parts.clone()],
        };

        let mut variants = Vec::new();
        for its_types in &types {
            let mut fields = Vec::new();
            for field in its_types {
                fields.push(self.scheme(field));
            }
            self.add_private_schemes(ty, &mut fields);
            variants.push(self.exprs.list(&fields));
        }
        Ok(self.exprs.list(&variants))
    }

    // Subtypes

    /// Whether it has a lifetime that the borrow checker lets vary, and the logic doesn't.
    pub(crate) fn has_unvarying(&self, whole: &Type<'a>) -> bool {
        for ty in &with_all_parts(whole) {
            let (Head::Named(id), Some(definition)) = (ty.head, self.definition(ty.named)) else {
                continue;
            };
            for (position, part) in self.named_arguments(ty) {
                if self.plan.summaries().is_unvarying(id, position)
                    && definition.variances().get(position).copied() != Some(Variance::Invariant)
                    && !matches!(part, Some(it) if self.lifetimes_in(it).is_empty())
                {
                    return true;
                }
            }
        }
        false
    }

    /// The type varies as its lifetimes do. Those that can't vary are equal, so it is carried along them.
    pub(crate) fn subtyping(
        &self,
        ty: &Type<'a>,
        variances: &[(Expr<'a>, Variance)],
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, mut rest, mut proofs) = (self.exprs, self.exprs.the("varies"), Vec::new());
        let (mut sources, mut varied, mut moving) = (Vec::new(), Vec::new(), Vec::new());
        for (position, &(lifetime, variance)) in variances.iter().enumerate() {
            let (source, target) = (
                self.at_position("from", position),
                self.at_position("to", position),
            );
            let (proof, is_fixed) = (x.field(rest, "0"), variance == Variance::Invariant);
            proofs.push((source, proof));
            sources.push((lifetime, source));
            varied.push((lifetime, if is_fixed { source } else { target }));
            moving.push((lifetime, if is_fixed { x.on(proof) } else { target }));
            rest = x.field(rest, "1");
        }

        let (from, to, between) = (
            self.with_lifetimes(ty, &sources),
            self.with_lifetimes(ty, &varied),
            self.with_lifetimes(ty, &moving),
        );
        let mut proof = self.subtype(&from, &to, &proofs)?;
        if varied != moving {
            proof = x.call(
                "forward",
                &[
                    x.along(x.call(
                        "Subtype",
                        &[self.type_name(&from), self.type_name(&between)],
                    )),
                    proof,
                ],
            );
        }
        Ok(x.function(&["from", "to", "varies"], proof))
    }

    /// `proofs` has an inclusion for each lifetime on the side that they vary from.
    fn subtype(
        &self,
        from: &Type<'a>,
        to: &Type<'a>,
        proofs: &[(Expr<'a>, Expr<'a>)],
    ) -> Result<Expr<'a>, Unsupported> {
        let (mut fold, mut visit) = (Fold::new(), Visit::Enter(Varied::Whole(from, to)));
        loop {
            visit = match visit {
                Visit::Enter(Varied::Whole(from, to)) => self.whole_subtype(
                    &mut fold, from, to, proofs,
                )?,
                Visit::Enter(Varied::Argument(from, to, position)) => self.argument_subtype(
                    &mut fold, from, to, position, proofs,
                )?,
                Visit::Leave(rule, parts) => fold.value(self.subtype_by(rule, &parts)),
                Visit::Done(proof) => return Ok(proof),
            };
        }
    }

    fn whole_subtype<'t>(
        &self,
        fold: &mut Fold<Varied<'t, 'a>, ByParts<'t, 'a>, Expr<'a>>,
        from: &'t Type<'a>,
        to: &'t Type<'a>,
        proofs: &[(Expr<'a>, Expr<'a>)],
    ) -> Result<Visit<Varied<'t, 'a>, ByParts<'t, 'a>, Expr<'a>>, Unsupported> {
        let x = self.exprs;
        if self.type_name(from) == self.type_name(to) || self.pointer_scalar(from).is_some() {
            return Ok(fold.value(x.call("sub_refl", &[self.type_name(to)])));
        }
        let (rule, old, new) = match (from.form(), to.form()) {
            (Form::Reference(Access::Unique, old), Form::Reference(_, new)) => {
                return Ok(fold.value(self.by_inclusion("sub_mut", old, new, proofs)));
            }
            (Form::Reference(Access::Pinned, old), Form::Reference(_, new)) => {
                return Ok(fold.value(self.by_inclusion("sub_pin_mut", old, new, proofs)));
            }
            (Form::Reference(Access::Shared, old), Form::Reference(_, new)) => (
                ByParts::Rule(self.by_inclusion("sub_ref", old, new, proofs)),
                &old.target,
                &new.target,
            ),
            (
                Form::Slice {
                    is_mut,
                    elements: old,
                },
                Form::Slice { elements: new, .. },
            ) => {
                if *is_mut {
                    return Ok(fold.value(self.by_inclusion("sub_mut_slice", old, new, proofs)));
                }
                (
                    ByParts::Rule(self.by_inclusion("sub_ref_slice", old, new, proofs)),
                    &old.target,
                    &new.target,
                )
            }
            (Form::Object { object: old, .. }, Form::Object { object: new, .. })
            | (Form::PinnedObject(old), Form::PinnedObject(new)) => (
                ByParts::Rule(self.by_inclusion("sub_object", old, new, proofs)),
                &old.target,
                &new.target,
            ),
            (Form::BoxedObject(old), Form::BoxedObject(new)) => (
                ByParts::Rule(x.call("sub_object", &[x.call("within_itself", &[x.list(&[])])])),
                old,
                new,
            ),
            (Form::Dyn(old), Form::Dyn(new)) => {
                return Ok(fold.value(x.call("sub_bounds", &[self.inclusion(*old, *new, proofs)])));
            }
            (
                Form::Array {
                    element: old,
                    length,
                },
                Form::Array { element: new, .. },
            ) => (ByParts::Array(length), old, new),
            _ if matches!(from.head, Head::Named(_) | Head::Tuple) => {
                let mut arguments = Vec::new();
                for (position, _) in self.named_arguments(from).into_iter().rev() {
                    arguments.push(Varied::Argument(from, to, position));
                }
                return Ok(fold.after(arguments, ByParts::Declared(from, to)));
            }
            _ => return self.unsupported("a lifetime in a pointer or a function"),
        };
        Ok(fold.after(vec![Varied::Whole(old, new)], rule))
    }

    fn argument_subtype<'t>(
        &self,
        fold: &mut Fold<Varied<'t, 'a>, ByParts<'t, 'a>, Expr<'a>>,
        from: &'t Type<'a>,
        to: &'t Type<'a>,
        position: usize,
        proofs: &[(Expr<'a>, Expr<'a>)],
    ) -> Result<Visit<Varied<'t, 'a>, ByParts<'t, 'a>, Expr<'a>>, Unsupported> {
        let (x, variance) = (self.exprs, self.variance(from.named, position));
        let (sub, sup) = match variance {
            Variance::Invariant => return Ok(fold.value(x.library("sub_fixed"))),
            Variance::Covariant => (from, to),
            Variance::Contravariant => (to, from),
        };
        let Some(index) = position.checked_sub(from.lifetimes.len()) else {
            let both = sub.lifetimes.get(position).zip(sup.lifetimes.get(position));
            let (old, new) = self.found(both, Flaw::IllKinded)?;
            let proof = x.call("sub_region", &[self.inclusion(*old, *new, proofs)]);
            return Ok(fold.value(if variance == Variance::Covariant {
                proof
            } else {
                x.call("sub_contra", &[proof])
            }));
        };
        if self.bound_at(from.named, index).is_some() {
            return Ok(fold.value(x.library("sub_fixed")));
        }

        let both = sub.parts.get(index).zip(sup.parts.get(index));
        let (old, new) = self.found(both, Flaw::IllKinded)?;
        let part = Varied::Whole(old, new);
        Ok(if variance == Variance::Covariant {
            Visit::Enter(part)
        } else {
            fold.after(vec![part], ByParts::Rule(x.library("sub_contra")))
        })
    }

    fn subtype_by(&self, rule: ByParts<'_, 'a>, parts: &[Expr<'a>]) -> Expr<'a> {
        let x = self.exprs;
        match rule {
            ByParts::Rule(rule) => x.apply(rule, parts),
            ByParts::Array(length) => x.apply(x.call("sub_array", &[self.constant(length)]), parts),
            ByParts::Declared(from, to) => {
                let mut rest = x.library("sub_nothing");
                for argument in parts {
                    rest = x.call("sub_args", &[*argument, rest]);
                }
                x.call(
                    "sub_declared",
                    &[self.type_name(from), self.type_name(to), x.refl(), rest],
                )
            }
        }
    }

    /// The rule, at the inclusion of their lifetimes.
    fn by_inclusion(
        &self,
        rule: &str,
        from: &Borrowed<'a>,
        to: &Borrowed<'a>,
        proofs: &[(Expr<'a>, Expr<'a>)],
    ) -> Expr<'a> {
        self.exprs.call(rule, &[self.inclusion(from.lifetime, to.lifetime, proofs)])
    }

    fn inclusion(
        &self,
        longer: Expr<'a>,
        shorter: Expr<'a>,
        proofs: &[(Expr<'a>, Expr<'a>)],
    ) -> Expr<'a> {
        for (lifetime, proof) in proofs {
            if longer != shorter && (*lifetime == longer || *lifetime == shorter) {
                return *proof;
            }
        }
        self.exprs.call("within_itself", &[shorter])
    }
}

fn refl_if<'a>(x: &'a crate::terms::expr::Exprs, applies: bool) -> Expr<'a> {
    if applies {
        x.constantly(x.refl())
    } else {
        x.unit()
    }
}
