// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! That a type is `Copy`.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::Need;
use crate::callees::recursion::replaced;
use crate::ownership::values::Typed;
use crate::terms::expr::{Expr, Node, count};
use crate::terms::forms::{Borrowed, Form, lang_of};
use crate::terms::instances::Type;
use crate::terms::refusals::Flaw;
use crate::walks::{Fold, Visit};
use base::ItemId;
use statements::Library;
use types::{Access, Head, HeadRef, ImplRef, KindRef, LangItem, Level, Origin, ProofView, Scalar};

const HOLDS_OPEN_FIELDS: &str =
    "a copy of another crate's struct, if a private field holds one with a field like `T::Item`";

pub(crate) const BOUNDED_ELSEWHERE: &str =
    "using a marker's bound on a type with a lifetime, where that lifetime may differ; write the bound on the parameter, like `T: Copy`";

/// What is to be shown `Copy`.
#[derive(Drop)]
enum Copied<'a> {
    Type(Type<'a>),
    /// Each of its fields.
    Variant(Vec<Type<'a>>),
}

/// What waits for the proofs of its parts.
#[derive(Drop)]
enum Copying<'a> {
    Rule(Expr<'a>),
    Tested(Tested<'a>),
    Variant,
    Data(Type<'a>),
    /// A type with its own ownership, its law, and the names of the arguments that the law bounds.
    Law(Type<'a>, Expr<'a>, Expr<'a>),
}

/// A type with fields that we can't see. The logic goes through them, as far as the arguments that
/// `marker` bounds.
#[derive(Drop)]
struct Tested<'a> {
    ty: Type<'a>,
    marker: ImplRef<'a>,
    bounded: Vec<Type<'a>>,
    // One of each for the arguments so far.
    names: Vec<Expr<'a>>,
    marks: Vec<(Expr<'a>, Expr<'a>)>,
    proofs: Vec<Expr<'a>>,
}

/// Those that it passes to its type are the type's.
fn levels_of_marker(marker: ImplRef<'_>, ty: &Type<'_>) -> Vec<Level> {
    let mut levels = vec![Level::LOGIC; marker.item().generics().levels().len()];
    for (written, given) in marker.self_ty().levels().iter().zip(ty.decided_levels()) {
        if let Some(index) = written.and_then(|it| it.as_declared())
            && let Some(level) = levels.get_mut(index as usize)
        {
            *level = given;
        }
    }
    levels
}

impl<'a> Builder<'a> {
    /// The logic's `CopyLaws`.
    pub(crate) fn copies(&mut self, ty: &Type<'a>) -> Result<Expr<'a>, Unsupported> {
        let x = self.exprs;
        if let Some(scalar) = self.pointer_scalar(ty) {
            return Ok(x.call("scalar_copies", &[scalar]));
        }

        Ok(match ty.head {
            Head::Scalar(Scalar::Char) => x.library("char_copies"),
            Head::Scalar(scalar) => x.call("scalar_copies", &[self.resolved_ty(scalar)]),
            _ if let Form::Reference(Access::Shared, it) = ty.form() => x.call(
                "ref_copies",
                &self.parts_of_reference(it),
            ),
            Head::Function { .. } => x.call(
                "pointer_copies",
                &[self.own_givens(), x.refl(), self.type_name(ty)],
            ),
            _
                if let Some(definition) = self.definition(ty.named)
                    && let Ok(data) = self.data(ty)
                    && definition
                        .bare_tag(&statements::discriminants(data))
                        .is_some() => self.copies_without_fields(ty, definition.variants().len()),
            _ => x.call("copy_laws", &[self.own_givens(), self.is_copy(ty)?]),
        })
    }

    /// A derived `==` copies such an enum even if it isn't `Copy`.
    fn copies_without_fields(&mut self, ty: &Type<'a>, variants: usize) -> Expr<'a> {
        let x = self.exprs;
        let is_unpin = self.declared_unpin(ty);
        let each = x.nested(&vec![x.unit(); variants], x.unit());
        x.call("declared_copies", &[self.declared(ty), is_unpin, each])
    }

    /// To the logic, a raw pointer is a scalar. This gives its `Ty`.
    pub(crate) fn pointer_scalar(&self, ty: &Type<'a>) -> Option<Expr<'a>> {
        let name = match ty.head {
            Head::Pointer { .. } => "raw_pointer",
            _ if lang_of(ty.named) == Some(LangItem::NonNull) => "non_null",
            _ => return None,
        };
        Some(self.import(&quote::constructor(name), &[]))
    }

    /// The logic's `IsCopy`.
    pub(crate) fn is_copy(&mut self, ty: &Type<'a>) -> Result<Expr<'a>, Unsupported> {
        let (x, mut fold, mut visit) = (
            self.exprs,
            Fold::new(),
            Visit::Enter(Copied::Type(ty.clone())),
        );
        let (mut shown, mut lacks_bound) = (Vec::new(), false);
        for _ in 0..self.plan.items().limits().max_goal_types() {
            visit = match visit {
                Visit::Enter(Copied::Type(ty)) => match self.earlier_proof(&ty, &shown) {
                    Some(proof) => fold.value(proof),
                    None => {
                        lacks_bound |= self.bound_elsewhere(&Need::IsCopy(ty.clone())).is_some();
                        match self.copy_of(&mut fold, ty) {
                            Err(_) if lacks_bound => return self.unsupported(BOUNDED_ELSEWHERE),
                            next => next?,
                        }
                    }
                },
                Visit::Enter(Copied::Variant(fields)) => fold.after(
                    fields.into_iter().map(Copied::Type).collect(),
                    Copying::Variant,
                ),
                Visit::Leave(Copying::Rule(rule), parts) => fold.value(x.apply(rule, &parts)),
                Visit::Leave(Copying::Tested(mut tested), mut proofs) => {
                    tested.proofs.append(&mut proofs);
                    self.copy_by_test(&mut fold, tested)
                }
                Visit::Leave(Copying::Variant, fields) => fold.value(x.nested(&fields, x.unit())),
                Visit::Leave(Copying::Data(ty), variants) => {
                    let proof = self.copy_of_data(&ty, &variants);
                    shown.push((self.source_type(&ty), proof));
                    fold.value(proof)
                }
                Visit::Leave(Copying::Law(ty, law, names), each) => fold.value(self.copy_by_own_law(
                    &ty, law, names, &each,
                )),
                Visit::Done(proof) if self.has_one_entry() => {
                    let claim = ("RattleTyping.Items.Markers", "HasCopy");
                    let about = [self.own_givens(), self.type_name(ty)];
                    return Ok(self.found_once(claim, &about, proof));
                }
                Visit::Done(proof) => return Ok(proof),
            };
        }
        self.unsupported("a copy of a type that is too large for `--search-depth`")
    }

    /// `shown` has each proof after its type's `SourceType`.
    fn earlier_proof(&self, ty: &Type<'a>, shown: &[(Expr<'a>, Expr<'a>)]) -> Option<Expr<'a>> {
        let wanted = self.source_type(ty);
        for (source, proof) in shown {
            if *source == wanted {
                return Some(*proof);
            }
        }
        None
    }

    fn copy_of(
        &mut self,
        fold: &mut Fold<Copied<'a>, Copying<'a>, Expr<'a>>,
        ty: Type<'a>,
    ) -> Result<Visit<Copied<'a>, Copying<'a>, Expr<'a>>, Unsupported> {
        let (x, givens) = (self.exprs, self.own_givens());
        if let Some(position) = self.position_of_need(&Need::IsCopy(ty.clone())) {
            return Ok(fold.value(
                match &self.own_instance(position, &Need::IsCopy(ty.clone())) {
                    Some(lifetimes) => x.call(
                        "assumed_copy_at",
                        &[givens, position, x.list(lifetimes), x.refl()],
                    ),
                    None => x.call("assumed_copy", &[givens, position, x.refl()]),
                },
            ));
        }

        if let Some(scalar) = self.pointer_scalar(&ty) {
            return Ok(fold.value(x.call(
                "copy_of_scalar",
                &[givens, scalar, self.copies_scalars(givens)],
            )));
        }

        let (head, covers) = (ty.head, x.pair(x.refl(), x.refl()));
        Ok(match head {
            Head::Scalar(Scalar::Char) => fold.value(x.call("copy_of_char", &[givens, x.refl()])),
            Head::Scalar(scalar) => fold.value(x.call(
                "copy_of_scalar",
                &[
                    givens,
                    self.resolved_ty(scalar),
                    self.copies_scalars(givens),
                ],
            )),
            _ if let Form::Reference(Access::Shared, it) = ty.form() => fold.value(x.apply(
                x.apply(
                    x.call("copy_of_ref", &[givens]),
                    &self.parts_of_reference(it),
                ),
                &[x.refl()],
            )),
            _ if let Form::Array { element, .. } = ty.form() => {
                let rule = x.call(
                    "copy_of_array",
                    &[givens, self.type_name(&ty), x.refl(), covers],
                );
                fold.after(vec![Copied::Type(element.clone())], Copying::Rule(rule))
            }
            Head::Function { .. } => fold.value(x.call(
                "copy_of_code",
                &[givens, self.type_name(&ty), x.refl(), x.lifted(covers)],
            )),
            _ if self.slice_access(ty.named) == Some(false) => fold.value(x.call(
                "copy_of_slice",
                &[givens, self.type_name(&ty), x.refl(), covers],
            )),
            Head::Named(id)
                if matches!(lang_of(ty.named), Some(LangItem::RefDyn | LangItem::Table)) =>
                fold.value(self.copy_of_object(id, &ty)?),
            Head::Named(id) if let Some(marker) = self.copy_with_law(id) => {
                let (mut parts, mut names) = (Vec::new(), Vec::new());
                for position in statements::bounded_arguments(marker, LangItem::Copy) {
                    let part = self.found(ty.parts.get(position).cloned(), Flaw::NoArgument)?;
                    names.push(self.type_name(&part));
                    parts.push(part);
                }
                let law = Library::Contracts.cite(marker.item().path(), "law");
                let law = self.import(&goals::at_levels(law, &levels_of_marker(marker, &ty)), &[]);
                fold.after(
                    vec![Copied::Variant(parts)],
                    Copying::Law(ty, law, x.list(&names)),
                )
            }
            Head::Named(id) if let Some(marker) = self.plan.hidden_copy(id) => {
                let mut bounded = Vec::new();
                for position in statements::bounded_arguments(marker, LangItem::Copy) {
                    bounded.push(self.found(ty.parts.get(position).cloned(), Flaw::NoArgument)?);
                }
                self.add_inner_copies(&ty, &mut bounded)?;
                let tested = Tested {
                    ty,
                    marker,
                    bounded,
                    names: Vec::new(),
                    marks: Vec::new(),
                    proofs: Vec::new(),
                };
                self.copy_by_test(fold, tested)
            }
            _ if self.has_hidden_fields(ty.named) => {
                return self.unsupported("a copy of another crate's private type");
            }
            _ => fold.after(self.variants_to_copy(&ty)?, Copying::Data(ty)),
        })
    }

    /// The associated types that its bounds say are `Copy`, which a private field may have.
    fn add_inner_copies(
        &mut self,
        ty: &Type<'a>,
        bounded: &mut Vec<Type<'a>>,
    ) -> Result<(), Unsupported> {
        let HeadRef::Named(data) = ty.named else {
            return Ok(());
        };

        let mut all = ty.parts.clone();
        for part in &self.seen(data).inner_parts() {
            let owner = self.found(all.get(part.owner).cloned(), Flaw::NoArgument)?;
            let inner = self.part_of_witness(&owner, part.index);
            if part
                .of
                .is_some_and(|of| of.item().lang() == Some(LangItem::Copy))
            {
                let subject = self.normalized_part(&self.part_of_witness(&inner, 0));
                if !self.is_stated_among(&subject, bounded.as_slice()) {
                    bounded.push(subject);
                }
            }
            all.push(inner);
        }
        Ok(())
    }

    fn is_stated_among(&self, ty: &Type<'a>, others: &[Type<'a>]) -> bool {
        let wanted = self.source_type(ty);
        for other in others {
            if self.source_type(other) == wanted {
                return true;
            }
        }
        false
    }

    /// Goes on with the next argument, or gives the proof after the last.
    fn copy_by_test(
        &mut self,
        fold: &mut Fold<Copied<'a>, Copying<'a>, Expr<'a>>,
        mut tested: Tested<'a>,
    ) -> Visit<Copied<'a>, Copying<'a>, Expr<'a>> {
        let (x, next) = (self.exprs, tested.names.len());
        if let Some(argument) = tested.bounded.get(next).cloned() {
            let (source, mark) = (self.source_type(&argument), x.number(count(next)));
            tested
                .marks
                .push((source, x.call("as_hole", &[mark, source])));
            tested.names.push(self.type_name(&argument));
            return fold.after(vec![Copied::Type(argument)], Copying::Tested(tested));
        }

        let (path, levels) = (
            tested.marker.item().path(),
            levels_of_marker(tested.marker, &tested.ty),
        );
        let cite = |part: &str| goals::at_levels(Library::Contracts.cite(path, part), &levels);
        let test = x.call(
            "copy_by_test",
            &[
                self.givens_about(&tested.ty),
                self.copies_scalars(self.givens_about(&tested.ty)),
                self.import(&cite("held"), &[]),
                self.import(&cite("held_laws"), &[]),
                x.list(&tested.names),
                x.nested(&tested.proofs, x.unit()),
                x.add(Node::Number(self.plan.unseen_nesting())),
            ],
        );
        let marked = x.field(
            replaced(x, self.source_type(&tested.ty), &tested.marks),
            "name",
        );
        if let Some(data) = self.with_open_fields(&tested.ty) {
            self.doubt = self.doubt.or(Some(HOLDS_OPEN_FIELDS));
            if self.knows_fields(&tested.ty) {
                return fold.value(self.copy_by_testing_fields(data.id(), &tested.ty, test, marked));
            }
        }
        fold.value(x.apply(test, &[marked, self.type_name(&tested.ty), x.refl()]))
    }

    /// The test computes, so it can't open a struct that has a field like `T::Item`.
    fn copy_by_testing_fields(
        &mut self,
        id: ItemId,
        ty: &Type<'a>,
        test: Expr<'a>,
        marked: Expr<'a>,
    ) -> Expr<'a> {
        let (x, mut variants) = (self.exprs, Vec::new());
        let field_of = x.call(
            "type_of_field",
            &[x.the("declarations"), self.description(ty)],
        );
        for total in self.plan.field_counts(id) {
            let mut each = Vec::new();
            for index in 0..count(*total) {
                let guide = x.apply(field_of, &[marked, x.number(index)]);
                each.push(x.apply(test, &[guide, self.private_type_name(ty, index), x.refl()]));
            }
            variants.push(x.nested(&each, x.unit()));
        }
        self.copy_of_data(ty, &variants)
    }

    /// That their impl of `Copy` is among the uses.
    fn copies_scalars(&self, givens: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        if !self.has_one_entry() || givens != self.own_givens() {
            return x.refl();
        }
        let markers = "RattleSpecs.Markers";
        let all = self.logic(
            markers,
            "unconditional",
            &[self.logic(markers, "IsScalar", &[])],
        );
        let marker = [x.number(0), x.constantly(all)];
        self.is_used(("RattleDescriptions.Use", "copy_impl"), &marker)
    }

    fn copy_of_object(&self, id: ItemId, ty: &Type<'a>) -> Result<Expr<'a>, Unsupported> {
        let x = self.exprs;
        for marker in self.plan.markers_of(id) {
            if self.plan.has_law(marker.id()) {
                let path = marker.path();
                let law = self.import(&statements::Library::Contracts.cite(path, "law"), &[]);
                let rule = x.call(
                    "copy_by_law",
                    &[
                        self.own_givens(),
                        x.field(law, "id"),
                        x.field(law, "condition"),
                        self.type_name(ty),
                    ],
                );
                let has_no_part = x.function(&["never"], x.the("never"));
                return Ok(x.apply(
                    rule,
                    &[x.refl(), x.lifted(x.pair(x.refl(), x.refl())), has_no_part],
                ));
            }
        }
        self.unsupported("a copy of a `&dyn`, with a core that has no law for it")
    }

    /// The impl of `Copy` for a type with its own ownership.
    fn copy_with_law(&self, id: ItemId) -> Option<ImplRef<'a>> {
        for marker in self.plan.markers_of(id) {
            if self.plan.has_law(marker.id())
                && let KindRef::Impl(it) = &marker.kind()
            {
                return Some(*it);
            }
        }
        None
    }

    fn copy_by_own_law(
        &self,
        ty: &Type<'a>,
        law: Expr<'a>,
        names: Expr<'a>,
        each: &[Expr<'a>],
    ) -> Expr<'a> {
        let (x, givens, same) = (
            self.exprs,
            self.own_givens(),
            Typed::fixed(self.exprs.refl()),
        );
        x.call(
            "copy_by_parts",
            &[
                self.givens_about(ty),
                x.field(law, "id"),
                x.field(law, "condition"),
                self.type_name(ty),
                x.refl(),
                x.lifted(Typed::tuple(x, &[same, same, same]).term),
                x.apply(x.call("copy_of_each", &[givens, x.refl(), names]), each),
            ],
        )
    }

    fn variants_to_copy(&mut self, ty: &Type<'a>) -> Result<Vec<Copied<'a>>, Unsupported> {
        let is_built_in =
            matches!(ty.named, HeadRef::Named(it) if !statements::has_ownership(it.item()));
        match self.definition(ty.named) {
            Some(definition) if definition.proof_view() != ProofView::Custom && !is_built_in => {
                // With no impl, it is `Copy` only by a bound.
                if matches!(definition.origin(), Origin::Written)
                    && matches!(ty.head, Head::Named(id) if self.plan.markers_of(id).is_empty())
                {
                    return self.unsupported(BOUNDED_ELSEWHERE);
                }
            }
            None if matches!(ty.head, Head::Tuple | Head::Never) => {}
            None if matches!(ty.head, Head::Parameter(index) if self.is_opened(index)) => {
                return self.unsupported("a copy of an opened `dyn`'s hidden type");
            }
            None if self.root_of(ty).is_some() => {
                return self.unsupported("a copy of an associated type that takes types");
            }
            _ => {
                return self.unsupported(if self.calling.picking.is_empty() {
                    "a copy of a pointer, or of a type with its own ownership"
                } else {
                    "an impl whose generic associated type is `Copy` because its parameter is"
                });
            }
        }

        let mut variants = Vec::new();
        for fields in self.field_types(ty) {
            variants.push(Copied::Variant(fields));
        }
        Ok(variants)
    }

    fn copy_of_data(&self, ty: &Type<'a>, variants: &[Expr<'a>]) -> Expr<'a> {
        let x = self.exprs;
        let about = [
            self.givens_about(ty),
            self.description(ty),
            self.type_name(ty),
        ];
        let rule = x.call("copy_of_data", &about);
        let mut used = x.refl();
        if self.has_one_entry() {
            let marker = self.logic("RattleDescriptions.Derived", "copy_use", &[about[1]]);
            let claim = ("RattleTyping.Givens", "UsesAbout");
            used = self.found_once(claim, &[about[0], about[2], marker], used);
        }
        x.apply(
            rule,
            &[
                used,
                self.copies_scalars(about[0]),
                x.refl(),
                self.mir_agrees(self.givens_about(ty), ty),
                x.nested(variants, x.unit()),
            ],
        )
    }

    pub(crate) fn all_field_types(&mut self, ty: &Type<'a>) -> Vec<Type<'a>> {
        let mut all = Vec::new();
        for mut fields in self.field_types(ty) {
            all.append(&mut fields);
        }
        all
    }

    /// With a word's size filled in.
    fn resolved_ty(&self, scalar: Scalar) -> Expr<'a> {
        self.exprs.call(
            "sort_ty",
            &[self.exprs.call("sort_for", &[self.scalar_ty(scalar)])],
        )
    }

    fn parts_of_reference(&self, it: &Borrowed<'a>) -> [Expr<'a>; 2] {
        [it.lifetime, self.type_name(&it.target)]
    }
}
