// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::{ItemId, Name, Span};
use body::{Callee, Coroutine, Declaration, Function, Home, Operand, Site, Statement, Variable};
use expecting::{ExpectInInterner, new_item};
use known::{Body, Listing, Marks, Source, admit_unproved};
use lower::{Context, Error, Lowered, Scratch};
use scribe::{Plan, Scribe};
use types::{
    Definition, DropUse, FAMILY_TYPE, FullName, Generics, Head, Impl, Implementation, Inline,
    IntTy, Interner, Item, ItemKind, Items, LangItem, Lifetime, Origin, Owner, Parameter, Part,
    ProofView, Scalar, Signature, Tested, Trait, Ty, Variance, Visibility,
};

/// A function that is being written, and the items around it.
#[derive(Drop)]
pub(crate) struct Fixture {
    pub(crate) items: Items,
    pub(crate) types: Interner,
    pub(crate) builder: Scribe,
    parameters: Vec<Parameter>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Outcome {
    /// By admission.
    Refused,
    Failed(Error),
    Lowered,
}

pub(crate) fn site() -> Site {
    Site::at(Span::new(0, 0))
}

fn generics(parameters: Vec<Parameter>, inherited: u32) -> Generics {
    Generics::new(Vec::new(), parameters, Vec::new(), Vec::new(), inherited)
}

fn narrow(count: usize) -> u32 {
    u32::try_from(count).expect("there are few")
}

fn word_in(types: &mut Interner) -> Ty {
    types.intern(Head::Scalar(Scalar::Int(IntTy::Usize)), &[], &[])
}

fn bound_in(types: &mut Interner, trait_id: ItemId, subject: Ty) -> Ty {
    types.intern(
        Head::Bound {
            binds: 0,
            trait_id,
            has_self: true,
        },
        &[],
        &[subject],
    )
}

/// From so many words to a word.
fn function_in(types: &mut Interner, operands: usize) -> Ty {
    let head = Head::Function {
        binds: 0,
        is_unsafe: false,
    };
    let words = vec![word_in(types); operands.saturating_add(1)];
    types.intern(head, &[], &words)
}

fn signature(owner: Owner, ty: Ty, how: Implementation) -> ItemKind {
    ItemKind::Function(Signature::new(owner, None, ty, how, false, Inline::Unmarked))
}

/// `Self` and its witness.
fn in_trait(trait_id: ItemId) -> (Interner, Vec<Parameter>) {
    let mut types = Interner::new(2);
    let bound = bound_in(&mut types, trait_id, Ty::from_index(0));
    let parameters = vec![
        Parameter::Type(Name::new("Self")),
        Parameter::Witness(bound),
    ];
    (types, parameters)
}

/// `Self`, the outer witness, `T` and the family's witness.
fn in_family(outer: ItemId, family: ItemId) -> (Interner, Vec<Parameter>) {
    let mut types = Interner::new(4);
    let head = Head::Bound {
        binds: 0,
        trait_id: family,
        has_self: true,
    };
    let parameters = vec![
        Parameter::Type(Name::new("Self")),
        Parameter::Witness(bound_in(&mut types, outer, Ty::from_index(0))),
        Parameter::Type(Name::new("T")),
        Parameter::Witness(types.intern(head, &[], &[0, 1, 2].map(Ty::from_index))),
    ];
    (types, parameters)
}

impl Fixture {
    pub(crate) fn new() -> Self {
        Fixture {
            items: Items::new(),
            types: Interner::new(0),
            builder: Scribe::new(),
            parameters: Vec::new(),
        }
    }

    pub(crate) fn ty(&mut self, head: Head, children: &[Ty]) -> Ty {
        self.types.intern(head, &[], children)
    }

    pub(crate) fn word(&mut self) -> Ty {
        word_in(&mut self.types)
    }

    pub(crate) fn pointer(&mut self, operands: usize) -> Ty {
        function_in(&mut self.types, operands)
    }

    pub(crate) fn declare(&mut self, ty: Ty, home: Home) -> Variable {
        self.builder.declare(Declaration {
            site: site(),
            ty,
            is_mutable: true,
            is_pinned: false,
            home,
        })
    }

    /// It has one method, which takes one operand.
    pub(crate) fn add_trait(
        &mut self,
        name: &str,
        lang: Option<LangItem>,
        is_marker: bool,
    ) -> ItemId {
        let path = FullName::root(name);
        let (id, method) = (path.id(), path.child("method"));

        let (types, parameters) = in_trait(id);
        let parts = vec![Part::Type(Name::new("Self"))];
        let it = Trait::new(is_marker, false, parts, vec![method.id()], Vec::new());
        self.add(
            path,
            lang,
            types,
            generics(parameters, 0),
            ItemKind::Trait(it),
        );

        let (mut types, parameters) = in_trait(id);
        let ty = function_in(&mut types, 1);
        let kind = signature(Owner::Trait(id, 0), ty, Implementation::Written);
        self.add(method, None, types, generics(parameters, 2), kind);
        id
    }

    /// `trait Lend { type Of<T>; }`, whose family also has a witness that its type has this trait.
    pub(crate) fn add_family(&mut self, shown: ItemId) -> ItemId {
        let outer = FullName::root("Lend");
        let (outer_id, path) = (outer.id(), outer.child("Of"));

        let (types, parameters) = in_trait(outer_id);
        let parts = vec![Part::Type(Name::new("Self")), Part::Family(path.id())];
        let it = Trait::new(false, false, parts, Vec::new(), Vec::new());
        let kind = ItemKind::Trait(it);
        self.add(outer, None, types, generics(parameters, 0), kind);

        let (mut types, parameters) = in_family(outer_id, path.id());
        let own = types.intern(Head::Part(FAMILY_TYPE), &[], &[Ty::from_index(3)]);
        let parts = vec![
            Part::Type(Name::new("Self")),
            Part::Type(Name::new("Of")),
            Part::Witness(bound_in(&mut types, shown, own)),
        ];
        let it = Trait::new(false, false, parts, Vec::new(), Vec::new());
        self.add(
            path,
            None,
            types,
            generics(parameters, 2),
            ItemKind::Trait(it),
        )
    }

    /// The function has the family's parameters, as a constant in one of its bounds does.
    pub(crate) fn enter_family(&mut self, family: ItemId) {
        let (types, parameters) = in_family(ItemId::root("Lend"), family);
        self.types = types;
        self.parameters = parameters;
    }

    /// A witness that `usize` has the trait.
    pub(crate) fn add_impl(&mut self, trait_id: ItemId) -> Ty {
        let mut types = Interner::new(0);
        let own = word_in(&mut types);
        let bound = bound_in(&mut types, trait_id, own);

        let it = Impl::new(own, Some(bound), Vec::new(), Origin::Written);
        let (path, generics) = (FullName::root("impl"), generics(Vec::new(), 0));
        let id = self.add(path, None, types, generics, ItemKind::Impl(it));
        self.ty(Head::Impl(id), &[])
    }

    pub(crate) fn add_type(&mut self, name: &str, lang: Option<LangItem>) -> ItemId {
        self.add_generic_type(name, lang, Vec::new())
    }

    fn add_generic_type(
        &mut self,
        name: &str,
        lang: Option<LangItem>,
        parameters: Vec<Parameter>,
    ) -> ItemId {
        let it = Definition::new(
            Origin::Written,
            ProofView::Plain,
            true,
            false,
            None,
            vec![Variance::Invariant; parameters.len()],
            vec![DropUse::Ignores; parameters.len()],
            Vec::new(),
        );
        let types = Interner::new(narrow(parameters.len()));
        self.add(
            FullName::root(name),
            lang,
            types,
            generics(parameters, 0),
            ItemKind::Type(it),
        )
    }

    /// It asks that `usize` has each of the traits, and then for so many types.
    pub(crate) fn add_intrinsic(
        &mut self,
        name: &str,
        traits: &[ItemId],
        type_count: usize,
        operands: usize,
    ) -> ItemId {
        let mut types = Interner::new(narrow(traits.len().saturating_add(type_count)));
        let word = word_in(&mut types);
        let mut parameters = Vec::new();
        for &trait_id in traits {
            parameters.push(Parameter::Witness(bound_in(&mut types, trait_id, word)));
        }
        for _ in 0..type_count {
            parameters.push(Parameter::Type(Name::new("T")));
        }

        let ty = function_in(&mut types, operands);
        let kind = signature(
            Owner::Module,
            ty,
            Implementation::Intrinsic(Name::new(name)),
        );
        self.add(
            FullName::root(name),
            None,
            types,
            generics(parameters, 0),
            kind,
        )
    }

    /// From a pointer to a `dyn` of some traits, to one of others.
    pub(crate) fn add_upcast(&mut self, from: &[ItemId], to: &[ItemId]) -> ItemId {
        let parameters = vec![Parameter::Type(Name::new("D"))];
        let pointer = self.add_generic_type("Pointer", None, parameters);

        let (mut types, mut sides) = (Interner::new(0), Vec::new());
        for traits in [to, from] {
            let mut bounds = Vec::new();
            for &trait_id in traits {
                bounds.push(types.intern(
                    Head::Bound {
                        binds: 0,
                        trait_id,
                        has_self: false,
                    },
                    &[],
                    &[],
                ));
            }
            let object = types.intern(Head::Dyn, &[Lifetime::Static], &bounds);
            sides.push(types.intern(Head::Named(pointer), &[], &[object]));
        }

        let ty = types.intern(
            Head::Function {
                binds: 0,
                is_unsafe: false,
            },
            &[],
            &sides,
        );
        let kind = signature(Owner::Module, ty, Implementation::Upcast);
        self.add(
            FullName::root("upcast"),
            None,
            types,
            generics(Vec::new(), 0),
            kind,
        )
    }

    fn add(
        &mut self,
        path: FullName,
        lang: Option<LangItem>,
        types: Interner,
        generics: Generics,
        kind: ItemKind,
    ) -> ItemId {
        let id = path.id();
        self.items.insert(new_item(
            path,
            Visibility::Public,
            lang,
            types.finish(),
            generics,
            kind,
        ));
        id
    }

    /// With so many zeros as its operands. It declares a variable for the result.
    pub(crate) fn call(&mut self, callee: Callee, count: usize) {
        let word = self.word();
        let to = self.declare(word, Home::InLocal);

        let zeros = vec![Operand::Constant(word, 0); count];
        let (called, operands) = (self.builder.callee(callee), self.builder.operands(&zeros));
        self.builder
            .push(site(), Statement::Call(to, called, operands));
    }

    pub(crate) fn finish(&mut self, parameter_count: u32) -> Function {
        let word = self.word();
        let types = std::mem::replace(&mut self.types, Interner::new(0));
        self.builder.finish(
            types.finish(),
            generics(std::mem::take(&mut self.parameters), 0),
            parameter_count,
            word,
        )
    }

    pub(crate) fn finish_linear(&mut self, parameter_count: u32, frame: Ty) -> Coroutine {
        let word = self.word();
        let types = std::mem::replace(&mut self.types, Interner::new(0));
        let plan = Plan {
            frame,
            poll: frame,
            shared: Vec::new(),
            is_linear: true,
        };
        self.builder.finish_coroutine(
            types.finish(),
            generics(Vec::new(), 0),
            parameter_count,
            word,
            plan,
        )
    }

    /// It ends the body with an abort.
    pub(crate) fn lower(&mut self, parameter_count: u32) -> Outcome {
        self.builder.push(site(), Statement::Unreachable);
        let function = self.finish(parameter_count);
        self.lower_source(Source::Function(&function))
    }

    pub(crate) fn lower_source(&mut self, source: Source<'_>) -> Outcome {
        assert!(
            self.items.close().is_ok(),
            "each item that is named is here"
        );
        lower_among(&self.items, source)
    }
}

fn lower_among(items: &Items, source: Source<'_>) -> Outcome {
    let mut tested = Tested::new(items);
    let (mut marks, mut listing, local) = (tested.marks(), Listing::new(), Vec::new());
    match admit(&mut tested, &mut marks, &mut listing, &local, source) {
        Some((id, body)) => lower(id, body),
        None => Outcome::Refused,
    }
}

fn admit<'a, 't: 'a>(
    tested: &mut Tested<'t>,
    marks: &'a mut Marks,
    listing: &'a mut Listing,
    local: &'a [Item],
    source: Source<'a>,
) -> Option<(ItemId, Body<'a>)> {
    let sources = [(ItemId::root("f"), source)];
    let admission = admit_unproved(tested, marks, listing, local, &sources)?;
    let bodies = admission.bodies.as_slice();
    assert!(bodies.len() == 1);
    let (id, body) = bodies[0];
    Some((id, body))
}

fn lower(id: ItemId, body: Body<'_>) -> Outcome {
    let (mut scratch, mut out) = (Scratch::new(), Lowered::new());
    let lowered = match body {
        Body::Function(it) => Context::function(it, id, &mut scratch, &mut out),
        Body::Coroutine(it) => Context::coroutine(it, id, &mut out),
    };
    match lowered {
        Ok(()) => Outcome::Lowered,
        Err(error) => Outcome::Failed(error),
    }
}
