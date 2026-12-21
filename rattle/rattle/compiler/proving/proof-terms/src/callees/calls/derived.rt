// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proves that a derived comparison or hash returns what its member says.
//!
//! What is known at a return says which variants were compared, and how each field's test came out. Each such
//! fact goes to one lemma of core's `specs/Derive/`, so nothing is searched for.

mod tags;

use crate::builder::Builder;
use crate::ownership::values::Typed;
use crate::terms::expr::{Expr, Exprs, Hole, Node};
use base::ItemPath;
use types::{Head, HeadRef, LangItem, OwnerRef, Scalar, TypeRef};

#[derive(Clone, Drop)]
struct Fact<'a> {
    name: String,
    term: Expr<'a>,
    ty: Expr<'a>,
}

/// An enum's bytes, and how they go with the position of its variant.
#[derive(Clone, Copy)]
struct RawTag<'a> {
    value: Expr<'a>,
    is_tag: Expr<'a>,
    tells: Expr<'a>,
    tells_type: Expr<'a>,
}

/// One way to the return. A fact that is a sum splits it.
#[derive(Clone, Drop)]
struct Path<'a> {
    /// The next fact is the last.
    unread: Vec<Fact<'a>>,
    /// The tag of `self` and then of `other`, each with the proof that it is that.
    tags: Vec<(Expr<'a>, Expr<'a>)>,
    /// What the test compared, if it wasn't those.
    raw_tags: Vec<RawTag<'a>>,
    /// The same proofs for their ranks.
    ranks: Vec<Expr<'a>>,
    /// For each of the two, that it is some variant, and which.
    variants: (Option<(Expr<'a>, String)>, Option<(Expr<'a>, String)>),
    tests: Vec<Fact<'a>>,
    end: End,
}

/// A sum that gives a tag or a rank has paths of its own, so that they don't multiply with the return's.
#[derive(Clone, Copy, PartialEq)]
#[total]
enum End {
    Tag,
    Rank,
    Return,
}

#[derive(Drop)]
struct Method<'a> {
    x: &'a Exprs,
    lang: LangItem,
    lemmas: ItemPath,
    steps: Expr<'a>,
    left: Expr<'a>,
    right: Expr<'a>,
    returned: Expr<'a>,
    /// For a recursive type, core's `Unfolded`. The steps are then about one layer of each argument.
    unfolded: Option<Expr<'a>>,
    /// The type's contracts, and those of its variants that hold a copy.
    copying: (ItemPath, Vec<String>),
    /// Each variant's name, and each of its fields' heads.
    variants: Vec<(String, Vec<Head>)>,
    /// What the lemmas about tags take first.
    numbering: Vec<Expr<'a>>,
    /// It has the lemmas for a recursive type.
    module: ItemPath,
}

impl<'a> Builder<'a> {
    /// Asks for a claim, with this proof from what the goal knows as its answer.
    pub(crate) fn ask_answered(
        &mut self,
        name: &str,
        claim: Typed<'a>,
        proof: Expr<'a>,
    ) -> Expr<'a> {
        let (x, count) = (self.exprs, self.asked.goals.len());
        let asked = self.ask_here(name, claim);
        self.set_default_answer(count, x.function(&["before"], proof));
        asked
    }

    /// For the goal at this position, if there is one.
    pub(crate) fn set_default_answer(&mut self, position: usize, proof: Expr<'a>) {
        let (x, mut binders, mut answer) = (self.exprs, Vec::new(), self.for_any_generics(proof));
        while let Node::Pi(binder, _, inside) = x.node(answer) {
            binders.push(binder);
            answer = inside;
        }
        while let Some(binder) = binders.pop() {
            answer = x.lambda(binder, answer);
        }

        if let Some(goal) = self.asked.goals.get_mut(position) {
            goal.by_default = Some(answer);
        }
    }

    /// Gives nothing unless this is such a method, and its trait has a clause.
    fn derived_method(&self, returned: Expr<'a>) -> Option<Method<'a>> {
        let (x, function) = (self.exprs, self.own.seen.item());
        let types::KindRef::Function(function) = function.kind() else {
            return None;
        };
        let OwnerRef::Impl(owner) = function.owner() else {
            return None;
        };

        let it = owner.with_trait()?;
        let [left, right] = self.state.parameters.as_slice() else {
            return None;
        };
        if !statements::goes_by_fields(it)
            || self.is_inherited()
            || !self.own.clauses().has_ensures
        {
            return None;
        }

        let (variants, positions) = variants_of(it.bound.subject);
        let lang = it.bound.of.item().lang()?;
        let lemmas = if lang == LangItem::Hash {
            "Hashes"
        } else {
            "Paths"
        };
        let part = format!("{}-steps", self.own.seen.item().name());
        let steps = self.cite_beside(self.own, owner.item(), &part, &self.itself().arguments);
        let (is_recursive, copying) = match it.bound.subject.head_ref() {
            HeadRef::Named(ty) if self.plan.summaries().is_in_a_ring(ty.id()) => {
                (true, with_copies(ty))
            }
            _ => (false, Vec::new()),
        };
        let (steps, unfolded) = if is_recursive {
            (x.field(steps, "steps"), Some(steps))
        } else {
            (steps, None)
        };
        let mut numbering = vec![steps];
        if lang != LangItem::Hash {
            numbering.extend_from_slice(&tags::numberings(x, &positions));
        }
        Some(Method {
            x,
            lang,
            lemmas: statements::deriving_module(it.bound.of).child(lemmas),
            steps,
            left: x.field(left.original.typed.term, "now"),
            right: x.field(right.original.typed.term, "now"),
            returned,
            unfolded,
            copying: (
                statements::Library::Contracts.path(self.plan.krate()),
                copying,
            ),
            variants,
            numbering,
            module: statements::deriving_module(it.bound.of),
        })
    }

    /// The proof that a derived method may return this.
    pub(crate) fn as_derived(&self, returned: Expr<'a>) -> Option<Expr<'a>> {
        let (x, method) = (self.exprs, self.derived_method(returned)?);
        let mut entries = Vec::new();
        for entry in self.state.entries().iter().rev() {
            entries.push(Fact {
                name: x.text(entry.binder.name),
                term: x.known(*entry, None),
                ty: self.asked.parts.ty(x, *entry),
            });
        }

        let (first, on_paths) = (method.layer(method.left), method.prove(entries)?);
        let (folded, second, third, proof) = if method.lang == LangItem::Hash {
            // A derived method's own parameter `H` is called `H-own`.
            let view = x.field(x.field(x.the("generics"), "H-own-Hasher"), "state");
            let state = self.state.parameters.get(1)?.original.typed.term;
            let (before, after) = (x.field(state, "old"), x.field(state, "new"));
            let all = [method.steps, view, first, before, after, on_paths];
            let folded = x.apply(x.global(&method.module, "folded_hash"), &[view]);
            (folded, before, after, method.lemma("hashes", &all))
        } else {
            let all = [
                method.steps,
                first,
                method.layer(method.right),
                returned,
                on_paths,
            ];
            let folded = x.global(&method.module, "folded");
            (
                folded,
                method.right,
                returned,
                method.lemma("returns", &all),
            )
        };
        let Some(steps) = method.unfolded else {
            return Some(proof);
        };
        Some(x.apply(folded, &[steps, method.left, second, third, proof]))
    }
}

fn with_copies(ty: types::DataRef<'_>) -> Vec<String> {
    let mut names = Vec::new();
    if let Some(ring) = &statements::Ring::of(ty)
        && let Some(member) = ring.member(ty.id())
    {
        for constructor in &member.constructors {
            if constructor.has_copy() {
                names.push(String::from(constructor.variant.name()));
            }
        }
    }
    names
}

/// The variants, and the position at which each is written. A tuple counts as one variant.
fn variants_of(subject: TypeRef<'_>) -> (Vec<(String, Vec<Head>)>, Vec<u32>) {
    let (mut variants, mut positions) = (Vec::new(), Vec::new());
    let HeadRef::Named(ty) = subject.head_ref() else {
        let fields = subject.children().map(|it| it.head()).collect();
        return (vec![(String::new(), fields)], vec![0]);
    };
    for (position, variant, fields) in &statements::variants_in_order(ty) {
        positions.push(*position);
        variants.push((
            String::from(variant.name()),
            fields.iter().map(|it| it.1.head()).collect(),
        ));
    }
    (variants, positions)
}

impl<'a> Path<'a> {
    fn new(unread: Vec<Fact<'a>>, end: End) -> Self {
        Path {
            unread,
            tags: Vec::new(),
            raw_tags: Vec::new(),
            ranks: Vec::new(),
            variants: (None, None),
            tests: Vec::new(),
            end,
        }
    }
}

impl<'a> Method<'a> {
    fn prove(&self, facts: Vec<Fact<'a>>) -> Option<Expr<'a>> {
        let (x, whole) = (self.x, self.x.hole());
        let mut pending = vec![(whole, Path::new(facts, End::Return))];

        while let Some((hole, mut path)) = pending.pop() {
            let Some(fact) = path.unread.pop() else {
                x.fill(hole, self.conclude(path)?);
                continue;
            };
            let (mut ways, mut last) = (Vec::new(), fact.ty);
            while let Some((one, others)) = x.split(last, "Either") {
                ways.push(one);
                last = others;
            }
            if ways.is_empty() {
                self.read(fact, &mut path, &mut pending);
                pending.push((hole, path));
                continue;
            }
            ways.push(last);

            let (mut inferred, mut cases) = (Vec::new(), Vec::new());
            for ty in ways {
                inferred.push(self.lemma("SomeCase", &[x.refl()]));
                let (binder, inner, mut way) = (x.fresh("this-way"), x.hole(), path.clone());
                way.unread.push(Fact {
                    name: fact.name.clone(),
                    term: x.bound(binder),
                    ty,
                });
                pending.push((inner, way));
                cases.push(x.lambda(binder, x.at(inner)));
            }
            x.fill(
                hole,
                self.lemma(
                    "by_all_cases",
                    &[x.list(&inferred), fact.term, x.nested(&cases, x.unit())],
                ),
            );
        }
        Some(x.at(whole))
    }

    /// Each call says what the state became, and so does the end of its borrow.
    fn after_feeding(&self, mut path: Path<'a>) -> Expr<'a> {
        let x = self.x;
        let mut proof = self.lemma("no_part", &[x.refl()]);
        while let Some(fact) = path.tests.pop() {
            proof = if fact.name == "ensures" {
                self.lemma("next_part", &[fact.term, proof])
            } else {
                self.lemma("no_part", &[fact.term])
            };
        }

        let is = path.variants.0.as_ref().map_or(x.refl(), |it| it.0);
        let has_tag = match path.tags.first() {
            Some(it) => it.1,
            None => self.lemma("unread_tag", &[self.steps, self.layer(self.left)]),
        };
        self.lemma("at_variant", &[self.steps, has_tag, is, proof])
    }

    fn read(&self, fact: Fact<'a>, path: &mut Path<'a>, pending: &mut Vec<(Hole, Path<'a>)>) {
        let (x, name) = (self.x, fact.name.as_str());
        if name == "args" || name.starts_with("range") {
            return;
        }

        let fields = self.fields_of(&fact);
        match fields.as_slice() {
            [] if name == "value-is" && path.end != End::Return => path.tests.push(fact.clone()),
            [] if matches!(name, "is" | "ensures") || name.starts_with("end") => {
                path.tests.push(fact.clone())
            }
            [only] if name == "ensures" => path.tests.push(Fact {
                name: fact.name.clone(),
                ..only.clone()
            }),
            [.., last] if let Some(variant) = self.variant_in(last, self.left) => {
                path.variants.0 = Some((self.of_fields(last, &fields, &variant), variant))
            }
            [.., last] if let Some(variant) = self.variant_in(last, self.right) => {
                path.variants.1 = Some((self.of_fields(last, &fields, &variant), variant))
            }
            [value, is_tag, last] if last.name == "tells" => path.raw_tags.push(RawTag {
                value: value.term,
                is_tag: is_tag.term,
                tells: last.term,
                tells_type: last.ty,
            }),
            [value, _, last] if last.name == "has_tag" => path.tags.push((value.term, last.term)),
            [value, _, last] if last.name == "branch" => {
                let hole = x.hole();
                pending.push((hole, Path::new(vec![last.clone()], End::Tag)));
                path.tags.push((value.term, x.at(hole)));
            }
            [_, last] if last.name == "branch" => {
                let hole = x.hole();
                pending.push((hole, Path::new(vec![last.clone()], End::Rank)));
                path.ranks.push(x.at(hole));
            }
            _ => push_reversed(&mut path.unread, &fields),
        }
    }

    fn fields_of(&self, fact: &Fact<'a>) -> Vec<Fact<'a>> {
        let (x, mut fields, mut rest) = (self.x, Vec::new(), fact.ty);
        while let Node::Record(_, Some(field)) = x.node(rest) {
            fields.push(Fact {
                name: x.text(field.binder.name),
                term: x.project(fact.term, field.binder.name),
                ty: field.value,
            });
            rest = field.rest;
        }
        fields
    }

    /// The variant that a fact says this value is.
    fn variant_in(&self, fact: &Fact<'a>, value: Expr<'a>) -> Option<String> {
        let (subject, made) = self.sides(fact.ty)?;
        let head = self.head(made);
        let (_, variant) = head.as_str().rsplit_once("-make-")?;
        if subject == value {
            Some(String::from(variant))
        } else {
            None
        }
    }

    fn conclude(&self, path: Path<'a>) -> Option<Expr<'a>> {
        let (x, (left, right)) = (self.x, &path.variants);
        if path.end != End::Return {
            let (is, value) = (
                left.as_ref().or(right.as_ref())?.0,
                path.tests.first()?.term,
            );
            return Some(if path.end == End::Tag {
                self.of_tags("has_tag", &[is, value, x.refl()])
            } else {
                self.lemma("has_rank", &[self.steps, is, value])
            });
        }
        if self.lang == LangItem::Hash {
            return Some(self.after_feeding(path));
        }

        let mut tests = Vec::new();
        push_reversed(&mut tests, &path.tests);
        if !path.tags.is_empty() {
            return self.after_tags(&path, tests);
        }
        let (is_zero, rest) = (
            x.function(&["_"], x.refl()),
            self.after_ranks(&path, tests)?,
        );
        Some(self.lemma("without_ranks", &[self.steps, is_zero, rest]))
    }

    fn after_ranks(&self, path: &Path<'a>, mut tests: Vec<Fact<'a>>) -> Option<Expr<'a>> {
        let (x, (left, right)) = (self.x, &path.variants);
        let mut answers = Vec::new();
        for (name, fields) in &self.variants {
            if left.as_ref().is_some_and(|it| it.1 != *name) {
                continue;
            }
            for head in fields {
                if !tests.is_empty() {
                    answers.push(self.answer(*head, &mut tests)?);
                }
            }
        }

        let mut proof = match answers.pop() {
            Some((last, is_returned)) => self.lemma("last_field", &[self.steps, last, is_returned]),
            None => self.lemma("no_field", &[self.steps, x.refl()]),
        };
        while let Some((earlier, _)) = answers.pop() {
            proof = self.lemma("next_field", &[self.steps, earlier, proof]);
        }

        let is = |variant: &Option<(Expr<'a>, String)>| variant
            .as_ref()
            .map_or(x.refl(), |it| it.0);
        let of_fields = [self.steps, is(left), is(right), proof];
        Some(self.lemma("at_variants", &of_fields))
    }

    /// That a field's member gives some constant, and that the result is that constant if the path ends here.
    fn answer(&self, field: Head, tests: &mut Vec<Fact<'a>>) -> Option<(Expr<'a>, Expr<'a>)> {
        let sort = match field {
            Head::Scalar(Scalar::Int(it)) if it.is_signed() => "int",
            Head::Scalar(Scalar::Int(_)) => "nat",
            _ if self.lang != LangItem::PartialEq => return self.answer_of_call(tests),
            Head::Scalar(Scalar::Char) => "nat",
            Head::Scalar(Scalar::Bool) => {
                let test = tests.pop()?;
                let (left, right) = self.sides(self.sides(test.ty)?.0)?;
                return Some((
                    self.lemma("bool-tested", &[left, right, test.term]),
                    self.x.refl(),
                ));
            }
            Head::Scalar(Scalar::Float(_) | Scalar::MaybeNan(_)) => {
                return Some((tests.pop()?.term, self.x.refl()));
            }
            _ => return self.answer_of_call(tests),
        };

        let answer = if self.lang == LangItem::PartialEq {
            let test = tests.pop()?;
            let outcome = if self.head(test.ty).ends_with("Equal") {
                "same"
            } else {
                "differ"
            };
            self.lemma(&format!("{sort}-{outcome}"), &[test.term])
        } else {
            self.lemma(
                "as_answer",
                &[self.steps, self.order_of_numbers(sort, tests)?.0],
            )
        };
        Some((answer, self.x.refl()))
    }

    fn answer_of_call(&self, tests: &mut Vec<Fact<'a>>) -> Option<(Expr<'a>, Expr<'a>)> {
        let (promised, test) = (tests.pop()?, tests.pop()?);
        let (_, found) = self.sides(test.ty)?;

        let mut is = test.term;
        if self.head(found).ends_with("-make-Some") {
            is = self.lemma("inside_some", &[is, tests.pop()?.term]);
        }
        let is_returned = if self.is_constant(self.returned) {
            self.x.refl()
        } else {
            is
        };
        Some((self.lemma("from_call", &[is, promised.term]), is_returned))
    }

    /// The code asks whether one is less, and then whether it is greater. Also says if they are equal.
    fn order_of_numbers(&self, sort: &str, tests: &mut Vec<Fact<'a>>) -> Option<(Expr<'a>, bool)> {
        let first = tests.pop()?;
        if self.head(first.ty).ends_with("Less") {
            return Some((self.lemma(&format!("{sort}-less"), &[first.term]), false));
        }

        let second = tests.pop()?;
        Some(if self.head(second.ty).ends_with("Less") {
            (
                self.lemma(&format!("{sort}-greater"), &[second.term]),
                false,
            )
        } else {
            (
                self.lemma(&format!("{sort}-equal"), &[first.term, second.term]),
                true,
            )
        })
    }

    fn layer(&self, value: Expr<'a>) -> Expr<'a> {
        match self.unfolded {
            Some(it) => self.x.apply(self.x.field(it, "view"), &[value]),
            None => value,
        }
    }

    /// From the fact that a value is some variant, the same of its layer.
    fn of_layers(&self, fact: Expr<'a>) -> Expr<'a> {
        match self.unfolded {
            Some(it) => self.x.apply(self.ap(), &[self.x.field(it, "view"), fact]),
            None => fact,
        }
    }

    /// The same, with the layer in terms of the fields that are beside that fact.
    fn of_fields(&self, fact: &Fact<'a>, beside: &[Fact<'a>], variant: &str) -> Expr<'a> {
        let (x, viewed) = (self.x, self.of_layers(fact.term));
        match self.layer_of(fact, beside, variant) {
            Some(is) => x.apply(
                x.global(&ItemPath::root("std").child("Path"), "◌∙◌"),
                &[viewed, is],
            ),
            None => viewed,
        }
    }

    /// The layer of a variant that holds a copy doesn't compute, so it has a lemma with its maker's arguments.
    fn layer_of(&self, fact: &Fact<'a>, beside: &[Fact<'a>], variant: &str) -> Option<Expr<'a>> {
        if !self.copying.1.iter().any(|it| it.as_str() == variant) {
            return None;
        }
        let (x, mut made, mut arguments) = (self.x, self.sides(fact.ty)?.1, Vec::new());
        while let Node::Apply(function, argument) = x.node(made) {
            let mut given = argument;
            if let Node::Bound(binder) | Node::Known(_, Some(binder)) = x.node(argument) {
                for field in beside {
                    if field.name == x.text(binder.name) {
                        given = field.term;
                    }
                }
            }
            arguments.push(given);
            made = function;
        }
        arguments.reverse();

        let maker = self.head(made);
        let name = format!(
            "{}-layer-{variant}",
            maker.as_str().rsplit_once("-make-")?.0
        );
        Some(x.apply(x.global(&self.copying.0, &name), &arguments))
    }

    fn ap(&self) -> Expr<'a> {
        self.x.global(&ItemPath::root("std").child("Path"), "ap")
    }

    fn lemma(&self, name: &str, arguments: &[Expr<'a>]) -> Expr<'a> {
        self.x.apply(self.x.global(&self.lemmas, name), arguments)
    }

    /// An application's last two arguments.
    fn sides(&self, ty: Expr<'a>) -> Option<(Expr<'a>, Expr<'a>)> {
        if let Node::Apply(function, right) = self.x.node(ty)
            && let Node::Apply(_, left) = self.x.node(function)
        {
            return Some((left, right));
        }
        None
    }

    fn is_constant(&self, term: Expr<'a>) -> bool {
        !self.head(term).is_empty()
    }

    /// The name of the global that a term applies, or an empty one.
    fn head(&self, mut term: Expr<'a>) -> String {
        while let Node::Apply(function, _) = self.x.node(term) {
            term = function;
        }
        match self.x.node(term) {
            Node::Global(_, name) | Node::GlobalAt(_, name, _) => self.x.text(name),
            _ => String::new(),
        }
    }
}

fn push_reversed<'a>(onto: &mut Vec<Fact<'a>>, facts: &[Fact<'a>]) {
    for fact in facts.iter().rev() {
        onto.push(fact.clone());
    }
}
