// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The statements that test a value, and what each arm learns.

use crate::builder::{Builder, Holes, RuledOut};
use crate::flow::control::Fork;
use crate::handles::steps::Step;
use crate::handles::{Arm, Body, Operand, Place, Statement};
use crate::ownership::places::TAG;
use crate::ownership::values::{KnownVariant, Typed, Value, field_model};
use crate::terms::expr::{Braces, Expr, Exprs, Node, count};
use crate::terms::refusals::Flaw;
use crate::{Role, Unsupported};
use types::{Head, IntTy, Scalar};

const UNNAMED_VARIANTS: usize = 4;

/// How a goal writes one type's comparisons, as tests and as claims.
#[derive(Clone, Copy)]
struct Order<'a> {
    sort: Expr<'a>,
    ty: Expr<'a>,
    equal: Expr<'a>,
    less: (Expr<'a>, Expr<'a>),
    at_most: (Expr<'a>, Expr<'a>),
}

fn natural_order<'a>(x: &'a Exprs) -> Order<'a> {
    Order {
        sort: x.call("int_sort", &[x.library("u8")]),
        ty: x.library("Natural"),
        equal: x.library("natural_eq"),
        less: (x.library("natural_lt"), x.library("NaturalLess")),
        at_most: (x.library("natural_le"), x.library("NaturalAtMost")),
    }
}

fn integer_order<'a>(x: &'a Exprs) -> Order<'a> {
    Order {
        sort: x.call("int_sort", &[x.library("i8")]),
        ty: x.library("Integer"),
        equal: x.library("integer_eq"),
        less: (x.library("integer_lt"), x.library("IntegerLess")),
        at_most: (x.library("integer_le"), x.library("IntegerAtMost")),
    }
}

/// Restates `proof`, that a test has this answer, as a claim that `omega` reads. Gives the claim and its proof.
fn compared<'a>(
    x: &'a Exprs,
    order: Order<'a>,
    test: Expr<'a>,
    holds: bool,
    proof: Expr<'a>,
) -> Option<(Expr<'a>, Expr<'a>)> {
    let Node::Apply(partial, right) = x.node(test) else {
        return None;
    };
    let Node::Apply(function, left) = x.node(partial) else {
        return None;
    };

    let (op, claim) = if function == order.equal {
        let relation = if holds {
            x.library("Equal")
        } else {
            x.library("Unequal")
        };
        (
            x.library("op_eq"),
            x.apply(relation, &[order.ty, left, right]),
        )
    } else if function == order.less.0 {
        (
            x.library("op_lt"),
            if holds {
                x.apply(order.less.1, &[left, right])
            } else {
                x.apply(order.at_most.1, &[right, left])
            },
        )
    } else if function == order.at_most.0 {
        (
            x.library("op_le"),
            if holds {
                x.apply(order.at_most.1, &[left, right])
            } else {
                x.apply(order.less.1, &[right, left])
            },
        )
    } else {
        return None;
    };

    Some((
        claim,
        x.call(
            "compared",
            &[op, order.sort, x.truth(holds), left, right, proof],
        ),
    ))
}

/// A proof that they are unequal.
pub(crate) fn numbers_differ<'a>(x: &'a Exprs, left: u32, right: u32) -> Expr<'a> {
    let test = [x.library("op_eq"), natural_order(x).sort, x.truth(false)];
    x.apply(
        x.call("compared", &test),
        &[x.number(left), x.number(right), x.refl()],
    )
}

fn key_list<'a>(x: &'a Exprs, keys: &[u64]) -> Typed<'a> {
    let mut numbers = Vec::new();
    for key in keys {
        numbers.push(x.add(Node::Number(*key)));
    }
    Typed::fixed(x.list(&numbers))
}

/// The sum of some variants' claims, and a function to it from the rule's sum. `subject` has the counts, the
/// model and those variants.
pub(crate) fn by_variant<'a>(
    x: &'a Exprs,
    subject: &[Expr<'a>],
    claims: Vec<Expr<'a>>,
    proofs: &[Expr<'a>],
) -> (Expr<'a>, Expr<'a>) {
    let each = [x.list(&claims), x.nested(proofs, x.unit())];
    (
        any_of(x, claims),
        x.apply(x.call("by_variant", subject), &each),
    )
}

pub(crate) fn any_of<'a>(x: &'a Exprs, mut claims: Vec<Expr<'a>>) -> Expr<'a> {
    let mut sum = claims.pop().unwrap_or(x.library("Never"));
    while let Some(claim) = claims.pop() {
        sum = x.call("Either", &[claim, sum]);
    }
    sum
}

/// A statement whose arms are walked one after another.
#[derive(Drop)]
pub(crate) struct Arms<'a> {
    fork: Fork<'a>,
    rests: Vec<Holes>,
    begun: usize,
    test: Test<'a>,
}

#[derive(Drop)]
enum Test<'a> {
    /// With the bodies for `true` and `false`.
    Truth(Typed<'a>, Body<'a>, Body<'a>),
    Number(Keyed<'a>, Number<'a>),
    Variant(Keyed<'a>, Tag<'a>),
}

/// The arms of a switch.
#[derive(Drop)]
struct Keyed<'a> {
    arms: Vec<Arm<'a>>,
    /// All their keys.
    listed: Vec<u64>,
    otherwise: Body<'a>,
}

#[derive(Clone, Copy)]
struct Number<'a> {
    scalar: Scalar,
    sort: Typed<'a>,
    value: Typed<'a>,
}

#[derive(Drop)]
struct Tag<'a> {
    place: Place<'a>,
    model: Expr<'a>,
    counts: Expr<'a>,
    is_tagged: Expr<'a>,
    unlisted: Vec<u64>,
}

impl<'a> Builder<'a> {
    /// Gives the body of the next arm that has to be walked. After the last, the arms join.
    pub(crate) fn next_arm(
        &mut self,
        mut arms: Arms<'a>,
        step: &Step<'a>,
    ) -> Result<Option<(Body<'a>, Arms<'a>)>, Unsupported> {
        while arms.begun < arms.rests.len() {
            let (index, rest) = (arms.begun, arms.rests[arms.begun]);
            arms.begun += 1;
            let body = match &arms.test {
                Test::Truth(test, on_true, on_false) => {
                    self.begin_answer(&arms.fork, rest, *test, index == 0, step)?;
                    Some(if index == 0 { *on_true } else { *on_false })
                }
                Test::Number(keyed, number) => {
                    Some(self.begin_number_arm(&arms.fork, rest, keyed, index, *number)?)
                }
                Test::Variant(keyed, tag) => {
                    self.begin_variant_arm(&arms.fork, rest, keyed, index, tag)?
                }
            };
            if let Some(it) = body {
                return Ok(Some((it, arms)));
            }
        }
        let Arms { fork, .. } = arms;
        self.join(fork, self.name_of(step)?)?;
        Ok(None)
    }

    pub(crate) fn after_arm(
        &mut self,
        mut arms: Arms<'a>,
        step: &Step<'a>,
    ) -> Result<Option<(Body<'a>, Arms<'a>)>, Unsupported> {
        self.end_arm(&mut arms.fork);
        self.next_arm(arms, step)
    }

    pub(crate) fn branch(
        &mut self,
        condition: Operand<'a>,
        on_true: Body<'a>,
        on_false: Body<'a>,
    ) -> Result<Arms<'a>, Unsupported> {
        let (x, (argument, test)) = (self.exprs, self.argument(condition)?);
        let (first, second) = (Holes::new(x), Holes::new(x));
        let fork = self.fork(
            "branch",
            &[argument, x.at(first.steps), x.at(second.steps)],
            &[first, second],
        );
        Ok(Arms {
            fork,
            rests: vec![first, second],
            begun: 0,
            test: Test::Truth(test.typed, on_true, on_false),
        })
    }

    fn begin_answer(
        &mut self,
        fork: &Fork<'a>,
        rest: Holes,
        test: Typed<'a>,
        answer: bool,
        step: &Step<'a>,
    ) -> Result<(), Unsupported> {
        let x = self.exprs;
        self.begin_arm(fork, rest);
        let proof = x.along(x.call(
            "decode_scalar",
            &[x.library("booleans"), x.on(self.assume("is"))],
        ));
        self.learn_answer(self.name_of(step)?, test, answer, proof);
        Ok(())
    }

    fn learn_answer(&mut self, name: &str, test: Typed<'a>, mut answer: bool, proof: Expr<'a>) {
        let x = self.exprs;
        let equation = self.equation(x.library("Boolean"), test, Typed::fixed(x.truth(answer)));
        let (mut test, mut proof) = (test.term, equation.forward(x, proof));
        while let Node::Apply(function, inner) = x.node(test)
            && function == x.library("negation")
        {
            proof = x.call("not_is", &[inner, x.truth(answer), proof]);
            (test, answer) = (inner, !answer);
        }

        let (claim, witness) = match compared(x, natural_order(x), test, answer, proof) {
            Some(found) => found,
            None => compared(x, integer_order(x), test, answer, proof).unwrap_or((
                x.call("Equal", &[x.library("Boolean"), test, x.truth(answer)]),
                proof,
            )),
        };
        let entry = self.begin_entry(name);
        self.add_part(entry, "is", claim, witness);
    }

    pub(crate) fn switch(
        &mut self,
        place: Place<'a>,
        arms: Vec<Arm<'a>>,
        otherwise: Body<'a>,
    ) -> Result<Arms<'a>, Unsupported> {
        let mut listed = Vec::new();
        for arm in &arms {
            for key in self.function.keys(*arm) {
                listed.push(*key);
            }
        }
        let keyed = Keyed {
            arms,
            listed,
            otherwise,
        };
        match self.head_of(place) {
            Head::Scalar(_) => {
                let scalar = self.as_scalar(self.head_of(place))?;
                self.switch_on_number(place, scalar, keyed)
            }
            _ => self.switch_on_variant(place, keyed),
        }
    }

    fn arm_name(&mut self) -> Result<&'a str, Unsupported> {
        let step = self.next_step()?;
        self.name_of(step)
    }

    /// Gives a `Holes` for each arm with keys, and one for the last.
    fn fork_on(
        &mut self,
        argument: Expr<'a>,
        scalar: Scalar,
        arms: &[Arm<'a>],
    ) -> (Fork<'a>, Vec<Holes>) {
        let (x, last) = (self.exprs, Holes::new(self.exprs));
        let mut rests = vec![last];
        let (mut listed, mut proofs, mut lemmas) = (
            x.call("otherwise", &[x.at(last.steps)]),
            x.at(last.proof),
            x.at(last.lemmas),
        );
        for arm in arms.iter().rev() {
            let rest = Holes::new(x);
            listed = x.call(
                "arm",
                &[
                    key_list(x, self.function.keys(*arm)).term,
                    x.at(rest.steps),
                    listed,
                ],
            );
            proofs = x.pair(x.at(rest.proof), proofs);
            lemmas = x.pair(x.at(rest.lemmas), lemmas);
            rests.push(rest);
        }
        rests.reverse();

        let all = Holes::new(x);
        x.fill(all.proof, proofs);
        x.fill(all.lemmas, lemmas);
        (
            self.fork(
                "switch",
                &[argument, self.scalar_ty(scalar), listed],
                &[all],
            ),
            rests,
        )
    }

    // Numbers

    fn switch_on_number(
        &mut self,
        place: Place<'a>,
        scalar: Scalar,
        keyed: Keyed<'a>,
    ) -> Result<Arms<'a>, Unsupported> {
        let sort = self.sort_of_keys(scalar, &keyed.listed);
        let (argument, Value { typed: value, .. }) = self.argument(Operand::Copy(
            self.function.places().root(place),
        ))?;
        let (fork, rests) = self.fork_on(argument, scalar, &keyed.arms);
        Ok(Arms {
            fork,
            rests,
            begun: 0,
            test: Test::Number(
                keyed,
                Number {
                    scalar,
                    sort,
                    value,
                },
            ),
        })
    }

    fn begin_number_arm(
        &mut self,
        fork: &Fork<'a>,
        rest: Holes,
        keyed: &Keyed<'a>,
        index: usize,
        number: Number<'a>,
    ) -> Result<Body<'a>, Unsupported> {
        let x = self.exprs;
        let (claim, body) = match keyed.arms.get(index) {
            Some(arm) => (self.is_one_of(number, self.function.keys(*arm)), arm.body()),
            None => (
                Typed::apply(
                    x,
                    x.library("IsNoneOf"),
                    &[number.sort, key_list(x, &keyed.listed), number.value],
                ),
                keyed.otherwise,
            ),
        };
        self.begin_arm(fork, rest);
        let (fact, name) = (self.assume("is"), self.arm_name()?);
        let entry = self.begin_entry(name);
        self.add_fact(entry, "is", claim, fact);
        Ok(body)
    }

    fn is_one_of(&self, number: Number<'a>, keys: &[u64]) -> Typed<'a> {
        let x = self.exprs;
        if let [key] = keys
            && matches!(number.scalar, Scalar::Int(int) if !int.is_signed())
        {
            return self.equation(
                x.library("Natural"),
                number.value,
                Typed::fixed(x.add(Node::Number(*key))),
            );
        }
        Typed::apply(
            x,
            x.library("IsOneOf"),
            &[number.sort, key_list(x, keys), number.value],
        )
    }

    // Variants

    /// A long list gets a name, or antt would write it out for each implicit argument in each arm.
    pub(crate) fn name_if_long(&mut self, counts: &[Expr<'a>]) -> Expr<'a> {
        let (x, name) = (self.exprs, format!("numbers-{}", self.declaration_count()));
        if counts.len() <= UNNAMED_VARIANTS {
            return x.list(counts);
        }
        let (ty, all) = (x.call("List", &[x.library("Natural")]), x.list(counts));
        match self.find_abbreviation(ty, all) {
            Some(earlier) => earlier,
            None => self.declare(&name, Role::Abbreviation, ty, all),
        }
    }

    /// Reads it into a local. Gives each variant's number of fields, and that the model is one of the variants.
    pub(crate) fn read_tag(
        &mut self,
        local: u32,
        place: Place<'a>,
    ) -> Result<(Expr<'a>, Expr<'a>), Unsupported> {
        let (x, ty, mut counts) = (self.exprs, self.type_of(place), Vec::new());
        for variant in 0..count(self.variant_count(place)) {
            counts.push(x.number(count(self.field_count(place, variant))));
        }
        let counts = self.name_if_long(&counts);
        self.note_opened(&ty);
        let tag = self.tag_type();
        if self.is_only_seen(place) {
            self.seen_step("seen_tag", local, &tag, place, &[counts])?;
        } else if self.is_pinned_place(place) {
            let kind = self.kind(&tag);
            self.read_pinned_tag(local, kind, place, counts)?;
        } else {
            let (found, kind) = (self.reach(place, 0)?, self.kind(&tag));
            self.step("read_tag", &[x.number(local), kind, found, counts]);
        }
        Ok((counts, self.assume("is_tagged")))
    }

    fn switch_on_variant(
        &mut self,
        place: Place<'a>,
        keyed: Keyed<'a>,
    ) -> Result<Arms<'a>, Unsupported> {
        let (x, model) = (self.exprs, self.value_at(place).model);
        let (counts, is_tagged) = self.read_tag(self.scratch(TAG), place)?;
        self.close_elements()?;
        let (fork, rests) = self.fork_on(
            x.call("move_of", &[x.number(self.scratch(TAG))]),
            Scalar::Int(IntTy::U32),
            &keyed.arms,
        );

        let mut unlisted = Vec::new();
        for variant in 0..self.variant_count(place) {
            if !keyed.listed.contains(&(variant as u64)) {
                unlisted.push(variant as u64);
            }
        }
        Ok(Arms {
            fork,
            rests,
            begun: 0,
            test: Test::Variant(
                keyed,
                Tag {
                    place,
                    model,
                    counts,
                    is_tagged,
                    unlisted,
                },
            ),
        })
    }

    /// An arm that no variant is left for has no body to walk.
    fn begin_variant_arm(
        &mut self,
        fork: &Fork<'a>,
        rest: Holes,
        keyed: &Keyed<'a>,
        index: usize,
        tag: &Tag<'a>,
    ) -> Result<Option<Body<'a>>, Unsupported> {
        let (x, counts) = (self.exprs, tag.counts);
        let (keys, body) = match keyed.arms.get(index) {
            Some(arm) => (self.function.keys(*arm), arm.body()),
            None => (tag.unlisted.as_slice(), keyed.otherwise),
        };
        self.begin_arm(fork, rest);
        if index == keyed.arms.len() && self.narrow_position(keyed, tag)? {
            return Ok(Some(body));
        }
        self.state.note_tested(tag.place);

        let lemma = if index < keyed.arms.len() {
            x.call("is_listed", &[counts, key_list(x, keys).term])
        } else {
            let (listed, own) = (key_list(x, &keyed.listed).term, key_list(x, keys).term);
            x.call("is_unlisted", &[counts, listed, own, x.refl()])
        };
        let is = self.assume("is");
        let fact = x.apply(lemma, &[tag.model, tag.is_tagged, is]);
        let [key, others @ ..] = keys else {
            self.last_step("unreachable", &[]);
            self.conclude(x.lifted(fact));
            return Ok(None);
        };

        let name = self.arm_name()?;
        if index == keyed.arms.len() {
            self.rule_out(name, keyed, tag, is);
        }
        if others.is_empty() {
            let earlier = self.state.refuted.len();
            self.learn_arm(name, tag.place, self.variant_number(*key)?, fact);
            if index == keyed.arms.len() {
                self.note_empty_field(name, tag.place)?;
                self.resume_known(earlier);
            }
        } else {
            let ((claim, proof), entry) = (
                self.some_variant(tag.place, counts, keys, fact)?,
                self.begin_entry(name),
            );
            self.add_part(entry, "is", claim, proof);
        }
        Ok(Some(body))
    }

    /// A default that the source doesn't have can't run, if one around it has ruled out what is left for it.
    fn rule_out(&mut self, name: &str, keyed: &Keyed<'a>, tag: &Tag<'a>, is: Expr<'a>) {
        let (x, now) = (
            self.exprs,
            RuledOut {
                model: tag.model,
                variants: keyed.listed.clone(),
                proof: is,
            },
        );
        let Some(earlier) = self.state.since_cut.ruled_out.replace(now) else {
            return;
        };
        let points = keyed.otherwise.points();
        if earlier.model != tag.model
            || !tag.unlisted.iter().all(|it| earlier.variants.contains(it))
            || !points.iter().all(
                |it| matches!(self.function.statement(*it), Statement::Unreachable),
            )
        {
            return;
        }

        let (mut each, mut rest, mut all) = (Vec::new(), is, keyed.listed.clone());
        for _ in &keyed.listed {
            each.push(x.field(rest, "0"));
            rest = x.field(rest, "1");
        }
        all.extend_from_slice(&earlier.variants);
        let none_left = [tag.counts, key_list(x, &all).term, x.list(&[]), x.refl()];
        let never = x.apply(
            x.call("is_unlisted", &none_left),
            &[tag.model, tag.is_tagged, x.nested(&each, earlier.proof)],
        );
        let entry = self.begin_entry(&format!("never-{name}"));
        self.add_part(entry, "", x.library("Empty"), never);
    }

    /// After an earlier test, a default says only which positions are ruled out. To list the other variants
    /// each time would make a goal grow with their number times that of the tests. Gives whether it did.
    fn narrow_position(&mut self, keyed: &Keyed<'a>, tag: &Tag<'a>) -> Result<bool, Unsupported> {
        let Some(position) = self.state.tested_position(tag.place) else {
            return Ok(false);
        };
        if tag.unlisted.len() <= 2 {
            return Ok(false);
        }

        let (x, scalar) = (self.exprs, Scalar::Int(types::IntTy::U32));
        let (sort, keys) = (
            self.sort_of_keys(scalar, &keyed.listed),
            key_list(x, &keyed.listed),
        );
        let claim = Typed::apply(x, x.library("IsNoneOf"), &[sort, keys, position]);
        let (fact, name) = (self.assume("is"), self.arm_name()?);
        let entry = self.begin_entry(name);
        self.add_fact(entry, "is", claim, fact);
        Ok(true)
    }

    fn learn_arm(&mut self, name: &str, place: Place<'a>, variant: u32, fact: Expr<'a>) {
        let same = self.same_variant(place, variant, fact);
        self.learn_tested(name, place, variant, fact);
        if let Some((other, is_too)) = same {
            self.learn_variant(name, other, variant, is_too);
        }
    }

    fn variant_number(&self, key: u64) -> Result<u32, Unsupported> {
        self.found(u32::try_from(key).ok(), Flaw::NoField)
    }

    /// What a goal calls a variant's field.
    fn payload_name(&self, place: Place<'a>, variant: u32, index: u32) -> String {
        let name = self.field_name(place, variant, index);
        if name.as_str() == "is" || name.as_str() == "ensures" {
            format!("field-{name}")
        } else {
            name
        }
    }

    /// `fact` says that the model is this variant, with its fields showing.
    pub(crate) fn learn_variant(
        &mut self,
        name: &str,
        place: Place<'a>,
        variant: u32,
        fact: Expr<'a>,
    ) {
        let (x, ty, whole) = (self.exprs, self.type_of(place), self.value_at(place));
        let (entry, mut fields) = (self.begin_entry(name), Vec::new());
        for index in 0..count(self.field_count(place, variant)) {
            let (field, field_name) = (
                self.field_type(&ty, variant, index),
                self.payload_name(place, variant, index),
            );
            fields.push(
                self.add_unknown(
                    entry,
                    &field_name,
                    &field,
                    field_model(x, whole.model, index),
                )
                .typed,
            );
        }
        for it in &self.findings(place, variant, &fields, fact) {
            self.add_part(entry, &it.name, it.claim, it.proof);
        }

        let claim = self.is_made_of(&ty, whole.typed, variant, &fields);
        self.add_fact(
            entry,
            "is",
            claim,
            self.decodes_to_fields(&ty, whole.model, fact),
        );

        self.forget_tests(place);
        let proof = x.along(x.call("variant_number", &[x.on(fact)]));
        self.state.variants.push(KnownVariant {
            place,
            variant,
            proof,
            fields,
        });
    }

    /// A loop's head can't know a variant that its body tests again, since the arms then learn others.
    pub(crate) fn forget_matched_in(&mut self, body: Body<'a>) {
        for point in body.points() {
            if let Statement::Switch(place, ..) = self.function.statement(point) {
                self.forget_tests(place);
            }
        }
    }

    /// A sum with a record for each of the variants, and its proof from the rule's sum.
    fn some_variant(
        &mut self,
        place: Place<'a>,
        counts: Expr<'a>,
        keys: &[u64],
        fact: Expr<'a>,
    ) -> Result<(Expr<'a>, Expr<'a>), Unsupported> {
        let (x, case, mut variants) = (self.exprs, self.exprs.fresh("case"), Vec::new());
        for key in keys {
            variants.push(self.variant_number(*key)?);
        }
        if let Some(named) = self.named_variants(place, counts, &variants, fact) {
            return Ok(named);
        }

        let (whole, mut claims, mut proofs) = (self.value_at(place), Vec::new(), Vec::new());
        for &variant in &variants {
            let (claim, proof) = self.one_variant(place, whole, variant, x.bound(case));
            claims.push(claim);
            proofs.push(x.lambda(case, proof));
        }

        let subject = [counts, whole.model, key_list(x, keys).term];
        let (sum, proof) = by_variant(x, &subject, claims, &proofs);
        Ok((sum, x.apply(proof, &[fact])))
    }

    /// `whole` is any value of the place's type.
    pub(crate) fn one_variant(
        &mut self,
        place: Place<'a>,
        whole: Value<'a>,
        variant: u32,
        fact: Expr<'a>,
    ) -> (Expr<'a>, Expr<'a>) {
        let (x, ty) = (self.exprs, self.type_of(place));
        let (mut types, mut values, mut fields) = (Vec::new(), Vec::new(), Vec::new());
        for index in 0..count(self.field_count(place, variant)) {
            let (field, binder) = (
                self.field_type(&ty, variant, index),
                x.fresh(&self.payload_name(place, variant, index)),
            );
            types.push((binder, self.value_type(&field)));
            values.push((
                binder,
                self.decode(&field, field_model(x, whole.model, index)),
            ));
            fields.push(Typed::fixed(x.bound(binder)));
        }
        for it in &self.findings(place, variant, &fields, fact) {
            let binder = x.fresh(&it.name);
            types.push((binder, it.claim));
            values.push((binder, it.proof));
        }

        let claim = self.is_made_of(&ty, whole.typed, variant, &fields);
        let (is, decodes) = (
            x.fresh("is"),
            self.decodes_to_fields(&ty, whole.model, fact),
        );
        let proof = if self.is_unseen(ty.named) {
            x.refl()
        } else {
            let from_term = x.call("equal_back", &[x.along(whole.typed.path)]);
            x.call("equal_in_turn", &[from_term, decodes])
        };
        types.push((is, claim.term));
        values.push((is, proof));
        (
            x.record(Braces::Telescope, &types),
            x.record(Braces::Value, &values),
        )
    }
}
