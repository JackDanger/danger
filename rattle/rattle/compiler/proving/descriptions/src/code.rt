// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Function pointers and `dyn`. Where a header doesn't choose their contracts, a pointer promises nothing
//! and a `dyn` has its traits' default members.

pub mod groups;
mod hiding;

use crate::Error;
use crate::terms::{boolean, call, lambdas, list, variable, word};
use crate::values::related::{related_in_dyn, related_in_pointer};
use crate::values::{Arguments, Node, Region, Value, Values};
use crate::writing::{After, Draft, Wanted, description, draft, draft_list};
use antt::Term;
use base::ItemId;
use std::collections::BTreeSet;
use types::{Group, Head, HeadRef, ItemRef, KindRef, LangItem, Level, PartRef, TraitRef};
use walk::Preorder;

/// The variable for where a `dyn` is used.
const DYN_CONTEXT: &str = "this-dyn-context";

const PART_TYPE: &str = "this-part-type";

/// What stands for `Self` in one of a `dyn`'s bounds.
#[derive(Clone, Copy)]
enum Subject {
    /// In a call through the table.
    Receiver,
    /// Once the `dyn` is opened.
    Hidden { witness: usize, is_seen: bool },
    /// The variable `PART_TYPE`, which is one of the other types of such a bound.
    Part { is_seen: bool },
}

/// Whether a header has a `dyn` whose trait could name the members of a bound on a parameter or an
/// associated type. It would see the defaults, and not the members of the type that the `dyn` gives.
pub fn hides_family_members(item: ItemRef<'_>, plain_traits: &BTreeSet<ItemId>) -> bool {
    for ty in item.types() {
        if ty.head() != Head::Dyn {
            continue;
        }
        for bound in ty.children() {
            if let HeadRef::Bound { of, .. } = &bound.head_ref()
                && !plain_traits.contains(&of.item().id())
                && has_bounded_type(*of)
            {
                return true;
            }
        }
    }
    false
}

/// Whether it or a supertrait bounds a type other than `Self`. Markers don't count, since they have no members.
fn has_bounded_type(of: TraitRef<'_>) -> bool {
    let (mut walk, mut seen) = (Preorder::new(of), Vec::new());
    while let Some(declared) = walk.next() {
        if seen.contains(&declared.id()) {
            continue;
        }
        seen.push(declared.id());

        if has_bounded_family(declared) {
            return true;
        }
        for part in declared.parts() {
            if let PartRef::Witness(bound) = part
                && !bound.of.get().is_marker()
            {
                if bound.subject.head() != Head::Parameter(0) {
                    return true;
                }
                walk.push(bound.of);
            }
        }
    }
    false
}

fn has_bounded_family(declared: TraitRef<'_>) -> bool {
    for part in &declared.parts() {
        let PartRef::Family(family) = part else {
            continue;
        };

        for inner in &family.as_trait().parts() {
            if let PartRef::Witness(bound) = inner
                && !bound.of.get().is_marker()
            {
                return true;
            }
        }
    }
    false
}

fn methods_at(of: TraitRef<'_>, open: &[u32], subject: Subject) -> Term {
    let (methods, mut indexes) = (of.methods(), Vec::new());
    for (index, method) in methods.iter().enumerate() {
        let is_reached = method.is_listed(open) || !matches!(subject, Subject::Receiver);
        if is_reached && method.is_stated_by_a_dyn() {
            let lent = Term::Number(method.outlived_by_self().len() as u64);
            indexes.push(Term::pair(Term::Number(index as u64), lent));
        }
    }
    list(indexes)
}

/// The bounds that each call through a `dyn` shows of the lifetimes that it picks.
fn implied_by(bound: &Value<'_>) -> Result<Term, Error> {
    let Node::Built(HeadRef::Bound { of, .. }, written) = bound.as_added() else {
        return Err(Error::NotDescribedYet);
    };
    Ok(under_binder(&related_in_dyn(*of, written), written.inner))
}

/// The pairs of a `dyn` or a function pointer that is nested this deeply.
fn under_binder(related: &[(Region, Region)], inner: u32) -> Term {
    let mut pairs = Vec::new();
    for (shorter, longer) in related {
        pairs.push(Term::pair(shorter.describe(), longer.describe()));
    }
    lambdas(&[format!("regions-{inner}").as_str()], list(pairs))
}

impl<'a> Values<'a> {
    pub fn draft_pointer(
        &mut self,
        pointer: &Value<'a>,
        binds: u32,
        output: &Value<'a>,
        arguments: &Arguments<'a>,
    ) -> Draft<'a> {
        let (is_total, measure) = self.calling_of(pointer);
        draft(word("fn_pointer"))
            .apply(draft_signature(output, arguments))
            .apply(Term::Number(binds as u64))
            .apply(under_binder(&related_in_pointer(arguments, output), arguments.inner))
            .apply(self.draft_contract(pointer).lambda("_"))
            .apply(is_total)
            .apply(measure)
    }

    pub fn draft_dyn(&mut self, arguments: &Arguments<'a>) -> Result<Draft<'a>, Error> {
        let (mut is_send, mut is_sync, mut is_unconditional) = (false, false, false);
        let (mut its_drop, mut bounds) = (draft(word("none")), Vec::new());

        for bound in &arguments.values {
            let of = self.listed_trait(bound)?.0;
            match of.item().lang() {
                Some(LangItem::Send) => is_send = true,
                Some(LangItem::Sync) => is_sync = true,
                Some(LangItem::Unconditional) => is_unconditional = true,
                Some(LangItem::Drop) => its_drop = draft(word("some")).apply(self.draft_listed(
                    bound,
                    None,
                    Subject::Receiver,
                )?),
                _ if of.get().is_marker() => {}
                _ => bounds.push(bound.clone()),
            }
        }

        // The header's choice may be for another `dyn` with the same bound.
        let mut traits = Vec::new();
        for bound in bounds {
            let members = if is_unconditional {
                None
            } else {
                self.choice_for(&bound)
            };
            traits.push(draft(self.draft_listed(&bound, members, Subject::Receiver)));
        }
        let marked = call(word("dyn"), arguments.describe_regions())
            .apply(boolean(is_send))
            .apply(boolean(is_sync));
        let whole = draft(marked)
            .apply(its_drop)
            .apply(draft_list(traits))
            .apply(self.draft_hiding(&arguments.values, is_unconditional));
        Ok(draft(word("with_its_context")).apply(whole.lambda(DYN_CONTEXT)))
    }

    /// One of a `dyn`'s bounds, with these members or else its trait's defaults.
    pub fn listed(&mut self, bound: &Value<'a>, members: Option<Term>) -> Result<Term, Error> {
        let listed = self.draft_listed(bound, members, Subject::Receiver)?;
        self.write(listed)
    }

    fn draft_listed(
        &mut self,
        bound: &Value<'a>,
        members: Option<Term>,
        subject: Subject,
    ) -> Result<Draft<'a>, Error> {
        let (of, binds) = self.listed_trait(bound)?;
        if let Some(group) = &Group::of(of) {
            return self.draft_in_group(bound, group, subject);
        }

        let open = self.open_in(bound);
        let members = match members {
            Some(members) => draft(lambdas(&["_", "_"], word("some").apply(members))),
            None => self.draft_at_subject(bound, "-defaults", subject)?,
        };

        Ok(Draft::record(vec![
            (
                String::from("bound"),
                self.draft_in_context(bound, subject)?
            ),
            (String::from("members"), members),
            (String::from("binds"), draft(Term::Number(binds as u64))),
            (String::from("implied"), draft(implied_by(bound)?)),
            (
                String::from("methods"),
                draft(methods_at(of, &open, subject))
            ),
            (String::from("place"), draft(word("in_no_group"))),
        ]))
    }

    /// The `Drop<m>` of `dyn Drop<m>`.
    pub fn listed_drop(&mut self, levels: Vec<Option<Level>>) -> Result<Value<'a>, Error> {
        let Some(KindRef::Trait(of)) = self.items.lang(LangItem::Drop).map(|it| it.kind()) else {
            return Err(Error::NoPlace);
        };
        let mut arguments = Arguments::none();
        arguments.levels = levels;
        Ok(self.add(Node::Built(
            HeadRef::Bound {
                of,
                binds: 0,
                has_self: false,
            },
            arguments,
        )))
    }

    /// The `Drop` among a `dyn`'s bounds.
    pub fn drop_in(&self, object: &Value<'a>) -> Result<Value<'a>, Error> {
        if let Some((_, bounds)) = object.as_added().spelled_out() {
            for bound in &bounds.values {
                if self.listed_trait(bound)?.0.item().lang() == Some(LangItem::Drop) {
                    return Ok(bound.clone());
                }
            }
        }
        Err(Error::NoPlace)
    }

    /// The type of the contract of a function pointer, or of one of a `dyn`'s bounds.
    pub fn contract_type(&mut self, code: &Value<'a>) -> Result<Term, Error> {
        let ty = match self.node(code) {
            Node::Pointer(_, output, arguments) => draft(word("PointerContract").at_levels(
                arguments.describe_levels(),
            )).apply(draft_signature(&output, &arguments)),
            _ => draft(word("DynMembers")).apply(self.draft_at_dyn(code, "")?),
        };
        self.write(ty)
    }

    pub fn draft_contract(&mut self, code: &Value<'a>) -> Draft<'a> {
        match (self.choice_for(code), self.node(code)) {
            (Some(chosen), _) => draft(chosen),
            (None, Node::Pointer(_, output, arguments)) => draft(word("no_promises").at_levels(
                arguments.describe_levels(),
            )).apply(draft_signature(&output, &arguments)),
            (None, _) => Draft::Wanted(Wanted::DefaultContract(code.clone())),
        }
    }

    /// The bound's trait may mention a `dyn` whose contract leads back here, so this raises `depth` as `pass` does.
    pub fn draft_default_contract(&mut self, bound: &Value<'a>) -> Draft<'a> {
        let outer = self.depth;
        if outer >= self.items.get().limits().search_depth() {
            return Draft::Written(Err(Error::AtSearchLimit));
        }

        self.depth = outer + 1;
        draft(word("given_defaults"))
            .apply(self.draft_at_dyn(bound, ""))
            .apply(self.draft_at_dyn(bound, "-defaults"))
            .then(After::RestoreDepth(outer))
    }

    /// A bound's trait, with each argument read where the `dyn` is, and not inside one of its methods.
    fn draft_in_context(
        &mut self,
        bound: &Value<'a>,
        stand_in: Subject,
    ) -> Result<Draft<'a>, Error> {
        let Node::Built(HeadRef::Bound { of, .. }, mut written) = self.node(bound) else {
            return Err(Error::NotDescribedYet);
        };

        let stem = self.unused_name("this-dyn");
        let mut names: Vec<(String, Draft<'a>)> = Vec::new();
        for region in &mut written.regions {
            let name = format!("{stem}-{}", names.len());
            let outer = call(
                word("region_at"),
                vec![variable(DYN_CONTEXT), region.describe()],
            );
            names.push((format!("{name}-region"), draft(outer)));
            *region = Region::Named(name);
        }
        for value in &mut written.values {
            if !self.is_constant(value) && self.as_open(value).is_none() {
                let name = format!("{stem}-{}", names.len());
                let outer = draft(word("type_at").apply(variable(DYN_CONTEXT)));
                names.push((format!("{name}-type"), outer.apply(description(value))));
                *value = self.add(Node::Type(name));
            }
        }
        self.draft_under_names(of, &written, names, "", stand_in)
    }

    /// A bound's trait, or a definition beside it, as a function of a tag and the lifetimes that it binds.
    fn draft_at_dyn(&mut self, bound: &Value<'a>, suffix: &str) -> Result<Draft<'a>, Error> {
        self.draft_at_subject(bound, suffix, Subject::Receiver)
    }

    fn draft_at_subject(
        &mut self,
        bound: &Value<'a>,
        suffix: &str,
        stand_in: Subject,
    ) -> Result<Draft<'a>, Error> {
        let Node::Built(HeadRef::Bound { of, .. }, written) = self.node(bound) else {
            return Err(Error::NotDescribedYet);
        };
        self.draft_under_names(of, &written, Vec::new(), suffix, stand_in)
    }

    /// The arguments may cite `names`, which may cite the lifetimes that the bound binds.
    fn draft_under_names(
        &mut self,
        of: TraitRef<'a>,
        written: &Arguments<'a>,
        mut names: Vec<(String, Draft<'a>)>,
        suffix: &str,
        stand_in: Subject,
    ) -> Result<Draft<'a>, Error> {
        // The trait's last parameter is its witness, and the bound goes on with its associated types.
        let mut arguments = Arguments::none();
        arguments.regions = written.regions.clone();
        arguments.levels = written.levels.clone();
        let subject = self.add(Node::Type(String::from("this-dyn")));
        arguments.values.push(subject.clone());
        let mut quoted = Vec::new();
        for value in &written.values {
            let ty = match (self.as_open(value), stand_in) {
                (Some(index), Subject::Hidden { witness, is_seen }) => draft(left_open(
                    witness, index, is_seen,
                )),
                // No listed method has it in its signature, so only its values matter.
                (Some(index), _) => draft(left_open(0, index, false)),
                // Its default members say nothing of the output, so only that type's name matters.
                (None, Subject::Receiver) if of.item().lang() == Some(LangItem::Future) => draft(
                    word("part_self"),
                ).apply(description(value))
                    .apply(boolean(false))
                    .apply(variable("this-tag")),
                (None, Subject::Receiver) => {
                    arguments.values.push(value.clone());
                    continue;
                }
                (None, _) => draft(word("quoted")).apply(description(value)),
            };
            let name = format!("this-argument-{}", quoted.len());
            quoted.push((format!("{name}-type"), ty));
            arguments.values.push(self.add(Node::Type(name)));
        }
        let count = of.split_parameters().0.len();
        let count = count.min(arguments.values.len());
        let types = arguments.values.split_off(count);

        let witness = self.defaulted_in_dyn(of, &subject, &arguments, &types)?;
        let own = match stand_in {
            Subject::Receiver => word("dyn_self"),
            Subject::Hidden { is_seen, .. } => word("hidden_self").apply(boolean(is_seen)),
            Subject::Part { is_seen } => word("part_self")
                .apply(variable(PART_TYPE))
                .apply(boolean(is_seen)),
        };
        let mut body = draft(own.apply(variable("this-tag"))).let_in(
            "this-dyn-type",
            self.draft_of_trait(&arguments, &witness, suffix)?,
        );
        names.append(&mut quoted);
        while let Some((name, ty)) = names.pop() {
            body = ty.let_in(&name, body);
        }
        Ok(
            body.lambda(&format!("regions-{}", written.inner))
                .lambda("this-tag"),
        )
    }

    /// The index of an associated type that a `dyn` leaves open.
    fn as_open(&self, value: &Value<'a>) -> Option<u32> {
        match self.node(value) {
            Node::Built(HeadRef::Plain(Head::Binding(index)), _) => Some(index),
            _ => None,
        }
    }

    fn open_in(&self, bound: &Value<'a>) -> Vec<u32> {
        let mut open = Vec::new();
        if let Node::Built(_, written) = self.node(bound) {
            for value in &written.values {
                if let Some(index) = self.as_open(value) {
                    open.push(index);
                }
            }
        }
        open
    }

    /// With how many lifetimes it binds.
    fn listed_trait(&self, bound: &Value<'a>) -> Result<(TraitRef<'a>, u32), Error> {
        match self.node(bound) {
            // The lifetimes that an associated type takes aren't a call's.
            Node::Built(HeadRef::Bound { of, .. }, _) if of.get().has_family() => Ok((of, 0)),
            Node::Built(HeadRef::Bound { of, binds, .. }, _) => Ok((of, binds)),
            _ => Err(Error::NotDescribedYet),
        }
    }
}

fn left_open(witness: usize, index: u32, is_seen: bool) -> Term {
    call(
        word("left_open"),
        vec![
            Term::Number(witness as u64),
            Term::Number(index as u64),
            boolean(is_seen)
        ],
    )
}

/// A function of the lifetimes that the type binds.
fn draft_signature<'a>(output: &Value<'a>, arguments: &Arguments<'a>) -> Draft<'a> {
    description(output).then(After::SignatureWith(arguments.clone()))
}

impl<'a> Arguments<'a> {
    pub fn signature_returning(&self, result_type: Term) -> Draft<'a> {
        let mut parameters = Vec::new();
        for parameter in self.values.iter().skip(1) {
            parameters.push(description(parameter));
        }
        Draft::record(vec![
            (String::from("parameters"), draft_list(parameters)),
            (String::from("result"), draft(result_type)),
        ])
        .lambda(&format!("regions-{}", self.inner))
    }
}
