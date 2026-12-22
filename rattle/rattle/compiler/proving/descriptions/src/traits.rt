// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Traits and impls.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

pub mod members;
pub mod owed;
pub mod picking;
pub mod plain;

use crate::clauses::{Clauses, special, triples};
use crate::functions::{Method, describe_signature, named};
use crate::generics::Generics;
use crate::generics::picked::{is_generic_method, is_markable, markable_methods};
use crate::terms::{
    boolean, call, generated, lambdas, lets, list, opening, record, variable, word,
};
use crate::values::{Arguments, Region, Value};
use crate::{Error, Written};
use antt::Term;
use base::{ItemId, Name};
use owed::{owed_member, specified_members};
use std::collections::BTreeMap;
use types::{
    ConstantIn, ConstantRef, FunctionRef, ImplRef, LangItem, Origin, TraitImplRef, TraitRef,
};

pub const LAST_MEMBER: &str = "is-large";

/// `ghost name: { ty } = { value };`
#[derive(Clone, Copy)]
pub struct Member<'a> {
    pub name: &'a str,
    pub ty: Option<syntax::Term<'a>>,
    pub value: Option<syntax::Term<'a>>,
}

/// A trait's, which has a type and may have a default.
#[derive(Clone, Copy)]
pub struct Declared<'a> {
    pub name: &'a str,
    ty: MemberType<'a>,
    default: Option<syntax::Term<'a>>,
}

#[derive(Clone, Copy)]
enum MemberType<'a> {
    Written(syntax::Term<'a>),
    OfConstant(types::TypeRef<'a>),
}

impl<'a> Declared<'a> {
    /// Under its trait's generics.
    fn type_in(self, written: Written<'a>) -> Result<Term, Error> {
        match (self.ty, written.item.kind()) {
            (MemberType::Written(text), _) => Ok(written.snippet(text)),
            (MemberType::OfConstant(ty), types::KindRef::Trait(of)) => {
                let (mut generics, _) = Generics::of_trait(of)?;
                Ok(Term::project(generics.own_type(ty)?, "Value"))
            }
            _ => Err(Error::NoPlace),
        }
    }
}

/// The type and the body of a function from its generics to a `Bound`, and then its ghost members.
/// `methods` are its own, in order.
pub fn describe_trait<'a>(
    written: Written<'a>,
    of: TraitRef<'a>,
    methods: &[(Written<'a>, FunctionRef<'a>)],
) -> Result<(Term, Term, Vec<Declared<'a>>), Error>
    panics_only_if { AnttMayPanic }
{
    let (mut generics, own_witness) = Generics::of_trait(of)?;
    let members = format!("Self-{}", written.item.name());

    let ghosts = declared_members(of, written.syntax)?;
    let names: Vec<&str> = ghosts.iter().map(|it| it.name).collect();
    generics.check_names(&names, &[])?;

    let mut constants = Vec::new();
    for it in of.constants() {
        constants.push(record(vec![
            ("index", Term::Number(it.index as u64)),
            ("type", generics.own_type(it.ty)?),
            ("value", Term::project(variable(&members), it.item.name())),
        ]));
    }

    let (mut described, mut indexes) = (Vec::new(), Vec::new());
    for (index, &(method, function)) in methods.iter().enumerate() {
        if is_generic_method(method.item) {
            continue;
        }
        indexes.push(Term::Number(index as u64));

        let clauses = Clauses::new(method, function)?;
        clauses.check_names(&generics, &names)?;
        described.push(describe_method(
            &mut generics,
            &clauses,
            (of, index),
            &own_witness,
            &members,
        )?);
    }

    let mut counted_at = Vec::new();
    for (index, &(method, function)) in methods.iter().enumerate() {
        if !is_markable(of, function) {
            continue;
        }
        let mut counted = word("counted_as");
        for keyword in ["total_if", "allows"] {
            let name = format!("{}-{keyword}", method.item.name());
            counted = counted.apply(Term::project(variable(&members), &name));
        }
        if !function.get().has_body() || method.never_panics() {
            described.push(counted);
            counted_at.push(Term::Number(index as u64));
        }
    }

    let record_type = members::as_declared(written, of, &mut generics, &own_witness, &names)?;
    let bound = record(vec![
        ("trait", Term::Number(written.item.id().to_bits())),
        ("parts", generics.values.parts_in_mir(&own_witness)?),
        ("Members", record_type),
        (
            "methods",
            Term::lambda(&members, opening(&members, &names, list(described)))
        ),
        ("constants", Term::lambda(&members, list(constants))),
        ("indexes", list(indexes)),
        ("counted", list(counted_at)),
        (
            "has_slot",
            boolean(methods.iter().any(|it| it.1.is_supplied()))
        ),
    ]);
    let (ty, body) = generics.into_function(word("Bound"), bound);
    Ok((ty, body, ghosts))
}

/// One that isn't generic.
fn describe_method<'a>(
    generics: &mut Generics<'a>,
    clauses: &Clauses<'a>,
    member: (TraitRef<'a>, usize),
    own_witness: &Value<'a>,
    members: &str,
) -> Result<Term, Error>
    panics_only_if { AnttMayPanic }
{
    let (of, index) = member;
    let (method, function) = (clauses.written, clauses.function);
    if clauses.spec().is_some() {
        clauses.allow_only(&["spec"])?;
    } else {
        clauses.allow_only(&["ghost", "requires", "ensures", "requires*", "ensures*"])?;
    }
    let is_marked_default = method.never_panics() && function.get().has_body();
    if !is_marked_default && (method.has_mark("total") || method.has_mark("never_panics")) {
        return Err(Error::NoPlace);
    }

    // Each impl says when the method ends, and what it does.
    let at = method_arguments(generics, function);
    let mut parts = vec![
        (
            "signature",
            signature_of(generics, clauses, (of, index), own_witness)?
        ),
        ("triple", clauses.triple()),
        (
            "without_ghosts",
            if clauses.has(&["ghost"]) {
                word("none")
            } else {
                word("some").apply(word("no_ghosts"))
            }
        ),
        ("starred", special::starred(generics, clauses, &at)?),
        ("demanded", word("none")),
    ];
    for (keyword, supplied) in [("total_if", "always_ends"), ("allows", "does_nothing")] {
        let name = format!("{}-{keyword}", method.item.name());
        parts.push((
            keyword,
            if function.is_supplied() {
                for_any_arguments(function, supplied)
            } else {
                Term::project(variable(members), &name)
            },
        ));
    }
    match clauses.spec() {
        Some(spec) => triples::specified(clauses, word("a_method").apply(record(parts)), spec),
        None => Ok(record(parts)),
    }
}

/// A claim about the call alone.
fn for_any_arguments(function: FunctionRef<'_>, claim: &str) -> Term {
    let count = function.signature().parameters().len();
    if count == 0 {
        return word(claim);
    }

    let mut term = word(claim).apply(variable("this-call"));
    for _ in 0..count {
        term = Term::lambda("_", term);
    }
    Term::lambda("this-call", term)
}

/// Its constants, and then its ghost members.
pub fn declared_members<'a>(
    of: TraitRef<'a>,
    written: syntax::Item<'a>,
) -> Result<Vec<Declared<'a>>, Error> {
    let mut declared = Vec::new();
    for it in of.constants() {
        declared.push(Declared {
            name: it.item.name(),
            ty: MemberType::OfConstant(it.ty),
            default: None,
        });
    }
    for member in &ghost_members(written) {
        declared.push(Declared {
            name: member.name,
            ty: MemberType::Written(member.ty.ok_or(Error::NoPlace)?),
            default: member.value,
        });
    }
    Ok(declared)
}

/// The type and the body of the function that gives a ghost member's default. It takes the trait's
/// parameters, and the members before that one.
pub fn describe_default<'a>(
    written: Written<'a>,
    ghosts: &[Declared<'a>],
    index: usize,
) -> Result<Option<(Term, Term)>, Error>
    requires { index < length ghosts.now }
{
    let member = &ghosts[index];
    let Some(default) = member.default else {
        return Ok(None);
    };

    let (mut ty, mut body) = (
        hiding_members(&ghosts[index..], member.type_in(written)?),
        hiding_members(&ghosts[index..], written.snippet(default)),
    );
    for (position, earlier) in ghosts[..index].iter().enumerate().rev() {
        ty = Term::pi(
            earlier.name,
            hiding_members(&ghosts[position..], earlier.type_in(written)?),
            ty,
        );
        body = Term::lambda(earlier.name, body);
    }
    Ok(Some(Generics::new(written.item, &[])?.into_function(ty, body)))
}

/// The same, to the impl's members. `declared` are its trait's ghost members, which antt checks.
pub fn describe_impl<'a>(
    written: Written<'a>,
    it: TraitImplRef<'a>,
    declared: &[&str],
    all: &BTreeMap<ItemId, Written<'a>>,
) -> Result<(Term, Term), Error>
    panics_only_if { AnttMayPanic }
{
    let (implementation, of) = (it.implementation, it.bound.of);
    let mut generics = Generics::new(written.item, &[])?;

    // Only a foreign method's own text says what is assumed.
    if !specified_members(written).is_empty()
        && implementation
            .methods()
            .iter()
            .any(|method| method.get().is_foreign())
    {
        return Err(Error::NoPlace);
    }

    let (mut said, mut given) = (Vec::new(), Vec::new());
    // A twin's derived impl has the syntax of the trait that its `dyn` lists.
    let members = match implementation.get().origin() {
        Origin::Derived => Vec::new(),
        _ => ghost_members(written.syntax),
    };
    for member in &members {
        let (None, Some(value)) = (member.ty, member.value) else {
            return Err(Error::NoPlace);
        };
        if constant_named(of, member.name).is_some() {
            return Err(Error::NoPlace);
        }
        said.push((member.name, value));
        given.push((
            String::from(member.name),
            hiding(declared, written.snippet(value)),
        ));
    }

    for (index, name) in declared.iter().enumerate() {
        if goes_by_fields(implementation, of) || is_shown_by_fields(written, of) {
            given.push((
                String::from(*name),
                Term::project(derived_members(written)?, name),
            ));
        } else if shows_its_fields(written, it) {
            let shows = generated(written.item, &["contracts"], "drop-shows");
            given.push((String::from(*name), at_own_variables(written, shows)?));
        } else if !said.iter().any(|member| member.0 == *name) {
            let mut values = GhostValues {
                written,
                implementation: it,
                generics: &mut generics,
                declared,
                said: &said,
            };
            given.push((
                String::from(*name),
                values.value_of(name, &declared[..index])?,
            ));
        }
    }
    // Only a header has `D-is_total`.
    let is_described = !generics.has_droppable_dyn();
    let defaults = if is_described {
        constant_endings(of, false)
    } else {
        constant_endings(of, true)
    };
    let methods = implementation.methods();
    for (method, kind, none) in defaults {
        let condition = match (
            all.get(&written.item.id().child(method)),
            named(&methods, method),
        ) {
            (Some(own), Some(function)) if is_described => ending_of(
                &mut generics,
                *own,
                function,
                kind,
            )?,
            _ => none,
        };
        given.push((format!("{method}-{kind}"), condition));
    }

    let self_type = generics.own_type(implementation.self_ty())?;
    let members = Term::let_in(
        &drafts::as_self(implementation.item()),
        Term::project(self_type, "Value"),
        Term::Record(with_last(given, word("large"))),
    );
    let ty = Term::project(generics.of_implemented_trait(it, "")?, "Members");
    Ok(generics.into_function(ty, members))
}

/// An impl's method's `total_if` or `allows`, as a member.
fn ending_of<'a>(
    generics: &mut Generics<'a>,
    written: Written<'a>,
    method: FunctionRef<'a>,
    kind: &str,
) -> Result<Term, Error>
    panics_only_if { AnttMayPanic }
{
    let (clauses, at) = (
        Clauses::new(written, method)?,
        method_arguments(generics, method),
    );
    if is_generic_method(method.item()) {
        let (is_total, never_panics) = crate::clauses::beside::marks_of(&clauses)?;
        let is_marked = if kind == "total_if" {
            is_total
        } else {
            never_panics
        };
        if clauses.has(&["total_if", "panics_only_if", "spec"]) {
            return Ok(word("not_marked"));
        }

        let mut member = word("not_marked");
        if is_marked {
            member = word(&format!("marked-{kind}")).apply(generics.methods_of_bounds()?);
        }
        if kind == "allows"
            && let Some(allowance) = written.choices.allowances.get(&method.id())
        {
            member = word("listed-allows")
                .apply(crate::clauses::describe_allowance(allowance.as_str()))
                .apply(generics.methods_of_bounds()?)
                .apply(member);
        }
        return Ok(member);
    }

    let mut parameters = Vec::new();
    for ty in &clauses.parameter_types {
        parameters.push(generics.values.written_type(*ty, &at)?);
    }

    if let Some(spec) = clauses.method_rule() {
        let result = generics.values.written_type(clauses.result_type, &at)?;
        let types = vec![
            word("values_of").apply(list(parameters)),
            Term::project(result, "Value"),
        ];
        let rule = triples::rule_in(&clauses, spec, call(word("rule_over"), types))?;
        return Ok(Term::project(rule, kind));
    }

    let values = || variable("these-values");
    let guarantee = call(
        word(if kind == "total_if" {
            "ends_if"
        } else {
            "allowed_by"
        }),
        vec![
            word("Trivial"),
            values(),
            generics.methods_of_bounds()?,
            clauses.guarantee(generics, kind, word("Limit").apply(values()), values())?,
            word("no_ghosts"),
        ],
    );
    let parameters = word("values_of").apply(list(parameters));
    Ok(Term::let_in("these-values", parameters, guarantee))
}

/// The type and the body of the function from a trait's parameters to the members of a `dyn` that says
/// nothing else. It has none unless each has a default.
pub fn describe_defaults(written: Written<'_>, of: TraitRef<'_>) -> Result<(Term, Term), Error> {
    let (mut generics, witness) = Generics::of_trait(of)?;
    let mut arguments = generics.own.clone();
    arguments.values.pop();

    let ty = word("Option").apply(Term::project(
        generics.values.of_trait(&arguments, &witness, "")?,
        "Members",
    ));
    let ghosts = ghost_members(written.syntax);
    if !of.constants().is_empty() || ghosts.iter().any(|it| it.value.is_none()) {
        return Ok(generics.into_function(ty, word("none")));
    }

    let (mut names, mut given) = (Vec::new(), no_guarantees(of));
    for (index, member) in ghosts.iter().enumerate() {
        let default = generics
            .values
            .of_trait(&arguments, &witness, &format!("-default-{}", member.name))?;
        names.push((
            String::from(member.name),
            call(
                default,
                ghosts
                    .iter()
                    .take(index)
                    .map(|it| variable(it.name))
                    .collect(),
            ),
        ));
        given.push((String::from(member.name), variable(member.name)));
    }
    Ok(generics.into_function(
        ty,
        lets(
            names,
            word("some").apply(Term::Record(with_last(given, word("large")))),
        ),
    ))
}

/// A trait's default members, with each bound below it at its own defaults.
pub fn describe_defaults_below(of: TraitRef<'_>) -> Result<(Term, Term), Error> {
    let (mut generics, _) = Generics::of_trait(of)?;
    let mut own = generics.own.clone();
    let witness = own.values.pop().ok_or(Error::NoPlace)?;
    let ty = word("IfGiven").apply(generics.values.of_trait(&own, &witness, "-defaults")?);
    let body = word("given").apply(generics.values.of_trait(&own, &witness, "-defaults")?);

    let (mut in_type, mut in_body) = (Vec::new(), Vec::new());
    for (name, at, below) in &generics.unbind_members_below() {
        in_type.push((name.clone(), generics.values.default_members(at, below)?));
        in_body.push((name.clone(), generics.values.default_members(at, below)?));
    }
    Ok(generics.into_function(lets(in_type, ty), lets(in_body, body)))
}

/// The same, from its members to the name that keeps the ghost ones. antt refuses one that no name can keep.
pub fn describe_kept(written: Written<'_>, of: TraitRef<'_>) -> Result<(Term, Term), Error> {
    let (mut generics, witness) = Generics::of_trait(of)?;
    let ty = Term::pi("_", own_members(&mut generics, &witness)?, word("Name"));

    let names = ghost_members(written.syntax)
        .iter()
        .map(|it| word("as_name").apply(Term::project(variable("these-members"), it.name)))
        .collect();
    let kept = keeping(word("kept_members").apply(list(names)));
    Ok(generics.into_function(ty, Term::lambda("these-members", kept)))
}

/// The same, from that name back to the members.
pub fn describe_kept_in(written: Written<'_>, of: TraitRef<'_>) -> Result<(Term, Term), Error> {
    let (mut generics, witness) = Generics::of_trait(of)?;
    let ty = Term::pi("_", word("Name"), own_members(&mut generics, &witness)?);

    let mut members = unsaid_endings(of);
    for (index, member) in ghost_members(written.syntax).iter().enumerate() {
        members.push((
            String::from(member.name),
            call(
                word("kept_member"),
                vec![variable("this-name"), Term::Number(index as u64)],
            ),
        ));
    }
    let read = keeping(Term::Record(with_last(members, word("large"))));
    Ok(generics.into_function(ty, Term::lambda("this-name", read)))
}

/// `witness` is the trait's own, which is its last argument.
fn own_members<'a>(generics: &mut Generics<'a>, witness: &Value<'a>) -> Result<Term, Error> {
    let mut arguments = generics.own.clone();
    arguments.values.pop();
    Ok(Term::project(
        generics.values.of_trait(&arguments, witness, "")?,
        "Members",
    ))
}

fn keeping(mut body: Term) -> Term {
    for instance in ["keeps_name", "keeps_model", "keeps_function"] {
        body = Term::LetInstance(Box::new(word(instance)), Box::new(body));
    }
    body
}

/// The members that say that each method may run forever, or do anything.
pub fn no_guarantees(of: TraitRef<'_>) -> Vec<(String, Term)> {
    by_name(constant_endings(of, false))
}

/// The same members, where they aren't described.
pub fn unsaid_endings(of: TraitRef<'_>) -> Vec<(String, Term)> {
    by_name(constant_endings(of, true))
}

fn by_name(endings: Vec<(&str, &str, Term)>) -> Vec<(String, Term)> {
    let mut members = Vec::new();
    for (method, keyword, ending) in endings {
        members.push((format!("{method}-{keyword}"), ending));
    }
    members
}

/// Each with its method's name and its keyword.
fn constant_endings<'a>(of: TraitRef<'a>, is_unsaid: bool) -> Vec<(&'a str, &'static str, Term)> {
    let mut members = Vec::new();
    for method in of.methods() {
        if is_generic_method(method.item()) || method.is_supplied() {
            continue;
        }

        for (keyword, claim, unsaid) in [
            ("total_if", "Never", "Unsaid"),
            ("allows", "any_effects", "unsaid_effects"),
        ] {
            let member = if is_unsaid {
                let id = Term::Number(method.id().child(keyword).to_bits());
                for_any_call(method, word(unsaid).apply(id))
            } else {
                no_guarantee(method, claim)
            };
            members.push((method.item().name(), keyword, member));
        }
    }
    for method in markable_methods(of) {
        for keyword in ["total_if", "allows"] {
            members.push((method.item().name(), keyword, word("not_marked")));
        }
    }
    members
}

pub fn no_guarantee(method: FunctionRef<'_>, claim: &str) -> Term {
    for_any_call(method, word(claim))
}

fn for_any_call(method: FunctionRef<'_>, claim: Term) -> Term {
    let count = method.ty().children().len();
    lambdas(&vec!["_"; count], claim)
}

/// Writes the values of an impl's ghost members.
#[derive(Drop)]
struct GhostValues<'g, 'a> {
    written: Written<'a>,
    implementation: TraitImplRef<'a>,
    generics: &'g mut Generics<'a>,
    declared: &'g [&'g str],
    /// Those that the impl gives.
    said: &'g [(&'a str, syntax::Term<'a>)],
}

impl<'g, 'a> GhostValues<'g, 'a> {
    /// What the impl says, or else the member's default at the earlier ones, or else what it owes.
    fn value_of(&mut self, name: &str, earlier: &[&str]) -> Result<Term, Error> {
        if let Some(value) = self.said_or_owed(name)? {
            return Ok(value);
        }

        // Each earlier default is bound once, since it takes all those before it in turn.
        let mut defaults = Vec::new();
        for index in 0..earlier.len() {
            let other = earlier[index];
            if self.said_or_owed(other)?.is_none() {
                let value = self.default_at(other, &earlier[..index])?;
                defaults.push((format!("this-default-{other}"), value));
            }
        }
        Ok(lets(defaults, self.default_at(name, earlier)?))
    }

    /// Each earlier default is a variable here.
    fn default_at(&mut self, name: &str, earlier: &[&str]) -> Result<Term, Error> {
        let mut value = self
            .generics
            .of_implemented_trait(self.implementation, &format!("-default-{name}"))?;
        for other in earlier {
            let argument = match self.said_or_owed(other)? {
                Some(argument) => argument,
                None => variable(&format!("this-default-{other}")),
            };
            value = value.apply(argument);
        }
        Ok(value)
    }

    /// This is `None` if the impl keeps the default.
    fn said_or_owed(&mut self, name: &str) -> Result<Option<Term>, Error> {
        if let Some((_, value)) = self.said.iter().find(|it| it.0 == name) {
            return Ok(Some(hiding(self.declared, self.written.snippet(*value))));
        }

        let of = self.implementation.bound.of;
        if let Some(it) = constant_named(of, name) {
            let value = constant_value(self.generics, self.implementation.implementation, it)?;
            return Ok(Some(value));
        }

        let required = self
            .written
            .choices
            .required
            .get(&of.id())
            .ok_or(Error::NoPlace)?;
        if required.contains(&Name::new(name)) {
            return Ok(Some(owed_member(self.written, name)?));
        }

        let written = self.written;
        if specified_members(written).contains(&Name::new(name)) {
            let specified = generated(written.item, &["crate", "impls"], name);
            return Ok(Some(at_own_variables(written, specified)?));
        }
        Ok(None)
    }
}

fn constant_named<'a>(of: TraitRef<'a>, name: &str) -> Option<ConstantRef<'a>> {
    for it in of.constants() {
        if it.item.name() == name {
            return Some(it);
        }
    }
    None
}

/// The prover writes a static's model from its MIR. It is opaque if the prover can't.
fn constant_value<'a>(
    generics: &mut Generics<'a>,
    implementation: ImplRef<'a>,
    declared: ConstantRef<'a>,
) -> Result<Term, Error> {
    match implementation
        .constant(declared)
        .ok_or(Error::NotDescribedYet)?
    {
        ConstantIn::Static(item) => {
            let ty = generics.own_type(item.constant_type().ok_or(Error::NoPlace)?)?;
            let model = generated(item, &["contracts"], "constant-model");
            Ok(call(word("value_of_model"), vec![ty, model]))
        }
        ConstantIn::Parameter(parameter) => generics.own_type(parameter),
        ConstantIn::Table(parameter, other) => {
            let witness = generics.values.evaluate(parameter, &generics.own)?;
            Ok(Term::project(generics.values.members(&witness)?, other.item.name()))
        }
    }
}

fn goes_by_fields(implementation: ImplRef<'_>, of: TraitRef<'_>) -> bool {
    implementation.get().origin() == Origin::Derived
        && matches!(
            of.item().lang(),
            Some(
                LangItem::Clone
                    | LangItem::Default
                    | LangItem::PartialEq
                    | LangItem::Eq
                    | LangItem::PartialOrd
                    | LangItem::Ord
                    | LangItem::Hash
            )
        )
}

/// The same goes for a derived `Debug`, which a macro writes with this mark.
fn is_shown_by_fields(written: Written<'_>, of: TraitRef<'_>) -> bool {
    of.item().krate() == "std"
        && of.item().name() == "Debug"
        && crate::has_attribute(written.syntax.attributes(), "derived")
        && written.choices.derived.contains_key(&written.item.id())
        && specified_members(written).is_empty()
}

/// A derived `dropped` may say anything, since its default says nothing and the drop has to prove it.
fn shows_its_fields(written: Written<'_>, it: TraitImplRef<'_>) -> bool {
    it.implementation.get().origin() == Origin::Derived
        && it.bound.of.item().lang() == Some(LangItem::Drop)
        && written.choices.derived.contains_key(&written.item.id())
}

/// These have no source, so untrusted code makes them. Their laws are checked, and the method's proof ties
/// its member to whatever the method returns. Nothing else does.
fn derived_members(written: Written<'_>) -> Result<Term, Error> {
    at_own_variables(written, generated(written.item, &["contracts"], "derived"))
}

pub fn at_own_variables(written: Written<'_>, mut members: Term) -> Result<Term, Error> {
    for (name, fields) in written
        .choices
        .derived
        .get(&written.item.id())
        .ok_or(Error::NoPlace)?
    {
        let mut copy = Vec::new();
        for field in fields {
            copy.push((field.as_str(), Term::project(variable(name), field)));
        }
        members = members.apply(if copy.is_empty() {
            variable(name)
        } else {
            record(copy)
        });
    }
    Ok(members)
}

pub fn ghost_members<'a>(item: syntax::Item<'a>) -> Vec<Member<'a>> {
    let mut ghosts = Vec::new();
    let members = match item.kind() {
        syntax::ItemKind::Trait(it) => it.members(),
        syntax::ItemKind::Impl(it) => it.members(),
        _ => return ghosts,
    };

    for index in 0..members.len() {
        if let syntax::ItemKind::Ghost { name, ty, value } = members.element(index).kind() {
            ghosts.push(Member {
                name: name.as_str(),
                ty,
                value,
            });
        }
    }
    ghosts
}

/// Its trait's, and then its own lifetimes.
fn method_arguments<'a>(generics: &Generics<'a>, method: FunctionRef<'a>) -> Arguments<'a> {
    let mut at = generics.own.clone();
    let count = method
        .item()
        .generics()
        .lifetimes()
        .len()
        .saturating_sub(at.regions.len());
    for index in 0..count {
        at.regions.push(Region::OfCall(index));
    }
    at
}

pub fn signature_of<'a>(
    generics: &mut Generics<'a>,
    method: &Clauses<'a>,
    (of, index): (TraitRef<'a>, usize),
    witness: &Value<'a>,
) -> Result<Term, Error> {
    let at = method_arguments(generics, method.function);
    let itself = Method {
        of,
        declared: method.function,
        index,
        witness: witness.clone(),
    };
    describe_signature(generics, method, &at, &Some(itself))
}

/// Makes it a type error to cite these, so that a clause doesn't get the prelude's item of that name.
pub fn hiding(names: &[&str], mut body: Term) -> Term {
    for name in names {
        body = hiding_one(name, body);
    }
    body
}

fn hiding_members(members: &[Declared<'_>], mut body: Term) -> Term {
    for member in members {
        body = hiding_one(member.name, body);
    }
    body
}

pub fn hiding_one(name: &str, body: Term) -> Term {
    Term::let_in(name, word("large"), body)
}

/// A record of members ends with a field that fixes its universe.
pub fn with_last(entries: Vec<(String, Term)>, last: Term) -> Box<antt::Fields> {
    ending_with(entries, LAST_MEMBER, last)
}

pub fn ending_with(entries: Vec<(String, Term)>, name: &str, last: Term) -> Box<antt::Fields> {
    let mut all = antt::Fields::cons(name, last, antt::Fields::Empty);
    for (name, term) in entries.into_iter().rev() {
        all = antt::Fields::cons(&name, term, all);
    }
    Box::new(all)
}
