// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function's header.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

use crate::clauses::beside::BESIDE;
use crate::clauses::{Clauses, LIMIT, special, triples};
use crate::futures::{is_of_future, with_result_members};
use crate::generics::Generics;
use crate::generics::picked::is_generic_method;
use crate::outlives::{are_of, has_longer_result};
use crate::terms::{boolean, call, lets, list, record, stage_of, variable, word};
use crate::traits::{no_guarantees, with_last};
use crate::values::{Arguments, Region, Value};
use crate::{Error, Written};
use antt::Term;
use base::Name;
use types::{Access, FunctionRef, Head, ItemRef, LangItem, OwnerRef, TraitImplRef, TraitRef};

/// A trait's method or an impl of one.
#[derive(Drop)]
pub struct Method<'a> {
    pub of: TraitRef<'a>,
    /// The trait's declaration, and its index among the trait's methods.
    pub declared: FunctionRef<'a>,
    pub index: usize,
    pub witness: Value<'a>,
}

/// The function's `Header`.
pub fn describe_function<'a>(written: Written<'a>, function: FunctionRef<'a>) -> Result<Term, Error>
    panics_only_if { AnttMayPanic }
{
    let (item, owner) = (written.item, function.owner());

    // Its contract would be a hypothesis that only a body shows.
    let is_assumed = function.get().is_foreign() || item.get().is_linked();
    if is_assumed && item.path().is_in_block() {
        return Err(Error::NoPlace);
    }

    let late = written
        .choices
        .late_lifetimes
        .get(&item.id())
        .ok_or(Error::NoPlace)?;
    let dangling = written
        .choices
        .dangling_lifetimes
        .get(&item.id())
        .ok_or(Error::NoPlace)?;
    let mut generics = Generics::new(item, late)?;

    let clauses = Clauses::new(written, function)?;
    clauses.check_names(&generics, &[])?;

    // An assumed row would hold under any limit.
    if function.get().is_foreign() && clauses.has(&["spec rows"]) {
        return Err(Error::NoPlace);
    }

    let (method, own) = (method_of(&mut generics, function)?, generics.own.clone());
    let signature = word("a_signature").apply(describe_signature(
        &mut generics,
        &clauses,
        &own,
        &method,
    )?);
    let parts = header_parts(&mut generics, &clauses, &own, &method)?;

    let mut function = lets(
        pointer_contracts(&mut generics, &clauses)?,
        Term::let_in(
            "this-signature",
            signature,
            word("function").apply(record(parts)),
        ),
    );
    function = with_self(&mut generics, owner, &own, function)?;
    function = generics.with_tokens(dangling, where_alive(written, function)?);
    if let OwnerRef::Impl(it) = owner
        && item.items().get().shared_default(item.id()).is_some()
        && let (Some(bound), Some(method)) = (it.implements(), &method)
    {
        pass_to_default(&mut generics, bound, &method.witness)?;
    }
    if let OwnerRef::Trait(of, index) = owner
        && (written.never_panics() || written.choices.allowances.contains_key(&item.id()))
    {
        generics.narrow(
            &format!("Self-{}", of.item().name()),
            &assumed_by_total_default(of, index as usize),
        )?;
    }
    if !item.get().is_foreign_function()
        && let Some(idle) = written.choices.idle_bounds.get(&item.id())
    {
        generics.ask_no_methods(idle);
    }
    generics.into_header(dangling, function)
}

/// A default body takes its trait's arguments, the impl, and then the method's own.
fn pass_to_default<'a>(
    generics: &mut Generics<'a>,
    bound: types::TypeRef<'a>,
    witness: &Value<'a>,
) -> Result<(), Error>
    panics_only_if { AnttMayPanic }
{
    let (own, inherited) = (generics.own.clone(), generics.item.generics().inherited());
    let mut passed = generics.values.arguments_of(bound, &own)?;
    passed.values.push(witness.clone());
    for value in own.values.iter().skip(inherited as usize) {
        passed.values.push(value.clone());
    }

    let passed = generics.passed(&passed.values)?;
    generics.add_where(word("passing_instead").apply(passed));
    Ok(())
}

/// The fields of its `function` record.
fn header_parts<'a>(
    generics: &mut Generics<'a>,
    clauses: &Clauses<'a>,
    own: &Arguments<'a>,
    method: &Option<Method<'a>>,
) -> Result<Vec<(&'static str, Term)>, Error>
    panics_only_if { AnttMayPanic }
{
    let triple = match method {
        Some(method) => inherited_triple(trait_method(generics, clauses, method)?, clauses),
        None => with_result_members(generics, clauses, own)?,
    };
    let starred = match method {
        Some(method) => call(
            word("inherited-starred"),
            vec![
                trait_method(generics, clauses, method)?,
                variable("this-signature"),
                word("refl"),
            ],
        ),
        None => special::starred(generics, clauses, own)?,
    };

    let mut parts = vec![
        ("signature", variable("this-signature")),
        ("triple", triple),
        ("starred", starred),
    ];
    for kind in ["total_if", "allows"] {
        parts.push((kind, guarantee_of(generics, clauses, method, kind)?));
    }
    for (name, part) in special::describe(generics, clauses)? {
        parts.push((name, part));
    }
    Ok(parts)
}

/// A future's method keeps the guarantees that its impl's members have.
fn guarantee_of<'a>(
    generics: &mut Generics<'a>,
    clauses: &Clauses<'a>,
    method: &Option<Method<'a>>,
    kind: &str,
) -> Result<Term, Error>
    panics_only_if { AnttMayPanic }
{
    let limits = || word("LimitOn").apply(variable("this-signature"));
    let values = || word("values_of").apply(Term::project(
        variable("this-signature"),
        "parameters",
    ));
    Ok(match method {
        Some(method) if is_of_future(clauses.written.item) || method.declared.is_supplied() => word(
            "written",
        ).apply(Term::lambda(
            "_",
            Term::project(trait_method(generics, clauses, method)?, kind),
        )),
        Some(method) if let Some(spec) = clauses.method_rule() => {
            let of_trait = trait_method(generics, clauses, method)?;
            triples::guarantee_in(clauses, of_trait, spec, kind)?
        }
        Some(method) => call(
            word(&format!("inherited-{kind}")),
            vec![
                trait_method(generics, clauses, method)?,
                clauses.guarantee(generics, kind, limits(), values())?,
                boolean(clauses.is_unconfined()),
                word("refl"),
            ],
        ),
        None => clauses.guarantee(generics, kind, limits(), values())?,
    })
}

/// In an impl, this binds `Self`.
fn with_self<'a>(
    generics: &mut Generics<'a>,
    owner: OwnerRef<'a>,
    own: &Arguments<'a>,
    function: Term,
) -> Result<Term, Error> {
    let OwnerRef::Impl(owner) = owner else {
        return Ok(function);
    };

    // A future's methods have no clauses, and its function may have a type parameter called `Self`.
    if is_of_future(owner.item()) {
        return Ok(function);
    }
    let values = Term::project(variable("Self-type"), "Value");
    Ok(Term::let_in(
        "Self-type",
        generics.values.written_type(owner.self_ty(), own)?,
        Term::let_in(&drafts::as_self(owner.item()), values, function),
    ))
}

fn where_alive(written: Written<'_>, mut function: Term) -> Result<Term, Error> {
    let alive = written
        .choices
        .alive
        .get(&written.item.id())
        .ok_or(Error::NoPlace)?;
    for local in alive.iter().rev() {
        function = call(word("where_alive"), vec![stage_of(local), function]);
    }
    Ok(function)
}

fn inherited_triple(method: Term, clauses: &Clauses<'_>) -> Term {
    let triple = Term::project(method, "triple");
    if clauses.is_async() {
        let both = vec![triple, clauses.triple(), word("refl")];
        call(word("same_triple"), both)
    } else {
        triple
    }
}

/// The indexes of the required methods, and of the defaults before this one.
fn assumed_by_total_default<'a>(of: TraitRef<'a>, own: usize) -> Vec<(FunctionRef<'a>, bool)> {
    let mut each = Vec::new();
    for (index, method) in of.methods().iter().enumerate() {
        each.push((*method, index < own || !method.get().has_body()));
    }
    each
}

/// The names of a function's generic variables, in the order that its header binds them.
pub fn variables_of(function: ItemRef<'_>, late: &[usize]) -> Result<Vec<String>, Error> {
    Ok(Generics::new(function, late)?.variables())
}

/// `step-fn` is the contract of the function pointer `step`, unless another parameter shares it.
fn pointer_contracts<'a>(
    generics: &mut Generics<'a>,
    clauses: &Clauses<'a>,
) -> Result<Vec<(String, Term)>, Error> {
    if clauses.is_empty() {
        return Ok(Vec::new());
    }

    let mut pointers = Vec::new();
    for (name, ty) in clauses
        .parameters
        .iter()
        .zip(clauses.parameter_types.iter())
    {
        if let Head::Function { .. } = ty.head() {
            pointers.push((*name, generics.values.evaluate(*ty, &generics.own)?));
        }
    }

    let mut names = Vec::new();
    for (name, pointer) in &pointers {
        // Its names would hide `the-fn`'s.
        if *name == "the" {
            return Err(Error::AmbiguousName);
        }

        let mut alike = Vec::new();
        for (other_name, other) in &pointers {
            if generics.values.is_same_type(other, pointer) {
                alike.push(*other_name);
            }
        }
        if alike.len() == 1
            && let Some(contract) = generics.values.choice_for(pointer)
        {
            names.push((format!("{name}-fn"), contract));
            names.push((
                format!("{name}-fn-is_total"),
                generics.values.calling_of(pointer).0,
            ));
        }
    }
    Ok(names)
}

pub fn describe_signature<'a>(
    generics: &mut Generics<'a>,
    clauses: &Clauses<'a>,
    at: &Arguments<'a>,
    method: &Option<Method<'a>>,
) -> Result<Term, Error> {
    let parameters = &clauses.parameter_types;

    // A drop may be given a pinned value, whatever its own receiver says.
    let is_drop =
        matches!(method, Some(it) if generics.values.is_witness_of(&it.witness, LangItem::Drop));
    let receiver = match parameters.first().map(|first| first.head()) {
        Some(_) if is_drop => word("in_place").apply(boolean(true)),
        Some(Head::Reference(Access::OwningPinned)) => word("in_place").apply(boolean(true)),
        Some(Head::Reference(Access::Owning)) => word("in_place").apply(boolean(false)),
        _ => word("as_a_value"),
    };

    let mut types = Vec::new();
    for parameter in parameters {
        types.push(generics.values.written_type(*parameter, at)?);
    }

    let lifetime_count = at
        .regions
        .iter()
        .filter(|it| matches!(it, Region::OfCall(_)))
        .count();
    Ok(record(vec![
        ("receiver", receiver),
        ("lifetime_count", Term::Number(lifetime_count as u64)),
        ("outlives", outlives(generics, clauses, at, method)?),
        ("parameters", list(types)),
        ("result", describe_result(generics, clauses, at, method)?),
    ]))
}

/// An impl's method has its trait's result, even if it wrote a longer lifetime there.
fn describe_result<'a>(
    generics: &mut Generics<'a>,
    clauses: &Clauses<'a>,
    at: &Arguments<'a>,
    method: &Option<Method<'a>>,
) -> Result<Term, Error> {
    if let Some(
        Method {
            of,
            declared,
            witness,
            ..
        },
    ) = method
        && let OwnerRef::Impl(owner) = clauses.function.owner()
        && let Some(bound) = owner.implements()
        && has_longer_result(
            (clauses.function, owner.item().generics().lifetimes().len()),
            (*declared, of.item().generics().lifetimes().len()),
        )
    {
        let (inherited, mut of_trait) = (
            owner.item().generics(),
            generics.values.arguments_of(bound, at)?,
        );
        of_trait.values.push(witness.clone());
        for region in at.regions.iter().skip(inherited.lifetimes().len()) {
            of_trait.regions.push(region.clone());
        }
        for value in at.values.iter().skip(inherited.parameters().len()) {
            of_trait.values.push(value.clone());
        }
        return generics
            .values
            .written_type(declared.signature().output, &of_trait);
    }
    generics.values.written_type(clauses.result_type, at)
}

/// Pairs of lifetimes, in which the second outlives the first. In a trait's description the last are those of
/// `outlived_by_self`, and a `dyn` counts the same list to find them.
fn outlives<'a>(
    generics: &mut Generics<'a>,
    clauses: &Clauses<'a>,
    at: &Arguments<'a>,
    method: &Option<Method<'a>>,
) -> Result<Term, Error> {
    let mut pairs = other_bounds(generics, clauses, at, method)?;
    let bound = match method {
        Some(it) if it.declared.item().id() == clauses.function.item().id() => Some(&it.witness),
        _ => None,
    };
    for (shorter, longer) in &generics.type_bounds(clauses.function, at, bound)? {
        pairs.push(Term::pair(shorter.describe(), longer.describe()));
    }
    if generics.is_header {
        pairs.append(&mut generics.own_type_bounds(clauses.function)?);
    }
    Ok(list(pairs))
}

/// Gives those that belong to the signature, and adds the rest to the header.
fn other_bounds<'a>(
    generics: &mut Generics<'a>,
    clauses: &Clauses<'a>,
    at: &Arguments<'a>,
    method: &Option<Method<'a>>,
) -> Result<Vec<Term>, Error> {
    let item = clauses.written.item;
    let is_of_impl = method
        .as_ref()
        .is_some_and(|it| it.declared.item().id() != item.id());
    let mut pairs = Vec::new();

    for (shorter, longer) in &clauses.function.related_lifetimes() {
        // An impl's method has its trait's signature, so whoever uses the impl shows the impl's own bounds.
        // Those include the trait's.
        let is_of_trait =
            matches!(method, Some(it) if !is_of_impl && are_of(it.of, *shorter, *longer));
        let (shorter, longer) = (at.region(*shorter)?, at.region(*longer)?);
        if is_of_trait
            || is_of_impl
                && !matches!(shorter, Region::OfCall(_))
                && !matches!(longer, Region::OfCall(_))
        {
            generics.add_where(call(
                word("where_outlived_by"),
                vec![shorter.describe(), longer.describe()],
            ));
        } else {
            pairs.push(Term::pair(shorter.describe(), longer.describe()));
        }
    }

    // Each call picks the lifetimes in a closure's parameters, and its trait doesn't relate those.
    for (shorter, longer) in &clauses.function.lifetimes_implied_by_impl() {
        let (shorter, longer) = (at.region(*shorter)?, at.region(*longer)?);
        if !matches!(shorter, Region::OfCall(_)) && !matches!(longer, Region::OfCall(_)) {
            generics.add_where(call(
                word("where_outlived_by"),
                vec![shorter.describe(), longer.describe()],
            ));
        }
    }

    if generics.item.id() == item.id() {
        generics.add_type_bounds(clauses.function)?;
    }
    Ok(pairs)
}

fn method_of<'a>(
    generics: &mut Generics<'a>,
    function: FunctionRef<'a>,
) -> Result<Option<Method<'a>>, Error> {
    match function.owner() {
        OwnerRef::Module | OwnerRef::Final(_) => Ok(None),
        OwnerRef::Trait(..) if function.get().is_async() => Err(Error::NotDescribedYet),
        OwnerRef::Trait(of, index) => {
            let count = of.item().generics().parameters().len();
            let Some(last) = generics.own.values.get(count.saturating_sub(1)) else {
                return Ok(None);
            };
            let witness = last.clone();
            Ok(Some(Method {
                of,
                declared: function,
                index: index as usize,
                witness,
            }))
        }
        OwnerRef::Impl(owner) => match owner.with_trait() {
            None => Ok(None),
            Some(it) => implemented_method(generics, function, it).map(|it| Some(it)),
        },
    }
}

fn implemented_method<'a>(
    generics: &mut Generics<'a>,
    function: FunctionRef<'a>,
    it: TraitImplRef<'a>,
) -> Result<Method<'a>, Error> {
    let of = it.bound.of;
    for (index, declared) in of.methods().into_iter().enumerate() {
        if declared.item().name() == function.item().name() {
            return Ok(Method {
                of,
                declared,
                index,
                witness: generics.own_impl(it.implementation),
            });
        }
    }
    Err(Error::NoPlace)
}

pub fn named<'a>(methods: &[FunctionRef<'a>], name: &str) -> Option<FunctionRef<'a>> {
    methods.iter().find(|it| it.item().name() == name).copied()
}

/// An impl's method, or a default one, has its trait's `requires` and `ensures`, starred or not.
fn trait_method<'a>(
    generics: &mut Generics<'a>,
    clauses: &Clauses<'a>,
    method: &Method<'a>,
) -> Result<Term, Error>
    panics_only_if { AnttMayPanic }
{
    let witness = &method.witness;
    let implemented = match clauses.function.owner() {
        OwnerRef::Impl(owner) => owner.with_trait(),
        _ => None,
    };
    let bound = if let Some(it) = implemented {
        if clauses.is_of_drop() && clauses.has(&["spec"]) || clauses.method_rule().is_some() {
            clauses.allow_only(&["spec"])?;
        } else {
            clauses.allow_only(&["total_if", "panics_only_if", "spec defaults", LIMIT, BESIDE])?;
        }
        if is_generic_method(generics.item) {
            return generics.declared_method(method.declared, it, witness);
        }
        generics.of_implemented_trait(it, "")?
    } else {
        if is_generic_method(generics.item) {
            let own = generics.own.clone();
            let declared = generics
                .values
                .generic_method_at(method.declared.item(), &own)?;
            let Some(relied) = clauses
                .written
                .choices
                .relied_defaults
                .get(&clauses.function.id())
            else {
                return Ok(declared);
            };
            let members = with_defaults(generics, clauses.written, witness, relied)?;
            let name = format!("Self-{}", method.of.item().name());
            let typed = call(word("instead_of"), vec![variable(&name), members]);
            return Ok(Term::let_in(&name, typed, declared));
        }
        let arguments = traits_arguments(generics);
        generics.values.of_trait(&arguments, witness, "")?
    };

    let members = match clauses
        .written
        .choices
        .relied_defaults
        .get(&clauses.function.id())
    {
        Some(relied) => with_defaults(generics, clauses.written, witness, relied)?,
        None => generics.values.members(witness)?,
    };
    Ok(call(
        word("method_of"),
        vec![bound, members, Term::Number(method.index as u64)],
    ))
}

/// A default body's own bound's members, with some at their defaults.
fn with_defaults<'a>(
    generics: &mut Generics<'a>,
    written: Written<'a>,
    witness: &Value<'a>,
    relied: &[Name],
) -> Result<Term, Error> {
    let of = generics.values.trait_of(witness).ok_or(Error::NoPlace)?;
    let arguments = traits_arguments(generics);

    let (mut names, mut fields) = (Vec::<(String, Term)>::new(), no_guarantees(of));
    for member in written.choices.ghosts.get(&of.id()).ok_or(Error::NoPlace)? {
        let name = member.as_str();
        let mut value = Term::project(generics.values.members(witness)?, name);
        if relied.contains(member) {
            value = generics
                .values
                .of_trait(&arguments, witness, &format!("-default-{name}"))?;
            for (earlier, _) in &names {
                value = value.apply(variable(earlier));
            }
        }
        names.push((String::from(name), value));
        fields.push((String::from(name), variable(name)));
    }
    Ok(lets(names, Term::Record(with_last(fields, word("large")))))
}

/// In the scope of one of that trait's methods.
fn traits_arguments<'a>(generics: &Generics<'a>) -> Arguments<'a> {
    let mut arguments = generics.own.clone();
    if let types::KindRef::Function(function) = generics.item.kind()
        && let OwnerRef::Trait(of, _) = function.owner()
    {
        let of_trait = of.item().generics();
        arguments.values.truncate(of_trait.parameters().len());
        arguments.regions.truncate(of_trait.lifetimes().len());
    }
    arguments.values.pop();
    arguments
        .regions
        .retain(|region| !matches!(region, Region::OfCall(_)));
    arguments
}
