// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The function that an upcast calls. The logic's `Proofs/Upcasts.antt` reads all that it needs from that
//! function's MIR and contract.

use crate::terms::text::mentions;
use antt::{Fields, Term};
use base::ItemPath;
use goals::{Library, Planned, linking};
use types::{
    Access, Bundle, FunctionRef, Head, HeadRef, Hiding, LangItem, Listing, Receiver, TraitRef,
    TypeRef,
};

/// Its theorem, or what stopped the generator.
pub fn prove_upcast(planned: &Planned, function: FunctionRef<'_>) -> Result<Term, &'static str> {
    let mut pointers = function.ty().children();
    let (Some(new), Some(old)) = (pointers.next(), pointers.next()) else {
        return Err("an upcast with no operand");
    };
    let kind = pointer_kind(old).ok_or("an upcast of anything but a reference or a box")?;

    let (narrows, ensured) = if function.sheds_only_markers() {
        (
            linking("refl"),
            ignoring(1, Term::record_value(computed(&["lower"], Fields::Empty))),
        )
    } else {
        check_members(old, new)?;
        check_promises(old, new)?;
        (renames(), ignoring(2, Term::record_value(Fields::Empty)))
    };

    let contract = statements::Library::PrivateContracts.cite(function.item().path(), "contract");
    let no_terms = Fields::cons("2", Term::record_value(Fields::Empty), Fields::Empty);
    let fits = Term::record_value(computed(&["0", "1"], no_terms));
    Ok(
        lemma("upcast_holds")
            .apply(planned.cite(Library::Goals, "uses"))
            .apply(planned.cite(Library::Src, ""))
            .apply(contract)
            .apply(kind)
            .apply(ignoring(1, fits))
            .apply(ignoring(2, is_upcast(narrows, ensured))),
    )
}

/// Whether a clause of the new `dyn` mentions `self`, whose value names its table and so changes.
pub fn may_read_self(summaries: &statements::Summaries, upcast: FunctionRef<'_>) -> bool {
    let Some(new) = upcast.ty().children().next() else {
        return false;
    };
    for of in &new.dyn_traits() {
        for method in &of.methods() {
            let Some(summary) = summaries.find(method.id()) else {
                continue;
            };
            for clause in &summary.wordings {
                if mentions(clause.text.as_str(), "self") {
                    return !upcast.sheds_only_markers();
                }
            }
        }
    }
    false
}

/// A function of the built-in types' definitions.
fn pointer_kind(pointer: TypeRef<'_>) -> Option<Term> {
    let HeadRef::Named(ty) = pointer.head_ref() else {
        return None;
    };
    let specs = statements::Library::Specs.path(ty.item().path().first());
    let lemmas = specs.child("Lemmas").child("Objects");
    let pointings = ItemPath::root("RattleSpecs").child("Objects");

    let kind = match ty.item().lang()? {
        LangItem::RefDyn => lemma("shared_pointers"),
        LangItem::MutDyn => lemma("mut_pointers"),
        LangItem::BoxDyn => lemma("box_pointers").apply(Term::global(&lemmas, "boxes")),
        LangItem::PinDyn => {
            let rules = ItemPath::root("RattleContracts").child("Proofs");
            kind_of(
                Term::global(&pointings, "by_pin"),
                Term::global(&rules.child("Dyn"), "pin_laws"),
            )
        }
        LangItem::PinBoxDyn => {
            let may_free = Term::project(Term::global(&lemmas, "boxes"), "may_free");
            kind_of(
                Term::global(&pointings, "by_pinned_box").apply(may_free.apply(Term::Innermost(0))),
                Term::global(&lemmas, "pinned_laws"),
            )
        }
        _ => return None,
    };
    let with_builtins = Term::LetInstance(Box::new(Term::Innermost(0)), Box::new(kind));
    Some(Term::lambda("builtins", with_builtins))
}

/// `pointing` is under a binder for the declarations.
fn kind_of(pointing: Term, laws: Term) -> Term {
    let laws = Fields::cons("laws", laws, Fields::Empty);
    Term::record_value(Fields::cons("of", Term::lambda("declarations", pointing), laws))
}

/// A `dyn`'s value names its table, and members that a caller chooses could tell the two apart.
fn check_members(old: TypeRef<'_>, new: TypeRef<'_>) -> Result<(), &'static str> {
    let (mut has_members, mut has_defaults) = (false, false);
    for object in new.children() {
        for bound in object.children() {
            if let HeadRef::Bound { of, .. } = bound.head_ref() {
                has_members |= statements::has_a_contract(of);
                has_defaults |= of.item().lang() == Some(LangItem::Unconditional);
            }
        }
    }
    if !has_members || has_defaults {
        Ok(())
    } else if may_be_unconditional(old) {
        Err("an upcast to an `Fn` trait (mark both `dyn`s `Unconditional`)")
    } else {
        Err("an upcast to a trait with ghost members")
    }
}

/// Whether each of its traits that has ghost members is an `Fn` trait.
fn may_be_unconditional(pointer: TypeRef<'_>) -> bool {
    for &of in &pointer.dyn_traits() {
        let is_closure = matches!(
            of.item().lang(),
            Some(LangItem::Fn | LangItem::FnMut | LangItem::FnOnce | LangItem::DynFnOnce)
        );
        if statements::has_a_contract(of) && !is_closure {
            return false;
        }
    }
    true
}

pub(crate) fn listing_of(pointer: TypeRef<'_>) -> Listing {
    let (mut has_open_type, mut binds_lifetimes) = (false, false);
    for object in pointer.children() {
        for bound in object.children() {
            if let HeadRef::Bound { of, binds, .. } = bound.head_ref() {
                has_open_type |= !of.open_types(&given_types(bound)).is_empty();
                binds_lifetimes |= binds > 0;
            }
        }
    }
    Listing {
        has_open_type,
        binds_lifetimes,
    }
}

fn given_types(bound: TypeRef<'_>) -> Vec<u32> {
    let mut given = Vec::new();
    for part in bound.children() {
        if let Head::Binding(index) = part.head() {
            given.push(index);
        }
    }
    given
}

/// Each promise of the new `dyn` has to be one of the old one's.
fn check_promises<'a>(old: TypeRef<'a>, new: TypeRef<'a>) -> Result<(), &'static str> {
    let (from, to, listing) = (old.dyn_traits(), new.dyn_traits(), listing_of(new));
    let hiding = Hiding::of(&old.dyn_bounds(), listing_of(old));
    if hiding.is_none() && Bundle::of(&from).is_none() {
        return Err("an upcast from a `dyn` of one trait to one of only markers");
    }
    if listing.has_open_type {
        return Err("an upcast to a `dyn` that leaves an associated type open");
    }
    if Bundle::of(&to).is_none() && matches!(to.as_slice(), &[only] if takes_self(only)) {
        return Err(
            "an upcast to a `dyn` whose only trait takes `self` by value (add `Drop` to the `dyn`)",
        );
    }

    match (&hiding, &Hiding::of(&new.dyn_bounds(), listing)) {
        (_, None) => Ok(()),
        (None, Some(_)) => Err("an upcast to a `dyn` that can be opened, from one that can't"),
        (Some(before), Some(after)) if before.is_seen != after.is_seen => Err(
            "an upcast that changes what clauses see of a hidden type that is `Clone`",
        ),
        _ if matches!(to.as_slice(), &[only] if only.methods().is_empty()) => Err(
            "an upcast to a `dyn` that has only final methods",
        ),
        _ => Ok(()),
    }
}

fn takes_self(of: TraitRef<'_>) -> bool {
    for method in &of.methods() {
        if matches!(
            method.get().receiver(),
            Some(Receiver::Reference(Access::Owning | Access::OwningPinned))
        ) {
            return true;
        }
    }
    false
}

/// The logic's `Renames`, at any hidden type.
fn renames() -> Term {
    let table = computed(
        &["entries", "promises", "hiding", "type", "trait", "parts"],
        Fields::Empty,
    );
    let rest = computed(&["terms", "scope"], Fields::Empty);
    ignoring(
        4,
        Term::record_value(Fields::cons("table", Term::record_value(table), rest)),
    )
}

/// The logic's `IsUpcast`.
fn is_upcast(narrows: Term, ensured: Term) -> Term {
    let mut fields = computed(
        &["is_plain"],
        Fields::cons("ensures", ensured, Fields::Empty),
    );
    fields = Fields::cons("gives", ignoring(2, linking("refl")), fields);
    fields = Fields::cons(
        "builds",
        ignoring(3, Term::pair(linking("refl"), linking("refl"))),
        fields,
    );
    fields = Fields::cons("narrows", narrows, fields);
    Term::record_value(computed(
        &[
            "dyns", "rule", "markers", "pointers", "code", "takes", "words", "locals",
        ],
        fields,
    ))
}

/// Puts a `refl` for each of these in front.
fn computed(names: &[&str], mut rest: Fields) -> Fields {
    for name in names.iter().rev() {
        rest = Fields::cons(name, linking("refl"), rest);
    }
    rest
}

fn ignoring(count: u32, mut body: Term) -> Term {
    for _ in 0..count {
        body = Term::lambda("_", body);
    }
    body
}

fn lemma(name: &str) -> Term {
    let proofs = ItemPath::root("RattleGlue").child("Proofs");
    Term::global(&proofs.child("Upcasts"), name)
}
