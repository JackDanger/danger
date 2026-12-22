// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The items that a type's fields may be made of.

ghost { from Rattle.mir.specs.Items use type_definition_of };
ghost { from Rattle.mir.specs.Meaning use term_of, ty_of };
ghost { from Rattle.pruning.specs.Selected use WillMark };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattlePruning.Fields use in_fields, term_mentions, trim, type_mentions, unless_idle };
ghost { from RattlePruning.Names use in_term };
ghost { from RattleTables.Table use gather };
ghost { from native.List use set };
ghost { from std.List use [], map, ◌++◌ };

use base::ItemId;
use mir::{Generics, List, Term, TermIndex, Ty, TypeDefinition};

/// It leaves out each impl that no field or term mentions. `None` if there are too many terms.
pub(super) fn names(it: TypeDefinition<'_>) -> Option<Vec<ItemId>>
    ensures { IfSome result λ found. found ≡ in_fields (type_definition_of it) }
{
    let mut mentioned = Vec::new();
    mention_terms(it.generics.terms.clone(), &mut mentioned);
    mention_variants(it.variants, &mut mentioned);
    names_among(it.generics, mentioned.as_slice())
}

fn names_among(generics: Generics<'_>, mentioned: &[TermIndex]) -> Option<Vec<ItemId>>
    ensures {
        IfSome result λ found.
          found ≡ gather in_term (trim mentioned.now generics.parameter_count (map term_of generics.terms))
    }
{
    let mut index = generics.parameter_count as usize;
    let marks = marks_of(mentioned, index.saturating_add(generics.terms.len()));
    let (mut terms, mut found) = (generics.terms, Vec::new());
    while let Some(term) = terms.next() {
        if index >= marks.len() {
            return None;
        }
        add_name(term, marks[index], &mut found);
        index += 1;
    }
    Some(found)
}

fn marks_of(mut indices: &[TermIndex], count: usize) -> Vec<bool>
    ensures { WillMark result [] indices.now }
{
    let mut marks = vec![false; count];
    while let Some((first, rest)) = indices.split_first() {
        mark(&mut marks, *first as usize);
        indices = rest;
    }
    marks
}

fn mark(marks: &mut Vec<bool>, index: usize)
    ensures { marks.new ≡ set marks.old index true }
{
    if index < marks.len() {
        marks[index] = true;
    }
}

fn add_name(term: Term<'_>, is_mentioned: bool, out: &mut Vec<ItemId>)
    ensures { out.new ≡ out.old ++ in_term (unless_idle is_mentioned (term_of term)) }
{
    match term {
        Term::Named(id, _) => out.push(id),
        Term::Impl(id, _) => if is_mentioned {
            out.push(id);
        },
        _ => {}
    }
}

fn mention_terms<'a>(mut terms: List<'a, Term<'a>>, out: &mut Vec<TermIndex>)
    ensures { out.new ≡ out.old ++ gather term_mentions (map term_of terms) }
{
    while let Some(term) = terms.next() {
        mention_term(term, out);
    }
}

fn mention_term(term: Term<'_>, out: &mut Vec<TermIndex>)
    ensures { out.new ≡ out.old ++ term_mentions (term_of term) }
{
    match term {
        Term::Type(ty) | Term::FixedArray(ty, _) | Term::FixedSimd(ty, _) | Term::MaybeUninit(ty) =>
            mention_type(ty, out),
        Term::Named(_, arguments) | Term::Impl(_, arguments) => mention_all(arguments, out),
        Term::Const(_) => {}
        Term::Array(element, count) | Term::Simd(element, count) => {
            out.push(element);
            out.push(count);
        }
        Term::Part(witness, _) => out.push(witness),
        Term::Apply(witness, arguments) => {
            out.push(witness);
            mention_all(arguments, out);
        }
    }
}

fn mention_all(mut indices: List<'_, TermIndex>, out: &mut Vec<TermIndex>)
    ensures { out.new ≡ out.old ++ indices }
{
    while let Some(index) = indices.next() {
        out.push(index);
    }
}

fn mention_variants<'a>(mut variants: List<'a, List<'a, Ty>>, out: &mut Vec<TermIndex>)
    ensures { out.new ≡ out.old ++ gather (gather type_mentions) (map (map ty_of) variants) }
{
    while let Some(fields) = variants.next() {
        mention_fields(fields, out);
    }
}

fn mention_fields(mut fields: List<'_, Ty>, out: &mut Vec<TermIndex>)
    ensures { out.new ≡ out.old ++ gather type_mentions (map ty_of fields) }
{
    while let Some(ty) = fields.next() {
        mention_type(ty, out);
    }
}

fn mention_type(ty: Ty, out: &mut Vec<TermIndex>)
    ensures { out.new ≡ out.old ++ type_mentions (ty_of ty) }
{
    if let Ty::Term(index) = ty {
        out.push(index);
    }
}
