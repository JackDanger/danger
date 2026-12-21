// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Names, numbers and lists.

ghost { from Rattle.antt.specs.Term use global, number, term_of, ◌·◌ };
ghost { from Rattle.antt.types use term-Term as Term_variants_ };
ghost { from Rattle.mir.specs.Meaning use name_of, option_of };
ghost { use Rattle.quote.specs.Basic as spec };
ghost { from Rattle.quote.specs.Basic use item, quote_list };
ghost { from Rattle.quote.specs.Internal.Lists use ending_in };
ghost { from RattleLemmas.Text use codes };

use antt::Term;
use base::{ItemId, ItemPath};
use mir::{Element, List, SystemCall};
use stack::Stack;

pub fn cite(library: &str, module_name: &str, name: &str) -> Term
    ensures { term_of result ≡ global [ library.now, module_name.now ] name.now }
{
    Term::global(&ItemPath::root(library).child(module_name), name)
}

/// An item of `RattleLanguage.Syntax`.
pub fn constructor(name: &str) -> Term
    ensures { term_of result ≡ global [ codes "RattleLanguage", codes "Syntax" ] name.now }
{
    cite("RattleLanguage", "Syntax", name)
}

pub fn ieee(module_name: &str, name: &str) -> Term
    ensures { term_of result ≡ global [ codes "RattleIeee", module_name.now ] name.now }
{
    cite("RattleIeee", module_name, name)
}

pub fn nil() -> Term
    ensures { term_of result ≡ item "RattleGenerated" "Terms" "nil" }
{
    cite("RattleGenerated", "Terms", "nil")
}

pub fn cons(first: Term, rest: Term) -> Term
    ensures {
        term_of result ≡ item "RattleGenerated" "Terms" "cons" · term_of first · term_of rest
    }
{
    cite("RattleGenerated", "Terms", "cons")
        .apply(first)
        .apply(rest)
}

pub fn quote_bool(value: bool) -> Term
    ensures { term_of result ≡ spec.quote_bool value }
{
    if value {
        cite("std", "Bool", "true")
    } else {
        cite("std", "Bool", "false")
    }
}

pub fn quote_id(id: ItemId) -> Term
    ensures { result ≡ Term_variants_.Number id }
{
    Term::Number(id.to_bits())
}

pub fn quote_index(index: u32) -> Term
    ensures { result ≡ Term_variants_.Number index }
{
    Term::Number(index as u64)
}

pub fn quote_bits(bits: u64) -> Term
    ensures { result ≡ Term_variants_.Number bits }
{
    Term::Number(bits)
}

pub fn quote_wide(bits: u128) -> Term
    ensures { result ≡ Term_variants_.WideNumber bits }
{
    Term::WideNumber(bits)
}

pub fn none() -> Term
    ensures { term_of result ≡ item "std" "Option" "none" }
{
    cite("std", "Option", "none")
}

pub fn some(value: Term) -> Term
    ensures { term_of result ≡ item "std" "Option" "some" · term_of value }
{
    cite("std", "Option", "some").apply(value)
}

pub fn quote_optional_index(index: Option<u32>) -> Term
    ensures { term_of result ≡ spec.quote_option number (option_of index) }
{
    match index {
        None => none(),
        Some(it) => some(quote_index(it)),
    }
}

pub fn quote_each<'a, T: Element<'a>, F: Drop + Fn<0>(T) -> Term>(
    mut list: List<'a, T>,
    quote: F,
) -> Term
    requires { ((arguments : _) → F-Fn.pre quote arguments) }
    ensures {
        (meaning : T → _)
        → ((it : T) (term : _) → F-Fn.post quote it term → term_of term ≡ meaning it)
        → term_of result ≡ quote_list meaning list
    }
{
    let mut terms = Stack::new();
    while let Some(it) = list.next() {
        terms.push(quote(it));
    }
    list_of(terms)
}

/// The top of the stack comes last.
fn list_of(mut terms: Stack<Term>) -> Term
    ensures { term_of result ≡ ending_in terms (item "RattleGenerated" "Terms" "nil") }
{
    let mut list = nil();
    while let Some(last) = terms.pop() {
        list = cons(last, list);
    }
    list
}

pub fn quote_indices(list: List<'_, u32>) -> Term
    ensures { term_of result ≡ quote_list number list }
{
    quote_each(list, quote_index)
}

pub fn quote_keys(list: List<'_, u128>) -> Term
    ensures { term_of result ≡ quote_list number list }
{
    quote_each(list, quote_wide)
}

pub fn quote_system_call(call: SystemCall<'_>) -> Term
    ensures { term_of result ≡ spec.quote_string (name_of call) }
{
    cite("RattleGenerated", "Terms", "string_of").apply(quote_codes(call.name()))
}

fn quote_codes(mut bytes: &[u8]) -> Term
    ensures { term_of result ≡ quote_list number (codes (name_of bytes.now)) }
{
    let mut terms = Stack::new();
    while let Some((first, rest)) = bytes.split_first() {
        terms.push(quote_index(*first as u32));
        bytes = rest;
    }
    list_of(terms)
}
