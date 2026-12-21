// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Has antt check that each routine assembles to the bytes that a verdict hands on.

ghost { from Rattle.antt.specs.Project use definitions_of };
ghost { from Rattle.antt.specs.Term use number, term_of };
ghost { from Rattle.prover.specs.Internal.Routines use ListsRoutines, code_in, routine_in };
ghost { from Rattle.prover.specs.Verdict use HasRoutines, assembles };
ghost { from Rattle.quote.specs.Basic use quote_list };
ghost { from std.List use map };

use super::layer::Assembled;
use crate::target::for_the_build;
use antt::{Module, Term};
use codegen::Named;
use goals::linking;
use quote::{cite, cons, nil, quote_bool, quote_id};

/// A verdict assumes AVX-512 only if some code needs it.
#[never_panics]
pub fn uses_avx512(all: &[Assembled], is_allowed: bool) -> bool
    ensures allowed { is_allowed ≡ false → result ≡ false }
    ensures needed { length all.now ≡ 0 → result ≡ false }
{
    is_allowed && !all.is_empty() && all.iter().any(|it| it.needs_avx512)
}

/// Defines `routines`, unless there are none.
#[never_panics]
pub fn define<level l>(program: &mut Module, all: &[Assembled], has_avx512: bool)
    logic l
    ensures {
        0 < length all.now
        → (HasRoutines {l}) has_avx512 (definitions_of program.new) (map (code_in {l}) all.now)
    }
{
    if all.is_empty() {
        return;
    }
    let list = check_each(program, all, has_avx512);
    let ty = cite("RattleSwapping", "Linking", "Routines");
    program.define("routines", ty, for_the_build(list), None);
}

#[never_panics]
fn check_each<level l>(program: &mut Module, mut all: &[Assembled], has_avx512: bool) -> Term
    logic l
    ensures { (ListsRoutines {l}) has_avx512 (definitions_of program.new) (term_of result) all.now }
{
    let mut list = nil();
    while let Some((last, earlier)) = all.split_last() {
        let name = format!("routine-{}", earlier.len());
        program.define_opaque(
            name.as_str(),
            has_bytes(last, has_avx512),
            linking("refl"),
            None,
        );
        list = cons(Term::pair(quote_id(last.code.id()), routine(last)), list);
        all = earlier;
    }
    list
}

#[never_panics]
fn routine<level l>(it: &Assembled) -> Term
    logic l
    ensures { term_of result ≡ (routine_in {l}) it.now }
{
    Term::global(&it.library, it.routine.as_str())
}

#[never_panics]
fn has_bytes<level l>(it: &Assembled, has_avx512: bool) -> Term
    logic l
    ensures { term_of result ≡ (assembles {l}) has_avx512 ((routine_in {l}) it.now) it.now.code.item }
{
    let code = Term::project(routine(it), "code");
    let bytes = quote_bytes(it.code.item().as_slice());
    let assemble = cite("RattleAssembly", "Encoding", "assemble").apply(quote_bool(has_avx512));
    let claim = cite("std", "Path", "◌≡◌")
        .apply(assemble.apply(code))
        .apply(cite("std", "Option", "some").apply(bytes));
    for_the_build(claim)
}

#[never_panics]
fn quote_bytes(mut bytes: &[u8]) -> Term
    ensures { term_of result ≡ quote_list number bytes.now }
{
    let mut list = nil();
    while let Some((last, earlier)) = bytes.split_last() {
        list = cons(Term::Number(*last as u64), list);
        bytes = earlier;
    }
    list
}

#[never_panics]
pub fn code_of<level l>(all: Vec<Assembled>) -> Vec<Named<Vec<u8>>>
    logic l
    ensures { map (λ it. (it.id, it.item)) result ≡ map (code_in {l}) all }
{
    let mut codes = Vec::new();
    for Assembled { code, .. } in all {
        codes.push(code);
    }
    codes
}
