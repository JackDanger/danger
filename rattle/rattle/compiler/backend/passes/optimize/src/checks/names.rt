// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Every type, impl and generic function that a function names has to exist.

ghost { from Rattle.codegen.specs.Closed use HasFunction, HasHeadOf };
ghost { from Rattle.codegen.specs.Internal.Index use Every, IsDeclaredBy };
ghost { from Rattle.inlined.specs.Inlined use NamesExist };
ghost { from Rattle.layout.specs.Internal.Memos use Has };
ghost { from Rattle.layout.specs.Sources use Declares };
ghost { from Rattle.mir.specs.Items use function_of };
ghost { from Rattle.mir.specs.Meaning use term_of };
ghost {
  from Rattle.mir_optimizer.specs.Checks.Mentions use ids_in, of_body, of_mention, of_mentions
};
ghost { from RattleDenotation.Program use Program };
ghost { from RattleLanguage.Proofs.Options use All };
ghost { use RattleLanguage.Types };
ghost { from RattleLemmas.Options use IfSome, MatchOption };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleUsable.Conditions use Each };
ghost { from std.List use map };

use super::mentions::Mention;
use base::ItemId;
use layout::ItemMap;
use mir::{Declaration, Function, FunctionRef, List, Term};
use mir_library::Declarations;

/// The functions that have to exist, or `None` if a type or an impl doesn't. Only ill-formed input
/// names such an item. It can come from any source or declaration, so this tests the result.
pub fn named_functions(
    function: &Function<'_>,
    mentions: &[Mention<'_>],
    declarations: &Declarations,
) -> Option<Vec<ItemId>>
    requires { of_mentions mentions.now ≡ of_body (function_of function.now).body }
    ensures {
        IfSome result λ ids. (program : Program)
          → Every (IsDeclaredBy program.declarations) declarations.now.list
          → Every (HasFunction program) ids
          → NamesExist program (function_of function.now)
    }
{
    if !are_declared(function.generics.terms.clone(), declarations.items()) {
        return None;
    }
    Some(function_ids(mentions))
}

fn function_ids(mentions: &[Mention<'_>]) -> Vec<ItemId>
    ensures { result ≡ ids_in (of_mentions mentions.now) }
{
    let mut ids = Vec::new();
    for mention in mentions {
        add_function_id(mention, &mut ids);
    }
    ids
}

fn add_function_id(mention: &Mention<'_>, ids: &mut Vec<ItemId>)
    ensures { ids.new ≡ ids.old ++ ids_in (of_mention mention.now) }
{
    if let Some(id) = function_id(mention) {
        ids.push(id);
    }
}

/// A direct call of a function that isn't generic is left to the linker.
fn function_id(mention: &Mention<'_>) -> Option<ItemId>
    ensures {
        let ids = ids_in (of_mention mention.now) in
        MatchOption result (ids ≡ []) λ id. ids ≡ [ id ]
    }
{
    match mention {
        Mention::Call(FunctionRef::Function(id, arguments)) => {
            if arguments.len() > 0 { Some(*id) } else { None }
        }
        Mention::Pointer(FunctionRef::Function(id, _)) => Some(*id),
        _ => None,
    }
}

fn are_declared<'a>(mut terms: List<'a, Term<'a>>, items: &ItemMap) -> bool
    ensures {
        IsTrue result
        → (program : Program) → Each (Has program.declarations) items.now.1
        → All (HasHeadOf program) (map term_of terms)
    }
{
    while let Some(term) = terms.next() {
        if !is_declared(&term, items) {
            return false;
        }
    }
    true
}

fn is_declared(term: &Term<'_>, items: &ItemMap) -> bool
    ensures {
        IsTrue result
        → (program : Program) → Each (Has program.declarations) items.now.1
        → HasHeadOf program (term_of term.now)
    }
{
    match term {
        Term::Named(id, _) => matches!(declaration(*id, items), Some(Declaration::Type(_))),
        Term::Impl(id, _) => matches!(declaration(*id, items), Some(Declaration::Impl(_))),
        _ => true,
    }
}

fn declaration(id: ItemId, items: &ItemMap) -> Option<Declaration<'_>>
    ensures {
        IfSome result λ it.
          (program : Types.Declarations) → Each (Has program) items.now.1 → Declares program id it
    }
{
    Some(items.find(id)?.declaration())
}
