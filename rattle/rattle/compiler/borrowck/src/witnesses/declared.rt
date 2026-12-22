// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An impl's method asks no more of a witness than its declaration gives.

ghost { from Rattle.borrowck.specs.Ids.Tables use Grows, IsEvidence, IsHolder, IsInstance };
ghost {
  from Rattle.borrowck.specs.Internal.Known.Scopes use Fills, IsComplete, IsScopeOf, Serves, Suits
};
ghost { from Rattle.known.specs.Scopes use reach };
ghost { from Rattle.known.specs.World use IsUsable };
ghost { from RattleLemmas.Options use IfSome };

use crate::context::Scope;
use crate::families::Clauses;
use crate::ids::key;
use crate::origins::Holder;
use crate::range::IdRange;
use crate::regions::{Instance, Relations};
use crate::witnesses::Evidence;
use crate::witnesses::bounds::own_uncached;
use crate::witnesses::reading::asked_bound;
use types::{Head, Item, Parameter};

/// A bound with no `for<..>` has been equated already.
pub fn require_declared(
    relations: &mut Relations,
    scope: &Scope<'_>,
    member: &Item,
    declared: &Item,
    instance: Instance,
)
    requires serves { Serves scope.now relations.old.tables }
    requires member { IsUsable (reach scope.now) member.now × IsScopeOf scope.now member.now }
    requires declared { IsUsable (reach scope.now) declared.now }
    requires ids { IsInstance relations.old.tables instance }
    requires suits { Suits instance declared.now.generics }
    requires supplies {
        Fills relations.old.tables instance declared.now (length declared.now.generics.parameters)
    }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let clauses = relations.families.enter(Clauses::Ignored);
    for index in member.generics().inherited() as usize..member.generics().parameters().len() {
        if let Some((own, theirs)) = binding_pair(member, declared, index) {
            require_one(relations, scope, member, own, declared, theirs, instance);
        }
    }
    relations.families.clauses = clauses;
}

/// The parameter's position in each item, if it is a witness of a `for<..>` bound.
fn binding_pair(member: &Item, declared: &Item, index: usize) -> Option<(u32, u32)> {
    if let &Parameter::Witness(bound) = member.generics().parameters().get(index)?
        && member.table().has(bound)
        && matches!(member.table().head_at(bound), Head::Bound { binds, .. } if binds > 0)
    {
        let offset = u32::try_from(index.checked_sub(
            member.generics().inherited() as usize,
        )?).ok()?;
        return Some((
            u32::try_from(index).ok()?,
            declared.generics().inherited().checked_add(offset)?,
        ));
    }
    None
}

fn require_one(
    relations: &mut Relations,
    scope: &Scope<'_>,
    member: &Item,
    own: u32,
    declared: &Item,
    theirs: u32,
    instance: Instance,
)
    requires serves { Serves scope.now relations.old.tables }
    requires member { IsUsable (reach scope.now) member.now × IsScopeOf scope.now member.now }
    requires declared { IsUsable (reach scope.now) declared.now }
    requires ids { IsInstance relations.old.tables instance }
    requires suits { Suits instance declared.now.generics }
    requires supplies {
        Fills relations.old.tables instance declared.now (length declared.now.generics.parameters)
    }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let Some((wanted, placeholders)) = wanted_by(relations, scope, member, own) else {
        return relations.tables.refuse();
    };
    let Some((given, _)) = bound_at(
        relations,
        scope,
        declared,
        theirs,
        instance,
        Holder::Statement,
    ) else {
        return relations.tables.refuse();
    };
    meet_given(relations, scope, given, wanted, placeholders);
}

fn meet_given(
    relations: &mut Relations,
    scope: &Scope<'_>,
    given: Evidence,
    wanted: Evidence,
    placeholders: IdRange<key::Origin>,
)
    requires serves { Serves scope.now relations.old.tables }
    requires given { IsEvidence relations.old.tables given × IsComplete relations.old.tables given }
    requires wanted { IsEvidence relations.old.tables wanted }
    requires complete { IsComplete relations.old.tables wanted }
    requires placeholders { placeholders.end ≤ relations.old.tables.origins }
    ensures { Grows relations.old.tables relations.new.tables }
{
    if given.trait_id != wanted.trait_id {
        return relations.tables.refuse();
    }
    let shown = relations.tables.push_evidence(given);
    relations.meet(scope, shown, wanted, placeholders);
}

fn wanted_by(
    relations: &mut Relations,
    scope: &Scope<'_>,
    member: &Item,
    index: u32,
) -> Option<(Evidence, IdRange<key::Origin>)>
    requires serves { Serves scope.now relations.old.tables }
    requires member { IsUsable (reach scope.now) member.now × IsScopeOf scope.now member.now }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid {
        IfSome result
          λ it. IsEvidence relations.new.tables it.0 × (it.1.end ≤ relations.new.tables.origins)
    }
    ensures complete { IfSome result λ it. IsComplete relations.new.tables it.0 }
{
    let own = own_uncached(relations);
    bound_at(relations, scope, member, index, own, Holder::Placeholder)
}

fn bound_at(
    relations: &mut Relations,
    scope: &Scope<'_>,
    declared: &Item,
    index: u32,
    instance: Instance,
    holder: Holder,
) -> Option<(Evidence, IdRange<key::Origin>)>
    requires serves { Serves scope.now relations.old.tables }
    requires declared { IsUsable (reach scope.now) declared.now }
    requires ids { IsInstance relations.old.tables instance }
    requires suits { Suits instance declared.now.generics }
    requires supplies {
        Fills relations.old.tables instance declared.now (length declared.now.generics.parameters)
    }
    requires holder { IsHolder relations.old.tables holder }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid {
        IfSome result
          λ it. IsEvidence relations.new.tables it.0 × (it.1.end ≤ relations.new.tables.origins)
    }
    ensures complete { IfSome result λ it. IsComplete relations.new.tables it.0 }
{
    let Some(bound) = asked_bound(scope, declared, index) else {
        return None;
    };
    Some(relations.bound_in(scope, scope.home_of(declared), bound, instance, holder))
}
