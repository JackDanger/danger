// Modified by Anthropic, 2026-12-14

//! Checks the lifetimes in a generic associated type's `where` clauses, in its trait and in each impl.

ghost { from Rattle.borrowck.specs.Faults use FailsIf, KeepsFault };
ghost { from Rattle.borrowck.specs.Ids.Tables use Grows, HasEvidence, IsInstance };
ghost { from Rattle.borrowck.specs.Internal.Known.Families use IsApply };
ghost { from Rattle.borrowck.specs.Internal.Known.Scopes use IsOfTrait, IsScopeOf, Serves, Shows };
ghost {
  from Rattle.known.specs.Families use
    AsksLike, IsClauseOf, IsFamilyOf, IsHeaderOf, IsHidden, IsReadFrom, IsWrittenIn
};
ghost { from Rattle.known.specs.Scopes use reach, reach_by, seen };
ghost { from Rattle.known.specs.World use IsItem, IsUsable, reach_of };
ghost { from Rattle.types.specs.Internal.Marks use marks_of };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::context::{Hidden, Known, Scope};
use crate::families::Clauses;
use crate::families::members::{Member, limits_in};
use crate::ids::{EvidenceId, OriginId};
use crate::impls::push_errors;
use crate::origins::{Holder, static_origin};
use crate::regions::shapes::require_well_formed;
use crate::regions::{Argument, Instance, Region, Relations};
use crate::rules::{header_type, require_declared_bounds};
use crate::signature::{assume_all, start_without_bounds, unmet_bounds};
use crate::witnesses::instances::trait_instance;
use crate::witnesses::promises::read_promises;
use crate::witnesses::{Written, check_part};
use crate::{Error, Scratch};
use base::ItemId;
use types::{Family, Head, Item, ItemKind, Outlives, Part, Table, Tested, Ty};
use walk::Preorder;

/// That one of a family's arguments outlives its lifetime with the second index.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Clause {
    Lifetime(u32, u32),
    Type(u32, u32),
}

/// The trait's clauses have to imply those of a hidden impl, which have to make its parts well formed.
pub fn check_hidden_impl(
    relations: &mut Relations,
    items: Known<'_>,
    item: &Item,
    family: Family<'_>,
    errors: &mut Vec<(ItemId, Error)>,
)
    requires { IsHidden (reach_by items) item.now family }
    ensures { KeepsFault relations.old.tables relations.new.tables }
{
    let (scope, hidden) = (Scope::of_item(items, item), items.hidden(item, family));
    if is_stricter(relations, &scope, item, &hidden, family) {
        return errors.push((item.id(), Error::StricterClause));
    }

    relations.limits = limits_in(
        items.items(),
        Member {
            of_impl: hidden.outer,
            of_trait: family.outer(),
            declared: family.item(),
        },
    );
    relations.unheld.is_tracked = true;
    relations.start(&scope);
    let evidence = own_evidence(relations, &scope, &hidden, family, Clauses::Ignored);
    if let Some(value) = scope.family_type(item) {
        require_type(relations, &scope, family, evidence, value);
    }
    check_parts(relations, &scope, &hidden, family, evidence);
    push_errors(relations, &scope, item.id(), errors);
}

fn check_parts(
    relations: &mut Relations,
    scope: &Scope<'_>,
    hidden: &Hidden<'_>,
    family: Family<'_>,
    evidence: EvidenceId,
)
    requires serves { Serves scope.now relations.old.tables }
    requires hidden { IsWrittenIn scope.now.table.now scope.now.generics.now hidden.now }
    requires header {
        IsHeaderOf (seen scope.now) scope.now.table.now scope.now.generics.now family hidden.now
    }
    requires ids { HasEvidence relations.old.tables evidence }
    requires shows { Shows relations.old.tables evidence (Some family.item.now.path.id) }
    ensures { Grows relations.old.tables relations.new.tables }
{
    for &(index, witness) in hidden.witnesses {
        // No body assumes the lifetime bounds of a family's parts.
        check_part(relations, scope, evidence, index, witness, false);
    }
}

fn is_stricter(
    relations: &mut Relations,
    scope: &Scope<'_>,
    item: &Item,
    hidden: &Hidden<'_>,
    family: Family<'_>,
) -> bool
    requires item { IsUsable (reach scope.now) item.now × IsScopeOf scope.now item.now }
    requires hidden { IsReadFrom (reach scope.now) item.now hidden.now }
    requires header {
        IsHeaderOf (seen scope.now) scope.now.table.now scope.now.generics.now family hidden.now
    }
    requires asked { AsksLike hidden.now.outer.now item.now }
    requires family { IsFamilyOf (reach scope.now) family }
    ensures { KeepsFault relations.old.tables relations.new.tables }
{
    start_without_bounds(relations, scope, item.generics().lifetimes().len());

    let (outer, own) = (scope.home_of(hidden.outer), relations.tables.own());
    assume_all(
        relations,
        scope,
        outer,
        scope.outlives(outer),
        Instance::new(own.lifetimes, own.arguments),
    );
    own_evidence(relations, scope, hidden, family, Clauses::Assumed);
    relations.require_outlives(scope, item, own);
    family.has_type() && !unmet_bounds(relations, scope).is_empty()
}

/// Assumes that the outer impl's header is well formed, and gives what the hidden impl shows.
fn own_evidence(
    relations: &mut Relations,
    scope: &Scope<'_>,
    hidden: &Hidden<'_>,
    family: Family<'_>,
    clauses: Clauses,
) -> EvidenceId
    requires serves { Serves scope.now relations.old.tables }
    requires hidden { IsWrittenIn scope.now.table.now scope.now.generics.now hidden.now }
    requires header {
        IsHeaderOf (seen scope.now) scope.now.table.now scope.now.generics.now family hidden.now
    }
    requires family { IsFamilyOf (reach scope.now) family }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { HasEvidence relations.new.tables result }
    ensures shows { Shows relations.new.tables result (Some family.item.now.path.id) }
{
    for &argument in hidden.of_trait {
        header_type(relations, scope, argument);
    }

    let written = Written {
        home: scope.home(),
        within: relations.tables.own(),
        lifetimes: hidden.lifetimes,
        terms: hidden.terms,
    };
    let outer = relations.families.enter(clauses);
    let evidence = relations.family_evidence(scope, family.index(), &written);
    relations.families.clauses = outer;
    evidence
}

/// An impl's type has to be well formed, and outlive what the trait says.
fn require_type(
    relations: &mut Relations,
    scope: &Scope<'_>,
    family: Family<'_>,
    evidence: EvidenceId,
    ty: Ty,
)
    requires serves { Serves scope.now relations.old.tables }
    requires ids { HasEvidence relations.old.tables evidence }
    requires family { IsFamilyOf (reach scope.now) family }
    requires shows { Shows relations.old.tables evidence (Some family.item.now.path.id) }
    requires ty { Has scope.now.table.now ty }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let (shape, own) = (relations.shape(scope, ty), relations.tables.own());
    let regions = relations.regions_of(scope, scope.home(), ty, &own);
    require_well_formed(relations, shape, regions);
    require_declared_bounds(relations, scope, ty, regions);

    let instance = trait_instance(relations, scope, evidence);
    for &bound in scope.clauses(family) {
        if family.promises(bound) {
            require_promised(relations, scope, family, bound, instance);
        }
    }
}

fn require_promised(
    relations: &mut Relations,
    scope: &Scope<'_>,
    family: Family<'_>,
    bound: Outlives,
    instance: Instance,
)
    requires serves { Serves scope.now relations.old.tables }
    requires family { IsFamilyOf (reach scope.now) family × IsClauseOf family.item.now bound }
    requires ids { IsInstance relations.old.tables instance }
    requires whole { IsOfTrait relations.old.tables instance family.item.now.path.id }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let home = scope.home_of(family.item());
    if let Some((longer, shorter)) = relations.sides_of(scope, home, bound, instance) {
        relations.outlive(longer, shorter);
    }
}

impl Scratch {
    /// A generic associated type has to state each bound between its arguments that holds
    /// wherever its trait uses it. Otherwise no impl could rely on that.
    pub fn has_required_clauses(
        &mut self,
        tested: &mut Tested<'_>,
        id: ItemId,
    ) -> Result<bool, Error>
        ensures own { FailsIf self.new.walk.relations.tables result }
        ensures items { tested.new.items.now ≡ tested.old.items.now }
    {
        self.forgive();
        let users = reach_users(tested, id).ok_or(Error::IllFormed)?;
        let mut marks = tested.marks();
        let items = Known::of_crate(tested, &mut marks).ok_or(Error::IllFormed)?;
        let Some(family) = items.as_family(id) else {
            return Ok(true);
        };

        let (relations, mut required, mut is_used) = (&mut self.walk.relations, Vec::new(), false);
        for &id in users.as_slice() {
            if let Some(found) = clauses_in(relations, items, items.item(id), family) {
                required = if is_used {
                    both(&required, &found)
                } else {
                    found
                };
                is_used = true;
            }
        }

        relations.start(&Scope::of_item(items, family.item()));
        let mut stated = Vec::new();
        add_clauses(relations, relations.tables.own(), &mut stated);
        relations.tables.fault()?;
        Ok(both(&required, &stated).len() == required.len())
    }
}

/// `None` if the item or one of those that use it is ill formed.
fn reach_users(tested: &mut Tested<'_>, id: ItemId) -> Option<Vec<ItemId>>
    ensures items { tested.new.items.now ≡ tested.old.items.now }
    ensures reached {
        IfSome result λ ids.
          All (IsItem (reach_of tested.new.items.now (marks_of tested.new) [])) (id ∷ ids)
    }
{
    if !tested.reach(id) {
        return None;
    }
    let mut marks = tested.marks();
    let items = Known::of_crate(tested, &mut marks)?;
    let ids = match items.as_family(id) {
        Some(family) => users(items, family),
        None => Vec::new(),
    };
    for &user in ids.as_slice() {
        if !tested.reach(user) {
            return None;
        }
    }
    Some(ids)
}

/// The trait, its methods, and its other generic associated types' bounds.
fn users(items: Known<'_>, family: Family<'_>) -> Vec<ItemId>
    requires { IsFamilyOf (reach_by items) family }
{
    let mut ids = Vec::new();
    if !family.has_type() {
        return ids;
    }

    let (outer, declared) = items.trait_item(family.outer().id());
    ids.push(outer.id());
    ids.extend_from_slice(declared.methods());
    ids.extend_from_slice(declared.final_methods());
    for part in Scope::of_item(items, outer).parts(outer) {
        if let &Part::Family(id) = part
            && id != family.id()
            && let Some(bounds) = items.bounds_family(id)
        {
            ids.push(bounds.id());
        }
    }
    ids
}

/// The clauses that hold at some use of the family in a header, unless it has none.
fn clauses_in(
    relations: &mut Relations,
    items: Known<'_>,
    user: &Item,
    family: Family<'_>,
) -> Option<Vec<Clause>>
    requires user { IsUsable (reach_by items) user.now }
    requires family { IsFamilyOf (reach_by items) family }
    ensures { KeepsFault relations.old.tables relations.new.tables }
{
    let scope = Scope::of_item(items, user);
    let uses = uses_in(&scope, user, family);
    if uses.is_empty() {
        return None;
    }

    relations.start(&scope);
    if let Some(signature) = scope.signature(user) {
        assume_parameters(relations, &scope, &scope.table.children_at(signature)[1..]);
    }
    Some(clauses_at(relations, &scope, &uses))
}

fn assume_parameters(relations: &mut Relations, scope: &Scope<'_>, parameters: &[Ty])
    requires serves { Serves scope.now relations.old.tables }
    requires has { All (Has scope.now.table.now) parameters.now }
    ensures { Grows relations.old.tables relations.new.tables }
{
    for &parameter in parameters {
        relations.signature_type(scope, parameter);
    }
}

fn clauses_at(relations: &mut Relations, scope: &Scope<'_>, uses: &[Ty]) -> Vec<Clause>
    requires serves { Serves scope.now relations.old.tables }
    requires uses { All (IsApply scope.now.table.now) uses.now }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let (own, mut found) = (relations.tables.own(), Vec::new());
    for &witness in uses {
        let evidence = relations.evidence_of(scope, scope.home(), witness, own);
        read_promises(relations, scope);
        add_clauses(
            relations,
            relations.tables.evidence(evidence).of,
            &mut found,
        );
    }
    found
}

fn uses_in(scope: &Scope<'_>, user: &Item, family: Family<'_>) -> Vec<Ty>
    requires user { IsUsable (reach scope.now) user.now }
    requires family { 0 < family.item.now.generics.inherited }
    ensures { All (IsApply user.now.table) result }
{
    let mut uses = Vec::new();
    if let ItemKind::Trait(_) = user.kind() {
        for part in scope.parts(user) {
            if let Part::Witness(bound) = part {
                add_uses(user.table(), *bound, family, &mut uses);
            }
        }
    } else if let Some(signature) = scope.signature(user) {
        add_uses(user.table(), signature, family, &mut uses);
    }
    uses
}

fn add_uses(table: &Table, ty: Ty, family: Family<'_>, uses: &mut Vec<Ty>)
    requires has { Has table.now ty × All (IsApply table.now) uses.old }
    requires family { 0 < family.item.now.generics.inherited }
    ensures { All (IsApply table.now) uses.new }
{
    let mut walk = Preorder::new(ty);
    while let Some(part) = walk.next() {
        if is_use(table, part, family) {
            uses.push(part);
        }
        walk.enter(table.children_at(part));
    }
}

/// Whether it applies the family of the trait's own witness.
fn is_use(table: &Table, ty: Ty, family: Family<'_>) -> bool
    requires has { Has table.now ty }
    requires family { 0 < family.item.now.generics.inherited }
    ensures { IsTrue result → IsApply table.now ty }
{
    let (own_witness, children) = (
        family.item().generics().inherited() - 1,
        table.children_at(ty),
    );
    table.head_at(ty) == Head::Apply(family.index())
        && matches!(children.first(), Some(outer) if table.head_at(*outer) == Head::Parameter(own_witness))
}

/// Adds each clause that is known to hold of these arguments.
fn add_clauses(relations: &Relations, instance: Instance, found: &mut Vec<Clause>)
    requires { IsInstance relations.now.tables instance }
{
    for position in 0..instance.lifetimes.len() {
        let Some(shorter) = named_lifetime(relations, instance, position) else {
            continue;
        };
        for index in 0..instance.lifetimes.len() {
            if matches!(named_lifetime(relations, instance, index), Some(longer) if longer != shorter && relations.is_known(longer, shorter))
            {
                found.push(Clause::Lifetime(index, position));
            }
        }
        for index in 0..instance.arguments.len() {
            if matches!(relations.tables.argument(instance.arguments.at(index)), Argument::Type(regions) if relations.are_known(regions, shorter))
            {
                found.push(Clause::Type(index, position));
            }
        }
    }
}

/// Unless it is `'static`, or a `for<..>`'s.
fn named_lifetime(relations: &Relations, instance: Instance, position: u32) -> Option<OriginId>
    requires instance { IsInstance relations.now.tables instance }
    requires position { position < instance.lifetimes.end - instance.lifetimes.start }
{
    match relations.tables.region(instance.lifetimes.at(position)) {
        Region::Origin(origin)
            if origin != static_origin()
                && matches!(relations.tables.holder(origin), Holder::Caller) => Some(origin),
        _ => None,
    }
}

fn both(these: &[Clause], those: &[Clause]) -> Vec<Clause> {
    let mut common = Vec::new();
    for clause in these {
        if those.contains(clause) {
            common.push(*clause);
        }
    }
    common
}
