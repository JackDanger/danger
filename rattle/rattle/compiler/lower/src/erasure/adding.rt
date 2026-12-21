// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Adds a table's entries, each after those that its term needs.

ghost { from Rattle.lower.types use context-Error as Error, erasure-Erased as Erased };
ghost { from Rattle.types.types use head-Head as Head };

use crate::built_in::BuiltIn;
use crate::checked::{after, before, nth, plus, put, to_u32};
use crate::erasure::chains::chain_for;
use crate::erasure::forms::{
    built_in_type, contents, is_marker, is_taken, named_form, scalar_for, shown_by, term_for,
    trait_of_impl, trait_of_part,
};
use crate::erasure::{
    APPLY, Erased, Erasure, Known, POINTER, UNIT, library_arguments, library_impl,
};
use crate::{Context, Error};
use base::{ItemId, SmallVec};
use mir::{Term, TermIndex};
use types::{Access, Head, IntTy, LangItem, Scalar, Table, Ty};
use walk::Preorder;

impl Erasure {
    ghost {
      from Rattle.lower.specs.Internal.Erasures.Erasable use
        AddsArguments, CanForm, HasArity, HasParts, IsMade, IsOn, IsSound, IsTerm, IsTraitItem,
        OnlyMakes, StaysOn, Suits, shown_by, terms_in
    };
    ghost {
      from Rattle.lower.specs.Internal.Erasures.Erasing use
        AddsIfReady, Applies, Erases, ErasesLeaf, FindsForm, Gathers, HasEntry, IsVisited,
        PicksBuiltIn, Visits, contents, known_by
    };
    ghost { from Rattle.lower.specs.Internal.Erasures.Interning use EndBy, Interns, plain_type };
    ghost { from Rattle.lower.specs.Internal.Ready use HasVisited, KnowsTerm };
    ghost { from Rattle.lower.specs.Known use known_of };
    ghost { from Rattle.lower.specs.Terms use parameter_shows, shows };
    ghost { from Rattle.lower.types use context-Error as Error };
    ghost { from Rattle.lower.types use erasure-Erased as Erased };
    ghost { from Rattle.mir.specs.Meaning use ty_of };
    ghost { from Rattle.mir.types use ty-Ty as mir_Ty_ };
    ghost { from RattleLemmas.Quantifiers use All };
    ghost { from RattleLemmas.Results use IfErr, IfOk, OnOk };
    ghost { from RattleLemmas.Options use IfSome, MatchOption };
    ghost { from RattleLemmas.Tests use IsTrue };
    ghost { from std.List use map };
    ghost { from Rattle.types.specs.Layout.Storage use nodes };
    ghost { from Rattle.types.specs.Table use ChildrenComeFirst, Has, node_at };
    ghost { from Rattle.types.types use head-Head as Head };
    ghost { from Rattle.types.types use item-Generics as Generics };

    /// Adds the entry, after those that its term needs.
    #[inline(never)]
    pub(super) fn add(&mut self, cx: &Context<'_>, table: &Table, root: Ty) -> Result<(), Error>
        requires ready { IsOn cx.now table.now self.old }
        requires has { Has table.now root }
        ensures ready { OnOk result (StaysOn cx.now table.now self.old self.new) }
        ensures visited { OnOk result (HasVisited self.new root) }
        ensures visits { Visits (known_by cx.now) table.now [ root ] self.old self.new result }
        ensures counted { IfErr result λ it. it ≢ Error.TooManyGenerics }
    {
        let mut to_visit = Preorder::new(root);
        while let Some(ty) = to_visit.next() {
            if !self.is_visited(ty) && !self.add_if_ready(cx, table, ty)? {
                // Its parts come next, then its contents, and then the entry again.
                to_visit.push(ty);
                to_visit.enter(contents(table, ty));
                to_visit.enter(table.children_at(ty));
            }
        }
        Ok(())
    }

    /// Says whether it added the entry. A compound one waits until its parts and contents are visited.
    fn add_if_ready(&mut self, cx: &Context<'_>, table: &Table, ty: Ty) -> Result<bool, Error>
        requires ready { IsOn cx.now table.now self.old }
        requires has { Has table.now ty }
        ensures ready { OnOk result (StaysOn cx.now table.now self.old self.new) }
        ensures visited { IfOk result λ added. IsTrue added → HasVisited self.new ty }
        ensures counted { IfErr result λ it. it ≢ Error.TooManyGenerics }
        ensures adds {
            HasEntry self.old ty (λ it. IsVisited it → ⊥)
            → AddsIfReady (known_by cx.now) table.now ty self.old self.new result
        }
    {
        let erased = match self.leaf(cx, table, ty) {
            Some(erased) => erased,
            None => {
                if !self.are_visited(table.children_at(ty))
                    || !self.are_visited(contents(table, ty))
                {
                    return Ok(false);
                }
                self.compound(cx, table, ty)?
            }
        };
        put(&mut self.entries, ty.index() as usize, erased);
        Ok(true)
    }

    /// What the entry becomes, if that needs no other entry's term.
    fn leaf(&mut self, cx: &Context<'_>, table: &Table, ty: Ty) -> Option<Erased>
        requires ready { IsOn cx.now table.now self.old }
        requires has { Has table.now ty }
        ensures ready { StaysOn cx.now table.now self.old self.new }
        ensures suits {
            MatchOption result
              (HasParts cx.now table.now self.new ty)
              (Suits cx.now table.now self.new ty)
        }
        ensures erases { ErasesLeaf (known_by cx.now) table.now ty self.old self.new result }
    {
        let form = match table.head_at(ty) {
            Head::Parameter(index) => return Some(nth(&self.parameters, index as usize).0),
            Head::Impl(_) | Head::BuiltIn(_) | Head::Part(_)
                if is_marker(cx, self.trait_shown(cx, table, ty)) => {
                return Some(Erased::Marker);
            }
            Head::Named(id) if self.non_null == Some(id) || self.table == Some(id) => POINTER,
            Head::Reference(_) | Head::Function { .. } => POINTER,
            Head::Pointer { .. } => Head::Pointer { is_mutable: false },
            Head::Scalar(Scalar::Char) => Head::Scalar(Scalar::Int(IntTy::U32)),
            Head::Scalar(scalar) => Head::Scalar(scalar),
            Head::Bound { .. } | Head::Binding(_) | Head::Dyn => UNIT,
            _ => return None,
        };
        Some(self.scalar(form))
    }

    fn scalar(&mut self, form: Head) -> Erased
        requires { IsSound self.old × HasArity form 0 }
        ensures sound { IsSound self.new × OnlyMakes self.old self.new }
        ensures made { IsMade self.new result }
        ensures value {
            (term : ℕ) × (its : mir_Ty_) × (result ≡ Erased.Term term its)
            × (ty_of its ≡ plain_type form)
            × Interns self.old self.new form (length self.old.arguments) term
        }
    {
        let term = self.intern(form, self.arguments.len());
        Erased::Term(term, scalar_for(form).unwrap_or(mir::Ty::Unit))
    }

    /// Its parts and contents are visited already.
    fn compound(&mut self, cx: &Context<'_>, table: &Table, ty: Ty) -> Result<Erased, Error>
        requires ready { IsOn cx.now table.now self.old }
        requires has { Has table.now ty × HasParts cx.now table.now self.old ty }
        requires read {
            All (HasVisited self.old) (node_at table.now ty).children
            × All (HasVisited self.old) (contents table.now ty)
        }
        ensures ready { OnOk result (StaysOn cx.now table.now self.old self.new) }
        ensures suits { IfOk result (Suits cx.now table.now self.new ty) }
        ensures counted { IfErr result λ it. it ≢ Error.TooManyGenerics }
        ensures erases { Erases (known_by cx.now) table.now ty self.old self.new result }
    {
        let (head, parts) = (table.head_at(ty), table.children_at(ty));
        let term = match (head, parts) {
            (Head::Apply(index), [outer, own @ ..]) => {
                self.apply(*outer, self.part_index(table, *outer, index), own)
            }
            _ => {
                let start = self.arguments.len();
                let form = self.form_of(cx, table, head, parts)?;
                self.intern(form, start)
            }
        };
        Ok(Erased::Term(term, mir::Ty::Term(term)))
    }

    /// A family that takes only lifetimes is a witness already. The index is MIR's.
    fn apply(&mut self, outer: Ty, index: u32, own: &[Ty]) -> TermIndex
        requires sound { IsSound self.old }
        requires visited { KnowsTerm self.old outer × All (HasVisited self.old) own.now }
        ensures sound { IsSound self.new × OnlyMakes self.old self.new }
        ensures term { IsTerm self.new result }
        ensures applies { Applies self.old self.new outer index own.now result }
    {
        let family = self.make_term(Head::Part(index), &[self.term(outer)]);
        let start = self.arguments.len();
        self.arguments.push(family);
        self.add_arguments(own);
        if self.arguments.len() > start + 1 {
            return self.intern(APPLY, start);
        }
        self.arguments.truncate(start);
        family
    }

    /// One head for all the types that erase alike. This also adds the term's arguments.
    fn form_of(
        &mut self,
        cx: &Context<'_>,
        table: &Table,
        head: Head,
        parts: &[Ty],
    ) -> Result<Head, Error>
        requires ready { IsOn cx.now table.now self.old }
        requires form { CanForm cx.now table.now self.old head parts.now }
        ensures adds { IfOk result (AddsArguments self.old self.new) }
        ensures counted { IfErr result λ it. it ≢ Error.TooManyGenerics }
        ensures finds {
            FindsForm (known_by cx.now) table.now head parts.now self.old self.new result
        }
    {
        if let Head::BuiltIn(trait_id) = head {
            if let Some(library) = library_impl(cx, table, trait_id, parts) {
                let arguments = library_arguments(table, parts);
                self.add_arguments(arguments.as_slice());
                return Ok(Head::Impl(library));
            }

            let id = self.built_in(cx, table, trait_id, parts)?.checked_id()?;
            if is_taken(cx, id) {
                return Err(Error::IdTaken(id));
            }
            return Ok(Head::Impl(id));
        }

        let start = self.arguments.len();
        self.add_arguments(parts);
        let count = after(&self.arguments, start).len();

        let wanted: usize = match head {
            Head::Named(id) => return Ok(named_form(cx, id, count)),
            Head::Impl(_) => return Ok(head),
            Head::Never => return built_in_type(cx, BuiltIn::Never),
            Head::Tuple => return built_in_type(cx, BuiltIn::Tuple(parts.len())),
            Head::DynTable => {
                prove! { 0 < count };
                return Ok(Head::Impl(BuiltIn::Bundle(count).checked_id()?));
            }
            Head::Part(index) => {
                prove! { (length parts.now ≡ 1) × (count ≡ 1) };
                return Ok(Head::Part(self.part_index(table, nth(parts, 0), index)));
            }
            Head::Number(_) => 0,
            Head::MaybeUninit => 1,
            Head::Array => 2,
            Head::Uncomputed(..) => return Err(Error::Uncomputed),
            _ => unreachable!(),
        };
        prove! { (length parts.now ≡ wanted) × (count ≡ wanted) };
        Ok(head)
    }

    /// The term with this form, and the arguments that have been added from `start` on.
    pub(super) fn intern(&mut self, form: Head, start: usize) -> TermIndex
        requires sound { IsSound self.old }
        requires start { (start ≤ length self.old.arguments) × EndBy self.old start }
        requires arity { HasArity form (length (drop start self.old.arguments)) }
        ensures sound { IsSound self.new × OnlyMakes self.old self.new }
        ensures term { IsTerm self.new result }
        ensures interns { Interns self.old self.new form start result }
    {
        let arguments = after(&self.arguments, start);
        let chain = chain_for(form, arguments, self.chains.len());
        let earlier = nth(&self.chains, chain);
        let mut next = earlier;
        while let Some(position) = next {
            let known = nth(&self.known, position as usize);
            if known.form == form
                && after(before(&self.arguments, known.end), known.start) == arguments
            {
                self.arguments.truncate(start);
                return plus(self.parameter_count, position);
            }
            next = known.earlier;
        }

        if self.first_sealed.is_none() {
            self.terms.push(&term_for(form, arguments));
        }
        let position = to_u32(self.known.len());
        self.known.push(Known {
            form,
            start,
            end: self.arguments.len(),
            earlier,
        });
        put(&mut self.chains, chain, Some(position));
        to_u32(self.parameter_count as usize + position as usize)
    }

    #[inline(always)]
    pub(super) fn add_arguments(&mut self, types: &[Ty])
        requires { IsSound self.old × All (HasVisited self.old) types.now }
        ensures sound { IsSound self.new }
        ensures count {
            length self.new.arguments
            ≡ length self.old.arguments + terms_in self.old types.now
        }
        ensures gathers { Gathers self.old self.new types.now }
    {
        for &ty in types {
            if !self.is_marker(ty) {
                self.arguments.push(self.term(ty));
            }
        }
    }

    /// Picks the impl for a built-in witness, and adds its arguments.
    fn built_in(
        &mut self,
        cx: &Context<'_>,
        table: &Table,
        trait_id: ItemId,
        parts: &[Ty],
    ) -> Result<BuiltIn, Error>
        requires ready { IsOn cx.now table.now self.old }
        requires form { CanForm cx.now table.now self.old (Head.BuiltIn trait_id) parts.now }
        ensures adds { OnOk result (AddsArguments self.old self.new Head.Never) }
        ensures counted { IfErr result λ it. it ≢ Error.TooManyGenerics }
        ensures picks {
            PicksBuiltIn (known_by cx.now) table.now trait_id parts.now self.old self.new result
        }
    {
        let (head, contents) = (
            table.head_at(nth(parts, 0)),
            table.children_at(nth(parts, 0)),
        );
        if trait_id != cx.lang(LangItem::Drop)? {
            self.add_arguments(contents);
            return Ok(BuiltIn::CallPointer(trait_id, after(contents, 1).len()));
        }

        let built_in = match head {
            Head::Tuple => BuiltIn::DropTuple(contents.len()),
            Head::Array => BuiltIn::DropArray,
            Head::Reference(Access::Owning | Access::OwningPinned) => BuiltIn::DropOwner,
            _ => {
                self.add_arguments(before(parts, 1));
                return Ok(BuiltIn::DropNothing);
            }
        };
        self.add_arguments(contents);
        self.add_arguments(after(parts, 1));
        Ok(built_in)
    }

    /// The trait, if this is a witness.
    pub(super) fn trait_shown(&self, cx: &Context<'_>, table: &Table, ty: Ty) -> Option<ItemId>
        requires { IsOn cx.now table.now self.now × Has table.now ty }
        ensures shown { result ≡ shown_by cx.now table.now self.now ty }
        ensures is_trait { IfSome result (IsTraitItem cx.now) }
        ensures value {
            let known = known_of cx.now.items.now cx.now.local.now in
            (generics : Generics)
            → ChildrenComeFirst (nodes table.now)
            → map (λ it. it.1) self.now.parameters
              ≡ map (parameter_shows known generics table.now) generics.parameters
            → result ≡ shows known generics table.now ty
        }
    {
        // It may be a part of a part of a witness. The innermost part's index ends up on top.
        let (mut whole, mut indices) = (ty, SmallVec::new());
        while let Head::Part(index) | Head::Apply(index) = table.head_at(whole) {
            indices.push(index);
            whole = nth(table.children_at(whole), 0);
        }

        let mut shown = match table.head_at(whole) {
            Head::Parameter(index) => nth(&self.parameters, index as usize).1,
            Head::BuiltIn(trait_id) => Some(trait_id),
            Head::Impl(id) => trait_of_impl(cx, id),
            _ => None,
        };
        while let Some(index) = indices.pop() {
            shown = trait_of_part(cx, shown?, index);
        }
        shown
    }
}
