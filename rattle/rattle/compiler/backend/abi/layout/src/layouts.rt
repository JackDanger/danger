// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The layouts that one function is compiled with.

ghost { from Rattle.layout.specs.Handles use Agrees };
ghost { from Rattle.layout.specs.Internal.Forming use CanForm, Forms, IsFrom };
ghost {
  from Rattle.layout.specs.Internal.Functions use
    Denotes, Finds, HasHandles, HasMemo, IsCurrent, IsRightIn, StandsFor, StillDenote, StillFind,
    answers_of, entry_at, first_found, home_of, id_at, id_for, memo_at, root_at, root_for,
    root_of_term
};
ghost { from Rattle.layout.specs.Internal.Ids use Found, IsUsable };
ghost {
  from Rattle.layout.specs.Internal.Lookups use elements_in, elements_within, kind_in, value_at
};
ghost { from Rattle.layout.specs.Internal.Memos use IsMeant, TableStep, behind };
ghost { from Rattle.layout.specs.Internal.Nodes use Grows };
ghost { from Rattle.layout.specs.Internal.Owning use Stays };
ghost { from Rattle.layout.specs.Internal.Places use KeepPlaces };
ghost { from Rattle.layout.specs.Internal.Ranges use Knows, KnowsAll };
ghost { from Rattle.layout.specs.Internal.Steps use AddsTerms, first_unknowns };
ghost { from Rattle.layout.specs.Layouts use IsDepthOf, IsFor };
ghost { from Rattle.layout.specs.Shape use as_extent };
ghost { from Rattle.layout.specs.Types.LayoutsShapeId use ShapeId };
ghost { from Rattle.layout.types use concrete-Concrete as Concrete };
ghost { from Rattle.mir.specs.Items use generics_of };
ghost { from Rattle.std.specs.Collections.Hashed use referent as option_copied };
ghost { from RattleLanguage.Options use is_some };
ghost { from RattleLanguage.Target use x86_64 };
ghost { use RattleLanguage.Types };
ghost { from RattleLanguage.Types use Declarations };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk, OnOk };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.List use map };
ghost { from std.Option use map as option_map, some };

use crate::concrete::{Concrete, Former, Node};
use crate::environment::Environment;
use crate::error::{Missing, unless_missing};
use crate::evaluate::{evaluate, is_marked};
use crate::interner::Interner;
use crate::item::{Item, Items};
use crate::layout::Layout;
use crate::lookup::Lookup;
use crate::memo::{Contents, Entry, Memo};
use crate::shape::{Elements, Parts, Shape};
use crate::table::Table;
use base::{Id, ItemId};
use limits::CompilationConfig;
use mir::{Element, Generics, List, Term, TermIndex, Ty};
use std::marker::Model;

/// The layouts of an item's terms, where they are the same for all generic arguments.
#[derive(Drop)]
pub struct Layouts<'a> {
    environment: Environment,
    terms_have_values: bool,
    table: Table<'a>,
    /// The handles that have been terms, and so needn't be laid out again.
    seen: Vec<bool>,
}

/// A type whose layout a `Layouts` knows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShapeId {
    home: Home,
    kind: Kind,
    layout: Layout,
    ghost invariant: {
        IsUsable (record { home = home; kind = kind; layout = layout })
    },
}

impl Model for ShapeId {
    ghost Value = { Found };

    ghost ShapeId = {
        λ home kind layout. record { home = home; kind = kind; layout = layout }
    };

    ghost facts = { IsUsable };
}

/// A type, and the memo to look it up in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Home {
    /// Which of `shared` has the type's entry, unless the function does.
    owner: Option<u32>,
    ty: Concrete,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Scalar(Ty),
    Array(u64),
    Simd(u64),
    MaybeUninit,
    /// A struct or an enum.
    Instance,
}

impl<'a> Layouts<'a> {
    #[partial]
    pub fn new<S: Items<'a>>(generics: &Generics<'_>, items: &mut S) -> Result<Self, Missing>
        ensures precedes { S-Items.source.precedes items.old items.new }
        ensures sound {
            (program : Declarations)
            → program.target ≡ x86_64
            → S-Items.source.is_in items.new program
            → IfOk result λ layouts. IsFor layouts program (generics_of generics.now)
        }
    {
        let mut layouts: Layouts<'a> = Layouts::with_capacity(
            generics
                .terms
                .len()
                .saturating_add(generics.parameter_count as usize),
        );
        layouts.load(generics, items)?;
        Ok(layouts)
    }

    /// Has no item's terms yet, and room for about this many.
    pub fn with_capacity(terms: usize) -> Self
        ensures { (program : Declarations) → IsRightIn result program }
    {
        Layouts {
            environment: Environment::with_capacity(terms),
            terms_have_values: false,
            table: Table::with_capacity(terms),
            seen: Vec::new(),
        }
    }

    /// Forgets every type and item, and keeps the memory.
    pub fn clear(&mut self)
        ensures { (program : Declarations) → IsRightIn self.new program }
    {
        self.table.clear();
        self.seen.clear();
        self.environment.clear();
    }

    /// Whether some type since `new` or `clear` held too many others.
    pub fn gave_up(&self) -> bool {
        self.table.budget.has_run_out
    }

    /// Whether a new `Layouts` would give up on none of the types since `new` or `clear`, if no item
    /// keeps a layout. A type visits each that it holds once, but for one chain that ends in an error.
    pub fn is_within_budget(&self, limits: CompilationConfig) -> bool {
        let visits = self.table.kept.memo().len() as u64 + limits.max_type_depth() as u64 + 1;
        visits.saturating_add(self.table.budget.skipped) < limits.max_held_types() as u64
    }

    /// Moves on to another item, and keeps the types that are laid out. Their items aren't read again,
    /// so the answers depend on all that has been read since `new` or `clear`.
    #[partial]
    pub fn load<S: Items<'a>>(
        &mut self,
        generics: &Generics<'_>,
        items: &mut S,
    ) -> Result<(), Missing>
        ensures precedes { S-Items.source.precedes items.old items.new }
        ensures sound {
            (program : Declarations)
            → program.target ≡ x86_64
            → S-Items.source.is_in items.new program
            → IsRightIn self.old program
            → IsRightIn self.new program
              × OnOk result (IsFor self.new program (generics_of generics.now))
        }
        ensures keeps {
            (program : Declarations)
            → S-Items.source.is_in items.new program
            → StillDenote self.old self.new program
        }
        ensures handles {
            (program : Declarations)
            → program.target ≡ x86_64
            → S-Items.source.is_in items.new program
            → IsRightIn self.old program
            → generics.now.parameter_count ≡ 0
            → IsTrue self.new.terms_have_values
            → OnOk result (HasHandles self.new program generics.now.terms)
        }
    {
        self.environment.clear();
        self.terms_have_values = false;

        add_parameters(
            &mut self.table.nodes,
            &mut self.environment,
            generics.parameter_count,
        );
        self.terms_have_values = add_terms(
            items,
            &mut self.table,
            &mut self.seen,
            &mut self.environment,
            &generics.terms,
        )?;
        self.table.nodes.note_acyclic();
        Ok(())
    }

    /// Lays out the value that is made of these handles, as `load` would for a term.
    #[partial]
    pub fn add<S: Items<'a>>(
        &mut self,
        former: Former,
        arguments: &[Concrete],
        items: &mut S,
    ) -> Result<Concrete, Missing>
        requires { CanForm self.old.table.nodes former arguments.now }
        ensures precedes { S-Items.source.precedes items.old items.new }
        ensures sound {
            (program : Declarations)
            → S-Items.source.is_in items.new program
            → IsRightIn self.old program
            → IsRightIn self.new program
        }
        ensures keeps {
            (program : Declarations)
            → S-Items.source.is_in items.new program
            → StillDenote self.old self.new program
        }
        ensures formed {
            (program : Declarations) (value : Types.Concrete)
            → S-Items.source.is_in items.new program
            → Forms self.old program former arguments.now value
            → IfOk result λ handle. Denotes self.new program handle value
        }
        ensures earlier { (handle : Concrete) → IsFrom self.old handle → IsFrom self.new handle }
        ensures own { IfOk result (IsFrom self.new) }
        ensures found {
            (program : Declarations)
            → program.target ≡ x86_64
            → S-Items.source.is_in items.new program
            → IsRightIn self.old program
            → StillFind self.old self.new
        }
    {
        let handle = self.table.nodes.form(former, arguments);
        let outcome = lay_out_once(items, &mut self.table, &mut self.seen, handle);
        self.table.nodes.note_acyclic();
        outcome?;
        Ok(handle)
    }

    /// Whether every term is known to have a value, whatever the arguments.
    #[inline]
    pub fn terms_have_values(&self) -> bool
        ensures { result ≡ (answers_of self.now).terms_have_values }
    {
        self.terms_have_values
    }

    /// `None` if the type's layout is known only at run time, or if it has none.
    #[inline]
    pub fn shape(&self, ty: Ty) -> Option<ShapeId>
        ensures { result ≡ (answers_of self.now).shape ty }
    {
        let Ok(handle) = self.environment.resolve(ty) else {
            return None;
        };
        self.find(None, handle)
    }

    /// The size in the type's shape, for less work than `shape`.
    pub fn size(&self, ty: Ty) -> Option<u64>
        ensures {
            let answers = answers_of self.now in
            result ≡ option_map (λ id. (answers.layout id).size) (answers.shape ty)
        }
    {
        let Ok(handle) = self.environment.resolve(ty) else {
            return None;
        };
        Some(self.find(None, handle)?.layout.size)
    }

    /// What `find_shape` gives for the type's shape, for less work.
    pub fn fields(&self, ty: Ty) -> Option<&Shape> {
        let Ok(handle) = self.environment.resolve(ty) else {
            return None;
        };
        let seen = Home {
            owner: None,
            ty: handle,
        };
        self.entry(self.home(seen)?)?.shape()
    }

    /// What the term evaluates to. Unlike a `ShapeId`, it outlasts `load`.
    #[inline]
    pub fn handle(&self, index: TermIndex) -> Option<Concrete>
        ensures { IfSome result λ it. value_at self.now.environment index ≡ Ok it }
    {
        match self.environment.lookup(index) {
            Ok(handle) => Some(handle),
            Err(_) => None,
        }
    }

    #[inline]
    pub fn shape_of(&self, handle: Concrete) -> Option<ShapeId>
        ensures {
            (program : Declarations) (ty : Types.Concrete)
            → program.target ≡ x86_64
            → IsRightIn self.now program
            → Denotes self.now program handle ty
            → IfSome result λ id. StandsFor self.now program id ty
        }
    {
        self.table.nodes.note_acyclic();
        self.find(None, handle)
    }

    /// The same. `add` doesn't change the answer, once there is one.
    #[inline]
    pub fn lasting_shape_of(&self, handle: Concrete) -> Option<ShapeId>
        ensures { IfSome result (Finds self.now handle) }
    {
        self.find(None, handle)
    }

    /// Does nothing, but tells the caller's proof what such an answer stands for.
    #[inline]
    pub fn note_found(&self)
        ensures {
            (program : Declarations) (handle : Concrete) (ty : Types.Concrete) (id : ShapeId)
            → program.target ≡ x86_64
            → IsRightIn self.now program
            → Denotes self.now program handle ty
            → Finds self.now handle id
            → StandsFor self.now program id ty
        }
    {
        self.table.nodes.note_acyclic();
    }

    #[inline]
    pub fn layout(&self, id: ShapeId) -> Layout
        ensures { as_extent result ≡ (answers_of self.now).layout id }
    {
        id.layout
    }

    /// How deeply the type nests, unless it is a scalar.
    pub fn depth(&self, id: ShapeId) -> Option<u64>
        requires { IsCurrent self.now id }
        ensures { IfSome result (IsDepthOf self.now id) }
    {
        match self.entry_of(id) {
            Some(entry) => Some(entry.measured.height()),
            None => None,
        }
    }

    #[inline]
    pub fn kind(&self, id: ShapeId) -> Kind
        ensures { result ≡ (answers_of self.now).kind id }
    {
        id.kind
    }

    /// `None` for a scalar or a `MaybeUninit`, which have no shape.
    #[inline]
    pub fn find_shape(&self, id: ShapeId) -> Option<&Shape>
        requires { IsCurrent self.now id }
        ensures { option_copied result ≡ (answers_of self.now).get id }
    {
        self.entry_of(id)?.shape()
    }

    #[inline]
    pub fn known_shape(&self, id: ShapeId) -> &Shape
        requires { is_some ((answers_of self.now).get id) ≡ true }
        ensures { Some result.now ≡ (answers_of self.now).get id }
    {
        self.entry(id.home).unwrap().shape().unwrap()
    }

    /// A field's type. If that type's layout is kept in its item, the function has to mention it.
    #[inline]
    pub fn field(&self, id: ShapeId, variant: u32, index: u64) -> Option<ShapeId>
        requires { IsCurrent self.now id }
        ensures { result ≡ (answers_of self.now).field id variant index }
    {
        let shape = self.find_shape(id)?;
        let field = shape.field(variant, index)?;
        self.find(id.home.owner, field.1)
    }

    /// The type of an array's or a vector's elements, on the same terms as `field`.
    #[inline]
    pub fn element(&self, id: ShapeId) -> Option<ShapeId>
        requires { IsCurrent self.now id }
        ensures { result ≡ (answers_of self.now).element id }
    {
        let entry = self.entry_of(id)?;
        let elements = elements_within(&entry.contents)?;
        self.find(id.home.owner, elements.ty())
    }

    #[inline]
    fn memo_of(&self, owner: Option<u32>) -> &Memo
        requires { HasMemo self.now owner }
        ensures { Some result.now ≡ memo_at self.now owner }
    {
        let Some(index) = owner else {
            return self.table.kept.memo();
        };
        let item: &'a Item = *self.table.kept.shared().at(Id::new(index));
        &item.memo
    }

    #[inline(always)]
    fn entry(&self, home: Home) -> Option<&Entry>
        requires { HasMemo self.now home.owner }
        ensures { option_copied result ≡ entry_at self.now home }
    {
        self.memo_of(home.owner).get(home.ty)
    }

    /// A scalar has no entry.
    #[inline]
    fn entry_of(&self, id: ShapeId) -> Option<&Entry>
        requires { IsCurrent self.now id }
        ensures { option_copied result ≡ entry_at self.now id.home }
    {
        match id.kind {
            Kind::Scalar(_) => None,
            _ => self.entry(id.home),
        }
    }

    #[inline(always)]
    fn find(&self, owner: Option<u32>, ty: Concrete) -> Option<ShapeId>
        requires { HasMemo self.now owner }
        ensures { result ≡ id_for self.now owner ty }
    {
        self.id_at(self.home(Home { owner, ty })?)
    }

    #[inline(always)]
    fn id_at(&self, home: Home) -> Option<ShapeId>
        requires { HasMemo self.now home.owner }
        ensures { result ≡ id_at self.now home }
    {
        if let Some(ty) = home.ty.as_scalar() {
            return Some(ShapeId {
                home,
                kind: Kind::Scalar(ty),
                layout: Layout::scalar(ty),
            });
        }
        let entry = self.entry(home)?;
        Some(ShapeId {
            home,
            kind: kind_of(&entry.contents)?,
            layout: entry.measured.layout(),
        })
    }

    /// Where the type's shape is kept, from where the type was seen.
    #[inline(always)]
    fn home(&self, seen: Home) -> Option<Home>
        requires { HasMemo self.now seen.owner }
        ensures { result ≡ home_of self.now seen }
    {
        if seen.ty.as_scalar().is_some() {
            return Some(seen);
        }
        let Some(entry) = self.entry(seen) else {
            return Some(seen);
        };
        self.table.kept.note_placed();
        match &entry.contents {
            Contents::Shared(item, place) => self.find_root(seen.owner, *item, *place),
            _ => Some(seen),
        }
    }

    /// An item's memo doesn't keep its table's `shared`, so for one of its fields this searches the
    /// function's terms. Searching all of `shared` would make the answer depend on earlier functions.
    #[inline]
    fn find_root(&self, owner: Option<u32>, item: ItemId, place: u32) -> Option<Home>
        requires { owner ≡ None → place < length self.now.table.kept.shared }
        ensures { result ≡ root_for self.now owner item place }
    {
        match owner {
            None => self.root_at(item, place),
            Some(_) => self.search_terms(item),
        }
    }

    fn search_terms(&self, item: ItemId) -> Option<Home>
        ensures { result ≡ first_found (root_of_term self.now item) (length self.now.environment) }
    {
        let mut found = None;
        for index in 0..self.environment.len() {
            if found.is_none() {
                found = self.root_of_term(item, index);
            }
        }
        found
    }

    fn root_of_term(&self, item: ItemId, index: TermIndex) -> Option<Home>
        ensures { result ≡ root_of_term self.now item index }
    {
        let Ok(handle) = self.environment.lookup(index) else {
            return None;
        };
        match &self.table.kept.memo().get(handle)?.contents {
            Contents::Shared(_, place) => self.root_at(item, *place),
            _ => None,
        }
    }

    #[inline]
    fn root_at(&self, id: ItemId, place: u32) -> Option<Home>
        requires { place < length self.now.table.kept.shared }
        ensures { result ≡ root_at self.now id place }
    {
        let item: &'a Item = *self.table.kept.shared().at(Id::new(place));
        if item.id != id {
            return None;
        }
        Some(Home {
            owner: Some(place),
            ty: item.root?.ty,
        })
    }
}

#[inline]
fn kind_of(contents: &Contents) -> Option<Kind>
    ensures { result ≡ kind_in contents.now }
{
    match contents {
        Contents::Array(shape) => Some(Kind::Array(elements_of(shape)?.count())),
        Contents::Simd(shape) => Some(Kind::Simd(elements_of(shape)?.count())),
        Contents::MaybeUninit => Some(Kind::MaybeUninit),
        Contents::Instance(_) => Some(Kind::Instance),
        Contents::Shared(..) => None,
    }
}

#[inline]
fn elements_within(contents: &Contents) -> Option<Elements>
    ensures { result ≡ elements_within contents.now }
{
    match contents {
        Contents::Array(shape) | Contents::Simd(shape) => elements_of(shape),
        _ => None,
    }
}

#[inline]
fn elements_of(shape: &Shape) -> Option<Elements>
    ensures { result ≡ elements_in shape.now.parts }
{
    match &shape.parts {
        Parts::Elements(elements) => Some(*elements),
        Parts::Variants(_) => None,
    }
}

fn add_parameters(nodes: &mut Interner, environment: &mut Environment, count: u32)
    requires { environment.old ≡ [] }
    ensures step {
        Grows nodes.old nodes.new
          (λ m. Agrees m environment.new (map some (first_unknowns m count)))
    }
    ensures known { KnowsAll nodes.new environment.new }
{
    for index in 0..count {
        let parameter = nodes.handle(Node::Unknown(index));
        environment.push(Ok(parameter));
    }
}

/// Evaluates terms and lays them out, and says whether all their values are known.
#[partial]
fn add_terms<'a, 'b, S: Lookup<'a>>(
    items: &mut S,
    table: &mut Table<'a>,
    seen: &mut Vec<bool>,
    environment: &mut Environment,
    terms: &List<'b, Term<'b>>,
) -> Result<bool, Missing>
    requires { KnowsAll table.old.nodes environment.old }
    ensures {
        TableStep S-Lookup.source behind items.old items.new table.old table.new
          λ m. IfOk result (AddsTerms m terms.now environment.old environment.new)
    }
{
    let mut are_known = true;
    for term in terms.copy() {
        let is_known = add_term(items, table, seen, environment, &term)?;
        are_known &= is_known;
    }
    Ok(are_known)
}

#[inline]
#[partial]
fn add_term<'a, S: Lookup<'a>>(
    items: &mut S,
    table: &mut Table<'a>,
    seen: &mut Vec<bool>,
    environment: &mut Environment,
    term: &Term<'_>,
) -> Result<bool, Missing>
    requires { KnowsAll table.old.nodes environment.old }
    ensures step {
        TableStep S-Lookup.source behind items.old items.new table.old table.new
          λ m. IfOk result (AddsTerms m [ term.now ] environment.old environment.new)
    }
    ensures known { OnOk result (KnowsAll table.new.nodes environment.new) }
{
    let outcome = evaluate(items, &mut table.nodes, environment, term);
    let Some(value) = unless_missing(outcome)? else {
        // A later term may not depend on this one's value.
        let index = environment.len();
        let unknown = table.nodes.handle(Node::Unknown(index));
        environment.push(Ok(unknown));
        return Ok(false);
    };

    environment.push(Ok(value));
    lay_out_once(items, table, seen, value)?;
    Ok(true)
}

#[inline]
#[partial]
fn lay_out_once<'a, S: Lookup<'a>>(
    items: &mut S,
    table: &mut Table<'a>,
    seen: &mut Vec<bool>,
    value: Concrete,
) -> Result<(), Missing>
    requires { Knows table.old.nodes value }
    ensures step { TableStep S-Lookup.source behind items.old items.new table.old table.new λ _. ⊤ }
    ensures stays {
        IsMeant S-Lookup.source behind items.new table.old table.new
        → Stays table.old.kept.memo table.new.kept.memo
    }
    ensures places { KeepPlaces table.old.kept.shared table.new.kept.shared }
{
    if is_marked(seen, value.index) {
        return Ok(());
    }

    table.budget.refill();
    table.held.restart();
    unless_missing(table.lay_out_fully(items, value))?;
    mark(seen, value.index);
    Ok(())
}

fn mark(marks: &mut Vec<bool>, index: u32) {
    if marks.len() <= index as usize {
        marks.resize(2 * index as usize + 1, false);
    }
    marks[index as usize] = true;
}
