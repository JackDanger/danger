// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type whose layout waits for those of the types that it holds. `depth` is for those.

ghost { from RattleLemmas.Results use IfOk };

use crate::concrete::Concrete;
use crate::environment::Environment;
use crate::error::Error;
use crate::memo::{Entry, Measured, Memo};
use crate::spares::Spares;
use crate::variant::{Field, Variant};
use base::IdVec;
use mir::{Element, List, Ty, TypeDefinition};

#[derive(Drop)]
pub(crate) enum Progress<'a> {
    Made(Entry),
    Waits(Open<'a>),
}

#[derive(Drop)]
pub(crate) struct Open<'a> {
    pub(crate) ty: Concrete,
    pub(crate) depth: u64,
    /// The type whose layout it needs next.
    pub(crate) held: Concrete,
    pub(crate) holder: Holder<'a>,
}

#[derive(Drop)]
pub(crate) enum Holder<'a> {
    Array(u64),
    Simd(u64),
    MaybeUninit,
    /// Boxed, since a type that waits is moved several times.
    Instance(Box<(Instance<'a>, Fields<'a>)>),
}

impl<'a> Open<'a> {
    ghost { from Rattle.layout.specs.Internal.Memos use IsWithin };
    ghost { from Rattle.layout.specs.Internal.Opening use IsShallow, Resumes };

    #[inline(always)]
    #[partial]
    pub(crate) fn resume(
        self,
        outcome: Result<Measured, Error>,
        memo: &Memo,
        spares: &mut Spares,
    ) -> Result<Progress<'a>, Error>
        requires shallow { IsShallow self }
        requires within { IfOk outcome (IsWithin self.depth self.held) }
        ensures { Resumes memo.now self outcome result }
    {
        let Open {
            ty,
            depth,
            held,
            holder,
        } = self;
        let measured = match outcome {
            Ok(measured) => measured,
            Err(error) => {
                holder.abandon(spares);
                return Err(error);
            }
        };
        match holder {
            Holder::Array(count) => made(Entry::array(ty, held, measured, count)),
            Holder::Simd(count) => made(Entry::simd(ty, held, measured, count)),
            Holder::MaybeUninit => Ok(Progress::Made(Entry::maybe_uninit(ty, measured))),
            Holder::Instance(boxed) => {
                let (instance, mut fields) = Box::into_inner(boxed);
                fields.add(held, measured);
                instance.fill(ty, depth, Some(fields), memo, spares)
            }
        }
    }
}

impl<'a> Holder<'a> {
    fn abandon(self, spares: &mut Spares) {
        if let Holder::Instance(boxed) = self {
            let (instance, fields) = Box::into_inner(boxed);
            instance.abandon(fields, spares);
        }
    }
}

ghost { use Rattle.layout.specs.Internal.Opening as opening };

#[inline(always)]
fn made<'a>(entry: Result<Entry, Error>) -> Result<Progress<'a>, Error>
    ensures { result ≡ opening.made entry }
{
    match entry {
        Ok(entry) => Ok(Progress::Made(entry)),
        Err(error) => Err(error),
    }
}

/// A struct or an enum, with the variants that are done so far.
#[derive(Drop)]
pub(crate) struct Instance<'a> {
    definition: TypeDefinition<'a>,
    environment: Environment,
    /// They have no offsets yet.
    done: IdVec<Variant, Variant>,
    /// The greatest of their fields' heights.
    height: u64,
    left: List<'a, List<'a, Ty>>,
}

impl<'a> Instance<'a> {
    ghost {
      from Rattle.layout.specs.Internal.Opening use AreShallow, CanHold, Ends, Fills, IsNext, Starts
    };

    #[inline(always)]
    #[partial]
    pub(crate) fn start(
        ty: Concrete,
        depth: u64,
        definition: TypeDefinition<'a>,
        environment: Environment,
        memo: &Memo,
        spares: &mut Spares,
    ) -> Result<Progress<'a>, Error>
        requires { CanHold ty depth }
        ensures { Starts memo.now ty depth definition environment result }
    {
        let left = definition.variants.copy();
        let mut instance = Instance {
            definition,
            environment,
            done: spares.take_variants(left.len()),
            height: 0,
            left,
        };
        let first = instance.next_variant(spares);
        instance.fill(ty, depth, first, memo, spares)
    }

    /// Goes on from the variant that has begun, until a field's layout takes work to find.
    #[partial]
    fn fill(
        mut self,
        ty: Concrete,
        depth: u64,
        begun: Option<Fields<'a>>,
        memo: &Memo,
        spares: &mut Spares,
    ) -> Result<Progress<'a>, Error>
        requires holds { CanHold ty depth }
        requires shallow { AreShallow depth self begun }
        ensures { Fills memo.now ty depth self begun result }
    {
        let mut current = begun;
        while let Some(mut fields) = current {
            match fields.fill(&self.environment, depth, memo) {
                Ok(None) => self.add(fields),
                Ok(Some(held)) => {
                    return Ok(Progress::Waits(Open {
                        ty,
                        depth,
                        held,
                        holder: Holder::Instance(Box::new((self, fields))),
                    }));
                }
                Err(error) => {
                    self.abandon(fields, spares);
                    return Err(error);
                }
            }
            current = self.next_variant(spares);
        }

        let variants = self.done;
        spares.keep_environment(self.environment);
        made(Entry::instance(
            ty,
            &self.definition,
            variants,
            self.height,
            &mut spares.tags,
        ))
    }

    #[inline(always)]
    fn next_variant(&mut self, spares: &mut Spares) -> Option<Fields<'a>>
        ensures { IsNext self.old self.new result }
    {
        let left = self.left.next()?;
        Some(Fields {
            done: spares.take_fields(left.len()),
            height: 0,
            left,
        })
    }

    #[inline]
    fn add(&mut self, fields: Fields<'a>)
        ensures { Ends self.old fields self.new }
    {
        self.done.push(Variant::unplaced(fields.done));
        self.height = self.height.max(fields.height);
    }

    fn abandon(self, fields: Fields<'a>, spares: &mut Spares) {
        spares.keep_fields(fields.done);
        spares.keep_variants(self.done);
        spares.keep_environment(self.environment);
    }
}

/// A variant, with the fields that are done so far.
#[derive(Drop)]
pub(crate) struct Fields<'a> {
    done: IdVec<Field, Field>,
    height: u64,
    left: List<'a, Ty>,
}

impl<'a> Fields<'a> {
    ghost { from Rattle.layout.specs.Internal.Memos use AreFieldsWithin };
    ghost { from Rattle.layout.specs.Internal.Opening use Adds, Extends };

    /// Gives the type of the first field whose layout takes work to find.
    #[inline]
    #[partial]
    fn fill(
        &mut self,
        environment: &Environment,
        depth: u64,
        memo: &Memo,
    ) -> Result<Option<Concrete>, Error>
        requires { AreFieldsWithin depth (self.old.done, self.old.height) }
        ensures { Extends memo.now depth environment.now self.old self.new result }
    {
        while let Some(written) = self.left.next() {
            let ty = environment.resolve(written)?;
            let Some(known) = memo.recall(ty, depth) else {
                return Ok(Some(ty));
            };
            self.add(ty, known?);
        }
        Ok(None)
    }

    #[inline]
    fn add(&mut self, ty: Concrete, measured: Measured)
        ensures { Adds self.old ty measured self.new }
    {
        self.done.push(Field {
            ty,
            layout: measured.layout(),
            offset: 0,
        });
        self.height = self.height.max(measured.height());
    }
}
