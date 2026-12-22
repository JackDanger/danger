// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lowers a coroutine to a frame, and the functions that create, poll, finish and drop it.

ghost { from Rattle.lower.specs.Lowers use method_id };
ghost { from RattleLemmas.Text use codes };

use crate::checked::{after, before};
use crate::emitter::{
    Emitter, NOTHING, STATE, U32, Work, add_local_types, create_body, drop_body, poll_body,
    resuming, use_frame,
};
use crate::erasure::Erasure;
use crate::{Context, Error, Lowered};
use base::ItemId;
use body::{Coroutine, Ranged, RangedCoroutine};
use mir::{
    BodyBuf, Declaration, Entry, Function, List, Statement, Term, Ty, TypeDefinition, VariantBuf,
};
use types::Head;

/// In `poll` and `drop`, the pointers to the frame and the context come first.
const FIRST_VARIABLE: u32 = 2;

// These are the methods of the impls that name resolution makes for the future.

fn poll_id(creator: ItemId) -> ItemId
    ensures { result ≡ method_id creator (codes "impl-Future") (codes "poll") }
{
    creator.child("future").child("impl-Future").child("poll")
}

fn finish_id(creator: ItemId) -> ItemId
    ensures { result ≡ method_id creator (codes "impl-Future") (codes "finish") }
{
    creator.child("future").child("impl-Future").child("finish")
}

fn drop_id(creator: ItemId) -> ItemId
    ensures { result ≡ method_id creator (codes "impl-Drop") (codes "drop") }
{
    creator.child("future").child("impl-Drop").child("drop")
}

impl<'a> Context<'a> {
    ghost { from Rattle.body.specs.Ranges use HasFrame, HasPoint };
    ghost { from Rattle.lower.specs.Internal.Ready use AdmitsCoroutine };
    ghost { from Rattle.lower.specs.Known use known_of };
    ghost { from Rattle.lower.specs.Lowers use LowersCoroutine, OnlyGrows, RefusesCoroutine };
    ghost { from RattleLemmas.Results use IfErr, OnOk };

    pub(crate) fn coroutine_in(
        &self,
        creator: ItemId,
        ranged: RangedCoroutine<'_>,
        out: &mut Lowered,
    ) -> Result<(), Error>
        requires admitted { AdmitsCoroutine self.now ranged.coroutine.now }
        ensures lowers {
            OnOk result (
              LowersCoroutine
                (known_of self.now.items.now self.now.local.now)
                creator ranged.coroutine.now out.old out.new)
        }
        ensures grows { OnlyGrows out.old out.new }
        ensures refuses {
            IfErr result (
              RefusesCoroutine
                (known_of self.now.items.now self.now.local.now)
                ranged.coroutine.now)
        }
    {
        self.state_machine(creator, ranged.function(), ranged.coroutine(), out)
    }

    pub(crate) fn statement_in_poll(
        &self,
        function: Ranged<'_>,
        coroutine: &Coroutine,
        point: body::Point,
    ) -> Result<BodyBuf, Error>
        requires same { function.function.now ≡ coroutine.now.function }
        requires in_range { HasFrame coroutine.now }
        requires admitted { AdmitsCoroutine self.now coroutine.now }
        requires point { HasPoint function.function.now point }
    {
        let erasure = Erasure::of_coroutine_in(self, coroutine)?;
        let mut emitter = Emitter::new(self, function, &erasure, FIRST_VARIABLE, Work::new());
        use_frame(&mut emitter, coroutine);
        emitter.one_statement(point)
    }

    fn state_machine(
        &self,
        creator: ItemId,
        function: Ranged<'_>,
        coroutine: &Coroutine,
        out: &mut Lowered,
    ) -> Result<(), Error>
        requires same { function.function.now ≡ coroutine.now.function }
        requires in_range { HasFrame coroutine.now }
        requires admitted { AdmitsCoroutine self.now coroutine.now }
        ensures lowers {
            OnOk result (
              LowersCoroutine
                (known_of self.now.items.now self.now.local.now)
                creator coroutine.now out.old out.new)
        }
        ensures grows { OnlyGrows out.old out.new }
        ensures refuses {
            IfErr result
              (RefusesCoroutine (known_of self.now.items.now self.now.local.now) coroutine.now)
        }
    {
        let erasure = Erasure::of_coroutine_in(self, coroutine)?;
        let mut emitter = Emitter::new(self, function, &erasure, FIRST_VARIABLE, Work::new());
        let contents = use_frame(&mut emitter, coroutine);

        // The context is a parameter of `poll`, and an unused variable of `drop`.
        let poll = erasure.ty(coroutine.poll());
        let mut locals = vec![Ty::NonNull, Ty::NonNull];
        add_local_types(function, &erasure, &mut locals);
        locals.push(poll);

        let body = poll_body(&mut emitter)?;
        emitter.report_callees(poll_id(creator), out);
        out.define(
            poll_id(creator),
            &Function {
                generics: erasure.generics(),
                parameters: List::new(before(&locals, 2)),
                result: poll,
                variables: List::new(after(&locals, 2)),
                entry: resuming(
                    function,
                    coroutine,
                    erasure.ty(coroutine.frame()),
                    FIRST_VARIABLE,
                    &STATE,
                ),
                body: body.as_body(),
            },
        );

        let mut body = BodyBuf::new();
        body.push(&Statement::Return(NOTHING));
        out.define(
            finish_id(creator),
            &Function {
                generics: erasure.generics(),
                parameters: List::new(before(&locals, 1)),
                result: Ty::Unit,
                variables: List::empty(),
                entry: Entry::Start,
                body: body.as_body(),
            },
        );

        // As in the spec, even a linear coroutine's canceling has to lower.
        let body = drop_body(&mut emitter)?;
        if coroutine.is_linear() {
            emitter.forget_callees();
        } else {
            emitter.report_callees(drop_id(creator), out);
            out.define(
                drop_id(creator),
                &Function {
                    generics: erasure.generics(),
                    parameters: List::new(before(&locals, 1)),
                    result: Ty::Unit,
                    variables: List::new(after(&locals, 1)),
                    entry: Entry::Start,
                    body: body.as_body(),
                },
            );
        }

        // Each field's type is one more term.
        let count = function.parameter_count() as usize;
        let mut extended = Erasure::of_coroutine_in(self, coroutine)?;
        let mut fields = vec![U32];
        for index in 0..contents.len() {
            fields.push(extended.push(&if index < count {
                Term::Type(contents[index])
            } else {
                Term::MaybeUninit(contents[index])
            }));
        }

        let Head::Named(frame_id) = function.table().head_at(coroutine.frame()) else {
            unreachable!()
        };
        let mut variants = VariantBuf::new();
        variants.push(&List::new(&fields));
        out.declare(
            frame_id,
            &Declaration::Type(TypeDefinition {
                generics: extended.generics(),
                variants: variants.as_list(),
                repr: mir::Repr::default(),
                hides_niche: true,
            }),
        );

        let frame = erasure.ty(coroutine.frame());
        let variables = [frame];
        let body = create_body(&emitter, after(&fields, 1));
        out.define(
            creator,
            &Function {
                generics: extended.generics(),
                parameters: List::new(before(after(&locals, 2), count)),
                result: frame,
                variables: List::new(&variables),
                entry: Entry::Start,
                body: body.as_body(),
            },
        );
        Ok(())
    }
}
