// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writing a type, finding a witness and shaping a closure all need each other.
//!
//! So each is a question, which waits on the heap while another is answered.

ghost {
  from Rattle.elaborate.specs.Internal.Asking use
    HasAnswer, HasQuestion, HasWaiting, Kind, Leads, asking, asks, evidence_in, gives, kind_of,
    takes, witness_in
};
ghost { from Rattle.elaborate.specs.Internal.Typing use Extends };

use crate::closures::captures::Captures;
use crate::closures::shapes::{self, Bounds, Numbering, Shape, Subject};
use crate::context::{Candidate, Context, Evidence, Wanted};
use crate::writer::dyn_calls;
use crate::writer::{self, Parts, Writing};
use base::{ItemId, Span};
use stack::{Machine, Step};
use std::sync::Arc;
use types::{Head, Ty};
use walk::{Preorder, Seen};

#[derive(Clone, Copy)]
pub(crate) enum Question {
    Erased(Span, Ty),
    Part(Writing, Ty),
    Witness(Wanted, Ty),
    CopyWitness(Ty),
    Candidate { wanted: Wanted, ty: Ty, witness: Ty },
    /// Of a trait, for a closure.
    Evidence(ItemId, u32),
    StructLifetimes(Subject),
    DroppedShape(Subject),
    CalledShape(Subject),
    Signature(Subject),
}

#[derive(Drop)]
pub(crate) enum Answer {
    Written(Ty),
    Witness(Option<Ty>),
    Evidence(Option<Vec<Ty>>),
    Count(u32),
    Shape(Shape),
}

/// What is left of a question that has asked another. It is kept small, since steps are copied.
#[derive(Drop)]
pub(crate) enum Waiting {
    Parts(Box<Parts>),
    LibraryDrop(Writing, Ty),
    CloneByCopying {
        writing: Writing,
        witness: Ty,
        array: Ty,
    },
    ClosureWitness {
        writing: Writing,
        trait_id: ItemId,
        subject: Head,
    },
    DynCall {
        writing: Writing,
        trait_id: ItemId,
        witness: Ty,
        /// The number that the outer shape resumes at.
        interrupted: u32,
    },
    StructRoot(Writing, Arc<Captures>),
    /// Or that of an `async` block's future, which has the same generics.
    ImplRoot(Writing, Arc<Captures>, Head),
    Representative(Wanted, Ty),
    Candidate(Box<Candidate>),
    Evidence(Box<Evidence>),
    StructLifetimes(Numbering),
    DroppedShape(Numbering),
    CalledShape(Subject),
    Signature(Numbering, Shape),
    /// With how many bounds have been numbered.
    Inherited(Subject, Bounds, usize),
}

pub(crate) type Next = Step<Question, Waiting, Answer>;

impl Answer {
    pub fn written(self) -> Ty
        requires { kind_of self ≡ Kind.written }
    {
        match self {
            Answer::Written(ty) => ty,
            _ => unreachable!(),
        }
    }

    pub fn witness(self) -> Option<Ty>
        requires { kind_of self ≡ Kind.witness }
        ensures { result ≡ witness_in self }
    {
        match self {
            Answer::Witness(witness) => witness,
            _ => unreachable!(),
        }
    }

    pub fn evidence(self) -> Option<Vec<Ty>>
        requires { kind_of self ≡ Kind.evidence }
        ensures { result ≡ evidence_in self }
    {
        match self {
            Answer::Evidence(evidence) => evidence,
            _ => unreachable!(),
        }
    }

    pub fn count(self) -> u32
        requires { kind_of self ≡ Kind.count }
    {
        match self {
            Answer::Count(count) => count,
            _ => unreachable!(),
        }
    }

    pub fn shape(self) -> Shape
        requires { kind_of self ≡ Kind.shape }
    {
        match self {
            Answer::Shape(shape) => shape,
            _ => unreachable!(),
        }
    }
}

impl Context<'_> {
    pub fn ask(&mut self, question: Question) -> Answer
        requires known { HasQuestion self.old.types question }
        ensures typed { Extends self.old.types self.new.types × HasAnswer self.new.types result }
        ensures kind { kind_of result ≡ asks question }
    {
        stack::run(self, question)
    }
}

impl Machine<Question> for Context<'_> {
    type Frame = Waiting;

    type Value = Answer;

    ghost contract = { asking (λ it. it.types) };

    #[inline(always)]
    fn start(&mut self, task: Question) -> Next {
        self.start_answering(task)
    }

    #[inline(always)]
    fn resume(&mut self, frame: Waiting, value: Answer) -> Next {
        self.resume_answering(frame, value)
    }
}

impl Context<'_> {
    #[inline(always)]
    fn start_answering(&mut self, task: Question) -> Next
        requires known { HasQuestion self.old.types task }
        ensures typed {
            Extends self.old.types self.new.types × Leads self.new.types (asks task) result
        }
    {
        match task {
            Question::Erased(span, ty) => self.erase(span, ty),
            Question::Part(writing, ty) => self.write_part(writing, ty),
            Question::Witness(wanted, ty) => self.seek_witness(wanted, ty),
            Question::CopyWitness(ty) => self.seek_copy_witness(ty),
            Question::Candidate {
                wanted,
                ty,
                witness,
            } => {
                self.check_closures(Candidate {
                    wanted,
                    ty,
                    witness,
                    unchecked: Preorder::new(witness),
                    seen: Seen::new(),
                })
            }
            Question::Evidence(trait_id, closure) => self.seek_evidence(trait_id, closure),
            Question::StructLifetimes(it) => shapes::count_lifetimes(self, it),
            Question::DroppedShape(it) => shapes::dropped_shape(self, it),
            Question::CalledShape(it) => shapes::called_shape(self, it),
            Question::Signature(it) => shapes::numbered_signature(self, it),
        }
    }

    #[inline(always)]
    fn resume_answering(&mut self, frame: Waiting, value: Answer) -> Next
        requires known { HasWaiting self.old.types frame × HasAnswer self.old.types value }
        requires kind { kind_of value ≡ takes frame }
        ensures typed {
            Extends self.old.types self.new.types × Leads self.new.types (gives frame) result
        }
    {
        match frame {
            Waiting::Parts(parts) => self.add_part(parts, value.written()),
            Waiting::LibraryDrop(writing, witness) => {
                writer::with_library_drop(self, writing, witness, value.witness())
            }
            Waiting::CloneByCopying {
                writing,
                witness,
                array,
            } => { writer::clone_by_copying(self, writing, witness, array, value.witness()) }
            Waiting::ClosureWitness {
                writing,
                trait_id,
                subject,
            } => { writer::closure_witness(self, writing, trait_id, subject, value.evidence()) }
            Waiting::DynCall {
                writing,
                trait_id,
                witness,
                interrupted,
            } => {
                let count = self.memory.writer.number_from(interrupted);
                dyn_calls::write_impl(self, writing, trait_id, witness, value.written(), count)
            }
            Waiting::StructRoot(writing, it) => {
                let root = shapes::struct_root(self, &it, value.count());
                self.write_root(writing, root)
            }
            Waiting::ImplRoot(writing, it, head) => {
                let root = shapes::impl_root(self, &it, head, value.shape());
                self.write_root(writing, root)
            }
            Waiting::Representative(wanted, ty) => {
                let example = self.example(value.written(), ty);
                self.find_witness(wanted, example)
            }
            Waiting::Candidate(it) => match value.evidence() {
                Some(_) => self.check_closures(Box::into_inner(it)),
                None => Step::Done(Answer::Witness(self.remember_witness(it.wanted, it.ty, None))),
            },
            Waiting::Evidence(it) => match value.witness() {
                Some(witness) => self.add_evidence(it, witness),
                None => self.lack_evidence(it),
            },
            Waiting::StructLifetimes(it) => shapes::remember_lifetimes(self, it),
            Waiting::DroppedShape(it) => shapes::remember_dropped(self, it, value.written()),
            Waiting::CalledShape(it) => shapes::number_call(self, it, value.shape()),
            Waiting::Signature(it, dropped) => {
                shapes::remember_called(self, it, dropped, value.written())
            }
            Waiting::Inherited(it, bounds, done) => shapes::number_inherited(
                self, it, bounds, done,
            ),
        }
    }
}
