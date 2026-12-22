// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The origins that the caller chooses, other than lifetimes.

ghost { from Rattle.borrowck.specs.Ids.Tables use Grows, HasEvidence, HasOrigin, IsGiven };

use crate::Subject;
use crate::ids::{EvidenceId, OriginId};
use crate::origins::Holder;
use crate::regions::Relations;
use crate::signature::lifetime_of;

#[derive(Clone, Copy)]
pub struct Given {
    pub origin: OriginId,
    pub subject: Subject,
    /// For a part of a witness: the witness's origin, the part's index, and what the witness shows.
    pub part_of: Option<(OriginId, u32, EvidenceId)>,
    pub parts: Parts,
}

/// For a witness, what is still missing before the promises of its parts can be read.
#[derive(Clone, Copy)]
pub enum Parts {
    Unnamed,
    /// The body has named one, and the witness's own promises haven't been read.
    Named,
    /// Its own promises were read from this evidence, and the body has named no part.
    Waiting(EvidenceId),
    Queued,
}

impl Given {
    #[inline]
    pub fn new(origin: OriginId, subject: Subject) -> Self
        ensures {
            (tables : _) → HasOrigin tables origin → IsGiven tables result
        }
    {
        Given {
            origin,
            subject,
            part_of: None,
            parts: Parts::Unnamed,
        }
    }
}

impl Relations {
    pub fn subject(&self, origin: OriginId) -> Subject {
        match self.tables.find_given(origin) {
            Some(given) => given.subject,
            None => Subject::Lifetime(lifetime_of(origin)),
        }
    }

    /// Whether the origin is a part of the witness, at any depth.
    pub fn is_part_of(&self, mut origin: OriginId, witness: OriginId) -> bool {
        while let Some(
            Given {
                part_of: Some((whole, _, _)),
                ..
            },
        ) = self.tables.find_given(origin)
        {
            if whole == witness {
                return true;
            }
            origin = whole;
        }
        false
    }
}

/// A new origin of the caller's, which an error calls what it calls `other`.
pub fn add_given_like(relations: &mut Relations, other: OriginId) -> OriginId
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { HasOrigin relations.new.tables result }
{
    let (origin, subject) = (
        relations.tables.add_origin(Holder::Caller),
        relations.subject(other),
    );
    relations.tables.push_given(Given::new(origin, subject));
    origin
}

/// The origin of a part of one of the function's own witnesses.
pub fn opaque_part(
    relations: &mut Relations,
    witness: OriginId,
    index: u32,
    evidence: EvidenceId,
) -> OriginId
    requires { HasEvidence relations.old.tables evidence }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { HasOrigin relations.new.tables result }
{
    if !relations.is_reading_promises {
        relations.tables.name_part_of(witness);
    }
    match relations.tables.find_part(witness, index) {
        Some(known) => known,
        None => add_part(relations, witness, index, evidence),
    }
}

fn add_part(
    relations: &mut Relations,
    witness: OriginId,
    index: u32,
    evidence: EvidenceId,
) -> OriginId
    requires { HasEvidence relations.old.tables evidence }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { HasOrigin relations.new.tables result }
{
    let subject = match relations.subject(witness) {
        Subject::Type(parameter) => Subject::AssociatedType(parameter),
        other => other,
    };
    let origin = relations.tables.add_origin(Holder::Caller);
    relations.tables.push_given(Given {
        part_of: Some((witness, index, evidence)),
        ..Given::new(origin, subject)
    });
    relations.tables.note_part(witness, index, origin);
    origin
}
