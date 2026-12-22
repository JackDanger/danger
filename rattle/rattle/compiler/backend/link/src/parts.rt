// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks each object's references, and writes its part of each section.
//!
//! A thread does both for a few items at a time, while what they refer to is in its cache.

ghost { from Rattle.link.specs.Internal.Layout use IsLayoutOf, IsSettled, Owns };
ghost { from Rattle.link.specs.Internal.Measure use definitions_in };
ghost { from Rattle.link.specs.Internal.Parts use AreParts, Joins, Writes };
ghost { from Rattle.link.specs.Internal.References use Declares, HasReferences, KnowsTargets };
ghost { from Rattle.link.specs.Link use definitions_of };
ghost { from RattleLemmas.Lists use flat_map };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfOk, IsOk };

use crate::layout::{Layout, Owner, Placed};
use crate::recent::Recent;
use crate::references::Declared;
use crate::section::Section;
use crate::{Error, contents};
use object::{Object, Run};
use pool::Pool;

/// The bytes of the sections that are in the file.
#[derive(Drop)]
pub struct Parts {
    pub(crate) pointers: Vec<Run>,
    pub(crate) rodata: Vec<Run>,
    pub(crate) text: Vec<Run>,
    pub(crate) variables: Vec<Run>,
}

impl Parts {
    /// Reports the first error in the order of the objects, whichever thread finds one first.
    #[partial]
    pub fn new(objects: &[Object], layout: &Layout<'_>, pool: &Pool) -> Result<Self, Error>
        requires { IsLayoutOf layout.now (definitions_of objects.now) }
        ensures ok { IsOk result ↔ All (HasReferences layout.now) objects.now }
        ensures parts { IfOk result (AreParts layout.now (definitions_of objects.now)) }
    {
        Parts::of_owners(layout.owners(objects).as_slice(), layout, pool)
    }

    #[partial]
    fn of_owners(owners: &[Owner<'_>], layout: &Layout<'_>, pool: &Pool) -> Result<Self, Error>
        requires { All (Owns layout.now) owners.now }
        ensures ok { IsOk result ↔ All (λ it. HasReferences layout.now it.object.now) owners.now }
        ensures parts {
            IfOk result
              (AreParts layout.now (flat_map (λ it. it.object.now.definitions) owners.now))
        }
    {
        Parts::joined(pool.map(
            owners,
            |owner: &Owner<'_>| -> Result<Parts, Error>
                requires { Owns layout.now owner.now }
                ensures {
                    Writes layout.now
                      (HasReferences layout.now owner.now.object.now)
                      owner.now.object.now.definitions result
                }
            { Parts::of_object(*owner, layout, pool) },
        ))
    }

    #[partial]
    fn of_object(owner: Owner<'_>, layout: &Layout<'_>, pool: &Pool) -> Result<Self, Error>
        requires { Owns layout.now owner }
        ensures {
            Writes layout.now
              (HasReferences layout.now owner.object.now)
              owner.object.now.definitions result
        }
    {
        let declared = &Declared::new(owner, layout)?;
        Parts::joined(pool.map(
            contents::pieces(owner.items).as_slice(),
            |piece: &&[Placed<'_>]| -> Result<Parts, Error>
                requires declares { Declares layout.now declared.now }
                requires settled { All (IsSettled layout.now) piece.now.now }
                ensures {
                    Writes layout.now
                      (KnowsTargets layout.now declared.now.owner.object.now
                        piece.now.now)
                      (definitions_in piece.now.now)
                      result
                }
            { Parts::of_piece(piece, declared, layout) },
        ))
    }

    fn of_piece(
        piece: &[Placed<'_>],
        declared: &Declared<'_>,
        layout: &Layout<'_>,
    ) -> Result<Self, Error>
        requires declares { Declares layout.now declared.now }
        requires settled { All (IsSettled layout.now) piece.now }
        ensures {
            Writes layout.now
              (KnowsTargets layout.now declared.now.owner.object.now piece.now)
              (definitions_in piece.now)
              result
        }
    {
        let mut recent = Recent::new();
        declared.check(piece, layout, &mut recent)?;
        Ok(Parts {
            pointers: contents::of_piece(Section::Pointers, piece, layout, &recent),
            rodata: contents::of_piece(Section::Rodata, piece, layout, &recent),
            text: contents::of_piece(Section::Text, piece, layout, &recent),
            variables: contents::of_piece(Section::Data, piece, layout, &recent),
        })
    }

    fn joined(results: Vec<Result<Self, Error>>) -> Result<Self, Error>
        ensures ok { IsOk result ↔ All IsOk results }
        ensures parts { IfOk result (Joins results) }
    {
        let mut all = Parts {
            pointers: Vec::new(),
            rodata: Vec::new(),
            text: Vec::new(),
            variables: Vec::new(),
        };
        for result in results {
            let mut more = result?;
            all.pointers.append(&mut more.pointers);
            all.rodata.append(&mut more.rodata);
            all.text.append(&mut more.text);
            all.variables.append(&mut more.variables);
        }
        Ok(all)
    }
}
