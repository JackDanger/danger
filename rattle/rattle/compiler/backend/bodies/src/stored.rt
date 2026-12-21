// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Bodies` as a file holds them. A build reads little of a dependency's, so it loads only that.

ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };
ghost { from Rattle.mir.specs.Stored use function_in };
ghost {
  from Rattle.mir_library.specs.Formats.StoredStoredBodies use format as format_of_StoredBodies
};
ghost {
  from Rattle.mir_library.specs.Formats.StoredStoredDeclared use format as format_of_StoredDeclared
};
ghost {
  from Rattle.mir_library.specs.Formats.StoredStoredDefined use format as format_of_StoredDefined
};
ghost {
  from Rattle.mir_library.specs.Formats.StoredStoredSource use format as format_of_StoredSource
};
ghost {
  from Rattle.mir_library.specs.Stored use StoredCrate, declared_in, defined_in, part_in, source_in
};
ghost { from RattleLemmas.Results use result_ok };

use crate::bodies::{Declared, Defined, Source};
use crate::summary::{Hint, Summary};
use base::{ItemId, Name};
use encoding::{DecodeError, Decoder, Encode, Encoder, SharedText};
use mir::{Damaged, PackedFunction, StoredDeclaration, StoredFunction};
use std::marker::Model;

#[derive(Drop)]
pub struct StoredBodies {
    functions: Vec<StoredDefined>,
    declarations: Vec<StoredDeclared>,
    roots: Vec<ItemId>,
    foreign: Vec<Name>,
    linked: Vec<Defined>,
}

impl Model for StoredBodies {
    ghost Value = { StoredCrate };

    ghost StoredBodies = {
        λ functions declarations roots foreign linked. record {
          functions = functions;
          declarations = declarations;
          roots = roots;
          foreign = foreign;
          linked = linked;
        }
    };
}

#[derive(Drop)]
pub(crate) struct StoredDefined {
    pub(crate) id: ItemId,
    pub(crate) name: SharedText,
    pub(crate) header: Option<StoredFunction>,
    pub(crate) source: Option<StoredSource>,
}

#[derive(Drop)]
pub(crate) struct StoredSource {
    pub(crate) function: StoredFunction,
    pub(crate) hint: Hint,
    pub(crate) size: Option<u32>,
    pub(crate) loop_depth: u32,
    pub(crate) references: StoredFunction,
}

#[derive(Drop)]
pub(crate) struct StoredDeclared {
    pub(crate) id: ItemId,
    pub(crate) name: SharedText,
    pub(crate) declaration: StoredDeclaration,
}

impl StoredBodies {
    #[total]
    pub(crate) fn new(
        functions: Vec<StoredDefined>,
        declarations: Vec<StoredDeclared>,
        roots: Vec<ItemId>,
        foreign: Vec<Name>,
        linked: Vec<Defined>,
    ) -> Self
        ensures {
            result ≡ record {
              functions = functions;
              declarations = declarations;
              roots = roots;
              foreign = foreign;
              linked = linked;
            }
        }
    {
        StoredBodies {
            functions,
            declarations,
            roots,
            foreign,
            linked,
        }
    }

    #[total]
    pub(crate) fn functions(&self) -> &[StoredDefined]
        ensures { result.now ≡ self.now.functions }
    {
        &self.functions
    }

    #[total]
    pub(crate) fn declarations(&self) -> &[StoredDeclared]
        ensures { result.now ≡ self.now.declarations }
    {
        &self.declarations
    }

    #[total]
    pub(crate) fn roots(&self) -> &[ItemId]
        ensures { result.now ≡ self.now.roots }
    {
        &self.roots
    }

    #[total]
    pub(crate) fn foreign(&self) -> &[Name]
        ensures { result.now ≡ self.now.foreign }
    {
        &self.foreign
    }

    #[total]
    pub(crate) fn linked(&self) -> &[Defined]
        ensures { result.now ≡ self.now.linked }
    {
        &self.linked
    }
}

impl Encode for StoredBodies {
    ghost format = { format_of_StoredBodies };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        out.write_list(self.functions());
        out.write_list(self.declarations());
        out.write_list(self.roots());
        out.write_list(self.foreign());
        out.write_list(self.linked());
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        let functions = input.read_list()?;
        let declarations = input.read_list()?;
        let roots = input.read_list()?;
        let foreign = input.read_list()?;
        let linked = input.read_list()?;
        Ok(StoredBodies::new(functions, declarations, roots, foreign, linked))
    }
}

impl StoredDefined {
    pub(crate) fn load(&self) -> Result<Defined, Damaged>
        ensures { result_ok result ≡ defined_in self.now }
    {
        let header = self.load_header()?;
        let source = self.load_source()?;
        Ok(Defined {
            id: self.id,
            name: Name::new(self.name.as_str()),
            header,
            source,
        })
    }

    fn load_header(&self) -> Result<Option<PackedFunction>, Damaged>
        ensures { result_ok result ≡ part_in function_in self.now.header }
    {
        match &self.header {
            Some(header) => Ok(Some(header.load()?)),
            None => Ok(None),
        }
    }

    fn load_source(&self) -> Result<Option<Source>, Damaged>
        ensures { result_ok result ≡ part_in source_in self.now.source }
    {
        match &self.source {
            Some(source) => Ok(Some(source.load()?)),
            None => Ok(None),
        }
    }
}

impl Encode for StoredDefined {
    ghost format = { format_of_StoredDefined };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        self.id.encode(out);
        self.name.encode(out);
        self.header.encode(out);
        self.source.encode(out);
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        let id = ItemId::decode(input)?;
        let name = SharedText::decode(input)?;
        let header = <Option<StoredFunction>>::decode(input)?;
        let source = <Option<StoredSource>>::decode(input)?;
        Ok(StoredDefined {
            id,
            name,
            header,
            source,
        })
    }
}

impl StoredSource {
    fn load(&self) -> Result<Source, Damaged>
        ensures { result_ok result ≡ source_in self.now }
    {
        let function = self.function.load()?;
        let references = self.references.load()?;
        Ok(Source {
            function,
            summary: Summary {
                hint: self.hint,
                size: self.size,
                loop_depth: self.loop_depth,
                references,
            },
        })
    }
}

impl Encode for StoredSource {
    ghost format = { format_of_StoredSource };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        self.function.encode(out);
        self.hint.encode(out);
        self.size.encode(out);
        self.loop_depth.encode(out);
        self.references.encode(out);
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        let function = StoredFunction::decode(input)?;
        let hint = Hint::decode(input)?;
        let size = <Option<u32>>::decode(input)?;
        let loop_depth = u32::decode(input)?;
        let references = StoredFunction::decode(input)?;
        Ok(StoredSource {
            function,
            hint,
            size,
            loop_depth,
            references,
        })
    }
}

impl StoredDeclared {
    pub(crate) fn load(&self) -> Result<Declared, Damaged>
        ensures { result_ok result ≡ declared_in self.now }
    {
        let declaration = self.declaration.load()?;
        Ok(Declared {
            id: self.id,
            name: Name::new(self.name.as_str()),
            declaration,
        })
    }
}

impl Encode for StoredDeclared {
    ghost format = { format_of_StoredDeclared };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        self.id.encode(out);
        self.name.encode(out);
        self.declaration.encode(out);
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        let id = ItemId::decode(input)?;
        let name = SharedText::decode(input)?;
        let declaration = StoredDeclaration::decode(input)?;
        Ok(StoredDeclared {
            id,
            name,
            declaration,
        })
    }
}
