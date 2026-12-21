// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A crate's MIR, with all that the optimizer and a backend need to know of it.

ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };
ghost { from Rattle.mir_library.specs.Crate use Crate };
ghost { from Rattle.mir_library.specs.Formats.Bodies use format as format_of_Bodies };
ghost { from Rattle.mir_library.specs.Formats.BodiesDeclared use format as format_of_Declared };
ghost { from Rattle.mir_library.specs.Formats.BodiesDefined use format as format_of_Defined };
ghost { from Rattle.mir_library.specs.Formats.BodiesSource use format as format_of_Source };

use crate::summary::{Hint, Summary};
use base::{ItemId, Name};
use encoding::{DecodeError, Decoder, Encode, Encoder};
use mir::{Declaration, PackedDeclaration, PackedFunction};
use std::collections::{HashMap, HashSet};
use std::marker::Model;
use std::slice;

#[derive(Drop)]
pub struct Bodies {
    functions: Vec<Defined>,
    declarations: Vec<Declared>,
    roots: Vec<ItemId>,
    foreign: Vec<Name>,
    linked: Vec<Defined>,
}

impl Model for Bodies {
    ghost Value = { Crate };

    ghost Bodies = {
        λ functions declarations roots foreign linked. record {
          functions = functions;
          declarations = declarations;
          roots = roots;
          foreign = foreign;
          linked = linked;
        }
    };
}

#[derive(Clone, Drop)]
pub struct Defined {
    pub id: ItemId,
    pub name: Name,
    /// The function with no body. One that no other item can name, such as a closure's, has none.
    pub header: Option<PackedFunction>,
    /// `None` if only the function's own crate may look into it.
    pub source: Option<Source>,
}

#[derive(Clone, Drop)]
pub struct Declared {
    pub id: ItemId,
    pub name: Name,
    pub declaration: PackedDeclaration,
}

impl Encode for Declared {
    ghost format = { format_of_Declared };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        self.id.encode(out);
        self.name.encode(out);
        self.declaration.encode(out);
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        let id = ItemId::decode(input)?;
        let name = Name::decode(input)?;
        let declaration = PackedDeclaration::decode(input)?;
        Ok(Declared {
            id,
            name,
            declaration,
        })
    }
}

/// Which bodies can be looked into. Each of these includes the one before.
#[derive(Clone, Copy)]
pub enum Visible {
    Generic,
    All,
}

/// A function with its body.
#[derive(Clone, Drop)]
pub struct Source {
    pub function: PackedFunction,
    pub summary: Summary,
}

impl Source {
    pub fn new(function: PackedFunction, hint: Hint) -> Self
        ensures { result.function ≡ function }
    {
        let summary = Summary::of(&function.get(), hint);
        Source { function, summary }
    }
}

impl Encode for Source {
    ghost format = { format_of_Source };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        self.function.encode(out);
        self.summary.encode(out);
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        let function = PackedFunction::decode(input)?;
        let summary = Summary::decode(input)?;
        Ok(Source { function, summary })
    }
}

impl Bodies {
    #[total]
    pub fn new(functions: Vec<Defined>, declarations: Vec<Declared>, roots: Vec<ItemId>) -> Self
        ensures {
            result ≡ record {
              functions = functions;
              declarations = declarations;
              roots = roots;
              foreign = [];
              linked = [];
            }
        }
    {
        Bodies::with_foreign(functions, declarations, roots, Vec::new())
    }

    #[total]
    pub fn with_foreign(
        functions: Vec<Defined>,
        declarations: Vec<Declared>,
        roots: Vec<ItemId>,
        foreign: Vec<Name>,
    ) -> Self
        ensures {
            result ≡ record {
              functions = functions;
              declarations = declarations;
              roots = roots;
              foreign = foreign;
              linked = [];
            }
        }
    {
        Bodies {
            functions,
            declarations,
            roots,
            foreign,
            linked: Vec::new(),
        }
    }

    #[total]
    pub fn with_linked(mut self, linked: Vec<Defined>) -> Self
        ensures { result ≡ record self { linked = linked } }
    {
        self.linked = linked;
        self
    }

    #[total]
    pub fn functions(&self) -> &[Defined]
        ensures { result.now ≡ self.now.functions }
    {
        &self.functions
    }

    #[total]
    pub fn declarations(&self) -> &[Declared]
        ensures { result.now ≡ self.now.declarations }
    {
        &self.declarations
    }

    /// The items that a dependent can name.
    #[total]
    pub fn roots(&self) -> &[ItemId]
        ensures { result.now ≡ self.now.roots }
    {
        &self.roots
    }

    /// The foreign functions that the crate declares. They have ids, but no MIR.
    #[total]
    pub fn foreign(&self) -> &[Name]
        ensures { result.now ≡ self.now.foreign }
    {
        &self.foreign
    }

    /// The headers of the functions that the crate declares and a later one defines.
    #[total]
    pub fn linked(&self) -> &[Defined]
        ensures { result.now ≡ self.now.linked }
    {
        &self.linked
    }

    pub fn into_items(self) -> (Vec<Defined>, Vec<Declared>) {
        let Bodies {
            functions,
            declarations,
            ..
        } = self;
        (functions, declarations)
    }

    /// Whatever the roots reach through the visible bodies. Editing any other body doesn't change it.
    pub fn export(&self, visible: Visible) -> Bodies {
        let reached = self.reached(self.roots.clone(), visible);
        let (mut functions, mut declarations) = (Vec::new(), Vec::new());

        'functions: for function in &self.functions {
            if reached.contains(&function.id) {
                functions.push(function.export(visible));
            }
        }
        'declarations: for declared in &self.declarations {
            if reached.contains(&declared.id) {
                declarations.push(declared.clone());
            }
        }

        // A dependent needs few of them, and those of a module lie together by name.
        functions.sort_unstable_by(|a, b| (a.name.as_str(), a.id).cmp(&(b.name.as_str(), b.id)));
        declarations.sort_unstable_by(|a, b| (a.name.as_str(), a.id).cmp(&(b.name.as_str(), b.id)));
        Bodies::with_foreign(functions, declarations, Vec::new(), self.foreign.clone()).with_linked(
            self.linked.clone(),
        )
    }

    /// One crate, with just what the roots and the statics reach in these. A static takes up addresses,
    /// so dropping one could change what a program does. The error names an item whose id is taken.
    pub fn program(crates: Vec<Bodies>, mut roots: Vec<ItemId>) -> Result<Bodies, Name> {
        let (mut functions, mut declarations) = (Vec::new(), Vec::new());
        let (mut foreign, mut linked) = (Vec::new(), Vec::new());
        'crates: for bodies in crates {
            foreign.append(&mut bodies.foreign().to_vec());
            linked.append(&mut bodies.linked().to_vec());
            let (mut own_functions, mut own_declarations) = bodies.into_items();
            functions.append(&mut own_functions);
            declarations.append(&mut own_declarations);
        }

        let mut ids = HashSet::new();
        'functions: for function in &functions {
            if !ids.insert(function.id) {
                return Err(function.name.clone());
            }
        }
        ids.clear();
        'declarations: for declared in &declarations {
            if !ids.insert(declared.id) {
                return Err(declared.name.clone());
            }
            if let Declaration::Static(_) = declared.declaration.get() {
                roots.push(declared.id);
            }
        }

        let all = Bodies::new(functions, declarations, Vec::new());
        let reached = all.reached(roots.clone(), Visible::All);
        let (mut functions, mut declarations) = all.into_items();
        functions.retain(|it| reached.contains(&it.id));
        declarations.retain(|it| reached.contains(&it.id));
        linked.retain(|it| reached.contains(&it.id));
        Ok(Bodies::with_foreign(functions, declarations, roots, foreign).with_linked(linked))
    }

    /// A function that `main` or a static reaches, which one crate declares and none defines.
    pub fn undefined(crates: &[Bodies], main: ItemId) -> Option<&Name> {
        let (mut roots, mut defined, mut summarized) = (vec![main], HashSet::new(), Vec::new());
        'crates: for bodies in crates {
            summarized.push(bodies.summarized());
            'functions: for function in &bodies.functions {
                defined.insert(function.id);
            }
            'declarations: for declared in &bodies.declarations {
                if let Declaration::Static(_) = declared.declaration.get() {
                    roots.push(declared.id);
                }
            }
        }

        let reached = reached_in(&summarized, roots, Visible::All);
        'declaring: for bodies in crates {
            'linked: for function in &bodies.linked {
                if reached.contains(&function.id) && !defined.contains(&function.id) {
                    return Some(&function.name);
                }
            }
        }
        None
    }

    /// With whole summaries, which those from [`crate::Naming`] aren't.
    fn summarized(&self) -> Bodies {
        let mut functions = self.functions.clone();
        for function in &mut functions {
            if let Some(source) = &mut function.source {
                source.summary = Summary::of(&source.function.get(), source.summary.hint);
            }
        }
        Bodies::new(functions, self.declarations.clone(), Vec::new())
    }

    /// The items that these lead to within the crate.
    pub fn reached(&self, pending: Vec<ItemId>, visible: Visible) -> HashSet<ItemId> {
        reached_in(slice::from_ref(self), pending, visible)
    }
}

fn reached_in(crates: &[Bodies], mut pending: Vec<ItemId>, visible: Visible) -> HashSet<ItemId> {
    let (mut functions, mut declarations) = (HashMap::new(), HashMap::new());
    'crates: for bodies in crates {
        'functions: for function in &bodies.functions {
            functions.insert(function.id, function);
        }
        'declarations: for declared in &bodies.declarations {
            declarations.insert(declared.id, declared);
        }
    }

    let mut reached = HashSet::new();
    'search: while let Some(id) = pending.pop() {
        if !reached.insert(id) {
            continue;
        }
        if let Some(function) = functions.get(&id) {
            function.add_mentioned(visible, &mut pending);
        }
        if let Some(declared) = declarations.get(&id) {
            declared.add_reachable(&mut pending);
        }
    }
    reached
}

impl Encode for Bodies {
    ghost format = { format_of_Bodies };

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
        Ok(Bodies::with_foreign(functions, declarations, roots, foreign).with_linked(linked))
    }
}

impl Defined {
    /// Its parameters and result. It may have a body too.
    pub fn signature(&self) -> Option<&PackedFunction> {
        match &self.header {
            Some(header) => Some(header),
            None => Some(&self.source.as_ref()?.function),
        }
    }

    /// A copy, without the body unless that is visible.
    pub fn export(&self, visible: Visible) -> Defined {
        let source = self.visible_source(visible).map(|source| source.clone());
        Defined {
            id: self.id,
            name: self.name.clone(),
            header: self.header.clone(),
            source,
        }
    }
}

impl Encode for Defined {
    ghost format = { format_of_Defined };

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
        let name = Name::decode(input)?;
        let header = <Option<PackedFunction>>::decode(input)?;
        let source = <Option<Source>>::decode(input)?;
        Ok(Defined {
            id,
            name,
            header,
            source,
        })
    }
}
