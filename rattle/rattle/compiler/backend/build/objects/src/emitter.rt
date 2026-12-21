// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Turns what a session has written into definitions.

ghost { from Rattle.objects.specs.Positions use HaveBelow };
ghost { from Rattle.specializer.specs.Session use handed_by };
ghost { from RattleLemmas.Results use IfOk };

use crate::Scope;
use crate::claims::{Claim, Claims, Identity, Usage};
use crate::emitted::{Bare, Emitted};
use base::{ItemId, Name};
use codegen::define::{
    can_compile, can_define, define_compiled, define_declaration, define_function, define_private,
    laid_out_terms, own_term,
};
use codegen::{BuildError, Scratch};
use fallback::{Cause, Fallback, Loss};
use layout::{Item, Items, Layouts};
use limits::{CompilationConfig, PARAMETERS_OF_A_SAFE_THUNK};
use mir::{Function, Generics, PackedDeclaration, PackedFunction};
use object::{Code, Contents, Declaration, Definition, Symbol};
use parallel::Cut;
use specializer::{Instance, Library, Origins, Policy, Reason, Session, Written, causes};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;
use tables::Slots;
use x64_backend::{Compiled, Refusal, Signature, Signatures};

#[derive(Drop)]
pub struct Emitter<'a> {
    library: &'a Library<'a, 'a>,
    has_fuel: bool,
    scope: Scope,
    flat: flat::Backend,
    pub items: Noted<'a>,
    layouts: Layouts<'a>,
    signatures: HashMap<ItemId, Arc<Signature>>,
    scratch: Scratch,
    pub fallbacks: Vec<Fallback>,
}

/// What some MIR may need, and what it is known to.
#[derive(Clone, Copy)]
pub struct Needs {
    shared_code: bool,
    table: bool,
}

/// How far an item is once the flat backend has seen it.
#[derive(Drop)]
pub enum Draft<'a> {
    Declaration(&'a PackedDeclaration),
    Unspecialized(&'a PackedFunction),
    Private(Code),
    /// With its header and its number of parameters.
    Compiled(Code, PackedFunction, u32),
    Declined(PackedFunction, Needs),
}

/// The item that is being compiled.
#[derive(Drop)]
pub struct Subject {
    pub id: ItemId,
    pub declared: Declaration,
    /// An instance that is only called directly needs no thunk or descriptor.
    pub is_private: bool,
}

/// All of each function's definitions.
pub fn complete<'a>(
    library: &'a Library<'a, 'a>,
    scope: Scope,
    policy: Policy,
    pointees: &[(usize, Box<Bare>)],
    cut: Cut,
) -> Result<Vec<(usize, Vec<Definition>)>, BuildError>
    requires { cut.end ≤ length pointees.now }
    ensures { (count : ℕ) → HaveBelow count pointees.now → IfOk result (HaveBelow count) }
{
    let mut emitter = Emitter::new(library, scope, policy);
    let mut completed = Vec::with_capacity(cut.end() - cut.start());
    for index in cut.start()..cut.end() {
        let (position, bare) = &pointees[index];
        let code = bare.code.clone();
        let definitions = emitter.with_entries(bare.id, &bare.declared, &bare.header, code)?;
        completed.push((*position, definitions));
    }
    Ok(completed)
}

impl<'a> Emitter<'a> {
    pub fn new(library: &'a Library<'a, 'a>, scope: Scope, policy: Policy) -> Self {
        Emitter {
            library,
            has_fuel: policy.fuel > 0,
            scope,
            flat: flat::Backend::new(),
            items: Noted {
                library,
                ids: HashSet::new(),
            },
            layouts: Layouts::with_capacity(0),
            signatures: HashMap::new(),
            scratch: Scratch::new(),
            fallbacks: Vec::new(),
        }
    }

    fn declaration(
        &mut self,
        id: ItemId,
        declared: &Declaration,
        packed: &PackedDeclaration,
    ) -> Result<Emitted, BuildError> {
        let declaration = packed.get();
        let own = own_term(id);
        self.load(
            &laid_out_terms(&declaration, own.as_slice()),
            declared.name(),
        )?;
        if !can_define(&declaration, &self.layouts, &self.scratch) {
            return Err(BuildError::TypeTooLarge(declared.name().clone()));
        }

        let mut definitions = Vec::new();
        let (layouts, scratch) = (&self.layouts, &mut self.scratch);
        define_declaration(
            declared,
            id,
            &declaration,
            layouts,
            scratch,
            &mut definitions,
        )
        .map_err(|refusal| BuildError::refused(declared.name(), refusal))?;
        Ok(Emitted::new(id, definitions, false))
    }

    /// Says whether the instance is this thread's to compile.
    pub fn claim(
        &self,
        id: ItemId,
        usage: Usage,
        identity: Identity,
        claims: &Claims<'_>,
    ) -> Result<bool, BuildError> {
        let is_free = self.library.function(id).is_none() && self.library.declaration(id).is_none();
        match claims.instance(id, usage, identity) {
            Claim::Repeat => Ok(false),
            Claim::New if is_free => Ok(true),
            _ => Err(BuildError::SameId(id)),
        }
    }

    pub fn instance(
        &mut self,
        instance: Instance,
        is_declared: bool,
        is_kept: bool,
        session: &mut Session<'_>,
    ) -> Result<Emitted, BuildError>
        requires { handed_by session.old ≡ Some instance }
    {
        let name = name_of(session.origins().unwrap());
        let made = if is_kept {
            session.kept_instance()
        } else {
            session.write()
        };
        let mut written = match made {
            Ok(written) => written,
            Err(idle) => match idle.reason() {
                // Other code calls that copy already.
                Reason::Declined => return Err(BuildError::Refused(name, Refusal::LargeCode)),
                Reason::NoneWaits => unreachable!(),
            },
        };

        let declared = Declaration::new(Symbol::Function(instance.id), name, Vec::new());
        let subject = Subject {
            id: instance.id,
            declared,
            is_private: !is_declared,
        };
        let draft = self.draft(&subject, &mut written);
        let mut emitted = self.emit(&subject, draft)?;
        emitted.is_declared = is_declared;
        Ok(emitted)
    }

    pub fn declare_copy(
        &mut self,
        copy: ItemId,
        description: &PackedFunction,
    ) -> Result<Emitted, BuildError> {
        let declared = Declaration::new(
            Symbol::Function(copy),
            Name::new("_declare_copy"),
            Vec::new(),
        );
        let mut definitions = Vec::new();
        let id = codegen::define_copy(
            &declared,
            copy,
            &description.get(),
            &mut self.scratch,
            &mut definitions,
        )
        .map_err(|refusal| BuildError::refused(declared.name(), refusal))?;

        let mut emitted = Emitted::new(id, definitions, false);
        emitted.is_declared = true;
        Ok(emitted)
    }

    /// The flat backend reads most code as it is. The rest goes back to MIR first.
    pub fn draft(&mut self, subject: &Subject, written: &mut Written<'_, '_>) -> Draft<'a> {
        let Some(code) = self.flat.compile_code(written) else {
            let function = written.pack();
            let needs = Needs {
                shared_code: written.calls_shared(),
                table: self.flat.needs_table(),
            };
            return Draft::Declined(function, needs);
        };
        if subject.is_private {
            return Draft::Private(code);
        }
        // A thunk needs only the function's header.
        Draft::Compiled(code, written.header(), written.code().parameter_count)
    }

    pub fn emit(&mut self, subject: &Subject, draft: Draft<'a>) -> Result<Emitted, BuildError> {
        match draft {
            Draft::Declaration(it) => self.declaration(subject.id, &subject.declared, it),
            Draft::Unspecialized(original) => self.unspecialized(subject, original),
            Draft::Private(code) => {
                let own = Definition::new(subject.declared.clone(), Contents::Code(code));
                Ok(Emitted::new(subject.id, vec![own], true))
            }
            Draft::Compiled(code, header, parameters) => {
                self.emit_code(subject, code, header, parameters)
            }
            Draft::Declined(function, needs) => {
                if needs.shared_code {
                    self.note_shared(subject, &function.get());
                }
                self.function(subject, &function, needs)
            }
        }
    }

    /// Another thread emits this code. Reading it in the same way queues the same instances.
    pub fn name_callees(&mut self, written: &mut Written<'_, '_>) {
        if self.flat.compile_code(written).is_none() {
            written.pack();
        }
    }

    fn unspecialized(
        &mut self,
        subject: &Subject,
        packed: &PackedFunction,
    ) -> Result<Emitted, BuildError> {
        let function = packed.get();
        if self.has_fuel && function.generics.parameter_count == 0 {
            let cause = causes::unspecialized(&function);
            self.note(subject.declared.name(), Loss::Unspecialized, cause);
        }
        let needs = Needs {
            shared_code: true,
            table: false,
        };
        self.function(subject, packed, needs)
    }

    fn note_shared(&mut self, subject: &Subject, function: &Function<'_>) {
        let library = self.library;
        for id in x64_backend::generic_callees(function) {
            if let Some(callee) = library.function(id) {
                let caller = subject.declared.name().clone();
                self.note(callee.name, Loss::Shared { caller }, causes::NOT_COPIED);
            }
        }
    }

    fn note(&mut self, function: &Name, loss: Loss, cause: Cause) {
        self.fallbacks.push(Fallback {
            function: function.clone(),
            loss,
            cause,
        });
    }

    fn emit_code(
        &mut self,
        subject: &Subject,
        code: Code,
        header: PackedFunction,
        parameters: u32,
    ) -> Result<Emitted, BuildError> {
        let (id, declared) = (subject.id, &subject.declared);
        if matches!(self.scope, Scope::Crate) || parameters > PARAMETERS_OF_A_SAFE_THUNK {
            let definitions = self.with_entries(id, declared, &header, code)?;
            return Ok(Emitted::new(id, definitions, true));
        }

        // Its types have to be within the limits even if it never gets a thunk.
        self.load(&header.get().generics, declared.name())?;
        Ok(Emitted::of_bare(Bare {
            id,
            declared: declared.clone(),
            header,
            code,
        }))
    }

    fn with_entries(
        &mut self,
        id: ItemId,
        declared: &Declaration,
        header: &PackedFunction,
        code: Code,
    ) -> Result<Vec<Definition>, BuildError> {
        let function = header.get();
        self.load(&function.generics, declared.name())?;

        let whole = Compiled {
            code,
            slots: Slots::new(),
        };
        let mut definitions = Vec::new();
        define_compiled(
            declared,
            id,
            &function,
            &self.layouts,
            whole,
            &mut self.scratch,
            &mut definitions,
        )
        .map_err(|refusal| BuildError::refused(declared.name(), refusal))?;
        Ok(definitions)
    }

    fn function(
        &mut self,
        subject: &Subject,
        packed: &PackedFunction,
        needs: Needs,
    ) -> Result<Emitted, BuildError> {
        let (function, name) = (packed.get(), subject.declared.name());
        let callees = if needs.shared_code {
            self.callees(&function, name)?
        } else {
            Vec::new()
        };

        self.load(&function.generics, name)?;
        if !can_compile(&function, &self.layouts) {
            return Err(BuildError::TypeTooLarge(name.clone()));
        }

        let mut definitions = Vec::new();
        self.define(subject, packed, &by_id(&callees), needs, &mut definitions)
            .map_err(|refusal| BuildError::refused(name, refusal))?;
        let is_hot = function.generics.parameter_count == 0;
        Ok(Emitted::new(subject.id, definitions, is_hot))
    }

    /// The baseline generator takes shared code, and whatever the flat one declines.
    fn define(
        &mut self,
        subject: &Subject,
        packed: &PackedFunction,
        signatures: &Signatures<'_>,
        needs: Needs,
        out: &mut Vec<Definition>,
    ) -> Result<(), Refusal> {
        let (id, declared, function) = (subject.id, &subject.declared, packed.get());
        let is_offered = self.has_fuel && function.generics.parameter_count == 0;
        if is_offered
            && let Some(compiled) = self
                .flat
                .compile_expecting(id, &function, &self.layouts, signatures, needs.table)
        {
            if subject.is_private {
                return define_private(declared, id, &function.generics, compiled, out);
            }
            return define_compiled(
                declared,
                id,
                &function,
                &self.layouts,
                compiled,
                &mut self.scratch,
                out,
            );
        }
        if is_offered {
            self.note(declared.name(), Loss::OnePass, self.flat.cause());
        }
        define_in_one_pass(
            subject,
            packed,
            &self.layouts,
            signatures,
            &mut self.scratch,
            out,
        )
    }

    /// The generic functions that it calls, with their signatures.
    fn callees(
        &mut self,
        function: &Function<'_>,
        user: &Name,
    ) -> Result<Vec<(ItemId, Arc<Signature>)>, BuildError> {
        let mut callees = Vec::new();
        for id in x64_backend::generic_callees(function) {
            callees.push((id, self.signature(id, user)?));
        }
        Ok(callees)
    }

    fn signature(&mut self, id: ItemId, user: &Name) -> Result<Arc<Signature>, BuildError> {
        if let Some(known) = self.signatures.get(&id) {
            return Ok(known.clone());
        }

        let library = self.library;
        let defined = library.function(id).ok_or(BuildError::Missing(id))?;
        let callee = defined
            .header
            .or(defined.body)
            .ok_or(BuildError::Missing(id))?
            .get();
        self.load(&callee.generics, user)?;

        let signature = Arc::new(Signature::new(
            callee.parameters.clone(),
            callee.result,
            &self.layouts,
        ));
        self.signatures.insert(id, signature.clone());
        Ok(signature)
    }

    /// It answers as a new `Layouts` would, whatever this thread compiled before.
    fn load(&mut self, generics: &Generics<'_>, user: &Name) -> Result<(), BuildError> {
        let limits = self.library.limits();
        let keeps = self.layouts.is_within_budget(limits);
        if !keeps {
            self.layouts.clear();
        }
        let mut outcome = self.layouts.load(generics, &mut self.items);
        if keeps && !self.layouts.is_within_budget(limits) {
            self.layouts.clear();
            outcome = self.layouts.load(generics, &mut self.items);
        }

        if let Err(missing) = outcome {
            return Err(BuildError::Missing(missing.0));
        }
        if self.layouts.gave_up() {
            return Err(BuildError::TypeTooLarge(user.clone()));
        }
        Ok(())
    }
}

/// Lists the declarations that layouts have been computed from.
#[derive(Drop)]
pub struct Noted<'a> {
    library: &'a Library<'a, 'a>,
    pub ids: HashSet<ItemId>,
}

impl<'a> Items<'a> for Noted<'a> {
    #[total]
    fn get(&mut self, id: ItemId) -> Option<&'a Item> {
        self.ids.insert(id);
        let library = self.library;
        library.item(id)
    }

    #[total]
    fn limits(&self) -> CompilationConfig {
        self.library.limits()
    }
}

fn by_id<'s>(callees: &'s [(ItemId, Arc<Signature>)]) -> Signatures<'s> {
    let mut signatures = Signatures::new();
    for callee in callees {
        signatures.insert(callee.0, &*callee.1);
    }
    signatures
}

fn define_in_one_pass(
    subject: &Subject,
    packed: &PackedFunction,
    layouts: &Layouts<'_>,
    signatures: &Signatures<'_>,
    scratch: &mut Scratch,
    out: &mut Vec<Definition>,
) -> Result<(), Refusal> {
    let function = packed.get();
    define_function(
        &subject.declared,
        subject.id,
        &function,
        layouts,
        signatures,
        scratch,
        out,
    )
}

/// A private copy also names the function that it belongs to.
fn name_of(origins: Origins<'_>) -> Name {
    let generic = origins.generic.name;
    let Some(buyer) = origins.buyer else {
        return generic.clone();
    };
    let mut both = String::from(generic.as_str());
    both.push('/');
    both.push_str(buyer.name.as_str());
    Name::new(&both)
}
