// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::{ItemId, Name};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    BodyBuf, Declaration, Entry, Function, FunctionRef, GenericArg, Generics, Impl, List, Method,
    MethodBuf, PackedDeclaration, PackedFunction, Repr, Rvalue, Statement, Term, TermBuf, Ty,
    TypeDefinition, VariantBuf,
};
use specializer::{Declared, Defined, Hint, Library, Policy, Session, Shelf};

/// Each generic item has one parameter.
#[derive(Drop)]
pub struct Program {
    functions: Vec<(ItemId, PackedFunction, bool)>,
    declarations: Vec<(ItemId, PackedDeclaration)>,
}

/// What a function does after its work. A term is named by its index.
#[derive(Clone, Copy)]
pub enum Step {
    Call(ItemId, u32),
    /// Calls it if the guard holds.
    CallGuarded(ItemId, u32),
    PointTo(ItemId, u32),
    MakeTable(u32),
}

pub fn id(name: &str, index: u64) -> ItemId {
    ItemId::root(name).child(&format!("{}", index))
}

fn generics(is_generic: bool, terms: &TermBuf) -> Generics<'_> {
    Generics {
        parameter_count: is_generic as u32,
        terms: terms.as_list(),
    }
}

fn buffer(terms: &[Term<'_>]) -> TermBuf {
    let mut buffer = TermBuf::new();
    for term in terms {
        buffer.push(term);
    }
    buffer
}

fn push_step(body: &mut BodyBuf, step: Step) {
    match step {
        Step::Call(callee, term) => call(body, callee, term),
        Step::CallGuarded(callee, term) => {
            let (types, mut guarded) = ([GenericArg::Known(term)], BodyBuf::new());
            let guard = FunctionRef::Function(id("guard", 0), List::new(&types));
            body.push(&Statement::Call(3, guard, List::empty()));
            call(&mut guarded, callee, term);
            body.push_cond(Copy(3), &mut guarded, &mut BodyBuf::new());
        }
        Step::PointTo(callee, term) => {
            let types = [GenericArg::Known(term)];
            let name = FunctionRef::Function(callee, List::new(&types));
            body.push(&Statement::Assign(2, Rvalue::FunctionPointer(name)));
            pass_on(body);
        }
        Step::MakeTable(witness) => {
            body.push(&Statement::Assign(2, Rvalue::TablePointer(witness)));
            pass_on(body);
        }
    }
}

fn call(body: &mut BodyBuf, callee: ItemId, term: u32) {
    let types = [GenericArg::Known(term)];
    let name = FunctionRef::Function(callee, List::new(&types));
    body.push(&Statement::Call(1, name, List::new(&[Copy(0)])));
}

fn pass_on(body: &mut BodyBuf) {
    let sink = FunctionRef::Indirect(Copy(0));
    body.push(&Statement::Call(1, sink, List::new(&[Copy(2)])));
}

impl Program {
    /// It has the struct `Pair`, whose two parameters it doesn't hold.
    pub fn new() -> Program {
        let (terms, mut variants) = (TermBuf::new(), VariantBuf::new());
        variants.push(&List::empty());
        let pair = Declaration::Type(TypeDefinition {
            generics: Generics {
                parameter_count: 2,
                terms: terms.as_list(),
            },
            variants: variants.as_list(),
            repr: Repr::default(),
            hides_niche: false,
        });
        Program {
            functions: Vec::new(),
            declarations: vec![(id("Pair", 0), PackedDeclaration::new(&pair))],
        }
    }

    /// It has no parameters.
    pub fn record(&mut self, own: ItemId, fields: &[Ty]) {
        let (terms, mut variants) = (TermBuf::new(), VariantBuf::new());
        variants.push(&List::new(fields));
        let record = Declaration::Type(TypeDefinition {
            generics: generics(false, &terms),
            variants: variants.as_list(),
            repr: Repr::default(),
            hides_niche: false,
        });
        self.declarations
            .push((own, PackedDeclaration::new(&record)));
    }

    /// Its work is this many calls through its parameter.
    pub fn function(&mut self, own: ItemId, work: u32, terms: &[Term<'_>], steps: &[Step]) {
        let (is_generic, terms, mut body) = (own != id("main", 0), buffer(terms), BodyBuf::new());
        for _ in 0..work {
            let sink = FunctionRef::Indirect(Copy(0));
            body.push(&Statement::Call(1, sink, List::empty()));
        }
        for step in steps {
            push_step(&mut body, *step);
        }
        body.push(&Statement::Return(Constant(Ty::Unit, 0)));
        let function = PackedFunction::new(&Function {
            generics: generics(is_generic, &terms),
            parameters: List::new(&[Ty::NonNull]),
            result: Ty::Unit,
            variables: List::new(&[Ty::Unit, Ty::NonNull, Ty::Bool]),
            entry: Entry::Start,
            body: body.as_body(),
        });
        self.functions.push((own, function, is_generic));
    }

    /// It takes nothing and gives this answer. It alone may be inlined.
    pub fn guard(&mut self, holds: bool) {
        let (terms, mut body) = (TermBuf::new(), BodyBuf::new());
        body.push(&Statement::Return(Constant(Ty::Bool, holds as u64)));
        let function = PackedFunction::new(&Function {
            generics: generics(true, &terms),
            parameters: List::empty(),
            result: Ty::Bool,
            variables: List::empty(),
            entry: Entry::Start,
            body: body.as_body(),
        });
        self.functions.push((id("guard", 0), function, true));
    }

    /// A trait's own method, whose generic argument is the witness and whose `self` has this type.
    pub fn provide(&mut self, own: ItemId, terms: &[Term<'_>], receiver: Ty) {
        let (terms, mut body) = (buffer(terms), BodyBuf::new());
        body.push(&Statement::Return(Constant(Ty::Unit, 0)));
        let function = PackedFunction::new(&Function {
            generics: Generics {
                parameter_count: 2,
                terms: terms.as_list(),
            },
            parameters: List::new(&[receiver]),
            result: Ty::Unit,
            variables: List::empty(),
            entry: Entry::Start,
            body: body.as_body(),
        });
        self.functions.push((own, function, true));
    }

    /// Its method is the trait's own, which gets its parameter and itself.
    pub fn implement_by_default(&mut self, own: ItemId, method: ItemId) {
        let terms = [Term::Impl(own, List::new(&[0]))];
        self.declare_impl(own, method, &[0, 1], &terms, &[0]);
    }

    /// It has one method, which gets its parameter.
    pub fn implement(&mut self, own: ItemId, method: ItemId, terms: &[Term<'_>], parts: &[u32]) {
        self.declare_impl(own, method, &[0], terms, parts);
    }

    fn declare_impl(
        &mut self,
        own: ItemId,
        method: ItemId,
        arguments: &[u32],
        terms: &[Term<'_>],
        parts: &[u32],
    ) {
        let (terms, mut methods) = (buffer(terms), MethodBuf::new());
        methods.push(&Method {
            function: method,
            arguments: List::new(arguments),
        });
        let declaration = Declaration::Impl(Impl {
            trait_id: id("Trait", 0),
            generics: generics(true, &terms),
            parts: List::new(parts),
            constants: List::empty(),
            methods: methods.as_list(),
        });
        self.declarations
            .push((own, PackedDeclaration::new(&declaration)));
    }

    /// How many copies `main` buys.
    pub fn bought(&self, fuel: u32) -> usize {
        let name = Name::new("item");
        bought_from(&self.shelf(&name), fuel)
    }

    fn shelf<'a>(&'a self, name: &'a Name) -> Shelf<'a> {
        let mut shelf = Shelf::new();
        'declarations: for (own, declaration) in &self.declarations {
            shelf.declare(*own, Declared { name, declaration });
        }
        'functions: for (own, body, is_generic) in &self.functions {
            let hint = if *own == id("guard", 0) {
                Hint::Unmarked
            } else {
                Hint::Never
            };
            let defined = Defined {
                name,
                header: None,
                body: Some(body),
                hint,
                is_generic: *is_generic,
            };
            shelf.define(*own, defined);
        }
        shelf
    }
}

fn bought_from<'s, 'a>(shelf: &'s Shelf<'a>, fuel: u32) -> usize {
    let library = Library::new(shelf, Vec::new(), CompilationConfig::default());
    bought_in(&library, fuel)
}

fn bought_in<'a>(library: &'a Library<'a, 'a>, fuel: u32) -> usize {
    let mut session = Session::new(ItemId::root("app"), library, Policy::with_exposed(fuel));
    assert!(is_written(&mut session));
    let mut count = 0usize;
    while session.next_exposed().is_some() {
        count = count.wrapping_add(1);
    }
    count
}

fn is_written(session: &mut Session<'_>) -> bool {
    session.function(id("main", 0)).is_ok()
}
