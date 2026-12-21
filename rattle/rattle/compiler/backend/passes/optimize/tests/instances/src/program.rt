// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One crate of functions that only call each other.

use base::{ItemId, Name};
use limits::CompilationConfig;
use mir::{
    BodyBuf, Declaration, Entry, Function, FunctionRef, Generics, Impl, IntTy, List, Method,
    MethodBuf, Operand, PackedDeclaration, PackedFunction, Repr, Statement, Term, TermBuf, Ty,
    TypeDefinition, VariantBuf,
};
use mir_library::{Bodies, Declared, Defined, Hint, Library, Source};
use mir_optimizer::{Budget, rewrite};
use pool::Pool;
use rewritten::optimize;

#[derive(Drop)]
pub struct Program {
    functions: Vec<Defined>,
    declarations: Vec<Declared>,
}

pub fn id(name: &str) -> ItemId {
    ItemId::root("app").child(name)
}

impl Program {
    /// It has the structs `Left<T>(T)` and `Right<T>(T)`.
    pub fn new() -> Program {
        let mut program = Program {
            functions: Vec::new(),
            declarations: Vec::new(),
        };
        for name in ["Left", "Right"] {
            program.structure(name, &TermBuf::new(), &[Ty::Term(0)]);
        }
        program
    }

    /// A struct with one parameter, whose fields are two of its terms.
    pub fn pair(&mut self, name: &str, terms: &TermBuf, fields: [u32; 2]) {
        self.structure(name, terms, &[Ty::Term(fields[0]), Ty::Term(fields[1])]);
    }

    fn structure(&mut self, name: &str, terms: &TermBuf, fields: &[Ty]) {
        let mut variants = VariantBuf::new();
        variants.push(&List::new(fields));
        let definition = TypeDefinition {
            generics: generics(1, terms),
            variants: variants.as_list(),
            repr: Repr::default(),
            hides_niche: false,
        };
        self.declare(name, &Declaration::Type(definition));
    }

    /// Its local 0 is a unit, and its local 1 a pointer. It is never inlined.
    pub fn function(
        &mut self,
        name: &str,
        parameter_count: u32,
        terms: &TermBuf,
        statements: &[Statement<'_>],
    ) {
        let generics = generics(parameter_count, terms);
        self.define(name, generics, &[], statements, Hint::NEVER);
    }

    /// `large` lends 2,000 bytes to a function that is never inlined.
    pub fn add_large(&mut self) {
        let (mut terms, mut inner) = (TermBuf::new(), BodyBuf::new());
        let buffer = Ty::Term(terms.push(&Term::FixedArray(Ty::Int(IntTy::U8), 2000)));
        let other = FunctionRef::Function(id("other"), List::empty());
        inner.push(&Statement::Call(0, other, List::new(&[Operand::Copy(1)])));
        let lends = [Statement::WithStorage(1, buffer, inner.as_body())];
        self.define("large", generics(0, &terms), &[], &lends, Hint::UNMARKED);
        let none = TermBuf::new();
        self.define(
            "other",
            generics(0, &none),
            &[Ty::NonNull],
            &[],
            Hint::NEVER,
        );
    }

    fn define(
        &mut self,
        name: &str,
        generics: Generics<'_>,
        parameters: &[Ty],
        statements: &[Statement<'_>],
        hint: Hint,
    ) {
        let mut body = BodyBuf::new();
        for statement in statements {
            body.push(statement);
        }
        body.push(&Statement::Return(Operand::Constant(Ty::Unit, 0)));
        let function = PackedFunction::new(&Function {
            generics,
            parameters: List::new(parameters),
            result: Ty::Unit,
            variables: List::new(&[Ty::Unit, Ty::NonNull]),
            entry: Entry::Start,
            body: body.as_body(),
        });
        self.functions.push(Defined {
            id: id(name),
            name: Name::new(name),
            header: None,
            source: Some(Source::new(function, hint)),
        });
    }

    /// It has one parameter, which is its `Self`, and which it passes to its methods and other parts.
    pub fn implementation(&mut self, name: &str, methods: &[String], parts: &[String]) {
        let (mut terms, mut own, mut indices) = (TermBuf::new(), MethodBuf::new(), vec![0]);
        for part in parts {
            let position = terms.push(&Term::Impl(id(part), List::new(&[0])));
            indices.push(position.saturating_add(1));
        }
        for method in methods {
            own.push(&Method {
                function: id(method),
                arguments: List::new(&[0]),
            });
        }
        let declaration = Declaration::Impl(Impl {
            trait_id: id("Trait"),
            generics: generics(1, &terms),
            parts: List::new(&indices),
            constants: List::empty(),
            methods: own.as_list(),
        });
        self.declare(name, &declaration);
    }

    fn declare(&mut self, name: &str, declaration: &Declaration<'_>) {
        self.declarations.push(Declared {
            id: id(name),
            name: Name::new(name),
            declaration: PackedDeclaration::new(declaration),
        });
    }

    /// How many instances a table may lead to.
    pub fn exposed(self) -> usize {
        let crates = vec![Bodies::new(self.functions, self.declarations, Vec::new())];
        let library = Library::new(&crates, CompilationConfig::default());
        let (crate_id, lent, pool) = (ItemId::root("app"), library.lend(), Pool::new(1));
        let rewritten = rewrite(crate_id, &crates[0], lent, lent, Budget::large(), &pool);
        rewritten.exposed().len()
    }

    /// Whether `main` still calls `large`.
    pub fn calls_large(self) -> bool {
        let crates = vec![Bodies::new(self.functions, self.declarations, Vec::new())];
        let library = Library::new(&crates, CompilationConfig::default());
        let (crate_id, lent, pool) = (ItemId::root("app"), library.lend(), Pool::new(1));
        let rewritten = rewrite(crate_id, &crates[0], lent, lent, Budget::large(), &pool);
        let Some(main) = rewritten.changed().iter().find(|it| it.id() == id("main")) else {
            return true;
        };
        main.item().get().body.into_iter().any(|statement| {
            matches!(statement, Statement::Call(_, FunctionRef::Function(it, _), _) if it == id("large"))
        })
    }

    /// How many functions the optimizer adds.
    pub fn instances(self) -> usize {
        let count = self.functions.len();
        let crates = vec![Bodies::new(self.functions, self.declarations, Vec::new())];
        let library = Library::new(&crates, CompilationConfig::default());
        let (crate_id, pool) = (ItemId::root("app"), Pool::new(1));
        let optimized = optimize(crate_id, &crates[0], &library, Budget::large(), &pool);
        optimized.functions().len().saturating_sub(count)
    }
}

fn generics(parameter_count: u32, terms: &TermBuf) -> Generics<'_> {
    Generics {
        parameter_count,
        terms: terms.as_list(),
    }
}
