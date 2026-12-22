// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! From source text to what [`crate::decide`] reads: antt's own parser and scope checker, driven by
//! a session that admits every group by its names alone. Nothing is elaborated here and the clause
//! compiler is never entered, so what comes out is the patterns and declarations as written, with
//! names resolved, and each `pattern abbrev` written out from its text.

use std::collections::BTreeMap;
use std::rc::Rc;

use antt_elab::ast::{
    Arg, ArgPat, Ast, Binder, BinderId, BinderKind, GlobalId, Head, Pat, PatHead, Tm, TmRef,
};
use antt_elab::scope::{
    Admit, Available, Clause, ClauseLhs, DataDecl, FieldOpened, FieldsOpened, FileId, GlobalEntry,
    GlobalKind, GlobalTable, Import, ModuleExports, ModuleRow, ModuleRows, OpenedName, ScopeError,
    Scoped, ScopedKind, Scoper, Site, Toks, enter_unscoped,
};
use antt_elab::session::{self, Modules};
use antt_elab::span::Span;
use antt_elab::token::TokIx;
use antt_native::{char, nat, string};
use antt_terms::StackBudget;
use antt_terms::native::NativeModule;
use antt_text::atoms::Unmarked;

use crate::decide::{
    Con, Def, Home, Place, Program, Readings, Shape, Sort, Text, read_function, refutable,
    telescope,
};

/// The session's side of scope checking, names only: a function becomes a definition, a data
/// declaration its sort and constructors, a record itself and its fields.
struct Names {
    file: FileId,
    groups: Vec<Scoped>,
    declared: BTreeMap<TokIx, GlobalId>,
    /// the groups the scope checker refused: each one's first name, where it stands, and why
    unscoped: Vec<(String, Span, String)>,
    /// [`Admit::fields_of_the_open`]
    fields_opened: Option<FieldsOpened>,
}

/// The fields that the names of an `open` line may be. No type is known here, so of the records read so far the last is taken that has all the
/// fields which one group lists. Only an operator's fixity hangs on it.
fn fields_by_their_names(
    toks: Toks<'_>,
    globals: &GlobalTable,
    names: &[OpenedName],
) -> FieldsOpened {
    let mut records: BTreeMap<GlobalId, BTreeMap<&str, GlobalId>> = BTreeMap::new();
    for (k, row) in globals.entries.iter().enumerate() {
        if let GlobalKind::Field { record, .. } = row.kind {
            let fields = records.entry(record).or_default();
            fields.insert(&row.name, GlobalId(k as u32));
        }
    }
    let of_a_group = |group: &[OpenedName]| -> FieldsOpened {
        let all = |fields: &BTreeMap<&str, GlobalId>| -> Option<FieldsOpened> {
            let field = |n: &OpenedName| {
                let (row, labels) = (Some(*fields.get(toks.text(n.field))?), Vec::new());
                Some(FieldOpened {
                    row,
                    labels,
                    fixity: None,
                })
            };
            group.iter().map(field).collect()
        };
        (records.values().rev().find_map(all))
            .unwrap_or_else(|| vec![Default::default(); group.len()])
    };
    (names.chunk_by(|a, b| a.under == b.under))
        .flat_map(of_a_group)
        .collect()
}

impl Names {
    fn enter(
        &self,
        toks: Toks<'_>,
        globals: &mut GlobalTable,
        group: &Scoped,
        out: &mut Vec<(TokIx, GlobalId)>,
    ) {
        group.declares(&mut |tok, kind| {
            let site = Site {
                file: self.file,
                span: toks.span(tok),
            };
            let id = globals.push(GlobalEntry {
                name: toks.text(tok).to_string(),
                kind,
                site,
            });
            out.push((tok, id));
            id
        });
    }
}

impl Admit for Names {
    fn admit(
        &mut self,
        toks: Toks<'_>,
        globals: &mut GlobalTable,
        group: &Scoped,
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
        let mut out = Vec::new();
        self.enter(toks, globals, group, &mut out);
        self.declared.extend(out.iter().copied());
        self.groups.push(group.clone());
        if let ScopedKind::Open { names, .. } = &group.kind {
            self.fields_opened = Some(fields_by_their_names(toks, globals, names));
        }
        Ok(out)
    }

    fn fields_of_the_open(&mut self) -> Option<FieldsOpened> {
        self.fields_opened.take()
    }

    fn fields_ahead(
        &mut self,
        toks: Toks<'_>,
        globals: &mut GlobalTable,
        mut so_far: &Scoped,
    ) -> Option<FieldsOpened> {
        loop {
            match &so_far.kind {
                ScopedKind::Function { clauses, .. } => {
                    so_far = (clauses.iter().flat_map(|c| &c.where_).last()).expect("the line")
                }
                ScopedKind::Open { names, .. } => {
                    return Some(fields_by_their_names(toks, globals, names));
                }
                ScopedKind::Record(r) => {
                    let line = r.field_opened.iter().flatten().next_back();
                    let names = &line.expect("it ends in the line").names;
                    let one = |n| fields_by_their_names(toks, globals, std::slice::from_ref(n));
                    return (!names.is_empty()).then(|| names.iter().flat_map(one).collect());
                }
                _ => unreachable!("a function or a record is cut off at an `open` line"),
            }
        }
    }

    fn unscoped(
        &mut self,
        toks: Toks<'_>,
        globals: &mut GlobalTable,
        file: FileId,
        group: Option<TokIx>,
        names: &[(TokIx, GlobalKind, Option<Span>)],
        err: &ScopeError,
    ) -> Vec<(TokIx, GlobalId)> {
        let refused = |g: TokIx| {
            (
                toks.text(g).to_string(),
                toks.span(g),
                err.message.finding(),
            )
        };
        self.unscoped.extend(group.map(refused));
        let entered = enter_unscoped(toks, globals, file, names);
        self.declared.extend(entered.iter().copied());
        entered
    }
}

/// How many `elim` expressions stand in those declarations of a group that are no functions with
/// clauses.
fn elims_elsewhere(group: &Scoped) -> usize {
    let is_elim = |n: &u32| matches!(group.ast.get(TmRef(*n)), Tm::Elim { .. });
    match &group.kind {
        ScopedKind::Function { clauses, .. } if !clauses.is_empty() => 0,
        ScopedKind::Mutual(members) => members.iter().map(elims_elsewhere).sum(),
        _ => (0..group.ast.len() as u32).filter(is_elim).count(),
    }
}

fn each_written_out(prog: &Program, pats: &[ArgPat], blank: TokIx) -> Option<Vec<ArgPat>> {
    let one = |p: &ArgPat| match p {
        ArgPat::Explicit(p) => Some(ArgPat::Explicit(written_out(prog, p, blank)?)),
        ArgPat::Named(n, p) => Some(ArgPat::Named(*n, written_out(prog, p, blank)?)),
    };
    pats.iter().map(one).collect()
}

/// `p` with each `pattern abbrev` replaced by what its clause writes. `None`: one writes more than constructors, tuples, `tt`, its arguments and such names. `blank`: a token for a `_`.
fn written_out(prog: &Program, p: &Pat, blank: TokIx) -> Option<Pat> {
    Some(match p {
        Pat::Tuple(parts) => {
            let parts = parts.iter().map(|p| written_out(prog, p, blank));
            Pat::Tuple(parts.collect::<Option<_>>()?)
        }
        Pat::Record(span, labels, parts) => {
            let parts = parts.iter().map(|p| written_out(prog, p, blank));
            Pat::Record(*span, labels.clone(), parts.collect::<Option<_>>()?)
        }
        Pat::Con { con, span, pats } => {
            let pats = each_written_out(prog, pats, blank)?;
            let PatHead::Def(g) = con else {
                let (con, span) = (con.clone(), *span);
                return Some(Pat::Con { con, span, pats });
            };
            let def = prog.defs.get(g)?;
            let (ast, (names, body)) = (&def.home.ast, def.under_its_binders()?);
            let binder = |x: TokIx| BinderId::at(def.home.text.toks.span(x));
            let mut given = Vec::new();
            for (x, p) in names.iter().zip(&pats) {
                let ArgPat::Explicit(p) = p else { return None };
                given.push((binder(*x), Some(p.clone())));
            }
            let whole = (names.len() == pats.len()).then_some(body)?;
            written_out(
                prog,
                &as_a_pattern(prog, ast, whole, &mut given, *span, blank)?,
                blank,
            )?
        }
        leaf => leaf.clone(),
    })
}

/// The term `t` as a pattern, with what is `given` for each variable where it first stands, and `_` where it stands again.
fn as_a_pattern(
    prog: &Program,
    ast: &Ast,
    t: TmRef,
    given: &mut Vec<(BinderId, Option<Pat>)>,
    span: Span,
    blank: TokIx,
) -> Option<Pat> {
    let (mut head, mut args) = (t, Vec::new());
    while let Tm::App(f, arg) = ast.get(head) {
        if let Arg::Explicit(a) = arg {
            args.insert(0, *a);
        }
        head = *f;
    }
    let head = match ast.get(head) {
        Tm::Tuple(parts) => {
            let parts = (parts.iter()).map(|p| as_a_pattern(prog, ast, *p, given, span, blank));
            return Some(Pat::Tuple(parts.collect::<Option<_>>()?));
        }
        Tm::OpApp {
            op, args: holes, ..
        } => {
            args.splice(0..0, holes.iter().copied().collect::<Option<Vec<_>>>()?);
            op
        }
        Tm::Head(head) => head,
        _ => return None,
    };
    let con = match head {
        Head::Local(x) if args.is_empty() => {
            let (_, p) = given.iter_mut().find(|(y, _)| y == x)?;
            return Some(p.take().unwrap_or(Pat::Anon(blank)));
        }
        Head::Global(g, _) if prog.table.patterns.contains(g) => PatHead::Def(*g),
        Head::Global(g, _)
            if prog.table.get(*g).name == "tt"
                && prog.table.get(*g).site.file == session::PRIM_FILE =>
        {
            return Some(Pat::Anon(blank));
        }
        Head::Con(named) => PatHead::Con(named.clone()),
        _ => return None,
    };
    let arg = |a: &TmRef| {
        Some(ArgPat::Explicit(as_a_pattern(
            prog, ast, *a, given, span, blank,
        )?))
    };
    let pats = args.iter().map(arg).collect::<Option<_>>()?;
    Some(Pat::Con { con, span, pats })
}

/// A function with at least one clause, top-level or `where`-bound.
pub struct Function {
    pub home: Rc<Home>,
    pub name: TokIx,
    pub ty: TmRef,
    pub clauses: Vec<Clause>,
    /// the top-level declaration it belongs to, under which antt reports it: itself, or the
    /// function whose `where` block (at any depth) holds it
    pub owner: TokIx,
    /// the parameters of the `mod _` blocks it stands in
    pub module_parameters: Vec<TokIx>,
    /// for a `where`-bound function: the function and (by its body) the clause whose block holds it
    pub under: Option<(TokIx, TmRef)>,
}

impl Function {
    pub fn spelled(&self) -> &str {
        self.home.text.spelled(self.name)
    }

    /// What the second reading makes of it, the variables `fixed` being bound outside it
    /// ([`Module::readings`]); with `without`, of it less that one clause.
    pub fn readings(&self, prog: &Program, fixed: &[TokIx], without: Option<usize>) -> Readings {
        let mut clauses = self.clauses.clone();
        if let Some(k) = without {
            clauses.remove(k);
        }
        read_function(prog, &self.home, self.name, self.ty, &clauses, fixed)
    }

    /// From its signature's name to its last clause's end.
    pub fn extent(&self) -> Span {
        let name = self.home.text.toks.span(self.name);
        self.clauses.iter().fold(name, |all, c| all.join(c.span))
    }

    /// No pattern of it is a constructor or a tuple: its clauses cover whatever its types are.
    pub fn only_variables(&self) -> bool {
        self.clauses.iter().all(|c| match &c.lhs {
            ClauseLhs::Patterns { pats, .. } => !pats.iter().any(refutable),
            ClauseLhs::Alias => true,
        })
    }
}

/// One text, read.
pub struct Module {
    pub text: Rc<Text>,
    pub functions: Vec<Function>,
    /// the groups that the scope checker refused, or that are not read for a `pattern abbrev`: a name of each, where it stands, and why
    pub unscoped: Vec<(String, Span, String)>,
    /// why the scope checker (or the parser) stopped before the text's end, if it did
    pub stopped: Option<String>,
    /// `elim` expressions in declarations that are no functions with clauses: not read
    pub elims_elsewhere: usize,
}

impl Module {
    /// The second reading of every function, in order; beside each, the variables bound outside it
    /// that nothing it does can refine: its modules' parameters and, for a `where`-bound function,
    /// what its owner has of those and the variables that the owner's clause leaves undetermined.
    pub fn readings(&self, prog: &Program) -> Vec<(Readings, Vec<TokIx>)> {
        let mut inside: BTreeMap<(TokIx, u32), Vec<TokIx>> = BTreeMap::new();
        let read = |f: &Function| {
            let fixed = match f.under.and_then(|(f, body)| inside.get(&(f, body.0))) {
                Some(fixed) => fixed.clone(),
                None => f.module_parameters.clone(),
            };
            let readings = f.readings(prog, &fixed, None);
            for clause in &f.clauses {
                inside.insert((f.name, clause.body.0), fixed.clone());
            }
            for (body, variable) in &readings.free {
                inside.entry((f.name, body.0)).or_default().push(*variable);
            }
            (readings, fixed)
        };
        self.functions.iter().map(read).collect()
    }
}

/// The module that the refusal `why` names, if any: `why` begins with a dotted name in backticks. Each prefix of the name is tried as written, the longest first, then behind each of
/// `below` (`lib.A.`). The first is taken that names a module with a text, other than `from`.
fn module_on_the_path(
    why: &str,
    from: &str,
    below: &[String],
    resolve: &mut dyn Modules,
) -> Option<String> {
    let path = why.strip_prefix('`')?.split('`').next()?;
    let path = path.strip_prefix("package.").unwrap_or(path);
    // (a `use` line among declarations names a whole module, so the whole path is tried first)
    let whole = why.contains("leads to no module").then_some(path.len());
    let dots = path.rmatch_indices('.').map(|(at, _)| at);
    let ends: Vec<usize> = whole.into_iter().chain(dots).collect();
    let starts = std::iter::once("").chain(below.iter().map(String::as_str));
    starts.into_iter().find_map(|start| {
        ends.iter().find_map(|&end| {
            let written = format!("{start}{}", &path[..end]);
            let module = resolve.resolve(Some(from), &written).ok()?;
            (module != from && resolve.read(&module).is_ok()).then_some(module)
        })
    })
}

/// The texts read so far, in one table of names.
pub struct Reader {
    pub prog: Program,
    prim: std::sync::Arc<ModuleExports>,
    axiom: std::sync::Arc<ModuleExports>,
    /// the modules of the extensions `nat`, `char` and `string`
    native_nat: std::sync::Arc<ModuleExports>,
    native_char: std::sync::Arc<ModuleExports>,
    native_string: std::sync::Arc<ModuleExports>,
    exports: BTreeMap<String, Result<std::sync::Arc<ModuleExports>, String>>,
    pub modules: BTreeMap<String, Module>,
    next_file: u32,
    /// the functions of the text at hand that are not read, as [`Module::unscoped`] lists them
    passed_over: Vec<(String, Span, String)>,
}

impl Reader {
    /// A reader that has read the built-in prelude, `Prim.Axiom` and the modules of the extensions `nat`, `char` and `string`.
    pub fn new() -> Reader {
        let nothing = std::sync::Arc::new(ModuleExports {
            taken_at: Default::default(),
            block_in: 0,
            takes: Default::default(),
            module: String::new(),
            whole: true,
            file: FileId(0),
            names: Default::default(),
            modules: Default::default(),
            hidden: Default::default(),
            sealed: Default::default(),
            namespaces: Default::default(),
            beside_a_child: Vec::new(),
            syntax: Vec::new(),
            identity: String::new(),
            reach: Default::default(),
        });
        let mut r = Reader {
            prog: Program::default(),
            prim: std::sync::Arc::clone(&nothing),
            axiom: std::sync::Arc::clone(&nothing),
            native_nat: std::sync::Arc::clone(&nothing),
            native_char: std::sync::Arc::clone(&nothing),
            native_string: nothing,
            exports: BTreeMap::new(),
            modules: BTreeMap::new(),
            next_file: 1,
            passed_over: Vec::new(),
        };
        let built_in = |r: &mut Reader, name: &str, src: &str| {
            let (module, exports) = r.text(name, src.to_string(), &mut session::NoModules);
            assert!(
                module.stopped.is_none() && module.unscoped.is_empty(),
                "the built-in module {name} does not scope: {:?} {:?}",
                module.stopped,
                module.unscoped
            );
            exports.expect("a text that did not stop has exports")
        };
        // (the kernel's own builtins are the prelude's exports too, with no text in it, and so are the tactics)
        let mut prim = (*built_in(&mut r, session::PRIM_MODULE_NAME, session::PRIM_SRC)).clone();
        let builtins = ["Fiber", "IsContr", "Equiv"].map(|spelling| (spelling, GlobalKind::Def));
        let tactics = session::prim_tactics().map(|(name, t)| {
            let (options, set) = (t.options(), t.its_own_set());
            let besides = antt_elab::tactic::Besides { options, set };
            (name, GlobalKind::Tactic(t.shapes(), besides))
        });
        for (spelling, kind) in builtins.into_iter().chain(tactics) {
            let site = Site {
                file: session::PRIM_FILE,
                span: Span::at(session::PRIM_SRC.len()),
            };
            let entry = GlobalEntry {
                name: spelling.to_string(),
                kind,
                site,
            };
            let global = r.prog.table.push(entry);
            prim.names.insert(Import {
                passes: Default::default(),
                own: false,
                spelling: spelling.to_string(),
                global,
                fixity: None,
                public: true,
                unfold: true,
            });
        }
        r.prim = std::sync::Arc::new(prim);
        r.axiom = built_in(&mut r, session::AXIOM_MODULE_NAME, session::AXIOM_SRC);
        // (in this order: each imports those before it)
        // (a child is read after its parent and the children before it, and is a row of the parent's table)
        type Parent = fn(&mut Reader) -> &mut std::sync::Arc<ModuleExports>;
        let add_children = |r: &mut Reader, parent: Parent, children: &[NativeModule]| {
            let mut rows = Vec::new();
            for child in children.iter().filter(|it| !it.name.ends_with(".core")) {
                // (what `Arith` has as core text is read here from its source, which stands in for the module's header)
                let text = match child.name.ends_with(".Arith") {
                    true => [
                        include_str!("../../../../tools/arith/src/Lib.antt"),
                        child.source.split_once("\n\n").expect("a header").1,
                    ]
                    .join("\n"),
                    false => child.source.to_string(),
                };
                rows.push(ModuleRow {
                    spelling: Unmarked::of(child.name).last().kept(),
                    table: built_in(r, child.name, &text),
                    public: true,
                });
                std::sync::Arc::make_mut(parent(r)).modules = ModuleRows::new(rows.clone());
            }
        };
        r.native_nat = built_in(&mut r, nat::MODULE_NAME, nat::MODULE);
        add_children(&mut r, |r| &mut r.native_nat, &nat::CHILDREN);
        r.native_char = built_in(&mut r, char::MODULE_NAME, char::MODULE);
        r.native_string = built_in(&mut r, string::MODULE_NAME, string::MODULE);
        add_children(&mut r, |r| &mut r.native_string, &string::CHILDREN);
        r
    }

    /// The module named `name`, read once, with everything it imports.
    pub fn module(
        &mut self,
        name: &str,
        resolve: &mut dyn Modules,
    ) -> Result<std::sync::Arc<ModuleExports>, String> {
        if let Some(known) = self.exports.get(name) {
            return known.clone();
        }
        // (what an import cycle meets)
        self.exports
            .insert(name.to_string(), Err("is being read".to_string()));
        let exports = resolve.read(name).and_then(|text| {
            let (module, exports) = self.text(name, text.src.to_string(), resolve);
            let stopped = module.stopped.clone();
            self.modules.insert(name.to_string(), module);
            exports.ok_or_else(|| stopped.unwrap_or_default())
        });
        self.exports.insert(name.to_string(), exports.clone());
        exports
    }

    /// Parse and scope `src` as the module `name` (empty: a file that is no module), its
    /// imports first; enter its data declarations; list its functions.
    pub fn text(
        &mut self,
        name: &str,
        src: String,
        resolve: &mut dyn Modules,
    ) -> (Module, Option<std::sync::Arc<ModuleExports>>) {
        // (the scope checker knows the prelude's names, which a file may shadow, by their file id)
        let file = if name == session::PRIM_MODULE_NAME {
            session::PRIM_FILE
        } else {
            self.next_file += 1;
            FileId(self.next_file)
        };
        let (toks, cst) = match antt_elab::parse_file(&src, StackBudget::UNLIMITED) {
            Ok(parsed) => parsed,
            Err(e) => {
                let stopped = Some(e.render(&src));
                let (toks, declared) = Default::default();
                let text = Rc::new(Text {
                    file,
                    src,
                    toks,
                    declared,
                });
                return (
                    Module {
                        text,
                        functions: Vec::new(),
                        unscoped: Vec::new(),
                        stopped,
                        elims_elsewhere: 0,
                    },
                    None,
                );
            }
        };
        let mut available = Available::default();
        available.insert(
            session::PRIM_MODULE_NAME.to_string(),
            Ok(std::sync::Arc::clone(&self.prim)),
        );
        available.insert(
            session::AXIOM_MODULE_NAME.to_string(),
            Ok(std::sync::Arc::clone(&self.axiom)),
        );
        // (the prelude's table has the rows of `Prim.Cof`)
        let cof = ModuleExports {
            module: session::COF_MODULE_NAME.to_string(),
            ..(*self.prim).clone()
        };
        available.insert(cof.module.clone(), Ok(cof.into()));
        for (module, exports) in [
            (nat::MODULE_NAME, &self.native_nat),
            (char::MODULE_NAME, &self.native_char),
            (string::MODULE_NAME, &self.native_string),
        ] {
            available.insert(module.to_string(), Ok(std::sync::Arc::clone(exports)));
        }
        let stack = antt_terms::StackBudget::UNLIMITED;
        // (each module's table as this one sees it)
        let seen = |whole: std::sync::Arc<ModuleExports>| match ModuleExports::seen_whole_from(
            &whole.module,
            name,
        ) {
            true => whole,
            false => std::sync::Arc::new(whole.outside()),
        };
        let mut below = vec![format!("{name}.")];
        for line in session::named_by_the_use_lines(&src, &toks, &cst, name, resolve, stack) {
            let (written, found) = (line.written, line.module);
            if session::is_builtin_module(&written) {
                continue;
            }
            let above = found.as_ref().ok().and_then(|m| m.rsplit_once('.'));
            below.extend(above.map(|(above, _)| format!("{above}.")));
            let found = found.and_then(|m| self.module(&m, resolve)).map(seen);
            available.insert(written, found);
        }
        // A path that no `use` line names is refused until its module is loaded. So the text is scoped again with the modules that its refusals name, until a pass names no new one.
        // (Rows of earlier passes stay in `prog.table`. Only `fields_by_their_names` still sees them.)
        let mut mentioned: Vec<String> = Vec::new();
        let (names, stopped, exports) = loop {
            let mut names = Names {
                file,
                groups: Vec::new(),
                declared: BTreeMap::new(),
                unscoped: Vec::new(),
                fields_opened: None,
            };
            let mut scoper = Scoper::new(
                &src,
                &toks,
                &cst,
                file,
                &mut self.prog.table,
                antt_terms::StackBudget::UNLIMITED,
            )
            .with_modules(std::sync::Arc::new(available.clone()))
            .with_mentioned(mentioned.clone())
            .named(name);
            for i in &self.prim.names {
                scoper.import(i.clone());
            }
            scoper.qualify(session::PRIM_MODULE_NAME, std::sync::Arc::clone(&self.prim));
            let stopped = (scoper.file(&cst.file, &mut names).err()).map(|e| e.message.finding());
            let exports = stopped
                .is_none()
                .then(|| std::sync::Arc::new(scoper.module_exports(name.to_string())));
            drop(scoper);
            let before = mentioned.len();
            for (_, _, why) in &names.unscoped {
                let Some(module) = module_on_the_path(why, name, &below, resolve) else {
                    continue;
                };
                if !mentioned.contains(&module) {
                    let found = self.module(&module, resolve).map(seen);
                    available.insert(module.clone(), found);
                    mentioned.push(module);
                }
            }
            if mentioned.len() == before {
                break (names, stopped, exports);
            }
        };
        let Names {
            groups,
            declared,
            unscoped,
            ..
        } = names;
        let text = Rc::new(Text {
            file,
            src,
            toks,
            declared,
        });
        let elims_elsewhere = groups.iter().map(elims_elsewhere).sum();
        let mut functions = Vec::new();
        for group in groups {
            // (with all that is declared in the same group: they call one another)
            let before = (functions.len(), self.passed_over.len());
            self.take(&text, group, None, &mut functions);
            if self.passed_over.len() > before.1 {
                functions.truncate(before.0);
            }
        }
        let mut unscoped = unscoped;
        unscoped.append(&mut self.passed_over);
        (
            Module {
                text,
                functions,
                unscoped,
                stopped,
                elims_elsewhere,
            },
            exports,
        )
    }

    /// Enter a group's data declarations and list its functions, `where`-bound ones after their
    /// owners.
    fn take(
        &mut self,
        text: &Rc<Text>,
        group: Scoped,
        owner: Option<(TokIx, (TokIx, TmRef))>,
        out: &mut Vec<Function>,
    ) {
        let Scoped {
            ast, kind, modules, ..
        } = group;
        match kind {
            ScopedKind::Function {
                name,
                ty,
                mut clauses,
            } if !clauses.is_empty() => {
                // a `pattern abbrev` in a clause's patterns is read as the constructors that its text writes
                let in_a_case = (0..ast.len() as u32).any(|n| {
                    matches!(ast.get(TmRef(n)), Tm::Elim { cases, .. } if cases.iter().any(|c| {
                        let case = c.pattern();
                        written_out(&self.prog, &case, name).as_ref() != Some(&case)
                    }))
                });
                let read = (clauses.iter_mut()).all(|c| match &mut c.lhs {
                    ClauseLhs::Patterns { pats, .. } => each_written_out(&self.prog, pats, name)
                        .map(|written| *pats = written)
                        .is_some(),
                    ClauseLhs::Alias => true,
                });
                if in_a_case || !read {
                    let why = "a `pattern abbrev` that this reading does not write out";
                    let at = text.toks.span(name);
                    let named = text.spelled(name).to_string();
                    return self.passed_over.push((named, at, why.to_string()));
                }
                let top_level = owner.is_none();
                let (owner, under) = (owner.map_or(name, |o| o.0), owner.map(|o| o.1));
                let inner: Vec<(TmRef, Scoped)> = clauses
                    .iter_mut()
                    .flat_map(|c| {
                        std::mem::take(&mut c.where_)
                            .into_iter()
                            .map(|g| (c.body, g))
                    })
                    .collect();
                let home = Rc::new(Home {
                    text: Rc::clone(text),
                    ast,
                });
                let module_parameters = modules
                    .iter()
                    .flat_map(|(_, binders, _)| binders.iter().filter_map(|b| b.name))
                    .collect();
                // a definition that types may be unfolded through. (Not one under an explicit
                // parameter of a `mod _` block: from outside the block it takes that parameter
                // first, and its arguments would be laid against the wrong places.)
                let explicit = |b: &Binder| b.kind == BinderKind::Explicit;
                if let ([clause], true, false) = (
                    clauses.as_slice(),
                    top_level,
                    modules
                        .iter()
                        .any(|(_, binders, _)| binders.iter().any(explicit)),
                ) {
                    let pats = match &clause.lhs {
                        ClauseLhs::Patterns { pats, .. } => pats.clone(),
                        ClauseLhs::Alias => Vec::new(),
                    };
                    if !pats.iter().any(refutable) {
                        let (home, places) = (Rc::clone(&home), telescope(&home, ty).0);
                        let def = Def {
                            home,
                            places,
                            pats,
                            body: clause.body,
                        };
                        self.prog.defs.insert(text.declared[&name], def);
                    }
                }
                out.push(Function {
                    home,
                    name,
                    ty,
                    clauses,
                    owner,
                    module_parameters,
                    under,
                });
                for (body, group) in inner {
                    self.take(text, group, Some((owner, (name, body))), out);
                }
            }
            ScopedKind::Data(d) => {
                let home = Rc::new(Home {
                    text: Rc::clone(text),
                    ast,
                });
                self.declare(&[(home, d)]);
            }
            ScopedKind::Mutual(members)
                if members
                    .iter()
                    .all(|m| matches!(m.kind, ScopedKind::Data(_))) =>
            {
                let block: Vec<(Rc<Home>, DataDecl)> = members
                    .into_iter()
                    .filter_map(|m| match m.kind {
                        ScopedKind::Data(d) => Some((
                            Rc::new(Home {
                                text: Rc::clone(text),
                                ast: m.ast,
                            }),
                            d,
                        )),
                        _ => None,
                    })
                    .collect();
                self.declare(&block);
            }
            ScopedKind::Mutual(members) => {
                for member in members {
                    self.take(text, member, owner, out);
                }
            }
            _ => {}
        }
    }

    /// Enter one data declaration: the sorts of a `mutual` block, or one sort.
    fn declare(&mut self, block: &[(Rc<Home>, DataDecl)]) {
        let mut higher = Vec::new();
        for (home, d) in block {
            let (ast, declared) = (&home.ast, &home.text.declared);
            let sort = declared[&d.name];
            // the global at the head of an application, if its head is one
            let head_of = |mut t: TmRef| loop {
                match ast.get(t) {
                    Tm::App(f, _) => t = *f,
                    Tm::Head(Head::Global(g, _))
                    | Tm::OpApp {
                        op: Head::Global(g, _),
                        ..
                    } => return Some(*g),
                    Tm::Head(Head::Sibling(tok))
                    | Tm::OpApp {
                        op: Head::Sibling(tok),
                        ..
                    } => {
                        return declared.get(tok).copied();
                    }
                    _ => return None,
                }
            };
            let (mut cons, mut has_path) = (Vec::new(), false);
            for c in &d.cons {
                let (fields, mut target) = telescope(home, c.ty);
                if let Tm::Sub(inner, _) = ast.get(target) {
                    target = *inner;
                }
                let direct = fields
                    .iter()
                    .map(|p| p.ty.and_then(head_of) == Some(sort))
                    .collect();
                let con = Con {
                    sort,
                    fields,
                    direct,
                    target,
                };
                has_path |= con.is_path(head_of(target) == Some(sort));
                for name in &c.names {
                    cons.push(declared[name]);
                    self.prog.cons.insert(declared[name], con.clone());
                }
            }
            higher.push(has_path);
            let entry = Sort {
                home: Rc::clone(home),
                params: d.params.iter().map(|b| Place::of(home, b)).collect(),
                indices: telescope(home, d.ty).0,
                cons,
                shape: Shape::Mixed,
                block: Vec::new(),
            };
            self.prog.sorts.insert(sort, entry);
        }
        let sort_of = |k: usize| block[k].0.text.declared[&block[k].1.name];
        let plain = !higher.contains(&true)
            && (0..block.len()).all(|k| self.prog.sorts[&sort_of(k)].indices.is_empty());
        let together: Vec<GlobalId> = (0..block.len()).map(sort_of).collect();
        for (k, has_path) in higher.into_iter().enumerate() {
            let shape = match (has_path, plain) {
                (true, _) => Shape::Higher,
                (false, true) => Shape::Plain {
                    alone: block.len() == 1,
                },
                (false, false) => Shape::Mixed,
            };
            let entry = (self.prog.sorts.get_mut(&together[k])).expect("entered above");
            (entry.shape, entry.block) = (shape, together.clone());
        }
    }
}
