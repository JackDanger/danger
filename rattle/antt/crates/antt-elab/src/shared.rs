// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt nf --shared`: the normal form of a definition whose value is closed first-order data, printed
//! as a module of definitions that keeps the sharing the value has in the task's memory.
//!
//! `antt nf` prints a tree. A value that a computation built can be small as a graph and beyond
//! printing as a tree: 53,603 nodes against 6 × 10⁸³ in the case that this was made for
//! (`docs/slow-checks/4-long-run.md`). Here the VALUE is walked, not its read-back. One
//! constructor's value in memory is one node, however many places hold it, and a node that is used
//! often enough gets a definition of its own. A definition needs a signature, so the walk carries
//! each value's type along, and a type is a node like any other: a sort over its arguments.
//!
//! The walk is over the elaborator's values, which are not trusted: before anything is printed, the kernel
//! confirms that the definition equals the graph, taken as a term. The text is written from that graph. To
//! learn that the text is the value too, prove it: `refl` between the printed name and the original.
//!
//! The text is written for a new module beside the checked file: its `use` lines name each module as such a module can write it.

#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "everything here is read after the check has ended, never inside a group's elaboration"
)]

use crate::ast::ImplicitBinder;
use crate::elab::KernelRef;
use crate::hash::Map;
use crate::session::Checked;
use crate::values::read::Reader;
use antt_terms::level::Level;
use antt_terms::syntax::{ConRef, DataId, SortRef, Terms, Tm, TmId};
use antt_values::{ConId, Kind, Lenv, Machine, Run, Val, View};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

/// A node that is used more than once gets a definition if that saves this many written nodes:
/// (uses − 1) × (its written size − 1). Below that a name with its signature costs more than it saves.
const WORTH_A_NAME: u64 = 16;
/// A node whose written size passes this gets a definition though it is used once: a definition's
/// body is one kernel task, and the reader follows its nesting on the stack.
const LARGEST_BODY: u64 = 2_000;
/// The whole text has at most this many written nodes (a whole number of millions: the refusal says so).
const LARGEST_TEXT: u64 = 5_000_000;

#[derive(Clone, PartialEq, Eq, Hash)]
enum Node {
    /// a constructor over its fields
    Con(ConRef, Box<[u32]>),
    /// a data type: a sort, its level arguments, its parameters and indices
    Sort(SortRef, Box<[Level]>, Box<[u32]>),
    /// a native literal, as its read-back
    Lit(TmId),
}

impl Node {
    fn kids(&self) -> &[u32] {
        match self {
            Node::Con(_, kids) | Node::Sort(_, _, kids) => kids,
            Node::Lit(_) => &[],
        }
    }
}

/// In [`Walk::ty`]: no use of the node has been seen yet.
const UNSEEN: u32 = u32::MAX;
/// In [`Walk::ty`]: the node has no one type that can be written, so it gets no definition. It was met
/// at two types (`nil`), or at a type that [`Walk::sort`] cannot write.
const UNTYPED: u32 = u32::MAX - 1;

/// A walk over closed values and their types. Children come before parents, and equal nodes are one.
struct Walk<'w, 'a, 'h> {
    r: &'w mut Reader<'a, 'h>,
    /// the symbols under which all is read
    under: Lenv,
    nodes: Vec<Node>,
    same: Map<Node, u32>,
    /// for each node that is a value: the node of its type, or [`UNSEEN`] or [`UNTYPED`]
    ty: Vec<u32>,
    /// the node of a constructor's value, and of a data type ([`UNTYPED`]: it cannot be written)
    met: Map<Val, u32>,
}

/// A constructor whose fields are being walked.
struct Open<'h> {
    value: Val,
    con: ConRef,
    args: Run<'h>,
    kids: Vec<u32>,
    /// its type's node, or [`UNTYPED`]
    ty: u32,
    /// its data type, if the types of its fields can be told
    of: Option<Val>,
}

impl<'h> Walk<'_, '_, 'h> {
    /// The node for `n`, made if there is none. What the walk holds is counted against the task's
    /// memory.
    fn node(&mut self, n: Node) -> u32 {
        if let Some(&k) = self.same.get(&n) {
            return k;
        }
        // the node twice (the list, the key), its children twice, its type, the map's slot
        let size = size_of::<Node>() + 4 * n.kids().len();
        self.r.m.holds_beside(2 * size + 4 + 16);
        let k = u32::try_from(self.nodes.len())
            .ok()
            .filter(|&k| k < UNTYPED);
        let k = k.expect("2³² nodes are more than any memory limit lets a task hold");
        self.nodes.push(n.clone());
        self.ty.push(UNSEEN);
        self.same.insert(n, k);
        k
    }

    /// The value `k` is used at the type `ty`.
    fn used_at(&mut self, k: u32, ty: u32) {
        let known = &mut self.ty[k as usize];
        *known = if *known == UNSEEN || *known == ty {
            ty
        } else {
            UNTYPED
        };
    }

    /// The sort of `con`'s values, if their type is that sort's name alone.
    fn plain_sort(&self, con: ConRef) -> Option<SortRef> {
        let d = (self.r.g.data(con.data)).expect("a value's constructor is declared");
        let (data, sort) = (con.data, d.cons[con.con as usize].sort);
        let indices = d.sorts[sort as usize].nindices;
        (d.params.is_empty() && d.level_params == 0 && indices == 0)
            .then_some(SortRef { data, sort })
    }

    /// The node of the type of a value made by `con` that stands where a `ty` is wanted.
    fn type_of(&mut self, con: ConRef, ty: Option<Val>) -> u32 {
        match self.plain_sort(con) {
            Some(sort) => self.node(Node::Sort(sort, [].into(), [].into())),
            None => ty.map_or(UNTYPED, |ty| self.sort(ty)),
        }
    }

    /// The data type under whose parameters the fields of `c` have their types.
    fn data_type(&mut self, c: ConId, ty: Option<Val>) -> Option<Val> {
        let (data, con) = (self.r.m.con_place(c).0, self.r.con(c));
        if let Some(plain) = self.plain_sort(con) {
            return Some(self.r.m.data_value(data, plain.sort, self.under, &[]));
        }
        let ty = self.r.m.force(ty?);
        matches!(self.r.m.view(ty), View::Data(of, ..) if of == data).then_some(ty)
    }

    /// The node of the type `ty`, or [`UNTYPED`] unless it is a data type whose arguments are data types
    /// and first-order data. Calls itself as deep as types stand inside types, so it probes the stack.
    fn sort(&mut self, ty: Val) -> u32 {
        self.r.m.meter.probe();
        let ty = self.r.m.force(ty);
        if let Some(&k) = self.met.get(&ty) {
            return k;
        }
        let k = self.sort_anew(ty).unwrap_or(UNTYPED);
        self.r.m.holds_beside(16);
        self.met.insert(ty, k);
        k
    }

    fn sort_anew(&mut self, ty: Val) -> Option<u32> {
        let View::Data(data, sort, lv, args) = self.r.m.view(ty) else {
            return None;
        };
        let data = DataId(self.r.m.outer_id(data.0).1);
        let (levels, ts) = (self.r.m.terms.levels(lv.levels()).iter(), self.r.ts);
        let levels = levels.map(|&l| ts.get_level(self.r.level(l))).collect();
        // each argument at its type, read along the sort's own type, `(ps : Γ) → (δ : Δ) → Type ℓ`
        let (mut rest, mut kids) = (self.r.m.function(ty).0, Vec::with_capacity(args.len()));
        for x in args.iter() {
            let (pi, it) = (self.r.m.force(rest), self.r.m.force(x));
            kids.push(match self.r.m.view(it) {
                View::Data(..) => Some(self.sort(it)).filter(|&k| k != UNTYPED)?,
                _ => {
                    let dom = self.r.m.pi_dom(pi);
                    self.value(it, Some(dom)).ok()?
                }
            });
            rest = self.r.m.pi_cod(pi, x);
        }
        let sort = SortRef { data, sort };
        Some(self.node(Node::Sort(sort, levels, kids.into())))
    }

    /// The node of the value `root`, which stands where a `root_ty` is wanted. It keeps a stack of its
    /// own, so a deep value costs memory and not the thread's stack. `Err`: what was met that is
    /// neither a constructor's value nor a literal.
    fn value(&mut self, root: Val, root_ty: Option<Val>) -> Result<u32, &'static str> {
        let mut stack: Vec<Open<'h>> = Vec::new();
        let (mut next, mut next_ty) = (root, root_ty);
        loop {
            self.r.m.meter.tick_steps(1);
            // `next` is a finished node, or a constructor to go into
            let value = self.r.datum(next).ok_or(STUCK)?;
            let mut done = match self.r.m.view(value) {
                View::Con(c, args) => {
                    let con = self.r.con(c);
                    let ty = self.type_of(con, next_ty);
                    match self.met.get(&value) {
                        Some(&k) => {
                            self.used_at(k, ty);
                            Some(k)
                        }
                        None => {
                            (self.r.m).holds_beside(size_of::<Open<'h>>() + 4 * args.len());
                            stack.push(Open {
                                value,
                                con,
                                args,
                                kids: Vec::with_capacity(args.len()),
                                ty,
                                of: self.data_type(c, next_ty),
                            });
                            None
                        }
                    }
                }
                _ if Machine::is_literal(value) => {
                    let t = self.r.literal(value);
                    Some(self.node(Node::Lit(t)))
                }
                _ => return Err(what_it_is(self.r.m, value)),
            };
            // a finished node goes to the constructor that waits for it; one that has all its
            // fields is finished in its turn
            loop {
                let Some(top) = stack.last_mut() else {
                    return Ok(done.expect("the stack is empty only once the root is finished"));
                };
                top.kids.extend(done.take());
                let (k, args) = (top.kids.len(), top.args);
                if k < args.len() {
                    let earlier = |_: &mut Machine<'h>, j| args.get(j);
                    next = args.get(k);
                    next_ty = (top.of).map(|of| self.r.m.entry_type(of, top.con.con, k, earlier));
                    break;
                }
                let open = stack.pop().expect("it was just looked at");
                let k = self.node(Node::Con(open.con, open.kids.into()));
                self.used_at(k, open.ty);
                self.r.m.holds_beside(16);
                self.met.insert(open.value, k);
                done = Some(k);
            }
        }
    }
}

/// The graph as a term: the node `root`, at the type `ty`.
fn term_of(ts: &Terms, nodes: &[Node], root: usize, ty: u32) -> TmId {
    let mut made = Vec::with_capacity(nodes.len());
    for node in nodes {
        let kids = Vec::from_iter(node.kids().iter().map(|&k| made[k as usize]));
        made.push(match node {
            Node::Con(con, _) => ts.add(Tm::Con(*con, ts.args(&kids))),
            Node::Sort(sort, levels, _) => {
                let levels = Vec::from_iter(levels.iter().map(|it| ts.level(it.clone())));
                let head = ts.add(Tm::DataTy(*sort, ts.level_args(&levels)));
                (kids.into_iter()).fold(head, |f, x| ts.add(Tm::App(f, x)))
            }
            Node::Lit(t) => *t,
        });
    }
    ts.add(Tm::The(made[ty as usize], made[root]))
}

const STUCK: &str = "a stuck term (it rests on a definition without a body)";

/// For the refusal: what a value is that is no first-order data.
fn what_it_is(m: &Machine<'_>, v: Val) -> &'static str {
    const SHORT: &str = "a type, or a constructor or eliminator short of arguments";
    match m.view(v) {
        _ if v.neutral() => STUCK,
        View::Data(..) | View::Record(..) => SHORT,
        View::Function if m.has_lenv(v) && m.kind(v) != Kind::Line => SHORT,
        View::Lam(..) | View::Function | View::ExtLam(_) => "a function or a path",
        View::Rec(..) => "a record's value",
        View::PathCon(..) | View::Cube(Kind::FHCom | Kind::FCoe | Kind::HComType) => {
            "a path constructor, or a composite or a coercion in a higher or indexed type"
        }
        _ => "a type, or a cubical form",
    }
}

/// What [`Checked::normal_form_shared`] answers.
pub struct Shared {
    /// the module's text
    pub text: String,
    /// how many constructors and literals the value has as a graph, equal ones counted once
    pub nodes: usize,
    /// how many definitions the text has, the root's among them
    pub definitions: usize,
}

/// Why [`Checked::normal_form_shared`] has no text.
pub enum NotShared {
    /// no admitted definition has the name
    Unknown,
    /// computing or printing met a limit, or the kernel did not confirm the value, as for [`Checked::normal_form`]
    Kernel(antt_text::refusal::Refusal),
    /// the value, or where it is declared, is outside what this command prints: the reason, a clause
    /// to stand after a colon
    Refused(String),
}

/// The module that declares the kernel name `full`, and the bare name: a built-in module, or the
/// longest of `modules` that the name begins with. `children`: as for [`crate::session::builtin_module_of`].
fn home<'a>(modules: &[&'a str], children: &[&str], full: &'a str) -> Option<(&'a str, &'a str)> {
    let cut = |m: usize| (full.len() > m + 1).then(|| (&full[..m], &full[m + 1..]));
    if full.starts_with(crate::session::NATIVE_MODULE_PREFIX) {
        return cut(crate::session::builtin_module_of(full, children)?.len());
    }
    for prefix in ["Prim.Axiom.", "Prim.Derive.", "Prim."] {
        if full.starts_with(prefix) {
            return cut(prefix.len() - 1);
        }
    }
    (antt_text::show::may_be_its_module(full).find(|m| modules.contains(m)))
        .and_then(|m| cut(m.len()))
}

/// The names that the text uses: how each is written, and the imports that they need.
struct Names<'s> {
    checked: &'s Checked,
    /// what lies around a new module beside the checked file, for which the text is written: one that does not import the file, and one that does
    around: Option<[crate::elab::around::Around; 2]>,
    /// the checked file's own text
    src: &'s str,
    stack: antt_terms::StackBudget,
    /// every module that the session holds, the file's own among them
    modules: Vec<&'s str>,
    /// how often a bare name is declared in all that the session holds, by itself or as a part of an operator's name. What a core text declares is left out, and always written qualified.
    declared: Map<&'s str, u32>,
    /// what a module exports, read off its parse tree ([`crate::exports`])
    exports: BTreeMap<&'s str, BTreeSet<String>>,
    /// by module, as a module beside the file can write it ([`Self::module_written`]): the bare names that a `use` line brings in from it
    imports: BTreeMap<String, BTreeSet<&'s str>>,
    /// by module, likewise: the name under which a `use` line brings the module itself in, where a name of it is written
    /// qualified
    qualifiers: BTreeMap<String, String>,
}

impl<'s> Names<'s> {
    /// The kernel name `full` as the text writes it: bare, if nothing else that the session holds is
    /// declared by that name; else qualified by the name under which the text brings its module in.
    fn write(&mut self, full: &'s str) -> Result<String, NotShared> {
        let shown = crate::names::shown(full);
        let Some((m, bare)) = home(&self.modules, &self.checked.table.native_children, full) else {
            return Err(NotShared::Refused(format!(
                "`{shown}` is declared in no module, so no text could name it"
            )));
        };
        // (the prelude is open in every file, and its names are written in full)
        if m == "Prim" {
            return Ok(shown.into_owned());
        }
        // (a block that is not `pub` may have its names passed on)
        let own = antt_text::names::bare(bare);
        let passed_on = own != bare && self.out_of_reach(full).is_some();
        if !crate::session::is_builtin_module(m) && !passed_on && !self.exported(m).contains(bare) {
            return Err(NotShared::Refused(match own == bare {
                true => format!(
                    "`{shown}` is private to its module (it is not marked `pub`), so no text outside could name it"
                ),
                false => format!(
                    "`{shown}`, or a block around it, is not marked `pub`. If a block of this file passes it on, ask from a file that imports this one"
                ),
            }));
        }
        let (m, bare) = (&full[..full.len() - own.len() - 1], own);
        let (m, there) = self.module_written(full, m, bare)?;
        // (an `as` name is written behind its module's qualifier: whether it is free in the text is not looked into)
        let counted = !full.starts_with(crate::report::ARITH);
        if counted && there == bare && self.declared.get(bare) == Some(&1) {
            self.imports.entry(m).or_default().insert(bare);
            return Ok(crate::names::written(bare).into_owned());
        }
        // the module's last segment, primed until it is no other module's here and no declared name
        if !self.qualifiers.contains_key(&m) {
            let mut q = m.rsplit('.').next().unwrap_or(&m).to_string();
            while self.qualifiers.values().any(|other| *other == q)
                || self.declared.contains_key(q.as_str())
            {
                q.push('\'');
            }
            self.qualifiers.insert(m.clone(), q);
        }
        Ok(crate::names::shown(&format!("{}.{there}", self.qualifiers[&m])).into_owned())
    }

    /// The constructor number `con` of `data`: by its own name ([`Self::write`]). Or, where the text has no way to write that, behind its data type, `N.s`, which is read
    /// wherever the type is.
    fn write_constructor(
        &mut self,
        data: &'s antt_terms::data::DataDecl,
        con: u32,
    ) -> Result<String, NotShared> {
        let con = &data.cons[con as usize];
        let bare = con.name.rsplit('.').next().unwrap_or(&con.name);
        if !(self.out_of_reach(&con.name)).is_some_and(|it| it.is_out_of_reach()) {
            return self.write(&con.name);
        }
        let ty = self.write(&data.sorts[con.sort as usize].name)?;
        Ok(format!("{ty}.{}", crate::names::written(bare)))
    }

    /// How the item `full` is written in a new module beside the checked file, if no path leads from there to its module ([`crate::elab::around::Around::way_to`]).
    /// The text is for such a module, and not for the file itself, which also sees what is private to it: its own `mod` lines that are not `pub`.
    /// What the file itself passes on is taken only where there is no other way: a text that imports the file is read only if all of the file is admitted.
    fn out_of_reach(&self, full: &str) -> Option<antt_text::show::Spelling> {
        let [without_the_file, importing_it] = self.around.as_ref()?;
        let full = &*self.checked.table.as_asked(&self.checked.globals, full);
        match without_the_file.way_to(full) {
            Some(antt_text::show::Spelling::OutOfReach(_)) => importing_it.way_to(full),
            way => way,
        }
    }

    /// How such a module writes the module that a `use` line takes the item `full` from: `m`, if a path leads there. Else a module that passes the item on, or the text of
    /// `m` through one that passes `m` on, `lib.Open.K` for `lib.Hid.K`. With it, the item's name there: `bare`, its name in `m`, or the `as` name under
    /// which that module passes it on. Refused where antt finds no such module.
    fn module_written(
        &self,
        full: &str,
        m: &str,
        bare: &str,
    ) -> Result<(String, String), NotShared> {
        use antt_text::show::Spelling;
        let through = match self.out_of_reach(full) {
            None => return Ok((m.to_string(), bare.to_string())),
            // (under its own name, which might hold a dot; else under the one name of the row that renames it)
            Some(Spelling::Through(path)) => {
                match path.strip_suffix(bare).and_then(|m| m.strip_suffix('.')) {
                    Some(module) => Some((module.to_string(), bare.to_string())),
                    None => (path.rsplit_once('.'))
                        .map(|(module, there)| (module.to_string(), there.to_string())),
                }
            }
            Some(_) => None,
        };
        through.ok_or_else(|| {
            // (a path leads there from the file itself: so only a `mod` line of the file's own module bars the way)
            let why = match self.checked.table.out_of_reach(full) {
                None => "its module is private to this file's module and the modules below it. Mark the `mod` line on the way to it `pub`, or pass the item on by a `pub` line in this file",
                Some(_) => "no path leads from there to its module. antt can miss a module that this file does not import: a `use` line for one that passes the item on may help",
            };
            NotShared::Refused(format!(
                "antt found no way to write `{}` in a module beside this file, so the text could not name it: {why}",
                crate::names::shown(full)
            ))
        })
    }

    fn exported(&mut self, m: &'s str) -> &BTreeSet<String> {
        let (checked, own, stack) = (self.checked, self.src, self.stack);
        self.exports.entry(m).or_insert_with(|| {
            let report = checked.modules.iter().find(|r| r.name == m);
            // (a module that a plug-in builds, or that comes from an interface, has no text to read)
            let built = |r: &&crate::session::ModuleReport| {
                r.plugin.as_ref().is_some_and(|it| it.built.is_some())
            };
            if let Some(r) = report.filter(built) {
                #[expect(
                    clippy::disallowed_methods,
                    reason = "read when the check is over, for a text that is shown"
                )]
                let rows = checked.table.rows().map(|it| it.1);
                let shown = rows.filter(|row| row.site.file == r.file && !row.private);
                return shown.map(|row| row.name.clone()).collect();
            }
            let src = report.map_or(own, |r| &*r.src);
            crate::parse_file(src, stack).map_or_else(
                |_| BTreeSet::new(),
                |(toks, cst)| {
                    (crate::exports::list(m, src, &toks, &cst).into_iter())
                        .map(|row| row.name)
                        .collect()
                },
            )
        })
    }
}

impl Checked {
    /// The normal form of the admitted definition `name` ([`Checked::normal_form`] says how it is
    /// found), as the text of a module: `name`'s last segment defined anew, at its type, over
    /// definitions `name·K` (`shared·K` if `name` is an operator; with more dots where a declared name starts with that stem) that keep the value's sharing.
    /// `src` is the checked file's text.
    ///
    /// What gets a definition: a node that is used more than once, if that saves enough
    /// ([`WORTH_A_NAME`]), and a node whose body would be large ([`LARGEST_BODY`]); but only a node with one
    /// type that can be written ([`UNTYPED`]). Any other is written out wherever it is used.
    ///
    /// Refused: a definition with level parameters or without a body; a type other than a data type
    /// whose arguments are data types and first-order data; a value that holds anything but constructors of
    /// data types and native literals; a name that the text could not import; a text of over
    /// [`LARGEST_TEXT`] written nodes. Runs the evaluator: call on the kernel's large stack, whose
    /// budget is `stack`.
    pub fn normal_form_shared<'s>(
        &'s self,
        name: &str,
        src: &'s str,
        stack: antt_terms::StackBudget,
    ) -> Result<Shared, NotShared> {
        let refuse = |why: String| Err(NotShared::Refused(why));
        let globals = &self.globals;
        let d = self.lookup_written(name).ok_or(NotShared::Unknown)?;
        let def = globals.def(d).ok_or(NotShared::Unknown)?;
        let failed = |met| {
            let (stack, why) = (
                globals.limits().stack,
                antt_text::refusal::Refusal::of_words(antt_terms::globals::limit_error(met)),
            );
            NotShared::Kernel(antt_text::session::not_computed(
                "its normal form",
                stack,
                why,
            ))
        };
        // (as `antt nf` looks at it: abstract definitions unfold too, and a body may have been left out)
        let looked = || crate::session::looked_at(globals, d);
        let looked = antt_terms::store::catch_resource_limit(looked).map_err(failed)?;
        let Some((body, its_type, symbols)) = looked else {
            return refuse("it was admitted without a body".into());
        };
        if def.level_params > 0 {
            return refuse("it has level parameters, so it has no one value: print an instance of it, a definition without them".into());
        }
        // ---- the graph
        let walked = crate::values::over_the_items(globals, globals.limits(), |r| {
            let at = r.holding(&symbols);
            r.m.computes_at_length = true;
            let mut w = Walk {
                r,
                under: at.lv,
                nodes: Vec::new(),
                same: Map::default(),
                ty: Vec::new(),
                met: Map::default(),
            };
            let ty = w.r.eval(at, its_type);
            let root_ty = w.sort(ty);
            let v = w.r.eval(at, body);
            (w.value(v, Some(ty))).map(|root| (w.nodes, w.ty, root, root_ty))
        });
        let (nodes, ty, root, root_ty) = match walked {
            Ok(Ok(walked)) => walked,
            Ok(Err(what)) => {
                return refuse(format!(
                    "it holds {what}, and only constructors of data types and native literals can be printed so"
                ));
            }
            Err(e) => return Err(failed(e)),
        };
        if root_ty == UNTYPED {
            return refuse(
                "its type is not a data type whose arguments are data types and first-order data"
                    .into(),
            );
        }
        let (n, root) = (nodes.len(), root as usize);
        let mut ty = ty;
        let is_plain = |t: u32| matches!(&nodes[t as usize], Node::Sort(_, levels, kids) if levels.is_empty() && kids.is_empty());
        // What stands inside a value without a type has none either, unless its type is its sort's name.
        for k in (0..n).rev() {
            if ty[k] == UNTYPED {
                for &j in nodes[k].kids() {
                    let t = &mut ty[j as usize];
                    *t = if *t < UNTYPED && is_plain(*t) {
                        *t
                    } else {
                        UNTYPED
                    };
                }
            }
        }
        // ---- how often a node is used, from the root down: in a value, and in the type of a value,
        // which is written if that value gets a definition. (The list also holds what was walked of
        // a type that could not be written: that is used nowhere.)
        let mut in_value = vec![false; n];
        let mut uses = vec![0u32; n];
        (in_value[root], uses[root], uses[root_ty as usize]) = (true, 1, 1);
        for k in (0..n).rev() {
            if uses[k] == 0 {
                continue;
            }
            for &j in nodes[k].kids() {
                uses[j as usize] += 1;
                in_value[j as usize] |= in_value[k];
            }
            if ty[k] < UNTYPED {
                uses[ty[k] as usize] += 1;
            }
        }
        // ---- which nodes get a definition. `written`: a node's size where it is written out, a
        // definition's name counting as one.
        let mut written = vec![0u64; n];
        let mut named = vec![false; n];
        for k in 0..n {
            written[k] = (nodes[k].kids().iter()).fold(1u64, |a, &j| {
                a.saturating_add(if named[j as usize] {
                    1
                } else {
                    written[j as usize]
                })
            });
            let saves = u64::from(uses[k].saturating_sub(1)).saturating_mul(written[k] - 1);
            named[k] = matches!(nodes[k], Node::Con(..))
                && k != root
                && ty[k] < UNTYPED
                && (saves >= WORTH_A_NAME || written[k] > LARGEST_BODY);
        }
        // ---- what is written after all: the root's definition, and whatever a written definition
        // names in its body or in its signature
        let signature = |k: usize| if k == root { root_ty } else { ty[k] } as usize;
        let mut reached = vec![false; n];
        reached[root] = true;
        let mut whole: u64 = 0;
        for k in (0..n).rev() {
            if !reached[k] {
                continue;
            }
            nodes[k]
                .kids()
                .iter()
                .for_each(|&j| reached[j as usize] = true);
            if named[k] || k == root {
                reached[signature(k)] = true;
                whole = whole
                    .saturating_add(written[k])
                    .saturating_add(written[signature(k)]);
            }
        }
        let values = in_value.iter().filter(|v| **v).count();
        if whole > LARGEST_TEXT {
            return refuse(format!(
                "the text would have over {} million nodes (the value has {values} as a graph); either the value or its type is that large, or the sharing lies in values that have no one type that can be written, which are written out at every use",
                LARGEST_TEXT / 1_000_000
            ));
        }
        // ---- the kernel's word that this is the value, at this type
        let region = globals.terms().scratch_unless_open();
        let term = || term_of(globals.terms(), &nodes, root, root_ty);
        let term = antt_terms::store::catch_resource_limit(term).map_err(failed)?;
        crate::session::confirmed(globals, d, term, "its normal form")
            .map_err(NotShared::Kernel)?;
        drop(region);
        // ---- the names
        let mut names = Names {
            checked: self,
            around: (self.table.around.as_ref())
                .map(|around| [false, true].map(|importing_it| around.beside(importing_it))),
            src,
            stack,
            modules: (self.modules.iter().map(|m| m.name.as_str()))
                .chain(self.module.as_deref())
                .collect(),
            declared: Map::default(),
            exports: BTreeMap::new(),
            imports: BTreeMap::new(),
            qualifiers: BTreeMap::new(),
        };
        // which arguments of a constructor or a sort are implicit, under what names
        let mut implicit: Map<KernelRef, &[Option<ImplicitBinder>]> = Map::default();
        for (_, row) in self.table.rows() {
            let name = crate::elab::in_its_block(&row.name, row.kind);
            let parts = crate::elab::parts_of(name);
            let of_a_core_text = crate::session::may_be_a_native_childs(row.site.file)
                && row.site.span.start == row.site.span.end;
            for word in parts.chain([name]).filter(|_| !of_a_core_text) {
                *names.declared.entry(word).or_insert(0) += 1;
            }
            if matches!(row.kernel, KernelRef::Con(_) | KernelRef::Sort(_)) {
                implicit.insert(row.kernel, &row.telescope);
            }
        }
        // (the prelude's names are written behind `Prim`)
        *(names.declared.entry(crate::session::PRIM_MODULE_NAME)).or_insert(0) += 1;
        let mut heads: Map<KernelRef, String> = Map::default();
        // ---- the text
        let spelled = crate::names::spelled(name);
        let own = match antt_text::names::made_last(&spelled) {
            Some(_) => "shared",
            None => spelled.rsplit('.').next().unwrap_or(&spelled),
        };
        // (a name with a hole is an operator's, and so would be any name made from it)
        let mut stem = match own.contains(antt_text::atoms::HOLE) {
            true => "shared·".to_string(),
            false => format!("{own}·"),
        };
        while (self.table.rows()).any(|(_, row)| row.name.starts_with(&stem)) {
            stem.push('·');
        }
        let called = |k: usize| crate::names::written(&format!("{stem}{k}")).into_owned();
        let mut text = String::new();
        let mut definitions = 0;
        // what is still to be written of the line in hand, last first
        enum Todo<'t> {
            /// a node; whether it stands as an argument; whether its own definition is being written
            Node(u32, bool, bool),
            Text(&'t str),
            /// ` {x = ` or ` ⦃x = `, for the argument of this binder
            Open(&'t ImplicitBinder),
            /// the closer of such a group
            Close(&'t ImplicitBinder),
        }
        for k in 0..n {
            if !(reached[k] && (named[k] || k == root)) {
                continue;
            }
            definitions += 1;
            let sort = signature(k) as u32;
            let head = match k == root {
                true => crate::names::written(own).into_owned(),
                false => called(k),
            };
            // (the value itself is for whoever takes the text for a module; the definitions that it is made of are not.
            // Each unfolds everywhere: the text stands for one value, and `refl` shows that it is that value)
            let mark = if k == root { "abbrev pub " } else { "abbrev " };
            let _ = write!(text, "\n{mark}{head} : ");
            let mut todo = vec![
                Todo::Text("\n"),
                Todo::Node(k as u32, false, true),
                Todo::Text(" = "),
                Todo::Text(&head),
                Todo::Text("\n"),
                Todo::Node(sort, false, false),
            ];
            while let Some(t) = todo.pop() {
                let (j, as_argument, defined) = match t {
                    Todo::Text(s) => {
                        text.push_str(s);
                        continue;
                    }
                    // (The text is read back. `{-` opens a comment and `{!` a probe, `-}` and `!}` close them, and a name may begin
                    // or end so: a space keeps each brace from such a character, as in `crate::names::braces`)
                    Todo::Open(field) => {
                        let name = crate::names::written(&field.name);
                        text.push(' ');
                        text.push_str(crate::names::bracket_pair(field.instance, &name).0);
                        text.push_str(&name);
                        text.push_str(" = ");
                        continue;
                    }
                    Todo::Close(field) => {
                        let apart =
                            text.ends_with(antt_text::show::close_brace_needs_a_space_after);
                        text.push_str(match (field.instance, apart) {
                            (true, _) => "⦄",
                            (false, true) => " }",
                            (false, false) => "}",
                        });
                        continue;
                    }
                    Todo::Node(j, a, d) => (j as usize, a, d),
                };
                if named[j] && !defined {
                    text.push_str(&called(j));
                    continue;
                }
                let (item, levels, kids) = match &nodes[j] {
                    Node::Lit(t) => {
                        let home = antt_text::show::Home::default();
                        let lit = crate::session::printed(
                            globals,
                            stack,
                            crate::session::Reader::At(&home),
                            Vec::new(),
                            *t,
                        );
                        text.push_str(&lit.map_err(|limit| {
                            NotShared::Kernel(antt_text::session::not_printed(
                                "its normal form",
                                limit,
                            ))
                        })?);
                        continue;
                    }
                    Node::Con(c, kids) => (KernelRef::Con(*c), &[][..], kids),
                    Node::Sort(s, levels, kids) => (KernelRef::Sort(*s), &**levels, kids),
                };
                if !heads.contains_key(&item) {
                    let w = match item {
                        KernelRef::Con(c) => names
                            .write_constructor(globals.data(c.data).expect("declared"), c.con)?,
                        KernelRef::Sort(s) => names.write(
                            &globals.data(s.data).expect("declared").sorts[s.sort as usize].name,
                        )?,
                        _ => unreachable!("a node is a constructor's or a sort's"),
                    };
                    heads.insert(item, w);
                }
                if as_argument && !(kids.is_empty() && levels.is_empty()) {
                    text.push('(');
                    todo.push(Todo::Text(")"));
                }
                text.push_str(&heads[&item]);
                if !levels.is_empty() {
                    let levels = Vec::from_iter(levels.iter().map(Level::to_string));
                    text.push(' ');
                    text.push_str(&crate::names::braces(levels.join(", ")));
                }
                let hidden = implicit.get(&item);
                for (i, &kid) in kids.iter().enumerate().rev() {
                    match hidden.and_then(|h| h.get(i)) {
                        // (an implicit argument is given by its name)
                        Some(Some(field)) => {
                            todo.push(Todo::Close(field));
                            todo.push(Todo::Node(kid, false, false));
                            todo.push(Todo::Open(field));
                        }
                        _ => {
                            todo.push(Todo::Node(kid, true, false));
                            todo.push(Todo::Text(" "));
                        }
                    }
                }
            }
        }
        let mut imports = String::new();
        let write = crate::names::written;
        let path = |m| self.table.home.mounts.written(m);
        // (a name of the text hides a library of its spelling)
        let from = |m: &str| {
            let library = antt_text::show::first_name(m);
            let mut brought = (names.imports.values().flatten().copied())
                .chain(names.qualifiers.values().map(String::as_str));
            match library == own || brought.any(|name| name == library) {
                true => crate::names::written_behind_package(m),
                false => write(m).into_owned(),
            }
        };
        for (m, q) in &names.qualifiers {
            let m = &*path(m);
            let _ = match m.rsplit('.').next() == Some(q.as_str()) {
                true => writeln!(imports, "use {}", from(m)),
                false => writeln!(imports, "use {} as {}", from(m), write(q)),
            };
        }
        for (m, using) in &names.imports {
            let line = crate::message::Import {
                names: using.iter().map(|b| b.to_string()).collect(),
                ..crate::message::Import::module(m)
            };
            let line = line.by_the_path_as_written(&from(&path(m)));
            let _ = writeln!(imports, "{}", crate::names::use_line(&line));
        }
        Ok(Shared {
            text: imports + &text,
            nodes: values,
            definitions,
        })
    }
}
