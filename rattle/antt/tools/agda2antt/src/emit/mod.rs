// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The emitter: from the dumped definition table to antt modules.

pub mod cover;
pub mod cubical;
pub mod cx;
pub mod decl;
pub mod fold;
pub mod modules;
pub mod share;
pub mod sig;
pub mod term;
pub mod trunc;
pub mod unlift;

use crate::antt_library::{AnttLibrary, Import};
use crate::names::{HOLE, Named, Names, last};
use crate::sexp;
use crate::syntax::{self, Defn, Entry, QName, Term};
use sig::Sig;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::rc::Rc;

type R<T> = Result<T, Box<dyn std::error::Error>>;

/// The dump, decoded: every entry by name, in dump order.
pub struct Library {
    pub entries: HashMap<QName, Entry>,
    pub order: Vec<QName>,
}

impl Library {
    pub fn parse(dump: &str) -> R<Library> {
        let mut entries = HashMap::new();
        let mut order = Vec::new();
        for (lineno, line) in dump.lines().enumerate() {
            if !line.starts_with("(entry ") {
                continue;
            }
            let s = sexp::parse(line).map_err(|e| format!("dump line {}: {e}", lineno + 1))?;
            let e = syntax::entry(&s).map_err(|e| format!("dump line {}: {e}", lineno + 1))?;
            if !entries.contains_key(&e.name) {
                order.push(e.name.clone());
                entries.insert(e.name.clone(), e);
            }
        }
        Ok(Library { entries, order })
    }

    /// The names of a bounded dump's '(elsewhere ["Q.name" I H])' records: seeds of the root that
    /// belong to other files (re-exports), which 'goOwn' does not render.
    pub fn elsewhere(dump: &str) -> R<Vec<QName>> {
        let mut out = Vec::new();
        for (lineno, line) in dump.lines().enumerate() {
            if !line.starts_with("(elsewhere ") {
                continue;
            }
            let s = sexp::parse(line).map_err(|e| format!("dump line {}: {e}", lineno + 1))?;
            let sexp::Sexp::List(items) = &s else {
                continue;
            };
            if let Some(q) = items.get(1) {
                out.push(syntax::qname(q).map_err(|e| format!("dump line {}: {e}", lineno + 1))?);
            }
        }
        Ok(out)
    }

    /// Merge another dump. A later dump does not overwrite, except that its word on a function's
    /// principal argument stands where an older agda2antt's dump, read first, has none.
    pub fn merge(&mut self, other: Library) {
        for q in other.order {
            let e = &other.entries[&q];
            match self.entries.get_mut(&q) {
                Some(had) if had.principal == syntax::Principal::NotSaid => {
                    had.principal = e.principal;
                }
                Some(_) => {}
                None => {
                    self.order.push(q.clone());
                    self.entries.insert(q, e.clone());
                }
            }
        }
    }
}

#[derive(Clone, Debug)]
pub struct FieldInfo {
    pub record: QName,
    pub index: usize,
}

#[derive(Clone, Debug)]
pub struct RecordInfo {
    pub fields: Vec<QName>,
    pub npars: usize,
}

/// What stands for a dot in a module's alias: an alias is one undotted name for antt, and this
/// mark (U+22C5) is not antt's dot.
pub const ALIAS_DOT: &str = "⋅";

/// The name under which a module is brought in wherever one of its names is written qualified:
/// 'use L.A.B.C as A⋅B⋅C', then 'A⋅B⋅C.x'. antt's 'use L.A.B.C' brings the last part alone, 'C', and a
/// module has one thing under one name: two modules '….Base' would clash with each other, and 'C'
/// with whatever else is spelled so. The whole name is unique, and it does not depend on what
/// else the file brings in, which is not known yet where a mention is written. A module of one
/// part gets the mark at its end: it may declare something of its own name ('use L.Shelf.{Shelf}').
pub fn alias_of(module: &str) -> String {
    match module.contains('.') {
        true => module.replace('.', ALIAS_DOT),
        false => format!("{module}{ALIAS_DOT}"),
    }
}

/// What 'text' writes before a word's first dot: the aliases that it goes through are among these.
fn before_a_dot<'t>(text: &'t str, out: &mut BTreeSet<&'t str>) {
    let words = text.split(|c: char| c.is_whitespace() || "(){}[],;@".contains(c));
    out.extend(words.filter_map(|word| Some(word.split_once('.')?.0)));
}

/// What one emitted declaration produced.
pub struct Decl {
    pub name: QName,
    pub text: String,
    /// which of the converter's rewritings its rendering went through ('Emitter::fired')
    pub paths: BTreeSet<&'static str>,
    /// a hand-written override stands in its place
    pub overridden: bool,
    pub holes: Vec<String>,
    /// could not even be stated (its type did not translate): emitted as a comment only
    pub skipped: Option<String>,
    /// names its clauses' pattern variables were printed under (those the printers recorded)
    pub pattern_vars: BTreeSet<String>,
}

pub struct Emitter<'a> {
    pub lib: &'a Library,
    pub names: &'a Names,
    pub fields: HashMap<QName, FieldInfo>,
    pub records: HashMap<QName, RecordInfo>,
    /// data constructor → (data type, number of parameters)
    pub ctors: HashMap<QName, (QName, usize)>,
    pub force_explicit: bool,
    /// --qualified-labels: a field's label is written with its record's module and name before
    /// it, so that a label alone says which record it belongs to (term.rs field_local)
    pub qualified_labels: bool,
    sigs: RefCell<HashMap<QName, Rc<Sig>>>,
    /// accumulators for the declaration being emitted
    pub refs: RefCell<BTreeSet<QName>>,
    pub holes: RefCell<Vec<String>>,
    /// names pattern variables were printed under, as far as the printers record them (decl.rs
    /// pattern, the cases of an inline pattern-matching λ in term.rs, the left-hand sides the
    /// emitter writes itself; checked against the constructors the module ends up with in
    /// scope, emit_module)
    pub pattern_vars: RefCell<BTreeSet<String>>,
    /// the dotted name of the hand-written support module (PathP, ◌≡◌, the interval fillers)
    /// that generated modules import from (main.rs sets it from --support)
    pub support_module: String,
    /// library (shim) names used, e.g. "rev", "PathP": imported from the support module
    /// (Emitter::support_ex records them as it writes them)
    pub support: RefCell<BTreeSet<&'static str>>,
    /// names used from the hub-and-spoke support module (trunc.rs)
    pub support2: RefCell<BTreeSet<&'static str>>,
    /// hub/spoke-rewritten data types the declaration being emitted pattern-matches on: their
    /// generated constructors hub/spoke must be imported with them
    pub elim_on: RefCell<HashSet<QName>>,
    /// while printing a data declaration: its own sort takes no level arguments inside it
    pub current_data: RefCell<Option<QName>>,
    /// the definition decl::emit is printing (term.rs fold_refl_composite unfolds rather than
    /// folds inside the two definitions a fold would make self-referential)
    pub current_def: RefCell<Option<QName>>,
    /// every name that gets an antt declaration (units, their constructors and fields)
    pub emitted: HashSet<QName>,
    /// the local names the module being emitted declares
    pub current_locals: RefCell<HashSet<String>>,
    /// the names the emitter has invented so far while rendering the declaration at hand (its
    /// helper definitions, a where block's names), with whether each is a definition of the
    /// module's top level. Every invention is written into them and checked against them, so
    /// that it does not matter which of two inventions happens first ('invent'). A
    /// definition's name is checked against all of them; a where block's names only against
    /// the top-level ones, since two where blocks of one declaration may share names. Emptied
    /// at each rendering of a function (decl::emit; nothing is invented for another kind of
    /// declaration) and rolled back with an abandoned rendering (fold.rs Snapshot); the
    /// top-level ones join 'current_locals' when the function is done.
    pub invented: RefCell<BTreeMap<String, bool>>,
    /// the rewritings the declaration at hand went through so far, by short tags ('fired'):
    /// what emit-names.tsv's sixth column says of it. Rolled back with an abandoned rendering.
    pub paths: RefCell<BTreeSet<&'static str>>,
    /// the definitions whose argument lists the uncurry pass and the with pass changed
    /// (main.rs sets them from the passes' reports)
    pub uncurried: HashSet<QName>,
    pub with_reordered: HashSet<QName>,
    /// (src/passed.rs) the helpers whose calls of their parent are passed to them
    pub calls_passed_in: HashSet<QName>,
    /// the functions whose clause does not line up with their type and that dropped.rs could not
    /// rewrite, with the reason: printed as holes
    pub clause_refused: HashMap<QName, String>,
    /// imported names that must be written qualified in the module being emitted because two
    /// imported modules (or an import and the support module) spell them alike
    pub qualify: RefCell<HashSet<QName>>,
    /// the named modules (modules.rs) that the module being emitted writes by their last names, 'S.x'
    short_modules: RefCell<HashSet<String>>,
    /// the declarations that overrides leave out (modules.rs)
    pub dropped: HashSet<QName>,
    /// hand-written replacements: overrides/<Module>/<local>.antt
    pub overrides: Option<std::path::PathBuf>,
    /// what every generated module says of itself under its first line: what it was made from
    /// and how to regenerate it
    pub provenance: String,
    /// while translating the fields of a copattern definition g as where-bound 'self-f'
    /// definitions (decl.rs copattern_fields): g's name and the printed patterns of the explicit
    /// arguments its left-hand side binds — so that 'R.f (g x̄)' inside a later field (Agda
    /// allows it; the projection reduces) is spelled 'self-f' instead of a reference to the
    /// definition being defined
    pub self_record: RefCell<Option<SelfRecord>>,
    /// while translating the cases of a function rewritten to one 'elim' (decl.rs trunc_elim):
    /// the function, and for each recursive field of the case's constructor the name of its
    /// induction hypothesis — a recursive call through that field becomes the hypothesis
    pub rec_hyps: RefCell<Option<RecHyps>>,
    /// the type the term being rendered is checked against, when an enclosing construct states
    /// it (an hcomp's/hfill's type argument, for its tubes and cap), with the context depth it
    /// was captured at — so a constructor applied at an interval expression can annotate its
    /// filler with the real type ('rev {A = Pushout f g} …') instead of the constructor's own
    /// unknown parameters ('Pushout _ _', which antt cannot always solve)
    pub expected: RefCell<Option<(Rc<Term>, usize)>>,
    /// overrides found but not applied because their signature went stale (emit fails then)
    pub stale_overrides: std::cell::Cell<usize>,
    /// (unlift.rs) plan_infinitary's plans, by function
    pub plans: RefCell<HashMap<QName, unlift::Plan>>,
    /// for members of cycles that stay holes, why
    pub cycle_reason: RefCell<HashMap<QName, String>>,
    /// (src/passed.rs) a function whose helpers call it and could not be rewritten, and why
    pub declined: HashMap<QName, String>,
    /// (fold.rs) the function declaration being rendered and the pattern λs folded into
    /// private definitions for it so far
    pub fold: RefCell<fold::State>,
}

pub const SIGMA: &str = "Agda.Builtin.Sigma.Σ";

/// The line that opens each generated declaration block (followed by the declaration's name).
pub const MARKER: &str = "-- @generated ";

/// The copattern definition being emitted with a where block (see 'self_record'): its name and,
/// for each explicit argument its left-hand side binds, that argument's printed pattern — None
/// for a level argument, which is not compared.
#[derive(Clone)]
pub struct SelfRecord {
    pub g: QName,
    pub args: Vec<Option<String>>,
    /// what the where block's names begin with: `self-` or a primed `self'-`; empty until
    /// decl.rs copattern_fields sets it
    pub prefix: String,
}

/// For Emitter::rec_hyps (see there): the function being rewritten, the position of the
/// eliminated argument (arguments and clause patterns both follow the type's telescope, hidden
/// ones included), the variable names its other arguments must be for a call to be the
/// hypothesis (None = not checked: a dot pattern there), and field-variable name ↦ hypothesis
/// name; 'used' collects the hypotheses a case body actually reached, so only those are bound.
/// Comparing locals by NAME is sound because every term-level local of one Cx comes from
/// Cx::fresh (distinct from all live names and the taboo set, which holds the forced prefix
/// names and the hypothesis names), and the one place a binder REUSES a name — a pattern-λ
/// applied to plain variables takes their names for its own telescope (term.rs pat_lam) — the
/// two denote the same value.
pub struct RecHyps {
    pub f: QName,
    pub k: usize,
    pub expect: Vec<Option<String>>,
    pub hyps: std::collections::HashMap<String, String>,
    pub used: HashSet<String>,
    /// the motive takes the arguments after position k too: a call's are not checked there and
    /// are passed on to the hypothesis
    pub later: bool,
}

impl<'a> Emitter<'a> {
    pub fn new(lib: &'a Library, names: &'a Names, force_explicit: bool) -> Emitter<'a> {
        let mut fields: HashMap<QName, FieldInfo> = HashMap::new();
        let mut records = HashMap::new();
        let mut ctors: HashMap<QName, (QName, usize)> = HashMap::new();
        // A constructor or a field belongs to ONE type, and two types can list it: a
        // module-application copy left as Agda shows it can list the ORIGINAL's constructors. The
        // owner is, for a constructor, the type its own 'data-cons' entry names, when that type has
        // an entry (always, in a whole set of dumps); failing that, and for a field, the type of
        // the member's own file ('module_hash') under whose name the member is named (fields, and
        // an original data type's constructors; a record's named constructor and a copied one are
        // told by their entries alone). Where no lister owns a member the first one keeps it, but a
        // member with no entry (its file's dump is missing) only if it is of the lister's file:
        // otherwise it is unknown and a use of it prints as a hole. The map's second part, the
        // number of parameters, is what the emitter's own reduction of a pattern λ, the printing of
        // a constructor term and the splitting of clauses drop from a constructor's arguments: a
        // copy's number there gives a wrong value in clean text, and a copy as owner makes every
        // use import the copy's module, which can close an import cycle.
        let owns = |owner: &QName, member: &QName| -> bool {
            match lib.entries.get(member).map(|e| &e.defn) {
                Some(Defn::DataCons { data, .. }) if lib.entries.contains_key(data) => {
                    data == owner
                }
                _ => {
                    member.module_hash == owner.module_hash
                        && member.text.starts_with(&format!("{}.", owner.text))
                }
            }
        };
        let may_keep = |lister: &QName, member: &QName| -> bool {
            lib.entries.contains_key(member) || member.module_hash == lister.module_hash
        };
        for q in &lib.order {
            let e = &lib.entries[q];
            match &e.defn {
                Defn::Record { con, fields: fs } => {
                    let npars = pi_arity(&e.ty);
                    for (i, f) in fs.iter().enumerate() {
                        if !may_keep(q, &f.value)
                            || (fields.contains_key(&f.value) && !owns(q, &f.value))
                        {
                            continue;
                        }
                        fields.insert(
                            f.value.clone(),
                            FieldInfo {
                                record: q.clone(),
                                index: i,
                            },
                        );
                    }
                    records.insert(
                        q.clone(),
                        RecordInfo {
                            fields: fs.iter().map(|f| f.value.clone()).collect(),
                            npars,
                        },
                    );
                    if may_keep(q, con) && (!ctors.contains_key(con) || owns(q, con)) {
                        ctors.insert(con.clone(), (q.clone(), npars));
                    }
                }
                Defn::Data { pars, cons } => {
                    for c in cons {
                        if may_keep(q, c) && (!ctors.contains_key(c) || owns(q, c)) {
                            ctors.insert(c.clone(), (q.clone(), *pars));
                        }
                    }
                }
                _ => {}
            }
        }
        let mut em = Emitter {
            lib,
            names,
            fields,
            records,
            ctors,
            force_explicit,
            qualified_labels: false,
            sigs: RefCell::new(HashMap::new()),
            refs: RefCell::new(BTreeSet::new()),
            holes: RefCell::new(Vec::new()),
            pattern_vars: RefCell::new(BTreeSet::new()),
            support_module: "Cubical.Core.Everything".to_string(),
            support: RefCell::new(BTreeSet::new()),
            support2: RefCell::new(BTreeSet::new()),
            elim_on: RefCell::new(HashSet::new()),
            current_data: RefCell::new(None),
            current_def: RefCell::new(None),
            emitted: HashSet::new(),
            current_locals: RefCell::new(HashSet::new()),
            invented: RefCell::new(BTreeMap::new()),
            paths: RefCell::new(BTreeSet::new()),
            uncurried: HashSet::new(),
            with_reordered: HashSet::new(),
            calls_passed_in: HashSet::new(),
            clause_refused: HashMap::new(),
            qualify: RefCell::new(HashSet::new()),
            short_modules: RefCell::new(HashSet::new()),
            dropped: HashSet::new(),
            overrides: None,
            provenance: String::new(),
            stale_overrides: std::cell::Cell::new(0),
            self_record: RefCell::new(None),
            rec_hyps: RefCell::new(None),
            expected: RefCell::new(None),
            plans: RefCell::new(HashMap::new()),
            cycle_reason: RefCell::new(HashMap::new()),
            declined: HashMap::new(),
            fold: RefCell::new(fold::State::default()),
        };
        let mut emitted = HashSet::new();
        for q in &lib.order {
            let e = &lib.entries[q];
            let unit = matches!(
                e.defn,
                Defn::Function(_) | Defn::Axiom | Defn::Data { .. } | Defn::Record { .. }
            ) && !term::is_builtin(q)
                && !em.is_face_function(q)
                && !em.is_interval_function(q)
                && !em.is_level_function(q);
            if unit {
                emitted.insert(q.clone());
                // (a listed member that no type keeps, above, is emitted by nothing: a use of it
                // is then a hole, "not in the dump", like any name without a definition here)
                match &e.defn {
                    Defn::Data { cons, .. } => {
                        emitted.extend(cons.iter().filter(|c| em.ctors.contains_key(*c)).cloned())
                    }
                    Defn::Record { con, fields } => {
                        if em.ctors.contains_key(con) {
                            emitted.insert(con.clone());
                        }
                        emitted.extend(
                            fields
                                .iter()
                                .filter(|f| em.fields.contains_key(&f.value))
                                .map(|f| f.value.clone()),
                        );
                    }
                    _ => {}
                }
            }
        }
        em.emitted = emitted;
        em
    }

    pub fn entry(&self, q: &QName) -> Option<&Entry> {
        self.lib.entries.get(q)
    }

    /// How many of the data type q's leading Agda parameters stay parameters. One stays if, wherever q
    /// occurs in a constructor's type, its argument there is that parameter's own variable, and the
    /// same holds of all before it. 'all : Fm (σ ∷ Γ) → Fm Γ' has something else. Agda allows that in
    /// a constructor's arguments, antt nowhere, so that parameter and all after it are printed as
    /// indices (README, "Translation rules"). All stay if antt's text has no place for something of
    /// the type (see the comment before the return). 0 for what is no data type.
    pub fn uniform_pars(&self, q: &QName) -> usize {
        let Some(e) = self.entry(q) else { return 0 };
        let Defn::Data { pars, cons } = &e.defn else {
            return 0;
        };
        // (which of the parameters are levels; 'left_out': see below)
        let mut level = Vec::new();
        let mut left_out = false;
        let mut ty = &e.ty;
        while let (true, Term::Pi(a, _, b)) = (level.len() < *pars, &**ty) {
            let is_level = sig::is_def(&a.value, sig::LEVEL);
            level.push(is_level);
            left_out |= !a.info.relevant || !a.info.omega || (!is_level && not_printed(&a.value));
            ty = b;
        }
        level.resize(*pars, false);
        // ('ty' is now what stands after the parameters: the indices and the sort)
        left_out |= not_printed(ty);
        let mut uniform = *pars;
        for c in cons {
            let Some(ce) = self.entry(c) else { continue };
            // (the constructor's type quantifies the parameters first)
            let mut ty = &ce.ty;
            for _ in 0..*pars {
                let Term::Pi(_, _, b) = &**ty else { break };
                ty = b;
            }
            same_parameters(q, *pars, ty, 0, &mut uniform);
            left_out |= not_printed(ty) || matches!(ce.defn, Defn::DataCons { erased: true, .. });
        }
        // antt's text has no place for some things. Levels are printed only in front of the binders, and
        // no level argument inside the declaration: so not a level after the colon or among a
        // constructor's arguments, nor what stands at a level's place where the type occurs. Nor the
        // mark of a binder, irrelevant or erased, or of an erased constructor. Each is printed as a
        // hole (README, "WHAT HAS NO PLACE IN ANTT'S TEXT IS A HOLE"), and a type that has one keeps all its
        // parameters: there is no use in an index form that antt refuses.
        // (Under --erasure Agda itself marks a constructor's parameters erased, which are skipped
        // above; a mark on an ARGUMENT, 'Ir n' with 'Ir : .ℕ → Set', is not looked at.)
        // (A level that varies is itself at or after the first parameter that does.)
        if left_out || level[uniform..].contains(&true) {
            return *pars;
        }
        uniform
    }

    /// The signature of a defined name (cached).
    pub fn sig(&self, q: &QName) -> Option<Rc<Sig>> {
        if let Some(s) = self.sigs.borrow().get(q) {
            return Some(s.clone());
        }
        let e = self.entry(q)?;
        let mut s = sig::compute(&e.ty, &self.lib.entries, self.force_explicit);
        // Every index is written explicit, in the declaration and, since every use is printed by
        // this signature, at every use. This tool does not yet use antt's implicit
        // indices.
        if let Defn::Data { .. } = &e.defn {
            for b in s.binders.iter_mut().skip(self.uniform_pars(q)) {
                if b.slot == sig::Slot::Implicit {
                    b.slot = sig::Slot::Explicit;
                }
            }
        }
        let s = Rc::new(s);
        self.sigs.borrow_mut().insert(q.clone(), s.clone());
        Some(s)
    }

    /// q's signature with its declared result type unfolded (unfold_once, at most eight steps)
    /// only as far as needed to show 'want' binders: 'Cmp A → Cmp (List A)' gains the two binders
    /// of 'Cmp (List A)', which q's clauses may match too; the declared signature where that
    /// already has as many; fewer than 'want' where the result type cannot be unfolded that far.
    /// Callers may rely on its binder types, its binder count and its Level and Dropped slots;
    /// Implicit/Explicit can differ from sig(), which q is printed with.
    pub fn sig_unfolded(&self, q: &QName, want: usize) -> Option<Rc<Sig>> {
        use crate::syntax::Term;
        let declared = self.sig(q)?;
        if want <= declared.binders.len() {
            return Some(declared);
        }
        let e = self.entry(q)?;
        let mut doms: Vec<(crate::syntax::Arg<Rc<Term>>, String)> = Vec::new();
        let mut cur: Rc<Term> = e.ty.clone();
        let mut fuel = 8;
        // stops at 'want' binders, or at the first result that is neither a function type nor a
        // definition unfold_once can open
        while doms.len() < want {
            match &*cur {
                Term::Pi(a, x, b) => {
                    doms.push((a.clone(), x.clone()));
                    cur = b.clone();
                }
                Term::Def(g, args) if fuel > 0 => match self.unfold_once(g, args) {
                    Some(t @ (Term::Pi(..) | Term::Def(..))) => {
                        fuel -= 1;
                        cur = Rc::new(t);
                    }
                    _ => break,
                },
                _ => break,
            }
        }
        if doms.len() <= declared.binders.len() {
            return Some(declared);
        }
        // slots are computed on the whole type; what follows the collected binders (the result
        // type may go on as a function type) is the result
        let n = doms.len();
        let tail = cur.clone();
        let ty = doms
            .into_iter()
            .rev()
            .fold(cur, |cod, (a, x)| Rc::new(Term::Pi(a, x, cod)));
        let mut s = sig::compute(&ty, &self.lib.entries, self.force_explicit);
        s.binders.truncate(n);
        s.result = tail;
        Some(Rc::new(s))
    }

    /// Record a hole and return the placeholder expression.
    pub fn hole(&self, why: impl Into<String>) -> crate::antt::Ex {
        let why = why.into();
        self.holes.borrow_mut().push(why.clone());
        crate::antt::Ex::Hole(why)
    }

    /// Note a reference to a named definition (for the import lists) and return its antt
    /// spelling from module 'from'.
    pub fn refer(&self, q: &QName, from: &str) -> String {
        self.refs.borrow_mut().insert(q.clone());
        match self.names.get(q) {
            Some(n) => {
                // an imported name spelled like one of this module's own, or like another
                // import's, is used qualified
                if !self.names.stands_in(n, from)
                    && (self.current_locals.borrow().contains(&n.local) || self.never_bare(q))
                {
                    self.qualified(self.names.path_from(n, from), &n.local)
                } else {
                    n.local.clone()
                }
            }
            None => format!("‹{}›", q.text),
        }
    }

    /// Is the imported name 'q' written qualified all through the module being emitted?
    fn never_bare(&self, q: &QName) -> bool {
        self.qualify.borrow().contains(q)
            || (self.names.get(q)).is_some_and(|n| self.names.behind_its_module(n))
    }

    /// The whole path, which no nearer name hides and which needs no 'use' line.
    fn whole_path(&self, module: &str, local: &str) -> String {
        format!("package.{}.{module}.{local}", self.names.library)
    }

    /// 'local' of 'module' written qualified: through the module's alias ([`alias_of`]). A
    /// qualified name inside a hand-written override's text is the author's to write so too: antt
    /// allows one name for a module in a file. A named module of an Agda file goes by its last name, where that is free.
    pub fn qualified(&self, module: &str, local: &str) -> String {
        match self.names.named_module(module) {
            Some(m) if self.short_modules.borrow().contains(m) => format!("{}.{local}", last(m)),
            Some(_) => self.whole_path(module, local),
            None => format!("{}.{local}", self.alias(module)),
        }
    }

    /// (A file's private module has the file's alias: no module names both.)
    fn alias(&self, module: &str) -> String {
        self.names.spellings.alias(self.names.found_in(module))
    }

    /// As 'refer', from inside a term: an imported name that a binder in scope shadows is
    /// spelled qualified (through the module's alias) so the binder cannot
    /// capture it. One of the module's OWN
    /// names that a nearer name of the output's term scope shadows (a name in Cx::reserved, or
    /// a local that is a term binder) is written by its whole path. For a name that is being declared antt reads no such
    /// path: the result is then "?", antt's hole, and a
    /// reason is pushed onto 'holes'. Callers that only want the reference noted use 'refer'.
    pub fn refer_in(&self, q: &QName, from: &str, cx: &cx::Cx) -> String {
        let s = self.refer(q, from);
        let hidden =
            |name: &str| cx.locals.iter().any(|l| l.name == name) || cx.reserved.contains(name);
        match self.names.get(q) {
            // (refer already qualified it when it clashes with one of the module's own names)
            Some(n) if !self.names.stands_in(n, from) => {
                let path = self.names.path_from(n, from);
                let s = match s == n.local && hidden(&s) {
                    true => self.qualified(path, &n.local),
                    false => s,
                };
                match s.split_once('.') {
                    Some((module, _)) if hidden(module) => self.whole_path(path, &n.local),
                    _ => s,
                }
            }
            Some(Named { module, local, .. }) => {
                // what in the OUTPUT's term scope is spelled like it and is nearer: a reserved
                // name, or a local that is a term binder there (levels are another namespace
                // for antt; 'self' and an IsOne proof are never written)
                let nearer = if cx.reserved.contains(local) {
                    Some(
                        "a name the converter has in scope there (a field of the record being declared, or a hypothesis it names)",
                    )
                } else if cx.locals.iter().any(|l| {
                    l.name == *local
                        && matches!(l.kind, cx::LocalKind::Term(_) | cx::LocalKind::Dim)
                }) {
                    Some("a hidden argument, whose name is a label and cannot be changed")
                } else {
                    None
                };
                let Some(nearer) = nearer else {
                    return s;
                };
                if self.current_def.borrow().as_ref() != Some(&unit_of(self, q)) {
                    return self.whole_path(module, local);
                }
                let why = format!(
                    "{} prints as '{local}' here, and so does {nearer}; antt would read the latter, and it has no qualified name for what is being declared. Rename one of them in the Agda source.",
                    q.text
                );
                // (once per declaration, however often the name occurs)
                let mut holes = self.holes.borrow_mut();
                if !holes.contains(&why) {
                    holes.push(why);
                }
                "?".into()
            }
            None => s,
        }
    }

    /// Notes that the declaration at hand went through the rewriting 'tag' (one of the tags
    /// that tools/agda2antt/README.md lists for emit-names.tsv).
    pub fn fired(&self, tag: &'static str) {
        self.paths.borrow_mut().insert(tag);
    }

    /// Is 'name' already the spelling of something that the text of the declaration at hand
    /// could mean? One of the module's own names ('taboo': emit_module's set, or a context's
    /// widening of it; 'current_locals': the same names and the helpers made for the
    /// declarations emitted so far), a definition in the dumps given to the run, which is all
    /// that an import can bring
    /// (Names::any_spelled), or a name invented so far for this declaration (a helper's or a
    /// where block's).
    pub fn name_taken(&self, name: &str, taboo: &HashSet<String>) -> bool {
        self.taken(name, taboo, false)
    }

    /// 'name_taken'; with 'top_level_only', a name invented for a where block does not count
    /// (what 'invent_family' asks).
    fn taken(&self, name: &str, taboo: &HashSet<String>, top_level_only: bool) -> bool {
        taboo.contains(name)
            || self.current_locals.borrow().contains(name)
            || self.names.any_spelled(name)
            || self
                .invented
                .borrow()
                .get(name)
                .is_some_and(|top_level| *top_level || !top_level_only)
    }

    /// A name for something the emitter makes itself: the first of 'candidates' that is not
    /// taken ('name_taken'), noted in 'invented' so that the next invention sees it.
    /// 'top_level': it names a definition printed at the module's top level. The names of the
    /// helper definitions (a folded λ's, a split's, a pointwise function's) and of a copattern
    /// definition's where block come from here. Each holds a '-', so no binder made from an
    /// Agda variable's name can be spelled like one (names.rs sanitize_binder). (The
    /// constructors hub and spoke of a rewritten truncation are fixed spellings, not
    /// inventions: trunc.rs.)
    pub fn invent(
        &self,
        mut candidates: impl Iterator<Item = String>,
        taboo: &HashSet<String>,
        top_level: bool,
    ) -> String {
        let name = candidates
            .find(|c| !self.name_taken(c, taboo))
            .expect("the candidates do not run out");
        self.invented.borrow_mut().insert(name.clone(), top_level);
        name
    }

    /// The names 'word-m' for every 'm' of 'members', where 'word' is the first of 'words' for
    /// which none of them is taken: for a where block that names its members by one word (a
    /// copattern definition's 'self-f'). All are noted in 'invented' (not as top-level
    /// definitions). Returns the prefix 'word-'.
    pub fn invent_family(
        &self,
        mut words: impl Iterator<Item = String>,
        members: &[String],
        taboo: &HashSet<String>,
    ) -> String {
        // Another where block of the same declaration may use the same names, so of the
        // inventions only a top-level one counts here. That rests on where blocks never
        // nesting: two of one declaration stand under different clauses, neither in scope in
        // the other (a field that projects again is written as a literal: decl.rs).
        let word = words
            .find(|w| {
                members
                    .iter()
                    .all(|m| !self.taken(&format!("{w}-{m}"), taboo, true))
            })
            .expect("the candidates do not run out");
        let mut invented = self.invented.borrow_mut();
        for m in members {
            invented.insert(format!("{word}-{m}"), false);
        }
        format!("{word}-")
    }

    /// `stem`, `stem'`, `stem''`, …: the candidates for a name that is primed when taken.
    pub fn primed(stem: &str) -> impl Iterator<Item = String> + '_ {
        (0..).map(move |k| format!("{stem}{}", "'".repeat(k)))
    }

    /// Could antt read the bare 'name', where 'cx' stands, as something nearer than an import?
    /// Yes where the module has a declaration of its own so spelled (a where-helper or a
    /// helper the emitter made counts; antt reads it from where it is declared on, and this
    /// says yes for the whole module), where the emitter has reserved the name (a field inside
    /// its record's declaration) and where a local is so spelled. Binders step aside from the
    /// names this is asked about (emit_module's taboo), so such a local is one that cannot be
    /// renamed: a hidden argument's label.
    fn shadowed(&self, name: &str, cx: &cx::Cx) -> bool {
        self.current_locals.borrow().contains(name)
            || cx.reserved.contains(name)
            || cx.locals.iter().any(|l| l.name == name)
    }

    /// A name of the support module (an interval filler, a path type, Σ) as it is written here,
    /// recorded for the module's import line. The using list brings it in bare; where
    /// something nearer is spelled so ('shadowed') it is written qualified, as 'refer_in'
    /// writes an import.
    pub fn support_ex(&self, name: &'static str, cx: &cx::Cx) -> crate::antt::Ex {
        self.support.borrow_mut().insert(name);
        // (the type formers aside, the support module's names are the fillers that stand for
        // Agda's De Morgan interval terms)
        if !matches!(name, "◌≡◌" | "PathP" | "Path" | "Σ") {
            self.fired("filler");
        }
        crate::antt::Ex::name(if self.shadowed(name, cx) {
            self.qualified(&self.support_module, name)
        } else {
            name.to_string()
        })
    }

    /// A name of antt's built-in module Prim ('Unit', 'tt'), which is open in every module:
    /// qualified where something nearer is spelled so ('shadowed').
    pub fn prim_ex(&self, name: &'static str, cx: &cx::Cx) -> crate::antt::Ex {
        crate::antt::Ex::name(if self.shadowed(name, cx) {
            format!("Prim.{name}")
        } else {
            name.to_string()
        })
    }

    /// Is this record constructor/type the builtin Σ (emitted structurally)?
    pub fn is_sigma(&self, record: &QName) -> bool {
        record.is(SIGMA)
    }

    /// The builtin Σ's constructor (Agda's _,_), if the library dumped it.
    pub fn sigma_con(&self) -> Option<QName> {
        self.ctors
            .iter()
            .find(|(_, (owner, _))| self.is_sigma(owner))
            .map(|(c, _)| c.clone())
    }

    /// One δ-step of a definition applied to arguments: when f is a function with exactly one
    /// clause whose patterns are variables or record-constructor patterns (read through the
    /// argument's projections — for an η-record exactly Agda's record-pattern translation; for a
    /// no-eta record harmless: a caller either asks where Agda had already reduced, or asks what
    /// antt's copy computes to, and antt's records all have η;
    /// and a projection of a constructor term ι-reduces regardless), and enough arguments are
    /// given, its body at those arguments (further arguments re-applied). None otherwise — the
    /// emitter unfolds nothing it cannot see through syntactically.
    pub fn unfold_once(&self, f: &QName, args: &[crate::syntax::Arg<Rc<Term>>]) -> Option<Term> {
        use crate::syntax::{Defn, Pattern, db};
        let e = self.lib.entries.get(f)?;
        let Defn::Function(clauses) = &e.defn else {
            return None;
        };
        let [cl] = clauses.as_slice() else {
            return None;
        };
        let body = cl.body.as_ref()?;
        let n = cl.tel.len();
        if args.len() < cl.pats.len() {
            return None;
        }
        // σ[i] = the argument standing at the pattern whose variable has index i; an η-record
        // pattern ('(A , a) →∙ (B , b) = …' matches the pairs irrefutably) instantiates its
        // variables with the argument's projections, as Agda's clause compiler does
        let mut sigma: Vec<Option<Rc<Term>>> = vec![None; n];
        fn bind(
            em: &Emitter<'_>,
            p: &Pattern,
            a: &Rc<Term>,
            sigma: &mut Vec<Option<Rc<Term>>>,
        ) -> Option<()> {
            match p {
                Pattern::Var(x) => {
                    *sigma.get_mut(*x)? = Some(a.clone());
                    Some(())
                }
                Pattern::Con(c, ps) => {
                    let (owner, npars) = em.ctors.get(c)?;
                    let rec = em.records.get(owner)?;
                    if rec.fields.len() != ps.len() {
                        return None;
                    }
                    for (f, sub) in rec.fields.iter().zip(ps) {
                        bind(
                            em,
                            &sub.value,
                            &Rc::new(projected(f, *npars, a.clone())),
                            sigma,
                        )?;
                    }
                    Some(())
                }
                _ => None,
            }
        }
        for (p, a) in cl.pats.iter().zip(args) {
            bind(self, &p.value, &a.value, &mut sigma)?;
        }
        let sigma: Vec<Rc<Term>> = sigma.into_iter().collect::<Option<_>>()?;
        let reduced = db::subst(body, 0, &sigma);
        Some(db::apply(&reduced, &args[cl.pats.len()..]))
    }

    /// One δ-step of a definition BY PATTERN MATCHING: the first clause, in Agda's source
    /// order (first match wins, as Agda's own clause compilation guarantees for the clauses it
    /// dumps), whose constructor and literal patterns the arguments match syntactically, with
    /// its pattern variables instantiated from the arguments. None when an argument a clause
    /// must inspect is not constructor-headed (the application is stuck, so no clause may be
    /// chosen), when no clause matches, or for clause shapes this matcher does not read
    /// (projection or absurd patterns). A small first-order evaluator over dump terms with two
    /// users: absurd_scrutinee (decl.rs), looking through TYPE-level definitions such as
    /// `Bool→Type* false` or `⊎Path.Cover (inl a) (inr b)` to decide what an absurd pattern
    /// eliminates, and Emitter::level, reading `ℓ-maxList (ℓ₁ ∷ … ∷ [])`; a term that needs
    /// real computation is simply not unfolded.
    pub fn unfold_match(&self, f: &QName, args: &[crate::syntax::Arg<Rc<Term>>]) -> Option<Term> {
        self.unfold_match_fuel(f, args, 8)
    }

    fn unfold_match_fuel(
        &self,
        f: &QName,
        args: &[crate::syntax::Arg<Rc<Term>>],
        fuel: usize,
    ) -> Option<Term> {
        let e = self.lib.entries.get(f)?;
        let crate::syntax::Defn::Function(clauses) = &e.defn else {
            return None;
        };
        self.match_clauses_fuel(clauses, args, fuel)
    }

    /// unfold_match on a clause list directly (an inline pattern λ
    /// applied to constructor-headed arguments ι-reduces — Agda's own reduction, which antt
    /// cannot perform on an applied un-annotated λ). A pattern λ's clause telescope binds only
    /// its patterns' variables; indices past it are the enclosing context's, which 'subst'
    /// lowers by the telescope's length, so the reduct lives where the application did.
    pub fn match_clauses(
        &self,
        clauses: &[crate::syntax::Clause],
        args: &[crate::syntax::Arg<Rc<Term>>],
    ) -> Option<Term> {
        // fuel 0: no δ-steps on the arguments — what is printed is Agda's term, reduced only
        // by the visible ι/β-step
        self.match_clauses_fuel(clauses, args, 0)
    }

    fn match_clauses_fuel(
        &self,
        clauses: &[crate::syntax::Clause],
        args: &[crate::syntax::Arg<Rc<Term>>],
        fuel: usize,
    ) -> Option<Term> {
        use crate::syntax::db;
        'clauses: for cl in clauses {
            if args.len() < cl.pats.len() {
                return None;
            }
            let mut sigma: Vec<Option<Rc<Term>>> = vec![None; cl.tel.len()];
            for (p, a) in cl.pats.iter().zip(args) {
                match match_pat(self, &p.value, &a.value, &mut sigma, fuel) {
                    M::Yes => {}
                    M::No => continue 'clauses,
                    M::Stuck => return None,
                }
            }
            let body = cl.body.as_ref()?;
            let sigma: Vec<Rc<Term>> = sigma.into_iter().collect::<Option<_>>()?;
            let reduced = db::subst(body, 0, &sigma);
            return Some(db::apply(&reduced, &args[cl.pats.len()..]));
        }
        None
    }
}

/// The outcome of matching one pattern against one term syntactically.
enum M {
    Yes,
    No,
    Stuck,
}

/// Match pattern 'p' against term 't', binding pattern variables into 'sigma' (indexed by the
/// clause telescope); 'fuel' bounds the δ-steps tried on an argument that is a definition
/// applied where a constructor or literal is wanted.
fn match_pat(
    em: &Emitter<'_>,
    p: &crate::syntax::Pattern,
    t: &Rc<Term>,
    sigma: &mut [Option<Rc<Term>>],
    fuel: usize,
) -> M {
    use crate::syntax::{Literal, Pattern};
    match p {
        Pattern::Var(x) => match sigma.get_mut(*x) {
            Some(slot) => {
                *slot = Some(t.clone());
                M::Yes
            }
            None => M::Stuck,
        },
        // a forced pattern binds nothing and constrains nothing the match must check
        Pattern::Dot(_) => M::Yes,
        // an argument that is itself a definition applied may compute to a constructor:
        // look through it the same two ways (bounded)
        Pattern::Con(..) | Pattern::Lit(_)
            if fuel > 0
                && let Term::Def(g, gargs) = &**t
                && let Some(t2) = em
                    .unfold_once(g, gargs)
                    .or_else(|| em.unfold_match_fuel(g, gargs, fuel - 1)) =>
        {
            match_pat(em, p, &Rc::new(t2), sigma, fuel - 1)
        }
        // a RECORD constructor pattern is irrefutable: against anything but a literal
        // constructor it binds its sub-patterns to the argument's projections — Agda's
        // record-pattern translation, by which 'λ { (q , α) → t } x' is 't[q := fst x,
        // α := snd x]' (printed '(x).0', '(x).1' for Σ). Agda takes that step for records with η,
        // which is nearly all of the library's, so the reduct is Agda's own normal form; for the
        // few no-η records it is not, but antt's records, nominal and structural, all have
        // definitional η (docs/surface-syntax.md "record", "Σ by ×"), so there the reduct
        // still denotes what the applied λ does. (Agda's ⊤, a record with no fields, is written
        // as Prim's 'Unit', which is one too: a 'tt' pattern reduces here as Agda reduces it.)
        Pattern::Con(c, ps)
            if !matches!(&**t, Term::Con(..))
                // (a constructor can also arrive as a Def — apply_def routes those to apply_con —
                // and a projection of a literal would not reduce in the output: leave it to the
                // literal arm)
                && !matches!(&**t, Term::Def(g, _) if em.ctors.contains_key(g))
                && let Some((owner, npars)) = em.ctors.get(c)
                && let Some(rec) = em.records.get(owner)
                && rec.fields.len() == ps.len() =>
        {
            for (f, sub) in rec.fields.iter().zip(ps) {
                let proj = Rc::new(projected(f, *npars, t.clone()));
                match match_pat(em, &sub.value, &proj, sigma, fuel) {
                    M::Yes => {}
                    other => return other,
                }
            }
            M::Yes
        }
        Pattern::Con(c, ps) => match &**t {
            Term::Con(c2, cargs) if c2 == c => {
                // a constructor term carries its type's parameters first; the pattern
                // only the proper arguments
                let Some((_, npars)) = em.ctors.get(c).map(|(o, n)| (o, *n)) else {
                    return M::Stuck;
                };
                if cargs.len() < npars + ps.len() {
                    return M::Stuck;
                }
                for (p, a) in ps.iter().zip(&cargs[npars..]) {
                    match match_pat(em, &p.value, &a.value, sigma, fuel) {
                        M::Yes => {}
                        other => return other,
                    }
                }
                M::Yes
            }
            Term::Con(..) => M::No,
            _ => M::Stuck,
        },
        Pattern::Lit(Literal::Nat(n)) => match &**t {
            Term::Lit(Literal::Nat(m)) if m == n => M::Yes,
            Term::Lit(Literal::Nat(_)) => M::No,
            _ => M::Stuck,
        },
        Pattern::Lit(_) | Pattern::Proj(_) | Pattern::Absurd(_) => M::Stuck,
    }
}

/// One step of an elimination spine: an argument, or a record projection.
enum Elim {
    App(crate::syntax::Arg<Rc<Term>>),
    Proj(QName),
}

impl Emitter<'_> {
    /// A constructor pattern of a record type (irrefutable; match_pat reads it through the
    /// projections).
    pub fn is_record_pattern(&self, p: &crate::syntax::Pattern) -> bool {
        matches!(p, crate::syntax::Pattern::Con(c, _) if self
            .ctors
            .get(c)
            .is_some_and(|(owner, _)| self.records.contains_key(owner)))
    }

    /// 't' as the definition 'g' eliminated — 'g ā .f b̄ .h …' — when it is one, with at least
    /// one projection in the spine (a plain application of g is not this function's business).
    fn own_spine(&self, g: &QName, t: &Term) -> Option<Vec<Elim>> {
        match t {
            Term::Def(f, args) if let Some(fi) = self.fields.get(f) => {
                let npars = self.records.get(&fi.record).map(|r| r.npars).unwrap_or(0);
                let recv = args.get(npars)?;
                let mut spine = self
                    .own_spine(g, &recv.value)
                    .or_else(|| match &*recv.value {
                        Term::Def(h, hargs) if h == g => {
                            Some(hargs.iter().cloned().map(Elim::App).collect())
                        }
                        _ => None,
                    })?;
                spine.push(Elim::Proj(f.clone()));
                spine.extend(args[npars + 1..].iter().cloned().map(Elim::App));
                Some(spine)
            }
            _ => None,
        }
    }

    /// Agda reduces a copattern definition eliminated as on one of its clauses' left-hand
    /// sides — 'Iso.inv (e x) y' by the clause 'Iso.inv (e x) y = t' — wherever it meets one:
    /// in the implicit arguments it infers for a sibling clause ('fiber-map-× f a c .fun z .fst
    /// .fst' standing for the 'a' that clause defines it as), in a later field using an earlier
    /// one at other arguments (a 'leftInv' by J over 'inv (e x') (fun (e x') …)'). The
    /// where-bound fields antt gets instead do not reduce that way — inside 'self-fun' a
    /// reference to 'self-fun' is recursion, and `e x'` for another x' is the whole definition
    /// again — so such redexes OF THE DEFINITION BEING EMITTED, met in the body of its clause
    /// 'cl' (whose own projection stands at 'p0'), are reduced here first, by its own clauses, and
    /// never where Agda would not: the spine is matched against each clause's patterns in source
    /// order (variables and forced patterns bind; a projection pattern wants that same
    /// projection; a constructor or literal pattern wants that constructor or literal and is
    /// stuck on anything else, which stops the search, since Agda would not look past it —
    /// conservatively so: Agda splits copattern clauses on the projection before any argument,
    /// this matcher reads left to right and then leaves the term as written), and the first
    /// clause whose whole left-hand side matches a prefix of the spine gives its right-hand
    /// side under the rest of the spine (redexes inside that right-hand side are not revisited:
    /// they print as before). One kind of redex is LEFT: the definition at
    /// the clause's own left-hand-side arguments projected at a field that comes before the
    /// clause's own — that is the where-bound 'self-f' by name (decl.rs copattern_fields), and
    /// unfolding it would only copy that field's body into every use. Bottom-up over 't' (a
    /// term under 'd' binders past the clause telescope), repeated while it applies (bounded).
    pub fn reduce_own_redexes(
        &self,
        g: &QName,
        clauses: &[crate::syntax::Clause],
        cl: &crate::syntax::Clause,
        p0: usize,
        t: &Term,
        d: usize,
    ) -> Term {
        use crate::syntax::{Arg, Pattern, Sort};
        let rec =
            |x: &Rc<Term>, d: usize| Rc::new(self.reduce_own_redexes(g, clauses, cl, p0, x, d));
        let args_rec = |args: &[Arg<Rc<Term>>]| -> Vec<Arg<Rc<Term>>> {
            args.iter()
                .map(|a| Arg {
                    info: a.info,
                    value: rec(&a.value, d),
                })
                .collect()
        };
        let t = match t {
            Term::Var(x, args) => Term::Var(*x, args_rec(args)),
            Term::Con(c, args) => Term::Con(c.clone(), args_rec(args)),
            Term::Def(f, args) => Term::Def(f.clone(), args_rec(args)),
            Term::Meta(x, args) => Term::Meta(x.clone(), args_rec(args)),
            Term::Lam(v, x, b) => Term::Lam(*v, x.clone(), rec(b, d + 1)),
            Term::Pi(a, x, b) => Term::Pi(
                Arg {
                    info: a.info,
                    value: rec(&a.value, d),
                },
                x.clone(),
                rec(b, d + 1),
            ),
            Term::Sort(Sort::Set(l)) => Term::Sort(Sort::Set(rec(l, d))),
            Term::Sort(Sort::Prop(l)) => Term::Sort(Sort::Prop(rec(l, d))),
            // (a pattern λ's clauses are left as they are: their bodies live under their own
            // telescopes; an own-redex there stays for the printer, as before this pass)
            Term::Sort(_) | Term::Lit(_) | Term::PatLam(..) | Term::Unknown => t.clone(),
        };
        // the clause's own field, by position in its record
        let own_field = match cl.pats.get(p0).map(|p| &p.value) {
            Some(Pattern::Proj(f)) => self.fields.get(f).map(|fi| (fi.record.clone(), fi.index)),
            _ => None,
        };
        // a reduct may itself be headed by such a redex (a clause whose right-hand side is
        // another projection of g); a handful of rounds is all the library needs, and the
        // bound keeps a cyclic set of clauses (which Agda would have rejected) from looping
        const ROUNDS: usize = 8;
        let mut cur = t;
        for _ in 0..ROUNDS {
            let Some(spine) = self.own_spine(g, &cur) else {
                break;
            };
            let at_own_lhs = spine.len() >= p0
                && spine[..p0].iter().zip(&cl.pats[..p0]).all(|(e, p)| {
                    matches!(e, Elim::App(a) if cover::arg_is_pat(self, &a.value, &p.value, d))
                });
            let earlier_field = match (spine.get(p0), &own_field) {
                (Some(Elim::Proj(f)), Some((r, k))) => self
                    .fields
                    .get(f)
                    .is_some_and(|fi| fi.record == *r && fi.index < *k),
                _ => false,
            };
            if at_own_lhs && earlier_field {
                break;
            }
            let Some(reduced) = self.match_clauses_spine(clauses, &spine) else {
                break;
            };
            cur = reduced;
        }
        cur
    }

    /// match_clauses over an elimination spine with projections (see reduce_own_redexes).
    fn match_clauses_spine(
        &self,
        clauses: &[crate::syntax::Clause],
        spine: &[Elim],
    ) -> Option<Term> {
        use crate::syntax::{Pattern, db};
        'clauses: for cl in clauses {
            let mut sigma: Vec<Option<Rc<Term>>> = vec![None; cl.tel.len()];
            for (i, p) in cl.pats.iter().enumerate() {
                let Some(e) = spine.get(i) else {
                    // the spine is a proper prefix of this left-hand side and matches so far: the
                    // term is not yet a redex (Agda leaves it neutral)
                    return None;
                };
                let r = match (&p.value, e) {
                    (Pattern::Proj(q), Elim::Proj(q2)) => {
                        if q == q2 {
                            M::Yes
                        } else {
                            M::No
                        }
                    }
                    (Pattern::Proj(_), Elim::App(_)) | (_, Elim::Proj(_)) => M::No,
                    (p, Elim::App(a)) => match_pat(self, p, &a.value, &mut sigma, 0),
                };
                match r {
                    M::Yes => {}
                    M::No => continue 'clauses,
                    M::Stuck => return None,
                }
            }
            let body = cl.body.as_ref()?;
            let sigma: Vec<Rc<Term>> = sigma.into_iter().collect::<Option<_>>()?;
            let mut out = db::subst(body, 0, &sigma);
            for e in &spine[cl.pats.len()..] {
                out = match e {
                    Elim::App(a) => db::apply(&out, std::slice::from_ref(a)),
                    Elim::Proj(f) => {
                        let npars = self
                            .fields
                            .get(f)
                            .and_then(|fi| self.records.get(&fi.record))
                            .map(|r| r.npars)
                            .unwrap_or(0);
                        projected(f, npars, Rc::new(out))
                    }
                };
            }
            return Some(out);
        }
        None
    }
}

/// Does the type 't' hold the type of universe levels, or a binder that is irrelevant or erased?
fn not_printed(t: &Term) -> bool {
    let any = |args: &[syntax::Arg<Rc<Term>>]| args.iter().any(|a| not_printed(&a.value));
    match t {
        Term::Def(d, args) => d.is(sig::LEVEL) || any(args),
        Term::Var(_, args) | Term::Con(_, args) | Term::Meta(_, args) => any(args),
        Term::Lam(_, _, b) => not_printed(b),
        Term::Pi(a, _, b) => {
            !a.info.relevant || !a.info.omega || not_printed(&a.value) || not_printed(b)
        }
        Term::PatLam(clauses, args) => {
            (clauses.iter()).any(|c| c.body.as_ref().is_some_and(|b| not_printed(b))) || any(args)
        }
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => false,
    }
}

/// Lowers 'uniform' to the first of q's 'pars' parameters at which an occurrence of q in 't' has
/// anything but that parameter's variable. 't' stands under the parameters and 'depth' more binders.
fn same_parameters(q: &QName, pars: usize, t: &Term, depth: usize, uniform: &mut usize) {
    let all = |args: &[syntax::Arg<Rc<Term>>], uniform: &mut usize| {
        for a in args {
            same_parameters(q, pars, &a.value, depth, uniform);
        }
    };
    match t {
        Term::Def(d, args) => {
            if d == q {
                let own = |i: usize| {
                    matches!(args.get(i).map(|a| &*a.value),
                        Some(Term::Var(x, on)) if on.is_empty() && *x == depth + pars - 1 - i)
                };
                *uniform = (0..*uniform).find(|i| !own(*i)).unwrap_or(*uniform);
            }
            all(args, uniform);
        }
        Term::Var(_, args) | Term::Con(_, args) | Term::Meta(_, args) => all(args, uniform),
        Term::Lam(_, _, b) => same_parameters(q, pars, b, depth + 1, uniform),
        Term::Pi(a, _, b) => {
            same_parameters(q, pars, &a.value, depth, uniform);
            same_parameters(q, pars, b, depth + 1, uniform);
        }
        Term::PatLam(clauses, args) => {
            for c in clauses {
                if let Some(b) = &c.body {
                    same_parameters(q, pars, b, depth + c.tel.len(), uniform);
                }
            }
            all(args, uniform);
        }
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => {}
    }
}

/// The projection 'f' (of a record with 'npars' parameters) applied to 't', as a dump term:
/// the parameters are hidden arguments the emitter never reads, so they stay Unknown.
fn projected(f: &QName, npars: usize, t: Rc<Term>) -> Term {
    use crate::syntax::{Arg, ArgInfo, Visibility};
    let arg = |visibility, value| Arg {
        info: ArgInfo {
            visibility,
            relevant: true,
            omega: true,
        },
        value,
    };
    let mut args: Vec<Arg<Rc<Term>>> = (0..npars)
        .map(|_| arg(Visibility::Hidden, Rc::new(Term::Unknown)))
        .collect();
    args.push(arg(Visibility::Visible, t));
    Term::Def(f.clone(), args)
}

pub fn pi_arity(ty: &Term) -> usize {
    let mut n = 0;
    let mut cur = ty;
    while let Term::Pi(_, _, b) = cur {
        n += 1;
        cur = b;
    }
    n
}

/// The files whose names the emitter knows by name (Agda's built-in modules and a few of the
/// cubical library: every text the emitter, or the sampler's list of plain data types,
/// compares a name with lies in one of them), each with the module hash that Agda 2.8.0 gives every name declared in it:
/// the third item of a name in a dump, made from the top-level module's name, so the same in
/// every dump. A qualified name's TEXT can be had by a definition of another file: Cubical.agda
/// with nested modules Foundations, Equiv and Base declares names that read like the library's
/// own, Agda.agda with a nested Primitive ones that read like Agda's; but those carry the hash
/// of 'Cubical' or of 'Agda'. 'QName::is' asks for both, and so does every table or match of
/// texts ('QName::genuine'). Under an Agda whose hashes differed, no name would be known and
/// the output would be full of holes and refusals: loud.
const KNOWN_FILES: [(&str, u64); 15] = [
    ("Agda.Builtin.Bool", 4305008439024043551),
    ("Agda.Builtin.Cubical.Glue", 7945666106491407111),
    ("Agda.Builtin.Cubical.HCompU", 1341489570009264285),
    ("Agda.Builtin.Cubical.Path", 15786302266282204606),
    ("Agda.Builtin.Cubical.Sub", 5263312265425160269),
    ("Agda.Builtin.Nat", 13537827747504913145),
    ("Agda.Builtin.Sigma", 15581396396021577314),
    ("Agda.Builtin.Unit", 13559399870857524843),
    ("Agda.Primitive", 10880583612240331187),
    ("Agda.Primitive.Cubical", 17266683046914518736),
    ("Cubical.Core.Glue", 18028724283362331725),
    ("Cubical.Core.Primitives", 13768523453856539829),
    ("Cubical.Foundations.Equiv.Base", 10164359873053578920),
    ("Cubical.Foundations.HLevels", 13958750333498793918),
    ("Cubical.Foundations.Prelude", 15283807859016429579),
];

/// Files of those libraries that lie under a known file's module path and of which the emitter
/// knows nothing by name: a name under one of them is not a name of the known file above it.
const OTHER_FILES: [&str; 1] = ["Cubical.Foundations.HLevels.Extend"];

/// The known file that a name of the text 'text' lies in, with the module hash the name must
/// carry to be that file's own: the longest of 'KNOWN_FILES' that the text lies under. None
/// for a text under none of them, or under one of 'OTHER_FILES' (then the text alone decides,
/// as for a name of the development being converted).
fn known_file(text: &str) -> Option<(&'static str, u64)> {
    let under = |file: &str| {
        text.strip_prefix(file)
            .is_some_and(|rest| rest.starts_with('.'))
    };
    let (file, hash) = KNOWN_FILES
        .iter()
        .filter(|(file, _)| under(file))
        .max_by_key(|(file, _)| file.len())?;
    let other = OTHER_FILES
        .iter()
        .any(|other| other.len() > file.len() && under(other));
    (!other).then_some((*file, *hash))
}

/// The names in 'names' that read like a name of one of 'KNOWN_FILES' and are declared in
/// another file (or were dumped by an Agda that hashes module names otherwise), with the file
/// each reads like: the emitter takes none of them for the known name, and says so once
/// (main.rs puts it into emit-summary.txt), since the holes that follow give other reasons.
pub fn namesakes<'a>(names: impl Iterator<Item = &'a QName>) -> Vec<(&'a QName, &'static str)> {
    let mut out: Vec<(&QName, &'static str)> = names
        .filter_map(|q| {
            let (file, hash) = known_file(&q.text)?;
            (hash != q.module_hash).then_some((q, file))
        })
        .collect();
    out.sort_by(|a, b| a.0.text.cmp(&b.0.text));
    out
}

impl QName {
    /// Is this the definition that Agda's built-in modules or the cubical library call 'text'?
    /// The qualified name must read so, and where 'text' lies in one of 'KNOWN_FILES' the name
    /// must be of that very file.
    pub fn is(&self, text: &str) -> bool {
        &*self.text == text && self.genuine()
    }

    /// Is this name of the file its text says: false for a name that reads like a name of one
    /// of 'KNOWN_FILES' and carries another file's hash. Every place that knows a definition by
    /// the text of its name asks this too ('is', or 'genuine' beside a table or a match of texts).
    pub fn genuine(&self) -> bool {
        known_file(&self.text).is_none_or(|(_, hash)| hash == self.module_hash)
    }
}

/// The unit of emission a name belongs to: constructors and fields are emitted with their
/// data or record type.
fn unit_of(em: &Emitter<'_>, q: &QName) -> QName {
    if let Some((d, _)) = em.ctors.get(q) {
        return d.clone();
    }
    if let Some(f) = em.fields.get(q) {
        return f.record.clone();
    }
    q.clone()
}

/// Does the term mention definition (or constructor) q?
pub fn term_mentions(t: &Term, q: &QName) -> bool {
    let mut out = Vec::new();
    term_refs(t, &mut out);
    out.iter().any(|r| r == q)
}

pub(crate) fn term_refs(t: &Term, out: &mut Vec<QName>) {
    match t {
        Term::Var(_, args) | Term::Meta(_, args) => {
            args.iter().for_each(|a| term_refs(&a.value, out))
        }
        Term::Con(c, args) | Term::Def(c, args) => {
            out.push(c.clone());
            args.iter().for_each(|a| term_refs(&a.value, out));
        }
        Term::Lam(_, _, b) => term_refs(b, out),
        Term::PatLam(cs, args) => {
            clauses_refs(cs, out);
            args.iter().for_each(|a| term_refs(&a.value, out));
        }
        Term::Pi(a, _, b) => {
            term_refs(&a.value, out);
            term_refs(b, out);
        }
        Term::Sort(syntax::Sort::Set(t) | syntax::Sort::Prop(t)) => term_refs(t, out),
        // (a quoted name: the Agda side's walk follows it too, Agda2Antt.agda namesT)
        Term::Lit(syntax::Literal::Name(q)) => out.push(q.clone()),
        _ => {}
    }
}

fn pat_refs(p: &syntax::Pattern, out: &mut Vec<QName>) {
    match p {
        syntax::Pattern::Con(c, ps) => {
            out.push(c.clone());
            ps.iter().for_each(|a| pat_refs(&a.value, out));
        }
        syntax::Pattern::Dot(t) => term_refs(t, out),
        syntax::Pattern::Proj(f) => out.push(f.clone()),
        _ => {}
    }
}

pub(crate) fn clauses_refs(cs: &[syntax::Clause], out: &mut Vec<QName>) {
    for c in cs {
        c.tel.iter().for_each(|b| term_refs(&b.ty, out));
        c.pats.iter().for_each(|p| pat_refs(&p.value, out));
        if let Some(b) = &c.body {
            term_refs(b, out);
        }
    }
}

/// Every name that an entry's type and definition mention (its constructors and fields by name
/// too): what 'dump --own --closure' follows from one file's dump to the files it needs.
pub fn entry_mentions(e: &Entry, out: &mut Vec<QName>) {
    term_refs(&e.ty, out);
    match &e.defn {
        Defn::Function(cs) => clauses_refs(cs, out),
        Defn::Data { cons, .. } => out.extend(cons.iter().cloned()),
        Defn::Record { con, fields } => {
            out.push(con.clone());
            out.extend(fields.iter().map(|f| f.value.clone()));
        }
        Defn::DataCons { data, .. } => out.push(data.clone()),
        _ => {}
    }
}

/// 0..n in an order in which 'needs(i, j)' (i's printed text names j) holds only for a j placed
/// before i, keeping 0..n's own order among those that are free to come next. Where the needs
/// go round, all that is left keeps its order.
fn names_before_uses(n: usize, needs: &dyn Fn(usize, usize) -> bool) -> Vec<usize> {
    let mut placed: Vec<usize> = Vec::new();
    let mut left: Vec<usize> = (0..n).collect();
    while let Some(pos) = left
        .iter()
        .position(|&i| left.iter().all(|&j| j == i || !needs(i, j)))
    {
        placed.push(left.remove(pos));
    }
    placed.extend(left);
    placed
}

fn collect_refs(e: &Entry, em: &Emitter<'_>, out: &mut Vec<QName>) {
    term_refs(&e.ty, out);
    match &e.defn {
        Defn::Function(cs) => clauses_refs(cs, out),
        Defn::Data { cons, .. } => {
            for c in cons {
                if let Some(ce) = em.entry(c) {
                    term_refs(&ce.ty, out);
                }
            }
        }
        Defn::Record { fields, .. } => {
            for f in fields {
                if let Some(fe) = em.entry(&f.value) {
                    term_refs(&fe.ty, out);
                }
            }
        }
        _ => {}
    }
}

/// The words of an override's text that may name a declaration (see the call of override_edges in ordered_units).
fn words_cited(text: &str) -> HashSet<&str> {
    let mut words: HashSet<&str> = HashSet::new();
    for line in text
        .lines()
        .filter(|l| !l.trim_start().starts_with("--") && Import::read(l).is_none())
    {
        let ts: Vec<&str> = line
            .split(|c: char| c.is_whitespace() || "(){}[],;@".contains(c))
            .filter(|t| !t.is_empty())
            .collect();
        for (k, t) in ts.iter().enumerate() {
            if ts.get(k + 1) != Some(&"=") {
                words.insert(t);
            }
        }
    }
    words
}

/// Do 'words' hold 'name', or the longest part of a mixfix name, if that is two characters or more?
fn cites(words: &HashSet<&str>, name: &str) -> bool {
    let longest = name.split(HOLE).max_by_key(|s| s.chars().count());
    words.contains(name) || longest.is_some_and(|s| s.chars().count() >= 2 && words.contains(s))
}

/// The ordering edges a module's hand overrides add by citing its other declarations (see the
/// call in ordered_units).
fn override_edges(
    em: &Emitter<'_>,
    module: &str,
    dir: &std::path::Path,
    in_module: &[QName],
    adj: &mut [Vec<usize>],
) {
    let locals: Vec<Option<String>> = in_module
        .iter()
        .map(|q| em.names.get(q).map(|n| n.local.clone()))
        .collect();
    fn reaches(adj: &[Vec<usize>], from: usize, to: usize) -> bool {
        let mut stack = vec![from];
        let mut seen = vec![false; adj.len()];
        while let Some(v) = stack.pop() {
            if v == to {
                return true;
            }
            if !std::mem::replace(&mut seen[v], true) {
                stack.extend(adj[v].iter().copied());
            }
        }
        false
    }
    for (i, local) in locals.iter().enumerate() {
        let Some(local) = local else { continue };
        let Some(text) = read_override(&dir.join(module).join(format!("{local}.antt"))) else {
            continue;
        };
        let words = words_cited(&text);
        for (j, other) in locals.iter().enumerate() {
            let Some(other) = other else { continue };
            if j == i || adj[i].contains(&j) || !cites(&words, other) {
                continue;
            }
            if reaches(adj, j, i) {
                eprintln!(
                    "agda2antt: override {module}/{local}.antt cites {other}, which depends on {local}: Agda's order kept (if that is a citation rather than a bound name, it will fail in scope)"
                );
            } else {
                adj[i].push(j);
            }
        }
    }
}

/// The name parts ('if', 'then', 'else' of 'if_then_else_') of the operators among 'module''s own
/// definitions and among every definition its entries mention (what a definition inlined at its
/// uses mentions counts; so does a name used only qualified). Not covered: the support and the
/// built-in modules' operators, and the import lines of a hand override.
fn operator_parts_in_scope(em: &Emitter<'_>, module: &str) -> HashSet<String> {
    let mut parts: HashSet<String> = HashSet::new();
    let mut seen: HashSet<QName> = HashSet::new();
    let mut refs: Vec<QName> = Vec::new();
    for q in &em.lib.order {
        if let Some(n) = em.names.get(q)
            && em.names.stands_in(n, module)
        {
            refs.push(q.clone());
            collect_refs(&em.lib.entries[q], em, &mut refs);
        }
    }
    while let Some(r) = refs.pop() {
        if !seen.insert(r.clone()) {
            continue;
        }
        if let Some(n) = em.names.get(&r)
            && n.local.contains(HOLE)
        {
            parts.extend(
                n.local
                    .split(HOLE)
                    .filter(|p| !p.is_empty())
                    .map(str::to_string),
            );
        }
        let u = unit_of(em, &r);
        if (em.is_face_function(&u) || em.is_interval_function(&u) || em.is_level_function(&u))
            && let Some(e) = em.lib.entries.get(&u)
        {
            collect_refs(e, em, &mut refs);
        }
    }
    parts
}

/// A module's emission units, in the dump's order.
fn module_units(em: &Emitter<'_>, module: &str) -> Vec<QName> {
    em.lib
        .order
        .iter()
        .filter(|q| em.names.get(q).is_some_and(|n| n.module == module))
        .filter(|q| unit_of(em, q) == **q)
        .filter(|q| !matches!(em.lib.entries[*q].defn, Defn::Prim | Defn::Error))
        .filter(|q| !term::is_builtin(q))
        .filter(|q| !em.is_face_function(q))
        // variable-generalization telescopes are Agda-internal records in no universe
        .filter(|q| !q.text.contains(".GeneralizeTel"))
        // interval-valued helpers are inlined where used (antt has no 𝕀-valued functions)
        .filter(|q| !em.is_interval_function(q))
        // and Level-valued ones are read as level expressions where used (no Level-valued
        // definitions in antt either)
        .filter(|q| !em.is_level_function(q))
        .cloned()
        .collect()
}

/// For each of the units, the others among them that Agda's definition mentions.
fn needs(em: &Emitter<'_>, in_module: &[QName]) -> Vec<Vec<usize>> {
    let index: HashMap<QName, usize> = in_module
        .iter()
        .cloned()
        .enumerate()
        .map(|(i, q)| (q, i))
        .collect();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); in_module.len()];
    for (i, q) in in_module.iter().enumerate() {
        let mut refs = Vec::new();
        collect_refs(&em.lib.entries[q], em, &mut refs);
        let mut seen = HashSet::new();
        let mut visited: HashSet<QName> = HashSet::new();
        while let Some(r) = refs.pop() {
            let u = unit_of(em, &r);
            if let Some(&j) = index.get(&u) {
                if j != i && seen.insert(j) {
                    adj[i].push(j);
                }
            } else if em.is_face_function(&u) && visited.insert(u.clone()) {
                // a system inlined at its uses: its references are ours
                if let Some(e) = em.lib.entries.get(&u) {
                    collect_refs(e, em, &mut refs);
                }
            }
        }
    }
    adj
}

/// A module's emission units in dependency order; members of a reference cycle are flagged.
pub fn ordered_units(em: &Emitter<'_>, module: &str) -> Vec<(QName, bool)> {
    let in_module = module_units(em, module);
    let mut adj = needs(em, &in_module);
    // (the folder of the module's overrides)
    let module = em.names.found_in(module);
    // A hand override may cite declarations of this module that Agda's own definition did
    // not (a support lemma emitted later, a sibling's private helper): read the override files
    // and make each such citation an edge too, so the cited declaration is emitted first —
    // unless it would close a cycle with the edges so far (Agda's and earlier overrides'),
    // which keeps the strongly connected components exactly Agda's; a refused citation is
    // reported and left to fail in scope rather than turn both declarations into cycle holes.
    // A citation is a whole token of the override's non-comment, non-import text naming another
    // DECLARATION of the module (constructors and fields are not mapped to their data type); a
    // mixfix name is also cited by its longest part when that part
    // has two characters or more (so '◌∙◌' counts only spelled whole); a token followed by '='
    // is a label or a definition site ('{A = …}', 'record { fun = … }'), never a citation.
    if let Some(dir) = &em.overrides {
        override_edges(em, module, dir, &in_module, &mut adj);
    }
    // Tarjan's SCC, then emit SCCs in dependency order (a DFS post-order is already that)
    let n = in_module.len();
    let (mut idx, mut low, mut on, mut stack) =
        (vec![usize::MAX; n], vec![0; n], vec![false; n], Vec::new());
    let mut counter = 0;
    let mut out: Vec<(QName, bool)> = Vec::new();
    let mut comps: Vec<(Vec<QName>, bool)> = Vec::new();
    fn strong(
        v: usize,
        adj: &[Vec<usize>],
        idx: &mut [usize],
        low: &mut [usize],
        on: &mut [bool],
        stack: &mut Vec<usize>,
        counter: &mut usize,
        out: &mut Vec<(QName, bool)>,
        comps: &mut Vec<(Vec<QName>, bool)>,
        names: &[QName],
    ) {
        idx[v] = *counter;
        low[v] = *counter;
        *counter += 1;
        stack.push(v);
        on[v] = true;
        for &w in &adj[v] {
            if idx[w] == usize::MAX {
                strong(w, adj, idx, low, on, stack, counter, out, comps, names);
                low[v] = low[v].min(low[w]);
            } else if on[w] {
                low[v] = low[v].min(idx[w]);
            }
        }
        if low[v] == idx[v] {
            let mut comp = Vec::new();
            loop {
                let w = stack.pop().unwrap();
                on[w] = false;
                comp.push(w);
                if w == v {
                    break;
                }
            }
            let cyclic = comp.len() > 1 || adj[v].contains(&v);
            comp.sort();
            comps.push((comp.iter().map(|w| names[*w].clone()).collect(), cyclic));
            for w in comp {
                out.push((names[w].clone(), cyclic));
            }
        }
    }
    for v in 0..n {
        if idx[v] == usize::MAX {
            strong(
                v,
                &adj,
                &mut idx,
                &mut low,
                &mut on,
                &mut stack,
                &mut counter,
                &mut out,
                &mut comps,
                &in_module,
            );
        }
    }
    // Inside a cycle the members stand in the dump's order. Where such a cycle stays a group of
    // holes, each function of it is printed as its signature and '= ?', and antt reads a file
    // from the top: 'typed : mid ≡ mid' (fixtures/cycle-order: a where-helper whose type names
    // its sibling) must come after 'mid'. A whole dump has the source's order, where that
    // holds; a dump made by need has the order in which the walk met the definitions. So the
    // members are put in an order in which what each one PRINTS names only members before it:
    // for a function its type only (a system that the type inlines counted in), for a data or
    // record type, which is printed whole, its constructors' and fields' types too. The dump's
    // order stands among those that are free to come next, and where the printed texts
    // themselves go round, for all that is left (antt then says which name is not in scope).
    {
        let printed_refs = |q: &QName| {
            let e = &em.lib.entries[q];
            let mut refs = Vec::new();
            match &e.defn {
                Defn::Function(_) => term_refs(&e.ty, &mut refs),
                _ => collect_refs(e, em, &mut refs),
            }
            let mut units: HashSet<QName> = HashSet::new();
            let mut visited: HashSet<QName> = HashSet::new();
            while let Some(r) = refs.pop() {
                let u = unit_of(em, &r);
                // (a system inlined at its uses: its references are ours, as above)
                if em.is_face_function(&u)
                    && visited.insert(u.clone())
                    && let Some(fe) = em.lib.entries.get(&u)
                {
                    collect_refs(fe, em, &mut refs);
                }
                units.insert(u);
            }
            units
        };
        // ('out' is the components one after another: 'strong' pushes both together)
        debug_assert_eq!(
            out.len(),
            comps.iter().map(|(ms, _)| ms.len()).sum::<usize>()
        );
        let mut at = 0;
        for (members, _) in &comps {
            let len = members.len();
            debug_assert!(
                members
                    .iter()
                    .all(|q| out[at..at + len].iter().any(|(o, _)| o == q))
            );
            if len > 1 {
                let deps: Vec<HashSet<QName>> = members.iter().map(printed_refs).collect();
                let order = names_before_uses(len, &|i, j| deps[i].contains(&members[j]));
                for (k, &i) in order.iter().enumerate() {
                    out[at + k] = (members[i].clone(), true);
                }
            }
            at += len;
        }
    }
    // A function and its lifted helpers are no cycle once the helpers' calls of it are passed in
    // (src/passed.rs). What is left is a group that pass declined, whose holes give its reason, or
    // functions that call each other.
    let locals: HashSet<String> = in_module
        .iter()
        .filter_map(|q| em.names.get(q).map(|n| n.local.clone()))
        .collect();
    for (members, cyclic) in &comps {
        // a function on its own that recurses through an infinitary field at a match by index
        // equations (unlift::plan_infinitary); not where it has a hand-written override
        if members.len() == 1
            && !em.overrides.as_ref().is_some_and(|dir| {
                em.names
                    .get(&members[0])
                    .is_some_and(|n| dir.join(module).join(format!("{}.antt", n.local)).is_file())
            })
            && let Some(plan) = unlift::plan_infinitary(em, &members[0], &locals)
        {
            eprintln!(
                "agda2antt: nothing to do: {} recurses through a constructor field that is a function into the matched type, where antt matches by index equations; its clauses are printed as Agda has them ({} of them with such a call)",
                plan.parent.text,
                plan.clauses.len()
            );
            em.plans.borrow_mut().insert(plan.parent.clone(), plan);
            continue;
        }
        if !*cyclic || members.len() < 2 {
            continue;
        }
        // a hand-written override on any member keeps the per-member emission, which the override
        // was written against
        if let Some(dir) = &em.overrides
            && members.iter().any(|q| {
                em.names
                    .get(q)
                    .is_some_and(|n| dir.join(module).join(format!("{}.antt", n.local)).is_file())
            })
        {
            let why = "a member of this cycle has a hand-written override".to_string();
            eprintln!(
                "agda2antt: cycle kept as holes ({}): {why}",
                members
                    .iter()
                    .map(|q| &*q.text)
                    .collect::<Vec<_>>()
                    .join(", ")
            );
            for q in members {
                em.cycle_reason.borrow_mut().insert(q.clone(), why.clone());
            }
            continue;
        }
        let why = (members.iter())
            .find_map(|q| em.declined.get(q).cloned())
            .unwrap_or_else(|| "these functions call each other, and the converter writes no mutual block of functions".into());
        eprintln!(
            "agda2antt: cycle kept as holes ({}): {why}",
            members
                .iter()
                .map(|q| &*q.text)
                .collect::<Vec<_>>()
                .join(", ")
        );
        for q in members {
            em.cycle_reason.borrow_mut().insert(q.clone(), why.clone());
        }
    }
    out
}

/// The constructors of antt's built-in module Prim (crates/antt-elab/prelude/Prim.antt), which is
/// open in every module. refl is not listed: it joins the binders' taboo with Prim's Id, J, J'
/// and tr, and a pattern variable printed as refl cannot come from any printer.
const PRIM_CONSTRUCTORS: [&str; 4] = ["yes", "no", "∣◌∣₁", "squash₁"];

/// Of a line that lists names: the module's path as the line writes it, and what the list brings
/// in, each with the name it is given.
fn use_group(line: &str) -> Option<(&str, Vec<(&str, &str)>)> {
    let Import::Names(module, names) = Import::read(line)? else {
        return None;
    };
    let listed = names.into_iter().map(|item| match item.split_once(" as ") {
        Some((name, given)) => (name.trim(), given.trim()),
        None => (item, item),
    });
    Some((module, listed.collect()))
}

/// The data constructors that a line of an override's header brings into scope, under the names
/// it gives them.
fn constructors_in_use_group(em: &Emitter<'_>, library: &AnttLibrary, line: &str) -> Vec<String> {
    let Some((path, listed)) = use_group(line) else {
        return Vec::new();
    };
    let Some(module) = library.module_at(path) else {
        return Vec::new();
    };
    em.ctors
        .iter()
        .filter(|(_, (owner, _))| !em.records.contains_key(owner))
        .filter_map(|(c, _)| em.names.get(c))
        .filter(|n| em.names.stands_in(n, module))
        .filter_map(|n| {
            listed
                .iter()
                .find(|(name, _)| *name == n.local)
                .map(|(_, given)| given.to_string())
        })
        .collect()
}

/// 'text' as comment lines broken at spaces, of at most 100 columns unless one word is longer.
fn comment_lines(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut line = String::from("--");
    for word in text.split_whitespace() {
        if line.len() > 2 && line.chars().count() + 1 + word.chars().count() > 100 {
            out.push(std::mem::replace(&mut line, String::from("--")));
        }
        line.push(' ');
        line.push_str(word);
    }
    if line.len() > 2 {
        out.push(line);
    }
    out
}

/// The antt text of one module, plus accounting.
pub struct ModuleOut {
    pub module: String,
    pub text: String,
    pub decls: usize,
    pub passes_on: bool,
    pub with_holes: usize,
    pub skipped: usize,
    pub hole_notes: Vec<(String, Vec<String>)>,
    /// one row of emit-names.tsv for each Agda name that has its antt name in this module
    pub names: Vec<NameRow>,
}

/// A line of emit-names.tsv (tools/agda2antt/README.md says what it is for): an Agda name, the
/// antt name the emitter gave it, and what became of the declaration that holds it.
pub struct NameRow {
    /// the Agda qualified name, as the dump has it
    pub agda: String,
    /// where other files find it
    pub module: String,
    pub declared_in: String,
    pub identifier: String,
    /// function, data, constructor, record, record-constructor, field, postulate or primitive
    pub kind: &'static str,
    /// whole, hole, inline, skipped or override ('prune' turns a row to pruned later)
    pub state: &'static str,
    /// the rewritings the declaration went through ('Emitter::fired'), in alphabetical order
    pub paths: Vec<&'static str>,
    /// for a field, how antt projects it ('.fun')
    pub projection: Option<String>,
    /// the spelling of the declaration that holds it (itself, its data type or its record): the
    /// name in that block's '-- @generated' line, which is what 'prune' keeps or drops
    pub unit: String,
}

/// Emit one module of 'library'.
pub fn emit_module(em: &Emitter<'_>, library: &AnttLibrary, module: &str) -> ModuleOut {
    let support_module = em.support_module.as_str();
    let units = ordered_units(em, module);
    // this module's own top-level names (declarations and their constructors): an imported
    // name spelled like one of them is used qualified
    // (and so are the declarations that it passes on from below, and the modules made for those)
    let names = em.names;
    let parts_seen: Vec<&str> = names.parts_seen_in(module).collect();
    let passed_on: Vec<QName> = (parts_seen.iter().flat_map(|part| module_units(em, part)))
        .filter(|q| names.get(q).is_some_and(|n| names.stands_in(n, module)))
        .collect();
    let declared = || units.iter().map(|(q, _)| q).chain(&passed_on);
    let mut own: HashSet<String> = parts_seen.iter().map(|m| last(m).to_string()).collect();
    for q in declared() {
        if let Some(n) = em.names.get(q) {
            own.insert(n.local.clone());
        }
        if let Some(Defn::Data { cons, .. }) = em.entry(q).map(|e| &e.defn) {
            for c in cons {
                if let Some(n) = em.names.get(c) {
                    own.insert(n.local.clone());
                }
            }
        }
    }
    // binders must avoid the module's own names, the support modules' (which are referred to
    // unqualified) and, of Prim's built-ins (open in every module), the two the translator itself
    // uses unqualified, Unit and tt — 'tt' as a pattern variable would be read as Unit's
    // constructor. (Prim's Id, refl, J, J', tr and the constructors in scope join the set
    // further down, after the import qualification has read it, so that binders avoid them
    // without any import being qualified.) Capture of the other imported names is prevented at
    // the reference instead
    let mut taboo: HashSet<String> = own.clone();
    for s in [
        "PathP",
        "Path",
        "◌≡◌",
        "Σ",
        "rev",
        "conn",
        "conn'",
        "meet",
        "join",
        "RevT",
        "rev_p",
        "conn_p",
        "conn'P",
        "MeetT",
        "meet_p",
        "JoinT",
        "join_p",
        "rev_f",
        "meet_n",
        "meet_nn",
        "join_n",
        "join_nn",
        "rev_pf",
        "MeetNf",
        "meet_np",
        "MeetNnf",
        "meet_nnp",
        "JoinNf",
        "join_np",
        "JoinNnf",
        "join_nnp",
        "meet_s",
        "kmeet",
        "join_u",
        "kjoin",
        "meet_ns",
        "meet_nns",
        "join_ns",
        "join_nns",
        "Unit",
        "tt",
    ] {
        taboo.insert(s.to_string());
    }
    // (and the hub-and-spoke support module's, which a rewritten truncation writes as text: under
    // a data parameter spelled 'Sp' the 'Sp' of the generated 'hub : (f : Sp → T Sp) → T Sp' would
    // mean the parameter. Like the list above this one stands BEFORE the import qualification
    // below, which reads the taboo: an import so spelled is then written qualified)
    for s in trunc::SUPPORT_NAMES {
        taboo.insert(s.to_string());
    }
    let parts = operator_parts_in_scope(em, module);
    // (imported names other than data constructors are NOT made taboo: a reference to one that
    // a binder in scope shadows is qualified instead — Emitter::refer_in. For constructors that
    // cannot work, see below, at this cost: a binder's name can then depend on which other
    // declarations of the module are in the closure)
    // imported names two different modules would bring in under one spelling: all but the
    // first (by module name) are referred to qualified and left out of the using lists
    let mut imported_ctors: Vec<(String, QName)> = Vec::new();
    {
        let mut by_local: BTreeMap<String, BTreeSet<(String, QName)>> = BTreeMap::new();
        let mut named_modules: BTreeSet<&str> = BTreeSet::new();
        for (q, _) in &units {
            let mut refs = Vec::new();
            collect_refs(&em.lib.entries[q], em, &mut refs);
            let mut seen: HashSet<QName> = HashSet::new();
            while let Some(r) = refs.pop() {
                if !seen.insert(r.clone()) {
                    continue;
                }
                let u = unit_of(em, &r);
                if em.is_face_function(&u)
                    && let Some(e) = em.lib.entries.get(&u)
                {
                    collect_refs(e, em, &mut refs);
                    continue;
                }
                if !em.emitted.contains(&r) {
                    continue;
                }
                // what the import logic below will import for r: the name itself (ctor or
                // unit); fields import their record
                let target = if em.fields.contains_key(&r) && !em.ctors.contains_key(&r) {
                    u.clone()
                } else {
                    r.clone()
                };
                if let Some(n) = em.names.get(&target)
                    && !names.stands_in(n, module)
                {
                    let path = names.path_from(n, module);
                    named_modules.extend(names.named_module(path));
                    if !names.behind_its_module(n) {
                        by_local
                            .entry(n.local.clone())
                            .or_default()
                            .insert((path.to_string(), target.clone()));
                    }
                    // a data constructor, and with it the others of its type: a catch-all clause
                    // is printed once for each of them (cover.rs), whatever the entry mentions
                    if let Some((owner, _)) = em.ctors.get(&target)
                        && !em.records.contains_key(owner)
                        && let Some(Defn::Data { cons, .. }) =
                            em.lib.entries.get(owner).map(|e| &e.defn)
                    {
                        for c in cons {
                            if let Some(cn) = em.names.get(c) {
                                imported_ctors.push((cn.local.clone(), c.clone()));
                            }
                        }
                    }
                }
            }
        }
        // (an imported name spelled like a name part of an operator that the module declares or
        // mentions, 'then' beside 'if_then_else_', cannot stand bare: antt reads it as that part.
        // It is written qualified, a data constructor in a pattern too: 'pick PartName.else = …')
        let mut qualify = em.qualify.borrow_mut();
        qualify.clear();
        // a named module goes by its last name where nothing of this module, and no other named module, is spelled so
        let mut short: BTreeMap<&str, &str> = parts_seen.iter().map(|m| (last(m), *m)).collect();
        for m in named_modules {
            if !taboo.contains(last(m)) && !parts.contains(last(m)) {
                short.entry(last(m)).or_insert(m);
            }
        }
        *em.short_modules.borrow_mut() = short.values().map(|m| m.to_string()).collect();
        for (local, homes) in &by_local {
            let support_clash = taboo.contains(local) && !own.contains(local);
            let part_clash = parts.contains(local);
            // (the other way round: an imported OPERATOR with a name part spelled like one of
            // this module's own names, '◌and◌' beside a constructor 'and', is itself written
            // qualified, so that antt reads the bare 'and' as the module's own name)
            let own_part_clash = local.contains(HOLE)
                && local
                    .split(HOLE)
                    .any(|part| !part.is_empty() && own.contains(part));
            for (k, (_, q)) in homes.iter().enumerate() {
                // (before a dot antt looks among the members of an item of the module's name first)
                let module_clash =
                    (short.get(&**local).zip(names.get(q))).is_some_and(|(m, n)| *m != n.module);
                if (homes.len() > 1 && k > 0)
                    || support_clash
                    || part_clash
                    || own_part_clash
                    || module_clash
                {
                    qualify.insert(q.clone());
                }
            }
        }
        taboo.extend(short.keys().map(|s| s.to_string()));
    }
    // Prim's other built-ins are for binders to avoid only (past the qualification above: a
    // library name spelled so is imported where used, shadowing Prim's, and must stay
    // unqualified)
    for s in ["Id", "refl", "J", "J'", "tr"] {
        taboo.insert(s.to_string());
    }
    // Binders also avoid every data constructor that this module's declarations mention from
    // another module, written unqualified, and the other constructors of its type. antt reads a
    // pattern variable spelled like a constructor in scope as that constructor, and there is no
    // reference to qualify there. Agda makes such names: it calls the variable for a hidden
    // field that the clause leaves unbound after that field's binder. This is a forecast of what
    // the module will import; a check after emission (below) reports what it can of the rest.
    for (local, q) in imported_ctors {
        if !em.qualify.borrow().contains(&q) {
            taboo.insert(local);
        }
    }
    // and Prim's constructors, in scope in every module, with those emission can bring in
    // unmentioned: the naturals' (a literal is printed through them) and the two a rewritten
    // truncation gets
    for s in PRIM_CONSTRUCTORS
        .iter()
        .chain(&trunc::GENERATED_CONSTRUCTORS)
    {
        taboo.insert(s.to_string());
    }
    for c in ["Agda.Builtin.Nat.Nat.zero", "Agda.Builtin.Nat.Nat.suc"] {
        if let Some(n) = em
            .lib
            .order
            .iter()
            .find(|q| q.is(c))
            .and_then(|q| em.names.get(q))
        {
            taboo.insert(n.local.clone());
        }
    }
    *em.current_locals.borrow_mut() = own.clone();
    let mut decls: Vec<Decl> = Vec::new();
    let mut imports: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    // the data constructors those lists bring into scope under their bare names
    let mut bare_ctors: BTreeSet<String> = BTreeSet::new();
    let mut support: BTreeSet<&'static str> = BTreeSet::new();
    let mut support2: BTreeSet<&'static str> = BTreeSet::new();
    let mut extra_imports: Vec<String> = Vec::new();
    let mut override_text: HashMap<String, String> = HashMap::new();
    let folder = names.found_in(module);
    if let Some(dir) = &em.overrides
        && let Ok(rd) = std::fs::read_dir(dir.join(folder))
    {
        for f in rd.flatten() {
            let p = f.path();
            if p.extension().is_some_and(|x| x == "antt")
                && let Some(text) = read_override(&p)
            {
                let stem = p
                    .file_stem()
                    .map(|s| s.to_string_lossy().into_owned())
                    .unwrap_or_default();
                override_text.insert(stem, text);
            }
        }
    }
    // (binders also keep off the name parts of the operators the module declares or mentions, and
    // of the taboo names, '◌r◌' giving 'r': antt refuses a variable spelled like one)
    taboo.extend(parts);
    let parts_of_taboo: Vec<String> = taboo
        .iter()
        .filter(|t| t.contains(HOLE))
        .flat_map(|t| t.split(HOLE).filter(|p| !p.is_empty()))
        .map(str::to_string)
        .collect();
    taboo.extend(parts_of_taboo);
    for (q, cyclic) in &units {
        if em.dropped.contains(q) {
            continue;
        }
        em.refs.borrow_mut().clear();
        em.holes.borrow_mut().clear();
        em.pattern_vars.borrow_mut().clear();
        em.support.borrow_mut().clear();
        em.support2.borrow_mut().clear();
        em.elim_on.borrow_mut().clear();
        em.paths.borrow_mut().clear();
        // a hand-written override replaces the generated declaration wholesale — provided the
        // signature it states for the name is still the one the translator generates (an
        // override is keyed by local name, and which declaration a name lands on can change
        // when the roots change); a stale override is not applied
        let generated = decl::emit(em, q, module, *cyclic, &taboo);
        // (an override may replace a data declaration whole — a path constructor's boundary written
        // out by hand — and is then stale exactly when the generated parameters or sort change)
        if let Some(n) = em.names.get(q)
            && let Some(text) = override_text.get(&n.local)
        {
            let theirs = sig_line(text, &n.local);
            let ours = sig_line(&generated.text, &n.local);
            let matches = override_still_applies(theirs.as_deref(), ours.as_deref());
            if matches {
                let (block, override_imports) = spliced_override(folder, &n.local, text);
                // (an override writes a module as other files do)
                extra_imports.extend(override_imports.into_iter().map(|line| {
                    let path = Import::read(&line).map_or("", |it| it.path());
                    match library.module_at(path) {
                        Some(m) => {
                            line.replacen(path, &library.path_of(names.path_to(m, module)), 1)
                        }
                        None => line,
                    }
                }));
                // the override's own references were not collected: its import lines carry them
                em.refs.borrow_mut().clear();
                em.holes.borrow_mut().clear();
                em.support.borrow_mut().clear();
                em.support2.borrow_mut().clear();
                decls.push(Decl {
                    name: q.clone(),
                    text: block,
                    paths: BTreeSet::from(["override"]),
                    overridden: true,
                    holes: Vec::new(),
                    skipped: None,
                    pattern_vars: BTreeSet::new(),
                });
                continue;
            }
            eprintln!(
                "agda2antt: STALE OVERRIDE overrides/{folder}/{}.antt — its signature line no longer matches the generated one; not applied\n  override:  {}\n  generated: {}",
                n.local,
                theirs.unwrap_or_else(|| "(no signature line found)".into()),
                ours.clone().unwrap_or_default()
            );
            em.stale_overrides.set(em.stale_overrides.get() + 1);
        }
        let d = generated;
        for r in em.refs.borrow().iter() {
            if !em.emitted.contains(r) {
                continue;
            }
            let u = unit_of(em, r);
            let imported = |q: &QName| {
                let n = names.get(q).filter(|n| !names.stands_in(n, module))?;
                Some((names.path_from(n, module).to_string(), n.local.clone()))
            };
            let u_qualified = em.never_bare(&u);
            if em.never_bare(r) || (u_qualified && !em.ctors.contains_key(r)) {
                // referred to qualified: make sure the module is imported at all
                if let Some((path, _)) = imported(&u) {
                    imports.entry(path).or_default();
                }
                continue;
            }
            // (a constructor of a type that is written qualified is itself written bare — refer
            // qualifies a name only for its own clash, or when one of this module's own names
            // shadows it, which the using-list printer filters — so it is imported by name
            // below, and its type is not)
            // constructors are exported with their type; fields are used by projection syntax
            let target = if em.ctors.contains_key(r) {
                r.clone()
            } else {
                u.clone()
            };
            if em.fields.contains_key(r) && !em.ctors.contains_key(r) {
                // a projection: import the record type (for R.f uses the type must be in scope)
                if let Some((path, local)) = imported(&u) {
                    imports.entry(path).or_default().insert(local);
                }
                continue;
            }
            if let Some((path, local)) = imported(&target) {
                imports.entry(path).or_default().insert(local.clone());
                if em
                    .ctors
                    .get(&target)
                    .is_some_and(|(owner, _)| !em.records.contains_key(owner))
                    && !em.qualify.borrow().contains(&target)
                {
                    bare_ctors.insert(local);
                }
                if target != u
                    && !u_qualified
                    && let Some((path, local)) = imported(&u)
                {
                    // a constructor: import its data type as well as its name
                    imports.entry(path).or_default().insert(local);
                }
                // a hub/spoke-rewritten type this declaration eliminates brings its two
                // generated constructors, named by the truncation's level (trunc.rs)
                if em.elim_on.borrow().contains(&u)
                    && let Some((path, _)) = imported(&u)
                    && let Some((_, lv)) = em.squash_of(&u)
                {
                    let e = imports.entry(path).or_default();
                    e.insert(lv.hub().into());
                    e.insert(lv.spoke().into());
                    bare_ctors.insert(lv.hub().into());
                    bare_ctors.insert(lv.spoke().into());
                }
            }
        }
        support.extend(em.support.borrow().iter());
        support2.extend(em.support2.borrow().iter());
        decls.push(d);
    }
    let mut text = String::new();
    let source = match units.first().and_then(|(q, _)| names.get(q)) {
        Some(n) if n.file != module => format!("a part of the Agda module {}", n.file),
        _ => "the Agda module of the same name".to_string(),
    };
    let _ = writeln!(
        text,
        "-- {module}: generated by tools/agda2antt from {source}"
    );
    for line in comment_lines(&em.provenance) {
        let _ = writeln!(text, "{line}");
    }
    text.push('\n');
    // names spelled like this module's own are written qualified where they are used (through
    // M's alias: Emitter::qualified) and stay out of the group, the rest are listed; a module some
    // name of which is written qualified in what follows is brought in under its alias, by a
    // line of its own above its first group. No line is written twice
    let mut qualified = BTreeSet::new();
    for d in decls.iter().filter(|d| d.skipped.is_none()) {
        before_a_dot(&d.text, &mut qualified);
    }
    let alias_of = |m: &str| em.alias(m);
    let lines_of = |m: &str, names: &mut dyn Iterator<Item = &str>| -> Vec<String> {
        let path = library.path_of(m);
        let alias = match em.names.named_module(m) {
            Some(named) => (em.short_modules.borrow().contains(named)
                && qualified.contains(last(m)))
            .then(|| format!("use {path}")),
            None => Some(alias_of(m))
                .filter(|alias| qualified.contains(&**alias))
                .map(|alias| format!("use {path} as {alias}")),
        };
        let list: Vec<&str> = names.filter(|n| !own.contains(*n)).collect();
        let group = (!list.is_empty()).then(|| Import::Names(&path, list).to_string());
        alias.into_iter().chain(group).collect()
    };
    let mut header: Vec<String> = Vec::new();
    if !support.is_empty() {
        header.extend(lines_of(support_module, &mut support.iter().copied()));
    }
    if !support2.is_empty() {
        header.extend(lines_of(
            trunc::HUBSPOKE_MODULE,
            &mut support2.iter().copied(),
        ));
    }
    header.extend(extra_imports.iter().cloned());
    for (m, names) in &imports {
        if *m != support_module {
            header.extend(lines_of(m, &mut names.iter().map(String::as_str)));
        }
    }
    // (an override may bring a module's alias further down than another's group of that module)
    let alias_line_of = |line: &str| -> Option<String> {
        let (path, _) = use_group(line)?;
        let alias = format!("use {path} as {}", alias_of(library.module_at(path)?));
        header.contains(&alias).then_some(alias)
    };
    let mut seen_lines = HashSet::new();
    let passes = names.passed_on(module);
    for passed in &passes {
        let path = library.path_of(passed.path());
        let (unfoldable, line) = match passed {
            Import::All(_) => ("unfoldable ", Import::All(&path)),
            Import::Module(_, alias) => ("", Import::Module(&path, *alias)),
            Import::Names(_, names) => ("", Import::Names(&path, names.clone())),
        };
        let line = line.to_string();
        let _ = writeln!(text, "{unfoldable}pub {line}");
        seen_lines.insert(line);
    }
    for line in &header {
        for line in alias_line_of(line).iter().chain([line]) {
            if seen_lines.insert(line.clone()) {
                let _ = writeln!(text, "{line}");
            }
        }
    }
    text.push('\n');
    // The forecast can miss a constructor that only emission brings in (a definition unfolded on
    // the way), and it does not see the import lines of a hand-written override. So the pattern
    // variables that were recorded as printed (Emitter::pattern_vars: most, not all printers
    // record) are compared with the data constructors now known to be in scope: the module's
    // own, those its 'use' groups bring in bare, those of the overrides' 'use' lines, Prim's.
    // A collision is a hole of that declaration.
    for line in &extra_imports {
        bare_ctors.extend(constructors_in_use_group(em, library, line));
    }
    for q in declared() {
        if let Some(Defn::Data { cons, .. }) = em.entry(q).map(|e| &e.defn) {
            bare_ctors.extend(
                cons.iter()
                    .filter_map(|c| em.names.get(c))
                    .map(|n| n.local.clone()),
            );
        }
    }
    for d in &mut decls {
        let collisions: Vec<&str> = d
            .pattern_vars
            .iter()
            .filter(|x| bare_ctors.contains(*x) || PRIM_CONSTRUCTORS.contains(&x.as_str()))
            .map(|x| x.as_str())
            .collect();
        if !collisions.is_empty() && d.skipped.is_none() {
            d.paths.insert("hole");
            d.holes.push(format!(
                "pattern variables spelled like constructors in scope in this module, which antt will read as those constructors: {}",
                collisions.join(", ")
            ));
        }
    }
    let mut with_holes = 0;
    let mut skipped = 0;
    let mut hole_notes = Vec::new();
    for d in &decls {
        if let Some(why) = &d.skipped {
            skipped += 1;
            let _ = writeln!(text, "-- SKIPPED {}: {}\n", d.name.text, why);
            continue;
        }
        // every declaration block opens with a marker line naming it: 'agda2antt prune' keeps
        // or drops whole blocks by antt's verdict on that name
        let local = em
            .names
            .get(&d.name)
            .map(|n| n.local.clone())
            .unwrap_or_else(|| d.name.text.to_string());
        let _ = writeln!(text, "{MARKER}{local}");
        if !d.holes.is_empty() {
            with_holes += 1;
            // keyed "Module.local" — the antt name antt's report and the residue use — not by
            // the Agda qualified name, whose last segment differs for names out of named
            // submodules ('Aux.u' is 'Aux-u') and for collision-suffixed locals ('sect₁')
            hole_notes.push((format!("{module}.{local}"), d.holes.clone()));
            for h in &d.holes {
                for line in h.lines() {
                    let _ = writeln!(text, "-- HOLE: {line}");
                }
            }
        }
        text.push_str(&d.text);
        text.push_str("\n\n");
    }
    let names = name_rows(em, module, &decls);
    ModuleOut {
        module: module.to_string(),
        text,
        decls: decls.len(),
        passes_on: !passes.is_empty(),
        with_holes,
        skipped,
        hole_notes,
        names,
    }
}

/// The rows of emit-names.tsv for 'module': every Agda name whose antt name is in it, with
/// what became of the declaration that holds it (a constructor's is its data type's, a field's
/// its record's).
fn name_rows(em: &Emitter<'_>, module: &str, decls: &[Decl]) -> Vec<NameRow> {
    let by_unit: HashMap<&QName, &Decl> = decls.iter().map(|d| (&d.name, d)).collect();
    // the declaration that holds a name
    let unit_of_name = |q: &QName| -> QName {
        if let Some((owner, _)) = em.ctors.get(q) {
            owner.clone()
        } else if let Some(f) = em.fields.get(q) {
            f.record.clone()
        } else {
            q.clone()
        }
    };
    let mine: Vec<(&QName, &crate::names::Named, QName)> = em
        .names
        .all()
        .filter(|(q, n)| n.module == module && em.entry(q).is_some())
        .map(|(q, n)| (q, n, unit_of_name(q)))
        .collect();
    // what the passes before emission did to a definition is said on every row of the declaration
    // that holds it
    let mut pass_tags: HashMap<&QName, BTreeSet<&'static str>> = HashMap::new();
    for (q, _, unit) in &mine {
        for (set, tag) in [
            (&em.uncurried, "uncurried"),
            (&em.with_reordered, "with-reordered"),
            (&em.calls_passed_in, "calls-passed-in"),
        ] {
            if set.contains(*q) {
                pass_tags.entry(unit).or_default().insert(tag);
            }
        }
    }
    let mut rows = Vec::new();
    for (q, n, unit) in &mine {
        let e = em.entry(q).expect("filtered above");
        let decl = by_unit.get(unit);
        let record_constructor = em
            .ctors
            .get(*q)
            .is_some_and(|(owner, _)| em.records.contains_key(owner));
        let kind = if em.fields.contains_key(*q) {
            "field"
        } else if record_constructor {
            // (antt's records have no constructor: the row has no identifier)
            "record-constructor"
        } else {
            match &e.defn {
                Defn::Function(_) => "function",
                Defn::Data { .. } => "data",
                Defn::DataCons { .. } => "constructor",
                Defn::Record { .. } => "record",
                Defn::Axiom => "postulate",
                Defn::Prim => "primitive",
                Defn::Error => "function",
            }
        };
        let state = match decl {
            // (written where it is used, so that nothing is left out: Agda's name for a
            // pattern-matching λ, which may also be folded into a helper; a face function, an
            // interval-valued helper or a Level-valued function, of which antt has none:
            // 'ordered_units' leaves these out)
            None if !q.text.contains(".GeneralizeTel")
                && !q.text.contains(".generalizedField")
                && (q.text.contains(".extendedlambda")
                    || em.is_face_function(q)
                    || em.is_interval_function(q)
                    || em.is_level_function(q)) =>
            {
                "inline"
            }
            // (anything else for which no declaration was made: an override's '-- drops:' line
            // names it, or it is one of Agda's own generalization records, their constructors
            // and fields)
            None => "skipped",
            Some(d) if d.overridden => "override",
            Some(d) if d.skipped.is_some() => "skipped",
            Some(d) if !d.holes.is_empty() => "hole",
            Some(_) => "whole",
        };
        let mut paths: BTreeSet<&'static str> = decl.map(|d| d.paths.clone()).unwrap_or_default();
        if decl.is_some()
            && let Some(tags) = pass_tags.get(unit)
        {
            paths.extend(tags);
        }
        rows.push(NameRow {
            agda: q.text.to_string(),
            module: n.found_in.clone(),
            declared_in: n.module.clone(),
            identifier: if record_constructor {
                "-".to_string()
            } else {
                n.local.clone()
            },
            kind,
            state,
            paths: paths.into_iter().collect(),
            projection: em
                .fields
                .contains_key(*q)
                .then(|| format!(".{}", em.field_local(q))),
            // (a truncation's squash constructor is written under a '-- @generated' line of its
            // own inside its data declaration's text, decl.rs: that block is what 'prune' keeps
            // or drops for it)
            // (an override replaces the whole declaration's text, that block with it)
            unit: if em.ctors.get(*q).is_some_and(|(owner, _)| {
                em.squash_of(owner).is_some_and(|(sq, _)| sq == **q)
                    && by_unit.get(owner).is_some_and(|d| !d.overridden)
            }) {
                n.local.clone()
            } else {
                em.names
                    .get(unit)
                    .map(|u| u.local.clone())
                    .unwrap_or_else(|| unit.text.to_string())
            },
        });
    }
    // (several names of one module can share their Agda text, where-bound names of different
    // parents: the identifier tells them apart, and the order must not be the map's)
    rows.sort_by(|a, b| (&a.agda, &a.identifier, &a.unit).cmp(&(&b.agda, &b.identifier, &b.unit)));
    rows
}

/// A declaration's first line without the marks in front of it, nor the indentation that it has in a `mutual` block.
pub fn without_marks(line: &str) -> &str {
    let line = line.trim_start();
    let line = line.strip_prefix("abbrev ").unwrap_or(line);
    line.strip_prefix("pub ").unwrap_or(line)
}

fn read_override(file: &std::path::Path) -> Option<String> {
    std::fs::read_to_string(file)
        .ok()
        .map(|text| unbroken(&text))
}

/// `text` with each `use` or `from` line, signature and head of a data type on one line, as it is written where it fits on one:
/// `antt fmt` breaks the long ones, and the translator reads them by the line.
fn unbroken(text: &str) -> String {
    let is_a_head = |line: &str| {
        let (word, rest) = without_marks(line).split_once(' ').unwrap_or_default();
        let past_levels = rest.strip_prefix('{').and_then(|it| it.split_once("} "));
        word == "data"
            || Import::read(without_marks(line)).is_some()
            || (past_levels.map_or(rest, |it| it.1).split(' ').next()) == Some(":")
    };
    // (the indentation of the head that is being gathered)
    let (mut lines, mut head) = (Vec::<String>::new(), None);
    for line in text.lines() {
        let code = line.trim_start();
        let (indent, closes) = (line.len() - code.len(), code.starts_with([')', '}', ']']));
        let goes_on = head.is_some_and(|head| indent > head || indent == head && closes);
        match lines.last_mut() {
            Some(last) if goes_on && !code.starts_with("--") => {
                if code.starts_with([')', '}']) {
                    let spaced = last.ends_with(';') || last.ends_with("!,");
                    last.truncate(last.trim_end_matches([',', ';']).len());
                    last.extend(spaced.then_some(' '));
                } else if !last.ends_with('(') && !last.ends_with(".{")
                    || code.starts_with(['-', '!'])
                {
                    last.push(' ');
                }
                let first_case = code.strip_prefix("| ").filter(|_| last.ends_with(" [ "));
                last.push_str(first_case.unwrap_or(code));
            }
            _ => {
                head = is_a_head(line).then_some(indent);
                lines.push(line.to_string());
            }
        }
        if line.ends_with(" where") || line.contains(" --") {
            head = None;
        }
    }
    lines.join("\n") + "\n"
}

/// The line of `text` that states `local`'s type (`f : T`, `f {ℓ} : T`, or a data type's head
/// line), with its whitespace collapsed and no space before a comma (`antt fmt` writes a tuple's
/// comma tight, the translator spaced, so the two compare equal).
fn sig_line(text: &str, local: &str) -> Option<String> {
    text.lines()
        .map(without_marks)
        .find(|l| {
            l.starts_with(&format!("{local} :"))
                || l.starts_with(&format!("{local} {{"))
                || l.starts_with(&format!("data {local} "))
        })
        .map(|l| {
            l.split_whitespace()
                .collect::<Vec<_>>()
                .join(" ")
                .replace(" ,", ",")
        })
}

/// Whether an override's signature line `theirs` is still the generated one `ours`: equal up to
/// α; or, where the generated line has translator holes (`?`), equal everywhere except at the
/// holes, which the override fills in — a signature with a hole is never admitted, so the override
/// is the only way it gets one, and the rest of the line still guards against staleness.
fn override_still_applies(theirs: Option<&str>, ours: Option<&str>) -> bool {
    match (theirs.map(alpha_normal), ours.map(alpha_normal)) {
        (Some(t), Some(o)) => fills_holes(&o, &t),
        _ => false,
    }
}

/// An override file's text as it is spliced into its module: the marker line, then everything
/// but its `use` and `from` lines (returned apart). `antt fmt` leaves a blank line after them; the
/// body still follows the marker directly.
fn spliced_override(module: &str, local: &str, text: &str) -> (String, Vec<String>) {
    let mut body = String::new();
    let mut imports = Vec::new();
    for line in text.lines() {
        if Import::read(line).is_some() {
            imports.push(line.to_string());
        } else {
            body.push_str(line);
            body.push('\n');
        }
    }
    let body: String = body
        .lines()
        .skip_while(|l| l.trim().is_empty() || l.starts_with("-- Modified by "))
        .collect::<Vec<_>>()
        .join("\n");
    let block = format!(
        "-- OVERRIDE (hand-written: overrides/{module}/{local}.antt)\n{}",
        body.trim_end()
    );
    (block, imports)
}

/// 'ours' with each '?' standing for any text: does 'theirs' match it? (The pieces between the
/// holes must occur in order, the first as a prefix and the last as a suffix.)
fn fills_holes(ours: &str, theirs: &str) -> bool {
    // a hole is a '?' standing alone as a token (possibly against brackets: '{A = ?}'), not a
    // '?' inside a name such as '_≤?_'
    let bytes = ours.as_bytes();
    let opens = |c: u8| c.is_ascii_whitespace() || b"({[".contains(&c);
    let closes = |c: u8| c.is_ascii_whitespace() || b")}],".contains(&c);
    let mut pieces: Vec<&str> = Vec::new();
    let mut start = 0;
    for (i, &c) in bytes.iter().enumerate() {
        if c == b'?'
            && (i == 0 || opens(bytes[i - 1]))
            && (i + 1 == bytes.len() || closes(bytes[i + 1]))
        {
            pieces.push(&ours[start..i]);
            start = i + 1;
        }
    }
    pieces.push(&ours[start..]);
    if pieces.len() == 1 {
        return ours == theirs;
    }
    let (first, last) = (pieces[0], pieces[pieces.len() - 1]);
    if !theirs.starts_with(first)
        || !theirs.ends_with(last)
        || theirs.len() < first.len() + last.len()
    {
        return false;
    }
    let mut rest = &theirs[first.len()..theirs.len() - last.len()];
    for p in &pieces[1..pieces.len() - 1] {
        match rest.find(p) {
            Some(i) => rest = &rest[i + p.len()..],
            None => return false,
        }
    }
    true
}

/// A signature line with its explicit and implicit binder names replaced by their positions, so
/// two lines that differ only in the choice of binder names (the translator renames a binder
/// that collides with a top-level name of the module) compare equal.
fn alpha_normal(line: &str) -> String {
    // binder introductions look like "(name :" and "{name :", and "{ -name :" for a hidden
    // binder that begins with a hyphen, where a space follows the brace (antt.rs 'braced')
    let mut names: Vec<String> = Vec::new();
    let toks: Vec<&str> = line.split(' ').collect();
    for (k, w) in toks.windows(2).enumerate() {
        if w[1] != ":" {
            continue;
        }
        if let Some(n) = w[0].strip_prefix('(').or_else(|| w[0].strip_prefix('{'))
            && !n.is_empty()
        {
            names.push(n.to_string());
        } else if k > 0 && toks[k - 1] == "{" && w[0].starts_with('-') {
            names.push(w[0].to_string());
        }
    }
    let lookup = |t: &str| names.iter().position(|n| n == t).map(|k| format!("#{k}"));
    toks.iter()
        .enumerate()
        .map(|(ti, t)| {
            // a named implicit argument's label '{A = …}' and a λ binder 'x.' are not uses
            if toks.get(ti + 1) == Some(&"=") || t.ends_with('.') {
                return t.to_string();
            }
            // a token may carry leading '(' / '{' and trailing ')' / '}' / ',' punctuation
            let lead: String = t.chars().take_while(|c| *c == '(' || *c == '{').collect();
            let rest = &t[lead.len()..];
            let trail: String = rest
                .chars()
                .rev()
                .take_while(|c| matches!(c, ')' | '}' | ','))
                .collect();
            let core = &rest[..rest.len() - trail.len()];
            let trail: String = trail.chars().rev().collect();
            // a projection from a binder is one term, written '(x).f' or 'x.f'
            let (lead, head, fields) = match (core.split_once(")."), lead.strip_suffix('(')) {
                (Some((x, _)), Some(lead)) if !x.contains('.') => (lead, x, &core[x.len() + 1..]),
                // (also the last argument of an application that is projected from, 'x).f')
                _ => {
                    let (x, fields) = core.split_at(core.find(['.', ')']).unwrap_or(core.len()));
                    (&*lead, x, fields)
                }
            };
            let head = lookup(head).unwrap_or_else(|| head.to_string());
            format!("{lead}{head}{fields}{trail}")
        })
        .collect::<Vec<_>>()
        .join(" ")
}

#[cfg(test)]
mod tests {
    /// names_before_uses: the given order stands where nothing asks otherwise; a name comes
    /// before its use; where the needs go round, what is left keeps its order.
    #[test]
    fn a_cycle_s_members_are_placed_names_before_uses() {
        let order = |n: usize, edges: &[(usize, usize)]| {
            super::names_before_uses(n, &|i, j| edges.contains(&(i, j)))
        };
        assert_eq!(order(4, &[]), vec![0, 1, 2, 3]);
        // (2 names 3: 3 moves before 2, the rest stands)
        assert_eq!(order(4, &[(2, 3)]), vec![0, 1, 3, 2]);
        // (a chain against the order: 0 names 1 names 2)
        assert_eq!(order(3, &[(0, 1), (1, 2)]), vec![2, 1, 0]);
        // (1 and 2 name each other: 0 and 3 are placed, the two keep their order; 4, which
        // names 1, stays behind them too)
        assert_eq!(order(5, &[(1, 2), (2, 1), (4, 1)]), vec![0, 3, 1, 2, 4]);
    }

    /// A module's alias, and the words through which a text may mention one.
    #[test]
    fn a_qualified_name_goes_through_its_modules_alias() {
        use super::{alias_of, before_a_dot};
        assert_eq!(alias_of("Base.Sigma"), "Base⋅Sigma");
        assert_eq!(alias_of("Shelf"), "Shelf⋅");
        let mut found = std::collections::BTreeSet::new();
        let text = "f : Base⋅Sigma.Σ A (Shelf⋅.item x)\nf = {a = A⋅B⋅C._+_} Sub-T R.fst x.snd\n";
        before_a_dot(text, &mut found);
        let found: Vec<&str> = found.into_iter().collect();
        assert_eq!(found, ["A⋅B⋅C", "Base⋅Sigma", "R", "Shelf⋅", "x"]);
    }

    use super::fills_holes;

    #[test]
    fn a_known_name_is_told_by_its_file_as_well_as_its_text() {
        use crate::syntax::QName;
        let name = |text: &str, module_hash: u64| QName {
            text: text.into(),
            idx: 1,
            module_hash,
        };
        const ID_EQUIV: &str = "Cubical.Foundations.Equiv.Base.idEquiv";
        // the library's own, and a namesake of a file Cubical.agda
        assert!(name(ID_EQUIV, 10164359873053578920).is(ID_EQUIV));
        assert!(!name(ID_EQUIV, 905512288029696967).is(ID_EQUIV));
        // the longest known file decides: Agda.Primitive.Cubical's names are not Agda.Primitive's
        assert!(
            name("Agda.Primitive.Cubical.I", 17266683046914518736).is("Agda.Primitive.Cubical.I")
        );
        assert!(
            !name("Agda.Primitive.Cubical.I", 10880583612240331187).is("Agda.Primitive.Cubical.I")
        );
        assert!(name("Agda.Primitive.lsuc", 10880583612240331187).is("Agda.Primitive.lsuc"));
        assert!(!name("Agda.Primitive.lsuc", 1).is("Agda.Primitive.lsuc"));
        // a name declared in a nested module of a known file, and a constructor under its type
        assert!(
            name(
                "Agda.Builtin.Cubical.HCompU.Helpers.fill",
                1341489570009264285
            )
            .is("Agda.Builtin.Cubical.HCompU.Helpers.fill")
        );
        assert!(
            name("Agda.Builtin.Nat.Nat.suc", 13537827747504913145).is("Agda.Builtin.Nat.Nat.suc")
        );
        // a file's own name is not under it, and a text under no known file is decided by itself
        assert_eq!(super::known_file("Agda.Primitive"), None);
        assert_eq!(super::known_file("Agda.Primitives.x"), None);
        // a file of the library under a known file's path is not that file
        assert_eq!(
            super::known_file("Cubical.Foundations.HLevels.Extend.x"),
            None
        );
        assert_eq!(
            super::known_file("Cubical.Foundations.HLevels.isOfHLevel").map(|(file, _)| file),
            Some("Cubical.Foundations.HLevels")
        );
        assert!(name("Cubical.Foundations.HLevels.Extend.x", 5).genuine());
        assert!(!name("Agda.Builtin.Sigma.Σ", 5).genuine());
        // the tables and the match of texts ask it too: a namesake of PathP is no built-in
        let pathp = super::term::PATHP;
        assert_eq!(pathp, "Agda.Primitive.Cubical.PathP");
        assert!(super::term::is_builtin(&name(pathp, 17266683046914518736)));
        assert!(!super::term::is_builtin(&name(pathp, 905512288029696967)));
        assert!(name("M.f", 7).is("M.f") && !name("M.f", 7).is("M.g"));
    }

    /// Emitter::new's owner of a constructor that two data types list: the one its own entry
    /// names, in either order of the entries (a module-application copy that is left as Agda
    /// shows it can list the original's constructor, with another number of parameters).
    #[test]
    fn a_constructor_two_types_list_belongs_to_the_one_its_entry_names() {
        use super::{Emitter, Library};
        use crate::names::Names;
        let set = "(sort (slit 0))";
        let e = |name: &str, idx: usize, defn: &str| {
            format!("(entry [\"{name}\" {idx} 9] (type {set}) {defn} (fixity non unrelated))\n")
        };
        let q = |name: &str, idx: usize| format!("[\"{name}\" {idx} 9]");
        let original = e(
            "P.T",
            1,
            &format!("(data 1 {} {})", q("P.T.one", 2), q("P.T.two", 3)),
        ) + &e("P.T.one", 2, &format!("(data-cons {} w)", q("P.T", 1)))
            + &e("P.T.two", 3, &format!("(data-cons {} w)", q("P.T", 1)));
        let copy = e(
            "U._.T",
            4,
            &format!("(data 0 {} {})", q("U._.one", 5), q("P.T.two", 3)),
        ) + &e("U._.one", 5, &format!("(data-cons {} w)", q("U._.T", 4)));
        for dump in [format!("{original}{copy}"), format!("{copy}{original}")] {
            let lib = Library::parse(&dump).unwrap();
            let mut names = Names::new(Vec::new());
            let entries: Vec<_> = lib.order.iter().map(|q| lib.entries[q].clone()).collect();
            names.assign(&entries);
            let em = Emitter::new(&lib, &names, false);
            let owner = |c: &str| {
                let (_, (ty, pars)) = em
                    .ctors
                    .iter()
                    .find(|(k, _)| &*k.text == c)
                    .unwrap_or_else(|| panic!("no {c}"));
                (ty.text.to_string(), *pars)
            };
            assert_eq!(owner("P.T.two"), ("P.T".to_string(), 1), "{dump}");
            assert_eq!(owner("P.T.one"), ("P.T".to_string(), 1));
            assert_eq!(owner("U._.one"), ("U._.T".to_string(), 0));
        }
    }

    /// Emitter::uniform_pars, on hand-made entries: 'c : D … → D p̄' for each type D.
    #[test]
    fn the_parameters_that_stay_parameters() {
        use super::{Emitter, Library};
        use crate::names::Names;
        // (a name is told from another by its index, so each gets one of its own; one of Agda's is
        // known only with its file's hash: QName::is)
        let q = |name: &str| {
            let index = name
                .bytes()
                .fold(7u64, |h, b| (h * 31 + u64::from(b)) % 1_000_003);
            let file = super::known_file(name).map_or(9, |(_, hash)| hash);
            format!("[\"{name}\" {index} {file}]")
        };
        let d = |name: &str, args: &[&str]| {
            let args: String = args.iter().map(|a| format!(" (arg vrw {a})")).collect();
            format!("(def {}{args})", q(name))
        };
        let pi = |dom: &str, cod: &str| format!("(pi vrw \"x\" {dom} {cod})");
        let marked = |info: &str, dom: &str, cod: &str| format!("(pi {info} \"x\" {dom} {cod})");
        let (set, nat, level) = (
            "(sort (slit 0))",
            d("N", &[]),
            d("Agda.Primitive.Level", &[]),
        );
        let suc = |t: &str| format!("(con {} (arg vrw {t}))", q("N.s"));
        let lsuc = |t: &str| d("Agda.Primitive.lsuc", &[t]);
        // (name, how many parameters Agda counts, the type's type, the constructor's type, how many stay)
        let types: Vec<(&str, usize, String, String, usize)> = vec![
            // (n : N), c : Same n → Same n
            (
                "Same",
                1,
                pi(&nat, set),
                pi(
                    &nat,
                    &pi(&d("Same", &["(var 0)"]), &d("Same", &["(var 1)"])),
                ),
                1,
            ),
            // (m n : N), c : Second m (s n) → Second m n
            (
                "Second",
                2,
                pi(&nat, &pi(&nat, set)),
                pi(
                    &nat,
                    &pi(
                        &nat,
                        &pi(
                            &d("Second", &["(var 1)", &suc("(var 0)")]),
                            &d("Second", &["(var 2)", "(var 1)"]),
                        ),
                    ),
                ),
                1,
            ),
            // (m n : N), c : First (s m) n → First m n: the one after it goes with it
            (
                "First",
                2,
                pi(&nat, &pi(&nat, set)),
                pi(
                    &nat,
                    &pi(
                        &nat,
                        &pi(
                            &d("First", &[&suc("(var 1)"), "(var 0)"]),
                            &d("First", &["(var 2)", "(var 1)"]),
                        ),
                    ),
                ),
                0,
            ),
            // (ℓ : Level) (n : N), c : Lev (lsuc ℓ) n → Lev ℓ n: a level alone makes no index
            (
                "Lev",
                2,
                pi(&level, &pi(&nat, set)),
                pi(
                    &level,
                    &pi(
                        &nat,
                        &pi(
                            &d("Lev", &[&lsuc("(var 1)"), "(var 0)"]),
                            &d("Lev", &["(var 2)", "(var 1)"]),
                        ),
                    ),
                ),
                2,
            ),
            // (ℓ : Level) (n : N), c : Quiet ℓ (s n) → Quiet ℓ n: a level that is the same is no bar
            (
                "Quiet",
                2,
                pi(&level, &pi(&nat, set)),
                pi(
                    &level,
                    &pi(
                        &nat,
                        &pi(
                            &d("Quiet", &["(var 1)", &suc("(var 0)")]),
                            &d("Quiet", &["(var 2)", "(var 1)"]),
                        ),
                    ),
                ),
                1,
            ),
            // (ℓ : Level) (n : N), c : Both (lsuc ℓ) (s n) → Both ℓ n: what stands at the level's place
            // would be left out
            (
                "Both",
                2,
                pi(&level, &pi(&nat, set)),
                pi(
                    &level,
                    &pi(
                        &nat,
                        &pi(
                            &d("Both", &[&lsuc("(var 1)"), &suc("(var 0)")]),
                            &d("Both", &["(var 2)", "(var 1)"]),
                        ),
                    ),
                ),
                2,
            ),
            // (n : N) (ℓ : Level), c : After (s n) ℓ → After n ℓ: the level would go after the colon
            (
                "After",
                2,
                pi(&nat, &pi(&level, set)),
                pi(
                    &nat,
                    &pi(
                        &level,
                        &pi(
                            &d("After", &[&suc("(var 1)"), "(var 0)"]),
                            &d("After", &["(var 2)", "(var 1)"]),
                        ),
                    ),
                ),
                2,
            ),
            // (n : N) : Level → Set, c : (ℓ : Level) → Index (s n) ℓ → Index n ℓ: a level as an index
            (
                "Index",
                1,
                pi(&nat, &pi(&level, set)),
                pi(
                    &nat,
                    &pi(
                        &level,
                        &pi(
                            &d("Index", &[&suc("(var 1)"), "(var 0)"]),
                            &d("Index", &["(var 2)", "(var 1)"]),
                        ),
                    ),
                ),
                1,
            ),
            // (n : N) : .N → Set, c : (x : N) → DotIndex (s n) x → DotIndex n x: an irrelevant index, and
            // nothing marked in the constructor's own binders
            (
                "DotIndex",
                1,
                pi(&nat, &marked("viw", &nat, set)),
                pi(
                    &nat,
                    &pi(
                        &nat,
                        &pi(
                            &d("DotIndex", &[&suc("(var 1)"), "(var 0)"]),
                            &d("DotIndex", &["(var 2)", "(var 1)"]),
                        ),
                    ),
                ),
                1,
            ),
            // (n : N), c : .(x : N) → Dot (s n) → Dot n: an irrelevant field
            (
                "Dot",
                1,
                pi(&nat, set),
                pi(
                    &nat,
                    &marked(
                        "viw",
                        &nat,
                        &pi(&d("Dot", &[&suc("(var 1)")]), &d("Dot", &["(var 2)"])),
                    ),
                ),
                1,
            ),
            // (@0 m : N) (n : N), c : Erased m (s n) → Erased m n: an erased parameter
            (
                "Erased",
                2,
                marked("vr0", &nat, &pi(&nat, set)),
                pi(
                    &nat,
                    &pi(
                        &nat,
                        &pi(
                            &d("Erased", &["(var 1)", &suc("(var 0)")]),
                            &d("Erased", &["(var 2)", "(var 1)"]),
                        ),
                    ),
                ),
                2,
            ),
            // (f : .(x : N) → N) (n : N), c : Inside f (s n) → Inside f n: a mark inside a parameter's type
            (
                "Inside",
                2,
                pi(&marked("viw", &nat, &nat), &pi(&nat, set)),
                pi(
                    &marked("viw", &nat, &nat),
                    &pi(
                        &nat,
                        &pi(
                            &d("Inside", &["(var 1)", &suc("(var 0)")]),
                            &d("Inside", &["(var 2)", "(var 1)"]),
                        ),
                    ),
                ),
                2,
            ),
            // (n : N), @0 c : ErasedCon (s n) → ErasedCon n: an erased constructor (marked below)
            (
                "ErasedCon",
                1,
                pi(&nat, set),
                pi(
                    &nat,
                    &pi(
                        &d("ErasedCon", &[&suc("(var 0)")]),
                        &d("ErasedCon", &["(var 1)"]),
                    ),
                ),
                1,
            ),
            // (n : N), c : (ℓ : Level) → Field (s n) → Field n: a level as a constructor's field
            (
                "Field",
                1,
                pi(&nat, set),
                pi(
                    &nat,
                    &pi(
                        &level,
                        &pi(&d("Field", &[&suc("(var 1)")]), &d("Field", &["(var 2)"])),
                    ),
                ),
                1,
            ),
        ];
        let dump: String = (types.iter())
            .map(|(name, pars, ty, con, _)| {
                format!(
                    "(entry {} (type {ty}) (data {pars} {}) (fixity non unrelated))\n(entry {} (type {con}) (data-cons {} {}) (fixity non unrelated))\n",
                    q(name),
                    q(&format!("{name}.c")),
                    q(&format!("{name}.c")),
                    q(name),
                    if *name == "ErasedCon" { "0" } else { "w" }
                )
            })
            .collect();
        let lib = Library::parse(&dump).unwrap();
        let mut names = Names::new(Vec::new());
        let entries: Vec<_> = lib.order.iter().map(|q| lib.entries[q].clone()).collect();
        names.assign(&entries);
        let em = Emitter::new(&lib, &names, false);
        for (name, _, _, _, stay) in &types {
            let q = lib.order.iter().find(|q| &*q.text == *name).unwrap();
            assert_eq!(em.uniform_pars(q), *stay, "{name}");
        }
    }

    /// A listed constructor that has NO entry (its file's dump is not among those emitted) is kept
    /// by a type of its own file alone: not by a copy of another file, even one that prints under
    /// the very name the original has ('module N = Z.B.N a using (one)' inside a file A/B.agda,
    /// of the N that A.agda's module B declares: both types print as A.B.N.T).
    #[test]
    fn a_constructor_without_an_entry_is_kept_by_a_type_of_its_own_file_alone() {
        use super::{Emitter, Library};
        use crate::names::Names;
        let set = "(sort (slit 0))";
        let e = |name: &str, idx: usize, file: usize, defn: &str| {
            format!(
                "(entry [\"{name}\" {idx} {file}] (type {set}) {defn} (fixity non unrelated))\n"
            )
        };
        let q = |name: &str, idx: usize, file: usize| format!("[\"{name}\" {idx} {file}]");
        // file 8 (A/B.agda): the copy, which lists file 9's 'two'; nothing of file 9 is dumped
        let copy = e(
            "A.B.N.T",
            4,
            8,
            &format!(
                "(data 0 {} {})",
                q("A.B.N.one", 5, 8),
                q("A.B.N.T.two", 3, 9)
            ),
        ) + &e(
            "A.B.N.one",
            5,
            8,
            &format!("(data-cons {} w)", q("A.B.N.T", 4, 8)),
        );
        // file 7: a data type whose own constructor has no entry either: kept, it is of its file
        let own = e("M.D", 1, 7, &format!("(data 2 {})", q("M.D.c", 2, 7)));
        let lib = Library::parse(&format!("{copy}{own}")).unwrap();
        let mut names = Names::new(Vec::new());
        let entries: Vec<_> = lib.order.iter().map(|q| lib.entries[q].clone()).collect();
        names.assign(&entries);
        let em = Emitter::new(&lib, &names, false);
        let owner = |c: &str| {
            em.ctors
                .iter()
                .find(|(k, _)| &*k.text == c)
                .map(|(_, (ty, pars))| (ty.text.to_string(), *pars))
        };
        assert_eq!(owner("A.B.N.T.two"), None);
        assert_eq!(owner("A.B.N.one"), Some(("A.B.N.T".to_string(), 0)));
        assert_eq!(owner("M.D.c"), Some(("M.D".to_string(), 2)));
        // what nothing keeps is emitted by nothing, so that a use of it is a hole
        let emitted = |c: &str| em.emitted.iter().any(|k| &*k.text == c);
        assert!(!emitted("A.B.N.T.two") && emitted("A.B.N.one") && emitted("M.D.c"));
    }

    /// Emitter::invent and invent_family against adversarial spellings: whatever is spelled
    /// like the next candidate, and whichever of two inventions comes first, the two get
    /// different names.
    #[test]
    fn an_invented_name_is_never_the_spelling_of_anything_else() {
        use super::{Emitter, Library};
        use crate::names::{Names, subscript};
        use std::collections::HashSet;
        // definitions of another module M: 'split' in its submodule g, 'λ₀' in its submodule
        // h, 'a' in its submodule self: spelled 'g-split', 'h-λ₀' and 'self-a'
        let axiom = |name: &str, idx: usize| {
            format!(
                "(entry [\"{name}\" {idx} 9] (type (sort (set (unknown)))) (axiom) (fixity non unrelated))\n"
            )
        };
        let lib = Library::parse(&format!(
            "{}{}{}",
            axiom("M.g.split", 1),
            axiom("M.h.λ₀", 2),
            axiom("M.self.a", 3)
        ))
        .unwrap();
        let root = std::env::temp_dir().join(format!("agda2antt-invent-{}", std::process::id()));
        std::fs::create_dir_all(&root).unwrap();
        std::fs::write(root.join("M.agda"), "").unwrap();
        let mut names = Names::new(vec![root.clone()]);
        let entries: Vec<_> = lib.order.iter().map(|q| lib.entries[q].clone()).collect();
        names.assign(&entries);
        let _ = std::fs::remove_dir_all(&root);
        assert!(names.any_spelled("g-split") && names.any_spelled("h-λ₀"));
        let em = Emitter::new(&lib, &names, false);
        let taboo: HashSet<String> = ["own-split".to_string()].into();
        let numbered = |base: &'static str| (0..).map(move |k| format!("{base}-λ{}", subscript(k)));
        // a definition that could be imported
        assert_eq!(
            em.invent(Emitter::primed("g-split"), &taboo, true),
            "g-split'"
        );
        assert_eq!(em.invent(numbered("h"), &taboo, true), "h-λ₁");
        // one of the module's own names
        assert_eq!(
            em.invent(Emitter::primed("own-split"), &taboo, true),
            "own-split'"
        );
        // a helper of an earlier declaration
        em.current_locals.borrow_mut().insert("k-λ₀".to_string());
        assert_eq!(em.invent(numbered("k"), &taboo, true), "k-λ₁");
        // an earlier invention for the same declaration, which is noted
        assert_eq!(em.invent(numbered("k"), &taboo, true), "k-λ₂");
        assert_eq!(em.invented.borrow().get("g-split'"), Some(&true));
        // a primed candidate that is itself taken
        em.current_locals
            .borrow_mut()
            .insert("g-split''".to_string());
        assert_eq!(
            em.invent(Emitter::primed("g-split"), &taboo, true),
            "g-split'''"
        );
        // a family whose LAST member alone clashes, with an own name and with an earlier
        // declaration's helper; and an empty family
        em.invented.borrow_mut().clear();
        let last = ["x".to_string(), "split".to_string()];
        assert_eq!(
            em.invent_family(Emitter::primed("own"), &last, &taboo),
            "own'-"
        );
        let last = ["x".to_string(), "λ₀".to_string()];
        assert_eq!(em.invent_family(Emitter::primed("k"), &last, &taboo), "k'-");
        assert_eq!(
            em.invent_family(Emitter::primed("self"), &[], &taboo),
            "self-"
        );
        // an abandoned rendering's invention is taken back with it (fold.rs Snapshot)
        em.invented.borrow_mut().clear();
        let snap = em.snapshot();
        assert_eq!(em.invent(numbered("m"), &taboo, true), "m-λ₀");
        em.restore(&snap);
        assert_eq!(em.invent(numbered("m"), &taboo, true), "m-λ₀");
        // a where block's names and a helper of the definition, whichever comes first: a
        // function called 'self' (or an operator 'self_', whose helpers are named by its parts)
        // with a field 'λ₀'
        let fields = ["λ₀".to_string(), "other".to_string()];
        em.invented.borrow_mut().clear();
        assert_eq!(
            em.invent_family(Emitter::primed("self"), &fields, &taboo),
            "self-"
        );
        assert_eq!(em.invented.borrow().get("self-λ₀"), Some(&false));
        assert_eq!(em.invent(numbered("self"), &taboo, true), "self-λ₁");
        // (another clause's where block of the same declaration takes the same names: neither
        // block is in scope in the other)
        let again = em.invent_family(Emitter::primed("self"), &fields, &taboo);
        assert_eq!(again, "self-");
        em.invented.borrow_mut().clear();
        assert_eq!(em.invent(numbered("self"), &taboo, true), "self-λ₀");
        assert_eq!(
            em.invent_family(Emitter::primed("self"), &fields, &taboo),
            "self'-"
        );
        // a field spelled like a definition of a module called 'self' (the whole family moves)
        em.invented.borrow_mut().clear();
        let fields = ["a".to_string(), "b".to_string()];
        assert_eq!(
            em.invent_family(Emitter::primed("self"), &fields, &taboo),
            "self'-"
        );
        assert_eq!(em.invented.borrow().get("self'-b"), Some(&false));
    }

    #[test]
    fn an_override_s_use_line_is_read_in_every_shape() {
        use super::use_group;
        let plain = Some(("l.Shelf", vec![("Shelf", "Shelf"), ("item", "item")]));
        assert_eq!(use_group("use l.Shelf.{Shelf, item}"), plain);
        assert_eq!(use_group("use l.Shelf.{Shelf, item} -- a comment"), plain);
        assert_eq!(use_group("from l.Shelf use Shelf, item"), plain);
        assert_eq!(
            use_group("use l.A.Shelf.{Shelf, item as it}"),
            Some(("l.A.Shelf", vec![("Shelf", "Shelf"), ("item", "it")]))
        );
        assert_eq!(use_group("use l.Shelf as Shelf⋅"), None);
        assert_eq!(use_group("keep : ℕ"), None);
    }

    #[test]
    fn the_constructor_lists_match_their_sources() {
        // every constructor of antt's built-in module is refl or in PRIM_CONSTRUCTORS
        let prim = include_str!("../../../../crates/antt-elab/prelude/Prim.antt");
        let mut constructors: Vec<&str> = Vec::new();
        let mut in_data = false;
        for line in prim.lines() {
            if line.starts_with("pub data ") {
                in_data = true;
            } else if !line.starts_with(' ') && !line.trim().is_empty() {
                in_data = false;
            } else if in_data && let Some((name, _)) = line.trim().split_once(" : ") {
                constructors.push(name.trim_start_matches("| ").trim());
            }
        }
        assert!(constructors.contains(&"refl"), "{constructors:?}");
        constructors.retain(|c| *c != "refl");
        constructors.sort();
        let mut listed = super::PRIM_CONSTRUCTORS.to_vec();
        listed.sort();
        assert_eq!(constructors, listed);
        // and a rewritten truncation's are what Trunc names
        use super::trunc::Trunc;
        let mut generated: Vec<&str> = [Trunc::Set, Trunc::Groupoid]
            .iter()
            .flat_map(|t| [t.hub(), t.spoke()])
            .collect();
        generated.sort();
        generated.dedup();
        let mut listed = super::trunc::GENERATED_CONSTRUCTORS.to_vec();
        listed.sort();
        assert_eq!(generated, listed);
    }

    #[test]
    fn a_header_note_wraps_at_the_width_of_a_line() {
        let lines = super::comment_lines(
            "(cubical-0.9, Agda 2.8.0). Do not edit by hand: regenerate (port/cubical/regen.sh). Only the declarations antt admits are kept here; the rest, and why, are the residue tables that regeneration writes into its work directory (tools/agda2antt/README.md).",
        );
        assert_eq!(
            lines,
            [
                "-- (cubical-0.9, Agda 2.8.0). Do not edit by hand: regenerate (port/cubical/regen.sh). Only the",
                "-- declarations antt admits are kept here; the rest, and why, are the residue tables that",
                "-- regeneration writes into its work directory (tools/agda2antt/README.md).",
            ]
        );
        assert!(super::comment_lines("").is_empty());
    }

    use super::{Emitter, Library};
    use crate::names::Names;
    use crate::syntax::{
        Arg, ArgInfo, Assoc, Binder, Clause, Defn, Entry, Fixity, Pattern, QName, Term, Visibility,
    };
    use std::collections::HashMap;
    use std::rc::Rc;

    fn q(name: &str, idx: u64) -> QName {
        QName {
            text: name.into(),
            idx,
            module_hash: 1,
        }
    }
    fn vis(t: Rc<Term>) -> Arg<Rc<Term>> {
        Arg {
            info: ArgInfo {
                visibility: Visibility::Visible,
                relevant: true,
                omega: true,
            },
            value: t,
        }
    }
    fn hid(t: Rc<Term>) -> Arg<Rc<Term>> {
        Arg {
            info: ArgInfo {
                visibility: Visibility::Hidden,
                relevant: true,
                omega: true,
            },
            value: t,
        }
    }
    fn v(i: usize) -> Rc<Term> {
        Rc::new(Term::Var(i, vec![]))
    }
    fn pat(p: Pattern) -> Arg<Pattern> {
        Arg {
            info: ArgInfo {
                visibility: Visibility::Visible,
                relevant: true,
                omega: true,
            },
            value: p,
        }
    }
    fn entry(name: QName, ty: Term, defn: Defn) -> Entry {
        Entry {
            name,
            ty: Rc::new(ty),
            defn,
            fixity: Fixity {
                assoc: Assoc::Non,
                prec: None,
            },
            principal: crate::syntax::Principal::NotSaid,
        }
    }

    #[test]
    fn a_copattern_definitions_own_redexes_reduce_by_its_clauses() {
        // record R (A : Set) : Set { fst snd }, with one parameter; g : (x : A) → R A by
        //   g x .fst = x
        //   g x .snd y = y        (a field of function type, taking one more argument)
        let (r, mk, fst, snd, g) = (q("R", 1), q("mk", 2), q("fst", 3), q("snd", 4), q("g", 5));
        let set = Term::Sort(crate::syntax::Sort::Set(Rc::new(Term::Unknown)));
        let mut entries = HashMap::new();
        entries.insert(
            r.clone(),
            entry(
                r.clone(),
                Term::Pi(vis(Rc::new(set.clone())), "A".into(), Rc::new(set.clone())),
                Defn::Record {
                    con: mk.clone(),
                    fields: vec![vis_q(&fst), vis_q(&snd)],
                },
            ),
        );
        fn vis_q(f: &QName) -> Arg<QName> {
            Arg {
                info: ArgInfo {
                    visibility: Visibility::Visible,
                    relevant: true,
                    omega: true,
                },
                value: f.clone(),
            }
        }
        let clauses = vec![
            Clause {
                tel: vec![Binder {
                    name: "x".into(),
                    ty: v(0),
                }],
                pats: vec![pat(Pattern::Var(0)), pat(Pattern::Proj(fst.clone()))],
                body: Some(v(0)),
            },
            Clause {
                tel: vec![
                    Binder {
                        name: "x".into(),
                        ty: v(0),
                    },
                    Binder {
                        name: "y".into(),
                        ty: v(0),
                    },
                ],
                pats: vec![
                    pat(Pattern::Var(1)),
                    pat(Pattern::Proj(snd.clone())),
                    pat(Pattern::Var(0)),
                ],
                body: Some(v(0)),
            },
        ];
        entries.insert(
            g.clone(),
            entry(g.clone(), set.clone(), Defn::Function(clauses.clone())),
        );
        let lib = Library {
            order: vec![r.clone(), g.clone()],
            entries,
        };
        let names = Names::new(vec![]);
        let em = Emitter::new(&lib, &names, false);
        // inside the body of 'g x .snd y = …' (telescope [x, y]: x = 1, y = 0; p0 = 1):
        let cl = &clauses[1];
        // 'snd (g x) y' — the clause's own field — is y
        let g_x = Rc::new(Term::Def(g.clone(), vec![vis(v(1))]));
        let snd_g_x_y = Term::Def(
            snd.clone(),
            vec![hid(Rc::new(Term::Unknown)), vis(g_x.clone()), vis(v(0))],
        );
        assert_eq!(
            em.reduce_own_redexes(&g, &clauses, cl, 1, &snd_g_x_y, 0),
            Term::Var(0, vec![])
        );
        // 'fst (g x)' — an EARLIER field at the clause's own arguments — stays (it is 'self-fst')
        let fst_g_x = Term::Def(
            fst.clone(),
            vec![hid(Rc::new(Term::Unknown)), vis(g_x.clone())],
        );
        assert_eq!(
            em.reduce_own_redexes(&g, &clauses, cl, 1, &fst_g_x, 0),
            fst_g_x
        );
        // … but at other arguments it reduces: under one more binder (d = 1) index 1 is y,
        // not the clause's x, so the same term there means 'fst (g y)', which is y
        assert_eq!(
            em.reduce_own_redexes(&g, &clauses, cl, 1, &fst_g_x, 1),
            Term::Var(1, vec![])
        );
        // 'snd (g x)' alone is not yet a redex (its clause takes one more argument): unchanged
        let snd_g_x = Term::Def(
            snd.clone(),
            vec![hid(Rc::new(Term::Unknown)), vis(g_x.clone())],
        );
        assert_eq!(
            em.reduce_own_redexes(&g, &clauses, cl, 1, &snd_g_x, 0),
            snd_g_x
        );
        // redexes inside arguments reduce too: 'h (snd (g x) y)' is 'h y'
        let h = q("h", 6);
        let inside = Term::Def(h.clone(), vec![vis(Rc::new(snd_g_x_y.clone()))]);
        assert_eq!(
            em.reduce_own_redexes(&g, &clauses, cl, 1, &inside, 0),
            Term::Def(h, vec![vis(v(0))])
        );
    }

    #[test]
    fn a_record_pattern_matches_any_argument_through_the_projections() {
        // record R (A : Set) { fst snd }; the pattern λ  λ { (mk a b) → h b a }  applied to a
        // VARIABLE x reduces to h (snd x) (fst x) — Agda's record-pattern translation — while a
        // DATA constructor pattern against a variable stays stuck
        let (r, mk, fst, snd, h) = (q("R", 1), q("mk", 2), q("fst", 3), q("snd", 4), q("h", 6));
        let (nat, zero) = (q("Nat", 13), q("zero", 14));
        let set = Term::Sort(crate::syntax::Sort::Set(Rc::new(Term::Unknown)));
        fn vis_q(f: &QName) -> Arg<QName> {
            Arg {
                info: ArgInfo {
                    visibility: Visibility::Visible,
                    relevant: true,
                    omega: true,
                },
                value: f.clone(),
            }
        }
        let mut entries = HashMap::new();
        entries.insert(
            r.clone(),
            entry(
                r.clone(),
                Term::Pi(vis(Rc::new(set.clone())), "A".into(), Rc::new(set.clone())),
                Defn::Record {
                    con: mk.clone(),
                    fields: vec![vis_q(&fst), vis_q(&snd)],
                },
            ),
        );
        entries.insert(
            nat.clone(),
            entry(
                nat.clone(),
                set.clone(),
                Defn::Data {
                    pars: 0,
                    cons: vec![zero.clone()],
                },
            ),
        );
        entries.insert(
            zero.clone(),
            entry(
                zero.clone(),
                Term::Def(nat.clone(), vec![]),
                Defn::DataCons {
                    data: nat.clone(),
                    erased: false,
                },
            ),
        );
        let lib = Library {
            order: vec![r.clone(), nat.clone(), zero.clone()],
            entries,
        };
        let names = Names::new(vec![]);
        let em = Emitter::new(&lib, &names, false);
        // clause telescope [a, b]: a = 1, b = 0; body h b a; the enclosing context has x at index 0
        let pair = Pattern::Con(mk.clone(), vec![pat(Pattern::Var(1)), pat(Pattern::Var(0))]);
        let clauses = vec![Clause {
            tel: vec![
                Binder {
                    name: "a".into(),
                    ty: v(0),
                },
                Binder {
                    name: "b".into(),
                    ty: v(0),
                },
            ],
            pats: vec![pat(pair)],
            body: Some(Rc::new(Term::Def(h.clone(), vec![vis(v(0)), vis(v(1))]))),
        }];
        let x = v(0);
        let proj = |f: &QName| {
            Rc::new(Term::Def(
                f.clone(),
                vec![hid(Rc::new(Term::Unknown)), vis(x.clone())],
            ))
        };
        assert_eq!(
            em.match_clauses(&clauses, &[vis(x.clone())]),
            Some(Term::Def(h.clone(), vec![vis(proj(&snd)), vis(proj(&fst))]))
        );
        // a data constructor pattern against a variable: no reduction
        let zero_clause = vec![Clause {
            tel: vec![],
            pats: vec![pat(Pattern::Con(zero.clone(), vec![]))],
            body: Some(v(0)),
        }];
        assert_eq!(em.match_clauses(&zero_clause, &[vis(x)]), None);
        assert!(em.is_record_pattern(&clauses[0].pats[0].value));
        assert!(!em.is_record_pattern(&zero_clause[0].pats[0].value));
    }

    #[test]
    fn the_first_matching_clause_wins_and_a_stuck_one_stops_the_search() {
        use crate::syntax::Literal;
        // record R (A : Set) { fst snd thd }; data Bool { true false }; data Nat { zero suc }
        let (r, mk, fst, snd, thd, g) = (
            q("R", 1),
            q("mk", 2),
            q("fst", 3),
            q("snd", 4),
            q("thd", 7),
            q("g", 5),
        );
        let (bool_, tt, ff, nat, zero, suc) = (
            q("Bool", 10),
            q("true", 11),
            q("false", 12),
            q("Nat", 13),
            q("zero", 14),
            q("suc", 15),
        );
        let set = Term::Sort(crate::syntax::Sort::Set(Rc::new(Term::Unknown)));
        let mut entries = HashMap::new();
        fn vis_q(f: &QName) -> Arg<QName> {
            Arg {
                info: ArgInfo {
                    visibility: Visibility::Visible,
                    relevant: true,
                    omega: true,
                },
                value: f.clone(),
            }
        }
        entries.insert(
            r.clone(),
            entry(
                r.clone(),
                Term::Pi(vis(Rc::new(set.clone())), "A".into(), Rc::new(set.clone())),
                Defn::Record {
                    con: mk.clone(),
                    fields: vec![vis_q(&fst), vis_q(&snd), vis_q(&thd)],
                },
            ),
        );
        entries.insert(
            bool_.clone(),
            entry(
                bool_.clone(),
                set.clone(),
                Defn::Data {
                    pars: 0,
                    cons: vec![tt.clone(), ff.clone()],
                },
            ),
        );
        entries.insert(
            nat.clone(),
            entry(
                nat.clone(),
                set.clone(),
                Defn::Data {
                    pars: 0,
                    cons: vec![zero.clone(), suc.clone()],
                },
            ),
        );
        let con = |c: &QName, args: Vec<Arg<Rc<Term>>>| Rc::new(Term::Con(c.clone(), args));
        let pcon = |c: &QName, ps: Vec<Arg<Pattern>>| Pattern::Con(c.clone(), ps);
        // g x .fst = x
        // g x .snd true = K1          (K1, K2: distinct closed markers: Lit 1, Lit 2)
        // g x .snd b    = K2          (overlaps: Agda splits on b; 'g x .snd v' is stuck)
        // g x .thd zero = K3
        // g x .thd (suc n) = n
        let k = |n: u64| Rc::new(Term::Lit(Literal::Nat(n)));
        let b1 = |n: &str| Binder {
            name: n.into(),
            ty: v(0),
        };
        let clauses = vec![
            Clause {
                tel: vec![b1("x")],
                pats: vec![pat(Pattern::Var(0)), pat(Pattern::Proj(fst.clone()))],
                body: Some(v(0)),
            },
            Clause {
                tel: vec![b1("x")],
                pats: vec![
                    pat(Pattern::Var(0)),
                    pat(Pattern::Proj(snd.clone())),
                    pat(pcon(&tt, vec![])),
                ],
                body: Some(k(1)),
            },
            Clause {
                tel: vec![b1("x"), b1("b")],
                pats: vec![
                    pat(Pattern::Var(1)),
                    pat(Pattern::Proj(snd.clone())),
                    pat(Pattern::Var(0)),
                ],
                body: Some(k(2)),
            },
            Clause {
                tel: vec![b1("x")],
                pats: vec![
                    pat(Pattern::Var(0)),
                    pat(Pattern::Proj(thd.clone())),
                    pat(pcon(&zero, vec![])),
                ],
                body: Some(k(3)),
            },
            Clause {
                tel: vec![b1("x"), b1("n")],
                pats: vec![
                    pat(Pattern::Var(1)),
                    pat(Pattern::Proj(thd.clone())),
                    pat(pcon(&suc, vec![pat(Pattern::Var(0))])),
                ],
                body: Some(v(0)),
            },
        ];
        entries.insert(
            g.clone(),
            entry(g.clone(), set.clone(), Defn::Function(clauses.clone())),
        );
        let lib = Library {
            order: vec![r.clone(), bool_.clone(), nat.clone(), g.clone()],
            entries,
        };
        let names = Names::new(vec![]);
        let em = Emitter::new(&lib, &names, false);
        // we sit in the body of clause 0 ('g x .fst = …', tel [x]: x = 0; p0 = 1), under one
        // extra binder v (d = 1): v = 0, x = 1
        let cl = &clauses[0];
        let g_x = Rc::new(Term::Def(g.clone(), vec![vis(v(1))]));
        let proj = |f: &QName, recv: Rc<Term>, rest: Vec<Arg<Rc<Term>>>| {
            let mut a = vec![hid(Rc::new(Term::Unknown)), vis(recv)];
            a.extend(rest);
            Term::Def(f.clone(), a)
        };
        // 'g x .snd v' — clause 'true' cannot be decided on a variable: stuck, NOT clause 'b'
        let t1 = proj(&snd, g_x.clone(), vec![vis(v(0))]);
        assert_eq!(
            em.reduce_own_redexes(&g, &clauses, cl, 1, &t1, 1),
            t1,
            "stuck on a variable must not fall through"
        );
        // 'g x .snd false' — definite mismatch with 'true', then clause 'b': K2
        let t2 = proj(&snd, g_x.clone(), vec![vis(con(&ff, vec![]))]);
        assert_eq!(
            em.reduce_own_redexes(&g, &clauses, cl, 1, &t2, 1),
            Term::Lit(Literal::Nat(2))
        );
        // 'g x .snd true' — K1
        let t3 = proj(&snd, g_x.clone(), vec![vis(con(&tt, vec![]))]);
        assert_eq!(
            em.reduce_own_redexes(&g, &clauses, cl, 1, &t3, 1),
            Term::Lit(Literal::Nat(1))
        );
        // 'g x .thd (suc (suc v))' — suc v
        let t4 = proj(
            &thd,
            g_x.clone(),
            vec![vis(con(&suc, vec![vis(con(&suc, vec![vis(v(0))]))]))],
        );
        assert_eq!(
            em.reduce_own_redexes(&g, &clauses, cl, 1, &t4, 1),
            Term::Con(suc.clone(), vec![vis(v(0))])
        );
        // 'g x .thd 1' (a literal where the clauses have constructors) — left alone
        let t5 = proj(&thd, g_x.clone(), vec![vis(k(1))]);
        assert_eq!(em.reduce_own_redexes(&g, &clauses, cl, 1, &t5, 1), t5);
        // 'g x .thd' unapplied — not yet a redex
        let t6 = proj(&thd, g_x.clone(), vec![]);
        assert_eq!(em.reduce_own_redexes(&g, &clauses, cl, 1, &t6, 1), t6);
        // 'g v .fst' (another argument) from inside clause 2 ('g x .snd b', tel [x,b], p0 = 1, d = 0:
        // b = 0, x = 1): fst is EARLIER than snd but the argument is b, not x — reduces to b
        let cl2 = &clauses[2];
        let t7 = proj(&fst, Rc::new(Term::Def(g.clone(), vec![vis(v(0))])), vec![]);
        assert_eq!(
            em.reduce_own_redexes(&g, &clauses, cl2, 1, &t7, 0),
            Term::Var(0, vec![])
        );
        // and 'g x .fst' there stays (self-fst)
        let t8 = proj(&fst, Rc::new(Term::Def(g.clone(), vec![vis(v(1))])), vec![]);
        assert_eq!(em.reduce_own_redexes(&g, &clauses, cl2, 1, &t8, 0), t8);
    }

    #[test]
    fn a_formatted_override_still_matches_the_spaced_line_the_translator_generates() {
        use super::{override_still_applies, sig_line};
        let applies = |generated: &str, written: &str| {
            override_still_applies(
                sig_line(written, "f").as_deref(),
                sig_line(generated, "f").as_deref(),
            )
        };
        // a tight comma in the override, a spaced one generated; holes beside the comma
        assert!(applies(
            "f : (a : A) → P (a , ?) → Q (? , a)\nf = ?\n",
            "use M.{g}\n\nabbrev pub f : (x : A) → P (x, g x) → Q (h x, x)\nf = t\n"
        ));
        // a bound name before a tight comma is renamed like any other
        assert!(applies("f : (a : A) → P (a , b)", "f : (x : A) → P (x, b)"));
        // the override declares `f` inside a `mutual` block
        assert!(applies(
            "f : (a : A) → B\nf = ?\n",
            "abbrev mutual\n  pub f : (x : A) → B\n  f c = g c\n\n  pub g : (x : A) → B\n  g c = f c\n"
        ));
        // the comma's spacing is all that is forgiven
        assert!(!applies("f : P (a , b)", "f : P (b, a)"));
        assert!(!applies("f : P (a , b)", "g : P (a, b)"));
    }

    #[test]
    fn what_the_formatter_broke_in_an_override_is_read_as_one_line() {
        let broken = "use A.{
  a, b,
  c,
}
from B use
    d,
    e

abbrev pub f {ℓ} :
    (x : A)
    → B [
      | i = 0 ↦ (
        a,
        b,
      )
      | i = 1 ↦ record {
        f = x;
      }
    ]
f {x = x} =
    a

data D (a : A)
    : Type 0 where
  c :
      D a
";
        assert_eq!(
            super::unbroken(broken),
            "use A.{a, b, c}
from B use d, e

abbrev pub f {ℓ} : (x : A) → B [ i = 0 ↦ (a, b) | i = 1 ↦ record { f = x } ]
f {x = x} =
    a

data D (a : A) : Type 0 where
  c : D a
"
        );
    }

    #[test]
    fn a_formatted_overrides_body_follows_its_marker_directly() {
        let (block, imports) = super::spliced_override(
            "M.N",
            "f",
            "use A.{a}\nfrom B use b\n\npub f : T\nf = a b\n",
        );
        assert_eq!(imports, ["use A.{a}", "from B use b"]);
        assert_eq!(
            block,
            "-- OVERRIDE (hand-written: overrides/M.N/f.antt)\npub f : T\nf = a b"
        );
    }

    #[test]
    fn a_bound_name_before_a_tuples_comma_is_renamed_like_any_other() {
        use super::alpha_normal;
        assert_eq!(
            alpha_normal("f : (a : A) (b : B) → P (a, b) → Q {x = a}"),
            alpha_normal("f : (x : A) (y : B) → P (x, y) → Q {x = x}")
        );
        assert_ne!(
            alpha_normal("f : (a : A) (b : B) → P (a, b)"),
            alpha_normal("f : (a : A) (b : B) → P (b, a)")
        );
    }

    #[test]
    fn an_override_may_fill_a_generated_signatures_holes_and_nothing_else() {
        let ours = "f {ℓ} : (A : Type ℓ) → ◌≡◌ {ℓ} {A = ?} (g ? x) x";
        assert!(fills_holes(
            ours,
            "f {ℓ} : (A : Type ℓ) → ◌≡◌ {ℓ} {A = ua e i} (g (h i) x) x"
        ));
        // a change outside the holes is still stale
        assert!(!fills_holes(
            ours,
            "f {ℓ} : (B : Type ℓ) → ◌≡◌ {ℓ} {A = ua e i} (g (h i) x) x"
        ));
        assert!(!fills_holes(
            ours,
            "f {ℓ} : (A : Type ℓ) → ◌≡◌ {ℓ} {A = ua e i} (g (h i) x) y"
        ));
        // a binder may be called otherwise, also right before a bracket that is projected from
        assert!(super::override_still_applies(
            Some("g : (x : A) → P (h x).0 x.1"),
            Some("g : (y : A) → P (h y).0 (y).1")
        ));
        // no hole: only an exact line matches
        assert!(fills_holes("a b", "a b") && !fills_holes("a b", "a c"));
        // a '?' inside a name is not a hole
        assert!(!fills_holes(
            "g : isProp (◌≤?◌ m n)",
            "g : isProp (◌≤?'◌ m n)"
        ));
        assert!(fills_holes(
            "g : isProp (◌≤?◌ m n)",
            "g : isProp (◌≤?◌ m n)"
        ));
    }
}
