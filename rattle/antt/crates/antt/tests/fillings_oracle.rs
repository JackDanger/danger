// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt info`'s fillings, held from outside (`antt_elab::fillings`). The promise of an answer: all its
//! changes, made together in the text asked about, give a text that elaborates to the same statuses
//! and the same kernel items. The driver checks that itself before it answers, by digests
//! (`fillings/tree.rs`). Here it is checked again in another way, with none of the driver's code.
//!
//! For each file of a library: the answer for the whole file, and for a few of its blanks that got a
//! text the answer asked at that blank alone. The text and the text with the answer's changes are
//! each elaborated with plain options (`session::check_path`: no fillings gathered, and no cache, where
//! the driver has one for the imports), and:
//!
//! - the changes stand by rising offset, none reaching into the next, on character boundaries;
//! - each text that the answer gives for a blank stands in one of the changes;
//! - no inserted text holds a `_` that is a blank (a binder `λ _. t` is none);
//! - an answer does not say "stopped" of a file that checks;
//! - the two sessions report the same declarations in the same order with the same statuses;
//! - they hold the same items in the same order of admission, each the same tree ([`Sessions`]).
//!
//! How two items are compared. No hash and no encoding: the two are walked side by side, node by
//! node. A binder's name does not count. A reference counts by the PLACE of what it refers to in its
//! session's order of admission ([`Places`]), so that nothing needs renaming: the definitions that the
//! elaborator numbers by metavariable (`f.@12`) get other numbers in an edited text, and two of them at
//! one place need only agree in the name before the number. The place is not the id. A candidate that
//! the kernel refuses uses an id up, and the kernel need not refuse as many candidates of the one text
//! as of the other. Every item of both sessions is compared, the imports' too, and of an item every
//! field that the kernel holds but the level parameters' names and its bookkeeping. Where two trees
//! part, they are walked again with two clauses of the promise (docs/tooling.md): a `let`'s value counts
//! for its variable, and the term that a `use` or `open` line of the file gives counts for the
//! definition that antt makes of it ([`Sessions::same_as_promised`]).
//!
//! It prints one line a tree: files, blanks by kind, how many got a text, how many were declined for
//! which reason, elaborations, seconds. What is declined is not a failure, and no count is pinned but one: a floor under
//! how many of `lib`'s blanks get a text ([`LIB_WITH_A_TEXT`]).
//! ANTT_ORACLE_SEED (default 1) seeds the choice of blanks; ANTT_ORACLE_JOBS (default 8) is how many
//! files are at work at a time; ANTT_ORACLE_TREES picks trees (lib, cubical, collections, seplogic) for the
//! ignored test.

use antt_elab::cst::{Expr, Item};
use antt_elab::elab::Blank;
use antt_elab::fillings::{self, Answer, Change, Request};
use antt_elab::hash::Set;
use antt_elab::session::kernel::judged;
use antt_elab::session::{Cache, CheckOptions, Checked, check_path};
use antt_terms::data::{ConDecl, DataDecl, FieldKind, Iota, PathCon, SortDecl};
use antt_terms::globals::{Def, DefBody};
use antt_terms::level::Level;
use antt_terms::record::RecordDecl;
use antt_terms::store::Limits;
use antt_terms::syntax::{Args, Fields, LevelArgs, Terms, Tm, TmId};
use antt_terms::{Globals, StackBudget};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::rc::Rc;

mod common;
#[path = "../../antt-elab/tests/common/internal.rs"]
mod internal;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

/// What a node carries besides its children and its binders' names, in terms that mean the same in
/// two sessions that admitted the same items in the same order.
#[derive(PartialEq, Debug)]
enum Carried {
    Nothing,
    /// a variable's index, a metavariable's number
    Number(u32),
    Level(Level),
    /// an item by its place among its kind ([`Places`]), a sort or constructor by its place in that, and
    /// the levels
    Item(u32, u32, Vec<Level>),
    /// field names
    Names(Vec<Arc<str>>),
    /// the extension's place in the binary's list, and the payload
    Literal(usize, Arc<[u8]>),
}

/// For each id of a session, the place of its item among the items of that kind which the session holds,
/// in the order of admission. `None` for an id that holds nothing: its candidate was not admitted, or its
/// item was withdrawn (the kernel never issues an id twice).
struct Places {
    defs: Vec<Option<u32>>,
    datas: Vec<Option<u32>>,
    records: Vec<Option<u32>>,
}

impl Places {
    fn of(g: &Globals) -> Places {
        fn places<T>(rows: antt_terms::published::Table<'_, T>) -> Vec<Option<u32>> {
            let mut next = 0..;
            let place = |row: Option<&T>| row.and_then(|_| next.next());
            rows.iter().map(place).collect()
        }
        Places {
            defs: places(g.defs()),
            datas: places(g.datas()),
            records: places(g.records()),
        }
    }
}

/// The place of the item with this id. It panics at an id that holds nothing: the kernel admits no item
/// that refers to one.
fn place(places: &[Option<u32>], id: u32) -> u32 {
    places[id as usize].expect("a reference to an id that holds nothing")
}

/// No wildcard and no `..`: a form, or a field of a form, that is added to the kernel does not compile
/// until it is decided here whether it counts. The `_` are children ([`Terms::children`] lists them) and
/// binders' names.
fn carried(ts: &Terms, at: &Places, form: Tm) -> Carried {
    let levels = |ls: LevelArgs| (0..ls.len()).map(|k| ts.level_arg(ls, k)).collect();
    let names = |fs: Fields| (0..fs.len()).map(move |k| ts.name_str(ts.field(fs, k).0));
    match form {
        Tm::Var(i) => Carried::Number(i.0),
        Tm::Meta(m) => Carried::Number(m.0),
        Tm::Type(l) => Carried::Level(ts.get_level(l)),
        Tm::Def(d, ls) => Carried::Item(place(&at.defs, d.0), 0, levels(ls)),
        Tm::CofSym(d) => Carried::Item(place(&at.defs, d.0), 0, Vec::new()),
        Tm::RecordTy(r, ls) => Carried::Item(place(&at.records, r.0), 0, levels(ls)),
        Tm::DataTy(s, ls) | Tm::Elim(s, ls) => {
            Carried::Item(place(&at.datas, s.data.0), s.sort, levels(ls))
        }
        Tm::PathCon(c, ls) => Carried::Item(place(&at.datas, c.data.0), c.con, levels(ls)),
        Tm::Con(c, _) => Carried::Item(place(&at.datas, c.data.0), c.con, Vec::new()),
        Tm::RecTy(fs) | Tm::Rec(fs) => Carried::Names(names(fs).collect()),
        Tm::Proj(_, f) => Carried::Names(vec![ts.name_str(f)]),
        Tm::Lit(l) => ts.with_lit(l, |l| Carried::Literal(l.ext.index(), l.bytes.clone())),
        Tm::IType | Tm::I0 | Tm::I1 | Tm::CofType | Tm::CofTop | Tm::CofBot | Tm::Prf => {
            Carried::Nothing
        }
        Tm::PrfType(_) | Tm::InS(_) | Tm::OutS(_) => Carried::Nothing,
        Tm::ExtApp(_) | Tm::Sys(_) | Tm::TCoe(_) | Tm::HCom(_) => Carried::Nothing,
        Tm::Spec(_) => Carried::Nothing,
        Tm::VIn(_) | Tm::VProj(_) | Tm::Box(_) | Tm::Cap(_) => Carried::Nothing,
        Tm::Lam(_, _) | Tm::Bind(_, _) | Tm::ILam(_, _) | Tm::CLam(_, _) => Carried::Nothing,
        Tm::Ext(_, _) | Tm::ExtLam(_, _) => Carried::Nothing,
        Tm::The(_, _) | Tm::App(_, _) | Tm::LamP(_, _) | Tm::ExtBody(_, _) => Carried::Nothing,
        Tm::CofEq(_, _) | Tm::CofAnd(_, _) | Tm::CofOr(_, _) => Carried::Nothing,
        Tm::Pi(_, _, _) | Tm::SubTy(_, _, _) => Carried::Nothing,
        Tm::Let(_, _, _, _) | Tm::Coe(_, _, _, _) | Tm::FCoe(_, _, _, _) | Tm::V(_, _, _, _) => {
            Carried::Nothing
        }
    }
}

/// An item taken apart: what is compared as it stands, written out, and its terms, each with a word
/// for a message.
struct Apart {
    plain: String,
    terms: Vec<(String, TmId)>,
}

impl Apart {
    fn run(&mut self, ts: &Terms, what: &str, run: Args) {
        for k in 0..run.len() {
            self.terms.push((format!("{what} {k}"), ts.arg(run, k)));
        }
    }

    /// The types go to the terms; gives the names.
    fn fields(&mut self, ts: &Terms, what: &str, fs: Fields) -> Vec<Arc<str>> {
        let each = (0..fs.len()).map(|k| {
            let (name, ty) = ts.field(fs, k);
            let name = ts.name_str(name);
            self.terms.push((format!("{what} {name}"), ty));
            name
        });
        each.collect()
    }
}

/// A definition's name, with `#` for the number if the elaborator numbered it (`f.@12`).
fn less_its_number(name: &str) -> String {
    match name.rsplit_once('.') {
        Some((of, _)) if antt_text::names::numbered_by_antt(name) => format!("{of}.#"),
        _ => name.to_string(),
    }
}

// In the three below every field is named, so that one added to the kernel's struct does not compile
// until it is decided here (but for a record's, which has private ones). A data or record declaration's id is shown as its place. The items are
// paired in order, so the places differ only if an id is not the index of its own row.

fn definition(d: &Def) -> Apart {
    let Def {
        name,
        level_params,
        level_names: _,
        ty,
        body,
        block: _,
        trace: _,
        mentions: _,
        admission,
        unfold_rank: _,
        home: _,
    } = d;
    let mut terms = vec![("type".to_string(), *ty)];
    if let DefBody::Checked(body) = body {
        terms.push(("body".to_string(), *body));
    }
    let name = less_its_number(name);
    Apart {
        plain: format!("{name}, {level_params} level parameters, {admission:?}"),
        terms,
    }
}

fn record(ts: &Terms, at: &Places, r: &RecordDecl) -> Apart {
    let RecordDecl {
        id,
        name,
        level_names: _,
        level_params,
        level,
        params,
        fields,
        formation_ty,
        block: _,
        trace: _,
        mentions: _,
        admission,
        ..
    } = r;
    let mut apart = Apart {
        plain: String::new(),
        terms: vec![("formation type".to_string(), *formation_ty)],
    };
    let params = apart.fields(ts, "parameter", *params);
    let fields = apart.fields(ts, "field", *fields);
    let place = place(&at.records, id.0);
    apart.plain = format!(
        "{name}, at place {place}, {level_params} level parameters, in {level:?}, parameters \
         {params:?}, fields {fields:?}, {admission:?}"
    );
    apart
}

fn data(ts: &Terms, at: &Places, d: &DataDecl) -> Apart {
    let DataDecl {
        id,
        block: _,
        trace: _,
        mentions: _,
        level,
        level_names: _,
        level_params,
        params,
        sorts,
        cons,
        admission,
        home: _,
    } = d;
    let mut apart = Apart {
        plain: String::new(),
        terms: Vec::new(),
    };
    let params = apart.fields(ts, "parameter", *params);
    let place = place(&at.datas, id.0);
    let mut plain = format!(
        "at place {place}, {level_params} level parameters, in {level:?}, parameters {params:?}, \
         {admission:?}"
    );
    for s in sorts {
        let SortDecl {
            name,
            nindices,
            formation_ty,
            elim_ty,
            cons,
        } = s;
        plain += &format!("; sort {name}, {nindices} indices, constructors {cons:?}");
        let terms = [
            ("formation type", formation_ty),
            ("eliminator's type", elim_ty),
        ];
        apart
            .terms
            .extend(terms.map(|(what, t)| (format!("{name}'s {what}"), *t)));
    }
    for c in cons {
        let ConDecl {
            name,
            sort,
            dims,
            path,
            fields,
            kinds,
            composes,
            target_indices,
            indexed_hyps,
            method_index,
            ctor_ty,
            ctor_tm,
            iota: Iota { lhs, rhs },
        } = c;
        let fields = apart.fields(ts, &format!("{name}'s field"), *fields);
        apart.run(ts, &format!("{name}'s target index"), *target_indices);
        let mut kinds_plain = Vec::new();
        for (k, kind) in kinds.iter().enumerate() {
            kinds_plain.push(match kind {
                FieldKind::Ext => "external".to_string(),
                FieldKind::Rec {
                    sort,
                    arity,
                    indices,
                } => {
                    apart.run(ts, &format!("{name}'s field {k}'s index"), *indices);
                    format!("recursive at sort {sort}, arity {arity}")
                }
            });
        }
        let mut faces = None;
        if let Some(p) = path {
            let PathCon {
                dims,
                boundary,
                sort_tm,
                fn_ty,
            } = p;
            faces = Some((dims.len(), boundary.iter().map(|b| b.0).collect::<Vec<_>>()));
            for (face, t) in boundary {
                apart.terms.push((format!("{name}'s face {face:?}"), *t));
            }
            let terms = [("sort instance", sort_tm), ("type as a constant", fn_ty)];
            apart
                .terms
                .extend(terms.map(|(what, t)| (format!("{name}'s {what}"), *t)));
        }
        let terms = [
            ("type", ctor_ty),
            ("term", ctor_tm),
            ("computation rule's left side", lhs),
            ("computation rule's right side", rhs),
        ];
        apart
            .terms
            .extend(terms.map(|(what, t)| (format!("{name}'s {what}"), *t)));
        plain += &format!(
            "; constructor {name} of sort {sort}, {dims} dimensions, fields {fields:?}, {kinds_plain:?}, \
             {composes:?}, indexed hypotheses {indexed_hyps}, method {method_index}, faces {faces:?}"
        );
    }
    apart.plain = plain;
    apart
}

/// Whether antt made the definition of this name of what a `use` or `open` line gives: `x.@generated` and
/// what stands below it. (`module.@generated` is made of a `module` line's parameters.)
fn made_of_a_line(name: &str) -> bool {
    let segments = Vec::from_iter(name.split('.'));
    (segments.windows(2)).any(|it| it[0] != "module" && it[1] == "@generated")
}

/// `carried`, of a node in the body of a definition, with these levels for the definition's parameters.
fn at_levels(carried: Carried, given: &[Level]) -> Carried {
    let there = |l: Level| {
        let (constant, summands) = l.summands();
        let start = Level::from_summands(constant, &[]).expect("a level");
        summands.iter().fold(start, |most, &(p, n)| {
            let n = u32::try_from(n).expect("a small level");
            most.max(&given[p.0 as usize].plus(n).expect("a small level"))
        })
    };
    match carried {
        Carried::Level(l) => Carried::Level(there(l)),
        Carried::Item(at, k, ls) => Carried::Item(at, k, ls.into_iter().map(there).collect()),
        it => it,
    }
}

/// A term, and the innermost [`Binder`] around it.
type Under = (TmId, usize);

struct Binder {
    around: usize,
    /// a number that its twin in the other session has too
    twin: usize,
    /// what its variable stands for: the value of a `let`, or an argument
    value: Option<Under>,
    /// in the body of a definition, what its level parameters stand for
    levels: Option<Rc<[Level]>>,
}

/// Two sessions side by side.
struct Sessions<'a> {
    base: &'a Globals,
    after: &'a Globals,
    /// `base`'s and `after`'s
    places: [Places; 2],
    /// the first id among the definitions that is the file's own, in each
    own_from: [u32; 2],
    /// the pairs of nodes that have been walked, or are waiting to be
    met: Set<(TmId, TmId)>,
}

impl<'a> Sessions<'a> {
    fn new(base: &'a Globals, after: &'a Globals) -> Sessions<'a> {
        Sessions {
            base,
            after,
            places: [Places::of(base), Places::of(after)],
            own_from: [u32::MAX; 2],
            met: Set::default(),
        }
    }

    fn of(base: &'a Checked, after: &'a Checked) -> Sessions<'a> {
        Sessions {
            own_from: [base.own_from[0], after.own_from[0]],
            ..Sessions::new(&base.globals, &after.globals)
        }
    }

    /// If `t`, in session `k`, is the definition made of a line of the file, at no more arguments than its body
    /// binds: the definition as it is named, its body under these binders, and the arguments, the last one first.
    fn call_of_a_line(&self, k: usize, mut t: TmId) -> Option<(Tm, TmId, Vec<TmId>)> {
        let g = [self.base, self.after][k];
        let (ts, mut arguments) = (g.terms(), Vec::new());
        while let Tm::App(f, x) = ts.get(t) {
            arguments.push(x);
            t = f;
        }
        let head @ Tm::Def(d, _) = ts.get(t) else {
            return None;
        };
        let def = (g.def(d)).filter(|it| d.0 >= self.own_from[k] && made_of_a_line(&it.name))?;
        let DefBody::Checked(body) = def.body else {
            return None;
        };
        let under = |body, _| match ts.get(body) {
            Tm::Lam(_, rest) => Some(rest),
            _ => None,
        };
        Some((head, arguments.iter().try_fold(body, under)?, arguments))
    }

    /// Whether the two terms are the same tree; if not, the two nodes at which they part.
    fn same_tree(&mut self, base: TmId, after: TmId) -> Result<(), String> {
        let (ts, us) = (self.base.terms(), self.after.terms());
        let [at, other_at] = &self.places;
        // (a list of what is left and no recursion: a term is as deep as its source nests)
        let mut todo = vec![(base, after)];
        while let Some((t, u)) = todo.pop() {
            if !self.met.insert((t, u)) {
                continue;
            }
            let (form, other) = (ts.get(t), us.get(u));
            let (carries, others) = (carried(ts, at, form), carried(us, other_at, other));
            let (kids, other_kids) = (ts.children(t), us.children(u));
            if std::mem::discriminant(&form) != std::mem::discriminant(&other)
                || carries != others
                || kids.len() != other_kids.len()
            {
                // (what was met on the way here was not walked to its end)
                self.met.clear();
                return Err(format!(
                    "{form:?} carrying {carries:?} with {} children, against {other:?} carrying \
                     {others:?} with {}",
                    kids.len(),
                    other_kids.len()
                ));
            }
            todo.extend(kids.into_iter().zip(other_kids));
        }
        Ok(())
    }

    /// Whether they are the same tree where the variable of a `let` is read as its value, and the definition made
    /// of a line as the line's term. (Not where both name that definition: then their arguments are compared.)
    fn same_as_promised(&self, base: TmId, after: TmId) -> bool {
        let both = [self.base.terms(), self.after.terms()];
        let outermost = |levels| Binder {
            around: 0,
            twin: 0,
            value: None,
            levels,
        };
        let mut binders = [vec![outermost(None)], vec![outermost(None)]];
        let carries = |k: usize, form, under: &Binder| {
            let it = carried(both[k], &self.places[k], form);
            match &under.levels {
                Some(given) => at_levels(it, given),
                None => it,
            }
        };
        let (mut todo, mut met) = (vec![[(base, 0), (after, 0)]], Set::new());
        while let Some(mut pair) = todo.pop() {
            let mut twins = [None; 2];
            for k in 0..2 {
                while let (Tm::Var(i), None) = (both[k].get(pair[k].0), twins[k]) {
                    let at = (0..i.0).fold(pair[k].1, |at, _| binders[k][at].around);
                    match binders[k][at].value {
                        Some(value) => pair[k] = value,
                        None => twins[k] = Some(binders[k][at].twin),
                    }
                }
            }
            if !met.insert(pair) {
                continue;
            }
            let calls = [0, 1].map(|k| {
                let (head, body, arguments) = self.call_of_a_line(k, pair[k].0)?;
                Some((carries(k, head, &binders[k][pair[k].1]), body, arguments))
            });
            let of_one =
                matches!(&calls, [Some(a), Some(b)] if a.0 == b.0 && a.2.len() == b.2.len());
            if !of_one && calls.iter().any(Option::is_some) {
                for (k, call) in calls.into_iter().enumerate() {
                    let Some((Carried::Item(_, _, levels), body, arguments)) = call else {
                        continue;
                    };
                    let levels: Option<Rc<[Level]>> = Some(levels.into());
                    binders[k].push(outermost(levels.clone()));
                    for x in arguments.into_iter().rev() {
                        binders[k].push(Binder {
                            around: binders[k].len() - 1,
                            value: Some((x, pair[k].1)),
                            ..outermost(levels.clone())
                        });
                    }
                    pair[k] = (body, binders[k].len() - 1);
                }
                todo.push(pair);
                continue;
            }
            if twins != [None; 2] {
                if twins[0] != twins[1] {
                    return false;
                }
                continue;
            }
            let forms = [0, 1].map(|k| both[k].get(pair[k].0));
            let carried = [0, 1].map(|k| carries(k, forms[k], &binders[k][pair[k].1]));
            let kids = [0, 1].map(|k| both[k].children_under(pair[k].0));
            if std::mem::discriminant(&forms[0]) != std::mem::discriminant(&forms[1])
                || carried[0] != carried[1]
                || kids[0].len() != kids[1].len()
            {
                return false;
            }
            for (&one, &other) in kids[0].iter().zip(&kids[1]) {
                let first = binders[0].len();
                todo.push([0, 1].map(|k| {
                    let (kid, more) = [one, other][k];
                    let under = (0..more as usize).fold(pair[k].1, |around, j| {
                        let value = match forms[k] {
                            Tm::Let(_, _, it, _) => Some((it, around)),
                            _ => None,
                        };
                        binders[k].push(Binder {
                            around,
                            twin: first + j,
                            value,
                            levels: binders[k][around].levels.clone(),
                        });
                        binders[k].len() - 1
                    });
                    (kid, under)
                }));
            }
        }
        true
    }

    /// Puts into `moved`, in words, whatever differs between the two items at one place.
    fn same_item(&mut self, kind: &str, base: Apart, after: Apart, moved: &mut Vec<String>) {
        let words = |a: &Apart| a.terms.iter().map(|t| t.0.clone()).collect::<Vec<_>>();
        if base.plain != after.plain || words(&base) != words(&after) {
            let (terms, now) = (base.terms.len(), after.terms.len());
            moved.push(format!(
                "{kind} {} ({terms} terms)\n  became {} ({now} terms)",
                base.plain, after.plain
            ));
            return;
        }
        for ((what, t), (_, u)) in base.terms.into_iter().zip(after.terms) {
            if let Err(parted) = self.same_tree(t, u)
                && !self.same_as_promised(t, u)
            {
                moved.push(format!("{kind} {}: its {what} moved: {parted}", base.plain));
            }
        }
    }

    /// Every item that is not the same in both, in words.
    fn moved(&mut self) -> Vec<String> {
        let (g, h) = (self.base, self.after);
        let held = |g: &Globals| {
            (
                g.defs().iter().flatten().count(),
                g.datas().iter().flatten().count(),
                g.records().iter().flatten().count(),
            )
        };
        if held(g) != held(h) {
            let first = (g.defs().iter().flatten().zip(h.defs().iter().flatten()))
                .find(|(d, e)| less_its_number(&d.name) != less_its_number(&e.name))
                .map(|(d, e)| format!("{} against {}", d.name, e.name));
            return vec![format!(
                "{:?} definitions, data and record declarations became {:?}; the first two definitions \
                 at one place with different names: {first:?}",
                held(g),
                held(h)
            )];
        }
        let mut moved = Vec::new();
        for (d, e) in g.defs().iter().flatten().zip(h.defs().iter().flatten()) {
            self.same_item("definition", definition(d), definition(e), &mut moved);
        }
        for (d, e) in g.datas().iter().flatten().zip(h.datas().iter().flatten()) {
            let [at, other_at] = &self.places;
            let (d, e) = (data(g.terms(), at, d), data(h.terms(), other_at, e));
            self.same_item("data declaration", d, e, &mut moved);
        }
        for (r, s) in g
            .records()
            .iter()
            .flatten()
            .zip(h.records().iter().flatten())
        {
            let [at, other_at] = &self.places;
            let (r, s) = (record(g.terms(), at, r), record(h.terms(), other_at, s));
            self.same_item("record declaration", r, s, &mut moved);
        }
        moved
    }
}

/// The file elaborated with plain options.
fn plainly(path: &Path, text: &str, stack: StackBudget) -> Checked {
    let limits = Limits::on(stack);
    check_path(path, text, CheckOptions::under(limits))
}

/// `text` with the changes made, and where their inserted texts lie in it; or what is wrong with the
/// changes.
fn made(text: &str, changes: &[Change]) -> Result<(String, Vec<std::ops::Range<usize>>), String> {
    // `free_from`: where the text that no change has touched yet begins
    let (mut edited, mut ranges, mut free_from) = (String::new(), Vec::new(), 0);
    for (k, c) in changes.iter().enumerate() {
        let from = c.offset as usize;
        let to = from + c.delete as usize;
        if from < free_from || (k > 0 && c.offset <= changes[k - 1].offset) {
            return Err(format!(
                "change {k} does not stand after the one before it: {c:?}"
            ));
        }
        if to > text.len() || !text.is_char_boundary(from) || !text.is_char_boundary(to) {
            return Err(format!(
                "change {k} does not lie on characters of the text: {c:?}"
            ));
        }
        edited += &text[free_from..from];
        ranges.push(edited.len()..edited.len() + c.insert.len());
        edited += &c.insert;
        free_from = to;
    }
    edited += &text[free_from..];
    Ok((edited, ranges))
}

/// Everything in which `answer`, given for `text`, whose plain elaboration is `base`, breaks its promise.
fn broken(
    path: &Path,
    text: &str,
    base: &Checked,
    answer: &Answer,
    stack: StackBudget,
) -> Vec<String> {
    if let Some(stopped) = &answer.stopped {
        return match &base.stopped {
            None => vec![format!(
                "the answer says that the file stopped, and it checks: {}",
                stopped.why
            )],
            Some(_) => Vec::new(),
        };
    }
    let (edited, ranges) = match made(text, &answer.changes) {
        Ok(made) => made,
        Err(why) => return vec![why],
    };
    let mut broken = Vec::new();
    for f in &answer.fillings {
        let Ok(given) = &f.outcome else { continue };
        let written = match f.blank {
            Blank::Underscore => given.clone(),
            Blank::Implicit | Blank::Field => format!(" = {given}}}"),
        };
        if !answer.changes.iter().any(|c| c.insert.contains(&written)) {
            let at = f.at.start;
            broken.push(format!(
                "the text given for the blank at byte {at} is in no change: {given}"
            ));
        }
    }
    if ranges.is_empty() {
        return broken;
    }
    if fillings::edited(text, &answer.changes) != edited {
        broken.push("fillings::edited makes the changes otherwise than they say".to_string());
    }
    match antt_elab::parse_file(&edited, stack) {
        Err(e) => broken.push(format!(
            "the edited text does not parse: {}",
            e.message.finding()
        )),
        Ok((toks, cst)) => {
            for e in cst.exprs() {
                let Expr::Seq(items) = e else { continue };
                for item in items {
                    if let Item::Underscore(t) = item
                        && let at = toks.span(*t).start as usize
                        && ranges.iter().any(|r| r.contains(&at))
                    {
                        broken.push(format!(
                            "an inserted text holds a blank, at byte {at} of the edited text"
                        ));
                    }
                }
            }
        }
    }
    let after = plainly(path, &edited, stack);
    if let (None, Some(e)) = (&base.stopped, &after.stopped) {
        broken.push(format!("the edited text stops: {}", e.render(&edited)));
    }
    let statuses = |c: &Checked| -> Vec<(String, &'static str)> {
        (c.decls.iter())
            .map(|d| (d.name.clone(), d.status.name()))
            .collect()
    };
    let (before, now) = (statuses(base), statuses(&after));
    if before != now {
        let first = (before.iter().zip(&now)).find(|(a, b)| a != b);
        broken.push(format!(
            "{} declarations became {}; the first that moved: {first:?}",
            before.len(),
            now.len()
        ));
    }
    broken.extend(Sessions::of(base, &after).moved());
    broken
}

/// xorshift64*, seeded by a number and a word.
struct Rng(u64);

impl Rng {
    fn new(seed: u64, word: &str) -> Rng {
        let mut h = 0xcbf2_9ce4_8422_2325 ^ seed.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        for b in word.bytes() {
            h = (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3);
        }
        Rng(h | 1)
    }

    /// Uniform in 0..n (n > 0).
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        (self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) % n as u64) as usize
    }
}

/// What the line of a tree counts.
#[derive(Default)]
struct Tally {
    files: usize,
    blanks: BTreeMap<&'static str, usize>,
    with_a_text: usize,
    declined: BTreeMap<&'static str, usize>,
    /// blanks asked at alone, and how many of those answers held a text
    asked_alone: usize,
    alone_with_a_text: usize,
    elaborations: u64,
    /// the file that took longest, and its seconds
    slowest: (f64, String),
    failures: Vec<String>,
}

impl Tally {
    fn add(&mut self, other: Tally) {
        self.files += other.files;
        self.with_a_text += other.with_a_text;
        self.asked_alone += other.asked_alone;
        self.alone_with_a_text += other.alone_with_a_text;
        self.elaborations += other.elaborations;
        if other.slowest.0 > self.slowest.0 {
            self.slowest = other.slowest;
        }
        self.failures.extend(other.failures);
        for (mine, theirs) in [
            (&mut self.blanks, other.blanks),
            (&mut self.declined, other.declined),
        ] {
            for (kind, n) in theirs {
                *mine.entry(kind).or_default() += n;
            }
        }
    }
}

/// One file: the answer for the whole of it, then the answers at `places` of its blanks that got a text.
/// The driver loads the file's imports from `cache`, on trust: it elaborates the file tens of times, and
/// the imports are not what is tested.
fn one_file(
    path: &Path,
    shown: &str,
    places: usize,
    seed: u64,
    cache: &Path,
    stack: StackBudget,
) -> Tally {
    let started = std::time::Instant::now();
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{shown}: {e}"));
    let ask = |at: Option<u32>| {
        fillings::answer(&Request {
            path,
            text: &text,
            at,
            limits: Limits::on(stack),
            natives: Default::default(),
            cache: Some(Cache {
                dir: cache.to_path_buf(),
                threads: 0,
            }),
            rounds: fillings::ROUNDS,
        })
    };
    let mut tally = Tally {
        files: 1,
        ..Tally::default()
    };
    let base = plainly(path, &text, stack);
    tally.failures.extend(internal::in_checked(shown, &base));
    let whole = ask(None);
    tally.elaborations += u64::from(whole.elaborations);
    let fail = |asked: &str, broken: Vec<String>| {
        broken
            .into_iter()
            .map(move |b| format!("{shown}, asked {asked}: {b}"))
            .collect::<Vec<_>>()
    };
    tally.failures.extend(fail(
        "about the whole file",
        broken(path, &text, &base, &whole, stack),
    ));
    let mut written: Vec<u32> = Vec::new();
    for f in &whole.fillings {
        let kind = match f.blank {
            Blank::Underscore => "_",
            Blank::Implicit => "implicit arguments",
            Blank::Field => "implicit fields",
        };
        *tally.blanks.entry(kind).or_default() += 1;
        match &f.outcome {
            Ok(_) => written.push(f.ask),
            Err(why) => *tally.declined.entry(why.kind()).or_default() += 1,
        }
    }
    tally.with_a_text = written.len();
    written.sort_unstable();
    written.dedup();
    let mut rng = Rng::new(seed, shown);
    for _ in 0..places.min(written.len()) {
        let at = written.swap_remove(rng.below(written.len()));
        let alone = ask(Some(at));
        tally.asked_alone += 1;
        tally.alone_with_a_text += usize::from(alone.fillings.iter().any(|f| f.outcome.is_ok()));
        tally.elaborations += u64::from(alone.elaborations);
        let asked = format!("at byte {at}");
        tally
            .failures
            .extend(fail(&asked, broken(path, &text, &base, &alone, stack)));
    }
    tally.slowest = (started.elapsed().as_secs_f64(), shown.to_string());
    tally
}

/// Every `.antt` file under `dir`, sorted.
fn texts_under(dir: &Path) -> Vec<PathBuf> {
    let (mut dirs, mut files) = (vec![dir.to_path_buf()], Vec::new());
    while let Some(d) = dirs.pop() {
        for e in std::fs::read_dir(&d).unwrap_or_else(|e| panic!("{}: {e}", d.display())) {
            let p = e.expect("an entry").path();
            match p.is_dir() {
                true => dirs.push(p),
                false if p.extension().is_some_and(|x| x == "antt") => files.push(p),
                false => {}
            }
        }
    }
    files.sort();
    files
}

fn env_number(name: &str, default: u64) -> u64 {
    match std::env::var(name) {
        Ok(s) if !s.is_empty() => s
            .parse()
            .unwrap_or_else(|_| panic!("{name}={s}: not a number")),
        _ => default,
    }
}

/// The oracle over the files under `<tree>/src` of at most `bytes` bytes, one in `every` of them, some at a time, each on a thread with a large stack.
/// Prints the tree's line and gives its failures. `floor`: the fewest blanks that must get a text.
fn over(
    tree: &'static str,
    (bytes, every): (u64, usize),
    places: usize,
    floor: usize,
) -> Vec<String> {
    let started = std::time::Instant::now();
    let (seed, jobs) = (
        env_number("ANTT_ORACLE_SEED", 1),
        env_number("ANTT_ORACLE_JOBS", 8),
    );
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(tree)
        .join("src");
    let mut files = texts_under(&root);
    files.retain(|f| std::fs::metadata(f).is_ok_and(|m| m.len() <= bytes));
    // (by name, so that an edit of a file does not move the sample)
    files.sort();
    let mut files: Vec<_> = files.into_iter().step_by(every).collect();
    assert!(!files.is_empty(), "no text under {}", root.display());
    // (the longest first: the last to end is then not one that began late)
    files.sort_by_key(|f| std::cmp::Reverse(std::fs::metadata(f).map_or(0, |m| m.len())));
    let files = Arc::new(files);
    let next = Arc::new(AtomicUsize::new(0));
    let scratch = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!(
            "antt-fillings-oracle-{}-{}",
            tree.replace('/', "-"),
            std::process::id()
        ));
    let _ = std::fs::remove_dir_all(&scratch);
    let workers: Vec<_> = (0..(jobs as usize).clamp(1, files.len()))
        .map(|_| {
            let (files, next, root) = (files.clone(), next.clone(), root.clone());
            let scratch = scratch.clone();
            std::thread::spawn(move || {
                antt_terms::with_large_stack(move |stack| {
                    let mut tally = Tally::default();
                    while let Some(path) = files.get(next.fetch_add(1, Ordering::Relaxed)) {
                        let shown = path.strip_prefix(&root).unwrap_or(path).display();
                        let shown = format!("{tree}/src/{shown}");
                        // (a panic is that file's failure, and the others are still run)
                        let one = || one_file(path, &shown, places, seed, &scratch, stack);
                        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(one)) {
                            Ok(one) => tally.add(one),
                            Err(p) => {
                                let words = (p.downcast_ref::<String>().map(String::as_str))
                                    .or(p.downcast_ref::<&str>().copied())
                                    .unwrap_or("with no words");
                                tally.failures.push(format!("{shown}: a panic: {words}"));
                            }
                        }
                    }
                    tally
                })
            })
        })
        .collect();
    let mut all = Tally::default();
    for w in workers {
        all.add(w.join().unwrap_or_else(|p| std::panic::resume_unwind(p)));
    }
    let _ = std::fs::remove_dir_all(&scratch);
    all.failures.sort();
    eprintln!(
        "FILLINGS-ORACLE {tree}: {} files; blanks {:?}; {} with a text; declined {:?}; {} asked at alone, \
         {} of them with a text; {} elaborations by the driver; {} failure(s); {:.1} s, of which {:.1} s \
         for {} (seed {seed}, {jobs} at a time)",
        all.files,
        all.blanks,
        all.with_a_text,
        all.declined,
        all.asked_alone,
        all.alone_with_a_text,
        all.elaborations,
        all.failures.len(),
        started.elapsed().as_secs_f64(),
        all.slowest.0,
        all.slowest.1
    );
    // (so that the test cannot come to hold nothing, or much less than it did)
    if all.with_a_text < floor {
        all.failures.push(format!(
            "{tree}: {} blanks got a text, and at least {floor} should: the tree's line says what the others were declined for",
            all.with_a_text
        ));
    }
    all.failures
}

fn fail_with(failures: Vec<String>) {
    assert!(
        failures.is_empty(),
        "FILLINGS-ORACLE: {} failure(s):\n\n{}",
        failures.len(),
        failures.join("\n\n")
    );
}

/// The fewest blanks of a third of `lib`'s shorter files that must get a text. A blank that is declined is no failure, so without a floor the
/// test stays green while `antt info` comes to answer for far fewer blanks. To reset it when `lib` changes: run the test
/// with `--nocapture`, read "with a text" off the tree's line, and leave about eighty below that.
const LIB_WITH_A_TEXT: usize = 2_450;

#[test]
fn fillings_oracle_lib() {
    fail_with(over("lib", (24_000, 3), 2, LIB_WITH_A_TEXT));
}

/// All of `lib`, and the ports (`cargo test --test fillings_oracle -- --ignored --nocapture`), one tree after another.
#[test]
#[ignore = "it elaborates four trees many times over"]
fn fillings_oracle_ports() {
    const PORTS: [(&str, &str); 4] = [
        ("lib", "lib"),
        ("cubical", "port/cubical"),
        ("collections", "port/collections"),
        ("seplogic", "port/seplogic"),
    ];
    let trees: Vec<&'static str> = match std::env::var("ANTT_ORACLE_TREES") {
        Ok(list) if !list.is_empty() => (list.split(',').map(str::trim))
            .map(|w| {
                let known = PORTS.iter().find(|p| p.0 == w);
                known
                    .unwrap_or_else(|| panic!("ANTT_ORACLE_TREES: no tree `{w}`"))
                    .1
            })
            .collect(),
        _ => PORTS.iter().map(|p| p.1).collect(),
    };
    fail_with(
        trees
            .into_iter()
            .flat_map(|tree| over(tree, (u64::MAX, 1), 1, 1))
            .collect(),
    );
}

/// An answer made by hand: `to` in place of the one `from` in `text`, for each pair.
fn by_hand(text: &str, swaps: &[(&str, &str)]) -> Answer {
    let changes = swaps.iter().map(|(from, to)| {
        assert_eq!(text.matches(from).count(), 1, "{from}");
        Change {
            offset: text.find(from).expect("counted") as u32,
            delete: from.len() as u32,
            insert: to.to_string(),
        }
    });
    Answer {
        fillings: Vec::new(),
        changes: changes.collect(),
        stopped: None,
        elaborations: 0,
        caught: Vec::new(),
    }
}

/// A path at which no file stands, in a folder with the one-line project file and a root module whose `mod` line names
/// it: where a text made by hand is "at". Beside it stands the module `Lent` ([`LENT`]).
fn no_such_file() -> PathBuf {
    static DIR: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
    let laid = || {
        let dir = std::env::temp_dir().join(format!("fillings-oracle-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("a folder");
        // (by hand: no file stands behind the line)
        std::fs::write(dir.join("Lib.antt"), "mod NoSuchFile\n").expect("the root module");
        std::fs::write(dir.join("Lent.antt"), LENT).expect("a module beside it");
        common::scratch_project(&dir);
        dir
    };
    DIR.get_or_init(laid).join("NoSuchFile.antt")
}

/// What [`broken`] says of answers made by hand for `text`: for each list of swaps, the failures joined.
fn said_of(
    text: &'static str,
    answers: &'static [&'static [(&'static str, &'static str)]],
) -> Vec<String> {
    antt_terms::with_large_stack(move |stack| {
        let path = no_such_file();
        let base = plainly(&path, text, stack);
        assert!(base.stopped.is_none() && base.decls.iter().all(|d| d.errors.is_empty()));
        (answers.iter())
            .map(|swaps| broken(&path, text, &base, &by_hand(text, swaps), stack).join("\n"))
            .collect()
    })
}

const TEXT: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev id : {A : Type 0} → A → A
id x = x

abbrev const : {A B : Type 0} → A → B → A
const x y = x

abbrev Nat : Type 0
Nat = ℕ

abbrev one : ℕ
one = id (suc zero)

abbrev two : ℕ
two = const (suc one) zero

data Side : Type 0 where
  left : Side
  right : ℕ → Side

record Both : Type 0 where
  fst : ℕ
  snd : Side
";

/// The oracle itself: right edits pass, and each kind of wrong one is seen for what it is.
#[test]
fn the_oracle_passes_right_edits_and_sees_wrong_ones() {
    let said = said_of(
        TEXT,
        &[
            // right: the omitted arguments as antt solves them; a binder named _
            &[
                ("id (suc", "id {A = ℕ} (suc"),
                ("const (suc", "const {A = ℕ} {B = ℕ} (suc"),
            ],
            &[("const x y = x", "const x = λ _. x")],
            // another term of the same type; another type for an implicit, refused
            &[("(suc zero)", "(suc (suc zero))")],
            &[("id (suc", "id {A = ℕ → ℕ} (suc")],
            // accepted, the same normal form, another tree
            &[("id (suc zero)", "id (id (suc zero))")],
            // a blank in what is inserted; a text that does not parse; a declaration more
            &[("id (suc", "id {A = _} (suc")],
            &[("id (suc", "id {A = (suc")],
            // (the mark before `two` becomes `three`'s)
            &[("two : ℕ", "three : ℕ\nthree = zero\n\nabbrev two : ℕ")],
            // a data declaration: the constructors' order; a field's type
            &[(
                "  left : Side\n  right : ℕ → Side\n",
                "  right : ℕ → Side\n  left : Side\n",
            )],
            &[("right : ℕ → Side", "right : (ℕ → ℕ) → Side")],
            // a record: a field's type; its name
            &[("  snd : Side", "  snd : ℕ")],
            &[("  snd : Side", "  other : Side")],
            // a definition's type, with the same body
            &[(
                "id : {A : Type 0} → A → A",
                "id : {A : Type 0} → (x : A) → A",
            )],
            &[(
                "const : {A B : Type 0} → A → B → A",
                "const : {B A : Type 0} → B → A → B",
            )],
            &[("two : ℕ\n", "two : Nat\n")],
            // one item more, with the declarations as they were
            &[(
                "one = id (suc zero)\n",
                "one = id (suc zero)\n  where\n  unused : ℕ\n  unused = zero\n",
            )],
        ],
    );
    let expected = [
        "",
        "",
        "definition scratch.NoSuchFile.one, 0 level parameters, Checked: its body moved",
        "the first that moved: Some(((\"one\", \"admitted\"), (\"one\", \"rejected\")))",
        "definition scratch.NoSuchFile.one, 0 level parameters, Checked: its body moved",
        "an inserted text holds a blank",
        "the edited text does not parse",
        "8 declarations became 9",
        "constructor scratch.NoSuchFile.left of sort 0",
        ": its scratch.NoSuchFile.right's field",
        "fields [\"fst\", \"snd\"], Checked: its field snd moved",
        "fields [\"fst\", \"other\"], Checked",
        "",
        "",
        "definition scratch.NoSuchFile.two, 0 level parameters, Checked: its type moved",
        "definitions, data and record declarations became",
    ];
    assert_eq!(said.len(), expected.len());
    for (k, (said, expected)) in said.iter().zip(expected).enumerate() {
        match expected {
            "" => assert_eq!(said, "", "answer {k}"),
            _ => assert!(said.contains(expected), "answer {k}: {said}"),
        }
    }
}

const LENT: &str = "\
pub data ℕ : Type 0 where
  zero : ℕ

abbrev pub Nat : Type 0
Nat = ℕ

pub record Has : Type 1 where
  pub It : Type 0

abbrev pub has : Type 0 → Has
has A = record { It = A }

pub mod R {ℓ} (A : Type ℓ) where
  pub same : A → A
  same x = x

pub keep : {A : Type 0} {a : A} → Id A a a → ℕ
keep e = zero

from R (ℕ → ℕ) use same

pub far : (f : ℕ → ℕ) → Id (ℕ → ℕ) (same f) (same f)
far f = refl
";

/// The term that a line of the file gives passes for the definition made of it. Another item does not, though it converts, and
/// neither does the term of another module's line.
#[test]
fn the_term_of_a_line_passes_for_the_definition_made_of_it() {
    const LINES: &str = "\
from scratch.Lent use ℕ, Nat, has, keep, far
use scratch.Lent.R

from R (ℕ → ℕ) use same as once

t : (f : ℕ → ℕ) → Id _ (once f) (once f)
t f = refl

mod _ {ℓ κ} (X : Type ℓ) (Y : Type κ) where
  from R (X → Y) use same

  u : (g : X → Y) → Id _ (same g) (same g)
  u g = refl

v : (h : ℕ → Nat) → ℕ
v h = keep (u ℕ Nat h)

w : (k : ℕ → ℕ) → ℕ
w k = keep (far k)

open (has ℕ) use It

x : It → ℕ
x n = keep {A = _} {a = n} refl
";
    let said = said_of(
        LINES,
        &[
            &[("_ (once", "(ℕ → ℕ) (once")],
            &[("_ (same", "(X → Y) (same")],
            &[("keep (u", "keep {a = R.same (ℕ → Nat) h} (u")],
            &[("{A = _}", "{A = (has ℕ).It}")],
            &[("_ (once", "(ℕ → Nat) (once")],
            &[("keep (u", "keep {a = R.same (Nat → ℕ) h} (u")],
            &[("{A = _}", "{A = (has Nat).It}")],
            &[("{A = _}", "{A = ℕ}")],
            &[("keep (far", "keep {a = R.same (ℕ → ℕ) k} (far")],
        ],
    );
    let moved = ["", "", "", "", "t", "v", "x", "x", "w"];
    for (k, (said, moved)) in said.iter().zip(moved).enumerate() {
        let named = format!("definition scratch.NoSuchFile.{moved}");
        match moved {
            "" => assert_eq!(said, "", "answer {k}"),
            _ => assert!(said.starts_with(&named), "answer {k}: {said}"),
        }
    }
}

/// Terms made by hand: the line's term stands at the levels and the arguments of the call, and only for a definition so named.
#[test]
fn the_term_of_a_line_stands_at_the_levels_and_arguments_of_the_call() {
    use antt_terms::level::LevelParam;
    use antt_terms::syntax::Ix;
    let mut g = judged(Globals::on(StackBudget::UNLIMITED));
    let own_from = g.defs().len() as u32;
    let x = g.terms().name("x");
    let universe = |g: &Globals, l| g.terms().add(Tm::Type(g.terms().level(l)));
    let [small, large] = [0, 1].map(|n| universe(&g, Level::param(LevelParam(0), n)));
    let [v0, v1] = [0, 1].map(|i| g.terms().add(Tm::Var(Ix(i))));
    let pi = |g: &Globals, a, b| g.terms().add(Tm::Pi(x, a, b));
    let over_two = |g: &Globals, t| g.terms().add(Tm::Lam(x, g.terms().add(Tm::Lam(x, t))));
    // λ A B. A → Type ℓ
    let (ty, body) = (
        pi(&g, small, pi(&g, small, large)),
        over_two(&g, pi(&g, v1, small)),
    );
    let names = [
        "m.f.@generated.@where.1",
        "m.g.@generated",
        "m.module.@generated",
        "m.h",
    ];
    let [f, other, parameters, plain] =
        names.map(|it| g.add_definition(it, &["ℓ"], ty, body).expect("well typed"));
    let ts = g.terms();
    let call = |d, level, a, b| {
        let levels = ts.level_args(&[ts.level(Level::constant(level))]);
        let head = ts.add(Tm::Def(d, levels));
        over_two(&g, ts.add(Tm::App(ts.add(Tm::App(head, a)), b)))
    };
    let term = |a, level| over_two(&g, pi(&g, a, universe(&g, Level::constant(level))));
    for (k, (own_from, t, u, same)) in [
        (own_from, call(f, 1, v0, v1), term(v0, 1), true),
        (own_from, term(v1, 2), call(other, 2, v1, v0), true),
        (own_from, call(f, 1, v0, v1), call(other, 1, v0, v0), true),
        (own_from, call(f, 1, v0, v1), term(v0, 0), false),
        (own_from, call(f, 1, v0, v1), term(v1, 1), false),
        (own_from, call(f, 1, v0, v1), call(other, 1, v1, v1), false),
        (own_from, call(f, 1, v0, v1), call(f, 1, v0, v0), false),
        (own_from, call(parameters, 1, v0, v1), term(v0, 1), false),
        (own_from, call(plain, 1, v0, v1), term(v0, 1), false),
        (own_from + 1, call(f, 1, v0, v1), term(v0, 1), false),
    ]
    .into_iter()
    .enumerate()
    {
        let sessions = Sessions {
            own_from: [own_from; 2],
            ..Sessions::new(&g, &g)
        };
        assert_eq!(sessions.same_as_promised(t, u), same, "pair {k}");
    }
}

#[test]
fn changes_out_of_order_or_off_the_text_are_seen() {
    let change = |offset, delete, insert: &str| Change {
        offset,
        delete,
        insert: insert.to_string(),
    };
    let text = "aℕb";
    let right = made(
        text,
        &[change(0, 1, "xyz"), change(1, 3, ""), change(4, 0, "w")],
    );
    assert_eq!(right, Ok(("xyzwb".to_string(), vec![0..3, 3..3, 3..4])));
    for wrong in [
        vec![change(1, 0, "x"), change(0, 0, "y")],
        vec![change(1, 0, "x"), change(1, 0, "y")],
        vec![change(0, 4, "x"), change(1, 0, "y")],
        vec![change(2, 0, "x")],
        vec![change(1, 1, "x")],
        vec![change(4, 2, "x")],
    ] {
        assert!(made(text, &wrong).is_err(), "{wrong:?}");
    }
}

#[test]
fn a_text_that_stands_in_no_change_is_seen() {
    let said = antt_terms::with_large_stack(|stack| {
        let path = no_such_file();
        let base = plainly(&path, TEXT, stack);
        ["ℕ", "ℕ → ℕ"].map(|given| {
            let filling = fillings::Filling {
                blank: Blank::Implicit,
                of: "id".to_string(),
                binder: antt_elab::ast::ImplicitBinder::in_braces("A"),
                at: antt_elab::span::Span::new(0, 0),
                ask: 0,
                outcome: Ok(given.to_string()),
            };
            let answer = Answer {
                fillings: vec![filling],
                ..by_hand(TEXT, &[("id (suc", "id {A = ℕ} (suc")])
            };
            broken(&path, TEXT, &base, &answer, stack).join("\n")
        })
    });
    assert_eq!(said[0], "");
    assert!(said[1].contains("is in no change: ℕ → ℕ"), "{}", said[1]);
}

/// An answer that says "stopped" is a failure exactly if the file checks.
#[test]
fn stopped_is_believed_only_of_a_file_that_stops() {
    let said = antt_terms::with_large_stack(|stack| {
        let path = no_such_file();
        let stopped = Answer {
            stopped: Some(antt_elab::fillings::Stopped {
                why: "it stopped".to_string(),
                could_not_tell: false,
            }),
            ..by_hand("", &[])
        };
        [TEXT, "one : (\n"]
            .map(|text| broken(&path, text, &plainly(&path, text, stack), &stopped, stack).len())
    });
    assert_eq!(said, [1, 0]);
}

/// The fixture of chained implicit arguments: with one omitted argument written every item is the same. With that argument written at the SECOND
/// `dup` as if it were the first's, the file is refused.
#[test]
fn a_chain_of_implicits_with_one_written_is_the_same_item() {
    let said = antt_terms::with_large_stack(|stack| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../fixtures/surface/accept/core/ChainedImplicitsBecomeDefinitions.antt");
        let text = std::fs::read_to_string(&path).expect("readable");
        let base = plainly(&path, &text, stack);
        let at = |word: &str| text.find(word).expect("in the fixture") as u32 + 3;
        [("dup x0 in", " {A = Unit}"), ("dup x1 in", " {A = Unit}")].map(|(word, insert)| {
            let answer = Answer {
                changes: vec![Change {
                    offset: at(word),
                    delete: 0,
                    insert: insert.to_string(),
                }],
                ..by_hand("", &[])
            };
            broken(&path, &text, &base, &answer, stack).len()
        })
    });
    assert_eq!(said[0], 0);
    assert!(said[1] > 0);
}

/// Two declarations are rejected in both texts: in the one by the kernel, which leaves their ids used
/// up, and in the other by the elaborator, before the kernel is asked. What follows them has other ids
/// in the two sessions and is the same all the same. A field whose type the edit changes is reported.
#[test]
fn what_follows_a_candidate_that_the_kernel_refused_is_the_same_item() {
    const REFUSED: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Wrap : Type 0 where
  wrap : Type 0 → Wrap

record Big : Type 0 where
  big : Type 0

data Side : Type 0 where
  left : Side
  right : ℕ → Side

record Both : Type 0 where
  fst : ℕ
  snd : Side

abbrev first : Both → ℕ
first b = b.fst
";
    let by_the_elaborator = [
        ("wrap : Type 0 → Wrap", "wrap : (Wrap → ℕ) → Wrap"),
        ("big : Type 0", "big : nowhere"),
    ];
    let said = antt_terms::with_large_stack(move |stack| {
        let path = no_such_file();
        let base = plainly(&path, REFUSED, stack);
        let answer = by_hand(REFUSED, &by_the_elaborator);
        let edited = made(REFUSED, &answer.changes).expect("two changes").0;
        let after = plainly(&path, &edited, stack);
        let ids = |c: &Checked| [c.globals.datas().len(), c.globals.records().len()];
        assert_ne!(ids(&base), ids(&after));
        let and_a_field = [&by_the_elaborator[..], &[("  snd : Side", "  snd : ℕ")]].concat();
        [answer, by_hand(REFUSED, &and_a_field)]
            .map(|answer| broken(&path, REFUSED, &base, &answer, stack).join("\n"))
    });
    assert_eq!(said[0], "");
    assert!(said[1].contains(": its field snd moved"), "{}", said[1]);
}

/// A definition that was withdrawn spends an id and takes no place: what is admitted after it is the same items as without it. The check of
/// the written clauses admits definitions only while the kernel is asked and withdraws them, and how many can differ
/// between a text and the text with a blank written out. A reference to ANOTHER held definition is still seen, with and without a
/// withdrawn one between.
#[test]
fn a_withdrawn_definition_moves_ids_and_no_place() {
    /// `a`, `b = a`, then `c` = the definition at place `c_is`; with `withdrawn` definitions admitted and taken back after `a`.
    fn session(withdrawn: usize, c_is: usize) -> Globals {
        let mut g = judged(Globals::on(StackBudget::UNLIMITED));
        let universe =
            |g: &Globals, n| (g.terms()).add(Tm::Type(g.terms().level(Level::constant(n))));
        let (small, large) = (universe(&g, 0), universe(&g, 1));
        let named = |g: &Globals, d| g.terms().add(Tm::Def(d, g.terms().level_args(&[])));
        let a = g.add_definition("a", &[], large, small).expect("a");
        for k in 0..withdrawn {
            g.begin_group();
            (g.add_definition(&format!("passing{k}"), &[], large, small)).expect("well typed");
            g.end_group(false);
        }
        let body = named(&g, a);
        let b = g.add_definition("b", &[], large, body).expect("b");
        let body = named(&g, [a, b][c_is]);
        g.add_definition("c", &[], large, body).expect("c");
        g
    }
    for (base, after, same) in [
        ((0, 1), (0, 1), true),
        ((0, 1), (1, 1), true),
        ((2, 1), (1, 1), true),
        ((0, 0), (3, 0), true),
        ((0, 1), (0, 0), false),
        ((0, 1), (1, 0), false),
        ((2, 0), (0, 1), false),
    ] {
        let (g, h) = (session(base.0, base.1), session(after.0, after.1));
        let moved = Sessions::new(&g, &h).moved();
        assert_eq!(moved.is_empty(), same, "{base:?}, {after:?}: {moved:?}");
    }
}

/// Hand-made terms that differ in one thing each: [`Sessions::same_tree`] says yes of each with itself
/// (in another session's arena, where every item that it names has another id) and no of every two.
#[test]
fn two_terms_are_the_same_tree_only_if_nothing_that_counts_differs() {
    use antt_terms::data::{DataSig, SortSig};
    use antt_terms::level::LevelParam;
    use antt_terms::native::{ExtensionRef, NativeExtension, NativeRegistry};
    use antt_terms::record::RecordSig;
    use antt_terms::syntax::{ConRef, DataId, DefId, Ix, Lit, MetaId, RecordId, SortRef};
    type Ids = (DefId, DataId, RecordId);
    /// A definition, a data declaration and a record of these names, handed to the kernel.
    fn add(g: &mut Globals, [def, data, record]: [&str; 3]) -> Result<Ids, antt_terms::Error> {
        let universe = |n| g.terms().add(Tm::Type(g.terms().level(Level::constant(n))));
        let (ty, body) = (universe(1), universe(0));
        let def = g.add_definition(def, &[], ty, body);
        let data = g.add_data(&DataSig {
            level_names: Vec::new(),
            level: Level::constant(0),
            params: Vec::new(),
            sorts: vec![SortSig {
                name: data.to_string(),
                indices: Vec::new(),
            }],
            cons: Vec::new(),
        });
        let record = g.add_record(&RecordSig {
            name: record.to_string(),
            level_names: Vec::new(),
            level: Level::constant(0),
            params: Vec::new(),
            fields: Vec::new(),
        });
        Ok((def?, data?, record?))
    }
    /// A session that holds two items of each kind beyond the prelude, and their ids. With `refusals`,
    /// the kernel has refused a candidate of each kind before each of them, because its name is taken.
    fn session(refusals: bool) -> (Globals, [Ids; 2]) {
        let mut g = judged(Globals::on(StackBudget::UNLIMITED));
        let taken = g.defs().iter().flatten().next().expect("a prelude");
        let taken = taken.name.to_string();
        let ids = [["a", "A", "Ra"], ["b", "B", "Rb"]].map(|names| {
            if refusals {
                let rows = |g: &Globals| [g.defs().len(), g.datas().len(), g.records().len()];
                let before = rows(&g);
                assert!(add(&mut g, [taken.as_str(); 3]).is_err());
                assert_eq!(rows(&g), before.map(|n| n + 1));
            }
            add(&mut g, names).expect("admitted")
        });
        (g, ids)
    }
    /// An extension that only has a name, for literals to belong to.
    #[derive(Debug)]
    struct Toy(&'static str);
    impl NativeExtension for Toy {
        fn name(&self) -> &'static str {
            self.0
        }
        fn summary(&self) -> &'static str {
            "for this test"
        }
    }
    static TOYS: [ExtensionRef; 2] = [&Toy("one"), &Toy("two")];
    /// The same list in whichever arena; `ids` are the items that the terms name, and `x` is the name
    /// of every binder.
    fn terms(ts: &Terms, ids: &[Ids; 2], x: &str) -> Vec<TmId> {
        let x = ts.name(x);
        let (f, g) = (ts.name("f"), ts.name("g"));
        let [a, b, c, d] = [0, 1, 2, 3].map(|i| ts.add(Tm::Var(Ix(i))));
        let level = |l: Level| ts.level(l);
        let (l0, l1) = (level(Level::constant(0)), level(Level::constant(1)));
        let (la, lb) = (
            level(Level::param(LevelParam(0), 0)),
            level(Level::param(LevelParam(1), 0)),
        );
        let sort = |data: usize, sort| SortRef {
            data: ids[data].1,
            sort,
        };
        let con = |data: usize, con| ConRef {
            data: ids[data].1,
            con,
        };
        let mut forms = vec![Tm::Var(Ix(4)), Tm::Meta(MetaId(4)), Tm::Meta(MetaId(5))];
        forms.extend([l0, l1, la, lb].map(Tm::Type));
        for ls in [&[][..], &[l0], &[l1], &[l0, l0], &[l0, l1], &[l1, l0]] {
            let ls = ts.level_args(ls);
            forms.extend([
                Tm::Def(ids[0].0, ls),
                Tm::Def(ids[1].0, ls),
                Tm::RecordTy(ids[0].2, ls),
                Tm::RecordTy(ids[1].2, ls),
            ]);
            for (i, j) in [(0, 0), (0, 1), (1, 0)] {
                forms.extend([
                    Tm::DataTy(sort(i, j), ls),
                    Tm::Elim(sort(i, j), ls),
                    Tm::PathCon(con(i, j), ls),
                ]);
            }
        }
        for kids in [&[][..], &[a], &[b], &[a, b], &[b, a]] {
            let run = ts.args(kids);
            forms.extend([
                Tm::Con(con(0, 0), run),
                Tm::Con(con(0, 1), run),
                Tm::Con(con(1, 0), run),
            ]);
        }
        for fs in [
            &[][..],
            &[(f, a)],
            &[(g, a)],
            &[(f, b)],
            &[(f, a), (g, b)],
            &[(g, a), (f, b)],
        ] {
            let fs = ts.fields(fs);
            forms.extend([Tm::RecTy(fs), Tm::Rec(fs)]);
        }
        forms.extend([Tm::Proj(a, f), Tm::Proj(a, g), Tm::Proj(b, f)]);
        for (ext, bytes) in [
            ("one", &[0][..]),
            ("one", &[1]),
            ("one", &[0, 0]),
            ("two", &[0]),
        ] {
            let ext = NativeRegistry::new(&TOYS).get(ext).expect("registered").0;
            let bytes = bytes.into();
            forms.push(Tm::Lit(ts.lit(Lit { ext, bytes }).0));
        }
        forms.extend([
            Tm::IType,
            Tm::I0,
            Tm::I1,
            Tm::CofType,
            Tm::CofTop,
            Tm::CofBot,
            Tm::Prf,
        ]);
        for k in [a, b] {
            forms.extend([
                Tm::Lam(x, k),
                Tm::Bind(x, k),
                Tm::ILam(x, k),
                Tm::CLam(x, k),
                Tm::Ext(x, k),
                Tm::ExtLam(x, k),
                Tm::PrfType(k),
                Tm::InS(k),
                Tm::OutS(k),
            ]);
        }
        for (k, l) in [(a, b), (b, a), (a, a)] {
            forms.extend([
                Tm::The(k, l),
                Tm::App(k, l),
                Tm::Pi(x, k, l),
                Tm::LamP(k, l),
                Tm::ExtBody(k, l),
                Tm::CofEq(k, l),
                Tm::CofAnd(k, l),
                Tm::CofOr(k, l),
            ]);
        }
        for (k, l, m) in [(a, b, c), (a, c, b), (b, a, c)] {
            forms.extend([Tm::Let(x, k, l, m), Tm::SubTy(k, l, m)]);
            forms.extend([Tm::Coe(k, l, m, d), Tm::FCoe(k, l, m, d), Tm::V(k, l, m, d)]);
            forms.extend([Tm::Coe(d, k, l, m), Tm::FCoe(d, k, l, m), Tm::V(d, k, l, m)]);
        }
        for kids in [&[a, b, c, d][..], &[a, b, d, c], &[a, b, c, d, a, b]] {
            let run = ts.args(kids);
            forms.extend([
                Tm::ExtApp(run),
                Tm::Sys(run),
                Tm::TCoe(run),
                Tm::Spec(run),
                Tm::HCom(run),
                Tm::Cap(run),
            ]);
        }
        forms.push(Tm::Box(ts.args(&[a, b, c, d])));
        forms.push(Tm::Box(ts.args(&[a, b, c, d, a, b, c])));
        forms.push(Tm::VIn(ts.args(&[a, b, c, d, a, b])));
        forms.push(Tm::VIn(ts.args(&[a, b, c, d, b, a])));
        forms.push(Tm::VProj(ts.args(&[a, b, c, d, a])));
        forms.push(Tm::VProj(ts.args(&[a, b, c, d, b])));
        forms.into_iter().map(|form| ts.add(form)).collect()
    }
    let ((base, ids), (after, other_ids)) = (session(false), session(true));
    for (a, b) in ids.iter().zip(&other_ids) {
        assert!(a.0 != b.0 && a.1 != b.1 && a.2 != b.2, "{a:?}, {b:?}");
    }
    // (another arena, filled otherwise before, and other names for the binders)
    after.terms().add(Tm::I0);
    let ts = terms(base.terms(), &ids, "x");
    let us = terms(after.terms(), &other_ids, "y");
    assert!(ts.len() >= 200, "{}", ts.len());
    let mut sessions = Sessions::new(&base, &after);
    for (i, &t) in ts.iter().enumerate() {
        for (j, &u) in us.iter().enumerate() {
            let same = sessions.same_tree(t, u).is_ok();
            assert_eq!(
                same,
                i == j,
                "{:?}, {:?}",
                base.terms().get(t),
                after.terms().get(u)
            );
        }
    }
}
