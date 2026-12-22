// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Uncurrying the record argument of a function: of the function itself where it is private to one
//! clause, of a copy of it where other files may call it.
//!
//! Agda lets a clause match inside a record: '… | u , p , refl' on a value of a declared record
//! type, or 'entry ._ ._ (x , y , refl , refl) = …' in a 'where' block. antt's records have no
//! constructor patterns in clauses. Where every component is a variable the emitter prints one
//! variable for the record and reads the components by projections (emit/decl.rs,
//! record_pattern_vars); 'refl' cannot be read so, because it refines the clause's other
//! variables. A with-function is Agda's own auxiliary, and a where-helper that nothing outside its
//! own clause's where block uses is as private (private_helper), so the signature of either may
//! change: this pass gives it the record's FIELDS as separate arguments and makes its calls pass
//! the projections. The clause is then an ordinary one, 'with-N … u p refl = …'.
//!
//! It leaves such a function as Agda has it (and its clause a hole) where the type shows the
//! record neither itself nor under a one-clause name for it ('A × B = Σ A (λ _ → B)'), where a
//! clause has no constructor pattern there, and where antt would not take the resulting match
//! (see the guard in split_once).
//!
//! Any other function keeps its argument list, since another file may call it (one that only has
//! such a helper's shape included): a COPY of its entry is taken apart instead, and the function is
//! left one clause that calls the copy with the projections (copy_of's refusals say where none is
//! made; a copy can still end as a hole for a reason of the emitter's). A record's pattern directly
//! under a data constructor's pattern: dispatch_on. The built-in Σ: emit/decl.rs sigma_split.

use crate::emit::Library;
use crate::syntax::{
    Arg, ArgInfo, Binder, Clause, Defn, Entry, Pattern, QName, Sort, Term, Visibility,
};
use crate::users::Users;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

type Args = Vec<Arg<Rc<Term>>>;

/// The library while the pass rewrites it. users says which entries mention a function, so its
/// calls are looked for only there. undo holds what roll_back puts back: what the entries written
/// since the last begin held before.
struct Work<'a> {
    lib: &'a mut Library,
    users: Users,
    undo: Option<Undo>,
}

/// For each entry written since begin, what it held before (None: it did not exist), and the
/// library's order as it was, if it has changed.
#[derive(Default)]
struct Undo {
    entries: HashMap<QName, Option<Entry>>,
    order: Option<Vec<QName>>,
}

impl Work<'_> {
    fn begin(&mut self) {
        self.undo = Some(Undo::default());
    }

    /// Puts the library back as it was at 'begin'.
    fn roll_back(&mut self) {
        let Some(undo) = self.undo.take() else {
            return;
        };
        if let Some(order) = undo.order {
            self.lib.order = order;
        }
        for (k, old) in undo.entries {
            match old {
                Some(e) => {
                    self.lib.entries.insert(k.clone(), e);
                }
                None => {
                    self.lib.entries.remove(&k);
                }
            }
            self.users.refresh(self.lib, &k);
        }
    }

    /// Writes or adds the entry k. Any other write is not rolled back, and users does not see it.
    fn write(&mut self, k: QName, e: Entry) {
        if let Some(undo) = &mut self.undo
            && !undo.entries.contains_key(&k)
        {
            undo.entries
                .insert(k.clone(), self.lib.entries.get(&k).cloned());
        }
        self.lib.entries.insert(k.clone(), e);
        self.users.refresh(self.lib, &k);
    }

    /// Call before changing the library's order, so that roll_back can restore it.
    fn order_changes(&mut self) {
        if let Some(undo) = &mut self.undo
            && undo.order.is_none()
        {
            undo.order = Some(self.lib.order.clone());
        }
    }
}

/// What most refusals end with; a line that joins two reasons says it once, at its end.
const ADVICE: &str = "Fill the hole by hand or with an override file (README, 'The port tree')";

/// A reason without that sentence at its end.
fn without_advice(why: &str) -> &str {
    why.strip_suffix(ADVICE)
        .map_or(why, |w| w.trim_end().trim_end_matches('.'))
}

#[derive(Default)]
pub struct Report {
    /// with-functions, private where-helpers, copies ('copied') and new functions ('dispatched')
    /// whose record arguments were replaced by their fields, and how many records were taken apart
    pub split: Vec<(QName, usize)>,
    /// the candidates that are left as Agda has them, and why (a function that only has a private
    /// helper's shape included)
    pub declined: Vec<(QName, String)>,
    /// a function whose argument list must stay (other files may call it), and the new function
    /// that has its clauses and takes the record's fields as separate arguments
    pub copied: Vec<(QName, QName)>,
    /// such a function that has no helper's shape and whose clauses could not be moved, and why
    pub kept: Vec<(QName, String)>,
    /// a function that matches inside a record's pattern directly UNDER a data constructor's
    /// pattern: it keeps its argument list and is left one clause for each constructor, which calls
    /// a new function; all the new functions (those with a record taken apart are in 'split' too)
    pub dispatched: Vec<(QName, Vec<QName>)>,
}

impl Report {
    pub fn lines(&self) -> Vec<String> {
        // (a copy, and a new function of 'dispatched', is named in its function's line, below)
        let mut split: Vec<&(QName, usize)> = self
            .split
            .iter()
            .filter(|(g, _)| {
                !self.copied.iter().any(|(_, h)| h == g)
                    && !self.dispatched.iter().any(|(_, hs)| hs.contains(g))
            })
            .collect();
        split.sort_by(|a, b| a.0.text.cmp(&b.0.text));
        let mut out: Vec<String> = split
            .iter()
            .map(|(g, n)| {
                format!(
                    "{} matches a constructor inside a record pattern: its argument list now differs from Agda's: it takes that record's fields as separate arguments ({} taken apart), and its calls pass the projections{}",
                    g.text,
                    if *n == 1 {
                        "one record".to_string()
                    } else {
                        format!("{n} records")
                    },
                    if crate::withs::is_with_function(g) {
                        ""
                    } else {
                        "; if it is a definition of an anonymous 'module _' section that files outside this run call, convert those files in this run: they will not type-check against the new argument list"
                    }
                )
            })
            .collect();
        let mut copied: Vec<&(QName, QName)> = self.copied.iter().collect();
        copied.sort_by(|a, b| a.0.text.cmp(&b.0.text));
        for (g, h) in copied {
            let n = self
                .split
                .iter()
                .find(|(q, _)| q == h)
                .map_or(1, |(_, n)| *n);
            out.push(format!(
                "{g} matches a constructor inside a record pattern. Other files may call it, so it keeps its argument list: its clauses are moved to a new function, {h} (the antt file adds a subscript to that name if the module already has one spelled so), which takes the fields of the record ({}) as separate arguments, and {g} now has one clause that calls {h} with the projections. Nothing to do unless {h} is itself listed as a hole: then fill that hole by hand or with an override file (README, 'The port tree')",
                if n == 1 {
                    "one record taken apart".to_string()
                } else {
                    format!("{n} records taken apart")
                },
                g = g.text,
                h = h.text,
            ));
        }
        let mut dispatched: Vec<&(QName, Vec<QName>)> = self.dispatched.iter().collect();
        dispatched.sort_by(|a, b| a.0.text.cmp(&b.0.text));
        for (g, parts) in dispatched {
            let names: Vec<&str> = parts.iter().map(|h| &*h.text).collect();
            out.push(format!(
                "{g} matches a constructor inside a record pattern that stands under another constructor's pattern at one of its arguments. Other files may call it, as far as agda2antt can tell, so it keeps its argument list and now has one clause for each constructor of that argument's data type. Each clause calls a new function ({}; the antt file adds a subscript to such a name if the module already has one spelled so) that has {g}'s clauses for that constructor and takes the constructor's arguments, a record among them as its fields, separately; a new function of the same shape is split the same way. {g} now splits on that argument first, so antt may refuse a lemma that Agda proves by 'refl' about {g} at a variable argument until the lemma splits on that variable (README, 'Translation rules (as built)'). Nothing else to do unless a new function is listed as a hole: then fill that hole by hand or with an override file (README, 'The port tree')",
                names.join(", "),
                g = g.text,
            ));
        }
        let mut kept: Vec<&(QName, String)> = self.kept.iter().collect();
        kept.sort_by(|a, b| a.0.text.cmp(&b.0.text));
        for (g, why) in kept {
            out.push(format!(
                "{} matches a constructor inside a record pattern and is left as Agda has it, so its clause is a hole unless agda2antt prints that pattern some other way (the module's line below counts its holes). Other files may call it, so its argument list must stay, and its clauses could not be moved to functions of their own: {}. {ADVICE}",
                g.text,
                without_advice(why)
            ));
        }
        let mut declined: Vec<&(QName, String)> = self.declined.iter().collect();
        declined.sort_by(|a, b| a.0.text.cmp(&b.0.text));
        for (g, why) in declined {
            out.push(format!(
                "{} matches a constructor inside a record pattern and is left as Agda has it (its clause stays a hole): {why}",
                g.text
            ));
        }
        out
    }
}

/// What is known of a record's constructor: the record's name, its parameter count (read off
/// the constructor's type) and its fields.
struct Rec {
    record: QName,
    npars: usize,
    fields: Vec<Arg<QName>>,
    /// the built-in pair: known, but never taken apart here
    builtin: bool,
}

// Agda's built-in pair: the emitter takes a match inside it apart itself, for any function
// (emit/decl.rs sigma_split), so this pass takes no built-in pair apart; its pattern inside a
// record pattern does not make the pass take the record apart, and may hold variables only.
use crate::emit::SIGMA as BUILTIN_SIGMA;

fn records(lib: &Library) -> HashMap<QName, Rec> {
    let mut out = HashMap::new();
    for e in lib.entries.values() {
        if let Defn::Record { con, fields } = &e.defn
            && let Some(ce) = lib.entries.get(con)
        {
            let mut n = 0;
            let mut t: &Term = &ce.ty;
            while let Term::Pi(_, _, b) = t {
                n += 1;
                t = b;
            }
            if n >= fields.len() {
                out.insert(
                    con.clone(),
                    Rec {
                        record: e.name.clone(),
                        npars: n - fields.len(),
                        fields: fields.clone(),
                        builtin: e.name.is(BUILTIN_SIGMA),
                    },
                );
            }
        }
    }
    out
}

/// Is this a record constructor's pattern with a data constructor, a literal or an absurd
/// pattern among its components (those of record patterns nested in it included)?
fn needs_split(p: &Pattern, recs: &HashMap<QName, Rec>) -> bool {
    match p {
        Pattern::Con(c, ps) if recs.get(c).is_some_and(|r| !r.builtin) => {
            ps.iter().any(|a| match &a.value {
                Pattern::Var(_) | Pattern::Dot(_) | Pattern::Proj(_) => false,
                Pattern::Con(d, _) if recs.get(d).is_some_and(|r| r.builtin) => false,
                q @ Pattern::Con(d, _) if recs.contains_key(d) => needs_split(q, recs),
                Pattern::Con(..) | Pattern::Lit(_) | Pattern::Absurd(_) => true,
            })
        }
        _ => false,
    }
}

/// Is such a record pattern (needs_split) anywhere inside this pattern, under data constructors
/// too? The pass reaches only the ones that are a candidate's own arguments.
fn needs_split_deep(p: &Pattern, recs: &HashMap<QName, Rec>) -> bool {
    needs_split(p, recs)
        || matches!(p, Pattern::Con(_, ps) if ps.iter().any(|a| needs_split_deep(&a.value, recs)))
}

/// A dot pattern inside such a record pattern (nested ones included): a match at another argument
/// forces that field, and antt would have to equate a projection with it.
fn has_dot_inside(p: &Pattern, recs: &HashMap<QName, Rec>) -> bool {
    match p {
        Pattern::Con(c, ps) if recs.contains_key(c) => ps.iter().any(|a| match &a.value {
            Pattern::Dot(_) => true,
            q => has_dot_inside(q, recs),
        }),
        _ => false,
    }
}

pub fn apply(lib: &mut Library) -> Report {
    let recs = records(lib);
    let mut report = Report::default();
    let users = Users::of_library(lib);
    // the candidates: with-functions, and where-helpers that are private to their clause; the
    // leading arguments that are the clause's own variables (0 for a with-function, whose
    // arguments withs::reorder has arranged) are never taken apart
    let mut candidates: Vec<(QName, usize)> = Vec::new();
    // the functions whose argument list must stay; Some: why a helper-shaped one is not private
    let mut public: Vec<(QName, Option<String>)> = Vec::new();
    for g in &lib.order {
        if !wants_split(lib, g, &recs) {
            // (a record's pattern under a data constructor's pattern: an ordinary function only)
            if wants_split_under(lib, g, &recs)
                && !crate::withs::is_with_function(g)
                && matches!(private_helper(lib, &users, g), Private::NotAHelper)
            {
                public.push((g.clone(), None));
            }
            continue;
        }
        if crate::withs::is_with_function(g) {
            candidates.push((g.clone(), 0));
            continue;
        }
        match private_helper(lib, &users, g) {
            Private::Yes(n) => candidates.push((g.clone(), n)),
            Private::No(why) => public.push((g.clone(), Some(why))),
            // (not a lifted where-helper at all: another file may call it)
            Private::NotAHelper => public.push((g.clone(), None)),
        }
    }
    let mut w = Work {
        lib,
        users,
        undo: None,
    };
    for (g, leading) in candidates {
        w.begin();
        match take_apart_all(&mut w, &g, &recs, leading, false) {
            Ok(0) => {}
            Ok(times) => report.split.push((g, times)),
            Err(why) => {
                w.roll_back();
                report.declined.push((g, why));
            }
        }
    }
    // A function that other files may call keeps its argument list: a COPY of it is taken apart and
    // it is left one clause that calls the copy (split_once, as it takes each record apart, makes
    // that call pass the projections). copy_of's refusals say where no copy is made.
    let mut fresh = 0u64;
    for (g, not_private) in public {
        w.begin();
        let refused = |w: &mut Work<'_>, report: &mut Report, g: QName, why: String| {
            w.roll_back();
            let w = why;
            match &not_private {
                Some(np) => report.declined.push((
                    g,
                    format!(
                        "{}; its clauses could not be moved to functions of their own either: {}. {ADVICE}",
                        without_advice(np),
                        without_advice(&w)
                    ),
                )),
                None => report.kept.push((g, w)),
            }
        };
        // g has no record's pattern as an argument of its own: it is here for one directly under a
        // data constructor's pattern, and is left one clause for each constructor (dispatch_on)
        if !wants_split(w.lib, &g, &recs) {
            match dispatch_on(&mut w, &g, &recs, &mut fresh) {
                Ok(first) => {
                    // a new function may itself have the pattern under a constructor's pattern (a
                    // sum in a sum): it is taken in its turn; all or nothing over the whole group
                    let mut why = None;
                    let mut taken = Vec::new();
                    let mut parts = Vec::new();
                    let mut todo = first;
                    while let Some(h) = todo.pop() {
                        let step = if wants_split(w.lib, &h, &recs) {
                            take_apart_all(&mut w, &h, &recs, 0, true)
                                .map(|times| taken.push((h.clone(), times)))
                        } else if wants_split_under(w.lib, &h, &recs) {
                            dispatch_on(&mut w, &h, &recs, &mut fresh).map(|more| todo.extend(more))
                        } else {
                            Ok(())
                        };
                        if let Err(w) = step {
                            why = Some(format!(
                                "agda2antt tried one new function for each constructor at the argument where the record pattern stands under a constructor's pattern, and gave them all up because of {} (which is therefore not in the antt file; it would have had {}'s clauses for one constructor): {w}",
                                h.text, g.text
                            ));
                            break;
                        }
                        parts.push(h);
                    }
                    match why {
                        None => {
                            parts.sort_by(|a, b| a.text.cmp(&b.text));
                            report.split.extend(taken);
                            report.dispatched.push((g, parts));
                        }
                        Some(why) => refused(&mut w, &mut report, g, why),
                    }
                }
                Err(why) => refused(&mut w, &mut report, g, why),
            }
            continue;
        }
        let h = match copy_of(&mut w, &g, &recs, &mut fresh) {
            Ok(h) => h,
            Err(why) => {
                refused(&mut w, &mut report, g, why);
                continue;
            }
        };
        match take_apart_all(&mut w, &h, &recs, 0, true) {
            // (never 0: copy_of found a record pattern to take apart, so the loop ran or refused)
            Ok(times) => {
                report.split.push((h.clone(), times));
                report.copied.push((g, h));
            }
            Err(why) => refused(&mut w, &mut report, g, why),
        }
    }
    report
}

/// Takes apart every record argument of g that some clause matches inside (split_once until none
/// is left), then checks the function as a whole. All or nothing, since a function taken apart
/// halfway would keep its hole for nothing: on Err the caller restores the library. Ok: how many
/// records were taken apart.
fn take_apart_all(
    w: &mut Work<'_>,
    g: &QName,
    recs: &HashMap<QName, Rec>,
    leading: usize,
    dots_inside: bool,
) -> Result<usize, String> {
    let mut times = 0;
    // (each step removes one record pattern from every clause, so this ends)
    while split_once(w, g, recs, leading, dots_inside)? {
        times += 1;
    }
    let lib: &Library = w.lib;
    if wants_split(lib, g, recs) {
        return Err("some clause has something else than the record's constructor pattern at the matched argument".into());
    }
    if times > 0
        && let Some(why) = whole_function_check(lib, g, recs, leading)
    {
        return Err(why);
    }
    if matches!(lib.entries.get(g).map(|e| &e.defn), Some(Defn::Function(cs))
        if cs.iter().any(|c| c.pats.iter().any(|p| needs_split_deep(&p.value, recs))))
    {
        return Err("a record pattern with a constructor inside stands under another constructor's pattern, which agda2antt does not take apart".into());
    }
    Ok(times)
}

/// Has some clause of g a record pattern that needs taking apart (needs_split) DIRECTLY under a
/// data constructor's pattern that is one of g's own arguments?
fn wants_split_under(lib: &Library, g: &QName, recs: &HashMap<QName, Rec>) -> bool {
    matches!(lib.entries.get(g).map(|e| &e.defn), Some(Defn::Function(cs))
        if cs.iter().any(|c| c.pats.iter().any(|p| under_at(&p.value, recs))))
}

fn under_at(p: &Pattern, recs: &HashMap<QName, Rec>) -> bool {
    matches!(p, Pattern::Con(c, ps) if !recs.contains_key(c)
        && ps.iter().any(|a| needs_split(&a.value, recs)))
}

/// g keeps its argument list and has a record's pattern directly under a data constructor's pattern
/// at its own argument i: each constructor c of that data type gets a new function before g (g's
/// clauses for c, c's fields in place of argument i), and g is left one clause for each c, 'g args
/// (c fields) args = g-c args fields args'. Ok: the new functions. Err: why not; nothing written.
fn dispatch_on(
    w: &mut Work<'_>,
    g: &QName,
    recs: &HashMap<QName, Rec>,
    fresh: &mut u64,
) -> Result<Vec<QName>, String> {
    let lib: &Library = w.lib;
    let e = lib.entries.get(g).ok_or("it has no entry")?.clone();
    let Defn::Function(clauses) = &e.defn else {
        return Err("it is no function".into());
    };
    let width = clauses.iter().map(|c| c.pats.len()).min().unwrap_or(0);
    if clauses.iter().any(|c| c.pats.len() != width) {
        return Err("its clauses bind different numbers of arguments".into());
    }
    let Some(i) = (0..width).find(|i| clauses.iter().any(|c| under_at(&c.pats[*i].value, recs)))
    else {
        return Err(
            "no argument of its own has a record's pattern directly under a constructor's pattern"
                .into(),
        );
    };
    // the data type, read off the first clause's constructor
    let Pattern::Con(c0, _) = &clauses[0].pats[i].value else {
        return Err("some clause has a variable, or another pattern that is not a constructor's, at the argument where another clause matches the constructor that holds the record's pattern, and agda2antt does this only when every clause names a constructor there; one clause for each constructor in the Agda source, in place of that clause, removes this obstacle".into());
    };
    let Some(Defn::DataCons { data, .. }) = lib.entries.get(c0).map(|e| &e.defn) else {
        return Err("the dump does not say which data type that constructor belongs to".into());
    };
    let data = data.clone();
    let Some((Defn::Data { pars, cons }, dty)) =
        lib.entries.get(&data).map(|e| (&e.defn, e.ty.clone()))
    else {
        return Err(format!("{} is no data type in the dump", data.text));
    };
    let (pars, cons) = (*pars, cons.clone());
    let mut dbinders = 0;
    let mut t: &Term = &dty;
    while let Term::Pi(_, _, b) = t {
        dbinders += 1;
        t = b;
    }
    if dbinders != pars {
        return Err(format!(
            "{} has indices, and agda2antt does this only for a data type without indices",
            data.text
        ));
    }
    for c in clauses {
        match &c.pats[i].value {
            Pattern::Con(k, _) if cons.contains(k) => {}
            _ => return Err("some clause has a variable, or another pattern that is not a constructor's, at the argument where another clause matches the constructor that holds the record's pattern, and agda2antt does this only when every clause names a constructor there; one clause for each constructor in the Agda source, in place of that clause, removes this obstacle".into()),
        }
    }
    if let Some(k) = cons.iter().find(|k| {
        !clauses
            .iter()
            .any(|c| matches!(&c.pats[i].value, Pattern::Con(k2, _) if k2 == *k))
    }) {
        return Err(format!(
            "no clause matches the constructor {} of {} at the argument where the record pattern stands under a constructor's pattern",
            k.text, data.text
        ));
    }
    let mut seen: HashSet<QName> = HashSet::new();
    let mut todo: Vec<QName> = Vec::new();
    crate::emit::clauses_refs(clauses, &mut todo);
    while let Some(q) = todo.pop() {
        if &q == g {
            return Err("it calls itself, directly or through a function it mentions: the new functions and it would call each other, which antt has no form for".into());
        }
        if !seen.insert(q.clone()) {
            continue;
        }
        if let Some(Defn::Function(cs)) = lib.entries.get(&q).map(|e| &e.defn) {
            crate::emit::clauses_refs(cs, &mut todo);
        }
    }
    let mut binders: Vec<(Arg<Rc<Term>>, String)> = Vec::new();
    let mut t: Rc<Term> = e.ty.clone();
    while let Term::Pi(a, x, b) = &*t {
        binders.push((a.clone(), x.clone()));
        let b = b.clone();
        t = b;
    }
    let result = t;
    if binders.len() < width {
        return Err("its type has fewer binders than its clauses have patterns".into());
    }
    if binders
        .iter()
        .skip(i + 1)
        .any(|(a, _)| has_pattern_lambda(&a.value))
        || has_pattern_lambda(&result)
    {
        return Err("its type has a pattern-matching λ after the matched argument, which this pass does not rewrite".into());
    }
    // the argument's type: the data type applied to its parameters (a one-clause name for it is
    // read through, as for a record)
    let mut at_i: Rc<Term> = binders[i].0.value.clone();
    for _ in 0..4 {
        let Term::Def(r, rargs) = &*at_i else { break };
        if *r == data {
            break;
        }
        let Some(unfolded) = crate::lifted::unfold_name(lib, r, rargs) else {
            break;
        };
        at_i = Rc::new(unfolded);
    }
    let dargs = match &*at_i {
        Term::Def(r, dargs) if *r == data && dargs.len() == pars => dargs.clone(),
        _ => {
            return Err(format!(
                "its type at the matched argument is not the data type {} applied to its parameters, nor a one-clause name for that",
                data.text
            ));
        }
    };
    let sigma: Vec<Rc<Term>> = dargs.iter().rev().map(|a| a.value.clone()).collect();
    let mut parts = Vec::new();
    let mut made: Vec<(QName, Entry)> = Vec::new();
    let mut forward = Vec::new();
    let at = lib.order.iter().position(|q| q == g);
    for k in &cons {
        let Some(ke) = lib.entries.get(k) else {
            return Err(format!(
                "the dump has no type for the constructor {}",
                k.text
            ));
        };
        let mut kbinders: Vec<(Arg<Rc<Term>>, String)> = Vec::new();
        let mut kt: &Term = &ke.ty;
        while let Term::Pi(a, x, b) = kt {
            kbinders.push((a.clone(), x.clone()));
            kt = b;
        }
        if !matches!(kt, Term::Def(d, _) if *d == data) || kbinders.len() < pars {
            return Err(format!(
                "the type of the constructor {} does not end in {}, as a path constructor's does not, and agda2antt does this only for ordinary constructors",
                k.text, data.text
            ));
        }
        let n = kbinders.len() - pars;
        let fields: Vec<(Arg<Rc<Term>>, String)> = (0..n)
            .map(|j| {
                let (a, x) = &kbinders[pars + j];
                (
                    Arg {
                        info: a.info,
                        value: Rc::new(crate::syntax::db::subst(&a.value, j, &sigma)),
                    },
                    if x == "_" {
                        format!("w{}", j + 1)
                    } else {
                        x.clone()
                    },
                )
            })
            .collect();
        let infos: Vec<ArgInfo> = fields.iter().map(|(a, _)| a.info).collect();
        let mut new_binders: Vec<(Arg<Rc<Term>>, String)> = binders[..i].to_vec();
        new_binders.extend(fields);
        for (p, (a, x)) in binders.iter().enumerate().skip(i + 1) {
            new_binders.push((
                Arg {
                    info: a.info,
                    value: Rc::new(taken_apart(&a.value, p - i - 1, n, k, pars, &infos)),
                },
                x.clone(),
            ));
        }
        let new_result = taken_apart(&result, binders.len() - i - 1, n, k, pars, &infos);
        let new_ty = new_binders
            .iter()
            .cloned()
            .rev()
            .fold(Rc::new(new_result), |cod, (a, x)| {
                Rc::new(Term::Pi(a, x, cod))
            });
        let mut new_clauses = Vec::new();
        for c in clauses {
            let Pattern::Con(k2, ps) = &c.pats[i].value else {
                continue;
            };
            if k2 != k {
                continue;
            }
            // (a constructor's pattern has patterns for its fields, none for the type's parameters)
            if ps.len() != n {
                return Err(format!(
                    "a pattern of the constructor {} does not have one pattern for each of its arguments",
                    k.text
                ));
            }
            let mut pats = c.pats[..i].to_vec();
            pats.extend(ps.iter().cloned());
            pats.extend(c.pats[i + 1..].iter().cloned());
            new_clauses.push(Clause {
                tel: c.tel.clone(),
                pats,
                body: c.body.clone(),
            });
        }
        *fresh += 1;
        let last = k.text.rsplit('.').next().unwrap_or(&k.text).to_string();
        let h = QName {
            text: format!("{}-{}", g.text, last).into(),
            idx: (1 << 62) + *fresh,
            module_hash: g.module_hash,
        };
        // g's clause for this constructor: the new function's binders up to g's width, bound by
        // plain variables, the constructor's fields inside its pattern
        let total = width - 1 + n;
        let var = |j: usize| Term::Var(total - 1 - j, Vec::new());
        let mut pats: Vec<Arg<Pattern>> = Vec::new();
        let mut call: Args = Vec::new();
        for (j, (dom, _)) in new_binders[..total].iter().enumerate() {
            call.push(Arg {
                info: dom.info,
                value: Rc::new(var(j)),
            });
            if j < i || j >= i + n {
                pats.push(Arg {
                    info: dom.info,
                    value: Pattern::Var(total - 1 - j),
                });
            }
        }
        pats.insert(
            i,
            Arg {
                info: binders[i].0.info,
                value: Pattern::Con(
                    k.clone(),
                    (0..n)
                        .map(|j| Arg {
                            info: infos[j],
                            value: Pattern::Var(total - 1 - (i + j)),
                        })
                        .collect(),
                ),
            },
        );
        forward.push(Clause {
            tel: new_binders[..total]
                .iter()
                .enumerate()
                .map(|(j, (dom, x))| Binder {
                    name: if x == "_" {
                        format!("x{}", j + 1)
                    } else {
                        x.clone()
                    },
                    ty: dom.value.clone(),
                })
                .collect(),
            pats,
            body: Some(Rc::new(Term::Def(h.clone(), call))),
        });
        let mut copy = e.clone();
        copy.name = h.clone();
        copy.ty = new_ty;
        copy.defn = Defn::Function(new_clauses);
        made.push((h.clone(), copy));
        parts.push(h);
    }
    for (h, copy) in made {
        w.write(h, copy);
    }
    w.order_changes();
    match at {
        Some(at) => {
            for (off, h) in parts.iter().enumerate() {
                w.lib.order.insert(at + off, h.clone());
            }
        }
        None => w.lib.order.extend(parts.iter().cloned()),
    }
    if let Some(mut ge) = w.lib.entries.get(g).cloned() {
        ge.defn = Defn::Function(forward);
        w.write(g.clone(), ge);
    }
    Ok(parts)
}

/// Makes the copy of a function whose argument list must stay: a new entry with g's type and
/// clauses, placed before g, while g is left one clause, 'g args = copy args'. Err: why not.
fn copy_of(
    w: &mut Work<'_>,
    g: &QName,
    recs: &HashMap<QName, Rec>,
    fresh: &mut u64,
) -> Result<QName, String> {
    let lib: &Library = w.lib;
    let e = lib.entries.get(g).ok_or("it has no entry")?.clone();
    let Defn::Function(clauses) = &e.defn else {
        return Err("it is no function".into());
    };
    let width = clauses.iter().map(|c| c.pats.len()).min().unwrap_or(0);
    if clauses.iter().any(|c| c.pats.len() != width) {
        return Err("its clauses bind different numbers of arguments".into());
    }
    // the argument in question: the first that some clause matches inside a record's pattern;
    // every clause must have that record's pattern there
    let at = (0..width).find(|i| clauses.iter().any(|c| needs_split(&c.pats[*i].value, recs)));
    let Some(i) = at else {
        return Err("no argument of its own is matched inside a record's pattern".into());
    };
    let con = clauses.iter().find_map(|c| match &c.pats[i].value {
        p @ Pattern::Con(k, _) if needs_split(p, recs) => Some(k.clone()),
        _ => None,
    });
    if !clauses
        .iter()
        .all(|c| matches!(&c.pats[i].value, Pattern::Con(k, _) if Some(k) == con.as_ref()))
    {
        return Err("some clause has something else than the record's constructor pattern at the matched argument, so a copy would not hold the whole function".into());
    }
    // g must not call itself, directly or through a function its clauses mention (a where-helper
    // that calls g): g and the copy would then call each other
    let mut seen: HashSet<QName> = HashSet::new();
    let mut todo: Vec<QName> = Vec::new();
    crate::emit::clauses_refs(clauses, &mut todo);
    while let Some(q) = todo.pop() {
        if &q == g {
            return Err("it calls itself, directly or through a function it mentions: the new function and it would call each other, which antt has no form for".into());
        }
        if !seen.insert(q.clone()) {
            continue;
        }
        if let Some(Defn::Function(cs)) = lib.entries.get(&q).map(|e| &e.defn) {
            crate::emit::clauses_refs(cs, &mut todo);
        }
    }
    let mut binders: Vec<(Arg<Rc<Term>>, String)> = Vec::new();
    let mut t: &Term = &e.ty;
    while let Term::Pi(a, x, b) = t {
        binders.push((a.clone(), x.clone()));
        t = b;
    }
    if binders.len() < width {
        return Err("its type has fewer binders than its clauses have patterns".into());
    }
    // a name that its index keeps apart from Agda's: g's own with '-split', in g's module, with an index above
    // every index of a dump (and below u64::MAX, which emit/decl.rs reads as a mark of its own)
    *fresh += 1;
    let h = QName {
        text: format!("{}-split", g.text).into(),
        idx: (1 << 62) + *fresh,
        module_hash: g.module_hash,
    };
    // (a user's own definition spelled like that is another QName: src/names.rs gives the later
    // of two equal spellings in a module a subscript, and the copy's index sorts it last)
    let forward = Clause {
        tel: binders[..width]
            .iter()
            .enumerate()
            .map(|(j, (dom, x))| Binder {
                name: if x == "_" {
                    format!("x{}", j + 1)
                } else {
                    x.clone()
                },
                ty: dom.value.clone(),
            })
            .collect(),
        pats: binders[..width]
            .iter()
            .enumerate()
            .map(|(j, (dom, _))| Arg {
                info: dom.info,
                value: Pattern::Var(width - 1 - j),
            })
            .collect(),
        body: Some(Rc::new(Term::Def(
            h.clone(),
            binders[..width]
                .iter()
                .enumerate()
                .map(|(j, (dom, _))| Arg {
                    info: dom.info,
                    value: Rc::new(Term::Var(width - 1 - j, Vec::new())),
                })
                .collect(),
        ))),
    };
    let mut copy = e.clone();
    copy.name = h.clone();
    w.write(h.clone(), copy);
    w.order_changes();
    if let Some(at) = w.lib.order.iter().position(|q| q == g) {
        w.lib.order.insert(at, h.clone());
    } else {
        w.lib.order.push(h.clone());
    }
    if let Some(mut ge) = w.lib.entries.get(g).cloned() {
        ge.defn = Defn::Function(vec![forward]);
        w.write(g.clone(), ge);
    }
    Ok(h)
}

/// Whether a function is a where-helper private to one clause (private_helper).
enum Private {
    /// yes: lifted over that many of the clause's variables, its leading arguments
    Yes(usize),
    /// it has a lifted helper's shape, but some use of it comes from outside that clause's where
    /// block: the reason
    No(String),
    /// it does not have the shape: an ordinary function, which another file may call
    NotAHelper,
}

/// Is g a where-helper that Agda lifted over one clause of a function f, used only inside that
/// clause's where block? Then the dumps at hand hold every use of it, as they do of a
/// with-function, and its argument list is the converter's to change. Yes(n) needs all of: g is
/// named in an anonymous module under f's module (or, a helper of a helper, in the one f is in);
/// g has crate::lifted::prefix_shape against a clause of f that binds n > 0 variables; every
/// mention of g is a call that passes those variables first, from that clause, from g itself,
/// or from another function of that shape against the same clause. A definition of an anonymous
/// 'module _ (…) where' section that is used so passes too: nothing in a dump tells the two apart.
fn private_helper(lib: &Library, users: &Users, g: &QName) -> Private {
    use crate::lifted::{
        clauses_of, is_prefix_call, module_path, placed_in_where_of as placed, prefix_shape,
    };
    let gm = module_path(g);
    if !gm.ends_with("._") && !gm.contains("._.") {
        return Private::NotAHelper;
    }
    // the entries that mention g, g itself aside
    let users: Vec<QName> = users
        .in_order(lib, g)
        .into_iter()
        .filter(|q| q != g)
        .collect();
    let users: Vec<&QName> = users.iter().collect();
    // every (f, clause, n) that g could be lifted over, the longest telescope first
    let mut owners: Vec<(&QName, usize, usize)> = Vec::new();
    for f in &lib.order {
        if f == g || !placed(g, f) {
            continue;
        }
        for (ci, cl) in clauses_of(lib, f).unwrap_or(&[]).iter().enumerate() {
            if !cl.tel.is_empty() && prefix_shape(lib, g, cl) {
                owners.push((f, ci, cl.tel.len()));
            }
        }
    }
    owners.sort_by_key(|(_, _, n)| std::cmp::Reverse(*n));
    // the refusal reported is the first one from a candidate parent that itself uses g, so that
    // the report names a function with a visible connection to g; when no user of g is a
    // candidate, it is the first refusal of all
    let mut first_refusal: Option<String> = None;
    let mut users_refusal: Option<String> = None;
    for (f, ci, n) in owners {
        let cl = &clauses_of(lib, f).expect("a function, above")[ci];
        // every mention: where, and is it a call on the clause's variables
        let mut bad: Option<String> = None;
        let mut refuse = |why: String| {
            bad.get_or_insert(why);
        };
        for q in users.iter().copied().chain(std::iter::once(g)) {
            let e = &lib.entries[q];
            let sibling = q != f && (q == g || (placed(q, f) && prefix_shape(lib, q, cl)));
            if q != f && !sibling {
                refuse(format!(
                    "{} uses it, which is neither the function it is a where-helper of (taken to be {}) nor a helper of the same clause",
                    q.text, f.text
                ));
                continue;
            }
            // in a type: a sibling's (or its own) past the clause's variables; never in f's
            visit_calls_depth(&e.ty, g, 0, &mut |args, d| {
                if q == f {
                    refuse(format!(
                        "{}'s own type mentions it, where no where-helper of its clauses is in scope",
                        q.text
                    ));
                } else if d < n || !is_prefix_call(args, n, d) {
                    refuse(format!(
                        "{}'s type uses it otherwise than applied to the clause's variables",
                        q.text
                    ));
                }
            });
            for (cj, c) in clauses_of(lib, q).unwrap_or(&[]).iter().enumerate() {
                visit_calls_clause_depth(c, g, 0, &mut |args, d| {
                    if q == f && cj != ci {
                        refuse(format!("another clause of {} uses it", f.text));
                    } else if !is_prefix_call(args, n, d) {
                        refuse(format!(
                            "{} uses it otherwise than applied to the clause's variables",
                            q.text
                        ));
                    }
                });
            }
        }
        match bad {
            None => return Private::Yes(n),
            Some(why) => {
                if users.contains(&f) {
                    users_refusal.get_or_insert(why.clone());
                }
                first_refusal.get_or_insert(why);
            }
        }
    }
    match users_refusal.or(first_refusal) {
        Some(why) => Private::No(format!(
            "it looks like a where-helper that Agda lifted out of a clause, but {why}, so it may not be private to that clause. Fill the hole by hand or with an override file (README, 'The port tree')"
        )),
        None => Private::NotAHelper,
    }
}

/// The function as it stands after its records were taken apart, checked as a whole (the
/// per-record guard cannot see two records, a built-in pair beside them, nor a 'refl' that was
/// an argument all along). Every argument that some clause matches (a data constructor, a literal
/// or an absurd pattern, at the top or inside a record's or pair's pattern) must be matched at
/// the top only, by constructors whose own arguments are variables or dot patterns, and have a
/// type that matches_solvable accepts, read case by case at the clauses' own patterns (a variable
/// may be instantiated once over all such arguments, if it is bound before the argument and the
/// params do not mention it); and no clause may have more patterns than the type has binders.
/// Some: the reason to leave g alone.
fn whole_function_check(
    lib: &Library,
    g: &QName,
    recs: &HashMap<QName, Rec>,
    leading: usize,
) -> Option<String> {
    let e = lib.entries.get(g)?;
    let Defn::Function(clauses) = &e.defn else {
        return None;
    };
    let mut binders: Vec<Rc<Term>> = Vec::new();
    let mut t: &Term = &e.ty;
    while let Term::Pi(a, _, b) = t {
        binders.push(a.value.clone());
        t = b;
    }
    if clauses.iter().any(|c| c.pats.len() > binders.len()) {
        return Some(format!(
            "its type has fewer binders than its clauses have patterns. {ADVICE}"
        ));
    }
    // a record's or pair's pattern of variables matches nothing
    fn matched(p: &Pattern, recs: &HashMap<QName, Rec>) -> bool {
        match p {
            Pattern::Con(c, ps) if recs.contains_key(c) => {
                ps.iter().any(|a| matched(&a.value, recs))
            }
            other => matches!(
                other,
                Pattern::Con(..) | Pattern::Lit(_) | Pattern::Absurd(_)
            ),
        }
    }
    // the matching pattern is a data constructor applied to variables (or a literal, or absurd)
    fn flat(p: &Pattern, recs: &HashMap<QName, Rec>) -> bool {
        match p {
            Pattern::Con(c, ps) => {
                !recs.contains_key(c)
                    && ps
                        .iter()
                        .all(|a| matches!(a.value, Pattern::Var(_) | Pattern::Dot(_)))
            }
            Pattern::Lit(_) | Pattern::Absurd(_) | Pattern::Var(_) | Pattern::Dot(_) => true,
            Pattern::Proj(_) => false,
        }
    }
    // (Var(x) in binder p's type is binder p - 1 - x)
    let mut seen: Vec<usize> = Vec::new();
    for (p, ty) in binders.iter().enumerate() {
        let pats: Vec<&Pattern> = clauses
            .iter()
            .filter_map(|c| c.pats.get(p).map(|a| &a.value))
            .collect();
        if !pats.iter().any(|q| matched(q, recs)) {
            continue;
        }
        if !pats.iter().all(|q| flat(q, recs)) {
            return Some(format!(
                "once its records are taken apart, one of its arguments is still matched inside a record's or pair's pattern, or by a constructor whose own arguments are matched in turn: agda2antt has not looked at the indices of the types matched there. {ADVICE}"
            ));
        }
        // the matches at this argument, each clause read at its own earlier patterns
        let generic = head_unfolded(lib, ty);
        let params: Args = match &*generic {
            Term::Def(d, dargs) => match lib.entries.get(d).map(|e| &e.defn) {
                Some(Defn::Data { pars, .. }) => dargs[..(*pars).min(dargs.len())].to_vec(),
                _ => Vec::new(),
            },
            _ => Vec::new(),
        };
        let rows: Vec<Row<'_>> = clauses
            .iter()
            .filter_map(|c| {
                c.pats.get(p).map(|here| Row {
                    ctx: c.pats[..p].iter().map(|a| &a.value).collect(),
                    pat: &here.value,
                    later: c.pats[p + 1..].iter().map(|a| &a.value).collect(),
                })
            })
            .collect();
        let mut taken = Vec::new();
        let eligible = |x: usize| {
            (x < p && !params.iter().any(|a| a.value.mentions(x)) && !seen.contains(&(p - 1 - x)))
                .then(|| p - 1 - x)
        };
        // through a parameter: the function's OWN argument (not one of the clause variables a
        // where-helper is lifted over), which every parameter either does not mention or is, bare
        let eligible_param = |x: usize| {
            (x < p
                && p - 1 - x >= leading
                && params.iter().all(|a| only_as_itself(&a.value, x))
                && !seen.contains(&(p - 1 - x)))
            .then(|| p - 1 - x)
        };
        let solvable = matches_solvable(
            lib,
            ty,
            &binders[..p],
            &binders[p + 1..],
            &rows,
            &eligible,
            &eligible_param,
            &mut taken,
        );
        seen.extend(taken);
        match solvable {
            Ok(()) => {}
            Err(Unsolvable::Type) => {
                return Some(format!(
                    "one of the arguments that its clauses match by a constructor, a literal or an absurd pattern '()' has a type that is not a data type once a clause's patterns at the earlier arguments are put into it and names that compute are unfolded (it may be a function stuck on a variable, or a built-in type), so agda2antt cannot see its indices; or one of those earlier patterns has a record's pattern inside a constructor's, which agda2antt cannot put into the type. {ADVICE}"
                ));
            }
            Err(Unsolvable::Mixed) => {
                return Some(format!(
                    "once its records are taken apart, it has an argument at which one clause has a constructor's pattern and another clause, which the same arguments can reach, has a variable; or a clause matches an argument by a literal. antt takes clauses only as an exact case split: wherever it splits an argument, every clause that can still apply has a constructor there. agda2antt writes a clause with a variable out for each constructor only at an argument whose type is a data type without indices and where no clause has a dot or a literal. {ADVICE}"
                ));
            }
            Err(Unsolvable::Branches) => {
                return Some(format!(
                    "once its records are taken apart, following its clauses case by case, as Agda's coverage checker splits them, makes more than 64 cases (or agda2antt could not list the constructors of an argument at which one clause has a constructor and another a variable), and agda2antt, which judges each match once in each case, stops there. {ADVICE}"
                ));
            }
            Err(Unsolvable::Indices(d)) => {
                return Some(format!(
                    "once its records are taken apart, an argument is matched by a constructor or by an absurd pattern, and agda2antt cannot tell that antt will accept that match. It reads the argument's type with the patterns put into it that the earlier arguments have in the case where antt meets that match, which gives {} with its indices. It can tell where every index of {} is then a variable that occurs once (not in the type's parameters, nor as an index of another matched argument); or where the indices are then written with constructors, each constructor that a clause matches fits them, and every other constructor (every constructor, beside an absurd pattern) meets a different constructor in them before anything that agda2antt does not follow, such as a variable or a function call (README, 'Translation rules (as built)', has the exact conditions). {ADVICE}",
                    d.text, d.text
                ));
            }
        }
    }
    None
}

/// Does 't' mention variable x nowhere, or is it that bare variable?
fn only_as_itself(t: &Term, x: usize) -> bool {
    !t.mentions(x) || matches!(t, Term::Var(y, ys) if *y == x && ys.is_empty())
}

/// Has some clause of g such a record pattern (needs_split) among its patterns?
fn wants_split(lib: &Library, g: &QName, recs: &HashMap<QName, Rec>) -> bool {
    matches!(lib.entries.get(g).map(|e| &e.defn), Some(Defn::Function(cs))
        if cs.iter().any(|c| c.pats.iter().any(|p| needs_split(&p.value, recs))))
}

/// antt derives injectivity and disjointness (no_confusion) for the constructors of a data type
/// without indices and without path constructors (matches §7.7, §7.3); a record's constructor
/// is not one (its type's entry is a record, not a data type).
fn injective(lib: &Library, c: &QName) -> bool {
    let Some(Defn::DataCons { data, .. }) = lib.entries.get(c).map(|e| &e.defn) else {
        return false;
    };
    let Some(de) = lib.entries.get(data) else {
        return false;
    };
    let Defn::Data { pars, cons } = &de.defn else {
        return false;
    };
    let mut t: &Term = &de.ty;
    let mut n = 0;
    while let Term::Pi(_, _, b) = t {
        n += 1;
        t = b;
    }
    n == *pars
        && cons.iter().all(|k| {
            let Some(ke) = lib.entries.get(k) else {
                return false;
            };
            let mut t: &Term = &ke.ty;
            while let Term::Pi(_, _, b) = t {
                t = b;
            }
            matches!(t, Term::Def(h, _) if h == data)
        })
}

/// A constructor's own parameters stand among its arguments as hidden 'unknown's (Agda drops
/// them): equal by typing.
fn dropped_parameter(x: &Arg<Rc<Term>>, y: &Arg<Rc<Term>>) -> bool {
    x.info.visibility != Visibility::Visible
        && y.info.visibility != Visibility::Visible
        && (matches!(&*x.value, Term::Unknown) || matches!(&*y.value, Term::Unknown))
}

/// What one index equation of a constructor that no clause matches comes to under antt's
/// unification (matches §7). refute_step's 's' is the declared side, in the constructor's own
/// telescope (D's parameters, then its m fields); 't' is the actual side.
enum Step {
    /// two different constructors of one data type for which antt derives no_confusion: the case
    /// is impossible, and antt wants no clause for it
    Conflict,
    /// solved: a field of the constructor that has no value yet takes 't'; a variable that may be
    /// instantiated and occurs nowhere else in the indices takes 's'; or the same such constructor
    /// on both sides, its arguments solved in turn
    Pass,
    /// anything else is not followed here (antt solves some of it: a side that computes, a bare
    /// variable on the actual side, a cycle): where antt is stuck it leaves that equation AND
    /// EVERY LATER ONE as hypotheses of the case, so a clash after it is never found
    Stuck,
}

fn refute_step(
    lib: &Library,
    s: &Term,
    t: &Term,
    m: usize,
    used: &mut Vec<usize>,
    lone: &mut dyn FnMut(usize) -> bool,
) -> Step {
    if let Term::Var(v, vs) = s
        && vs.is_empty()
        && *v < m
    {
        let f = m - 1 - *v;
        // (a field at a second index leaves its value against 't', 'a = a' perhaps, which antt
        // never deletes)
        if used.contains(&f) {
            return Step::Stuck;
        }
        used.push(f);
        return Step::Pass;
    }
    // a variable that may be instantiated and occurs nowhere else in the indices takes the
    // declared term, whatever fields it holds (antt's solution step)
    if let Term::Var(x, xs) = t
        && xs.is_empty()
        && lone(*x)
    {
        return Step::Pass;
    }
    let (Term::Con(c1, a1), Term::Con(c2, a2)) = (s, t) else {
        return Step::Stuck;
    };
    if !injective(lib, c1) || !injective(lib, c2) {
        return Step::Stuck;
    }
    let data_of = |c: &QName| match lib.entries.get(c).map(|e| &e.defn) {
        Some(Defn::DataCons { data, .. }) => Some(data.clone()),
        _ => None,
    };
    if c1 != c2 {
        return if data_of(c1).is_some() && data_of(c1) == data_of(c2) {
            Step::Conflict
        } else {
            Step::Stuck
        };
    }
    if a1.len() != a2.len() {
        return Step::Stuck;
    }
    // injectivity: the arguments' equations come next, in order, before any later index
    for (x, y) in a1.iter().zip(a2.iter()) {
        if dropped_parameter(x, y) {
            continue;
        }
        match refute_step(lib, &x.value, &y.value, m, used, lone) {
            Step::Pass => {}
            other => return other,
        }
    }
    Step::Pass
}

/// Is the constructor k of 'D params indices' impossible at those indices for antt, which works
/// the index equations head first: does it come to a Conflict before anything is Stuck? antt then
/// wants no clause for k.
fn refuted(
    lib: &Library,
    d: &QName,
    pars: usize,
    dargs: &Args,
    k: &QName,
    eligible: &dyn Fn(usize) -> Option<usize>,
    taken: &mut Vec<usize>,
) -> bool {
    let Some(ke) = lib.entries.get(k) else {
        return false;
    };
    let mut t: &Term = &ke.ty;
    let mut n = 0;
    while let Term::Pi(_, _, b) = t {
        n += 1;
        t = b;
    }
    let Term::Def(d2, rargs) = t else {
        return false;
    };
    if d2 != d || rargs.len() != dargs.len() || n < pars {
        return false;
    }
    let mut used = Vec::new();
    // lone(x): x may be instantiated, is not yet, and occurs once in all the indices
    let indices = &dargs[pars.min(dargs.len())..];
    let mut solved: Vec<usize> = Vec::new();
    let mut lone = |x: usize| {
        let ok = !solved.contains(&x)
            && eligible(x).is_some()
            && indices
                .iter()
                .map(|ix| occurrences(&ix.value, x))
                .sum::<usize>()
                == 1;
        if ok {
            solved.push(x);
        }
        ok
    };
    let mut clash = false;
    for (s, t) in rargs[pars.min(rargs.len())..].iter().zip(indices.iter()) {
        match refute_step(lib, &s.value, &t.value, n - pars, &mut used, &mut lone) {
            Step::Conflict => {
                clash = true;
                break;
            }
            Step::Pass => {}
            Step::Stuck => return false,
        }
    }
    // (what the refutation instantiated is taken: an absurd pattern is discharged at the leaf,
    // after every other match of the clause, and one of those may not take the variable again)
    if clash {
        for x in solved {
            if let Some(key) = eligible(x)
                && !taken.contains(&key)
            {
                taken.push(key);
            }
        }
    }
    clash
}

/// 'f args' for a function by clauses: the body of the first clause that matches, at the matched
/// values, applied to the arguments left over. None where a constructor's pattern meets an
/// argument that is no constructor (whatever a later clause would do: antt's case tree may ask that
/// argument first), or the clause tried has a dot, a literal or an absurd pattern.
fn unfold_by_clauses(lib: &Library, f: &QName, args: &Args) -> Option<Term> {
    enum Match {
        Yes,
        No,
        Stuck,
    }
    fn one(p: &Pattern, t: &Rc<Term>, sigma: &mut [Option<Rc<Term>>]) -> Match {
        match p {
            Pattern::Var(i) => match sigma.get_mut(*i) {
                Some(slot) => {
                    *slot = Some(t.clone());
                    Match::Yes
                }
                None => Match::Stuck,
            },
            Pattern::Con(k, ps) => match &**t {
                // (a constructor TERM carries its type's parameters first, a pattern the fields)
                Term::Con(k2, ts) if k2 == k && ts.len() >= ps.len() => {
                    for (p, a) in ps.iter().zip(ts[ts.len() - ps.len()..].iter()) {
                        match one(&p.value, &a.value, sigma) {
                            Match::Yes => {}
                            other => return other,
                        }
                    }
                    Match::Yes
                }
                Term::Con(k2, _) if k2 != k => Match::No,
                _ => Match::Stuck,
            },
            _ => Match::Stuck,
        }
    }
    let Some(Defn::Function(clauses)) = lib.entries.get(f).map(|e| &e.defn) else {
        return None;
    };
    'clauses: for c in clauses {
        if c.pats.len() > args.len() {
            return None;
        }
        let mut sigma: Vec<Option<Rc<Term>>> = vec![None; c.tel.len()];
        for (p, a) in c.pats.iter().zip(args.iter()) {
            match one(&p.value, &a.value, &mut sigma) {
                Match::Yes => {}
                Match::No => continue 'clauses,
                Match::Stuck => return None,
            }
        }
        let sigma: Vec<Rc<Term>> = sigma.into_iter().collect::<Option<_>>()?;
        let body = c.body.as_ref()?;
        let out = crate::syntax::db::subst(body, 0, &sigma);
        return Some(crate::syntax::db::apply(&out, &args[c.pats.len()..]));
    }
    None
}

/// 't' with its head unfolded while it is a name that computes at these arguments: a one-clause
/// name (lifted::unfold_name) or a function by clauses (unfold_by_clauses); four steps at most.
fn head_unfolded(lib: &Library, t: &Rc<Term>) -> Rc<Term> {
    let mut t = t.clone();
    for _ in 0..4 {
        let Term::Def(f, args) = &*t else { break };
        if !matches!(lib.entries.get(f).map(|e| &e.defn), Some(Defn::Function(_))) {
            break;
        }
        let Some(next) =
            crate::lifted::unfold_name(lib, f, args).or_else(|| unfold_by_clauses(lib, f, args))
        else {
            break;
        };
        t = Rc::new(next);
    }
    t
}

/// Where a clause's own pattern is put in place of the argument it matches (open_form), the
/// pattern's variables become variables from RIGID on: above every binder of the function's type,
/// and dropped from 'taken', so the caller never sees one. antt binds them where it splits that
/// argument, so one may be instantiated once like a variable of the type (matches_solvable).
const RIGID: usize = 1 << 40;
/// What may not be instantiated becomes a variable from FORCED on: an absurd pattern inside such a
/// pattern, a dot that another match of the clause may have solved, and a variable of a form made
/// before an argument of an indexed or computed type was split.
const FORCED: usize = 1 << 41;

/// A pattern as the term it matches, for reading a type at a clause's own patterns: a data
/// constructor applied (its type's parameters first, hidden and unknown), a literal, a fresh RIGID
/// variable for a variable (FORCED if 'vars_forced') or a dot (FORCED if 'dots_forced'), a FORCED
/// one for an absurd pattern. None for a record's constructor or a projection.
fn open_form(
    lib: &Library,
    p: &Pattern,
    next: &mut usize,
    dots_forced: bool,
    vars_forced: bool,
) -> Option<Term> {
    match p {
        Pattern::Lit(l) => Some(Term::Lit(l.clone())),
        // (a form made before an argument of an indexed or computed type was split: that match may
        // have solved any of its variables)
        Pattern::Var(_) if vars_forced => {
            *next += 1;
            Some(Term::Var(FORCED + *next, Vec::new()))
        }
        Pattern::Var(_) => {
            *next += 1;
            Some(Term::Var(RIGID + *next, Vec::new()))
        }
        // (a dot is printed as a blank: for antt a variable, which the match that determines it
        // solves: instantiable here, unless the clause matches at another indexed or computed type,
        // which may have solved it already: 'dots_forced')
        Pattern::Dot(_) if !dots_forced => {
            *next += 1;
            Some(Term::Var(RIGID + *next, Vec::new()))
        }
        Pattern::Dot(_) | Pattern::Absurd(_) => {
            *next += 1;
            Some(Term::Var(FORCED + *next, Vec::new()))
        }
        Pattern::Con(k, ps) => {
            let Some(Defn::DataCons { data, .. }) = lib.entries.get(k).map(|e| &e.defn) else {
                return None;
            };
            let Some(Defn::Data { pars, .. }) = lib.entries.get(data).map(|e| &e.defn) else {
                return None;
            };
            let mut args: Args = (0..*pars)
                .map(|_| Arg {
                    info: hidden_info(),
                    value: Rc::new(Term::Unknown),
                })
                .collect();
            for a in ps {
                args.push(Arg {
                    info: a.info,
                    value: Rc::new(open_form(lib, &a.value, next, dots_forced, vars_forced)?),
                });
            }
            Some(Term::Con(k.clone(), args))
        }
        Pattern::Proj(_) => None,
    }
}

/// May one argument meet both patterns: a variable, a dot or an absurd pattern on either side, or
/// the same constructor (or literal) with arguments that may?
fn compatible(p: &Pattern, q: &Pattern) -> bool {
    match (p, q) {
        (Pattern::Con(c, ps), Pattern::Con(d, qs)) => {
            c == d
                && ps.len() == qs.len()
                && ps
                    .iter()
                    .zip(qs.iter())
                    .all(|(a, b)| compatible(&a.value, &b.value))
        }
        (Pattern::Lit(a), Pattern::Lit(b)) => a == b,
        (Pattern::Con(..), Pattern::Lit(_)) | (Pattern::Lit(_), Pattern::Con(..)) => false,
        _ => true,
    }
}

/// How often does de Bruijn variable k occur free in t? (Term::mentions says whether; a pattern
/// lambda counts as one occurrence if it mentions it at all.)
fn occurrences(t: &Term, k: usize) -> usize {
    let args = |xs: &Args| -> usize { xs.iter().map(|a| occurrences(&a.value, k)).sum() };
    match t {
        Term::Var(x, xs) => usize::from(*x == k) + args(xs),
        Term::Con(_, xs) | Term::Def(_, xs) | Term::Meta(_, xs) => args(xs),
        Term::Lam(_, _, b) => occurrences(b, k + 1),
        Term::Pi(a, _, b) => occurrences(&a.value, k) + occurrences(b, k + 1),
        Term::Sort(Sort::Set(l) | Sort::Prop(l)) => occurrences(l, k),
        Term::PatLam(..) => usize::from(t.mentions(k)),
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => 0,
    }
}

fn record_constructor(lib: &Library, k: &QName) -> bool {
    matches!(lib.entries.get(k).map(|e| &e.defn), Some(Defn::DataCons { data, .. })
        if matches!(lib.entries.get(data).map(|e| &e.defn), Some(Defn::Record { .. })))
}

/// Is 't' a data type without indices applied to its parameters? (At an indexed or computed type
/// emit/cover.rs writes no first-match clauses out.)
fn plain_data(lib: &Library, t: &Term) -> bool {
    let Term::Def(d, _) = t else { return false };
    let Some(e) = lib.entries.get(d) else {
        return false;
    };
    let Defn::Data { pars, .. } = &e.defn else {
        return false;
    };
    let mut t: &Term = &e.ty;
    let mut n = 0;
    while let Term::Pi(_, _, b) = t {
        n += 1;
        t = b;
    }
    n == *pars
}

/// One clause's match at the component or argument in question: its patterns at the binders
/// before it (binder 0 first), its pattern there, and its patterns after it. Rows stand in the
/// clauses' order.
struct Row<'a> {
    ctx: Vec<&'a Pattern>,
    pat: &'a Pattern,
    /// its patterns at the arguments AFTER the place (in the function as taken apart): the case
    /// tree may split one of them before the place, which tells clauses apart
    later: Vec<&'a Pattern>,
}

/// Why matches_solvable said no.
enum Unsolvable {
    /// at some clause's own patterns the type is no data type (or cannot be read there)
    Type,
    /// the cases could not be listed: more than 64, or an argument's constructors are not known
    Branches,
    /// clauses in play together have a constructor's pattern at an argument in one and a variable
    /// in another, where the emitter cannot write them out: antt would get no exact case split
    Mixed,
    /// the data type whose index equations agda2antt cannot tell that antt will solve
    Indices(QName),
}

/// The guard for the matches that the clauses make at one component or argument (the PLACE) of
/// written type 'ty', in the context of the binders before it, whose types are 'ctx_types'
/// ('later_types': those of the arguments after it, of which only the head is read).
///
/// antt takes clauses only as an exact case tree. emit/cover.rs writes Agda's first-match clauses
/// out as Agda's coverage checker splits them: in a case it splits the leftmost argument where the
/// FIRST clause in play has a constructor, and writes each clause with a variable there out for
/// every constructor; only at a plain data type and where no clause in play has a dot or a literal,
/// and all or nothing: else every clause reaches antt as it is. So a first pass finds out whether
/// the emitter gets through; the second walks the cases in the emitter's order if it does, else in
/// antt's own (the leftmost argument where EVERY clause in play has a constructor; none, while the
/// first clause has constructors left, is Mixed). Where a case comes to the place, the type is read
/// with the case's forms in place of the earlier binders (open_form, with_closed), its head
/// unfolded, and indices_solvable is asked about the constructor patterns of the clauses in play;
/// where a clause takes a case with an absurd pattern at the place, about that pattern alone.
fn matches_solvable(
    lib: &Library,
    ty: &Rc<Term>,
    ctx_types: &[Rc<Term>],
    later_types: &[Rc<Term>],
    rows: &[Row<'_>],
    eligible: &dyn Fn(usize) -> Option<usize>,
    eligible_param: &dyn Fn(usize) -> Option<usize>,
    taken: &mut Vec<usize>,
) -> Result<(), Unsolvable> {
    let n = ctx_types.len();
    if rows.iter().any(|r| r.ctx.len() != n) {
        return Err(Unsolvable::Branches);
    }
    let width = rows.iter().map(|r| r.later.len()).min().unwrap_or(0);
    // a row's pattern at a column: the earlier arguments, then the place, then the later ones
    let at = |r: &Row<'_>, c: usize| -> Pattern {
        if c < n {
            r.ctx[c].clone()
        } else if c == n {
            r.pat.clone()
        } else {
            r.later[c - n - 1].clone()
        }
    };
    // the constructors of a column's data type, each as a pattern over variables
    let constructors_at = |c: usize| -> Option<Vec<Pattern>> {
        let t = if c < n {
            ctx_types.get(c)?
        } else {
            later_types.get(c - n - 1)?
        };
        let t = head_unfolded(lib, t);
        let Term::Def(d, _) = &*t else { return None };
        let Some(Defn::Data { pars, cons }) = lib.entries.get(d).map(|e| &e.defn) else {
            return None;
        };
        cons.iter()
            .map(|k| {
                let mut t: &Term = &lib.entries.get(k)?.ty;
                let mut fields = Vec::new();
                let mut i = 0;
                while let Term::Pi(a, _, b) = t {
                    if i >= *pars {
                        fields.push(Arg {
                            info: a.info,
                            value: Pattern::Var(0),
                        });
                    }
                    i += 1;
                    t = b;
                }
                Some(Pattern::Con(k.clone(), fields))
            })
            .collect()
    };
    // does the clause match, at an argument other than the place, a constructor of a type that is
    // no plain data type (indexed, or computed)? That match may have solved a dot of the clause
    let dots_forced = |r: &Row<'_>| {
        let forcing = |p: &Pattern, t: Option<&Rc<Term>>| {
            matches!(p, Pattern::Con(k, _) if !record_constructor(lib, k))
                && !t.is_some_and(|t| plain_data(lib, &head_unfolded(lib, t)))
        };
        r.ctx
            .iter()
            .enumerate()
            .any(|(c, p)| forcing(p, ctx_types.get(c)))
            || r.later
                .iter()
                .enumerate()
                .any(|(c, p)| forcing(p, later_types.get(c)))
    };
    // the place's type in a case: 'forms' are the patterns the case gave the earlier arguments
    // (None: not split), read off the clause that stands first there; 'frozen': an argument of an
    // indexed or computed type was split since the form was made, and may have solved its variables
    let read = |forms: &[Option<Pattern>],
                frozen: &[bool],
                first: &Row<'_>|
     -> Result<(QName, usize, Args), Unsolvable> {
        {
            let forced = dots_forced(first);
            let mut next = 0;
            let mut refine: Vec<Option<Term>> = Vec::new();
            for (c, p) in forms.iter().enumerate() {
                refine.push(match p {
                    None => None,
                    // (a record's own pattern refines nothing that antt sees: antt has no such
                    // pattern, the argument stays a variable and the type keeps its projections)
                    Some(Pattern::Con(k, _)) if record_constructor(lib, k) => None,
                    Some(p) => match open_form(lib, p, &mut next, forced || frozen[c], frozen[c]) {
                        Some(t) => Some(t),
                        None if !ty.mentions(n - 1 - c) => None,
                        None => return Err(Unsolvable::Type),
                    },
                });
            }
            let here = head_unfolded(lib, &Rc::new(with_closed(ty, 0, &refine)));
            let Term::Def(d, dargs) = &*here else {
                return Err(Unsolvable::Type);
            };
            let Some(Defn::Data { pars, .. }) = lib.entries.get(d).map(|e| &e.defn) else {
                return Err(Unsolvable::Type);
            };
            Ok((d.clone(), *pars, dargs.clone()))
        }
    };
    // ask indices_solvable about 'pats' at the place in a case ('touched': the earlier binders
    // that the type of an indexed or computed argument split on the way mentions: solved, maybe)
    let mut ask = |forms: &[Option<Pattern>],
                   frozen: &[bool],
                   touched: &[usize],
                   first: &Row<'_>,
                   pats: &[&Pattern],
                   fixed: bool|
     -> Result<(), Unsolvable> {
        {
            let (d, pars, dargs) = read(forms, frozen, first)?;
            let untouched = |x: usize| !(x < n && touched.contains(&(n - 1 - x)));
            // (a variable of an earlier pattern is the function's own, bound where antt split that
            // argument: it may be instantiated once, as a variable of the type may, unless the
            // type's parameters mention it; it is no key of the caller's)
            let params = &dargs[..pars.min(dargs.len())];
            // ('fixed': no clause of the function has a constructor's pattern, so antt compiles no
            // clauses: 'elim x [ ]' is then an elim EXPRESSION, in which the function's own
            // variables cannot be instantiated, matches §12.2)
            let eligible = |x: usize| {
                if fixed {
                    None
                } else if x < RIGID {
                    if untouched(x) { eligible(x) } else { None }
                } else {
                    (x < FORCED && !params.iter().any(|a| a.value.mentions(x))).then_some(x)
                }
            };
            let eligible_param = |x: usize| {
                if !fixed && x < RIGID && untouched(x) {
                    eligible_param(x)
                } else {
                    None
                }
            };
            let solvable = indices_solvable(
                lib,
                &d,
                pars,
                &dargs,
                pats,
                &eligible,
                &eligible_param,
                taken,
            );
            taken.retain(|k| *k < RIGID);
            if solvable {
                Ok(())
            } else {
                Err(Unsolvable::Indices(d))
            }
        }
    };
    let is_con = |p: &Pattern| matches!(p, Pattern::Con(k, _) if !record_constructor(lib, k));
    let generic_plain = plain_data(lib, &head_unfolded(lib, ty));
    // can emit/cover.rs write a variable beside a constructor out at column c, among 'play'?
    let written_out = |c: usize, play: &[usize]| {
        !play
            .iter()
            .any(|i| matches!(at(&rows[*i], c), Pattern::Dot(_) | Pattern::Lit(_)))
            && if c == n {
                generic_plain
            } else {
                let t = if c < n {
                    ctx_types.get(c)
                } else {
                    later_types.get(c - n - 1)
                };
                t.is_some_and(|t| plain_data(lib, &head_unfolded(lib, t)))
            }
    };
    // The walk, twice (the doc comment says why): 'dry' only finds out whether the emitter gets
    // through every case; the second pass asks, in the emitter's order if it does, else ('raw') in
    // antt's own.
    let mut raw = false;
    for dry in [true, false] {
        type Case = (Vec<usize>, Vec<Option<Pattern>>, Vec<bool>, Vec<usize>);
        let mut todo: Vec<Case> = vec![(
            (0..rows.len()).collect(),
            vec![None; n + 1 + width],
            vec![false; n],
            Vec::new(),
        )];
        let mut cases = 0;
        while let Some((play, split, frozen, touched)) = todo.pop() {
            let Some(&f) = play.first() else { continue };
            let first = &rows[f];
            // (a literal wants a split too, which neither the emitter nor this walk can make)
            let wanted: Vec<usize> = (0..n + 1 + width)
                .filter(|c| {
                    split[*c].is_none()
                        && (is_con(&at(first, *c)) || matches!(at(first, *c), Pattern::Lit(_)))
                })
                .collect();
            let exact = |c: usize| play.iter().all(|i| is_con(&at(&rows[*i], c)));
            let col = if raw {
                let col = wanted.iter().copied().find(|c| exact(*c));
                if col.is_none() && !wanted.is_empty() {
                    return Err(Unsolvable::Mixed);
                }
                col
            } else {
                let col = wanted.first().copied();
                if let Some(c) = col
                    && (!is_con(&at(first, c)) || (!exact(c) && !written_out(c, &play)))
                {
                    // the emitter gives up: every clause reaches antt as it is
                    raw = true;
                    break;
                }
                col
            };
            let forms: Vec<Option<Pattern>> = split[..n].to_vec();
            // (the cases in which the place is met, or a clause takes what is left: 64 at most)
            if col.is_none() || col == Some(n) {
                cases += 1;
                if cases > 64 {
                    return Err(Unsolvable::Branches);
                }
            }
            match col {
                // the first clause has no constructor left at any argument: it takes the whole case
                None => {
                    if !dry && matches!(first.pat, Pattern::Absurd(_)) {
                        // (has the function, as taken apart, a constructor's pattern anywhere?
                        // If not, antt gets one clause of variables with an elim expression)
                        let by_clauses = rows.iter().any(|r| {
                            r.ctx.iter().chain(r.later.iter()).any(|p| is_con(p)) || is_con(r.pat)
                        });
                        ask(&forms, &frozen, &touched, first, &[first.pat], !by_clauses)?;
                    }
                }
                // the place: the match this guard is about, among the clauses in play here (one
                // with an absurd pattern can be in play only where the emitter writes it out, at a
                // plain data type: no indices, so nothing to ask of it)
                Some(c) if c == n => {
                    if !dry {
                        let cons: Vec<&Pattern> = play
                            .iter()
                            .map(|i| rows[*i].pat)
                            .filter(|p| matches!(p, Pattern::Con(..)))
                            .collect();
                        ask(&forms, &frozen, &touched, first, &cons, false)?;
                    }
                }
                // another argument: the clauses in play are parted by its constructors (a clause
                // with a variable there, written out by the emitter, goes with each)
                Some(c) => {
                    let mut ks: Vec<Pattern> = Vec::new();
                    if exact(c) {
                        for i in &play {
                            if let Pattern::Con(k, ps) = at(&rows[*i], c)
                                && !ks
                                    .iter()
                                    .any(|q| matches!(q, Pattern::Con(k2, _) if *k2 == k))
                            {
                                ks.push(Pattern::Con(
                                    k,
                                    ps.iter()
                                        .map(|a| Arg {
                                            info: a.info,
                                            value: Pattern::Var(0),
                                        })
                                        .collect(),
                                ));
                            }
                        }
                    } else {
                        match constructors_at(c) {
                            Some(all) => ks = all,
                            None => return Err(Unsolvable::Branches),
                        }
                    }
                    for k in ks.iter().rev() {
                        let play: Vec<usize> = play
                            .iter()
                            .copied()
                            .filter(|i| compatible(&at(&rows[*i], c), k))
                            .collect();
                        let Some(&g) = play.first() else { continue };
                        // (the form of that argument in this case: the first clause's own
                        // pattern where it has the constructor, with its own sub-patterns; else k
                        // over variables)
                        let form = match at(&rows[g], c) {
                            p @ Pattern::Con(..) => p,
                            _ => k.clone(),
                        };
                        let mut split = split.clone();
                        split[c] = Some(form);
                        // (splitting an argument of an indexed or computed type may solve the
                        // variables of the forms, made so far or later, at the binders that its
                        // indices mention, and those binders themselves)
                        let (mut frozen, mut touched) = (frozen.clone(), touched.clone());
                        if c < n && touched.contains(&c) {
                            frozen[c] = true;
                        }
                        let t = if c < n {
                            ctx_types.get(c)
                        } else {
                            later_types.get(c - n - 1)
                        };
                        if !t.is_some_and(|t| plain_data(lib, &head_unfolded(lib, t))) {
                            // (of a data type only the INDICES count: a match cannot solve what
                            // stands among its type's parameters)
                            let mentioned = |t: &Rc<Term>, x: usize| {
                                let u = head_unfolded(lib, t);
                                match &*u {
                                    Term::Def(d, args) => match lib.entries.get(d).map(|e| &e.defn)
                                    {
                                        Some(Defn::Data { pars, .. }) => args
                                            [(*pars).min(args.len())..]
                                            .iter()
                                            .any(|a| a.value.mentions(x)),
                                        _ => u.mentions(x),
                                    },
                                    _ => u.mentions(x),
                                }
                            };
                            // (a form is frozen if that argument's indices mention its binder)
                            for (q, f) in frozen.iter_mut().enumerate() {
                                let hit = match t {
                                    Some(t) if c < n => q < c && mentioned(t, c - 1 - q),
                                    _ => true,
                                };
                                *f = *f || (split[q].is_some() && q != c && hit);
                            }
                            // (an earlier argument's type stands under the binders before it; a
                            // later one's is given as it was before the record was taken apart,
                            // so its mentions cannot be read here: every earlier binder counts)
                            for p in 0..n {
                                let hit = match t {
                                    Some(t) if c < n => p < c && mentioned(t, c - 1 - p),
                                    _ => true,
                                };
                                if hit && !touched.contains(&p) {
                                    touched.push(p);
                                }
                            }
                        }
                        todo.push((play, split, frozen, touched));
                    }
                }
            }
        }
    }
    Ok(())
}

/// 't', which stands under 'depth' local binders inside a context of ctx.len() binders, with each
/// context binder that has a form in 'ctx' replaced by it (ctx[p] is binder p, the first first;
/// the binders stay, so no index moves; a form's own RIGID variables are no binders).
fn with_closed(t: &Term, depth: usize, ctx: &[Option<Term>]) -> Term {
    let go = |t: &Term| with_closed(t, depth, ctx);
    let under = |t: &Term| with_closed(t, depth + 1, ctx);
    let args = |xs: &Args| -> Args {
        xs.iter()
            .map(|a| Arg {
                info: a.info,
                value: Rc::new(go(&a.value)),
            })
            .collect()
    };
    match t {
        Term::Var(x, xs) => {
            let closed = x
                .checked_sub(depth)
                .and_then(|k| ctx.len().checked_sub(1 + k))
                .and_then(|p| ctx[p].as_ref());
            match closed {
                Some(c) => crate::syntax::db::apply(c, &args(xs)),
                None => Term::Var(*x, args(xs)),
            }
        }
        Term::Con(c, xs) => Term::Con(c.clone(), args(xs)),
        Term::Def(f, xs) => Term::Def(f.clone(), args(xs)),
        Term::Meta(m, xs) => Term::Meta(m.clone(), args(xs)),
        Term::Lam(v, x, b) => Term::Lam(*v, x.clone(), Rc::new(under(b))),
        Term::Pi(a, x, b) => Term::Pi(
            Arg {
                info: a.info,
                value: Rc::new(go(&a.value)),
            },
            x.clone(),
            Rc::new(under(b)),
        ),
        Term::Sort(Sort::Set(l)) => Term::Sort(Sort::Set(Rc::new(go(l)))),
        Term::Sort(Sort::Prop(l)) => Term::Sort(Sort::Prop(Rc::new(go(l)))),
        Term::PatLam(..) | Term::Sort(_) | Term::Lit(_) | Term::Unknown => t.clone(),
    }
}

/// True if agda2antt can tell that antt's clause compiler will take the matches that the
/// clauses make at one argument of type 'D params indices' ('pats': the patterns there of the
/// clauses that meet this match together).
///
/// Either every index is a bare variable that 'eligible' accepts, each a different one: then
/// every constructor of D unifies by substitution (matches §10.1, rule 2), whatever the patterns are.
/// Or every pattern's own constructor has declared indices that unify with the actual ones by the
/// steps of matches §7.4 below, and every constructor of D that NO pattern has is 'refuted': worked
/// head first as antt works them, its index equations come to a clash before any of them is
/// stuck, so antt wants no clause for it. Where some pattern is absurd, that is every
/// constructor of D. A literal is a refusal. A
/// declared index that is a field of the constructor takes the actual one as its value, if the
/// field's pattern is a variable or a dot and the field has taken no value yet; otherwise that
/// is a refusal. For any other declared index: an actual index that is a bare variable that
/// 'eligible' accepts, if the declared one mentions no field or the variable occurs nowhere else
/// in the indices (coarser than the danger, which is a field whose value mentions it: 'D7 k (id k)'
/// and 'D7 (id k) k' against 'D7 a a' both leave antt 'a = a'; telling the harmless mentions apart
/// would take an occurs check); a parameter of D on the declared side, whose actual value is then
/// compared with the actual index ('refl : x ≡ x' against 'just v ≡ just y'): the actual index a
/// bare variable that 'eligible' accepts; where it is no bare variable, the actual PARAMETER a
/// bare variable that 'eligible_param' accepts and the index does not mention ('y ≡ double x':
/// antt solves y ≔ double x, matches §7.7); else equal constructors argument by argument;
/// and the same constructor on both sides, argument by argument, where antt derives injectivity
/// for it: a constructor of a data type that has no indices and no path constructor, not a
/// record's.
///
/// 'eligible' and 'eligible_param' map a variable to the caller's key for it, or None if it may
/// not be instantiated here (through an index, and through a parameter). The clauses are
/// alternatives, so each pattern is solved on its own; the keys of all the variables instantiated
/// are added to 'taken'.
fn indices_solvable(
    lib: &Library,
    d: &QName,
    pars: usize,
    dargs: &Args,
    pats: &[&Pattern],
    eligible: &dyn Fn(usize) -> Option<usize>,
    eligible_param: &dyn Fn(usize) -> Option<usize>,
    taken: &mut Vec<usize>,
) -> bool {
    let (params, indices) = dargs.split_at(pars.min(dargs.len()));
    // the first way: bare variables, each its own
    let mut keys: Vec<usize> = Vec::new();
    let all_plain = indices.iter().all(|ix| match &*ix.value {
        Term::Var(x, xs) if xs.is_empty() => match eligible(*x) {
            Some(k) if !keys.contains(&k) => {
                keys.push(k);
                true
            }
            _ => false,
        },
        _ => false,
    });
    if all_plain {
        for k in keys {
            if !taken.contains(&k) {
                taken.push(k);
            }
        }
        return true;
    }
    // the second way: each pattern's constructor unifies; each one that no pattern has is refuted
    let Some(Defn::Data { cons, .. }) = lib.entries.get(d).map(|e| &e.defn) else {
        return false;
    };
    if pats.iter().any(|p| matches!(p, Pattern::Lit(_))) {
        return false;
    }
    // a parameter's actual value against the actual index, both in the argument's own context
    // ('plain(x, through_parameter)': may x be instantiated, and has it not been yet)
    fn actual(
        lib: &Library,
        p: &Term,
        t: &Term,
        plain: &mut dyn FnMut(usize, bool) -> bool,
    ) -> bool {
        match (p, t) {
            (_, Term::Var(x, xs)) if xs.is_empty() => plain(*x, false),
            // the function's own argument on the parameter side, against a term without it
            (Term::Var(y, ys), t) if ys.is_empty() && !t.mentions(*y) => plain(*y, true),
            (Term::Con(c1, a1), Term::Con(c2, a2))
                if c1 == c2 && a1.len() == a2.len() && injective(lib, c1) =>
            {
                a1.iter()
                    .zip(a2.iter())
                    .all(|(x, y)| dropped_parameter(x, y) || actual(lib, &x.value, &y.value, plain))
            }
            _ => false,
        }
    }
    // 's' in the constructor's own telescope (D's parameters, then its m fields), 't' actual
    struct Decl<'a> {
        lib: &'a Library,
        m: usize,
        pars: usize,
        params: &'a [Arg<Rc<Term>>],
        indices: &'a [Arg<Rc<Term>>],
        fields: &'a [Arg<Pattern>],
    }
    fn declared(
        cx: &Decl<'_>,
        s: &Term,
        t: &Term,
        used: &mut Vec<usize>,
        plain: &mut dyn FnMut(usize, bool) -> bool,
    ) -> bool {
        // a field of the matched constructor: its pattern variable takes the value
        if let Term::Var(v, vs) = s
            && vs.is_empty()
            && *v < cx.m
        {
            let f = cx.m - 1 - *v;
            let free = matches!(
                cx.fields.get(f).map(|a| &a.value),
                Some(Pattern::Var(_) | Pattern::Dot(_))
            ) && !used.contains(&f);
            // (a field at a second index would leave antt an equation between what it took the
            // first time and this term: 'Diag k k' against 'Diag a a' is 'a = a', which antt
            // never deletes)
            if free {
                used.push(f);
            }
            return free;
        }
        if let Term::Var(x, xs) = t
            && xs.is_empty()
        {
            // (a declared index that mentions a field, 'id k', may leave antt 'a = a': see the doc
            // comment; not where the variable occurs nowhere else: no field's value holds it)
            let alone = cx
                .indices
                .iter()
                .map(|ix| occurrences(&ix.value, *x))
                .sum::<usize>()
                == 1;
            return (alone || !(0..cx.m).any(|f| s.mentions(f))) && plain(*x, false);
        }
        match s {
            // a parameter of D: compare its actual value
            Term::Var(v, vs) if vs.is_empty() && *v >= cx.m && *v < cx.m + cx.pars => {
                let k = cx.pars - 1 - (*v - cx.m);
                cx.params
                    .get(k)
                    .is_some_and(|p| actual(cx.lib, &p.value, t, plain))
            }
            Term::Con(c1, a1) => match t {
                Term::Con(c2, a2) if c1 == c2 && a1.len() == a2.len() && injective(cx.lib, c1) => {
                    a1.iter().zip(a2.iter()).all(|(x, y)| {
                        dropped_parameter(x, y) || declared(cx, &x.value, &y.value, used, plain)
                    })
                }
                _ => false,
            },
            _ => false,
        }
    }
    // (an absurd pattern speaks of every constructor at these indices, so beside one a
    // constructor that another clause matches here is asked too)
    let absurd = pats.iter().any(|p| matches!(p, Pattern::Absurd(_)));
    for k in cons {
        if !absurd
            && pats
                .iter()
                .any(|p| matches!(p, Pattern::Con(c, _) if c == k))
        {
            continue;
        }
        if !refuted(lib, d, pars, dargs, k, eligible, taken) {
            return false;
        }
    }
    for p in pats {
        let Pattern::Con(c, ps) = p else { continue };
        if !cons.contains(c) {
            return false;
        }
        // this pattern's own instantiations
        let mut here: Vec<usize> = Vec::new();
        let mut plain = |x: usize, through_parameter: bool| {
            let key = if through_parameter {
                eligible_param(x)
            } else {
                eligible(x)
            };
            match key {
                Some(k) if !here.contains(&k) => {
                    here.push(k);
                    true
                }
                _ => false,
            }
        };
        let Some(ce) = lib.entries.get(c) else {
            return false;
        };
        let mut t: &Term = &ce.ty;
        let mut n = 0;
        while let Term::Pi(_, _, b) = t {
            n += 1;
            t = b;
        }
        let m = ps.len();
        let Term::Def(d2, rargs) = t else {
            return false;
        };
        if d2 != d || n != pars + m || rargs.len() != dargs.len() {
            return false;
        }
        let cx = Decl {
            lib,
            m,
            pars,
            params,
            indices,
            fields: ps,
        };
        let mut used = Vec::new();
        for (s, t) in rargs[pars.min(rargs.len())..].iter().zip(indices.iter()) {
            if !declared(&cx, &s.value, &t.value, &mut used, &mut plain) {
                return false;
            }
        }
        for k in here {
            if !taken.contains(&k) {
                taken.push(k);
            }
        }
    }
    true
}

/// Take apart the first record argument of g that some clause matches inside of. Ok(false):
/// no argument has the record's constructor pattern in every clause. Err: there is one and it
/// is left alone, with the reason. 'leading': g's first arguments that are the variables of the
/// clause it is a where-helper of, which stay as they are.
fn split_once(
    w: &mut Work<'_>,
    g: &QName,
    recs: &HashMap<QName, Rec>,
    leading: usize,
    dots_inside: bool,
) -> Result<bool, String> {
    let lib: &Library = w.lib;
    let Some(e) = lib.entries.get(g) else {
        return Ok(false);
    };
    let Defn::Function(clauses) = &e.defn else {
        return Ok(false);
    };
    let width = clauses.iter().map(|c| c.pats.len()).min().unwrap_or(0);
    let Some((i, con)) = (0..width).find_map(|i| {
        let con = clauses.iter().find_map(|c| match &c.pats[i].value {
            p @ Pattern::Con(k, _) if needs_split(p, recs) => Some(k.clone()),
            _ => None,
        })?;
        // every clause has that constructor's pattern there
        clauses
            .iter()
            .all(|c| matches!(&c.pats[i].value, Pattern::Con(k, ps) if *k == con && ps.len() == recs[&con].fields.len()))
            .then_some((i, con))
    }) else {
        return Ok(false);
    };
    let rec = &recs[&con];
    let n = rec.fields.len();
    if n == 0 {
        return Ok(false);
    }
    // (private_helper found plain variables there in every clause)
    if i < leading {
        return Err("a clause has a record pattern at one of the arguments that are its parent clause's variables".into());
    }
    // (the emitter's own split of a built-in pair would write that match as text, and nothing
    // here has looked at its indices)
    fn pair_holds_more_than_variables(
        p: &Pattern,
        recs: &HashMap<QName, Rec>,
        in_pair: bool,
    ) -> bool {
        match p {
            Pattern::Var(_) => false,
            Pattern::Con(c, ps) if recs.contains_key(c) => {
                let pair = recs[c].builtin;
                ps.iter()
                    .any(|a| pair_holds_more_than_variables(&a.value, recs, in_pair || pair))
            }
            _ => in_pair,
        }
    }
    if clauses
        .iter()
        .any(|c| pair_holds_more_than_variables(&c.pats[i].value, recs, false))
    {
        return Err(
            "a built-in pair inside that record pattern has something else than variables inside"
                .into(),
        );
    }
    // (a copy may have one: taken apart, the component is the copy's own argument, where a dot is
    // an ordinary blank that the match which determines it fills, if antt can: the guard below.
    // That would hold for a with-function or a private helper too; they are refused all the same)
    if !dots_inside
        && clauses
            .iter()
            .any(|c| has_dot_inside(&c.pats[i].value, recs))
    {
        return Err("a clause has a dot pattern inside that record pattern: a match at another argument determines that field, and antt would have to equate a projection with it".into());
    }
    // the type: binder i must be the record applied to its parameters
    let mut binders: Vec<(Arg<Rc<Term>>, String)> = Vec::new();
    let mut t: Rc<Term> = e.ty.clone();
    while let Term::Pi(a, x, b) = &*t {
        binders.push((a.clone(), x.clone()));
        let b = b.clone();
        t = b;
    }
    let result = t;
    if binders.len() <= i {
        return Err("its type has fewer binders than its clauses have patterns".into());
    }
    // (the fields would come out as ordinary arguments, with the mark gone)
    if binders[i].0.info.mark().is_some() {
        return Err("the matched argument is irrelevant or erased in Agda".into());
    }
    // a NAME for the record applied, 'A × B = Σ' A (λ _ → B)', is read through (at most four
    // deep): the two are equal by computation, and antt checks the rewritten calls against
    // whatever its own copy of the name computes to
    let mut at_i: Rc<Term> = binders[i].0.value.clone();
    for _ in 0..4 {
        let Term::Def(r, rargs) = &*at_i else { break };
        if *r == rec.record {
            break;
        }
        let Some(unfolded) = crate::lifted::unfold_name(lib, r, rargs) else {
            break;
        };
        at_i = Rc::new(unfolded);
    }
    let rargs = match &*at_i {
        Term::Def(r, rargs) if *r == rec.record && rargs.len() == rec.npars => rargs,
        _ => {
            return Err(format!(
                "its type at the matched argument is not the record {} applied to its parameters, nor a one-clause name for that",
                rec.record.text
            ));
        }
    };
    let Some(ce) = lib.entries.get(&con) else {
        return Err("the dump has no type for the record's constructor".into());
    };
    let mut cbinders: Vec<(Arg<Rc<Term>>, String)> = Vec::new();
    let mut ct: &Term = &ce.ty;
    while let Term::Pi(a, x, b) = ct {
        cbinders.push((a.clone(), x.clone()));
        ct = b;
    }
    if cbinders.len() != rec.npars + n {
        return Err(
            "the record constructor's type does not have one binder per parameter and field".into(),
        );
    }
    // every call of g gives the argument
    let mut short = false;
    for other in w
        .users
        .any_order(g)
        .iter()
        .filter_map(|q| lib.entries.get(q))
    {
        visit_calls_entry(other, g, &mut |args: &Args| {
            if args.len() <= i {
                short = true;
            }
        });
    }
    if short {
        return Err("a call of it leaves the matched argument out".into());
    }
    // the field telescope at the record's parameters
    let sigma: Vec<Rc<Term>> = rargs.iter().rev().map(|a| a.value.clone()).collect();
    let fields: Vec<(Arg<Rc<Term>>, String)> = (0..n)
        .map(|j| {
            let (a, x) = &cbinders[rec.npars + j];
            (
                Arg {
                    info: a.info,
                    value: Rc::new(crate::syntax::db::subst(&a.value, j, &sigma)),
                },
                if x == "_" {
                    format!("w{}", j + 1)
                } else {
                    x.clone()
                },
            )
        })
        .collect();
    // a field that some clause matches with a data constructor ('refl'): the pass goes on only
    // where matches_solvable can tell that antt's clause compiler will take the match: otherwise
    // the clause that uncurrying yields is one antt refuses, and the hole is kept.
    let mut seen: Vec<usize> = Vec::new();
    for (j, (a, _)) in fields.iter().enumerate() {
        let matched = clauses.iter().any(|c| match &c.pats[i].value {
            Pattern::Con(_, ps) => {
                matches!(&ps[j].value, Pattern::Con(d, _) if !recs.contains_key(d))
                    || matches!(&ps[j].value, Pattern::Lit(_) | Pattern::Absurd(_))
            }
            _ => false,
        });
        if !matched {
            continue;
        }
        // the matches at this component, each clause read at its own earlier patterns (the
        // function's arguments before the record, then the record's earlier fields)
        let generic = head_unfolded(lib, &a.value);
        let params: Args = match &*generic {
            Term::Def(d, dargs) => match lib.entries.get(d).map(|e| &e.defn) {
                Some(Defn::Data { pars, .. }) => dargs[..(*pars).min(dargs.len())].to_vec(),
                _ => Vec::new(),
            },
            _ => Vec::new(),
        };
        let rows: Vec<Row<'_>> = clauses
            .iter()
            .filter_map(|c| match &c.pats[i].value {
                Pattern::Con(_, ps) => Some(Row {
                    ctx: c.pats[..i]
                        .iter()
                        .chain(ps[..j].iter())
                        .map(|a| &a.value)
                        .collect(),
                    pat: &ps[j].value,
                    later: ps[j + 1..]
                        .iter()
                        .chain(c.pats[i + 1..].iter())
                        .map(|a| &a.value)
                        .collect(),
                }),
                _ => None,
            })
            .collect();
        let ctx_types: Vec<Rc<Term>> = binders[..i]
            .iter()
            .chain(fields[..j].iter())
            .map(|(a, _)| a.value.clone())
            .collect();
        // A variable may be instantiated once, and only if it is bound before the record and the
        // type's parameters do not mention it. Under field j, Var(x) is the binder x - j before
        // the record's fields.
        let mut taken = Vec::new();
        let eligible = |x: usize| {
            (x >= j && !params.iter().any(|p| p.value.mentions(x)) && !seen.contains(&(x - j)))
                .then(|| x - j)
        };
        // through a parameter: one of g's OWN arguments before the record (binder i - 1 - (x - j)),
        // which every parameter either does not mention or is, bare
        let eligible_param = |x: usize| {
            (x >= j
                && (i + j).checked_sub(1 + x).is_some_and(|at| at >= leading)
                && params.iter().all(|p| only_as_itself(&p.value, x))
                && !seen.contains(&(x - j)))
            .then(|| x - j)
        };
        // (the types of what stands after the component, as they are before the record is taken
        // apart: only their kind is asked, plain data type or not)
        let later_types: Vec<Rc<Term>> = fields[j + 1..]
            .iter()
            .chain(binders[i + 1..].iter())
            .map(|(a, _)| a.value.clone())
            .collect();
        let solvable = matches_solvable(
            lib,
            &a.value,
            &ctx_types,
            &later_types,
            &rows,
            &eligible,
            &eligible_param,
            &mut taken,
        );
        seen.extend(taken);
        match solvable {
            Ok(()) => {}
            Err(Unsolvable::Type) => {
                return Err("a component matched by a constructor, a literal or an absurd pattern '()' has a type that is not a data type once a clause's patterns at the earlier arguments are put into it and names that compute are unfolded (it may be a function stuck on a variable, or a built-in type); or one of those earlier patterns has a record's pattern inside a constructor's, which agda2antt cannot put into the type. Fill the hole by hand or with an override file (README, 'The port tree')".into());
            }
            Err(Unsolvable::Mixed) => {
                return Err("taken apart, it has an argument at which one clause has a constructor's pattern and another clause, which the same arguments can reach, has a variable; or a clause matches an argument by a literal. antt takes clauses only as an exact case split: wherever it splits an argument, every clause that can still apply has a constructor there. agda2antt writes a clause with a variable out for each constructor only at an argument whose type is a data type without indices and where no clause has a dot or a literal. Fill the hole by hand or with an override file (README, 'The port tree')".into());
            }
            Err(Unsolvable::Branches) => {
                return Err("following its clauses case by case, as Agda's coverage checker splits them, makes more than 64 cases (or agda2antt could not list the constructors of an argument at which one clause has a constructor and another a variable), and agda2antt, which judges the match inside the record's pattern once in each case, stops there. Fill the hole by hand or with an override file (README, 'The port tree')".into());
            }
            Err(Unsolvable::Indices(d)) => {
                return Err(format!(
                    "a component is matched by a constructor or by an absurd pattern, and agda2antt cannot tell that antt will accept that match. It reads the component's type with the patterns put into it that the earlier arguments have in the case where antt meets that match, which gives {} with its indices. It can tell where every index of {} is then a variable bound before the record that occurs once and not in {}'s parameters; or where the indices are then written with constructors, each constructor that a clause matches fits them, and every other constructor (every constructor, beside an absurd pattern) meets a different constructor in them before anything that agda2antt does not follow, such as a variable or a function call (README, 'Translation rules (as built)', has the exact conditions). Fill the hole by hand or with an override file (README, 'The port tree')",
                    d.text, d.text, d.text
                ));
            }
        }
    }
    let infos: Vec<ArgInfo> = fields.iter().map(|(a, _)| a.info).collect();
    // what stood after binder i: the record variable is the constructor applied to the fields
    let mut new_binders: Vec<(Arg<Rc<Term>>, String)> = binders[..i].to_vec();
    new_binders.extend(fields);
    for (p, (a, x)) in binders.iter().enumerate().skip(i + 1) {
        new_binders.push((
            Arg {
                info: a.info,
                value: Rc::new(taken_apart(&a.value, p - i - 1, n, &con, rec.npars, &infos)),
            },
            x.clone(),
        ));
    }
    if binders
        .iter()
        .skip(i + 1)
        .any(|(a, _)| has_pattern_lambda(&a.value))
        || has_pattern_lambda(&result)
    {
        return Err("its type has a pattern-matching λ after the matched argument, which this pass does not rewrite".into());
    }
    let new_result = taken_apart(&result, binders.len() - i - 1, n, &con, rec.npars, &infos);
    let new_ty = new_binders
        .into_iter()
        .rev()
        .fold(Rc::new(new_result), |cod, (a, x)| {
            Rc::new(Term::Pi(a, x, cod))
        });
    let new_clauses: Vec<Clause> = clauses
        .iter()
        .map(|c| {
            let mut pats = c.pats[..i].to_vec();
            if let Pattern::Con(_, ps) = &c.pats[i].value {
                pats.extend(ps.iter().cloned());
            }
            pats.extend(c.pats[i + 1..].iter().cloned());
            Clause {
                tel: c.tel.clone(),
                pats,
                body: c.body.clone(),
            }
        })
        .collect();
    // the calls, everywhere (g's own clauses included)
    let fields_q: Vec<Arg<QName>> = rec.fields.clone();
    let npars = rec.npars;
    // (users reads all that visit_calls_entry reads; g's entry gets its new type and clauses)
    let mut keys: Vec<QName> = w.users.any_order(g);
    if !keys.contains(g) {
        keys.push(g.clone());
    }
    for k in keys {
        let Some(en) = w.lib.entries.get(&k) else {
            continue;
        };
        let mut en = en.clone();
        if &k == g {
            en.ty = new_ty.clone();
            en.defn = Defn::Function(new_clauses.clone());
        }
        en.ty = Rc::new(calls_projected(&en.ty, g, i, &fields_q, npars));
        if let Defn::Function(cs) = &en.defn {
            en.defn = Defn::Function(
                cs.iter()
                    .map(|c| clause_projected(c, g, i, &fields_q, npars))
                    .collect(),
            );
        }
        w.write(k, en);
    }
    Ok(true)
}

/// 't', which stands under 'at' binders after the matched variable's, with that variable replaced
/// by the constructor applied to its n field variables, which take its place.
fn taken_apart(
    t: &Term,
    at: usize,
    n: usize,
    con: &QName,
    npars: usize,
    infos: &[ArgInfo],
) -> Term {
    let go = |t: &Term| taken_apart(t, at, n, con, npars, infos);
    let under = |t: &Term| taken_apart(t, at + 1, n, con, npars, infos);
    let args = |xs: &Args| -> Args {
        xs.iter()
            .map(|a| Arg {
                info: a.info,
                value: Rc::new(go(&a.value)),
            })
            .collect()
    };
    match t {
        Term::Var(x, xs) if *x == at => {
            let mut cargs: Args = (0..npars)
                .map(|_| Arg {
                    info: hidden_info(),
                    value: Rc::new(Term::Unknown),
                })
                .collect();
            cargs.extend((0..n).map(|j| Arg {
                info: infos[j],
                value: Rc::new(Term::Var(at + n - 1 - j, Vec::new())),
            }));
            crate::syntax::db::apply(&Term::Con(con.clone(), cargs), &args(xs))
        }
        Term::Var(x, xs) if *x > at => Term::Var(*x + n - 1, args(xs)),
        Term::Var(x, xs) => Term::Var(*x, args(xs)),
        Term::Con(c, xs) => Term::Con(c.clone(), args(xs)),
        Term::Def(f, xs) => Term::Def(f.clone(), args(xs)),
        Term::Meta(m, xs) => Term::Meta(m.clone(), args(xs)),
        Term::Lam(v, x, b) => Term::Lam(*v, x.clone(), Rc::new(under(b))),
        Term::Pi(a, x, b) => Term::Pi(
            Arg {
                info: a.info,
                value: Rc::new(go(&a.value)),
            },
            x.clone(),
            Rc::new(under(b)),
        ),
        // (the callers refuse a type with a pattern-matching λ before it comes here)
        Term::PatLam(..) => t.clone(),
        Term::Sort(Sort::Set(l)) => Term::Sort(Sort::Set(Rc::new(go(l)))),
        Term::Sort(Sort::Prop(l)) => Term::Sort(Sort::Prop(Rc::new(go(l)))),
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => t.clone(),
    }
}

fn has_pattern_lambda(t: &Term) -> bool {
    let any = |xs: &Args| xs.iter().any(|a| has_pattern_lambda(&a.value));
    match t {
        Term::PatLam(..) => true,
        Term::Var(_, xs) | Term::Con(_, xs) | Term::Def(_, xs) | Term::Meta(_, xs) => any(xs),
        Term::Lam(_, _, b) => has_pattern_lambda(b),
        Term::Pi(a, _, b) => has_pattern_lambda(&a.value) || has_pattern_lambda(b),
        Term::Sort(Sort::Set(l) | Sort::Prop(l)) => has_pattern_lambda(l),
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => false,
    }
}

fn hidden_info() -> ArgInfo {
    ArgInfo {
        visibility: Visibility::Hidden,
        relevant: true,
        omega: true,
    }
}

fn visit_calls_entry(e: &crate::syntax::Entry, g: &QName, f: &mut dyn FnMut(&Args)) {
    visit_calls(&e.ty, g, f);
    if let Defn::Function(cs) = &e.defn {
        for c in cs {
            visit_calls_clause(c, g, f);
        }
    }
}

fn visit_calls_clause(c: &Clause, g: &QName, f: &mut dyn FnMut(&Args)) {
    for b in &c.tel {
        visit_calls(&b.ty, g, f);
    }
    fn in_pattern(p: &Pattern, g: &QName, f: &mut dyn FnMut(&Args)) {
        match p {
            Pattern::Dot(t) => visit_calls(t, g, f),
            Pattern::Con(_, ps) => ps.iter().for_each(|a| in_pattern(&a.value, g, f)),
            _ => {}
        }
    }
    for p in &c.pats {
        in_pattern(&p.value, g, f);
    }
    if let Some(b) = &c.body {
        visit_calls(b, g, f);
    }
}

fn visit_calls(t: &Term, g: &QName, f: &mut dyn FnMut(&Args)) {
    let all = |xs: &Args, f: &mut dyn FnMut(&Args)| {
        for a in xs {
            visit_calls(&a.value, g, f);
        }
    };
    match t {
        Term::Def(h, xs) => {
            if h == g {
                f(xs);
            }
            all(xs, f);
        }
        Term::Var(_, xs) | Term::Con(_, xs) | Term::Meta(_, xs) => all(xs, f),
        Term::Lam(_, _, b) => visit_calls(b, g, f),
        Term::Pi(a, _, b) => {
            visit_calls(&a.value, g, f);
            visit_calls(b, g, f);
        }
        Term::PatLam(cs, xs) => {
            for c in cs {
                visit_calls_clause(c, g, f);
            }
            all(xs, f);
        }
        Term::Sort(Sort::Set(l) | Sort::Prop(l)) => visit_calls(l, g, f),
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => {}
    }
}

/// visit_calls with the number of binders between the root and each call: 'd' at the root. A
/// clause standing under d binders has telescope entry i under d + i, patterns and body under
/// d + n (so that with d = 0 telescope position t is Var(D - 1 - t) at any depth D).
fn visit_calls_depth(t: &Term, g: &QName, d: usize, f: &mut dyn FnMut(&Args, usize)) {
    let all = |xs: &Args, f: &mut dyn FnMut(&Args, usize)| {
        for a in xs {
            visit_calls_depth(&a.value, g, d, f);
        }
    };
    match t {
        Term::Def(h, xs) => {
            if h == g {
                f(xs, d);
            }
            all(xs, f);
        }
        Term::Var(_, xs) | Term::Con(_, xs) | Term::Meta(_, xs) => all(xs, f),
        Term::Lam(_, _, b) => visit_calls_depth(b, g, d + 1, f),
        Term::Pi(a, _, b) => {
            visit_calls_depth(&a.value, g, d, f);
            visit_calls_depth(b, g, d + 1, f);
        }
        Term::PatLam(cs, xs) => {
            for c in cs {
                visit_calls_clause_depth(c, g, d, f);
            }
            all(xs, f);
        }
        Term::Sort(Sort::Set(l) | Sort::Prop(l)) => visit_calls_depth(l, g, d, f),
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => {}
    }
}

fn visit_calls_clause_depth(c: &Clause, g: &QName, d: usize, f: &mut dyn FnMut(&Args, usize)) {
    let n = c.tel.len();
    for (i, b) in c.tel.iter().enumerate() {
        visit_calls_depth(&b.ty, g, d + i, f);
    }
    fn in_pattern(p: &Pattern, g: &QName, d: usize, f: &mut dyn FnMut(&Args, usize)) {
        match p {
            Pattern::Dot(t) => visit_calls_depth(t, g, d, f),
            Pattern::Con(_, ps) => ps.iter().for_each(|a| in_pattern(&a.value, g, d, f)),
            _ => {}
        }
    }
    for p in &c.pats {
        in_pattern(&p.value, g, d + n, f);
    }
    if let Some(b) = &c.body {
        visit_calls_depth(b, g, d + n, f);
    }
}

/// 't' with argument i of every call of 'g' replaced by its projections.
fn calls_projected(t: &Term, g: &QName, i: usize, fields: &[Arg<QName>], npars: usize) -> Term {
    let go = |t: &Term| calls_projected(t, g, i, fields, npars);
    let args = |xs: &Args| -> Args {
        xs.iter()
            .map(|a| Arg {
                info: a.info,
                value: Rc::new(go(&a.value)),
            })
            .collect()
    };
    match t {
        Term::Def(f, xs) if f == g && xs.len() > i => {
            let xs = args(xs);
            let mut out: Args = xs[..i].to_vec();
            for fq in fields {
                let mut pargs: Args = (0..npars)
                    .map(|_| Arg {
                        info: hidden_info(),
                        value: Rc::new(Term::Unknown),
                    })
                    .collect();
                pargs.push(Arg {
                    info: ArgInfo {
                        visibility: Visibility::Visible,
                        ..hidden_info()
                    },
                    value: xs[i].value.clone(),
                });
                out.push(Arg {
                    info: fq.info,
                    value: Rc::new(Term::Def(fq.value.clone(), pargs)),
                });
            }
            out.extend(xs[i + 1..].iter().cloned());
            Term::Def(f.clone(), out)
        }
        Term::Def(f, xs) => Term::Def(f.clone(), args(xs)),
        Term::Var(x, xs) => Term::Var(*x, args(xs)),
        Term::Con(c, xs) => Term::Con(c.clone(), args(xs)),
        Term::Meta(m, xs) => Term::Meta(m.clone(), args(xs)),
        Term::Lam(v, x, b) => Term::Lam(*v, x.clone(), Rc::new(go(b))),
        Term::Pi(a, x, b) => Term::Pi(
            Arg {
                info: a.info,
                value: Rc::new(go(&a.value)),
            },
            x.clone(),
            Rc::new(go(b)),
        ),
        Term::PatLam(cs, xs) => Term::PatLam(
            cs.iter()
                .map(|c| clause_projected(c, g, i, fields, npars))
                .collect(),
            args(xs),
        ),
        Term::Sort(Sort::Set(l)) => Term::Sort(Sort::Set(Rc::new(go(l)))),
        Term::Sort(Sort::Prop(l)) => Term::Sort(Sort::Prop(Rc::new(go(l)))),
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => t.clone(),
    }
}

fn clause_projected(
    c: &Clause,
    g: &QName,
    i: usize,
    fields: &[Arg<QName>],
    npars: usize,
) -> Clause {
    fn pattern(p: &Pattern, g: &QName, i: usize, fields: &[Arg<QName>], npars: usize) -> Pattern {
        match p {
            Pattern::Dot(t) => Pattern::Dot(Rc::new(calls_projected(t, g, i, fields, npars))),
            Pattern::Con(c, ps) => Pattern::Con(
                c.clone(),
                ps.iter()
                    .map(|a| Arg {
                        info: a.info,
                        value: pattern(&a.value, g, i, fields, npars),
                    })
                    .collect(),
            ),
            other => other.clone(),
        }
    }
    Clause {
        tel: c
            .tel
            .iter()
            .map(|b| Binder {
                name: b.name.clone(),
                ty: Rc::new(calls_projected(&b.ty, g, i, fields, npars)),
            })
            .collect(),
        pats: c
            .pats
            .iter()
            .map(|a| Arg {
                info: a.info,
                value: pattern(&a.value, g, i, fields, npars),
            })
            .collect(),
        body: c
            .body
            .as_ref()
            .map(|b| Rc::new(calls_projected(b, g, i, fields, npars))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The fixture's dump: half and its with-44, again and its with-64, each matching
    /// 'u , p , refl' on a value of 'Σ' ℕ (λ x → Σ' ℕ (λ _ → double x ≡ y))'.
    const RECORD_REFL: &str = include_str!("../fixtures/slips/dumps/RecordRefl.dump");
    /// fixtures/uncurry-with-k/WithK.agda under --with-K: two with-functions whose uncurried
    /// clauses antt would refuse ('a = a' is never deleted)
    const WITH_K: &str = include_str!("../fixtures/uncurry-with-k/WithK.dump");

    fn named(lib: &Library, last: &str) -> QName {
        lib.order
            .iter()
            .find(|q| q.text.ends_with(last))
            .cloned()
            .expect("the fixture's with-function")
    }

    fn binder_count(lib: &Library, q: &QName) -> usize {
        let mut n = 0;
        let mut t: &Term = &lib.entries[q].ty;
        while let Term::Pi(_, _, b) = t {
            n += 1;
            t = b;
        }
        n
    }

    #[test]
    fn a_with_function_takes_the_fields_of_a_record_it_matches_inside_of_or_says_why_not() {
        let mut lib = Library::parse(RECORD_REFL).unwrap();
        let g = named(&lib, ".with-44");
        let h = named(&lib, ".with-64");
        // as Agda has them: {y} w and the pair
        assert_eq!(binder_count(&lib, &g), 3);
        let report = apply(&mut lib);
        assert!(report.declined.is_empty());
        // (unjust's with-function is split as well, one record: its matched component's index,
        // 'just y', unfolds to a variable by a constructor antt has injectivity for)
        assert_eq!(report.split.len(), 3);
        assert!(report.split.contains(&(g.clone(), 2)) && report.split.contains(&(h.clone(), 2)));
        assert_eq!(report.split.iter().filter(|(_, n)| *n == 1).count(), 1);
        // {y} w and the three components; the clause has their patterns in the pair's place
        assert_eq!(binder_count(&lib, &g), 5);
        let Defn::Function(cs) = &lib.entries[&g].defn else {
            panic!("with-44 is a function");
        };
        assert_eq!(cs[0].pats.len(), 5);
        assert!(matches!(&cs[0].pats[4].value, Pattern::Con(c, _) if c.text.ends_with("refl")));
        // every call has five arguments: three projections stand for the pair
        let mut calls = 0;
        for e in lib.entries.values() {
            visit_calls_entry(e, &g, &mut |args: &Args| {
                calls += 1;
                assert_eq!(args.len(), 5);
            });
        }
        assert!(calls >= 2, "half's call, and the one in with-64's type");

        // the equality the other way round, 'y ≡ double x': the with-function's own argument y
        // stands in the equality's parameter, and antt solves y ≔ double x, so both are split;
        // fixtures/slips RecordReflWhere's 'halfF' has this from source
        let flipped = RECORD_REFL.replace(
            r#"(def ["Base._≡_" 18 11325685553391049916] (arg hrw (def ["Base.ℕ" 2 11325685553391049916])) (arg vrw (def ["RecordRefl.double" 22 9465162755197659655] (arg vrw (var 1)))) (arg vrw (var 3)))"#,
            r#"(def ["Base._≡_" 18 11325685553391049916] (arg hrw (def ["Base.ℕ" 2 11325685553391049916])) (arg vrw (var 3)) (arg vrw (def ["RecordRefl.double" 22 9465162755197659655] (arg vrw (var 1)))))"#,
        );
        assert_ne!(flipped, RECORD_REFL);
        let mut lib = Library::parse(&flipped).unwrap();
        let report = apply(&mut lib);
        assert!(report.declined.is_empty(), "{:?}", report.declined);
        assert_eq!(report.split.len(), 3);
        assert!(report.split.contains(&(g.clone(), 2)) && report.split.contains(&(h.clone(), 2)));
        assert_eq!(binder_count(&lib, &g), 5);

        // y on BOTH sides, 'y ≡ double y', is refused: the term on the other side mentions it,
        // and all is restored after the second level refused
        let occurs = RECORD_REFL.replace(
            r#"(def ["Base._≡_" 18 11325685553391049916] (arg hrw (def ["Base.ℕ" 2 11325685553391049916])) (arg vrw (def ["RecordRefl.double" 22 9465162755197659655] (arg vrw (var 1)))) (arg vrw (var 3)))"#,
            r#"(def ["Base._≡_" 18 11325685553391049916] (arg hrw (def ["Base.ℕ" 2 11325685553391049916])) (arg vrw (var 3)) (arg vrw (def ["RecordRefl.double" 22 9465162755197659655] (arg vrw (var 3)))))"#,
        );
        assert_ne!(occurs, RECORD_REFL);
        let mut lib = Library::parse(&occurs).unwrap();
        let before: Vec<(QName, usize)> = [&g, &h]
            .iter()
            .map(|q| ((*q).clone(), binder_count(&lib, q)))
            .collect();
        let report = apply(&mut lib);
        assert_eq!(report.split.len(), 1);
        assert!(!report.split.iter().any(|(q, _)| *q == g || *q == h));
        assert_eq!(report.declined.len(), 2);
        assert!(
            report.declined[0]
                .1
                .contains("cannot tell that antt will accept that match")
        );
        for (q, n) in before {
            assert_eq!(
                binder_count(&lib, &q),
                n,
                "restored after the second level refused"
            );
        }

        // a name in the with-function's type that does not unfold to the record applied to its
        // parameters (here a name applied to too much) is a refusal
        let aliased = RECORD_REFL.replacen(
            r#"(pi vrw "w" (def ["RecordRefl.Σ′" 6 9465162755197659655] (arg vrw (def ["Base.ℕ" 2 11325685553391049916])) (arg vrw (lam v "x""#,
            r#"(pi vrw "w" (def ["RecordRefl.Inv" 26 9465162755197659655] (arg vrw (def ["Base.ℕ" 2 11325685553391049916])) (arg vrw (lam v "x""#,
            1,
        );
        assert_ne!(aliased, RECORD_REFL);
        let mut lib = Library::parse(&aliased).unwrap();
        let report = apply(&mut lib);
        assert_eq!(report.declined.len(), 1);
        assert!(report.declined[0].1.contains("is not the record"));
    }

    /// fixtures/slips RecordReflWhere: where-helpers that match 'refl' inside a pair pattern
    /// and that nothing outside their clause's where block uses are taken apart like
    /// with-functions: through a one-clause name for the pair (`×'`), with the helper's own
    /// argument on the equality's parameter side, with a sibling as the only caller ('entry'),
    /// and a definition of an anonymous section that the dump does not tell from a helper
    /// ('sect').
    #[test]
    fn a_where_helper_private_to_its_clause_is_taken_apart_like_a_with_function() {
        const WHERE: &str = include_str!("../fixtures/slips/dumps/RecordReflWhere.dump");
        let mut lib = Library::parse(WHERE).unwrap();
        let entry = named(&lib, "._.entry");
        let sect = named(&lib, "._.sect");
        let with = named(&lib, ".with-188");
        assert_eq!(
            binder_count(&lib, &entry),
            6,
            "l r a, then X Y and the pair"
        );
        let report = apply(&mut lib);
        assert!(report.declined.is_empty(), "{:?}", report.declined);
        let taken = |q: &QName| report.split.iter().find(|(g, _)| g == q).map(|(_, n)| *n);
        assert_eq!(taken(&entry), Some(3));
        assert_eq!(taken(&sect), Some(1));
        assert_eq!(taken(&with), Some(2));
        // the two helpers called 'go': pick's (four pairs, two of them under the name `×'`) and
        // both's (one)
        let mut gos: Vec<usize> = report
            .split
            .iter()
            .filter(|(g, _)| g.text.ends_with("._.go"))
            .map(|(_, n)| *n)
            .collect();
        gos.sort_unstable();
        assert_eq!(gos, [1, 4]);
        assert_eq!(report.split.len(), 5);
        // the clause's variables stay the helper's leading arguments; X Y and four components
        assert_eq!(binder_count(&lib, &entry), 3 + 2 + 4);
        let Defn::Function(cs) = &lib.entries[&entry].defn else {
            panic!("entry is a function");
        };
        assert!(
            (0..3).all(|t| matches!(cs[0].pats[t].value, Pattern::Var(_))),
            "the clause's own variables first"
        );
        assert!(matches!(&cs[0].pats[8].value, Pattern::Con(c, _) if c.text.ends_with("refl")));
    }

    /// fixtures/uncurry-left-alone: two private where-helpers that cannot be taken apart keep their
    /// holes, by their reasons; so do two functions that call themselves and 'half' (a variable
    /// beside the pair's constructor). Four sections' definitions that are not private and a helper
    /// in a NAMED where module (another file can name it) keep their argument lists through copies.
    #[test]
    fn a_function_that_is_not_private_keeps_its_argument_list_and_a_copy_is_taken_apart() {
        const LEFT: &str = include_str!("../fixtures/uncurry-left-alone/dumps/LeftAlone.dump");
        let mut lib = Library::parse(LEFT).unwrap();
        let before = lib.entries.clone();
        let report = apply(&mut lib);
        assert_eq!(report.declined.len(), 3, "{:?}", report.declined);
        assert!(
            report
                .declined
                .iter()
                .any(|(_, why)| why.contains("a call of it leaves the matched argument out"))
        );
        assert!(
            report
                .declined
                .iter()
                .any(|(_, why)| why.contains("a dot pattern inside that record pattern"))
        );
        // a section's definition that two functions use and that calls itself: not private, and no
        // copy either; the line gives both reasons, names the user, and gives the advice once
        let both = named(&lib, "._.both-ways");
        let (_, why) = report
            .declined
            .iter()
            .find(|(q, _)| *q == both)
            .unwrap_or_else(|| panic!("both-ways is not declined: {:?}", report.declined));
        assert!(
            why.contains("so it may not be private to that clause"),
            "{why}"
        );
        assert!(
            why.contains("LeftAlone.bw-b uses it") || why.contains("LeftAlone.bw-a uses it"),
            "{why}"
        );
        assert!(
            why.contains("it calls itself, directly or through a function it mentions"),
            "{why}"
        );
        assert_eq!(why.matches("Fill the hole by hand").count(), 1, "{why}");
        // an ordinary function that calls itself through its where-helper has no copy
        let cyc = named(&lib, "LeftAlone.cyc");
        // 'half' has a variable where another clause matches the constructor that holds the pair:
        // it is left as Agda has it too
        let half = named(&lib, "LeftAlone.half");
        // 'nest', a sum in a sum: its new function for 'inl' cannot be taken in its turn (a variable
        // at the inner sum), so all its new functions are given up and it is as it was
        let nest = named(&lib, "LeftAlone.nest");
        // 'late', 'lateA' (an absurd pattern) and 'twiceQ' (a field at two indices) clash with the
        // indices only AFTER an equation that antt cannot solve, so antt would ask for a clause;
        // 'named', 'gapA' and 'gapC' do so once their clauses' own patterns stand at the indices
        for last in [
            "LeftAlone.late",
            "LeftAlone.lateA",
            "LeftAlone.twiceQ",
            "LeftAlone.named",
            "LeftAlone.gapA",
            "LeftAlone.gapC",
            // (two clauses that a LATER argument tells apart do not cover for each other)
            "LeftAlone.laterA",
            "LeftAlone.laterC",
            // (seven more that antt refuses once they are taken apart, each for a reason of its
            // own: the comments in LeftAlone.agda say which)
            "LeftAlone.spec",
            "LeftAlone.solved",
            "LeftAlone.frozen",
            "LeftAlone.again",
            "LeftAlone.lonely",
            "LeftAlone.doubled",
            "LeftAlone.partly",
        ] {
            let g = named(&lib, last);
            assert!(
                report.kept.iter().any(|(q, why)| *q == g
                    && why.contains("cannot tell that antt will accept that match")),
                "{last}: {:?}",
                report.kept
            );
        }
        // 'around' (at an indexed type) and 'mixed' (at a computed one) have a constructor's
        // pattern at the component in one clause and a variable in another that may meet the same
        // arguments: no exact case split
        for last in ["LeftAlone.around", "LeftAlone.mixed"] {
            let g = named(&lib, last);
            assert!(
                report
                    .kept
                    .iter()
                    .any(|(q, why)| *q == g && why.contains("an exact case split")),
                "{last}: {:?}",
                report.kept
            );
        }
        assert_eq!(report.kept.len(), 20, "{:?}", report.kept);
        assert!(
            report.kept.iter().any(|(q, why)| *q == nest
                && why.contains("gave them all up because of LeftAlone.nest-inl")
                && why.contains("every clause names a constructor there")),
            "{:?}",
            report.kept
        );
        assert!(
            !lib.order
                .iter()
                .any(|q| q.text.starts_with("LeftAlone.nest-")),
            "a new function of 'nest' is still in the library"
        );
        assert!(
            report.kept.iter().any(|(q, why)| *q == cyc
                && why.contains("it calls itself, directly or through a function it mentions")),
            "{:?}",
            report.kept
        );
        assert!(
            report.kept.iter().any(
                |(q, why)| *q == half && why.contains("every clause names a constructor there")
            ),
            "{:?}",
            report.kept
        );
        assert!(report.dispatched.is_empty(), "{:?}", report.dispatched);
        let with_a_copy = [
            "._.shared",
            "._.in-type",
            "._.two-clauses",
            "._.at-another",
            ".Out.go",
        ];
        assert_eq!(
            report.copied.len(),
            with_a_copy.len(),
            "{:?}",
            report.copied
        );
        assert_eq!(report.split.len(), with_a_copy.len(), "{:?}", report.split);
        let mut touched: Vec<QName> = Vec::new();
        for last in with_a_copy {
            let g = named(&lib, last);
            let (_, h) = report
                .copied
                .iter()
                .find(|(q, _)| *q == g)
                .unwrap_or_else(|| panic!("{last} has no copy: {:?}", report.copied));
            assert!(h.text.ends_with("-split"), "{}", h.text);
            // g's type is as it was, and g is one clause that calls the copy
            assert_eq!(lib.entries[&g].ty, before[&g].ty, "{last}");
            let Defn::Function(cs) = &lib.entries[&g].defn else {
                panic!("{last} is not a function")
            };
            assert_eq!(cs.len(), 1, "{last}");
            assert!(
                matches!(cs[0].body.as_deref(), Some(Term::Def(f, _)) if f == h),
                "{last}: {:?}",
                cs[0].body
            );
            // the copy takes the pair's two components where g takes the pair
            assert_eq!(binder_count(&lib, h), binder_count(&lib, &g) + 1, "{last}");
            touched.push(g);
            touched.push(h.clone());
        }
        // nothing else moved: every other entry, the users of those five among them, is as it was
        for (q, e) in &before {
            if touched.contains(q) {
                continue;
            }
            assert_eq!(lib.entries[q].ty, e.ty, "{}", q.text);
            if let (Defn::Function(old), Defn::Function(new)) = (&e.defn, &lib.entries[q].defn) {
                assert_eq!(old, new, "{}", q.text);
            }
        }
    }

    /// Are these clauses (their patterns, a row each) an exact case tree in antt's own order: in
    /// every case the leftmost argument where EVERY row has a data constructor is split, its
    /// constructor's own arguments taking its place as new columns; and where there is none, one
    /// row is left and it has no data constructor and no literal (matches §4.5)? A record's pattern
    /// that holds a constructor or a literal is not followed: no.
    fn exact_for_antt(lib: &Library, rows: &[Vec<Pattern>]) -> bool {
        fn matches_inside(lib: &Library, p: &Pattern) -> bool {
            match p {
                Pattern::Con(k, ps) => {
                    !record_constructor(lib, k) || ps.iter().any(|a| matches_inside(lib, &a.value))
                }
                Pattern::Lit(_) => true,
                _ => false,
            }
        }
        let is_con = |p: &Pattern| matches!(p, Pattern::Con(k, _) if !record_constructor(lib, k));
        let in_record = |p: &Pattern| {
            matches!(p, Pattern::Con(k, _) if record_constructor(lib, k)) && matches_inside(lib, p)
        };
        if rows.iter().any(|r| r.iter().any(in_record)) {
            return false;
        }
        let Some(first) = rows.first() else {
            return true;
        };
        let width = rows.iter().map(Vec::len).min().unwrap_or(0);
        let Some(col) = (0..width).find(|c| rows.iter().all(|r| is_con(&r[*c]))) else {
            // antt: one row is left, with nothing in it still to match
            return rows.len() == 1
                && !first
                    .iter()
                    .any(|p| is_con(p) || matches!(p, Pattern::Lit(_)));
        };
        let mut ks: Vec<QName> = Vec::new();
        for r in rows {
            if let Pattern::Con(k, _) = &r[col]
                && !ks.contains(k)
            {
                ks.push(k.clone());
            }
        }
        ks.iter().all(|k| {
            let part: Vec<Vec<Pattern>> = rows
                .iter()
                .filter_map(|r| match &r[col] {
                    Pattern::Con(c, ps) if c == k => {
                        let mut row: Vec<Pattern> = r[..col].to_vec();
                        row.extend(ps.iter().map(|a| a.value.clone()));
                        row.extend(r[col + 1..].iter().cloned());
                        Some(row)
                    }
                    _ => None,
                })
                .collect();
            exact_for_antt(lib, &part)
        })
    }

    /// matches_solvable follows a MODEL of emit/cover.rs (which clauses the emitter writes out, and
    /// in which order): this calls the emitter's own exact_clauses (unconditionally, which
    /// function_clauses does not). Every function that the pass takes apart in the fixtures must
    /// reach antt, after exact_clauses, as an exact case tree; else antt refuses it as no exact
    /// split, which the guard is there to foresee.
    #[test]
    fn every_function_the_pass_takes_apart_reaches_antt_as_an_exact_case_tree() {
        use crate::emit::Emitter;
        use crate::names::Names;
        const DUMPS: [(&str, &str); 8] = [
            (
                "LeftAlone",
                include_str!("../fixtures/uncurry-left-alone/dumps/LeftAlone.dump"),
            ),
            (
                "PairArg",
                include_str!("../fixtures/slips/dumps/PairArg.dump"),
            ),
            (
                "PairUnder",
                include_str!("../fixtures/slips/dumps/PairUnder.dump"),
            ),
            (
                "PairGuard",
                include_str!("../fixtures/slips/dumps/PairGuard.dump"),
            ),
            (
                "PairClause",
                include_str!("../fixtures/slips/dumps/PairClause.dump"),
            ),
            (
                "RecordRefl",
                include_str!("../fixtures/slips/dumps/RecordRefl.dump"),
            ),
            (
                "RecordReflWhere",
                include_str!("../fixtures/slips/dumps/RecordReflWhere.dump"),
            ),
            (
                "WithK",
                include_str!("../fixtures/uncurry-with-k/WithK.dump"),
            ),
        ];
        let (mut seen, mut written_out) = (0, 0);
        for (module, text) in DUMPS {
            let mut lib = Library::parse(text).unwrap();
            let report = apply(&mut lib);
            let names = Names::new(vec![]);
            let em = Emitter::new(&lib, &names, false);
            let mut taken: Vec<&QName> = report.split.iter().map(|(q, _)| q).collect();
            taken.extend(report.copied.iter().map(|(_, h)| h));
            taken.extend(
                report
                    .dispatched
                    .iter()
                    .flat_map(|(g, hs)| std::iter::once(g).chain(hs.iter())),
            );
            taken.sort_by(|a, b| a.text.cmp(&b.text));
            taken.dedup();
            for q in taken {
                let Some(Defn::Function(cs)) = lib.entries.get(q).map(|e| &e.defn) else {
                    panic!("{module}: {} is reported and is no function", q.text);
                };
                let written = em.exact_clauses(cs);
                written_out += usize::from(written.is_some());
                let rows: Vec<Vec<Pattern>> = written
                    .as_deref()
                    .unwrap_or(cs)
                    .iter()
                    .map(|c: &Clause| c.pats.iter().map(|a| a.value.clone()).collect())
                    .collect();
                assert!(
                    exact_for_antt(&lib, &rows),
                    "{module}: {} does not reach antt as an exact case tree (a variable beside a \
                     constructor, or two clauses for one case)",
                    q.text
                );
                seen += 1;
            }
        }
        // (floors, so that a change that empties 'taken', or after which the emitter writes nothing
        // out in any of these functions, cannot pass by looking at nothing)
        assert!(seen >= 30, "{seen}");
        assert!(written_out >= 1, "{written_out}");
    }

    #[test]
    fn a_field_at_two_indices_and_a_redex_over_a_field_keep_their_holes() {
        let mut lib = Library::parse(WITH_K).unwrap();
        let twice = named(&lib, ".with-42");
        let redex = named(&lib, ".with-70");
        let before = (binder_count(&lib, &twice), binder_count(&lib, &redex));
        let report = apply(&mut lib);
        // 'diag : (k : ℕ) → Diag k k' at 'Diag a a': the field k would take a twice;
        // 'd7 : (k : ℕ) → D7 k (id k)' at 'D7 a a': k takes a, then 'id k' meets a
        assert!(report.split.is_empty());
        assert_eq!(report.declined.len(), 2);
        assert!(report.declined.iter().any(|(q, _)| *q == twice));
        assert!(report.declined.iter().any(|(q, _)| *q == redex));
        // (each for its indices, not for an earlier reason)
        assert!(
            report
                .declined
                .iter()
                .all(|(_, why)| why.contains("cannot tell that antt will accept that match"))
        );
        assert_eq!(
            (binder_count(&lib, &twice), binder_count(&lib, &redex)),
            before
        );
    }
}
