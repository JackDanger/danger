// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What each entry of a list is: an equation, a given, a fact, a definition to open, or several of these.

use super::copies::Laid;
use super::{Entries, Given, Listed, NoEquation, Role, Taken, Unfit, Unopened, equations};
use crate::added::*;
use crate::iff::End;
use crate::lemma::Lemma;
use crate::list::{Entry, Function, Head, Is, Read};
use crate::no::{Class, No, Part, Res};
use crate::tc::Tc;
use crate::written::{How, Written};
use antt_tree::finding::Kind;
use antt_tree::{Item, Place};
use antt_values::data::any_node;
use antt_values::{DefId, Map, Node, Set, Tm, Val};

/// The share for a second look at the type of an entry that names a `where` function.
const TO_WRITE_A_TYPE: u64 = 10_000;

const A_FACT_ALONE: Taken = Taken::Fact {
    given: None,
    proves: false,
};

struct Reading<'k> {
    out: Entries,
    lemmas: Vec<(Unopened, Laid)>,
    /// none for `simp`
    kept: Option<&'k mut Vec<Unopened>>,
    /// the names met: each head with its mark, its entry, and its number among the givens
    names: Map<Item, Vec<(Head, bool, usize, Option<usize>)>>,
    /// the first entry of each term and mark
    terms: Map<(Tm, bool), usize>,
    at: Place,
}

/// A lemma with its type looked at.
struct Seen {
    lemma: Lemma,
    f: Function,
    laid: Laid,
    end: End,
}

impl Seen {
    fn of(tc: &mut Tc, lemma: Lemma, f: Function, reads_iff: bool) -> Seen {
        let laid = tc.open_some(f.ty, &[], usize::MAX);
        let end = End::of(tc, tc.cx, laid.1, reads_iff);
        Seen {
            lemma,
            f,
            laid,
            end,
        }
    }

    /// Of a term. The type of a `where` function is handed over as it was elaborated, which may hide a pair of functions behind a redex.
    fn of_a_term(tc: &mut Tc, f: Function, reads_iff: bool) -> Seen {
        let it = Seen::of(tc, Lemma::Term(f.term), f, reads_iff);
        let local = |node: Node| matches!(node, Node::Def(d, _) if tc.locals.contains(&d));
        if !reads_iff
            || it.end != End::Neither
            || !any_node(tc.m.terms, it.f.term, &mut Set::default(), local)
        {
            return it;
        }
        let anew = tc.a_look(TO_WRITE_A_TYPE, |tc| {
            let ty = Written::default().of(tc, tc.cx, (it.f.ty, Val::NONE), How::Folded);
            let ty = tc.m.eval_in(tc.cx.env, ty);
            Seen::of(tc, it.lemma.clone(), Function { ty, ..it.f.clone() }, true)
        });
        anew.filter(|it| it.end == End::Iff).unwrap_or(it)
    }

    fn is_a_function(&self) -> bool {
        !self.laid.0.is_empty()
    }

    fn has_a_level(&self) -> bool {
        !self.f.levels.is_empty()
    }
}

impl Reading<'_> {
    fn given(&mut self, tc: &mut Tc, it: &Seen, entry: usize) -> Option<usize> {
        (!it.has_a_level()).then_some(())?;
        let val = tc.m.eval_in(tc.cx.env, it.f.term);
        let mut given = Given::new(val, it.f.ty, Some(entry));
        given.variable = (tc.m.terms.var(it.f.term)).map(|x| tc.cx.depth - 1 - x);
        self.out.givens.push(given);
        Some(self.out.givens.len() - 1)
    }

    fn take(&mut self, it: &Seen, entry: usize, back: bool, taken: Taken) {
        let lemma = Unopened::new(it.lemma.clone(), &it.f, entry, back, taken);
        self.lemmas.push((lemma, it.laid.clone()));
    }

    fn keep(&mut self, it: &Seen, entry: usize, back: bool) {
        if let Some(kept) = &mut self.kept {
            let lemma = it.lemma.clone();
            kept.push(Unopened::new(lemma, &it.f, entry, back, A_FACT_ALONE));
        }
    }

    /// Refuses `←` on what cannot be turned around.
    fn may_be_marked(&self, tc: &Tc, it: &Seen, (k, entry): (usize, &Entry)) -> Res {
        if !entry.back || it.end != End::Neither {
            return Ok(());
        }
        let code = match self.kept {
            Some(_) => "search-mark-on-what-ends-in-no-path",
            None => "simp-mark-on-no-equation",
        };
        let no = No::new(Kind::RewriteNeedsPath, Class::EntryUnusable, code, entry.at)
            .with("entry", self.out.listed[k].part());
        let its = (!it.has_a_level()).then(|| Part::says(tc.cx, it.f.ty));
        Err(match self.kept {
            Some(_) => no,
            None => no.with("its_type", its.unwrap_or(Part::Absent)),
        })
    }

    /// Takes a constructor or a term, and gives its number among the givens. `a_rule`: it may be a fact.
    fn at_hand(
        &mut self,
        tc: &mut Tc,
        it: &Seen,
        (k, back): (usize, bool),
        a_rule: bool,
        given: Option<usize>,
    ) -> Option<usize> {
        let given = given.or_else(|| self.given(tc, it, k));
        let rewrites = self.kept.is_none();
        if rewrites && it.end != End::Neither {
            self.take(it, k, back, Taken::Equation { given });
        }
        let a_fact = !rewrites || !back && it.end != End::Path;
        if a_fact && a_rule && (it.is_a_function() || it.has_a_level()) {
            let proves = it.end == End::Neither;
            self.take(it, k, false, Taken::Fact { given, proves });
        }
        given
    }

    fn opens(&mut self, tc: &mut Tc, d: DefId, k: usize) -> bool {
        match tc.to_open(d, tc.at) {
            Ok(holder) => {
                self.out.opened.push(d);
                self.out.opened.extend((holder != d).then_some(holder));
                self.out.roles[k].opens = Some(d);
                true
            }
            Err(no) => {
                self.out.roles[k].shut = Some(no);
                false
            }
        }
    }

    /// The same for a definition's name in a list of `simp`'s.
    fn definition(
        &mut self,
        tc: &mut Tc,
        (it, d): (&Seen, DefId),
        (k, entry): (usize, &Entry),
        given: Option<usize>,
    ) -> Option<usize> {
        let is_given = it.end == End::Path || !it.is_a_function();
        let given = given.or_else(|| is_given.then(|| self.given(tc, it, k))?);
        if it.end != End::Neither {
            self.take(it, k, entry.back, Taken::Equation { given });
        }
        if it.end == End::Path {
            return given;
        }
        let opens = self.opens(tc, d, k);
        // (an `↔`, or an axiom that is no function, is not listed for its calls)
        if it.end == End::Iff || given.is_some() && !tc.is_sealed(d) {
            self.out.roles[k].shut = None;
        }
        if !entry.back && (it.is_a_function() || it.has_a_level()) {
            let proves = !opens && it.end == End::Neither;
            self.take(it, k, false, Taken::Fact { given, proves });
        }
        given
    }

    fn name(&mut self, tc: &mut Tc, head: &Head, (k, entry): (usize, &Entry)) -> Res {
        let met = self.names.entry(head.item).or_default();
        let same = met.iter().filter(|it| it.0 == *head);
        let mut same = same.map(|it| (it.1, it.2, it.3));
        let (other, again) = (same.clone().next(), same.find(|it| it.0 == entry.back));
        if let Some((_, first, given)) = again {
            let roles = &mut self.out.roles;
            roles[k].first = first;
            if entry.by.is_none() && !std::mem::replace(&mut roles[first].written, true) {
                // (what it fills is owed to the name that the list writes)
                given.inspect(|&n| self.out.givens[n].entry = Some(k));
                if self.kept.is_some() {
                    self.out.listed[first].by = None;
                }
            }
            return Ok(());
        }
        let definition = tc.definition(head).map(|it| it.0);
        let (lemma, f) = match definition {
            Some(d) => (Lemma::Def(head.clone(), d), tc.named_function(head)),
            None => (Lemma::Con(head.clone()), tc.con_function(head)),
        };
        let Some(f) = f else {
            return a_cube(tc, head, entry.at);
        };
        let it = Seen::of(tc, lemma, f, self.kept.is_none());
        self.may_be_marked(tc, &it, (k, entry))?;
        let first = other.filter(|_| !entry.back).map_or(k, |it| it.1);
        self.keep(&it, first, entry.back);
        let had = other.and_then(|it| it.2);
        let given = match (definition, self.kept.is_some()) {
            (_, true) if other.is_some() => had,
            (Some(_), true) => {
                self.take(&it, k, false, A_FACT_ALONE);
                None
            }
            (Some(d), false) => self.definition(tc, (&it, d), (k, entry), had),
            (None, _) => self.at_hand(tc, &it, (k, entry.back), true, had),
        };
        let met = self.names.entry(head.item).or_default();
        met.push((head.clone(), entry.back, k, given));
        Ok(())
    }

    fn term(&mut self, tc: &mut Tc, read: &Read, (k, entry): (usize, &Entry)) -> Res {
        let f = tc.function(read);
        tc.goes_to_the_kernel(entry.text, &f);
        let first = *self.terms.entry((f.term, entry.back)).or_insert(k);
        self.out.roles[k].first = first;
        if self.kept.is_some() {
            tc.tells_of_an_open_entry(self.at, entry.text, f.ty);
        }
        let it = Seen::of_a_term(tc, f, self.kept.is_none());
        self.may_be_marked(tc, &it, (k, entry))?;
        self.keep(&it, first, entry.back);
        let a_rule = !matches!(entry.is, Is::Term(_)) || tc.is_a_rule(read, &it.f);
        self.at_hand(tc, &it, (first, entry.back), a_rule, None);
        Ok(())
    }

    /// The bare name of a `where` function, read as the function itself and as a term.
    fn local(&mut self, tc: &mut Tc, [bare, term]: [&Read; 2], at: (usize, &Entry)) -> Res {
        if self.kept.is_some() {
            return self.term(tc, term, at);
        }
        let f = tc.function(bare);
        let it = Seen::of_a_term(tc, f, true);
        // (one whose body has a hole comes as a blank, and has no calls to open)
        let d = tc.m.terms.def(tc.m.terms.head_of(bare.term)).map(|it| it.0);
        if it.end == End::Path || d.is_none() {
            return self.term(tc, term, at);
        }
        self.may_be_marked(tc, &it, at)?;
        self.out.opened.extend(d);
        self.out.roles[at.0].opens = d;
        if !it.is_a_function() {
            return self.term(tc, term, at);
        }
        self.out.roles[at.0].a_where_pair = it.end == End::Iff;
        if !at.1.back {
            self.take(&it, at.0, false, A_FACT_ALONE);
        }
        Ok(())
    }
}

/// The refusal of a constructor with two dimensions or more, which states no single path.
fn a_cube(tc: &mut Tc, head: &Head, at: Place) -> Res {
    let Some(c) = tc.constructor(head) else {
        return Ok(());
    };
    let explicit = tc.row(head).telescope.iter().filter(|it| it.is_none());
    let code = "path-constructor-short-of-its-dimensions";
    let mut no = No::new(Kind::CannotInfer, Class::EntryUnusable, code, at)
        .with("constructor", Part::Item(head.item))
        .with("dimensions", Part::Number(tc.m.con_of(c).2.dims.into()))
        .with("explicit_fields", Part::Number(explicit.count() as i128))
        .with("written", Part::Number(0));
    no.says_little = Some(antt_tree::call::No::STANDS);
    Err(no)
}

/// The refusal of `simp`'s list for this entry.
fn refused(it: NoEquation, listed: &[Listed], at: Place) -> Box<No> {
    let (kind, code) = match it.why {
        Unfit::NoEnds => (Kind::RewriteNeedsPath, "simp-entry-shows-not-both-ends"),
        Unfit::LineVaries => (
            Kind::RewriteNeedsPath,
            "simp-entry-lies-over-a-line-that-varies",
        ),
        Unfit::Bare(_) | Unfit::Unshown(..) => (
            Kind::RewriteUndetermined,
            "simp-side-to-find-is-a-bare-variable",
        ),
    };
    let no = No::new(kind, Class::EntryUnusable, code, at).with("entry", listed[it.entry].part());
    match it.why {
        Unfit::Bare(is) => no.with("entry_is", Part::Word(is)),
        _ => no,
    }
}

fn no_equation(tc: &mut Tc, items: &[&Entry], roles: &[Role], at: Place) -> Box<No> {
    let mut written = items.iter().zip(roles).filter(|it| it.0.by.is_none());
    let pair = written.clone().find(|it| it.1.a_where_pair).map(|it| {
        let name = vec![("name", Part::Text(it.0.text))];
        ("@more", Part::Form("a-where-function-is-no-pair", name))
    });
    let named =
        written.find_map(|(entry, role)| Some((entry.text, tc.definition(role.heads.first()?)?.0)));
    let code = "simp-list-has-no-equation";
    let mut no = No::new(Kind::RewriteNeedsPath, Class::CallIllFormed, code, at)
        .with("@more", crate::rw::to_compute_with(named));
    no.fields.extend(pair);
    no
}

pub fn read(
    tc: &mut Tc,
    items: &[&Entry],
    at: Place,
    at_need: bool,
    kept: Option<&mut Vec<Unopened>>,
) -> Res<Entries> {
    let mut it = Reading {
        out: Entries::default(),
        lemmas: Vec::new(),
        kept,
        names: Map::default(),
        terms: Map::default(),
        at,
    };
    for (k, &entry) in items.iter().enumerate() {
        let heads = match &entry.is {
            Is::Name(heads) => &heads[..],
            _ => &[],
        };
        it.out.listed.push(Listed {
            whole: entry.whole,
            by: entry.by,
            item: heads.first().map(|it| it.item),
        });
        it.out.roles.push(Role {
            first: k,
            written: entry.by.is_none(),
            heads: heads.to_vec(),
            ..Role::default()
        });
        match &entry.is {
            Is::Name(heads) => (heads.iter()).try_for_each(|head| it.name(tc, head, (k, entry)))?,
            Is::Where(bare, term) => {
                it.local(tc, [bare, term.as_ref().unwrap_or(bare)], (k, entry))?
            }
            Is::Term(read) => it.term(tc, read, (k, entry))?,
        }
    }
    let mut out = it.out;
    let all = equations::opened(tc, it.lemmas, &out.givens, at_need);
    let passed;
    (out.equations, out.facts, passed) = all.map_err(|no| refused(no, &out.listed, at))?;
    if it.kept.is_none() && out.equations.is_empty() {
        let none = || no_equation(tc, items, &out.roles, at);
        return Err(passed.map_or_else(none, |no| refused(no, &out.listed, at)));
    }
    Ok(out)
}
