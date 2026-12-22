// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call's arguments, in the terms of its task.

use crate::no::Part;
use crate::tc::Tc;
use antt_tree::call::{For, NAMED_LEVELS};
use antt_tree::ids::Sort;
use antt_tree::rows::{Kernel, Kind, Row};
use antt_tree::syntax::{self, TmId};
use antt_tree::{Item, Place};
use antt_values::{Binder, BlankId, ConId, DefId, FIRST_BLANK, Level, Name, Node, Tm, Val, View};

#[derive(Default)]
pub struct Given {
    /// the call's list; `None`: it has none
    pub list: Option<Vec<Entry>>,
    /// its place
    pub list_at: Place,
    pub list_text: Option<TmId>,
    /// the lists after it
    pub more: Vec<Vec<Entry>>,
    /// which of the tactic's shapes the call has
    pub shape: u32,
    /// the members of the tactic's own set
    pub own: Vec<Entry>,
    pub subjects: Vec<Read>,
    pub rests: Vec<TmId>,
}

pub struct Entry {
    /// what stands after the mark `←`, and the entry with its mark
    pub text: TmId,
    pub whole: TmId,
    /// of `text`; of a set's member, the set's name's
    pub at: Place,
    pub back: bool,
    /// the name of the set that brought it
    pub by: Option<TmId>,
    pub is: Is,
}

pub enum Is {
    /// one item, or the constructors of a name
    Name(Vec<Head>),
    /// the function with no argument of its own, and the entry as a term
    Where(Read, Option<Read>),
    Term(Read),
}

/// An item with what its name is given here.
#[derive(Clone, PartialEq)]
pub struct Head {
    pub item: Item,
    pub levels: Vec<Level>,
    pub args: Vec<Tm>,
}

/// A term over what its reading left open: each type under the blanks before it, `term` and `ty` under all.
/// Its own levels are the first pattern levels.
#[derive(Clone)]
pub struct Read {
    pub text: TmId,
    /// how many blanks the task and its earlier readings have
    pub(crate) first: u32,
    /// and how many levels
    pub(crate) first_level: u32,
    pub blanks: Vec<(Tm, Place, For)>,
    pub levels: u32,
    pub term: Tm,
    pub ty: Tm,
    pub in_brackets: Vec<bool>,
}

/// A closed function of what an instance is to find: a term of the call's context.
#[derive(Clone)]
pub struct Function {
    pub term: Tm,
    pub ty: Val,
    /// the pattern levels at which it stands
    pub levels: Vec<u32>,
    /// of each argument, whether `⦃ ⦄` binds it; of those past the end, no
    pub in_brackets: Vec<bool>,
}

/// An entry at blanks of the task, which a match is to solve.
#[derive(Clone)]
pub struct Opened {
    pub text: TmId,
    pub term: Tm,
    pub ty: Val,
    pub blanks: Vec<(BlankId, For)>,
    pub levels: Vec<Level>,
    pub in_brackets: Vec<bool>,
}

impl<'a> Tc<'a, '_> {
    pub fn row(&self, head: &Head) -> &'a Row {
        self.looks.row(head.item)
    }

    /// The definition that it names, and whether that is sealed.
    pub fn definition(&mut self, head: &Head) -> Option<(DefId, bool)> {
        match self.row(head).kernel {
            Kernel::Def(d) | Kernel::Field(d) => Some((self.m.def_id(d), false)),
            Kernel::Sealed(d) => Some((self.m.def_id(d), true)),
            _ => None,
        }
    }

    pub fn constructor(&mut self, head: &Head) -> Option<ConId> {
        match self.row(head).kernel {
            Kernel::Con(c) => Some(self.m.con_id(c.data, c.con)),
            _ => None,
        }
    }

    /// The row that has its levels: of a constructor, its sort's.
    fn levels_row(&self, head: &Head) -> &'a Row {
        match self.row(head).kind {
            Kind::Con { sort } => self.looks.row(sort),
            _ => self.row(head),
        }
    }

    /// How many levels an instance is to find.
    pub fn own_levels(&self, head: &Head) -> u32 {
        (self.levels_row(head).level_names.len() - head.levels.len()) as u32
    }

    fn least(&mut self, bound: &antt_tree::ids::Level, all: &[Level]) -> Level {
        let mut least = self.m.level(bound.n, Vec::new());
        for &(q, k) in &bound.params {
            let it = self.m.out().level_raised(all[q as usize], k, 0);
            least = self.m.level_max(least, it);
        }
        least
    }

    /// All its levels, given its own; each is joined with the bound of its parameter.
    pub fn levels_of(&mut self, head: &Head, own: &[Level]) -> Vec<Level> {
        let mut all = [&head.levels, own].concat();
        for (p, bound) in &self.levels_row(head).level_bounds {
            let least = self.least(bound, &all);
            all[*p as usize] = self.m.level_max(all[*p as usize], least);
        }
        all
    }

    /// The bound of a parameter, which names earlier ones alone.
    fn bound_at(&mut self, head: &Head, all: &[Level], at: usize) -> Option<Level> {
        let mut bounds = self.levels_row(head).level_bounds.iter();
        let bound = bounds.find(|it| it.0 as usize == at)?;
        Some(self.least(&bound.1, all))
    }

    /// A pattern level for each level of its own; one that has a bound has a number by which the bound is known.
    pub fn pattern_levels(&mut self, head: &Head) -> Vec<u32> {
        const WITH_A_BOUND: u32 = 1 << 12;
        if self.own_levels(head) > WITH_A_BOUND {
            antt_values::limit::limit(antt_values::Limit::Ids)
        }
        let (zero, mut all) = (self.m.level_nat(0), Vec::new());
        let mut joined = self.levels_of(head, &vec![zero; self.own_levels(head) as usize]);
        for j in 0..self.own_levels(head) {
            let at = head.levels.len() + j as usize;
            let least = self.bound_at(head, &joined, at).unwrap_or(zero);
            let next = self.pattern_level(WITH_A_BOUND + self.pattern_bounds.len() as u32);
            let known = |it: &&(u32, Level)| {
                it.1 == least && it.0 < antt_values::FIRST_BLANK && !all.contains(&it.0)
            };
            all.push(match self.pattern_bounds.iter().find(known) {
                _ if least == zero => self.pattern_level(j),
                Some(it) => it.0,
                None => {
                    self.pattern_bounds.push((next, least));
                    next
                }
            });
            let own = self.m.level_param(all[j as usize]);
            joined[at] = self.m.level_max(own, least);
        }
        all
    }

    /// A definition at these levels of its own, as a term of the call's context.
    pub fn def_at(&mut self, head: &Head, d: DefId, own: &[Level]) -> Tm {
        let levels = self.levels_of(head, own);
        let f = self.def(d, &levels);
        self.app(f, &head.args)
    }

    /// A definition's name as a function, at pattern levels.
    pub fn named_function(&mut self, head: &Head) -> Option<Function> {
        let d = self.definition(head)?.0;
        let levels = self.pattern_levels(head);
        let own = Vec::from_iter(levels.iter().map(|&p| self.m.level_param(p)));
        let term = self.def_at(head, d, &own);
        let ty = self.infer(self.cx, term).ok().or_else(|| {
            // (its bounds may join to a level that no term can name)
            let it = self.m.eval_in(self.cx.env, term);
            self.own_type(it)
        })?;
        let marks = self.row(head).telescope.iter().skip(head.args.len());
        let in_brackets = marks
            .map(|it| it.as_ref().is_some_and(|it| it.instance))
            .collect();
        Some(Function {
            term,
            ty,
            levels,
            in_brackets,
        })
    }

    /// The term as a function of its blanks: `l a _ h` is `λ x. l a x h`.
    pub fn function(&mut self, it: &Read) -> Function {
        let (mut term, mut ty, x) = (it.term, it.ty, self.m.name("x"));
        for blank in it.blanks.iter().rev() {
            term = self.m.out().lam(x, Binder::Term, term);
            ty = self.m.out().pi(x, blank.0, ty);
        }
        if !it.blanks.is_empty() || !self.m.infers(term) {
            term = self.mk(Node::The(ty, term));
        }
        let marks = it.blanks.iter().map(|it| it.2 == For::Instance);
        Function {
            term,
            ty: self.m.eval_in(self.cx.env, ty),
            levels: (0..it.levels).map(|j| self.pattern_level(j)).collect(),
            in_brackets: marks.chain(it.in_brackets.iter().copied()).collect(),
        }
    }

    /// The term with these levels for the pattern levels from the first on.
    pub fn at_levels(&mut self, t: Tm, own: &[Level]) -> Tm {
        if own.is_empty() {
            return t;
        }
        let mut all = Vec::from_iter((0..self.first_pattern).map(|p| self.m.level_param(p)));
        all.extend(own);
        let all = self.m.levels(&all);
        self.m.rewrite(t, &mut |m, t, _| {
            if m.terms.flags(t) & antt_values::LEVEL == 0 {
                return Some(t);
            }
            if let Node::Type(l) = m.node(t) {
                let l = m.inst_level(l, all);
                return Some(m.out().mk(Node::Type(l)));
            }
            let ls = m.terms.levels_at(t)?;
            let ls = m.inst_levels(ls, all);
            Some(m.at_levels(t, ls))
        })
    }

    /// Notes the bound of each of these levels that stands, joined with it, for a parameter of a definition or a type.
    /// A level that stands nowhere without the rest of one join has that rest for its bound, since only the join counts.
    fn note_bounds(&mut self, term: Tm, own: &[Level]) {
        let (mut named, mut all, m) = (Vec::new(), Vec::new(), &*self.m);
        antt_values::data::any_node(m.terms, term, &mut Default::default(), |it| {
            let id = |item| m.outer_id(item).1;
            match it {
                Node::Type(l) => all.push(l),
                Node::Def(_, ls)
                | Node::Record(_, ls)
                | Node::PathCon(_, ls)
                | Node::Data(_, _, ls)
                | Node::Elim(_, _, ls, ..) => all.extend(m.terms.levels(ls)),
                _ => {}
            }
            named.extend(match it {
                Node::Def(d, ls) => Some((Kernel::Def(id(d.0)), ls)),
                Node::Record(r, ls) => Some((Kernel::Record(id(r.0)), ls)),
                Node::Data(d, sort, ls) => Some((
                    Kernel::Sort(Sort {
                        data: id(d.0),
                        sort,
                    }),
                    ls,
                )),
                _ => None,
            });
            false
        });
        for (it, ls) in named.into_iter().filter(|it| self.m.terms.hole(Tm(it.1.0))) {
            let (ls, row) = (self.m.terms.levels(ls), self.looks.row_of(it));
            for (p, bound) in row.map_or(&[][..], |it| &self.looks.row(it).level_bounds) {
                let least = self.least(bound, ls);
                let joined = own
                    .iter()
                    .find(|&&l| self.m.level_max(l, least) == ls[*p as usize]);
                let new = joined
                    .and_then(|&l| self.m.terms.atom(l))
                    .map(|it| (it.0, least));
                self.pattern_bounds.extend(new);
            }
        }
        for (p, _) in own.iter().filter_map(|&l| self.m.terms.atom(l)) {
            self.m
                .meter
                .tick((all.len() + self.pattern_bounds.len()) as u64);
            let terms = self.m.terms;
            let naming = (all.iter()).filter(|&&l| terms.level_pairs(l).any(|it| it.0 == p));
            let itself = |&&l: &&Level| terms.level_pairs(l).any(|it| it == (p, 0));
            let first = naming.clone().find(itself);
            let Some(&join) = first.filter(|&&l| terms.atom(l).is_none()) else {
                continue;
            };
            let rest = Vec::from_iter(terms.level_pairs(join).filter(|&it| it != (p, 0)));
            let known =
                |it: &(u32, u64)| it.0 != p && (it.0 < FIRST_BLANK || !self.m.level_is_open(it.0));
            let alone = rest.iter().all(known)
                && (naming.into_iter()).all(|&l| self.level_with(l, &[(p, join)]) == l);
            if alone && self.pattern_bounds.iter().all(|it| it.0 != p) {
                let least = self.m.level(terms.level_constant(join), rest);
                self.pattern_bounds.push((p, least));
            }
        }
    }

    /// The term at blanks of the task, which are made once.
    pub fn opened(&mut self, it: &Read) -> Opened {
        let key = (it.text, it.first, it.first_level);
        if let Some(known) = self.opened.iter().find(|known| known.0 == key) {
            return known.1.clone();
        }
        let new = self.at_new_blanks(it);
        if !(new.blanks.is_empty() && new.levels.is_empty()) {
            self.opened.push((key, new.clone()));
        }
        new
    }

    fn at_new_blanks(&mut self, it: &Read) -> Opened {
        let at = self.tree.at(it.text);
        let levels =
            Vec::from_iter((0..it.levels).map(|_| self.solver.level(self.m, self.looks, at)));
        let (mut blanks, mut terms) = (Vec::new(), Vec::new());
        let put = |tc: &mut Self, t: Tm, terms: &[Tm]| {
            let t = tc.at_levels(t, &levels);
            tc.m.put_for(t, tc.cx.depth, terms)
        };
        for &(ty, at, stands) in &it.blanks {
            let ty = put(self, ty, &terms);
            let ty = self.m.eval_in(self.cx.env, ty);
            let solvable = matches!(
                stands,
                For::Argument | For::Inner | For::Beneath | For::Instance
            );
            let (b, t, _) = (self.solver).blank(self.m, self.looks, (self.cx, ty), at, solvable);
            blanks.push((b, stands));
            terms.push(t);
        }
        let [term, ty] = [it.term, it.ty].map(|t| put(self, t, &terms));
        let term = if self.m.infers(term) {
            term
        } else {
            self.mk(Node::The(ty, term))
        };
        if !levels.is_empty() {
            self.note_bounds(term, &levels);
        }
        if !blanks.is_empty() || !levels.is_empty() {
            self.unsettled
                .push((it.text, blanks.clone(), levels.clone()));
        }
        self.numbers
            .extend(blanks.iter().map(|it| it.0).zip(it.first..));
        (self.level_numbers).extend(
            levels
                .iter()
                .filter_map(|&l| Some(self.m.terms.atom(l)?.0))
                .zip(it.first_level..),
        );
        Opened {
            text: it.text,
            term,
            ty: self.m.eval_in(self.cx.env, ty),
            blanks,
            levels,
            in_brackets: it.in_brackets.clone(),
        }
    }

    /// A definition's name read as a term: at blanks for its levels and for its leading implicit arguments.
    /// An instance whose type is known is looked up.
    /// None: it names no definition, or the core refuses it.
    pub fn named_opened(&mut self, text: TmId, head: &Head) -> Option<Opened> {
        let (d, at) = (self.definition(head)?.0, self.tree.at(text));
        let levels = Vec::from_iter(
            (0..self.own_levels(head)).map(|_| self.solver.level(self.m, self.looks, at)),
        );
        for (&l, k) in levels.iter().zip(head.levels.len() as u32..) {
            let p = self.m.terms.atom(l).expect("a new level").0;
            self.level_origins.push((p, (head.item, at, k)));
            if NAMED_LEVELS + self.level_origins.len() as u32 > antt_values::FIRST_BLANK {
                antt_values::limit::limit(antt_values::Limit::Ids)
            }
        }
        let mut term = self.def_at(head, d, &levels);
        let all = self.levels_of(head, &levels);
        for (j, &l) in levels
            .iter()
            .enumerate()
            .filter(|&(j, &l)| all[head.levels.len() + j] != l)
        {
            let least = self.bound_at(head, &all, head.levels.len() + j);
            (self.pattern_bounds).extend(self.m.terms.atom(l).map(|it| it.0).zip(least));
        }
        let lv = antt_values::Lenv::new(self.m.levels(&all), self.cx.held());
        let mut ty = self.m.def_type(d, lv);
        for &arg in &head.args {
            let (arg, pi) = (self.m.later_in(self.cx.env, arg), self.m.force(ty));
            ty = self.m.pi_cod(pi, arg);
        }
        let marks =
            &self.row(head).telescope[head.args.len().min(self.row(head).telescope.len())..];
        let (leading, mut blanks) = (
            marks.iter().take_while(|it| it.is_some()).count(),
            Vec::new(),
        );
        for mark in marks[..leading].iter().flatten() {
            let pi = self.m.force(ty);
            let dom = self.m.pi_dom(pi);
            let found = mark.instance.then(|| self.look_up(self.cx, dom)).flatten();
            let wanted = mark.instance && found.is_none() && self.m.first_open(dom).is_none();
            (!wanted || self.around.is_a_term(text)).then_some(())?;
            let (t, v) = match found {
                Some(v) => (self.m.quote(self.cx, v), v),
                None => {
                    let (b, t, v) = self.blank(dom, at);
                    let (origin, binder) = (
                        &mut self.origins.last_mut().expect("just made").1,
                        self.m.name(&mark.name),
                    );
                    origin.extend([
                        ("head", Part::Item(head.item)),
                        ("binder", Part::Name(binder)),
                        ("instance", Part::Flag(mark.instance)),
                    ]);
                    blanks.push((
                        b,
                        if mark.instance {
                            For::Instance
                        } else {
                            For::Argument
                        },
                    ));
                    (t, v)
                }
            };
            (term, ty) = (self.app(term, &[t]), self.m.pi_cod(pi, v));
        }
        if self.around.hovers() {
            self.read_as.push((text, leading as u32, term, ty));
        }
        let in_brackets =
            (marks[leading..].iter()).map(|it| it.as_ref().is_some_and(|it| it.instance));
        Some(Opened {
            text,
            term,
            ty,
            blanks,
            levels,
            in_brackets: in_brackets.collect(),
        })
    }

    /// If the entry is a point constructor, be it under lets, that is read with no type of its own: its name, its data type, and how many
    /// explicit fields it lacks. It is so read if it is given all its explicit fields, or none, with no implicit field after an explicit
    /// one and none in `⦃ ⦄`.
    pub fn a_plain_point(&mut self, mut text: TmId, mut term: Tm) -> Option<(TmId, Item, usize)> {
        while let syntax::Tm::Let { body, .. } = self.tree[text] {
            text = body;
        }
        let mut given = 0;
        while let syntax::Tm::App(head, args) = self.tree[text] {
            let explicit = |it: &&syntax::Arg| matches!(it.kind, syntax::ArgKind::Explicit(_));
            (text, given) = (
                head,
                given + self.tree[args].iter().filter(explicit).count(),
            );
        }
        while let Node::Let(.., it) | Node::The(_, it) | Node::App(it, _) = self.m.node(term) {
            term = it;
        }
        let end = self.m.node(self.m.terms.lams(term).1);
        let (syntax::Tm::Con(all), Node::Con(c, _)) = (self.tree[text], end) else {
            return None;
        };
        let mut rows = self.tree[all].iter().map(|&it| self.looks.row(it));
        let row = rows
            .find(|it| matches!(it.kernel, Kernel::Con(k) if self.m.con_id(k.data, k.con) == c))?;
        let (Kind::Con { sort }, fields) = (row.kind, &row.telescope) else {
            return None;
        };
        let a_function = (fields.iter().skip_while(|it| it.is_some())).any(Option::is_some)
            || fields.iter().flatten().any(|it| it.instance);
        let explicit = fields.iter().filter(|it| it.is_none()).count();
        (given >= explicit || given == 0 && !a_function)
            .then(|| (text, sort, explicit - given.min(explicit)))
    }

    /// Whether the entry is applied as a rule. One of [`Tc::a_plain_point`] is only if it leaves an argument or a level to find; if it
    /// lacks fields, what the blocks around pass to its bare name does not count as that.
    pub fn is_a_rule(&mut self, it: &Read, f: &Function) -> bool {
        let Some((name, sort, lacks)) = self.a_plain_point(it.text, it.term) else {
            return true;
        };
        let whole = lacks > 0 && self.tree.marks(name).has(syntax::Marks::WHOLE_PATH);
        let shared = (self.looks.row(sort)).shared_with(&self.looks.around().blocks);
        let (levels, params) = shared.filter(|_| whole).unwrap_or_default();
        let (under, end) = self.under_its_arguments(self.cx, f.ty, &[]);
        let end = self.m.force(end);
        let View::Data(.., args) = self.m.view(end) else {
            return true;
        };
        let args = Vec::from_iter(args.iter().take(params as usize).map(|x| self.m.force(x)));
        let passed =
            |&k: &u32| (args.iter()).any(|&x| matches!(self.m.view(x), View::Var(l) if l == k));
        let takes = (self.cx.depth..under.depth).filter(|k| !passed(k)).count();
        let at = self.m.levels_at(end);
        let at = Vec::from_iter(
            self.m
                .terms
                .levels(at)
                .iter()
                .copied()
                .take(levels as usize),
        );
        takes > lacks || (f.levels.iter()).any(|&p| !at.contains(&self.m.level_param(p)))
    }

    /// The heads of a bare name that is given nothing here.
    pub(crate) fn plain_heads(&self, text: TmId) -> Vec<Head> {
        let plain = |&item: &Item| Head {
            item,
            levels: Vec::new(),
            args: Vec::new(),
        };
        match &self.tree[text] {
            syntax::Tm::Global(item, _) | syntax::Tm::FromOutside(item) => vec![plain(item)],
            syntax::Tm::Con(all) => self.tree[*all].iter().map(plain).collect(),
            _ => Vec::new(),
        }
    }

    /// The name of an entry of the context, or `_`.
    pub fn name_at(&self, level: u32) -> Name {
        self.names.get(level as usize).copied().unwrap_or(Name(0))
    }
}
