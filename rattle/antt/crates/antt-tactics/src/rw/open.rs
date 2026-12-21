// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The unknowns of an entry as variables of a match: which they are, how notes are tested, and how they are solved. `cc` shares all this.

use super::head::implicit_name;
use crate::list::Opened;
use crate::matcher::{Binds, Key, Var};
use crate::motive::Pattern;
use crate::{Res, Tc};
use antt_tree::call::For;
use antt_tree::syntax::{self, ArgKind, TmId};
use antt_values::term::Terms;
use antt_values::{BlankId, Cx, FIRST_BLANK, Level, Node, Open as Is, Set, Tm, Val};

/// An unknown of an entry.
#[derive(Clone, Copy)]
pub struct Open {
    pub blank: BlankId,
    /// what a note is unified with; a blank that came from outside is applied to the variables over which it was made
    pub val: Val,
    /// the same for the matcher
    pub var: Var,
    /// how the text came by it
    pub stands: For,
}

impl Open {
    pub fn is_an_instance(&self) -> bool {
        matches!(self.stands, For::Instance | For::OwnInstance)
    }
}

/// The entry's blanks that have this mark and are unsolved.
pub fn marked(tc: &Tc, entry: &Opened, so: For) -> Vec<BlankId> {
    let open = |it: &&(BlankId, For)| it.1 == so && tc.m.solution(it.0).is_none();
    Vec::from_iter(entry.blanks.iter().filter(open).map(|it| it.0))
}

/// The blank was made by the task, and did not come from outside the call.
pub fn is_own(tc: &Tc, b: BlankId) -> bool {
    b.0 as usize >= tc.open.len()
}

/// The blank on which the term's eliminations stand, if it is one.
pub fn blank_at_the_head(tc: &Tc, mut t: Tm) -> Option<BlankId> {
    loop {
        t = match tc.m.node(t) {
            Node::The(_, it) => it,
            Node::Blank(b) => return Some(b),
            _ => tc.m.terms.eliminated(t)?,
        };
    }
}

/// Calls [`Tc::settle`], which is costly, only if it can tell something: a text of the entry is unfinished, or some of its levels are known
/// and some are not.
pub fn settle(tc: &mut Tc, entry: &Opened, last: bool) -> Res {
    let waits = |it: &(BlankId, For)| waits(it.1) && tc.m.solution(it.0).is_none();
    let mut comes = entry.blanks.iter().any(waits);
    if !comes {
        let mut open = entry.levels.iter().map(|&l| {
            let l = tc.m.solved_level(l);
            tc.m.terms.has_blank(l)
        });
        comes = open.next().is_some_and(|first| open.any(|it| it != first));
    }
    if comes {
        tc.settle(entry, last)
    } else {
        Ok(())
    }
}

/// It stands for a text that the core has yet to finish.
fn waits(it: For) -> bool {
    matches!(it, For::Check | For::Recursion | For::Guard)
}

pub trait Opens {
    /// The unsolved blanks that the value shows when solutions and `let`s are written out, from left to right and without repeats.
    fn open_blanks(&mut self, v: Val) -> Vec<BlankId>;

    /// The unknowns of `entry`, in the order in which `term` writes them; `term` may apply the entry to blanks that the tactic has made.
    /// Parts that a comparison has split off, and what lies under a binder, count only if one of `sought` shows them.
    fn left_open(&mut self, term: Tm, entry: &Opened, sought: &[Val]) -> Vec<Open>;

    /// The pattern over these unknowns and the unsolved levels of `term`.
    fn pattern_of(&mut self, vars: &[Open], term: Tm) -> Pattern;

    /// Whether each note is of its variable's type, which has to be closed by the notes. With `looks_up`, instance arguments that lack a
    /// note get what a look-up finds. It solves nothing.
    fn noted_well(&mut self, cx: Cx, over: &Pattern, noted: &mut Binds, looks_up: bool) -> bool;

    /// Solves the levels that have a bound, and then `vars` in turn, passing over notes that wait. It stops at the first note that is
    /// refused, and gives that; nothing is undone.
    fn commit(&mut self, vars: &[Open], noted: &Binds) -> Result<(), (BlankId, Val)>;

    /// Solves the noted levels that are unsolved in `t`.
    fn commit_levels(&mut self, t: Tm, noted: &[(u32, Level)]);

    /// Solves the noted levels that the types of `vars` write inside a join, where unification could not.
    fn commit_joined(&mut self, vars: &[Open], noted: &Binds);

    /// The unknown from outside, holes apart, whose solution may change the value; and a value that shows it. An argument is
    /// preferred to other unknowns; if its type hangs on another one from outside, that is given, down to the root.
    fn hangs_on(&mut self, v: Val) -> Option<(Result<BlankId, u32>, Val)>;
}

impl Opens for Tc<'_, '_> {
    fn open_blanks(&mut self, v: Val) -> Vec<BlankId> {
        if self.m.open_in(v) != Is::Terms {
            return Vec::new();
        }
        let (t, mut all, mut met) = (self.without_lets(self.cx, v), Vec::new(), Set::default());
        self.m.open_blanks_of(t, &mut all);
        all.retain(|&b| met.insert(b));
        all
    }

    fn left_open(&mut self, term: Tm, entry: &Opened, sought: &[Val]) -> Vec<Open> {
        if self.m.open_blanks()[0] == 0 {
            return Vec::new();
        }
        let shown = Vec::from_iter(sought.iter().flat_map(|&v| self.open_blanks(v)));
        let args = self.m.terms.applied(term).1;
        let applied_to = args.iter().filter_map(|&t| as_a_blank(self, t)).collect();
        let mut it = Left {
            entry,
            shown: &shown,
            applied_to,
            found: Vec::new(),
            met: Set::default(),
        };
        let head = blank_at_the_head(self, term);
        it.reads(self, term);
        // (the term hides the arguments of a waiting recursive call or head; only its type may show them)
        let hides =
            |it: &Open| it.stands == For::Recursion || waits(it.stands) && head == Some(it.blank);
        if let Some(first) = it.found.iter().position(hides) {
            let after = it.found.split_off(first);
            for other in entry.blanks.iter().filter(|it| it.0 != after[0].blank) {
                it.takes(self, other.0);
            }
            let ty = self.without_lets(self.cx, after[0].var.ty);
            it.met.clear();
            it.reads(self, ty);
            for later in after {
                it.found.extend((!it.has(later.blank)).then_some(later));
            }
        }
        let written = std::mem::take(&mut it.found);
        let own = entry.blanks.iter().map(|it| it.0);
        for b in own
            .filter(|b| shown.contains(b))
            .chain(shown.iter().copied())
        {
            if matches!(it.mark(self, b), Some(For::Argument | For::Inner))
                && written.iter().all(|it| it.blank != b)
            {
                it.takes(self, b);
            }
        }
        [it.found, written].concat()
    }

    fn pattern_of(&mut self, vars: &[Open], term: Tm) -> Pattern {
        let marked = |it: &&Open| it.is_an_instance();
        Pattern {
            terms: vars.iter().map(|it| it.var).collect(),
            levels: open_levels(self, term),
            in_brackets: vars.iter().filter(marked).map(|it| it.var.key).collect(),
            ..Pattern::default()
        }
    }

    fn noted_well(&mut self, cx: Cx, over: &Pattern, noted: &mut Binds, looks_up: bool) -> bool {
        let wanted = |it: &&Var| {
            noted.of(it.key).is_some() || looks_up && over.in_brackets.contains(&it.key)
        };
        // (a type is computed at notes that have been held, so one that names a later variable has a later turn)
        let (mut todo, mut held) = (Vec::from_iter(over.terms.iter().filter(wanted)), Vec::new());
        loop {
            let (before, mut later) = (held.len(), Vec::new());
            for var in todo {
                let ty = self.noted_in(cx, var.ty, over, &held, &noted.levels);
                if self.is_open(cx, ty) {
                    later.push(var);
                    continue;
                }
                let typed = self.is_a_sort(cx, ty, over);
                match noted.of(var.key) {
                    Some(it) if typed && self.held(cx, it, ty) => held.push((var.key, it)),
                    Some(_) => return false,
                    None => {
                        let found = typed.then(|| self.look_up(cx, ty)).flatten();
                        let found = found.map(|it| (var.key, it));
                        noted.terms.extend(found);
                        held.extend(found);
                    }
                }
            }
            if later.is_empty() || held.len() == before {
                return later.iter().all(|it| noted.of(it.key).is_none());
            }
            todo = later;
        }
    }

    fn commit(&mut self, vars: &[Open], noted: &Binds) -> Result<(), (BlankId, Val)> {
        for &(p, l) in &noted.levels {
            if self.has_a_bound(p) {
                give(self, p, l);
            }
        }
        for it in vars {
            if let Some(note) = noted.of(it.var.key)
                && !noted.waiting.contains(&it.var.key)
                && self.m.solution(it.blank).is_none()
                && !self.unify(Some(it.var.ty), it.val, note)
            {
                return Err((it.blank, note));
            }
        }
        Ok(())
    }

    fn commit_levels(&mut self, t: Tm, noted: &[(u32, Level)]) {
        if noted.iter().any(|it| is_wanted(self, it.0)) {
            let open = open_levels(self, t);
            for &(p, l) in noted.iter().filter(|it| open.contains(&it.0)) {
                give(self, p, l);
            }
        }
    }

    fn commit_joined(&mut self, vars: &[Open], noted: &Binds) {
        if !noted.levels.iter().any(|it| is_wanted(self, it.0)) {
            return;
        }
        let (mut all, mut met) = (Vec::new(), Set::default());
        for it in vars {
            if self.m.open_in(it.var.ty) != Is::Nothing {
                let (ty, terms) = (self.m.quote(self.cx, it.var.ty), self.m.terms);
                antt_values::data::any_node(terms, ty, &mut met, |node| {
                    all.extend(levels_of(terms, node));
                    false
                });
            }
        }
        let mut joined = Vec::new();
        for l in all {
            let l = self.m.solved_level(l);
            if self.m.terms.atom(l).is_none() {
                joined.extend(self.m.terms.level_pairs(l).map(|it| it.0));
            }
        }
        for &(p, l) in noted.levels.iter().filter(|it| joined.contains(&it.0)) {
            give(self, p, l);
        }
    }

    fn hangs_on(&mut self, v: Val) -> Option<(Result<BlankId, u32>, Val)> {
        let mut root = from_outside(self, self.cx, v)?;
        // (a blank's type names only earlier blanks, so this ends)
        while let Ok(b) = root {
            let (mut cx, mut ty) = (self.cx, self.m.row(b).ty);
            for _ in 0..self.open[b.0 as usize].arity {
                let pi = self.m.force(ty);
                let (dom, x);
                dom = self.m.pi_dom(pi);
                (cx, x) = self.m.assume(cx, dom);
                ty = self.m.pi_cod(pi, x);
            }
            match from_outside(self, cx, ty) {
                Some(deeper @ Ok(_)) => root = deeper,
                _ => break,
            }
        }
        let shown = match root {
            Ok(b) => self.m.row(b).own_value(),
            Err(p) => {
                let l = self.m.level_param(p);
                self.m.universe_at(l)
            }
        };
        Some((root, shown))
    }
}

/// What `left_open` has gathered.
struct Left<'x> {
    entry: &'x Opened,
    /// the blanks in the values that will be matched
    shown: &'x [BlankId],
    /// those to which the term is applied
    applied_to: Vec<BlankId>,
    found: Vec<Open>,
    met: Set<(Tm, u32)>,
}

impl Left<'_> {
    /// The blank's mark in this entry. One that the text did not make is an `Argument` if the term is applied to it, else `Inner`; one from
    /// outside or of another text has none.
    fn mark(&self, tc: &Tc, b: BlankId) -> Option<For> {
        match self.entry.blanks.iter().find(|it| it.0 == b) {
            Some(it) => Some(it.1),
            None if !is_own(tc, b) => None,
            None if self.applied_to.contains(&b) => Some(For::Argument),
            None => tc.numbers.iter().all(|it| it.0 != b).then_some(For::Inner),
        }
    }

    fn has(&self, b: BlankId) -> bool {
        self.found.iter().any(|it| it.blank == b)
    }

    fn takes(&mut self, tc: &Tc, blank: BlankId) {
        let Some(stands) = self.mark(tc, blank) else {
            return;
        };
        let sought = match stands {
            For::Beneath => false,
            For::Inner => self.shown.contains(&blank),
            _ => true,
        };
        if sought && tc.m.solution(blank).is_none() && tc.is_of_the_call(blank) && !self.has(blank)
        {
            let (row, key) = (tc.m.row(blank), Key::Blank(blank));
            let (val, ty) = (row.own_value(), row.ty);
            let var = Var { key, own: 0, ty };
            self.found.push(Open {
                blank,
                val,
                var,
                stands,
            });
        }
    }

    /// A blank from outside at `args`, terms of `cx` under so many binders.
    fn takes_from_outside(&mut self, tc: &mut Tc, blank: BlankId, args: &[Tm], at: (Cx, u32)) {
        let (it, (cx, under)) = (&tc.open[blank.0 as usize], at);
        let own = matches!(
            it.stands,
            For::OwnArgument | For::OwnInstance | For::OwnHole
        );
        let Some(args) = args
            .get(..it.arity as usize)
            .filter(|_| own && !self.has(blank))
        else {
            return;
        };
        let bound = under + cx.depth.saturating_sub(tc.cx.depth);
        if args.iter().any(|&x| tc.m.terms.mentions(x, 0, bound)) {
            return;
        }
        let (mut val, mut ty) = (tc.m.row(blank).own_value(), tc.m.row(blank).ty);
        let unseen = vec![Val::DEAD; under as usize];
        for &x in args {
            let (x, pi) = (tc.m.eval_with(cx.env, &unseen, x), tc.m.force(ty));
            (val, ty) = (tc.m.app(val, x), tc.m.pi_cod(pi, x));
        }
        let (key, own) = (Key::Blank(blank), it.arity);
        self.found.push(Open {
            blank,
            val,
            var: Var { key, own, ty },
            stands: it.stands,
        });
    }

    /// The open blanks of a term of the call's context, from left to right.
    fn reads(&mut self, tc: &mut Tc, term: Tm) {
        let mut todo = vec![(term, tc.cx, 0)];
        while let Some((t, cx, under)) = todo.pop() {
            if tc.m.open_in_term(t) != Is::Terms || !self.met.insert((t, cx.depth + under)) {
                continue;
            }
            tc.m.tick();
            let (head, args) = tc.m.terms.applied(t);
            let from = todo.len();
            match tc.m.node(head) {
                Node::Blank(b) => match tc.m.solution(b) {
                    Some(v) => {
                        let cx = tc.m.row(b).cx;
                        todo.push((tc.m.quote(cx, v), cx, 0));
                    }
                    None if !is_own(tc, b) => {
                        self.takes_from_outside(tc, b, &args, (cx, under));
                    }
                    None => self.takes(tc, b),
                },
                Node::Moved(inner, at) => todo.push((tc.m.instantiate(inner, at), cx, under)),
                _ => todo.extend(tc.m.terms.kids(head).map(|it| (it.0, cx, under + it.1))),
            }
            for (k, &x) in args.iter().enumerate() {
                if !self.was_found_in_part(tc, head, k, x) {
                    todo.push((x, cx, under));
                }
            }
            todo[from..].reverse();
        }
    }

    /// Argument `k` of a definition is implicit, the text leaves it out, and a comparison has found a term with blanks for it.
    fn was_found_in_part(&self, tc: &mut Tc, head: Tm, k: usize, x: Tm) -> bool {
        is_in_part(tc, x)
            && implicit_name(tc, head, k).is_some_and(|it| !gives_by_name(tc, self.entry.text, it))
    }
}

/// Whether the text gives some argument by this name, whatever the head: at its own application, or at one that is nested in arguments.
fn gives_by_name(tc: &Tc, text: TmId, name: &str) -> bool {
    let (tree, mut todo) = (tc.tree, vec![text]);
    while let Some(t) = todo.pop() {
        let syntax::Tm::App(_, args) = tree[t] else {
            continue;
        };
        for it in &tree[args] {
            match it.kind {
                ArgKind::Named(label, _) if tree.name(label.label.name) == name => return true,
                ArgKind::Named(_, t) | ArgKind::Explicit(t) => todo.push(t),
                ArgKind::Levels(_) => {}
            }
        }
    }
    false
}

/// It holds blanks, and no blank heads it.
pub fn is_in_part(tc: &Tc, t: Tm) -> bool {
    tc.m.terms.hole(t) && as_a_blank(tc, tc.m.terms.head_of(t)).is_none()
}

pub fn as_a_blank(tc: &Tc, t: Tm) -> Option<BlankId> {
    match tc.m.node(t) {
        Node::Blank(b) => Some(b),
        _ => None,
    }
}

fn levels_of<'h>(terms: &'h Terms, node: Node) -> impl Iterator<Item = Level> + 'h {
    let (one, all) = match node {
        Node::Type(l) => (Some(l), &[][..]),
        Node::Def(_, ls)
        | Node::Record(_, ls)
        | Node::PathCon(_, ls)
        | Node::Data(_, _, ls)
        | Node::Elim(_, _, ls, ..) => (None, terms.levels(ls)),
        _ => (None, &[][..]),
    };
    one.into_iter().chain(all.iter().copied())
}

/// The levels of the task's own that are open in the term, each once.
fn open_levels(tc: &mut Tc, t: Tm) -> Vec<u32> {
    if tc.m.open_blanks()[1] == 0 {
        return Vec::new();
    }
    let (mut open, mut all) = (Vec::new(), Vec::new());
    (tc.m).every_open_in_term(t, &mut Set::default(), &mut open);
    for p in open.into_iter().filter_map(Result::err) {
        if is_wanted(tc, p) && !all.contains(&p) {
            all.push(p);
        }
    }
    all
}

/// An open level that the task may solve.
fn is_wanted(tc: &Tc, p: u32) -> bool {
    p >= FIRST_BLANK + tc.outside.1 && tc.m.level_is_open(p)
}

/// The level gets its note. If that fails it stays open, and is refused as such.
fn give(tc: &mut Tc, p: u32, l: Level) {
    if is_wanted(tc, p) {
        let own = tc.m.level_param(p);
        let [a, b] = [own, l].map(|l| tc.m.universe_at(l));
        _ = tc.unify(None, a, b);
    }
}

/// What is open in the value as `quote` writes it, which hides what a `let` that it names binds, and comes from outside the call: an argument, else another blank, else a level.
fn from_outside(tc: &mut Tc, cx: Cx, v: Val) -> Option<Result<BlankId, u32>> {
    if tc.open.is_empty() && tc.outside.1 == 0 || tc.m.open_in(v) == Is::Nothing {
        return None;
    }
    let (t, mut all) = (tc.m.quote(cx, v), Vec::new());
    (tc.m).every_open_in_term(t, &mut Set::default(), &mut all);
    let rank = |it: &Result<BlankId, u32>| match *it {
        Ok(b) => match tc.open.get(b.0 as usize)?.stands {
            it if it.is_a_hole() => None,
            For::Argument | For::OwnArgument => Some(0),
            _ => Some(1),
        },
        Err(p) => (p < FIRST_BLANK + tc.outside.1).then_some(2),
    };
    let ranked = all.into_iter().filter_map(|it| Some((rank(&it)?, it)));
    ranked.min_by_key(|it| it.0).map(|it| it.1)
}
