// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call's list as equations, givens, facts and definitions to open (s4 §4.13), and the state that rewriting and the search for side
//! conditions share. `simp`, `search`, `hlevel`, `assumption` and `rw` read their lists here.

mod copies;
mod entries;
mod equations;

pub use equations::{Equation, Equations, Gives, Round};

use crate::lemma::{Arg, Lemma, open_of};
use crate::list::{Entry, Function, Head};
use crate::matcher::{Binds, Heads, HeldBack, Var, Vars};
use crate::no::{Class, No, Part, Res};
use crate::tc::Tc;
use antt_tree::finding::Kind;
use antt_tree::rows::Kernel;
use antt_tree::syntax::TmId;
use antt_tree::{Item, Place};
use antt_values::{Cx, DefId, Level, Name, Subst, Val, View};
use std::cell::{Cell, OnceCell};
use std::rc::Rc;

/// How many lemmas deep the search for one side condition goes, and how many fits it makes.
pub const HEIGHT: u32 = 3;
pub const FITS: u32 = 200;
/// How far a match or a walk that is under way may run past [`Rules::give_up_at`], in steps.
pub const PAST_THE_COUNT: u64 = 250_000;

/// An entry of the list, in which sets have given way to their members. The fields named `entry` count among these.
#[derive(Clone)]
pub struct Listed {
    /// the text, `←` included
    pub whole: TmId,
    /// the set that brought it, as the list writes that; none if the list writes the entry itself
    pub by: Option<TmId>,
    /// what it names, if it is a bare name
    item: Option<Item>,
}

impl Listed {
    pub fn written(&self) -> Part {
        quoted(self.whole)
    }

    /// As a finding's `Entry`.
    pub fn part(&self) -> Part {
        Part::Row(vec![
            ("written", self.written()),
            ("item", self.item.map_or(Part::Absent, Part::Item)),
            ("brought_by", self.by.map_or(Part::Absent, quoted)),
        ])
    }
}

/// What a message shows of a text of the list: 60 bytes at most.
pub fn quoted(text: TmId) -> Part {
    Part::Clipped(Part::Text(text).into(), 60)
}

/// A lemma as it is listed, before givens have settled any argument.
#[derive(Clone)]
pub struct Unopened {
    pub lemma: Lemma,
    pub entry: usize,
    /// marked `←`
    pub back: bool,
    pub ty: Val,
    /// these two are those of [`Function`]
    pub levels: Rc<[u32]>,
    pub in_brackets: Rc<[bool]>,
    pub taken: Taken,
}

/// What a lemma is taken for. `given`: where it stands among the givens, if it is one as well.
#[derive(Clone, Copy, PartialEq)]
pub enum Taken {
    /// `proves`: a round of ↔ steps may put `Unit` for its statement
    Fact { given: Option<usize>, proves: bool },
    /// by a path or by `↔`
    Equation { given: Option<usize> },
}

impl Unopened {
    pub fn new(lemma: Lemma, it: &Function, entry: usize, back: bool, taken: Taken) -> Unopened {
        Unopened {
            lemma,
            entry,
            back,
            ty: it.ty,
            levels: it.levels[..].into(),
            in_brackets: it.in_brackets[..].into(),
            taken,
        }
    }
}

/// A lemma at one choice of givens for its arguments at declared record types, the other arguments open.
#[derive(Clone)]
pub struct Copied {
    pub lemma: Lemma,
    pub entry: usize,
    /// the lemma's type
    pub whole: Val,
    pub in_brackets: Rc<[bool]>,
    pub levels: Rc<[u32]>,
    pub args: Vec<Arg>,
    /// those of `args` that are open
    pub open: Vec<Var>,
    /// What the givens tell of each argument: a value that has its type, or one that can be held to its type only at an instance.
    pub settled: Vec<Option<Val>>,
    pub proposed: Vec<Option<Val>>,
    pub settled_levels: Vec<(u32, Level)>,
    /// the givens that were chosen; of a fact that is a given, also itself
    pub settled_by: Vec<usize>,
    premise: Rc<Premise>,
}

/// Which arguments are premises. It is asked of the type outside all faces, since under one the type may take more arguments.
struct Premise {
    ty: Val,
    settled: Vec<Option<Val>>,
    known: OnceCell<Vec<bool>>,
}

impl Copied {
    /// What a match is to find.
    pub fn vars(&self, peels: bool) -> Vars<'_> {
        Vars::new(&self.open, &self.levels, peels)
    }

    /// For each argument, whether it is a premise. It is worked out once, for all clones.
    pub fn premise(&self, tc: &mut Tc) -> &[bool] {
        let it = &*self.premise;
        (it.known).get_or_init(|| tc.premises_of(&self.lemma, it.ty, &it.settled))
    }

    /// No given has told an argument.
    pub fn is_plain(&self) -> bool {
        (self.settled.iter().chain(&self.proposed)).all(Option::is_none)
    }

    /// What a part of the lemma's type shows of the arguments and levels, as it is written.
    pub fn shown_in(&self, tc: &mut Tc, part: Val) -> Binds {
        let (mut vars, mut shown) = (self.vars(false), Binds::default());
        vars.sides = true;
        tc.instance(tc.cx, vars, (part, part), &mut shown);
        shown
    }

    /// The lemma's levels in their order, if the match and the givens tell them all.
    pub fn levels_by(&self, tc: &mut Tc, cx: Cx, noted: &Binds) -> Option<Vec<Level>> {
        let found = noted.levels_at_last(tc, cx, self.whole, &self.levels, &self.settled_levels);
        let one = |p: &u32| found.iter().find(|it| it.0 == *p).map(|it| it.1);
        self.levels.iter().map(one).collect()
    }

    /// Whether it, or one of these values over its arguments, is another under the face.
    fn moves(&self, tc: &mut Tc, face: Subst, over: &[Val]) -> bool {
        let arg = |it: &Arg| match *it {
            Arg::Open(var) => var.ty,
            Arg::Settled(v) => v,
        };
        let told = self.proposed.iter().flatten().chain(over).copied();
        let mut all = (self.args.iter().map(arg)).chain(told).chain([self.whole]);
        all.any(|v| tc.m.subst(v, face) != v)
    }

    fn under(&self, tc: &mut Tc, face: Subst) -> Copied {
        let (mut it, m) = (self.clone(), &mut *tc.m);
        it.whole = m.subst(it.whole, face);
        for arg in &mut it.args {
            match arg {
                Arg::Open(var) => var.ty = m.subst(var.ty, face),
                Arg::Settled(v) => *v = m.subst(*v, face),
            }
        }
        for v in it.settled.iter_mut().chain(&mut it.proposed).flatten() {
            *v = m.subst(*v, face);
        }
        it.open = open_of(&it.args);
        it
    }
}

/// The value, or the λ to which it folds, so that no redex is written around that.
pub fn bare_lambda(tc: &mut Tc, v: Val) -> Val {
    let folded = tc.fold(v);
    match tc.m.view(folded) {
        View::Lam(..) => folded,
        _ => v,
    }
}

/// A lemma for the search.
#[derive(Clone)]
pub struct Fact {
    pub of: Copied,
    /// what the type ends in, over `of.open`
    pub proves: Val,
    /// it has been fitted to some goal
    pub fitted: Rc<Cell<bool>>,
    heads: Rc<OnceCell<Option<Heads>>>,
}

impl Fact {
    /// Those of `proves`, kept once they are known.
    pub fn heads(&self, tc: &mut Tc) -> Option<&Heads> {
        let within = || tc.heads_within(Some(&self.of.open), self.proves);
        self.heads.get_or_init(within).as_ref()
    }
}

/// A value of the call's context that may fill an argument of its type.
#[derive(Clone)]
pub struct Given {
    pub val: Val,
    pub ty: Val,
    /// none if a tactic has added it to those that are listed
    pub entry: Option<usize>,
    /// it is used by a round or a proof that stands
    pub filled: Rc<Cell<bool>>,
    /// of a variable, its level
    pub variable: Option<u32>,
}

impl Given {
    pub fn new(val: Val, ty: Val, entry: Option<usize>) -> Given {
        Given {
            val,
            ty,
            entry,
            filled: Rc::default(),
            variable: None,
        }
    }
}

#[derive(Clone, Default)]
pub struct Lists {
    pub equations: Rc<Equations>,
    pub givens: Vec<Given>,
    pub facts: Rc<[Fact]>,
}

impl Lists {
    /// The lists under a face. All keep their numbers, and share `fitted` and `filled` with these.
    pub fn under(&self, tc: &mut Tc, face: Subst) -> Lists {
        let given = |it: &Given| Given {
            val: tc.m.subst(it.val, face),
            ty: tc.m.subst(it.ty, face),
            ..it.clone()
        };
        let mut lists = Lists {
            equations: self.equations.clone(),
            givens: self.givens.iter().map(given).collect(),
            facts: self.facts.clone(),
        };
        let moves = |it: &Equation| it.of.moves(tc, face, &[it.from, it.to, it.ty]);
        if self.equations.iter().any(moves) {
            let equations = Vec::from_iter(self.equations.iter().map(|it| it.under(tc, face)));
            lists.equations = Rc::new(Equations::new(tc, equations));
        }
        if !(self.facts.iter()).any(|it| it.of.moves(tc, face, &[it.proves])) {
            return lists;
        }
        let fact = |it: &Fact| {
            let proves = tc.m.subst(it.proves, face);
            let heads = (proves == it.proves).then(|| it.heads.clone());
            Fact {
                of: it.of.under(tc, face),
                proves,
                fitted: it.fitted.clone(),
                heads: heads.unwrap_or_default(),
            }
        };
        lists.facts = self.facts.iter().map(fact).collect();
        lists
    }
}

#[derive(Default)]
pub struct Entries {
    pub givens: Vec<Given>,
    pub facts: Vec<Fact>,
    pub listed: Vec<Listed>,
    /// these two for `simp` alone, which has at least one equation
    pub equations: Vec<Equation>,
    pub opened: Vec<DefId>,
    /// one for each of `listed`
    pub roles: Vec<Role>,
}

/// What notes, refusals and the hover have to know of an entry.
#[derive(Default)]
pub struct Role {
    /// the earlier entry that is the same and stands for this one, or this one
    pub first: usize,
    /// the list itself writes it, here or further on
    pub written: bool,
    /// of a bare name: what it names
    pub heads: Vec<Head>,
    /// it names a definition, or a `where` function, that is opened
    pub opens: Option<DefId>,
    /// it names a definition that cannot be opened here: the refusal of [`ReadsRules::to_open`]
    pub shut: Option<Box<No>>,
    /// the bare name of a `where` function that ends in `A ↔ B`
    pub a_where_pair: bool,
}

/// What has served: for each equation whether it was applied, for each given whether it was used.
pub type Marks = (Vec<bool>, Vec<bool>);

/// The lists, with what rounds and searches that call one another have to share.
pub struct Rules {
    /// At a place under a face that assumes something of the call's context, these are the lists under that face.
    pub has: Lists,
    pub listed: Rc<[Listed]>,
    /// a stack of the givens that the proof or instance under way uses
    pub tried: Vec<usize>,
    /// the height and the fits that the side condition under way has left, and whether the fits have run out
    pub left: (u32, u32),
    pub spent: bool,
    /// one for each side condition left unproved at a limit: `true` for the fits, `false` for the height, with the equation that asked
    pub cut: Vec<(bool, Option<usize>)>,
    /// a count of steps past which rounds return what they have, and whether it was passed
    pub give_up_at: u64,
    pub gave_up: bool,
    /// the places at fault in a line were not sorted out, for want of steps before `give_up_at`
    pub cut_at_the_count: bool,
    /// The rounds are those of `search`, which bounds their number and bars equations.
    pub rewrites: bool,
    pub most_rounds: usize,
    pub barred: Vec<usize>,
    /// these two as `fired` and `late` of `LooksUp`
    pub at_what_fired: Rc<HeldBack>,
    pub late: Option<Rc<HeldBack>>,
    /// the place in hand lies under a face
    pub under_a_face: bool,
    pub by_eta: crate::simp::ByEta,
    pub rounds: crate::simp::Rounds,
    pub kept: crate::simp::Kept,
    pub search: crate::search::State,
    /// the definitions whose calls a round opens
    pub opened: Rc<[DefId]>,
    /// for each equation, whether it is used by a round that stands
    pub applied: Vec<bool>,
    pub told: crate::simp::Told,
}

impl Rules {
    pub fn of(has: Lists, opened: Rc<[DefId]>, listed: Rc<[Listed]>) -> Rules {
        Rules {
            applied: vec![false; has.equations.len()],
            has,
            listed,
            tried: Vec::new(),
            left: (HEIGHT, FITS),
            spent: false,
            cut: Vec::new(),
            give_up_at: u64::MAX,
            gave_up: false,
            cut_at_the_count: false,
            rewrites: false,
            most_rounds: usize::MAX,
            barred: Vec::new(),
            at_what_fired: Rc::default(),
            late: None,
            under_a_face: false,
            by_eta: Default::default(),
            rounds: Default::default(),
            kept: Default::default(),
            search: Default::default(),
            opened,
            told: Default::default(),
        }
    }

    /// Puts these in the place of the equations, and forgets what was known of those.
    pub fn rewrite_by(&mut self, tc: &mut Tc, equations: Vec<Equation>) {
        self.applied = vec![false; equations.len()];
        self.has.equations = Rc::new(Equations::new(tc, equations));
        self.kept.forget_the_equations();
    }

    /// Whether late fits count. To ask marks them as wanted.
    pub fn reads_late(&self) -> bool {
        self.late.as_ref().is_none_or(|it| it.asked())
    }

    /// The count of steps at which a match or a walk stops in its course.
    pub fn breaks_off_at(&self) -> u64 {
        self.give_up_at.saturating_add(PAST_THE_COUNT)
    }

    pub fn gives_up(&mut self) {
        (self.gave_up, self.spent) = (true, true);
    }

    /// Pays `n` fits, or all that are left and sets `spent`. Whether the search may go on.
    pub fn counts(&mut self, n: u32) -> bool {
        self.spent |= self.left.1 < n;
        self.left.1 = self.left.1.saturating_sub(n);
        !self.spent
    }

    pub fn marks(&self) -> Marks {
        let filled = self.has.givens.iter().map(|it| it.filled.get());
        (self.applied.clone(), filled.collect())
    }

    pub fn put_marks(&mut self, (applied, filled): Marks) {
        self.applied = applied;
        (self.has.givens.iter().zip(filled)).for_each(|(it, was)| it.filled.set(was));
    }

    pub fn listed_as(&self, equation: usize) -> &Listed {
        &self.listed[self.has.equations[equation].of.entry]
    }

    /// The equation's entry, for a finding.
    pub fn entry(&self, equation: usize) -> Part {
        self.listed_as(equation).part()
    }
}

/// An entry whose type ends as an equation's does, and by which nothing can be rewritten.
pub struct NoEquation {
    pub entry: usize,
    pub why: Unfit,
}

#[derive(Clone, Copy)]
pub enum Unfit {
    /// the path type does not show both ends
    NoEnds,
    /// the type along the path is not constant
    LineVaries,
    /// The side to find is a bare argument. With a finding's `EntryIs`.
    Bare(&'static str),
    /// An argument that matching the side leaves unknown; `true` if the reading under binders would find it.
    Unshown(Name, bool),
}

/// Equations, facts, and the first equation that was passed over for its bare side.
type Opened = (Vec<Equation>, Vec<Fact>, Option<NoEquation>);

pub trait ReadsRules {
    /// The definition whose calls are opened for the name `d`; refused if `d` does not unfold here.
    fn to_open(&mut self, d: DefId, at: Place) -> Res<DefId>;
    /// Reads a list: for `simp`, or, with `kept`, for a search, which has no equation until it hands `kept` to `equations_of`.
    /// `at_need`: a premise at a declared record type stays open, if the conclusion shows all that its type shows.
    fn entries(
        &mut self,
        items: &[&Entry],
        at: Place,
        at_need: bool,
        kept: Option<&mut Vec<Unopened>>,
    ) -> Res<Entries>;
    /// Hands the entry to the kernel by itself, since it may not stand in the answer.
    fn goes_to_the_kernel(&mut self, text: TmId, f: &Function);
    /// The copies of each lemma over the givens, in the order of `heads`.
    fn opened_all(
        &mut self,
        heads: Vec<Unopened>,
        givens: &[Given],
        at_need: bool,
    ) -> Result<Opened, NoEquation>;
    /// The equations by which `search` rewrites; and, with their marks, the entries that end in a path, cannot serve, and are owed to no set.
    fn equations_of(
        &mut self,
        kept: Vec<Unopened>,
        rules: &Rules,
    ) -> (Vec<Equation>, Vec<(NoEquation, bool)>);
}

impl ReadsRules for Tc<'_, '_> {
    fn to_open(&mut self, d: DefId, at: Place) -> Res<DefId> {
        if self.unfolds_here(d) {
            return Ok(self.holder(d).unwrap_or(d));
        }
        let (kind, class) = (Kind::RewriteNoOccurrence, Class::EntryUnusable);
        let row = self.looks.row_of(Kernel::Sealed(self.m.outer_id(d.0).1));
        let mut no = match self.is_sealed(d) {
            true => No::new(kind, class, "definition-to-open-does-not-unfold-here", at)
                .with("definition", row.map_or(Part::Ref(d.0), Part::Item))
                .with("in_a_signature", Part::Flag(self.stands.signature))
                .with("@abstract", Part::Ref(d.0)),
            false => No::new(kind, class, "axiom-to-open", at).with("axiom", Part::Ref(d.0)),
        };
        no.says_little = Some(antt_tree::call::No::STANDS);
        Err(no)
    }

    fn entries(
        &mut self,
        items: &[&Entry],
        at: Place,
        at_need: bool,
        kept: Option<&mut Vec<Unopened>>,
    ) -> Res<Entries> {
        entries::read(self, items, at, at_need, kept)
    }

    fn goes_to_the_kernel(&mut self, text: TmId, f: &Function) {
        let (term, ty) = self.at_level_0(self.cx, (f.term, f.ty), &f.levels);
        self.dropped(text, term, ty);
    }

    fn opened_all(
        &mut self,
        heads: Vec<Unopened>,
        givens: &[Given],
        at_need: bool,
    ) -> Result<Opened, NoEquation> {
        let laid = |it: Unopened| {
            let laid = self.open_some(it.ty, &[], usize::MAX);
            (it, laid)
        };
        let heads = heads.into_iter().map(laid).collect();
        equations::opened(self, heads, givens, at_need)
    }

    fn equations_of(
        &mut self,
        kept: Vec<Unopened>,
        rules: &Rules,
    ) -> (Vec<Equation>, Vec<(NoEquation, bool)>) {
        equations::for_a_search(self, kept, rules)
    }
}
