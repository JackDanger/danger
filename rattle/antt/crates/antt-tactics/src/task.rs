// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A task into a machine of its own, and the answer out of it.

use crate::list::{Entry, Given, Head, Is, Read};
use crate::no::{Class, Fields, No, Part, Res};
use crate::tc::Tc;
use crate::{Code, Made};
use antt_refiner::{Items, Solver, limit_of};
use antt_tree::call::{self as c, Answer, Around, Follows, Said, Tactic, Task};
use antt_tree::finding::Kind;
use antt_tree::looks::Looks;
use antt_tree::rows::{self, Kernel};
use antt_tree::syntax::{self, CallId, Item, TmId};
use antt_tree::{Place, Tree};
use antt_values::{
    Cx, FIRST_BLANK, Lenv, Levels, Limit, Limits, Machine, Map, Node, Session, Stopped, Tm, Val,
    Worker, Writer,
};
use std::sync::Mutex;

/// How deep the computations of one call may nest.
const NESTING: u32 = 306_000;
/// How many steps the work of one call may take.
pub const CEILING: u64 = 10_000_000;
/// The most that `steps n` can make of it. It lies under the default step limit, so a call that takes it all is refused.
pub const MOST_STEPS: u64 = 32_000_000;

/// antt's tactics, for the calls of one group.
pub struct Tactics<'a> {
    pub looks: &'a dyn Looks,
    pub session: &'a Session,
    /// those that no call of any thread uses now
    pub idle: &'a Mutex<Vec<Worker>>,
    pub rows: &'a Rows,
}

/// The machines on which the next calls of rows go on, by the rows' numbers.
#[derive(Default)]
pub struct Rows(std::cell::RefCell<Vec<(u32, Worker)>>);

impl Tactics<'_> {
    /// `work` where the call stands, with the task's terms by their numbers.
    pub fn inside<T>(
        &self,
        task: &Task,
        work: impl for<'h> FnOnce(&mut Machine<'h>, Cx, &Loaded) -> T,
    ) -> Result<T, Stopped> {
        let work = |m: &mut Machine| {
            let (cx, terms) = context(m, self.looks, &mut Solver::default(), task);
            work(m, cx, &terms)
        };
        self.reading(task, None, work).0
    }

    /// With what was read, and what was said if it broke.
    fn reading<T>(
        &self,
        task: &Task,
        row: Option<u32>,
        work: impl for<'h> FnOnce(&mut Machine<'h>) -> T,
    ) -> (Result<T, Stopped>, Vec<(u8, u32)>, String) {
        let kept = row.and_then(|row| self.of_the_row(row));
        let goes_on = kept.is_some();
        let idle = || self.idle.lock().expect("no panic").pop();
        let mut worker = (kept.or_else(idle)).unwrap_or_else(|| Worker::new(self.session));
        if !worker.has_room() {
            let no_room = Err(Stopped::Limit(Limit::Memory));
            return (no_room, Vec::new(), String::new());
        }
        let (steps, bytes, floor) = task.room;
        let limits = Limits {
            steps,
            bytes,
            floor,
        };
        let mut may_go_on = false;
        let work = |m: &mut Machine| {
            (m.keeps_folded, m.meter.all_counts) = (true, true);
            (m.leaves_matches, m.by_identity) = (true, true);
            m.meter.nests_at_most(NESTING);
            let done = m.catch(|m| {
                self.looks.passes(antt_tree::looks::Door::Task);
                // (two elements of an empty type are told apart, but where a tactic says otherwise)
                m.by_spelling(work)
            });
            let mut reads = Vec::new();
            m.reads_so_far(|what, id| reads.push((what, id)));
            if let Some(it) = m.felt() {
                self.looks.felt(limit_of(it));
            }
            // (something is to be held only in test builds)
            let all = m.to_be_held(true);
            let held = |m: &mut Machine| {
                assert!(
                    m.are_held(all).is_some(),
                    "antt hit a bug while writing out this tactic's term. State the step as a lemma or write the term, and please report it"
                );
            };
            let done = done.and_then(|it| m.catch(held).map(|()| it));
            let said = m.broke.drain(..).next_back().unwrap_or_default();
            // (the numbers of blanks begin anew with each task)
            may_go_on = done.is_ok() && m.blanks_made() == [0; 2] && !m.is_spoiled();
            match self.looks.has_read(&reads) {
                true => (done, reads, said),
                false => (Err(Stopped::Limit(Limit::Body)), reads, said),
            }
        };
        let done = match goes_on {
            true => worker.go_on(&Items(self.looks), limits, work),
            false => worker.task_kept(&Items(self.looks), limits, work),
        };
        match row.filter(|_| may_go_on) {
            Some(row) => self.rows.0.borrow_mut().push((row, worker)),
            None if matches!(done.0, Err(Stopped::Broke)) => {}
            None => self.rests(worker),
        }
        done
    }

    fn of_the_row(&self, row: u32) -> Option<Worker> {
        let mut kept = self.rows.0.borrow_mut();
        let k = kept.iter().rposition(|it| it.0 == row)?;
        Some(kept.swap_remove(k).1)
    }

    fn rests(&self, mut worker: Worker) {
        worker.rest();
        self.idle.lock().expect("no panic").push(worker);
    }

    /// What its calls have computed is needed no more.
    pub fn row_ends(&self, row: u32) {
        if let Some(it) = self.of_the_row(row) {
            self.rests(it);
        }
    }
}

impl Tactics<'_> {
    /// `at`: the call's place. A refusal comes with its words.
    /// A call that asks for more steps than its default, and finds nothing, is made a second time, with more. If it is refused in another
    /// way, and has put off a last try, it is made as at its default.
    /// If it is not tried, one more run seeks advice; it meets the same bounds.
    pub fn answer(
        &self,
        call: (&Tree, CallId, Place),
        code: (&Tactic, &Code),
        task: &Task,
        around: &mut dyn Around,
    ) -> Answer {
        let (stands, [moved, left_out]) = (task.stands, [false; 2].map(std::cell::Cell::new));
        let tried = stands.seeks || stands.tried || stands.in_a_try;
        let mut run = Run {
            advice: stands.seeks,
            refused: false,
            second: false,
            raised: false,
            left_out: &left_out,
        };
        let row = if tried { around.row() } else { None };
        let mut said = self.once(call, code, (task, row, run), (around, &moved));
        let looked = |no: &c::No| no.looked && no.code != TOO_DEEP;
        if let Said::No(no) = &said.said
            && (looked(no) || left_out.get())
            && !no.goal_fails
            && steps_asked(call.0, call.1, code.1).is_some_and(|it| has_two_courses(code.0, it))
            && !stands.follows.any(Follows::A_WORD)
            && !moved.get()
        {
            (run.second, run.raised) = (true, looked(no));
            // (each run has the limit to itself)
            around.advice_took(said.steps);
            let again = self.once(call, code, (task, None, run), (around, &moved));
            let first = std::mem::replace(&mut said, again);
            // (if the last tries don't serve, the first refusal stands: it tells of the steps that were asked for)
            if !(run.raised || moved.get()) && matches!(said.said, Said::No(_)) {
                (said.said, said.notes, run.second) = (first.said, first.notes, false);
            }
        }
        // (a refusal that names something open may yet be waited out)
        if let Said::No(no @ c::No { open: None, .. }) = &said.said
            && no.wants_advice()
            && !tried
            && !moved.get()
        {
            (run.advice, run.refused) = (true, true);
            let advised = self.once(call, code, (task, None, run), (around, &moved));
            around.advice_took(advised.steps);
            said = said.with_the_words_of(advised);
        }
        said
    }

    /// One run of the call. `moved` is set if the core is asked something that changes it: no other run may follow then.
    fn once(
        &self,
        (tree, call, at): (&Tree, CallId, Place),
        (row, code): (&Tactic, &Code),
        (task, of_a_row, run): (&Task, Option<u32>, Run),
        (around, moved): (&mut dyn Around, &std::cell::Cell<bool>),
    ) -> Answer {
        let (stopped, wants) = (std::cell::Cell::new(None), std::cell::Cell::new(false));
        let work = |m: &mut Machine| {
            let (call, around) = (
                (call, at, row, code),
                &mut Outside {
                    around,
                    stopped: &stopped,
                    moved,
                    wants: &wants,
                },
            );
            answer(m, (tree, self.looks), call, (task, run), around)
        };
        let (done, reads, said) = self.reading(task, of_a_row, work);
        if let Some(it) = stopped.take() {
            std::panic::resume_unwind(it)
        }
        around.unfolded(&mut reads.iter().filter(|it| it.0 == 1).map(|it| it.1));
        let answer = done.unwrap_or_else(|stopped| Answer {
            said: match stopped {
                Stopped::Limit(it) => Said::Limit(limit_of(it)),
                Stopped::Broke => std::panic::resume_unwind(Box::new(said)),
            },
            notes: Vec::new(),
            steps: 0,
        });
        let wants = wants.get() && self.looks.has_read(&reads);
        let is_felt = run.advice && !(wants || around.begins_anew(0));
        // (the first answer then stands without the advice)
        if let (Said::Limit(met), true) = (&answer.said, is_felt) {
            self.looks.felt(*met);
        }
        answer
    }
}

#[derive(Clone, Copy)]
struct Run<'a> {
    /// it seeks advice; for a refusal that has been given
    advice: bool,
    refused: bool,
    /// no other course follows
    second: bool,
    /// all bounds are raised as far as the call asks
    raised: bool,
    /// for [`Tc::left_out`], as the run leaves it
    left_out: &'a std::cell::Cell<bool>,
}

/// The steps that the call asks for, and the default. A default below the ceiling is that of one search among several.
fn steps_asked(tree: &Tree, call: CallId, code: &Code) -> Option<[u64; 2]> {
    let (k, mut written) = (code.steps?, tree[tree[call].options].iter());
    let asked = written.find(|it| it.0 as usize == k).map(|it| it.1);
    let usual = code.options[k];
    let most = MOST_STEPS * usual.min(CEILING) / CEILING;
    Some([asked.unwrap_or(usual).min(most), usual])
}

/// A match settles an entry's blanks, so a call that matches is made once.
fn has_two_courses(row: &Tactic, [asked, usual]: [u64; 2]) -> bool {
    asked > usual && !row.matches
}

const TOO_DEEP: &str = "tactic-nested-too-deep";

/// What stops the core while the task asks it is kept here, and ends the task by a limit that no tactic takes for its own.
struct Outside<'a> {
    around: &'a mut dyn Around,
    stopped: &'a std::cell::Cell<Option<Box<dyn std::any::Any + Send>>>,
    moved: &'a std::cell::Cell<bool>,
    /// it asked for hypotheses that weren't handed over, and ends by `Limit::Body` for that alone
    wants: &'a std::cell::Cell<bool>,
}

impl Outside<'_> {
    fn asked<T>(&mut self, ask: impl FnOnce(&mut dyn Around) -> T) -> T {
        let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| ask(self.around)));
        done.unwrap_or_else(|it| {
            self.stopped.set(Some(it));
            antt_values::limit::limit(Limit::Body)
        })
    }
}

impl Around for Outside<'_> {
    fn withholds(&self, entry: u32) -> bool {
        self.around.withholds(entry)
    }

    fn begins_anew(&self, spent: u64) -> bool {
        self.around.begins_anew(spent)
    }

    fn hands_the_hypotheses(&self) -> bool {
        let handed = self.around.hands_the_hypotheses();
        self.wants.set(!handed);
        handed
    }

    fn bars_the_hypotheses(&self) -> bool {
        self.around.bars_the_hypotheses()
    }

    fn has_a_value_to_come(&self, entry: u32) -> bool {
        self.around.has_a_value_to_come(entry)
    }

    fn follows(&self) -> Follows {
        self.around.follows()
    }

    fn hovers(&self) -> bool {
        self.around.hovers()
    }

    fn has_a_hole(&self) -> bool {
        self.around.has_a_hole()
    }

    fn was_read_as(&mut self, name: TmId, left_out: u32, both: &c::Terms) {
        self.asked(|it| it.was_read_as(name, left_out, both))
    }

    fn advises(&self) -> bool {
        self.around.advises()
    }

    fn look_up(&mut self, ty: &c::Terms) -> Option<c::Terms> {
        self.asked(|it| it.look_up(ty))
    }

    fn settle(&mut self, entry: TmId, found: &c::Terms, last: bool) -> Option<c::Terms> {
        self.moved.set(true);
        self.asked(|it| it.settle(entry, found, last))
    }

    fn is_a_term(&mut self, name: TmId) -> bool {
        self.moved.set(true);
        self.asked(|it| it.is_a_term(name))
    }

    fn holds(&mut self, proof: &c::Terms) -> Option<bool> {
        self.asked(|it| it.holds(proof))
    }

    fn check(&mut self, text: TmId, ty: &c::Terms) -> Option<c::Terms> {
        self.moved.set(true);
        self.asked(|it| it.check(text, ty))
    }
}

/// The task's terms, by their numbers.
pub struct Loaded(antt_values::Map<u32, Tm>);

impl Loaded {
    pub fn of(
        m: &mut Machine,
        nodes: &[u8],
        each_root: impl FnOnce(&mut dyn FnMut(&mut u32)),
    ) -> Loaded {
        let mut roots = Vec::new();
        each_root(&mut |root| roots.push(*root));
        let terms = m.terms_from(nodes, &roots).expect("terms");
        Loaded(roots.into_iter().zip(terms).collect())
    }

    pub fn at(&self, root: u32) -> Tm {
        self.0[&root]
    }
}

/// The call's context. What is open outside becomes the first blanks and level blanks of the task.
fn context(m: &mut Machine, looks: &dyn Looks, solver: &mut Solver, task: &Task) -> (Cx, Loaded) {
    let mut terms = Loaded::of(m, &task.nodes, |f| task.clone().each_root(f));
    let symbols = task.symbols.iter().map(|&p| m.symbol_id(p)).collect();
    let held = m.held_of(symbols);
    let mut cx = Cx::empty(Lenv::new(Levels::NONE, held));
    if task.levels.1 > 0 {
        let (declared, open) = task.levels;
        (0..open).for_each(|_| _ = solver.level(m, looks, Default::default()));
        let blank = |p: u32| {
            Some(
                p.checked_sub(declared)
                    .filter(|k| *k < open)
                    .map_or(p, |k| FIRST_BLANK + k),
            )
        };
        terms.0 = (terms.0.sorted().into_iter())
            .map(|(&root, &t)| (root, with_levels(m, t, &blank)))
            .collect();
    }
    for it in &task.open {
        let ty = m.eval_in(cx.env, terms.at(it.ty));
        solver.blank(m, looks, (cx, ty), it.at, false);
    }
    // (what is open outside the call is rigid to it)
    m.freeze();
    const A_GLANCE: u64 = 1 << 14;
    let dead = vec![Val::DEAD; task.entries.len()];
    // (what is out of sight has a type that equals no other)
    let lowest = m.level_nat(0);
    let unseen = m.var(crate::tc::RIGID as usize - 1, m.universe_at(lowest));
    for (it, l) in task.entries.iter().zip(0..) {
        let later = &dead[l..];
        let ty = (it.ty).map_or(unseen, |ty| m.eval_with(cx.env, later, terms.at(ty)));
        cx = match it.value {
            Some(value) => {
                // (a small term may compute for long: a successor asks whether it stands on a numeral)
                let (env, value) = (cx.env, terms.at(value));
                let value = (m.within(A_GLANCE, |m| m.later_with(env, later, value)))
                    .unwrap_or_else(|| m.put_off_with(env, later, value));
                m.define(cx, ty, value)
            }
            None => m.assume(cx, ty).0,
        };
        for &(_, face) in task.faces.iter().filter(|it| it.0 as usize == l + 1) {
            let face = m.eval_with(cx.env, &later[1..], terms.at(face));
            let clause = m.clauses(face).next().expect("a face of the call's branch");
            cx = m.under(cx, clause);
        }
    }
    (cx, terms)
}

fn given(tc: &mut Tc, call: CallId, task: &Task, terms: &Loaded) -> Given {
    let (tree, mut all) = (tc.tree, Given::default());
    all.shape = tree[call].shape;
    let count = std::cell::Cell::new(task.open.len() as u32);
    let levels = std::cell::Cell::new(task.levels.0 + task.levels.1);
    let read = |text: TmId, it: &c::Read| Read {
        text,
        first: count.replace(count.get() + it.blanks.len() as u32),
        first_level: levels.replace(levels.get() + it.levels),
        blanks: it
            .blanks
            .iter()
            .map(|b| (terms.at(b.ty), b.at, b.stands))
            .collect(),
        levels: it.levels,
        term: terms.at(it.term),
        ty: terms.at(it.ty),
        in_brackets: it.in_brackets.clone(),
    };
    let texts = tree[tree[call].args].iter().map(|&text| (text, false));
    for (arg, (text, own)) in task
        .args
        .iter()
        .zip(texts.chain(tree[call].own.map(|text| (text, true))))
    {
        let listed = match arg {
            c::Arg::Rest => {
                all.rests.push(text);
                continue;
            }
            c::Arg::Subject(it) => {
                all.subjects.push(read(text, it));
                tc.pattern_level(levels.get() - tc.first_pattern);
                continue;
            }
            c::Arg::List(listed) => listed,
        };
        let level = |tc: &Tc, root| match tc.m.node(terms.at(root)) {
            Node::Type(l) => l,
            _ => unreachable!("a level is handed as its universe"),
        };
        let entry = |it: &c::Listed| Entry {
            text: it.text,
            whole: it.whole,
            at: tree.at(it.text),
            back: it.back,
            by: it.by,
            is: match &it.is {
                c::Is::Name(heads) if heads.is_empty() => Is::Name(tc.plain_heads(it.text)),
                c::Is::Name(heads) => Is::Name(Vec::from_iter(heads.iter().map(|head| Head {
                    item: head.item,
                    levels: head.levels.iter().map(|&l| level(tc, l)).collect(),
                    args: head.args.iter().map(|&t| terms.at(t)).collect(),
                }))),
                c::Is::Where(f, term) => {
                    Is::Where(read(it.text, f), term.as_ref().map(|t| read(it.text, t)))
                }
                c::Is::Term(term) => Is::Term(read(it.text, term)),
            },
        };
        let entries = listed.iter().map(entry).collect();
        match own {
            true => all.own = entries,
            false if all.list.is_some() => all.more.push(entries),
            false => {
                (all.list, all.list_at, all.list_text) = (Some(entries), tree.at(text), Some(text))
            }
        }
    }
    tc.pattern_level(levels.get() - tc.first_pattern);
    all
}

fn answer(
    m: &mut Machine,
    (tree, looks): (&Tree, &dyn Looks),
    (call, at, row, code): (CallId, Place, &Tactic, &Code),
    (task, run): (&Task, Run),
    around: &mut dyn Around,
) -> Answer {
    let mut solver = Solver::default();
    let (cx, terms) = context(m, looks, &mut solver, task);
    let (written, only) = (
        task.in_reach(tree),
        row.shapes[tree[call].shape as usize].only,
    );
    let mut options = code.options.clone();
    (tree[tree[call].options].iter()).for_each(|&(k, n)| options[k as usize] = n);
    let steps = steps_asked(tree, call, code);
    let more = steps.filter(|&it| has_two_courses(row, it));
    let more_steps = Follows::MORE_STEPS * u8::from(more.is_some() && !run.second);
    // (left out, so that a call has to ask: the no of one that didn't ask is kept for the next reading too)
    let known = task.stands.follows.0 & !Follows::A_READING;
    let fewer = Follows::A_WORD * u8::from(steps.is_some_and(|[asked, usual]| asked < usual));
    if let (Some(k), true) = (code.steps, run.second) {
        options[k] = code.options[k];
    }
    let ceiling = match steps {
        _ if code.always_ends => u64::MAX,
        Some([asked, CEILING]) if more.is_none() => asked,
        _ => CEILING,
    };
    let mut tc = Tc {
        goal: task
            .goal
            .map_or(Val::NONE, |goal| m.eval_in(cx.env, terms.at(goal))),
        names: task.entries.iter().map(|it| m.name(&it.name)).collect(),
        locals: task.locals.iter().map(|it| m.def_id(it.id)).collect(),
        local_names: task.locals.iter().map(|it| &*it.name).collect(),
        m,
        cx,
        of_the_call: cx,
        entered: 0,
        at,
        name_at: tree[call].name_at,
        options,
        stands: c::Stands {
            unread: task.stands.unread && code.unread,
            follows: Follows(known | more_steps | fewer | Follows::THE_HOST),
            ..task.stands
        },
        by_its_list_alone: only && cx.depth > 0,
        reach: if only { Vec::new() } else { written.clone() },
        written,
        bound: &task.written,
        placed: &task.placed,
        entries: &task.entries,
        tree,
        looks,
        around,
        solver,
        first_pattern: task.levels.0 + task.levels.1,
        outside: task.levels,
        pattern_bounds: Vec::new(),
        rigid: 0,
        look_ups: 0,
        looked_up: Default::default(),
        asks_nothing_new: false,
        refused_a_line: false,
        brackets: Default::default(),
        matcher: Default::default(),
        normals: Default::default(),
        local_rows: &task.locals,
        open: &task.open,
        made: Default::default(),
        clauses: Default::default(),
        reads_texts: false,
        ways: Default::default(),
        unchanged: Default::default(),
        rests: Vec::new(),
        dropped: Vec::new(),
        replaced: Vec::new(),
        notes: Vec::new(),
        asked: Vec::new(),
        underived: None,
        advice: run.advice,
        is_refused: run.refused,
        unadvised: Default::default(),
        left_out: Default::default(),
        met_a_bound: false,
        tries_again: code.tries_again,
        unchecked: false,
        spells: false,
        allowed: 0,
        stretch: more.filter(|_| run.raised),
        told_what_is_open: false,
        hovered: None,
        opened: Vec::new(),
        unsettled: Vec::new(),
        read_as: Vec::new(),
        numbers: Vec::new(),
        level_numbers: Vec::new(),
        origins: Vec::new(),
        level_origins: Vec::new(),
        ceiling: u64::MAX,
        doing: Part::Absent,
        refused: None,
        later: Vec::new(),
    };
    tc.m.lazily = true;
    if let (cx, Some(goal)) = (tc.cx, tc.goal.some()) {
        tc.goal = tc.determined(cx, goal).unwrap_or(goal);
    }
    let given = given(&mut tc, call, task, &terms);
    let list = given.list_text;
    if row.by_hypotheses {
        tc.tells_what_is_open(at);
    }
    let lists_alone =
        (row.shapes[tree[call].shape as usize].takes.iter()).all(|it| *it == c::Takes::List);
    let (began, tolls) = (tc.steps(), std::cell::Cell::new(0));
    let work = || {
        crate::tc::not_too_deep(
            &mut tc,
            |tc| tc,
            |tc| {
                tc.under_the_ceiling(ceiling, |tc| {
                    // (a lower ceiling ends the call and shortens no try, so it chooses nothing)
                    tc.ceiling += CEILING.saturating_sub(ceiling);
                    let done = (code.run)(tc, given);
                    tolls.set(tc.charged() - tc.steps());
                    done
                })
            },
        )
    };
    let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(work));
    let at_its_ceiling = |no: &No| match no.fields.first() {
        Some(&("ceiling", Part::Number(n))) => Some(n as u64),
        _ => None,
    };
    let broke_off = if let Ok(Some(Err(no))) = &done {
        at_its_ceiling(no)
    } else {
        None
    };
    looks.a_call_took(broke_off.unwrap_or(tc.more(tc.steps() - began + tolls.get())));
    let done = match done {
        Ok(done) => done,
        Err(stop) => {
            let Some(&met @ (Limit::Steps | Limit::Bytes | Limit::Stack)) = stop.downcast_ref()
            else {
                std::panic::resume_unwind(stop)
            };
            let doing = vec![("doing", tc.doing.clone()), named(&tc, task, &terms)];
            let steps = tc.m.meter.steps();
            let notes = vec![remark(
                &mut tc,
                task,
                c::Remark::Doing,
                (at, "doing", doing),
            )];
            return Answer {
                said: Said::Limit(limit_of(met)),
                notes,
                steps,
            };
        }
    };
    let called = Part::Item(tree[call].tactic);
    let done = match done {
        Some(done) => done,
        None if let Some(no) = tc.without_words() => Err(no),
        None => Err(
            No::new(Kind::TacticRefused, Class::BoundMet, TOO_DEEP, tc.at)
                .with("takes_only", Part::Flag(row.by_hypotheses && !only))
                .with("recurs", recurs(&mut tc, false))
                .with("deciding", tc.doing.clone()),
        ),
    };
    let done = done.map_err(|mut no| {
        if let (Some((d, sort)), true) = (tc.underived, no.looked()) {
            let (kind, code) = (
                Kind::DependsOnUnadmitted,
                "derived-definitions-were-refused",
            );
            no = (No::new(kind, no.class, code, at).with("sort", Part::Ref(d.0)))
                .with("which", Part::Number(sort.into()));
            no.says_little = Some(0);
        }
        no.says_little = no.says_little.or((no.code == TOO_DEEP).then_some(2));
        if crate::grind::nested_too_deep(&no) && tc.is_told() {
            no = no.with("recurs", recurs(&mut tc, true));
        }
        // (those that say what they searched in vain are asked about that)
        let wide = row.by_hypotheses || no.class == Class::BoundMet;
        if wide && no.looked() && !no.goal_fails && no.fields.iter().all(|it| it.0 != "@vain") {
            no.fields.push(named(&tc, task, &terms));
        }
        if tc.left_out.get() && fewer != 0 && no.open.is_none() {
            no = no.with("@beside", Part::Word("LastTriesWereLeftOut"));
        }
        no.with("called", called)
    });
    let done = done.and_then(|made| {
        for (text, blanks, levels) in std::mem::take(&mut tc.unsettled) {
            tc.settled(text, &blanks, &levels, true)?;
        }
        for (text, left_out, term, ty) in std::mem::take(&mut tc.read_as) {
            tc.for_an_editor(|tc| {
                let both = [tc.m.zonk(tc.cx, term), tc.m.quote(tc.cx, ty)];
                if both.iter().all(|&t| tc.m.first_in_term(t).is_none()) {
                    let both = tc.written_down(&both.map(Some));
                    tc.around.was_read_as(text, left_out, &both);
                }
            });
        }
        for (text, term, ty) in std::mem::take(&mut tc.asked) {
            // it may stand under one let
            let there = [0, 1].map(|lets| tc.m.shift(term, tc.rests.len() as u32 + lets));
            let (terms, mut seen) = (tc.m.terms, antt_values::Set::default());
            let mut todo = vec![(made.term, 0)];
            while let Some((t, lets)) = todo.pop_if(|it| it.0 != there[it.1]) {
                let most = usize::from(matches!(terms.node(t), Node::Let(..)));
                let kids = terms.kids(t).filter(|it| it.1 as usize <= most);
                let holds = |it: &(Tm, usize)| {
                    it.1 <= 1 && terms.loose(it.0) >= terms.loose(there[it.1]) && seen.insert(*it)
                };
                todo.extend(kids.map(|it| (it.0, lets + it.1 as usize)).filter(holds));
            }
            if todo.is_empty() {
                tc.dropped(text, term, ty);
            }
        }
        Ok(made)
    });
    let done = done.and_then(|made| {
        let a_hole = |b: antt_values::BlankId| {
            (task.open.get(b.0 as usize)).is_none_or(|it| it.stands.is_a_hole())
        };
        let mut all = tc.solver.waited_for.iter();
        let Some(&open) = all.find(|it| !it.is_ok_and(a_hole)) else {
            return Ok(made);
        };
        let shown = match open {
            Ok(b) => tc.m.blank(b, tc.m.row(b).cx.env),
            Err(p) => {
                let l = tc.m.level_param(p);
                tc.m.universe_at(l)
            }
        };
        let what = "what this call has compared";
        Err(No::not_determined(at, Part::Val(tc.cx, shown), what).about(open))
    });
    // (a term over rests is the writer's own text)
    let chooses = lists_alone && task.goal.is_some() && tc.rests.is_empty();
    if let (Ok(made), true) = (&done, chooses)
        && antt_refiner::is_plainly_data(tc.m, tc.cx, tc.goal)
    {
        let chosen = ("chosen", Part::Tm(tc.cx, made.term));
        tc.note(tc.at, "chose-data", vec![chosen]);
    }
    // (a constructor in the list takes the parameters of the blocks around, so they decide where the call rewrites)
    let rewrites = (row.shapes.iter()).any(|it| it.takes.contains(&c::Takes::Rest));
    let read = tc.read_by_others() || tc.stands.unfoldable;
    if done.is_ok() && rewrites && read && list.is_some_and(|it| names_a_blocks_own(&tc, it)) {
        let code = match tc.read_by_others() {
            true => "stands-where-others-read",
            false => "stands-where-others-may-unfold",
        };
        tc.note(tc.at, code, Vec::new());
    }
    if done.as_ref().is_err_and(|no| no.open.is_some()) {
        (tc.notes).retain(|it| it.1 != "went-by-what-is-known");
    }
    let sorts = |tc: &mut Tc| {
        let goal = tc.m.quote(tc.cx, tc.goal);
        tc.sort(tc.cx, goal).is_ok()
    };
    let looked = (done.as_ref()).is_err_and(|no| no.looked() && no.open.is_none());
    if looked && task.goal.is_some() && !tc.stands.tried && only_by_eta(&mut tc, sorts) {
        tc.note(tc.at, "goes-by-spelling", Vec::new());
    }
    run.left_out.set(tc.left_out.get());
    let said = said(&mut tc, task, done);
    let hover = tc
        .hovered
        .take()
        .map(|(code, fields)| (c::Remark::Hover, (tc.name_at, code, fields)));
    let notes = std::mem::take(&mut tc.notes)
        .into_iter()
        .map(|it| (c::Remark::Note, it))
        .chain(hover)
        .chain(std::mem::take(&mut tc.later));
    let notes = notes
        .map(|(is, it)| remark(&mut tc, task, is, it))
        .collect();
    Answer {
        said,
        notes,
        steps: tc.m.meter.steps(),
    }
}

/// The definitions that the goal names, then the call's own terms (not what a listed term applies), then the types around, the nearest first.
fn named(tc: &Tc, task: &Task, terms: &Loaded) -> (&'static str, Part) {
    let (mut roots, mut own) = (Vec::from_iter(task.goal), Task::default());
    own.args.clone_from(&task.args);
    own.each_root(&mut |it| roots.push(*it));
    roots.extend(task.entries.iter().rev().filter_map(|it| it.ty));
    let listed = |it: &c::Listed, root| matches!(&it.is, c::Is::Term(it) if it.term == root);
    let listed = |arg: &c::Arg, root| matches!(arg, c::Arg::List(all) if all.iter().any(|it| listed(it, root)));
    let mut todo = Vec::new();
    for &root in roots.iter().rev() {
        match tc.m.node(terms.at(root)) {
            Node::App(_, args) if task.args.iter().any(|it| listed(it, root)) => {
                todo.extend(args.iter().rev())
            }
            _ => todo.push(terms.at(root)),
        }
    }
    let (mut seen, mut all) = (antt_values::Set::default(), Vec::new());
    while let Some(t) = todo
        .pop()
        .filter(|_| seen.len() < 1 << 14 && all.len() < 64)
    {
        match tc.m.node(t) {
            Node::Def(d, _) if !all.contains(&d.0) => all.push(d.0),
            _ if seen.insert(t) => todo.extend(tc.m.terms.children(t).iter().rev()),
            _ => {}
        }
    }
    let all = all.into_iter().map(Part::Ref);
    ("@named", Part::List(all.collect()))
}

/// Whether the text names a constructor whose data type has levels or parameters of the blocks around.
fn names_a_blocks_own(tc: &Tc, text: TmId) -> bool {
    let (blocks, mut found) = (&tc.looks.around().blocks, false);
    let shares = |&g: &Item| match tc.looks.row(g).kind {
        rows::Kind::Con { sort } => tc.looks.row(sort).shared_with(blocks),
        _ => None,
    };
    tc.tree.walk(text, |t| {
        if let syntax::Tm::Con(all) = tc.tree[t] {
            found |= tc.tree[all]
                .iter()
                .filter_map(shares)
                .any(|it| it != (0, 0));
        }
        !found && !blocks.is_empty()
    });
    found
}

fn remark(
    tc: &mut Tc,
    task: &Task,
    is: c::Remark,
    (at, code, fields): (Place, &str, Fields),
) -> c::Note {
    let (code, parts) = (code.into(), parts(tc, task, &fields));
    c::Note {
        at,
        code,
        parts,
        is,
    }
}

/// The function in which the work nested too deep, and whether a line has opened it. `own`: only one that the module in hand declares.
fn recurs(tc: &mut Tc, own: bool) -> Part {
    use antt_tree::ids::{Ref, Table};
    use antt_tree::names::{Made, Segment, made_for, segments};
    fn made(name: &str) -> Option<Made<'_>> {
        segments(name).find_map(|it| {
            if let Segment::Made(it) = it {
                Some(it)
            } else {
                None
            }
        })
    }
    let Some(mut d) = tc.m.recurred_in() else {
        return Part::Absent;
    };
    // (what is derived for a data type has no row, and is run by a function of the text)
    let id = tc.m.outer_id(d.0).1;
    let written = [Kernel::Def(id), Kernel::Sealed(id)].map(|it| tc.looks.row_of(it));
    if written == [None; 2] && tc.local_name(d).is_none() && made(tc.name_of(d.0)).is_none() {
        d = tc.m.unfolded_to(d).unwrap_or(d);
    }
    let whole = tc.local_name(d).unwrap_or_else(|| tc.name_of(d.0));
    let written = |it| {
        if let Segment::User(it) = it {
            Some(it)
        } else {
            None
        }
    };
    let declared = |id| tc.looks.is_declared_here(Ref(Table::Def, id));
    let here = (made_for(whole).strip_prefix(&*tc.looks.around().prefix))
        .filter(|_| tc.local_name(d).is_some() || declared(tc.m.outer_id(d.0).1));
    let last = || segments(whole).map_while(written).last().unwrap_or(whole);
    let function = here.unwrap_or_else(last);
    if own && !(here.is_some() && segments(whole).all(|it| it != Segment::Made(Made::Where))) {
        return Part::Absent;
    }
    // (a part that is shared lies in the function's body, or in what holds that)
    let holder = match made(whole) {
        Some(Made::Shared(_)) if own => match tc.m.unfolded_to(d) {
            Some(it) => tc.local_name(it).unwrap_or_else(|| tc.name_of(it.0)),
            None => return Part::Absent,
        },
        _ => whole,
    };
    if own && !matches!(made(holder), None | Some(Made::Unfolding)) {
        return Part::Absent;
    }
    let opened = made(holder) == Some(Made::Unfolding) || own && tc.m.is_sealed(d);
    let prefix = &tc.looks.around().prefix;
    let abroad = tc.local_name(d).is_none() && whole.split('.').next() != prefix.split('.').next();
    let bare = tc.m.name(function);
    Part::Row(vec![
        ("function", Part::Name(bare)),
        ("opened", Part::Flag(opened)),
        ("of_another_library", Part::Flag(abroad)),
    ])
}

/// The refusal of a call whose work has taken so many steps.
pub fn broke_off(tc: &Tc, ceiling: u64) -> Box<No> {
    let code = "tactic-broke-off-at-its-ceiling";
    let about = if let Part::Absent = tc.doing {
        Part::Absent
    } else {
        Part::Form("about", vec![("doing", tc.doing.clone())])
    };
    No::new(Kind::TacticRefused, Class::BoundMet, code, tc.at)
        .with("ceiling", Part::Number(tc.more(ceiling).into()))
        .with("deciding", tc.doing.clone())
        .with("about", about)
}

const BY_SPELLING: &str = "a step of this call is well typed only because any two proofs of `⊥` or of a negation are equal (also in the law fields of a record), which this tactic does not use: write the step as a term, or state it with one such proof where it has two";

/// For words: whether it holds if any two elements of an empty type are equal, and not else. A no that may be passed over leaves that to the run that seeks advice.
fn only_by_eta(tc: &mut Tc, holds: impl Fn(&mut Tc) -> bool) -> bool {
    if !(tc.m.reads_empty_types && tc.m.has_met_an_empty_type())
        || tc.may_be_passed_over() && !tc.is_the_last_run()
    {
        return false;
    }
    let both = |tc: &mut Tc| !holds(tc) && std::mem::take(&mut tc.m.reads_empty_types) && holds(tc);
    let it = tc.for_a_note(STEPS_FOR_WORDS, |tc| tc.by_spelling(both));
    tc.m.reads_empty_types = true;
    it == Some(true)
}

/// Of the term that a refusal holds as ill typed.
fn is_typed(tc: &mut Tc, fields: &Fields) -> bool {
    tc.m.meter.probe();
    fields.iter().any(|it| match it.1 {
        Part::Row(ref more) => is_typed(tc, more),
        Part::Kernel(cx, t, Val::NONE) => tc.sort(cx, t).is_ok(),
        Part::Kernel(cx, t, ty) => tc.check(cx, t, ty).is_ok(),
        _ => false,
    })
}

fn said(tc: &mut Tc, task: &Task, done: Res<Made>) -> Said {
    let no = match done.and_then(|made| term(tc, task, made)) {
        Ok(it) => return Said::Term(it),
        Err(no) if no.class == Class::Declined => return Said::Declined(no.code.into()),
        Err(no) => no,
    };
    let built = no.class == Class::KernelRefusedWhatWasBuilt;
    let no = match built && no.open.is_none() && only_by_eta(tc, |tc| is_typed(tc, &no.fields)) {
        true => {
            let mut it = No::in_words(no.at, BY_SPELLING);
            (it.fields).extend(no.fields.into_iter().filter(|it| it.0 == "called"));
            it
        }
        false => no,
    };
    let at_fault = !no.looked() && !built;
    let outside = |it: Result<antt_values::BlankId, u32>| match it {
        Ok(b) => Some((false, task.open.get(b.0 as usize)?.number)),
        Err(p) => Some((true, p)).filter(|it| it.1 < antt_values::FIRST_BLANK + task.levels.1),
    };
    Said::No(c::No {
        kind: no.kind.name(),
        code: no.code.into(),
        at: no.at,
        parts: words(tc, task, &no),
        looked: no.looked(),
        goal_fails: no.goal_fails,
        says_little: no.says_little.unwrap_or(if at_fault { 1 } else { 3 }),
        open: no.open.and_then(outside),
    })
}

/// How many steps it may take to write out what a refusal shows.
const STEPS_FOR_WORDS: u64 = 800_000;

/// What the refusal shows; a mark alone, if that takes too long to write out. A limit of the run ends the task.
fn words(tc: &mut Tc, task: &Task, no: &No) -> c::Parts {
    let (before, cut) = (tc.m.meter.apart(), tc.met_a_bound);
    let write = |tc: &mut Tc| tc.within(STEPS_FOR_WORDS, |tc| parts(tc, task, &no.fields));
    let found = crate::tc::not_too_deep(tc, |tc| tc, write).flatten();
    tc.m.meter.back(before);
    let mut it = found.unwrap_or_else(|| c::Parts {
        fields: vec![("@untold".into(), c::Datum::Flag(true))],
        ..Default::default()
    });
    let wanting = tc.m.found_wanting().into_iter();
    let wanting = wanting.map(|d| c::Datum::Ref(0, d)).collect();
    (it.fields).push(("@wanting".into(), c::Datum::List(wanting)));
    if no.class == Class::BoundMet {
        let told =
            (it.fields.iter()).filter(|it| matches!(&*it.0, "called" | "count" | "too_deep"));
        let told = c::Datum::Form("AnotherCallGaveUp".into(), told.cloned().collect());
        it.fields.push(("@gave-up".into(), told));
    }
    let marks = [
        ("@unadvised", tc.unadvised.get()),
        ("@cut", cut || tc.matcher.spared_less.get()),
    ];
    for (mark, _) in marks.into_iter().filter(|it| it.1) {
        it.fields.push((mark.into(), c::Datum::Flag(true)));
    }
    it
}

/// `Err`: the term still names a blank or level of the task's own.
fn term(tc: &mut Tc, task: &Task, made: Made) -> Res<c::Term> {
    let (mut w, cx, m) = (Writer::default(), tc.cx, &mut *tc.m);
    let mut under = cx;
    for &(_, ty) in &tc.rests {
        under = m.assume(under, ty.unwrap_or(tc.goal)).0;
    }
    let (mut left, named) = (None, std::cell::RefCell::new(Vec::new()));
    let origins = Map::from_iter(tc.level_origins.iter().copied());
    let numbers = std::cell::RefCell::new(Map::default());
    let of_a_name = |p: u32| {
        let (origin, mut named) = (*origins.get(&p)?, named.borrow_mut());
        let k = *numbers.borrow_mut().entry(origin).or_insert(named.len());
        if k == named.len() {
            named.push(origin);
        }
        Some(c::NAMED_LEVELS + k as u32)
    };
    let mut root = |m: &mut Machine, cx: Cx, t: Tm| {
        let t = if m.blanks_made() == [0; 2] {
            t
        } else {
            m.zonk(cx, t)
        };
        let t = if m.open_blanks()[1] == 0 {
            t
        } else {
            as_parameters(m, task.levels, (&tc.level_numbers, &of_a_name), t)
        };
        if m.first_in_term(t).is_none() {
            return w.term(m, t);
        }
        let (whole, mut open) = (t, false);
        let t = m.rewrite(t, &mut |m, t, under| match m.node(t) {
            Node::Blank(id) if id.0 as usize >= task.open.len() => {
                let own = (m.place(t).terms())
                    .all(|(l, x)| m.terms.var(x) == (cx.depth + under).checked_sub(1 + l));
                let number = tc.numbers.iter().find(|it| it.0 == id && own);
                open |= number.is_none();
                Some(m.numbered(number?.1))
            }
            Node::Type(l) => {
                open |= m.terms.has_blank(l);
                None
            }
            _ => {
                open |= (m.terms.levels_at(t))
                    .is_some_and(|ls| m.terms.levels(ls).iter().any(|&l| m.terms.has_blank(l)));
                None
            }
        });
        left = left.take().or(open.then_some(Part::Tm(cx, whole)));
        w.term(m, t)
    };
    let value = |m: &mut Machine, v: Val| m.quote(cx, v);
    let mut it = c::Term {
        term: root(m, under, made.term),
        unchecked: tc.unchecked,
        ..Default::default()
    };
    it.ty = made.ty.map(|ty| value(m, ty)).map(|ty| root(m, cx, ty));
    for &(text, ty) in &tc.rests {
        let ty = ty.map(|ty| value(m, ty));
        it.rests.push((text, ty.map(|ty| root(m, cx, ty))));
    }
    for &(text, term, ty) in &tc.dropped {
        let ty = value(m, ty);
        it.dropped.push((text, root(m, cx, term), root(m, cx, ty)));
    }
    for &(text, path, equal) in &tc.replaced {
        (it.dropped).push((text, root(m, cx, path), root(m, cx, equal)));
    }
    w.finish(&mut it.nodes);
    it.levels = named.take();
    let Some(left) = left else {
        return Ok(it);
    };
    Err(No::not_determined(tc.at, left, "what this call gives"))
}

/// The levels that are open outside the call, or are an entry's own or a name's, written as an answer writes them.
fn as_parameters(
    m: &mut Machine,
    (declared, open): (u32, u32),
    (own, of_a_name): (&[(u32, u32)], &dyn Fn(u32) -> Option<u32>),
    t: Tm,
) -> Tm {
    let outside = |p: u32| {
        p.checked_sub(FIRST_BLANK)
            .filter(|k| *k < open)
            .map(|k| declared + k)
    };
    with_levels(m, t, &|p| {
        outside(p)
            .or(own.iter().find(|it| it.0 == p).map(|it| it.1))
            .or_else(|| of_a_name(p))
            .or(Some(p))
    })
}

/// With another parameter for each, or 0.
pub(crate) fn with_levels(m: &mut Machine, t: Tm, put: &dyn Fn(u32) -> Option<u32>) -> Tm {
    let level = |m: &mut Machine, l| {
        let (mut n, mut pairs) = (m.terms.level_constant(l), Vec::new());
        for (p, k) in m.terms.level_pairs(l) {
            match put(p) {
                Some(p) => pairs.push((p, k)),
                None => n = n.max(k),
            }
        }
        m.level(n, pairs)
    };
    m.rewrite(t, &mut |m, t, _| {
        if m.terms.flags(t) & antt_values::LEVEL == 0 && !m.terms.hole(t) {
            return Some(t);
        } else if let Node::Type(l) = m.node(t) {
            let l = level(m, l);
            return Some(m.out().mk(Node::Type(l)));
        }
        let all = Vec::from_iter(
            m.terms
                .levels(m.terms.levels_at(t)?)
                .iter()
                .map(|&l| level(m, l)),
        );
        let all = m.levels(&all);
        Some(m.at_levels(t, all))
    })
}

/// The nodes of parts, and the task's own blanks that they show, each after those that its type shows.
struct Showing {
    w: Writer,
    /// the declaration's levels, and those that are open outside; how many blanks are
    outside: ((u32, u32), u32),
    blanks: Vec<(antt_values::BlankId, c::Datum)>,
}

impl Showing {
    /// A level that is the task's own, and neither an entry's nor a name's, is shown as 0.
    fn term(&mut self, tc: &mut Tc, cx: Cx, t: Tm) -> u32 {
        let ((declared, open), first) = self.outside;
        let t = if tc.m.blanks_made() == [0; 2] {
            t
        } else {
            tc.m.zonk(cx, t)
        };
        let of_a_name =
            |p| Some(c::NAMED_LEVELS + tc.level_origins.iter().position(|it| it.0 == p)? as u32);
        let of_an_entry = |p| tc.level_numbers.iter().find(|it| it.0 == p).map(|it| it.1);
        let t = with_levels(tc.m, t, &|p| match p.checked_sub(FIRST_BLANK) {
            None => (p < declared + open).then_some(p),
            Some(k) => (k < open)
                .then_some(declared + k)
                .or(of_an_entry(p))
                .or(of_a_name(p)),
        });
        let mut met = Vec::new();
        let own = |m: &Machine, t| match m.node(t) {
            Node::Blank(id) if id.0 >= first => Some(id),
            _ => None,
        };
        (tc.m).rewrite(t, &mut |m, t, _| {
            own(m, t)
                .map(|b| (met.push(b), t).1)
                .or((!m.terms.hole(t)).then_some(t))
        });
        for b in met {
            if self.blanks.iter().all(|it| it.0 != b) {
                let number = tc
                    .numbers
                    .iter()
                    .find(|it| it.0 == b)
                    .map(|it| ("own", Part::Number(it.1.into())));
                let origin = tc
                    .origins
                    .iter()
                    .find(|it| it.0 == b)
                    .map_or(Vec::new(), |it| it.1.clone());
                // (of a part that was split off under binders the type has no term here)
                let ty = tc.m.row(b).ty;
                let ty = if tc.is_of_the_call(b) { ty } else { Val::STAR };
                let fields = Vec::from_iter(
                    [("ty", Part::Val(tc.cx, ty))]
                        .into_iter()
                        .chain(number)
                        .chain(origin),
                );
                let row = datum(tc, self, &Part::Row(fields));
                self.blanks.push((b, row));
            }
        }
        let t = tc.m.rewrite(t, &mut |m, t, _| {
            let Some(b) = own(m, t) else {
                return (!m.terms.hole(t)).then_some(t);
            };
            let k = self
                .blanks
                .iter()
                .position(|it| it.0 == b)
                .expect("it was met") as u32;
            Some(m.numbered(first + k))
        });
        self.w.term(tc.m, t)
    }
}

fn parts(tc: &mut Tc, task: &Task, fields: &Fields) -> c::Parts {
    let (w, blanks) = Default::default();
    let mut w = Showing {
        w,
        outside: (task.levels, task.open.len() as u32),
        blanks,
    };
    let mut it = c::Parts {
        fields: row(tc, &mut w, fields),
        nodes: Vec::new(),
    };
    it.fields.push((
        "@blanks".into(),
        c::Datum::List(w.blanks.drain(..).map(|it| it.1).collect()),
    ));
    let row = |&(_, (head, at, k)): &(_, (_, _, u32))| {
        let all = [
            c::Datum::Item(head),
            c::Datum::Place(at),
            c::Datum::Number(false, k.into()),
        ];
        c::Datum::Row(
            ["head", "at", "k"]
                .map(String::from)
                .into_iter()
                .zip(all)
                .collect(),
        )
    };
    let levels = tc.level_origins.iter().map(row).collect();
    it.fields.push(("@levels".into(), c::Datum::List(levels)));
    w.w.finish(&mut it.nodes);
    it
}

fn datum(tc: &mut Tc, w: &mut Showing, part: &Part) -> c::Datum {
    tc.m.meter.probe();
    use c::Datum as D;
    let mut term = |tc: &mut Tc, cx: Cx, t: Tm, names: &[antt_values::Name]| {
        let from = tc.cx.depth;
        let binder = |l: u32| {
            let name = names
                .len()
                .checked_sub((cx.depth - l) as usize)
                .map(|k| names[k])
                .or(tc.names.get(l as usize).copied());
            let name = name.map_or("x".into(), |it| tc.m.text_of(it));
            let (outer, ty) = (tc.m.outer(cx, l), tc.m.type_at(cx, l));
            let ty = tc.m.quote(outer, ty);
            (name, w.term(tc, outer, ty))
        };
        let binders = (from..cx.depth).map(binder).collect();
        D::Term(w.term(tc, cx, t), binders)
    };
    match part {
        Part::Val(cx, v) => {
            let t = tc.m.quote(*cx, *v);
            term(tc, *cx, t, &[])
        }
        Part::Under(cx, v, names) => {
            let t = tc.m.quote(*cx, *v);
            term(tc, *cx, t, names)
        }
        Part::TmUnder(cx, t, names) => term(tc, *cx, *t, names),
        Part::Tm(cx, t) => match term(tc, *cx, *t, &[]) {
            D::Term(root, binders) => D::Written(root, binders),
            _ => unreachable!("a term"),
        },
        Part::Item(it) => D::Item(*it),
        Part::Ref(it) => D::Ref(tc.m.outer_id(*it).0, tc.m.outer_id(*it).1),
        Part::Entry(l) => D::Entry(*l),
        Part::Text(t) => D::Text(*t),
        Part::Place(at) => D::Place(*at),
        Part::Level(p) => D::Level(p - FIRST_BLANK),
        Part::Name(n) => D::Word(tc.m.text_of(*n)),
        Part::Word(it) => D::Word((*it).into()),
        Part::Number(n) => {
            (n.unsigned_abs().try_into()).map_or(D::Wide(*n), |size| D::Number(*n < 0, size))
        }
        Part::Flag(it) => D::Flag(*it),
        Part::List(all) => D::List(all.iter().map(|it| datum(tc, w, it)).collect()),
        Part::Row(all) => D::Row(row(tc, w, all)),
        Part::Absent => D::Absent,
        Part::Form(form, all) => D::Form((*form).into(), row(tc, w, all)),
        Part::Clipped(it, most) => D::Clipped(datum(tc, w, it).into(), *most),
        Part::No(no) => D::No(no.code.into(), no.at, row(tc, w, &no.fields)),
        Part::Open(it, what) => D::Open(datum(tc, w, it).into(), (*what).into()),
        Part::Kernel(cx, t, ty) => {
            let (t, ty) = (
                term(tc, *cx, *t, &[]),
                ty.some().map(|ty| tc.m.quote(*cx, ty)),
            );
            D::Kernel(t.into(), ty.map(|ty| w.term(tc, *cx, ty)))
        }
        Part::Writable(it) => D::Writable(tc.m.outer_id(*it).0, tc.m.outer_id(*it).1),
    }
}

fn row(tc: &mut Tc, w: &mut Showing, all: &Fields) -> Vec<(String, c::Datum)> {
    all.iter()
        .map(|it| (it.0.into(), datum(tc, w, &it.1)))
        .collect()
}
