// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the core refused, left open or noted, as reports.

use super::*;
use crate::elab::shows::Elab;
use crate::elab::shows::told::span;
use crate::trees::lower::Back;
use antt_terms::syntax::{Tm, TmId};
use antt_tree::finding::{Finding, KernelRejected::RefusedByTheKernel, Matter};
use antt_tree::made::Made;

/// What was told, for a report.
pub(in crate::session) type Told = Built<Vec<antt_terms::syntax::TmId>>;

/// The refusal of a group whose run has stopped so, with what had been found.
pub(in crate::session) fn broke_down(
    tk: Toks<'_>,
    at: Span,
    stopped: TaskStopped,
    found: Told,
) -> Told {
    let mut told: Told = stops::stopped_built(stopped, at, &GiveupSink::default(), tk, 0);
    if let Err(e) = &found.result {
        let said = format!("antt had refused this: {}", e.plain_words());
        told.notes
            .push(Note::new(e.span, NoteKind::WhichRunIsTold, said));
    }
    Told {
        goals: found.goals,
        ..told
    }
}

/// Of a group of which there is nothing to tell.
pub(in crate::session) fn nothing() -> Told {
    Built {
        result: Ok(Vec::new()),
        unsolved: Vec::new(),
        metas: (0, 0),
        goals: Vec::new(),
        nf_jobs: Vec::new(),
        notes: Vec::new(),
        waiting: Vec::new(),
        info: Vec::new(),
        filled: Vec::new(),
        spans: Default::default(),
        auxiliary: Vec::new(),
    }
}

pub(in crate::session) fn with<T>(it: Told, result: T) -> Built<T> {
    Built {
        result: it.result.map(|_| result),
        unsolved: it.unsolved,
        metas: it.metas,
        goals: it.goals,
        nf_jobs: it.nf_jobs,
        notes: it.notes,
        waiting: it.waiting,
        info: it.info,
        filled: it.filled,
        spans: it.spans,
        auxiliary: it.auxiliary,
    }
}

/// Whether the tables of what a run cost have rows that need words.
pub(in crate::session) fn has_rows(made: &Made) -> bool {
    !(made.solved_late.is_empty() && made.large.is_empty() && made.carried.1 == 0)
        || made.own_work.iter().any(|it| it.whose.is_some())
}

/// The work beside evaluation, for the report; none of a run that met a limit.
pub(in crate::session) fn toil(made: &Made) -> Option<u64> {
    let at_a_limit = matches!(
        made.stop.as_ref().map(refining::stopped_at),
        Some(Ok(Some(_)))
    );
    (!at_a_limit).then_some(made.beside)
}

/// `whose`: the blank of each row, as far as they were told.
pub(in crate::session) fn own_work(
    made: &Made,
    whose: Vec<Option<crate::report::Origin>>,
) -> Vec<crate::report::OwnRow> {
    use antt_tree::made::{Doing::*, OwnWork};
    let row = |(it, whose): (&OwnWork, _)| {
        let doing = match it.doing {
            Universe => "universe",
            OneElement => "one-element",
            Cutting => "cutting",
            WritingOut => "writing-out",
            Retrying => "retrying",
            ReadingBack => "reading-back",
        };
        crate::report::OwnRow {
            doing: doing.into(),
            whose,
            steps: it.steps,
            term: it.term,
        }
    };
    let whose = whose.into_iter().chain(std::iter::repeat(None));
    made.own_work.iter().zip(whose).map(row).collect()
}

/// What the text names, if it writes no whole path to an item of its blocks.
fn named_bare(tree: &antt_tree::Tree) -> Option<Vec<GlobalId>> {
    use antt_tree::syntax::{Marks, Tm, TmId};
    let (mut named, mut listed) = (Vec::new(), crate::hash::Set::new());
    // (the instances in scope are no part of the text)
    let lists =
        (tree.instances.iter()).flat_map(|it| tree[it.above_blocks].iter().chain([&it.here]));
    for &name in lists.flat_map(|it| tree[it.names].iter().chain(&tree[it.not_admitted])) {
        tree.walk(name, |it| listed.insert(it));
    }
    for e in (0..tree.tms())
        .map(TmId::new)
        .filter(|it| !listed.contains(it))
    {
        match tree[e] {
            Tm::Unfold(..) => return None,
            Tm::FromOutside(_)
            | Tm::Derived {
                from_outside: true, ..
            } => return None,
            Tm::Con(_) if tree.marks(e).has(Marks::WHOLE_PATH) => return None,
            Tm::Global(g, _) | Tm::Derived { sort: g, .. } => named.push(g),
            Tm::Con(all) => named.extend(&tree[all]),
            _ => {}
        }
    }
    Some(named.into_iter().map(|g| GlobalId(g.0)).collect())
}

/// A rule whose result type writes a function or a record out over its implicit arguments.
struct Rule {
    item: GlobalId,
    /// its binders, and of each such argument of its result: what is applied to it, and itself
    binders: Vec<(antt_terms::syntax::Name, TmId)>,
    composites: Vec<(TmId, TmId)>,
}

impl Rule {
    fn of(seen: crate::elab::seen::Seen<'_>, item: GlobalId) -> Option<Rule> {
        let (ts, row) = (seen.terms(), seen.row(item));
        // (a constructor's row begins behind the parameters)
        let (mut ty, lead) = match row.kernel {
            KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => {
                (seen.def_read(d)?.ty, 0)
            }
            KernelRef::Con(c) => {
                (seen.data_read(c.data)).map(|it| (it.con(c).ctor_ty, it.nparams()))?
            }
            _ => return None,
        };
        let (mut binders, mut composites) = (Vec::new(), Vec::new());
        loop {
            ty = match ts.get(ty) {
                Tm::SubTy(base, ..) if binders.is_empty() => base,
                Tm::Pi(x, dom, rest) => {
                    binders.push((x, dom));
                    rest
                }
                _ => break,
            }
        }
        let depth = binders.len() as u32;
        let place = |k: u32| row.telescope.get((k as usize).wrapping_sub(lead));
        let implicit = |k: u32| place(k).is_some_and(Option::is_some);
        while let Tm::App(f, a) = ts.get(ty) {
            let (mut todo, mut named, mut room) = (vec![(a, 0)], 0, 0..1000);
            let written_out = matches!(ts.get(a), Tm::Lam(..) | Tm::Rec(..));
            while let Some((t, under)) = todo.pop().filter(|_| written_out && room.next().is_some())
            {
                named += u32::from(
                    matches!(ts.get(t), Tm::Var(i) if i.0 >= under && implicit(depth + under - 1 - i.0)),
                );
                todo.extend(
                    ts.children_under(t)
                        .into_iter()
                        .map(|(it, more)| (it, under + more)),
                );
            }
            composites.extend((named > 1).then_some((f, a)));
            ty = f;
        }
        composites.reverse();
        (!composites.is_empty()).then_some(Rule {
            item,
            binders,
            composites,
        })
    }

    /// The type and the body of a definition that gives `it`, to which `f` is applied, of the binders that it needs; and their names.
    fn closed(
        &self,
        seen: crate::elab::seen::Seen<'_>,
        st: &mut crate::values::read::Reader<'_, '_>,
        (f, it): (TmId, TmId),
    ) -> Option<(TmId, TmId, Vec<antt_terms::syntax::Name>)> {
        use crate::elab::{derived::free_levels, termmap};
        let (ts, depth) = (seen.terms(), self.binders.len() as u32);
        let (mut head, mut args) = (f, Vec::new());
        while let Tm::App(g, u) = ts.get(head) {
            args.insert(0, u);
            head = g;
        }
        // (at an implicit place antt may have filled it in)
        let family = seen.row_of_kernel(&match ts.get(head) {
            Tm::Def(d, _) => vec![KernelRef::Def(d), KernelRef::Sealed(d)],
            Tm::RecordTy(r, _) => vec![KernelRef::Record(r)],
            Tm::DataTy(s, _) => vec![KernelRef::Sort(s)],
            _ => return None,
        })?;
        (family.telescope.get(args.len()).is_none_or(Option::is_none)).then_some(())?;
        let (mut ty, levels) = crate::elab::shown_as_variables::declared_type(seen, head)?;
        for _ in &args {
            let Tm::Pi(_, _, rest) = ts.get(ty) else {
                return None;
            };
            ty = rest;
        }
        let Tm::Pi(_, ty, _) = ts.get(ty) else {
            return None;
        };
        let levels = Vec::from_iter((0..levels.len()).map(|k| ts.level_arg(levels, k)));
        let ty = termmap::at_levels(ts, st, ty, &levels);
        let ty = termmap::instantiate_a_graph(ts, st, ty, &args, &mut Default::default());
        let mut needed = vec![false; depth as usize];
        for t in [ty, it] {
            free_levels(ts, t, depth, &mut |l| needed[l as usize] = true);
        }
        for k in (0..depth).rev() {
            if needed[k as usize] {
                let dom = self.binders[k as usize].1;
                free_levels(ts, dom, k, &mut |l| needed[l as usize] = true);
            }
        }
        let kept = Vec::from_iter((0..depth).filter(|&k| needed[k as usize]));
        let mut moved = |t, over: u32| {
            let below = kept.partition_point(|&k| k < over) as u32;
            termmap::map_vars_of_a_graph(ts, st, t, &mut |_, under, i| {
                let level = termmap::level_if_free(over, under, i)?;
                let place = kept.binary_search(&level).ok()? as u32;
                Some(ts.add(Tm::Var(antt_terms::syntax::Ix(below - 1 - place + under))))
            })
        };
        let (mut ty, mut body) = (moved(ty, depth), moved(it, depth));
        for &k in kept.iter().rev() {
            let (x, dom) = self.binders[k as usize];
            // (the rule's result has to name it)
            let last = self.binders.iter().rposition(|it| it.0 == x);
            (x != ts.name("_") && last == Some(k as usize)).then_some(())?;
            body = ts.add(match ts.get(dom) {
                Tm::IType => Tm::ILam(x, body),
                Tm::CofType => Tm::CLam(x, body),
                Tm::PrfType(_) => return None,
                _ => Tm::Lam(x, body),
            });
            ty = ts.add(Tm::Pi(x, moved(dom, k), ty));
        }
        let names = kept.iter().map(|&k| self.binders[k as usize].0);
        Some((ty, body, names.collect()))
    }
}

impl Elaborating {
    /// The definitions that name the rule's composites, as they are to be written, if they are short and can stand above the rule.
    /// `taken`: the names that were given so far.
    fn names_to_paste(
        &self,
        (tk, group): (Toks<'_>, &Scoped),
        rule: &Rule,
        taken: &mut Vec<String>,
    ) -> Option<String> {
        use crate::names::{braces, shown};
        const SHORT: usize = 600;
        let seen = crate::elab::seen::Seen::new(&self.table, &self.globals, &self.recorder);
        let (ts, row) = (seen.terms(), seen.row(rule.item));
        let own = match row.kernel {
            KernelRef::Con(c) => Some(c.data),
            KernelRef::Field(_) => return None,
            _ => None,
        };
        // (what is printed here may mean something else in another file)
        let (whole, name) = match row.kernel {
            KernelRef::Def(d) | KernelRef::Sealed(d) => (&**seen.def_read(d)?.name, &**row.name),
            _ => {
                let whole = &*seen.data_read(own?)?.sorts[0].name;
                (whole, whole.rsplit('.').next()?)
            }
        };
        let at_home = whole.strip_suffix(name) == Some(&**seen.prefix());
        (at_home && row.level_bounds.is_empty()).then_some(())?;
        // (in no block, or in the one of the text in hand, which has levels alone)
        let (here, blocks) = (&self.stands_here.blocks, row.module.for_the_core().len());
        let shared = match row.module.shared_with(here) {
            _ if blocks == 0 => 0,
            Some((levels, 0)) if [blocks, here.blocks.len()] == [1; 2] => levels,
            _ => return None,
        };
        let levels = Vec::from_iter(row.level_names[shared as usize..].iter().map(shown));
        let [takes, levels] = [" ", ", "].map(|by| match levels.is_empty() {
            true => String::new(),
            false => format!(" {}", braces(levels.join(by))),
        });
        let plain = antt_text::atoms::holes(row.name) == 0 && !row.name.contains('.');
        let stem = match plain {
            true => format!("{}_composite", row.name),
            false => "composite".into(),
        };
        let numbered = |k| format!("{stem}{}", if k > 1 { format!("{k}") } else { "".into() });
        let whole = |it: &String| format!("{}{it}", seen.prefix());
        // (the file may declare it further down, or as another kind of item)
        let unseen = |it: &String| !tk.src().contains(&**it) && !taken.contains(it);
        let free = |it: &String| unseen(it) && seen.definition_met(&whole(it)).is_none();
        let names = (1..).map(numbered).filter(free);
        let names = Vec::from_iter(names.take(rule.composites.len()));
        taken.extend(names.iter().cloned());
        let public = if row.private { "" } else { "pub " };
        let write = |st: &mut crate::values::read::Reader<'_, '_>| {
            let names_of_levels = row.level_names.clone();
            let mut el = Elab::new(tk.src(), tk.tokens(), &group.ast, seen, names_of_levels);
            if blocks > 0 {
                el.modules = here.clone();
            }
            let root = el.root();
            let each = rule.composites.iter().zip(&names).map(|(&it, name)| {
                let (ty, body, given) = rule.closed(seen, st, it)?;
                let mut fits = true;
                ts.for_each_reachable(&[ty, body], |_, node| {
                    fits &= !matches!(node, Tm::DataTy(s, _) if Some(s.data) == own)
                });
                let [ty, body] = [ty, body].map(|t| el.show_tm(&root, st, t).in_a_note());
                let given = given.iter().map(|&x| format!(" {}", shown(&*ts.name_str(x))));
                let what = match &rule.composites[..] {
                    [_] => "the composite".into(),
                    all => format!("composite {} of {}", 1 + all.iter().position(|x| *x == it)?, all.len()),
                };
                let given = String::from_iter(given);
                (fits && ty.len() + body.len() <= SHORT && !(ty.clone() + &body).contains(['‹', '@', '…', '?'])).then(|| {
                    format!("`abbrev {public}{name}{takes} : {ty}` and `{name} = {body}` above the rule (and its mutual block, if it has one), and `{name}{levels}{given}` in place of {what}")
                })
            });
            each.collect::<Option<Vec<_>>>()
        };
        let limits = self.globals.limits().with_max_steps(FOR_WORDS);
        let ended = crate::values::to_be_shown(seen, limits, write);
        Some(ended.or_noted(&self.recorder)?.ok()??.join(", and "))
    }

    /// At a limit: the rules that are called most, if that is often, and whose result types write a function or a record out over their implicit arguments.
    fn composites_with_no_name(
        &self,
        tk: Toks<'_>,
        group: &Scoped,
        tree: &antt_tree::Tree,
    ) -> Vec<Note> {
        use antt_tree::syntax::{Tm as Text, TmId as Node};
        const OFTEN: usize = 8;
        const TOLD: usize = 3;
        let seen = crate::elab::seen::Seen::new(&self.table, &self.globals, &self.recorder);
        let mut calls = std::collections::BTreeMap::<u32, Vec<Span>>::new();
        for e in (0..tree.tms()).map(Node::new) {
            let called = match tree[e] {
                Text::Global(g, _) | Text::FromOutside(g) => g,
                Text::Con(all) if let [g] = tree[all] => g,
                _ => continue,
            };
            calls.entry(called.0).or_default().push(span(tree.at(e)));
        }
        let rule = |(g, uses): (u32, Vec<Span>)| {
            let first = uses.iter().copied().min_by_key(|it| it.start)?;
            Some((uses.len(), first, Rule::of(seen, GlobalId(g))?))
        };
        let often = calls.into_iter().filter(|it| it.1.len() >= OFTEN);
        let mut often = Vec::from_iter(often.filter_map(rule));
        often.sort_by_key(|it| (std::cmp::Reverse(it.0), it.1.start));
        let mut taken = Vec::new();
        let note = |(k, (calls, first, rule)): (usize, &(usize, Span, Rule))| {
            let how = (self.names_to_paste((tk, group), rule, &mut taken)).map_or(
                ", as in `abbrev cmp φ Φ = λ Ψ. φ (Φ Ψ)` with `seq : … → Stmt (cmp φ Φ)`".into(),
                |it| format!(": write {it}"),
            );
            let (why, or) = match k {
                0 => (
                    ", so antt may write the whole composite out again at each call; if that caused the limit, name",
                    "; or cut the chain into lemmas of some ten steps (antt's docs/slow-checks.md)",
                ),
                _ => (" too; if the limit stays, name", ""),
            };
            let said = format!(
                "{} `{}` is called {calls} times here, and its result type writes a function or a record out over what it leaves implicit{why} the composite in the rule's type{how}{or}",
                crate::report::LARGE_SOLUTION_NOTE,
                crate::names::shown(seen.row(rule.item).name),
            );
            Note::new(*first, NoteKind::LargeSolution, said)
        };
        often.iter().take(TOLD).enumerate().map(note).collect()
    }

    /// At a limit, antt's own or the kernel's.
    fn the_way_round_a_chain(
        &self,
        tk: Toks<'_>,
        group: &Scoped,
        (made, tree): (&Made, &antt_tree::Tree),
    ) -> Vec<Note> {
        let spent = matches!(
            made.stop.as_ref().map(refining::stopped_at),
            Some(Ok(Some(Limit::Steps | Limit::Bytes)))
        );
        let mut notes = self.composites_with_no_name(tk, group, tree);
        if notes.is_empty() && spent {
            notes.extend(lets_with_no_type(tree));
        }
        notes
    }
}

/// At a limit: a long chain of `let`s that state no type, or of binds, each naming the one before.
fn lets_with_no_type(tree: &antt_tree::Tree) -> Option<Note> {
    use antt_tree::syntax::{ArgKind::Explicit, LamBinder, Pat, Tm, TmId};
    const MANY: usize = 200;
    let link = |e: TmId| match tree[e] {
        Tm::Let {
            pat, ty: None, val, ..
        } if let Pat::Var(x) = tree[pat] => Some((e, x, val)),
        Tm::App(_, all)
            if let [val, rest] = tree[all]
                && let (Explicit(val), Explicit(rest)) = (val.kind, rest.kind)
                && let Tm::Lam(bound, _) = tree[rest]
                && let [LamBinder::Var(x)] = tree[bound] =>
        {
            Some((e, x, val))
        }
        _ => None,
    };
    let mut lets = Vec::from_iter((0..tree.tms()).map(TmId::new).filter_map(link));
    lets.sort_by_key(|it| tree.at(it.0).start);
    let (mut links, mut longest) = (crate::hash::Map::new(), 0);
    for &(e, x, val) in &lets {
        let (mut before, binds) = (0, matches!(tree[e], Tm::App(..)));
        tree.walk(val, |t| {
            if let Tm::Var(y) = tree[t] {
                before = before.max(links.get(&y).copied().unwrap_or(0));
            }
            !(matches!(tree[t], Tm::Let { .. }) || binds && link(t).is_some())
        });
        links.insert(x, before + 1);
        longest = longest.max(before + 1);
    }
    let first = span(tree.at(lets.first().filter(|_| longest >= MANY)?.0));
    let said = format!(
        "{} {} {} here state no type and use one another, and what antt fills in along such a chain can cost the square of its length; if that caused the limit, write the arguments or types that grow, or cut the chain into lemmas (antt's docs/slow-checks.md)",
        crate::report::LARGE_SOLUTION_NOTE,
        longest,
        match lets.iter().all(|it| matches!(tree[it.0], Tm::Let { .. })) {
            true => "`let`s",
            false => "`let`s or binds",
        },
    );
    Some(Note::new(
        Span {
            end: first.start,
            ..first
        },
        NoteKind::LargeSolution,
        said,
    ))
}

/// At a limit that stopped the search for what determines implicit arguments: the question, and the way round it.
fn what_determines(made: &Made, tree: &antt_tree::Tree) -> Option<[String; 2]> {
    use crate::names::{braced, shown};
    use antt_tree::finding::Thing;
    let (of, all) = made.examined.as_ref()?;
    // (a look-up finds the arguments of an instance, however they are written)
    (!matches!(*of, Thing::Decl(d) if tree[d].sealing.instance)).then_some(())?;
    let of = match *of {
        Thing::Decl(d) => tree[d].name.name,
        Thing::Text(name) => name,
        _ => return None,
    };
    let of = antt_text::names::bare(tree.name(of));
    let listed = |each: &dyn Fn(&String) -> String| {
        let (last, rest) = all.split_last()?;
        let rest = Vec::from_iter(rest.iter().map(each)).join(", ");
        let and = if rest.is_empty() { "" } else { " and " };
        Some(format!("{rest}{and}{}", each(last)))
    };
    let (s, is, it) = match all.len() {
        1 => ("", "is", "it"),
        _ => ("s", "are", "them"),
    };
    Some([
        format!(
            "whether the implicit argument{s} {} of `{}` {is} determined by its signature",
            listed(&|x| format!("`{}`", braced(x)))?,
            shown(of),
        ),
        format!(
            "to check that, antt unfolds the types of the later arguments and of the result. Make {it} explicit, {}, and write {it} at each use, so that antt doesn't check",
            listed(&|x| format!("`({} : …)`", shown(x)))?,
        ),
    ])
}

/// The stop of the run that followed the kernel's refusal.
fn after_the_kernel(made: &Made) -> Option<&Finding> {
    use antt_tree::finding::KernelRejected::ElaborationMetALimit;
    let stop = made.stop.as_ref()?;
    match (&stop.matter, &stop.also.first()?.matter) {
        (
            Matter::KernelRejected(RefusedByTheKernel { .. }),
            Matter::KernelRejected(ElaborationMetALimit { .. }),
        ) => stop.also.first(),
        _ => None,
    }
}

/// Adds the notes that were not worded, without their terms, since a host's verdict may go by a note's kind or first words.
/// `all`: nothing was worded; else only the kinds that are always told are added. `name`: a tactic's name.
fn with_the_unworded(
    notes: &mut Vec<Note>,
    (made, tree): (&Made, &antt_tree::Tree),
    name: &dyn Fn(antt_tree::Item) -> String,
    all: bool,
) {
    use crate::report::{CHOSE_DATA_NOTE, LIKE_A_CONSTRUCTOR_NOTE};
    use antt_tree::call::Remark;
    use antt_tree::made::NoteKind as Of;
    use antt_tree::syntax::{Tm, TmId};
    for it in &made.notes {
        let (kind, what) = match it.kind {
            Of::Tactic(k) => match &made.remarks[k as usize].0 {
                it if it.is == Remark::Advice => continue,
                it => (
                    crate::elab::shows::told::tactics::kind_of_a_remark(it),
                    &*it.code,
                ),
            },
            Of::Call(_) => (NoteKind::Tactic, "it tells of this call"),
            Of::VariableLikeAConstructor { .. } | Of::VariableAtADearType(_) => {
                (NoteKind::VariableLikeAConstructor, "")
            }
            Of::NeverHolds(..) => (NoteKind::NeverHolds, "this text is not checked"),
            Of::UnfoldsNothing => (NoteKind::UnfoldsNothing, "this name unfolds nothing"),
            Of::SignatureNotAdmitted => (
                NoteKind::SignatureNotAdmitted,
                "this signature does not stand by itself",
            ),
            Of::NestNotChecked => (NoteKind::CasesNotChecked, "these cases are not confirmed"),
        };
        let at = span(it.place);
        let always = matches!(
            kind,
            NoteKind::TacticChoseData | NoteKind::TacticReadByOthers
        );
        if (all || always) && !notes.iter().any(|had| (had.kind, had.at) == (kind, at)) {
            let called = |e| match tree[e] {
                Tm::Call(call) if span(tree.at(e)).covers(at) => Some(name(tree[call].tactic)),
                _ => None,
            };
            let around = (0..tree.tms())
                .map(TmId::new)
                .filter_map(|e| Some((tree.at(e), called(e)?)));
            let by = || {
                around
                    .max_by_key(|it| it.0.start)
                    .map_or("_".into(), |it| it.1)
            };
            let said = match (kind, it.kind) {
                (NoteKind::TacticChoseData, _) => format!(
                    "`{}`{CHOSE_DATA_NOTE}, where another term would mean something else. Write the term yourself",
                    by()
                ),
                (NoteKind::TacticReadByOthers, _) => format!(
                    "`{}` stands in text that others read or unfold, so the term that it found is part of what others read. To choose the term yourself, write it in place of the call",
                    by()
                ),
                (_, Of::VariableLikeAConstructor { var, .. }) => format!(
                    "{LIKE_A_CONSTRUCTOR_NOTE}`{}` matches everything here",
                    crate::names::shown(tree.name(tree[var].name))
                ),
                (_, Of::VariableAtADearType(var)) => {
                    crate::report::at_a_dear_type_note(tree.name(tree[var].name))
                }
                _ => format!("antt could not word this note: {what}"),
            };
            notes.push(Note::new(at, kind, said));
        }
    }
}

/// What the text leaves out, in the rows of [`crate::elab::Spent`].
type LeftOut = (Vec<(String, Span, u64)>, Vec<Option<crate::report::Origin>>);

/// The steps that the words of one refusal, goal, open blank or note may take, whatever the run's limit.
const FOR_WORDS: u64 = 1 << 18;

impl Elaborating {
    /// To be called while what the group has put stands.
    pub(in crate::session) fn told_by_the_core(
        &self,
        tk: Toks<'_>,
        (group, members): (&Scoped, &[Scoped]),
        (made, tree, back): (&Made, &antt_tree::Tree, &Back<'_>),
        (said, left_out): (&[Refusal], &std::cell::OnceCell<LeftOut>),
    ) -> Told {
        let level_names = Vec::from_iter(members[0].levels.iter().map(|t| tk.text(*t).to_string()));
        let (sink, caught) = (GiveupSink::default(), self.caught.borrow().len());
        let at = span(tree[tree.root()].name.at);
        let stopped = |goals: Vec<Goal>| {
            let (calls, mut phases) = (made.calls.iter().map(|it| it.1).max(), made.phases);
            phases[crate::elab::Phase::Terms as usize] += calls.unwrap_or(0);
            sink.phases.set(crate::elab::PhaseSteps(phases));
            // (fewer steps than the limit say that the kernel's check has met it)
            let steps = made.steps + calls.unwrap_or(0);
            let less = self.globals.limits().max_steps.saturating_sub(1);
            let steps = after_the_kernel(made).map_or(steps, |_| steps.min(less));
            // (one charge that is too large leaves nothing to share out)
            let steps = made.one_charge.unwrap_or(steps);
            let stopped = self.stopped_so((made, steps), &sink)?;
            if let Some(asked) = what_determines(made, tree) {
                let asked = std::rc::Rc::new(crate::elab::shows::told::tactics::Doing(asked));
                (sink.question).replace(Some(crate::elab::Deciding::Tactic(asked)));
            }
            if after_the_kernel(made).is_some() {
                sink.unfolded.replace(self.what_the_kernel_unfolded());
            }
            let mut built = stops::stopped_built(stopped, at, &sink, tk, steps);
            if after_the_kernel(made).is_some() {
                let (of, rent) = match made.stop.as_ref().map(refining::stopped_at) {
                    Some(Ok(Some(Limit::Bytes))) => ("memory", None),
                    _ => ("step", antt_text::words::of_rent(self.door.took.peak)),
                };
                let rent = rent.unwrap_or_default();
                let said = format!(
                    "the kernel's check of this declaration met the {of} limit{rent}. antt then elaborated it again to look for a fault, and stopped after {} steps with none found: what is said above about that stop comes from that run. A higher {of} limit may admit the declaration or show a fault",
                    made.one_charge.unwrap_or(made.steps)
                );
                built
                    .notes
                    .push(Note::new(at, NoteKind::WhichRunIsTold, said));
            }
            if made.broke.is_empty() && built.result.as_ref().is_err_and(ElabError::at_a_limit) {
                (built.notes).extend(self.the_way_round_a_chain(tk, group, (made, tree)));
            }
            let goals = goals.into_iter().map(stops::met_before_the_stop).collect();
            Some(Told { goals, ..built })
        };
        let name = |g: antt_tree::Item| {
            let seen = crate::elab::seen::Seen::new(&self.table, &self.globals, &self.recorder);
            crate::names::shown(seen.row(GlobalId(g.0)).name).into_owned()
        };
        let plain = |it: &antt_tree::made::Hole| Goal {
            name: it
                .name
                .map(|name| tree.name(name).trim_start_matches('?').into()),
            span: span(it.place),
            goal: Some(crate::report::Shown::text("…")),
            normal_note: Some(
                "antt could not show this goal: its terms met a limit or a bug of antt's".into(),
            ),
            ..Goal::default()
        };
        let plain = || dedup_goals(made.holes.iter().map(plain).collect());
        if let Some(refusal) = self.of_what_is_derived(made, said) {
            let mut notes = Vec::new();
            with_the_unworded(&mut notes, (made, tree), &name, true);
            return Built {
                result: Err(refusal),
                notes,
                ..nothing()
            };
        }
        if made.told.shown.is_empty()
            && made.large.is_empty()
            && let Some(told) = stopped(plain())
        {
            return told;
        }
        let in_hand = std::cell::Cell::new(made);
        let task = task_fn(|_, _, record_info| {
            let made = in_hand.get();
            if record_info {
                self.cx().fault_here(
                    FaultAt::Recording,
                    &group_name(tk, members.first().unwrap_or(group)),
                );
            }
            #[cfg(test)]
            self.cx().fault_here(
                FaultAt::Wording,
                &group_name(tk, members.first().unwrap_or(group)),
            );
            let seen = crate::elab::seen::Seen::new(&self.table, &self.globals, &self.recorder);
            let tell = |st: &mut crate::values::read::Reader<'_, '_>| {
                let written_out = (!group.definitions_in_patterns().is_empty()).then(|| {
                    let names = level_names.clone();
                    let mut el = Elab::new(tk.src(), tk.tokens(), &group.ast, seen, names);
                    el.modules = self.stands_here.blocks.clone();
                    let root = el.root();
                    el.with_patterns_written_out(&root, st, group, &group.sealing.unfolding)
                });
                let (whole, patterns, unwritten) = as_written_out(group, &written_out);
                let back = &back.of_the_copy(group, whole);
                let ast = &members[0].ast;
                let mut el = Elab::new(tk.src(), tk.tokens(), ast, seen, level_names.clone());
                el.metas.keep_waiting_in(sink.waited.clone());
                sink.at.set(None);
                (el.seeks, el.in_a_trial) = (true, self.in_a_trial.is_some());
                el.keep_comparison_in(sink.comparison.clone());
                el.keep_question_in(sink.question.clone());
                el.keep_goals_in(sink.goals.clone());
                el.keep_what_was_not_admitted_in(sink.not_admitted.clone());
                el.record_info = record_info;
                el.record_projections = self.note_types;
                el.printed = self.for_a_print;
                el.whole_types = self.whole_types.clone();
                el.gather(self.gather);
                el.modules = self.stands_here.blocks.clone();
                el.opened = self.opened_here.clone();
                (el.of_an_abbrev, el.of_an_unfoldable) =
                    (!group.sealing.opaque, group.sealing.unfoldable);
                el.of_a_line = matches!(group.kind, ScopedKind::Open { .. });
                (el.patterns, el.patterns_unwritten) = (patterns, unwritten.err());
                if written_out.is_some() {
                    el.note_the_arguments_in(group);
                }
                el.read_where_names(members.iter().filter_map(|m| match &m.kind {
                    ScopedKind::Function { clauses, .. } => Some(&clauses[..]),
                    _ => None,
                }));
                if let ScopedKind::Record(r) = &group.kind {
                    el.where_names = r.listed().map(|n| tk.text(n.name).into()).collect();
                }
                let declared = |m: &Scoped| match m.kind {
                    ScopedKind::Record(_) => m.declared_names()[..1].to_vec(),
                    _ => m.declared_names(),
                };
                el.declared = (members.iter().flat_map(declared))
                    .map(|name| std::sync::Arc::from(tk.bare(name)))
                    .collect();
                el.a_hole_in_the_group = !made.holes.is_empty();
                el.stands_by_its_signature =
                    (made.rows.iter()).any(|it| it.kernel != antt_tree::rows::Kernel::Unadmitted);
                let root = el.root();
                let named = (!el.modules.blocks.is_empty())
                    .then(|| named_bare(tree))
                    .flatten();
                el.named_bare =
                    named.map(|it| (it, !group.sealing.unfolding.is_empty(), Vec::new()).into());
                let of = (made, tree, back, said);
                let told = crate::elab::shows::told::tell(&mut el, &root, st, &self.globals, of);
                el.finish(&root, st, told.as_ref().err());
                left_out.get_or_init(|| {
                    (
                        std::mem::take(&mut el.solved_late),
                        std::mem::take(&mut el.worked_for),
                    )
                });
                let sides = el.nf_jobs.iter_mut().filter_map(|job| job.side.as_mut());
                sides.for_each(|it| it.spent = made.steps.saturating_mul(5));
                let (result, unsolved) = match told {
                    Ok(unsolved) => (Ok(Vec::new()), unsolved),
                    Err(refusal) => (Err(refusal), Vec::new()),
                };
                Built {
                    result,
                    unsolved,
                    metas: made.blanks,
                    goals: el.goals,
                    nf_jobs: el.nf_jobs,
                    notes: el.notes,
                    waiting: el.waiting,
                    info: el.info,
                    filled: el.filled,
                    spans: el.spans,
                    auxiliary: Vec::new(),
                }
            };
            let things = made.stop.iter().map(|it| 1 + it.also.len()).sum::<usize>()
                + made.holes.len()
                + made.unsolved.len()
                + made.filled.len()
                + made.notes.len();
            let mut limits = self.globals.limits();
            // (a run that asks where two types differ has the limit of a task, up to the default)
            if sink.comparison.point.borrow().is_some() {
                limits.max_steps = limits
                    .max_steps
                    .min(antt_terms::store::Limits::DEFAULT_MAX_STEPS);
            } else if !record_info {
                // (what the run has computed may be computed again, in a share of these)
                let again = made.largest.saturating_mul(16).min(limits.max_steps);
                limits.max_steps =
                    FOR_WORDS * (4 + things as u64) + made.shown.len() as u64 + again;
            }
            let ended = crate::values::to_be_shown(seen, limits, tell);
            (ended.or_broke()).unwrap_or_else(|met| {
                if record_info || met.resource != antt_terms::store::Resource::Steps {
                    std::panic::resume_unwind(Box::new(met))
                }
                // (no limit of the run's was met, unless it has narrowed this one)
                if made.largest.saturating_mul(16) > self.globals.limits().max_steps {
                    self.recorder.a_run_stopped_at(Limit::Steps);
                }
                let short = ElabError::new(
                    ElabErrorKind::ResourceLimit,
                    at,
                    "this is refused, and the message took too many steps to write",
                );
                let result = Err(short
                    .limited_by(Some(Limit::Steps))
                    .cut_short(CutShort::AtACeiling));
                Built {
                    result,
                    ..nothing()
                }
            })
        });
        let cost = &mut TaskCost::default();
        let mut told = match made.untold {
            None => (self.cx()).run_recording(cost, at, &sink, tk, task),
            Some(_) => nothing(),
        };
        #[cfg(test)]
        if made.untold.is_none() {
            self.cx().fault_here(
                FaultAt::Worded,
                &group_name(tk, members.first().unwrap_or(group)),
            );
        }
        if let Some(guessed) = made
            .guessed
            .as_deref()
            .filter(|it| it.untold.is_none() && self.in_a_trial.is_none() && !self.no_advice)
        {
            in_hand.set(guessed);
            sink.waited.fits.replace(Some(Vec::new()));
            (self.cx()).run_recording(cost, at, &sink, tk, task);
            told.say_what_would_fit(&sink.waited.fits.take().unwrap_or_default());
        }
        if let Some(mut stopped) = stopped(told.goals.clone()) {
            if let (Err(had), Err(to)) = (told.result, &mut stopped.result) {
                let guessed = |it: &_| matches!(it, crate::elab::error::Related::Guessed { .. });
                to.related.extend(had.related.into_iter().filter(guessed));
            }
            stopped.notes.extend(
                told.notes
                    .into_iter()
                    .filter(|it| it.kind == NoteKind::LargeSolution),
            );
            return stopped;
        }
        if let (Err(e), Some(Matter::KernelRejected(RefusedByTheKernel { .. }))) =
            (&mut told.result, made.stop.as_ref().map(|it| &it.matter))
            && e.at_a_limit()
        {
            e.message.append(crate::m![match made.stop.as_ref().is_some_and(|it| it.text.is_some()) {
                true => " — what met the limit is a question that antt put to the kernel while it read this text".to_string(),
                false => " — the declaration's elaboration had ended; what met the limit is the kernel's check of the finished term".to_string(),
            }, self.what_the_kernel_unfolded()]);
            (told.notes).extend(self.the_way_round_a_chain(tk, group, (made, tree)));
        }
        if let (Some(stop), Err(e)) = (after_the_kernel(made), &mut told.result)
            && let taken = made.one_charge.unwrap_or(self.globals.limits().max_steps)
            && let Some(TaskStopped::Limit(limit, _)) =
                self.stopped_by(stop, (made, taken), &GiveupSink::default())
        {
            let said = format!(
                "the kernel refused this declaration. antt then elaborated it again to say more exactly what is wrong, and gave that up at a limit, so the refusal is told in plain words. Raising the limit would not admit the declaration. The limit: {}",
                limit.message
            );
            told.notes
                .push(Note::new(e.span, NoteKind::WhichRunIsTold, said));
            e.cut_short = Some(CutShort::ByALimit);
        }
        // (words that lack the core's refusal, or that blame another than it does, give way to its findings, told plainly)
        let by_the_kernel = said;
        let plainly = |no: &Finding| match &no.matter {
            Matter::KernelRejected(RefusedByTheKernel { refused })
                if let Some(words) = by_the_kernel.get(refused.sentence.0 as usize) =>
            {
                ElabError::of_kernel(words, span(no.at))
            }
            Matter::BySession(k) => ElabError::from(back.refused[*k as usize].clone()),
            Matter::ByATactic { answer, .. } => {
                let code = &made.nos[*answer as usize].0.code;
                crate::elab::shows::told::plainly(
                    no,
                    &format!("; antt could not word why, so only its code is shown: {code}"),
                )
            }
            _ => crate::elab::shows::told::plainly(
                no,
                "; antt could not word it, so only its code is shown (antt's docs/elaborator/codes says what it means)",
            ),
        };
        // (behind the kernel's answer the stops tell where the run for words stood)
        let a_stop =
            |it: &Finding| after_the_kernel(made).is_some_and(|stop| stop.code() == it.code());
        let also = |first: &'_ Finding| {
            Vec::from_iter(first.also.iter().filter(|it| !a_stop(it)).map(plainly))
        };
        let found = made
            .stop
            .as_ref()
            .map(|first| plainly(first).and_also(also(first)));
        let blamed = |e: &ElabError| {
            let others = |e: &ElabError| e.kind == ElabErrorKind::DependsOnUnadmitted;
            let whom = |e: &ElabError| {
                1 << (u8::from(e.at_a_limit())
                    + 2 * u8::from(e.blames_antt())
                    + 4 * u8::from(others(e)))
            };
            e.and_the_others().map(whom).fold(0u8, |all, it| all | it)
        };
        let broke = |e: &ElabError| found.as_ref().map(blamed) != Some(blamed(e));
        let said = match (&told.result, &made.stop) {
            _ if made.untold.is_some() => Some(made.broke.last().cloned().unwrap_or_default()),
            (Err(e), Some(_)) if !broke(e) => None,
            (Err(e), _) => Some(e.plain_words()),
            (Ok(_), Some(_)) => Some("a refusal was not worded".into()),
            (Ok(_), None) => None,
        };
        let unworded = said.is_some();
        if let Some(said) = said {
            let met = told.result.as_ref().err().and_then(|e| e.limit);
            let met = met.or(made.untold.flatten().map(host::old_limit));
            let by = told
                .result
                .as_ref()
                .err()
                .and_then(|e| e.cut_short)
                .unwrap_or(CutShort::ByALimit);
            told.result = found.map_or(Ok(Vec::new()), Err);
            (told.goals, told.unsolved) = Default::default();
            match met {
                Some(_) if told.result.as_ref().is_err_and(ElabError::at_a_limit) => {}
                Some(met) => {
                    let said = match by {
                        _ if met == Limit::Body => "antt has decided this declaration, and to put what it found into words it needs the body of a definition that it was not handed".into(),
                        CutShort::ByALimit => format!(
                            "antt met a limit after it had decided this declaration, while it put what it found into words; a larger limit gives them. The limit: {}",
                            met.name()
                        ),
                        CutShort::AtACeiling => "antt has decided this declaration, and what it found takes too long to put into words. No `--step-limit` changes that".into(),
                    };
                    told.notes
                        .push(Note::new(at, NoteKind::WhichRunIsTold, said));
                    if let Err(e) = &mut told.result {
                        e.cut_short = Some(by);
                    }
                }
                // (a panic is noted with the run)
                None if !made.broke.is_empty()
                    || self.caught.borrow()[caught..]
                        .iter()
                        .any(|it| it.during == ItsOwnRun) => {}
                None => {
                    let said = crate::report::internal_note(said);
                    told.notes.push(Note::new(at, NoteKind::Internal, said));
                }
            }
        }
        with_the_unworded(&mut told.notes, (made, tree), &name, unworded);
        if told.goals.is_empty() {
            told.goals = plain();
        }
        if let Some(Matter::KernelRejected(RefusedByTheKernel { refused })) =
            made.stop.as_ref().map(|it| &it.matter)
            && refused.limit.is_some()
        {
            told.goals
                .iter_mut()
                .for_each(|g| g.met_before_a_stop = true);
        }
        match (made.unsolved.first(), &told.result) {
            (None, _) => told.unsolved.clear(),
            (Some(first), Ok(_)) if told.unsolved.is_empty() => {
                use crate::report::{Obligation, Origin, OriginKind};
                use antt_tree::finding::Meta;
                let (kind, at) = match first.open {
                    Meta::Blank(b) => (
                        OriginKind::Placeholder,
                        made.told.blanks.get(b.0 as usize).map(|it| it.at),
                    ),
                    Meta::Level(k) => (
                        OriginKind::Level,
                        made.told.level_blanks.get(k as usize).map(|it| it.0),
                    ),
                };
                let at = at.unwrap_or(tree[tree.root()].name.at);
                told.unsolved.push(Obligation {
                    id: "?0".into(),
                    span: span(at),
                    origin: Origin {
                        kind,
                        head: None,
                        binder: None,
                        from: None,
                        site: span(at),
                        describe: "what is left out here".into(),
                    },
                    ty: crate::report::Shown::text("…"),
                    constraints: Vec::new(),
                    decided_by: Vec::new(),
                    note: None,
                });
            }
            _ => {}
        }
        told
    }

    /// The kernel's refusal of a derived definition, if that is what stopped the run.
    fn of_what_is_derived(&self, made: &Made, said: &[Refusal]) -> Option<ElabError> {
        use crate::matter::{internal, kernel_rejected::Finding as F};
        use antt_tree::finding::{Internal, KernelRejected as K, Matter, Said, Thing};
        let (stop, home) = (made.stop.as_ref()?, &self.table.home);
        let of = |definition: Thing, Said(k)| {
            let named = (made.told.names.iter()).find(|it| Thing::Bare(it.0) == definition);
            let whole = named.map_or("_", |it| &it.1);
            (
                found::known_to_the_kernel_as(&self.kernel_prefix, whole, home.short(whole)),
                // (none: it was not yet handed to the kernel)
                found::sentence_of_the_kernel(&said.get(k as usize).map_or_else(
                    || {
                        format!(
                            "building `{}` met a limit of this run (steps or memory)",
                            home.short(whole)
                        )
                    },
                    |it| it.message.clone(),
                )),
            )
        };
        let at = span(stop.at);
        if let Some(antt_tree::rows::Kernel::Record(_)) = made.rows.first().map(|it| it.kernel) {
            let met = match (
                &stop.matter,
                self.stopped_by(stop, (made, made.steps), &GiveupSink::default()),
            ) {
                (_, Some(TaskStopped::Limit(_, met))) => met,
                (Matter::KernelRejected(K::RefusedByTheKernel { refused }), _) => {
                    use antt_terms::{store::Resource, syntax::ArenaFull};
                    let (resource, steps) = (
                        said[refused.sentence.0 as usize].limit?,
                        self.globals.limits().max_steps,
                    );
                    let limit = match resource {
                        Resource::TermArena(ArenaFull::Table { entries, .. }) => entries,
                        Resource::StoreBytes => self.globals.limits().max_bytes,
                        _ => steps,
                    };
                    let (bytes, steps) = (made.peak_bytes, made.steps.min(steps));
                    antt_terms::store::ResourceLimitExceeded {
                        resource,
                        bytes,
                        limit,
                        steps,
                    }
                    .into()
                }
                _ => return None,
            };
            let no = ElabError::of(at, F::BuildingProjectionFunctionsMetALimit { met });
            return Some(no.limited_by(Some(met.limit())));
        }
        Some(match stop.matter {
            Matter::KernelRejected(K::DerivedDefinitionAtTooLargeALevel {
                definition,
                sentence,
            }) => {
                let (definition, sentence) = of(definition, sentence);
                ElabError::of(
                    at,
                    F::DerivedDefinitionAtTooLargeALevel {
                        definition,
                        sentence,
                    },
                )
            }
            Matter::KernelRejected(K::DerivedDefinitionMetALimit {
                definition,
                limit,
                sentence,
            }) => {
                let ((definition, sentence), limit) =
                    (of(definition, sentence), limit.map(host::old_limit));
                ElabError::of(
                    at,
                    F::DerivedDefinitionMetALimit {
                        definition,
                        limit,
                        sentence,
                    },
                )
                .limited_by(limit)
            }
            Matter::KernelRejected(K::PreparingTheDerivedDefinitionsMetALimit {
                data,
                limit,
                asked,
            }) => {
                #[expect(clippy::disallowed_methods, reason = "the declaration in hand")]
                let (d, ts) = (
                    self.globals.data(antt_terms::syntax::DataId(data))?,
                    self.globals.terms(),
                );
                let mut sentence = self.a_limit(limit, made.steps, made).0.message;
                if let Some((c, (later, earlier))) = asked {
                    let c = &d.cons[c as usize];
                    let field = |k: u32| match &*ts.name_str(ts.field(c.fields, k as usize).0) {
                        "_" => format!("field {}", k + 1),
                        name => format!("field {} (`{}`)", k + 1, crate::names::shown(name)),
                    };
                    sentence += &format!(
                        " — it stopped while deciding which fields of this declaration's constructors depend on which; the comparison under way asked whether the type of {} of constructor `{}` depends on {}. antt finds out by comparing the type with a copy that has a new variable in the earlier field's place, which is costly when the type takes many steps to unfold. To get past it: give the run more room, write field types that unfold in fewer steps, or name such a type with a definition not marked `abbrev` (antt does not unfold it, so the field counts as depended on at once)",
                        field(later),
                        crate::names::shown(c.name.rsplit('.').next().unwrap_or(&c.name)),
                        field(earlier),
                    );
                }
                let named = |it: &antt_terms::data::SortDecl| {
                    *found::known_to_the_kernel_as(
                        &self.kernel_prefix,
                        &it.name,
                        home.short(&it.name),
                    )
                };
                let (sorts, limit) = (
                    d.sorts.iter().map(named).collect(),
                    Some(host::old_limit(limit)),
                );
                let sentence = found::sentence_of_the_kernel(&sentence);
                ElabError::of(
                    at,
                    F::PreparingTheDerivedDefinitionsMetALimit {
                        sorts,
                        limit,
                        sentence,
                    },
                )
                .limited_by(limit)
            }
            Matter::Internal(Internal::DerivedDefinitionRejectedByTheKernel {
                definition,
                sentence,
            }) => {
                let (definition, sentence) = of(definition, sentence);
                ElabError::of(
                    at,
                    internal::Finding::DerivedDefinitionRejectedByTheKernel {
                        definition,
                        sentence,
                    },
                )
            }
            _ => return None,
        })
    }

    /// How the core's run stopped, if a limit or a fault of its own stopped it.
    fn stopped_so(&self, (made, steps): (&Made, u64), sink: &GiveupSink) -> Option<TaskStopped> {
        let stop = made.stop.as_ref()?;
        let (met, most) = (refining::stopped_at(stop), self.globals.limits().max_steps);
        let again =
            after_the_kernel(made).filter(|_| matches!(met, Ok(Some(Limit::Steps | Limit::Bytes))));
        sink.whole_limit
            .set(again.map(|_| (most, made.one_charge.unwrap_or(most))));
        let stopped = self.stopped_by(again.unwrap_or(stop), (made, steps), sink);
        if again.is_none() || met != Ok(Some(Limit::Bytes)) {
            return stopped;
        }
        // (what is said of two calls speaks of steps)
        sink.comparison.failed.take();
        let (refusal, figures) = self.a_limit(antt_tree::finding::Limit::Bytes, most, made);
        Some(TaskStopped::Limit(refusal, figures.into()))
    }

    /// The words and figures of a limit that was met after so many steps.
    fn a_limit(
        &self,
        met: antt_tree::finding::Limit,
        steps: u64,
        made: &Made,
    ) -> (Refusal, antt_terms::store::ResourceLimitExceeded) {
        use antt_terms::store::{Resource, ResourceLimitExceeded};
        use antt_tree::finding::Limit;
        use antt_values::level::MOST_PARAMETERS;
        let limits = self.globals.limits();
        let most = limits.max_steps.min(self.in_a_trial.unwrap_or(u64::MAX));
        let (resource, limit) = match met {
            Limit::Steps => (Resource::Steps, most),
            Limit::Toil => (Resource::Toil, most),
            Limit::Bytes => (Resource::StoreBytes, limits.max_bytes),
            Limit::Stack => (Resource::Stack, limits.stack.bytes() as u64),
            Limit::Rows => (Resource::Rows, 0),
            Limit::ForAll => (Resource::Rows, antt_text::words::FOR_ALL_TASKS),
            Limit::Ids if self.most_levels >= MOST_PARAMETERS as usize => {
                (Resource::Ids, MOST_PARAMETERS.into())
            }
            Limit::Ids => (Resource::Ids, 0),
            Limit::Arena | Limit::Memory => (Resource::Memory, 0),
            Limit::Body => (Resource::Body, 0),
        };
        let bytes = made.peak_bytes;
        let figures = ResourceLimitExceeded {
            resource,
            bytes,
            limit,
            steps,
        };
        let words = antt_text::words::in_words(&figures).to_string();
        let mut refusal = Refusal::new(antt_terms::ErrorKind::ResourceLimit, words);
        refusal.limit = Some(resource);
        (refusal, figures)
    }

    fn stopped_by(
        &self,
        stop: &Finding,
        (made, taken): (&Made, u64),
        sink: &GiveupSink,
    ) -> Option<TaskStopped> {
        use antt_tree::finding::{Internal, KernelRejected, Matter};
        match &stop.matter {
            Matter::KernelRejected(KernelRejected::ElaborationMetALimit { met, stopped }) => {
                let (refusal, figures) = self.a_limit(*met, taken, made);
                sink.at.set(stopped.at.map(span));
                Some(TaskStopped::Limit(refusal, figures.into()))
            }
            Matter::Internal(Internal::ElaborationStoppedOnAnInternalCheck { what, at }) => {
                sink.at.set(at.map(span));
                Some(TaskStopped::Bug(
                    made.broke.first().map_or(*what, |it| it).to_string(),
                ))
            }
            _ => None,
        }
    }
}
