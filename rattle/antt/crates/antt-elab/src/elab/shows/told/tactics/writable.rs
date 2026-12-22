// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The note that shows the proof which `search` has found, and whether its reader can write it.

use crate::elab::shows::kcx::*;
use crate::elab::shows::termmap::{Bounded, map_vars, visiting_at_most};
use crate::elab::shows::{Cx, Elab, KernelRef, WrittenHere};
use crate::hash::Map;
use antt_terms::globals::ItemRef;
use antt_terms::syntax::{ConRef, DataId, DefId, Ix, Name, RecordId, Terms, Tm as K, TmId};
use std::sync::Arc;

/// Where the call stands, with the levels of the variables that its author can write.
pub(super) struct On<'o, 'a> {
    pub el: &'o Elab<'a>,
    pub cx: &'o Cx,
    pub reach: Vec<u32>,
}

enum Declared {
    Def(DefId),
    Con(ConRef),
}

impl<'a> On<'_, 'a> {
    fn def_read(&self, d: DefId) -> Option<crate::elab::shows::seen::DefIface<'a>> {
        self.el.def_read(d)
    }

    fn data_read(&self, d: DataId) -> Option<&'a antt_terms::data::DataDecl> {
        self.el.data_read(d)
    }

    fn record_read(&self, r: RecordId) -> Option<&'a antt_terms::record::RecordDecl> {
        self.el.record_read(r)
    }

    fn field_hidden(&self, r: RecordId, field: u32) -> bool {
        self.el.field_is_hidden(r, field as usize)
    }

    fn can_write(&self, name: &str) -> Option<()> {
        self.el.can_write(self.cx, name).map(|_| ())
    }

    fn a_path_leads_to(&self, item: TmId) -> bool {
        self.el.seen.a_path_leads_to(self.el.terms().get(item))
    }

    fn argument_names(&self, of: Declared) -> Option<Vec<Option<()>>> {
        let want = match of {
            Declared::Def(d) => [KernelRef::Def(d), KernelRef::Sealed(d)],
            Declared::Con(c) => [KernelRef::Con(c); 2],
        };
        Some(
            self.el
                .seen
                .row_of_kernel(&want)?
                .telescope
                .iter()
                .map(|it| it.as_ref().map(|_| ()))
                .collect(),
        )
    }

    fn written_names(&self, st: &mut Reader<'_, '_>) -> Vec<Option<Arc<str>>> {
        self.cx
            .by_live_names(st, self.el, &[], self.cx.k.lvl().0, |scope, _| {
                let written = |l| {
                    Some(scope.facts(l))
                        .filter(|it| scope.writable(l) && it.shadows.is_empty())
                        .map(|it| it.hint)
                };
                (0..self.cx.k.lvl().0 as usize).map(written).collect()
            })
    }

    fn show_tm_with_texts(
        &self,
        st: &mut Reader<'_, '_>,
        t: (TmId, &WrittenHere),
        of: Option<&Val>,
        texts: antt_text::copy::Texts,
    ) -> Option<crate::message::Part> {
        self.el.show_tm_with_texts(self.cx, st, t, of, texts)
    }
}

/// `over`: the proof `found` over a variable for each of the `listed` terms, which is shown by its text where it cannot be written as it reads back.
pub(super) fn note(
    on: &On<'_, '_>,
    st: &mut Reader<'_, '_>,
    (found, of): (TmId, &Val),
    (over, listed): (TmId, &[(TmId, Arc<str>)]),
    (signature, at_the_end): (bool, &str),
) -> String {
    let (place, would) = match signature {
        true => (
            "a signature (or in a `data` or `record` declaration, which is all signature)",
            "make this another type",
        ),
        false => (
            "the body of an `abbrev`, with which others compute wherever it unfolds",
            "give the `abbrev` another value",
        ),
    };
    let here = on.el.what_the_text_writes(on.cx, st, found);
    let (ts, reads) = (on.el.terms(), st.reads().reads.len());
    // (the kernel types a proof that may hold a field, which reads all its records)
    let mut a_field = false;
    ts.for_each_reachable(&[found], |_, node| {
        a_field |= matches!(node, K::Proj(..) | K::Rec(_) | K::Meta(_))
    });
    let typed =
        a_field && st.within(50_000, |st| on.cx.k.check(st, found, *of).is_ok()) == Some(true);
    st.reads();
    let as_written = visiting_at_most(on.el.seen.stack(), crate::elab::shows::SHOWN_STEPS, |s| {
        let (mut writable, mut texts) = (Writable::at(on, (&mut *st, reads), &[]), Vec::new());
        let n = listed.len() as u32;
        let shown = map_vars(ts, s, over, 0, &mut |_, under, x| {
            let free = x.0.checked_sub(under)?;
            let Some((term, text)) = (free < n).then(|| &listed[(n - 1 - free) as usize]) else {
                return Some(ts.add(K::Var(Ix(x.0 - n))));
            };
            let term = crate::elab::termmap::shifted(ts, *term, 0, under);
            Some(if writable.holds(ts, st, term, under) {
                term
            } else {
                texts.push((ts.add(K::I0), text.clone()));
                texts[texts.len() - 1].0
            })
        });
        (with_heads_applied(ts, s, shown), texts.into())
    });
    let (as_written, texts) = as_written.unwrap_or((found, [].into()));
    let (as_written, texts) = with_blanks(on, ts, (&mut *st, reads), as_written, texts);
    let shown = on.show_tm_with_texts(st, (as_written, &here), Some(of), texts.clone());
    let (whole, as_written, texts) = match shown {
        Some(shown) => (shown, as_written, texts),
        None => {
            let shown = on.show_tm_with_texts(st, (found, &here), None, [].into());
            (shown.expect("no text is listed"), found, [].into())
        }
    };
    let untold =
        matches!(&whole, crate::message::Part::Term(it) if it.has_a_field_of_no_known_record());
    let whole = whole.print().into_text();
    let shown = clip(whole.clone());
    let shows_a_blank = texts.iter().any(|(_, text)| &**text == BLANK)
        && (shown.split(|c: char| c.is_whitespace() || "(){}⦃⦄".contains(c)))
            .any(|word| word == BLANK);
    let all_shown =
        crate::report::is_quoted_whole(&whole) && !whole.ends_with(antt_text::print::CUT_MARKER);
    let mut holds = |reads| {
        Writable::at(on, (&mut *st, reads), &texts).holds_as_shown(ts, st, (as_written, &here))
    };
    let offered = holds(reads)
        && !whole.contains('‹')
        && (!untold || !all_shown || typed && holds(usize::MAX));
    let choose = match (offered, all_shown) {
        (true, true) if shows_a_blank => {
            "write that term in place of the call of `search` (`_` is an argument that cannot be written here, and that antt finds by itself)"
        }
        (true, true) => "write that term in place of the call of `search`",
        (_, false) => {
            "write a term in place of the call of `search` (the one that is shown is cut short)"
        }
        (false, true) => {
            "write a term in place of the call of `search` (antt does not know that the one shown can be written here: it may name what cannot be named at this place, be in the kernel's own syntax, or hold an entry of the list under a binder that `search` made, where a tactic in the entry may find something else)"
        }
    };
    format!(
        "`search` stands in {place}, so the proof that it found is part of what others read: `{shown}`. There is no `Prop`, and another proof would {would}. To choose the proof yourself, {choose}. `search` tries a listed term, then `refl`, then, of hypotheses that fit alike, the one that is bound last in the text, which need not be the last that a goal lists. Where all that finds nothing, it tries the fields of a hypothesis that is a record{at_the_end}"
    )
}

fn clip(s: String) -> String {
    const MAX: usize = 4_000;
    if s.len() <= MAX {
        return s;
    }
    let mut end = MAX;
    while !s.is_char_boundary(end) {
        end -= 1;
    }
    // (a print that was stopped does not hold the whole term)
    let (over, all) = match s.strip_suffix(antt_text::print::CUT_MARKER) {
        Some(begun) => ("over ", begun.len()),
        None => ("", s.len()),
    };
    let more = all.saturating_sub(end);
    format!("{}… [{over}{more} more characters]", &s[..end])
}

struct Writable<'o, 'a> {
    on: &'o On<'o, 'a>,
    names: Vec<Option<std::sync::Arc<str>>>,
    known: Map<(TmId, u32), bool>,
    mentioned: Vec<bool>,
    texts: &'o [(TmId, std::sync::Arc<str>)],
    reads: usize,
}

impl<'o, 'a> Writable<'o, 'a> {
    fn at(
        on: &'o On<'o, 'a>,
        (st, reads): (&mut Reader<'_, '_>, usize),
        texts: &'o [(TmId, std::sync::Arc<str>)],
    ) -> Self {
        let reach = &on.reach;
        let names: Vec<_> = (on.written_names(st).into_iter().zip(0..))
            .map(|(name, level)| name.filter(|_| reach.contains(&level)))
            .collect();
        Writable {
            on,
            mentioned: vec![false; names.len()],
            names,
            texts,
            reads,
            known: Map::default(),
        }
    }

    fn holds(&mut self, ts: &Terms, st: &Reader<'_, '_>, t: TmId, under: u32) -> bool {
        st.probe_stack();
        if let Some(&known) = self.known.get(&(t, under)) {
            return known;
        }
        if let Some((_, text)) = self.texts.iter().find(|(at, _)| *at == t) {
            return under == 0 || &**text == BLANK;
        }
        let whole_name: Option<Option<&str>> = match ts.get(t) {
            K::Def(d, _) => Some(self.on.def_read(d).map(|d| &**d.name)),
            K::Con(c, _) | K::PathCon(c, _) => {
                let decl = self.on.data_read(c.data);
                Some(
                    decl.and_then(|d| d.cons.get(c.con as usize))
                        .map(|c| &*c.name),
                )
            }
            K::DataTy(s, _) => {
                let decl = self.on.data_read(s.data);
                Some(
                    decl.and_then(|d| d.sorts.get(s.sort as usize))
                        .map(|s| &*s.name),
                )
            }
            K::RecordTy(r, _) => Some(self.on.record_read(r).map(|r| &*r.name)),
            _ => None,
        };
        let here = match (whole_name, ts.get(t)) {
            (Some(name), _) => {
                name.is_some_and(|name| self.on.can_write(name).is_some())
                    || self.on.a_path_leads_to(t)
            }
            (None, K::Var(Ix(i))) if i < under => true,
            (None, K::Var(Ix(i))) => (self.names.len().checked_sub(1 + (i - under) as usize))
                .is_some_and(|level| {
                    self.mentioned[level] = true;
                    self.names[level].is_some()
                }),
            (None, K::Lit(_) | K::Type(_) | K::I0 | K::I1) => true,
            (None, K::App(..) | K::Lam(..) | K::Pi(..)) => true,
            (None, K::Proj(_, f)) => !self.may_be_private(ts, st, f),
            (None, K::Rec(all)) => {
                !(0..all.len()).any(|j| self.may_be_private(ts, st, ts.field(all, j).0))
            }
            (None, K::ILam(..) | K::ExtLam(..) | K::ExtApp(_) | K::Ext(..) | K::CofEq(..)) => true,
            (None, K::ExtBody(_, ends)) => ts.as_path_boundary(ends).is_some(),
            (None, K::Sys(_)) => ts.as_path_boundary(t).is_some(),
            (None, K::RecTy(_) | K::Let(..) | K::Elim(..)) => true,
            _ => false,
        };
        let all = here
            && (ts.children_under(t).into_iter())
                .all(|(part, more)| self.holds(ts, st, part, under + more));
        self.known.insert((t, under), all);
        all
    }

    fn may_be_private(&self, ts: &Terms, st: &Reader<'_, '_>, label: Name) -> bool {
        (st.reads_noted().reads.iter().take(self.reads)).any(|read| {
            let ItemRef::Record(r) = read.item() else {
                return false;
            };
            let all = self.on.record_read(r).map(|it| it.fields);
            all.is_some_and(|all| {
                (0..all.len())
                    .any(|j| ts.field(all, j).0 == label && self.on.field_hidden(r, j as u32))
            })
        })
    }

    fn holds_as_shown(
        mut self,
        ts: &Terms,
        st: &mut Reader<'_, '_>,
        (t, here): (TmId, &WrittenHere),
    ) -> bool {
        let depth = self.names.len();
        self.holds(ts, st, t, 0)
            && (0..depth)
                .filter(|&level| self.mentioned[level])
                .all(|level| {
                    let variable = ts.add(K::Var(Ix((depth - 1 - level) as u32)));
                    let printed =
                        (self.on).show_tm_with_texts(st, (variable, here), None, [].into());
                    (self.names[level].as_ref().zip(printed))
                        .is_some_and(|(written, printed)| **written == *printed.print())
                })
    }
}

const BLANK: &str = "_";

fn with_blanks(
    on: &On<'_, '_>,
    ts: &Terms,
    (st, reads): (&mut Reader<'_, '_>, usize),
    t: TmId,
    texts: antt_text::copy::Texts,
) -> (TmId, antt_text::copy::Texts) {
    let (mut writable, mut blanks) = (Writable::at(on, (&mut *st, reads), &texts), Vec::new());
    let shown = writable.with_blanks(ts, st, t, (0, true), &mut blanks);
    if blanks.is_empty() || !writable.holds(ts, st, shown, 0) {
        return (t, texts);
    }
    let blanks = blanks.into_iter().map(|at| (at, BLANK.into()));
    (shown, texts.iter().cloned().chain(blanks).collect())
}

impl Writable<'_, '_> {
    fn with_blanks(
        &mut self,
        ts: &Terms,
        st: &Reader<'_, '_>,
        t: TmId,
        (under, checked): (u32, bool),
        blanks: &mut Vec<TmId>,
    ) -> TmId {
        st.probe_stack();
        if self.holds(ts, st, t, under) {
            return t;
        }
        if let K::Lam(x, body) = ts.get(t) {
            let body = self.with_blanks(ts, st, body, (under + 1, checked), blanks);
            return ts.add(K::Lam(x, body));
        }
        let (head, mut arguments) = match ts.get(t) {
            K::Con(_, fields) => (t, ts.arg_vec(fields)),
            _ => spine_of(ts, t),
        };
        let declared = self.declared(ts, head, arguments.len());
        for k in (0..arguments.len()).rev() {
            let told = !self.holds(ts, st, arguments[k], under)
                && (declared.as_ref()).is_some_and(|(types, explicit)| {
                    let (mut j, index) = (k + 1, |j: usize| (j - k - 1) as u32);
                    while j < arguments.len() && !antt_text::print::occurs(ts, types[j], index(j)) {
                        j += 1;
                    }
                    let tells = match arguments.get(j) {
                        Some(&later) if explicit[j] => self.tells_of_its_type(ts, st, later, under),
                        Some(_) => None,
                        None => checked.then_some(Tells::All),
                    };
                    tells.is_some_and(|tells| stands_bare(ts, types[j], tells, index(j)))
                });
            arguments[k] = match told {
                true => {
                    blanks.push(ts.add(K::I0));
                    blanks[blanks.len() - 1]
                }
                false => self.with_blanks(ts, st, arguments[k], (under, false), blanks),
            };
        }
        match ts.get(head) {
            K::Con(c, _) => ts.add(K::Con(c, ts.args(&arguments))),
            _ => (arguments.into_iter()).fold(head, |f, x| ts.add(K::App(f, x))),
        }
    }

    fn declared(&self, ts: &Terms, head: TmId, arguments: usize) -> Option<(Vec<TmId>, Vec<bool>)> {
        let (of, mut rest, parameters) = match ts.get(head) {
            K::Def(d, _) => (Declared::Def(d), self.on.def_read(d)?.ty, 0),
            K::Con(c, _) => {
                let data = self.on.data_read(c.data)?;
                let ty = data.cons.get(c.con as usize)?.ctor_ty;
                (Declared::Con(c), ty, data.nparams())
            }
            _ => return None,
        };
        if let K::SubTy(a, _, _) = ts.get(rest) {
            rest = a;
        }
        let mut types = Vec::with_capacity(parameters + arguments + 1);
        while types.len() < parameters + arguments {
            let K::Pi(_, a, b) = ts.get(rest) else {
                return None;
            };
            types.push(a);
            rest = b;
        }
        types.push(rest);
        let names = self.on.argument_names(of)?;
        let explicit = (0..arguments).map(|k| matches!(names.get(k), Some(None)));
        Some((types.split_off(parameters), explicit.collect()))
    }

    fn tells_of_its_type(
        &mut self,
        ts: &Terms,
        st: &Reader<'_, '_>,
        t: TmId,
        under: u32,
    ) -> Option<Tells> {
        let mut head = t;
        while let K::App(f, _) | K::Proj(f, _) = ts.get(head) {
            head = f;
        }
        let tells = match ts.get(head) {
            K::Var(_) | K::Def(..) => Tells::All,
            K::Con(c, _) if head == t => Tells::After(self.on.data_read(c.data)?.nparams()),
            _ => return None,
        };
        self.holds(ts, st, t, under).then_some(tells)
    }
}

#[derive(Clone, Copy)]
enum Tells {
    All,
    After(usize),
}

fn spine_of(ts: &Terms, t: TmId) -> (TmId, Vec<TmId>) {
    let (mut head, mut arguments) = (t, Vec::new());
    while let K::App(f, x) = ts.get(head) {
        arguments.push(x);
        head = f;
    }
    arguments.reverse();
    (head, arguments)
}

fn stands_bare(ts: &Terms, ty: TmId, tells: Tells, index: u32) -> bool {
    let mut parts = match (tells, spine_of(ts, ty)) {
        (Tells::All, _) => vec![ty],
        (Tells::After(parameters), (head, arguments)) if matches!(ts.get(head), K::DataTy(..)) => {
            arguments.into_iter().skip(parameters).collect()
        }
        _ => return false,
    };
    while let Some(part) = parts.pop() {
        let (head, arguments) = spine_of(ts, part);
        match ts.get(head) {
            K::Var(Ix(i)) if i == index && head == part => return true,
            K::DataTy(..) | K::RecordTy(..) => parts.extend(arguments),
            K::Con(_, fields) => parts.extend(ts.arg_vec(fields)),
            _ => {}
        }
    }
    false
}

fn with_heads_applied(ts: &Terms, s: &mut Bounded, t: TmId) -> TmId {
    use crate::elab::shows::termmap::{Steps, map_nodes, subst0};
    s.probe();
    map_nodes(ts, s, t, 0, false, &mut |s, _, node| {
        let (mut head, mut arguments) = (node, Vec::new());
        while let K::App(f, x) = ts.get(head) {
            arguments.push(x);
            head = f;
        }
        let applies = match ts.get(head) {
            K::The(..) => true,
            K::Lam(..) => !arguments.is_empty(),
            _ => false,
        };
        if !applies {
            return None;
        }
        loop {
            head = match ts.get(head) {
                K::The(_, u) => u,
                K::Lam(_, body) if !arguments.is_empty() => {
                    let x = arguments.pop().expect("there is one");
                    subst0(ts, s, body, x)
                }
                _ => break,
            };
        }
        let applied = (arguments.into_iter().rev()).fold(head, |f, x| ts.add(K::App(f, x)));
        Some(with_heads_applied(ts, s, applied))
    })
}
