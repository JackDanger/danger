// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The parts that the group puts to the kernel.

use crate::told::meta;
use crate::wait::On;
use crate::{El, Res};
use antt_tree::finding::parts::{ForTheKernel, Refused};
use antt_tree::finding::{CannotInfer, KernelKind, KernelRejected, Limit};
use antt_tree::ids::Table;
use antt_tree::made::{About, Answer, Part, Role, What};
use antt_tree::syntax::DeclKind;
use antt_tree::{Finding, Place};
pub use antt_values::globals::Body;
use antt_values::hash::Map;
use antt_values::write::definition_of;
use antt_values::{BlankId, DefId, FIRST_BLANK, GONE, Held, Machine, Node, SymId, Tm, Writer};

#[derive(Default)]
pub struct State {
    pub writer: Writer,
    reads: Vec<(u8, u32)>,
    /// the run has ended, and only words are sought
    pub decided: bool,
    /// the part at which an earlier run ended
    pub known: Option<Unaccepted>,
    /// this run's last part, if the kernel did not say yes to it
    pub last: Option<Unaccepted>,
    /// how many of the writer's mentions are those of parts that stand
    pub mentioned: usize,
    /// the definitions that this run has put and that stand; those that it has withdrawn
    pub own: Vec<(DefId, Own)>,
    pub withdrawn: Map<DefId, Own>,
}

/// Its name, and its type and body if it unfolds everywhere.
pub type Own = (String, Option<[Tm; 2]>);

/// A part to which the kernel did not say yes, with its answer. An item is known again by its name, a question by its bytes.
#[derive(Clone)]
pub struct Unaccepted(Result<String, Vec<u8>>, pub Answer);

/// A read on the wire: table 0, kind 1.
const BODY_OF_A_DEFINITION: u8 = 1;

/// What is asked of closed terms.
#[derive(Clone, Copy)]
pub enum Question {
    /// a type and a term
    Has(Tm, Tm),
    /// two terms and their type
    Equal(Tm, Tm, Tm),
}

impl<'a> El<'a, '_> {
    /// A closed term with the solutions put in.
    pub fn finished(&mut self, t: Tm) -> Tm {
        let (cx, began) = (self.empty_cx(), self.m.meter.steps());
        self.m.given_up_met = None;
        let t = self.in_phase(antt_tree::made::Phase::Zonking, |el| el.m.zonk(cx.k, t));
        let writer = &mut self.items.writer;
        writer.open = writer.open.max(self.m.given_up_met.take().map(Ok));
        self.did(antt_tree::made::Doing::WritingOut, None, began, Some(t));
        self.helpers_named(t)
    }

    /// Notes the type of a closed term, for the check that solutions are written as found (`are_held`).
    pub(crate) fn note_closed_type(&mut self, t: Tm, ty: Tm, held: Held) {
        let top = self.empty_cx().k;
        self.m.is_of_type(t, top, Err((ty, held)));
    }

    /// The names of the group's level parameters, which every item takes but a symbol.
    pub fn level_names(&self) -> Vec<&'a str> {
        let (tree, root) = (self.tree, self.tree.root());
        let d = match tree[root].kind {
            DeclKind::Mutual(members) => tree[members][0],
            _ => root,
        };
        tree[tree[d].levels]
            .iter()
            .map(|l| tree.name(l.name))
            .collect()
    }

    /// Tells the session what the evaluator has read. `false`: among it is a body that the group may not see yet.
    pub(crate) fn hand_in_reads(&mut self) -> bool {
        let reads = &mut self.items.reads;
        reads.clear();
        self.m.reads_so_far(|what, id| reads.push((what, id)));
        let bodies = reads.iter().filter(|it| it.0 == BODY_OF_A_DEFINITION);
        self.told.bodies_read.extend(bodies.map(|it| it.1));
        if let Some(it) = self.m.felt() {
            self.looks.felt(crate::limit_of(it));
        }
        self.looks.has_read(reads)
    }

    /// What a writer has met in a term for the kernel or a task was given up, or is open.
    pub fn holds_what_is_gone(&mut self, open: Result<BlankId, u32>, at: Place) -> Finding {
        let gone = |el: &mut Self, p: u32| {
            let l = el.m.level_param(p);
            let l = el.m.solved_level(l);
            el.m.terms.level_pairs(l).any(|it| it.0 == GONE)
        };
        let mut levels = (FIRST_BLANK..FIRST_BLANK + self.m.blanks_made()[1]).rev();
        let open = match open {
            Ok(b) => Some(On::Blank(b)),
            Err(p @ FIRST_BLANK..) => Some(On::Level(p)),
            Err(_) => levels.find(|&p| gone(self, p)).map(On::Level),
        };
        let Some(open) = open.map(meta) else {
            return Finding::internal(
                at,
                "a term names a universe level that this declaration does not have",
            );
        };
        let (what, through) = (ForTheKernel::Entry, None);
        let no = CannotInfer::TermForTheKernelMentionsSomethingOpen {
            what,
            open,
            through,
        };
        no.at(at).about(open)
    }

    /// The kernel's answer to a part: yes, or that the sides of a question differ (`false`).
    pub fn put_part(&mut self, what: What, name: &str, bytes: Vec<u8>, place: Place) -> Res<bool> {
        let (failed, open) = (self.take_failures(), self.items.writer.open.take());
        if failed.is_err() || open.is_some() {
            (self.items.writer.mentions).truncate(self.items.mentioned);
        }
        failed?;
        if let Some(open) = open {
            return Err(self.holds_what_is_gone(open, place));
        }
        let item = !matches!(what, What::Question(_));
        let key = if item { Ok(name) } else { Err(&bytes[..]) };
        let same = |it: &mut Unaccepted| it.0.as_deref().map_err(|it| &it[..]) == key;
        let known = self.items.known.take_if(same).map(|it| it.1);
        let mentions = self.items.writer.mentions.split_off(self.items.mentioned);
        // (a no is asked for again, for its words, unless a comparison on the way to it was long)
        let again = match known {
            Some(Answer::Differ) => return Ok(false),
            Some(Answer::No(..)) => self.told.dear.is_none(),
            known => known.is_none(),
        };
        if item && self.items.decided || !again {
            return crate::declined(
                place,
                "this was not sent to the kernel, since the declaration was decided already",
            );
        }
        self.items.writer.mentions.extend(mentions);
        let derived = matches!(what, What::Def(Role::Derived | Role::Projection));
        let name = String::from(name);
        let found = std::mem::take(&mut self.items.writer.found).into_iter();
        let places = found.map(|(node, k)| (node, self.told.places[k])).collect();
        let refused = |kind, sentence, limit: Option<Limit>, place| -> Finding {
            let refused = Box::new(Refused {
                kind,
                sentence,
                limit,
            });
            KernelRejected::RefusedByTheKernel { refused }.at(place)
        };
        let part = Part {
            what,
            // (no other run follows a refusal of what is derived)
            worded: self.wording || self.sketch || derived,
            name,
            bytes,
            place,
            places,
        };
        let answer = self.looks.put(&part);
        match answer {
            Answer::Yes => self.items.mentioned = self.items.writer.mentions.len(),
            _ => self.items.writer.mentions.truncate(self.items.mentioned),
        }
        let key = if item { Ok(part.name) } else { Err(part.bytes) };
        self.items.last = (answer != Answer::Yes).then(|| Unaccepted(key, answer.clone()));
        match answer {
            Answer::Yes => Ok(true),
            Answer::Differ => Ok(false),
            Answer::No(kind, said, at) => Err(refused(kind, said, None, at.unwrap_or(place))),
            Answer::Limit(limit, said) => {
                Err(refused(KernelKind::ResourceLimit, said, Some(limit), place))
            }
        }
    }

    /// A closed definition. After a yes it can be named: its id on the wire and in the copy.
    pub fn put_def(
        &mut self,
        role: Role,
        whole: &str,
        ty: Tm,
        body: Body,
        at: Place,
    ) -> Res<(u32, DefId)> {
        self.put_def_with(role, whole, None, ty, body, at)
    }

    /// `put_def`, with one more level parameter.
    pub fn put_def_with(
        &mut self,
        role: Role,
        whole: &str,
        more: Option<&str>,
        ty: Tm,
        body: Body,
        at: Place,
    ) -> Res<(u32, DefId)> {
        let (id, rank) = self.looks.new_item(Table::Def, whole);
        let ty = self.finished(ty);
        let levels = Vec::from_iter(self.level_names().into_iter().chain(more));
        // (the kinds of a definition, a symbol and a question are the wire's numbers)
        let (kind, body) = match body {
            Body::Defined(t) => (0, Some(self.finished(t))),
            Body::Axiom => (1, None),
            Body::Sealed => (2, None),
            Body::Late | Body::Withheld(_) => (4, None),
        };
        body.inspect(|&body| self.note_closed_type(body, ty, Held::NONE));
        let write = |el: &mut Self, all: &[Tm]| {
            let body = all.get(1).copied();
            (el.items.writer).def(el.m, id, &levels, rank, kind, all[0], body)
        };
        let mut all = Vec::from_iter([ty].into_iter().chain(body));
        let bytes = self.of_what_stands(&mut all, write, at)?;
        let (ty, body) = (all[0], all.get(1).copied());
        // (what the group goes on to compute with may be withdrawn before it is opened)
        let kept = matches!(role, Role::Where | Role::Shared).then(|| bytes.clone());
        let put = self.put_part(What::Def(role), whole, bytes, at);
        self.matches.refused(put.is_err());
        put?;
        // (the kernel holds a holder's type to that of the constant that follows)
        let stated = (role != Role::Holder).then_some((levels.len() as u32, rank, kind, ty));
        let shut = role == Role::Holder && !cfg!(any(debug_assertions, antt_audit_read_back));
        self.is_kept(at, |m| {
            let body = body.filter(|_| !(shut && m.ends_in_a_path(ty)));
            m.definition_is_kept(id, stated, body)
        })?;
        let plain = matches!(role, Role::Where | Role::Shared | Role::Call);
        let own = (whole.into(), body.filter(|_| plain).map(|body| [ty, body]));
        self.items.own.push((self.m.def_id(id), own));
        let Some(part) = kept else {
            return Ok((id, self.m.def_id(id)));
        };
        #[expect(
            clippy::disallowed_methods,
            reason = "the group's own, which the kernel has taken"
        )]
        let it = self.m.install_whole(id, &part);
        (self.told.made).extend(body.map(|body| (it, [ty, body])));
        Ok((id, it))
    }

    /// The part of these terms. A term may have outlived the try in which it was made: what was withdrawn with that is written out in it.
    fn of_what_stands(
        &mut self,
        all: &mut [Tm],
        write: impl Fn(&mut Self, &[Tm]) -> Vec<u8>,
        at: Place,
    ) -> Res<Vec<u8>> {
        loop {
            let (bytes, it) = (write(self, all), &mut self.items);
            let named = it.writer.mentions[it.mentioned..].iter();
            let gone = |&named| it.withdrawn.get(&definition_of(named)?);
            match (!it.withdrawn.is_empty())
                .then(|| named.filter_map(gone).min_by_key(|it| it.1.is_some()))
            {
                None | Some(None) => return Ok(bytes),
                Some(Some((name, None))) => {
                    (self.m.broke).push(format!(
                        "a term names `{name}`, which antt made and then dropped"
                    ));
                    it.writer.open = None;
                    it.writer.mentions.truncate(it.mentioned);
                    let what = "a term names a definition that antt made and then dropped";
                    return Err(Finding::internal(at, what));
                }
                _ => it.writer.mentions.truncate(it.mentioned),
            }
            for t in all.iter_mut() {
                *t = self.m.rewrite(*t, &mut |m, t, _| {
                    let [ty, body] = self.items.withdrawn.get(&m.terms.def(t)?.0)?.1?;
                    Some(m.out().mk(Node::The(ty, body)))
                });
            }
        }
    }

    /// What the session has kept of an item is what was put.
    pub fn is_kept(&mut self, at: Place, ask: impl FnOnce(&mut Machine) -> bool) -> Res {
        let otherwise = self
            .looks
            .for_a_test(antt_tree::looks::ForATest::KeepsOtherwise);
        match otherwise.is_some() || ask(self.m) {
            true => Ok(()),
            false => Err(Finding::internal(
                at,
                "the kernel holds another term than antt sent it for this declaration",
            )),
        }
    }

    pub fn put_symbol(&mut self, whole: &str, bound: Tm, at: Place) -> Res<SymId> {
        let (id, rank) = self.looks.new_item(Table::Def, whole);
        let bytes = (self.items.writer).def(self.m, id, &[], rank, 3, bound, None);
        self.put_part(What::Def(Role::Symbol), whole, bytes, at)?;
        self.is_kept(at, |m| m.symbol_is_kept(id, rank, bound))?;
        Ok(self.m.admit_symbol(id, rank, bound))
    }

    /// `first`: the definitions to unfold first, by their ids on the wire. `false`: the two terms differ.
    pub fn put_question(
        &mut self,
        about: About,
        first: &[u32],
        asked: Question,
        at: Place,
    ) -> Res<bool> {
        let (kind, terms): (u8, &[Tm]) = match asked {
            Question::Has(ty, t) => (0, &[ty, t]),
            Question::Equal(a, b, ty) => (2, &[a, b, ty]),
        };
        let mut terms = Vec::from_iter(terms.iter().map(|&t| self.finished(t)));
        let mut levels = self.level_names();
        let more = self.over_their_levels(&mut terms, levels.len() as u32);
        let more = Vec::from_iter((0..more).map(|k| format!("ℓ@{k}")));
        levels.extend(more.iter().map(String::as_str));
        let write =
            |el: &mut Self, all: &[Tm]| (el.items.writer).judge(el.m, first, &levels, kind, all);
        let bytes = self.of_what_stands(&mut terms, write, at)?;
        self.put_part(What::Question(about), "", bytes, at)
    }
}
