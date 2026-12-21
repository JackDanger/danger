// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The elaborator's end.

use super::write::{Writer, def, item_in};
use super::{Bytes, Door, Kernel, LIMITS, Map, number, numbered, part, put};
use crate::hashed::Set;
use antt_terms::behind::{Answer, Asked, Behind, Copies, Said};
use antt_terms::data::DataSig;
use antt_terms::globals::{DefBody, ItemRef, Statement, TaskCost};
use antt_terms::prelude::{BUILT_IN, NAMES};
use antt_terms::published::Showing;
use antt_terms::store::{Limits, Resource, ResourceLimitExceeded};
use antt_terms::syntax::{DataId, DefId, Tm, TmId};
use antt_terms::trace::ReadKind;
use antt_terms::trust::Admission;
use std::sync::atomic::{AtomicU32, Ordering::SeqCst};
use std::sync::{Arc, Mutex, OnceLock, RwLock};

struct Connection {
    door: Box<dyn Door>,
    w: Writer,
    answer: Vec<u8>,
}

/// What the kernel holds, and whether with its body: by table and id.
#[derive(Default)]
struct Sent([Vec<Option<bool>>; 3], Vec<Option<(TmId, [u64; 2])>>);

impl Sent {
    fn get(&self, item: ItemRef) -> Option<bool> {
        let (table, id) = number(item);
        *self.0[table as usize].get(id as usize)?
    }

    fn insert(&mut self, item: ItemRef, whole: bool) {
        let (table, id) = number(item);
        let all = &mut self.0[table as usize];
        all.resize(all.len().max(id as usize + 1), None);
        all[id as usize] = Some(whole);
    }

    /// It has checked `ty`, the type of `d`, which will hold the body of a seal, at this cost.
    fn has_typed(&mut self, d: DefId, ty: TmId, cost: &TaskCost) {
        self.insert(ItemRef::Def(d), false);
        self.1.resize(self.1.len().max(d.0 as usize + 1), None);
        self.1[d.0 as usize] = Some((ty, [cost.steps, cost.peak_charged_bytes]));
    }
}

pub struct Client<K: ?Sized> {
    kernel: Box<K>,
    /// [`Client::whole`]
    whole: bool,
    /// [`Client::trusting_the_rest`]
    trusting: bool,
    stopped: OnceLock<ResourceLimitExceeded>,
    idle: Mutex<Vec<Connection>>,
    sent: RwLock<Sent>,
    /// how many bodies have been given; it moves before `sent` says so
    gifts: AtomicU32,
    /// held while items go over on trust, so that each goes once
    sending: Mutex<()>,
    sigs: Mutex<Map<DataId, DataSig>>,
    /// definitions whose bodies were to be given before a task saw them
    due: Mutex<Vec<DefId>>,
    /// Of a symbol: the definitions that hold the bodies of its seals. The kernel gets those bodies when a frame names the symbol (`None`: that has happened).
    opens: RwLock<Map<DefId, Option<Vec<DefId>>>>,
    bindings: Mutex<Vec<(ItemRef, Vec<u8>)>>,
    /// for parts that stand alone
    spare: Mutex<Vec<Writer>>,
    copy: std::sync::OnceLock<Box<dyn std::any::Any + Send + Sync>>,
}

impl<K: ?Sized> std::fmt::Debug for Client<K> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("the kernel")
    }
}

fn is_built_in(item: ItemRef) -> bool {
    matches!(item, ItemRef::Def(d) if d.0 < BUILT_IN)
}

/// The end of the name of a definition that holds the body of a seal.
const HOLDS: &str = ".@unfolding";

const LOST: &str = "bug in antt: the kernel does not answer; please report it";

impl<K: Kernel + ?Sized> Client<K> {
    pub fn of(kernel: Box<K>) -> Client<K> {
        Client {
            kernel,
            whole: false,
            trusting: false,
            stopped: OnceLock::new(),
            idle: Mutex::default(),
            sent: RwLock::default(),
            gifts: AtomicU32::new(0),
            sending: Mutex::default(),
            sigs: Mutex::default(),
            copy: Default::default(),
            due: Mutex::default(),
            opens: RwLock::default(),
            bindings: Mutex::new(Vec::from_iter((0..).zip(NAMES).map(|(id, name)| {
                let mut w = Writer::default();
                w.out.push(part::BUILT_IN);
                put(&mut w.out, id);
                w.text(name);
                (ItemRef::Def(DefId(id)), w.out)
            }))),
            spare: Mutex::default(),
        }
    }

    /// For `antt-proved`, whose proof leaves out what came on trust: a definition that has its body goes over with it, to be checked and kept. It is sent no part 9, node 53 or judgment of kind 3.
    pub fn whole(self) -> Client<K> {
        let whole = true;
        Client { whole, ..self }
    }

    /// For a kernel that does not decide: what the session holds and this kernel did not admit goes over on trust.
    pub(super) fn trusting_the_rest(self) -> Client<K> {
        let trusting = true;
        Client { trusting, ..self }
    }

    fn alone(&self, write: impl FnOnce(&mut Writer)) -> Vec<u8> {
        let mut w = self.spare.lock().expect(LOST).pop().unwrap_or_default();
        write(&mut w);
        let out = w.afresh();
        self.spare.lock().expect(LOST).push(w);
        out
    }

    fn written(&self, [steps, bytes]: [u64; 2], write: impl FnOnce(&mut Writer)) -> Connection {
        let idle = self.idle.lock().expect(LOST).pop();
        let mut c = idle.unwrap_or_else(|| Connection {
            door: self.kernel.connect(),
            w: Writer::nameless(),
            answer: Vec::new(),
        });
        c.w.out.clear();
        c.w.named.clear();
        c.w.symbols.clear();
        (c.w.own, c.w.its_face, c.w.stated) = (None, None, None);
        (c.w.holds, c.w.alone) = (false, false);
        put(&mut c.w.out, steps);
        put(&mut c.w.out, bytes);
        write(&mut c.w);
        c
    }

    /// `checks`: what the kernel cannot read is refused.
    fn answered(&self, over: Showing<'_>, mut c: Connection, checks: bool) -> Answer {
        c.answer.clear();
        let mut fresh = c.w.alone.then(|| self.kernel.connect());
        let door = fresh.as_mut().unwrap_or(&mut c.door);
        let whole = door.exchange(&c.w.out, over.stack().floor(), &mut c.answer);
        if !whole && c.answer == b"the kernel has no room left" {
            return at_a_limit(Resource::Memory, Vec::new(), TaskCost::default());
        }
        if !whole && (c.w.alone || checks && c.answer.is_empty()) {
            let why = String::from_utf8_lossy(&c.answer);
            let said = Said::No(format!("no answer: {why}"));
            let (reads, cost) = (Vec::new(), TaskCost::default());
            return Answer { said, reads, cost };
        }
        assert!(whole, "{LOST} ({})", String::from_utf8_lossy(&c.answer));
        let mut answer = answer(Bytes(&c.answer)).expect(LOST);
        if let Said::Limit(met) = &mut answer.said
            && met.resource == Resource::Stack
        {
            met.limit = over.stack().bytes() as u64;
        }
        // (after a no or a limit a door is not used again: it may have stopped before it had read all new names and levels)
        if c.w.alone || matches!(answer.said, Said::Yes | Said::Differ) {
            c.w.give_back();
            c.answer.shrink_to(1 << 16);
            self.idle.lock().expect(LOST).push(c);
        }
        answer
    }

    fn checked(
        &self,
        over: Showing<'_>,
        limits: Limits,
        write: impl FnOnce(&mut Writer),
    ) -> Answer {
        if let Some(limit) = self.stopped.get() {
            std::panic::resume_unwind(Box::new(*limit));
        }
        let mut c = self.written([limits.max_steps, limits.max_bytes], write);
        // (The kernel forgets nothing, so what this task may name is tested here.)
        let held = |it: &ItemRef| Some(*it) == c.w.own || over.items().name_of(*it).is_some();
        if c.w.holds_a_blank || !c.w.named.iter().all(held) {
            let said = Said::No("it names what is not there".into());
            let (reads, cost) = (Vec::new(), TaskCost::default());
            return Answer { said, reads, cost };
        }
        let mut symbols = std::mem::take(&mut c.w.symbols);
        let sent = self.sent.read().expect(LOST);
        (c.w.named).retain(|it| sent.get(*it).is_none() && Some(*it) != c.w.own);
        drop(sent);
        self.send(over, c.w.named.drain(..), &mut symbols);
        symbols.retain(|it| Some(*it) != c.w.its_face);
        while let Some(s) = symbols.pop() {
            if !matches!(self.opens.read().expect(LOST).get(&s), Some(None)) {
                let held = self.opens.write().expect(LOST).insert(s, None).flatten();
                (held.into_iter().flatten()).for_each(|d| self.give(over, d, &mut symbols));
            }
        }
        self.answered(over, c, true)
    }

    /// To be handed to [`Client::took`], once no lock is held.
    fn unchecked(&self, over: Showing<'_>, write: impl FnOnce(&mut Writer)) -> Answer {
        if let Some(limit) = self.stopped.get() {
            let (reads, cost) = (Vec::new(), TaskCost::default());
            let said = Said::Limit(*limit);
            return Answer { said, reads, cost };
        }
        let answer = self.answered(over, self.written([u64::MAX; 2], write), false);
        if let Said::Limit(limit) = answer.said {
            self.stopped.get_or_init(|| limit);
        }
        answer
    }

    /// Of a frame that is not checked. If a limit stopped it, the kernel lacks a part of it, and is asked nothing more.
    fn took(&self, answer: Answer) {
        if let Said::Limit(limit) = answer.said {
            std::panic::resume_unwind(Box::new(limit));
        }
        let yes = matches!(answer.said, Said::Yes);
        assert!(
            yes,
            "bug in antt: the kernel refuses what needs no check; please report it"
        );
    }

    /// Sends those of `wanted` that the kernel does not hold, after what they mention: they are built in, or came in on trust.
    /// `symbols` gets those that they name.
    fn send(
        &self,
        over: Showing<'_>,
        wanted: impl Iterator<Item = ItemRef>,
        symbols: &mut Vec<DefId>,
    ) {
        let mut wanted = Vec::from_iter(wanted.map(|it| (it, false)));
        if wanted.is_empty() {
            return;
        }
        let alone = self.sending.lock().expect(LOST);
        let (items, mut new, mut met) = (over.items(), Vec::new(), Map::new());
        let sent = self.sent.read().expect(LOST);
        while let Some((item, below_it_done)) = wanted.pop() {
            if below_it_done {
                new.push((item, met[&item]));
            } else if sent.get(item).is_none() && !met.contains_key(&item) {
                let its = match item {
                    ItemRef::Def(d) => (items.def(d))
                        .map(|it| (&it.mentions, it.admission, it.body != DefBody::Withheld)),
                    ItemRef::Data(x) => items.data(x).map(|it| (&it.mentions, it.admission, true)),
                    ItemRef::Record(r) => {
                        (items.record(r)).map(|it| (&it.mentions, it.admission, true))
                    }
                };
                let (mentions, admission, whole) = its.expect("it is held");
                assert!(
                    admission == Admission::Trusted || is_built_in(item) || self.trusting,
                    "the kernel has not seen {item:?}"
                );
                // (a body that comes from here on is given later)
                met.insert(item, whole);
                wanted.push((item, true));
                wanted.extend(mentions.iter().map(|it| (*it, false)));
            }
        }
        drop(sent);
        if new.is_empty() {
            return;
        }
        let said = self.unchecked(over, |w| {
            (new.iter()).for_each(|it| self.on_trust(w, over, *it));
            symbols.append(&mut w.symbols);
        });
        if let Said::Yes = said.said {
            let mut sent = self.sent.write().expect(LOST);
            (new.into_iter()).for_each(|(it, whole)| sent.insert(it, whole));
        }
        drop(alone);
        self.took(said);
    }

    /// Gives `d` the body that this task sees, if the kernel lacks it. The kernel has judged that body, or it came in on trust.
    fn give(&self, over: Showing<'_>, d: DefId, symbols: &mut Vec<DefId>) {
        let body = over.items().def(d).and_then(|it| it.body.held());
        let lacks = || self.sent.read().expect(LOST).get(ItemRef::Def(d)) == Some(false);
        // (it may be going over without its body just now)
        drop(self.sending.lock().expect(LOST));
        let Some(body) = body.filter(|_| lacks()) else {
            (self.due.lock().expect(LOST)).extend(lacks().then_some(d));
            return;
        };
        let mut named = Vec::new();
        (over.terms()).for_each_reachable(&[body], |_, t| named.extend(item_in(t)));
        self.send(over, named.into_iter(), symbols);
        let alone = self.sending.lock().expect(LOST);
        if lacks() {
            let kind = part::GIVE | part::ON_TRUST;
            let said = self.unchecked(over, |w| {
                give(w, over, kind, d, body);
                symbols.append(&mut w.symbols);
            });
            if let Said::Yes = said.said {
                self.gifts.fetch_add(1, SeqCst);
                self.sent.write().expect(LOST).insert(ItemRef::Def(d), true);
            }
            drop(alone);
            self.took(said);
        }
    }

    fn on_trust(&self, w: &mut Writer, over: Showing<'_>, (item, whole): (ItemRef, bool)) {
        let (items, (table, id)) = (over.items(), number(item));
        let name = items.name_of(item).expect("it is held");
        if NAMES.contains(&&**name) {
            w.out.push(part::BUILT_IN);
            put(&mut w.out, id);
            return w.text(name);
        }
        w.out.push((part::DEF + table) | part::ON_TRUST);
        put(&mut w.out, id);
        match item {
            ItemRef::Def(d) => {
                let d = items.def(d).expect("it is held");
                let owed = !whole && matches!(d.body, DefBody::Checked(_));
                let body = if owed { DefBody::Withheld } else { d.body };
                def(w, over, &d.level_names, (d.ty, body), d.unfold_rank);
            }
            ItemRef::Data(x) => w.data(over, &self.sigs.lock().expect(LOST)[&x]),
            ItemRef::Record(r) => w.record(over, items.record(r).expect("it is held")),
        }
    }
}

fn give(w: &mut Writer, over: Showing<'_>, kind: u8, d: DefId, body: TmId) {
    w.out.push(kind);
    put(&mut w.out, d.0);
    w.nodes(over, [body].into_iter());
    w.term(body);
}

/// Of the type of a sealed constant: its face, if that is one symbol, and the definition that holds its body.
fn seal(over: Showing<'_>, ty: TmId) -> Option<(Option<DefId>, DefId)> {
    let ts = over.terms();
    let Tm::SubTy(_, face, mut term) = ts.get(ty) else {
        return None;
    };
    while let Tm::App(f, _) = ts.get(term) {
        term = f;
    }
    match (ts.get(face), ts.get(term)) {
        (Tm::CofSym(s), Tm::Def(d, _)) => Some((Some(s), d)),
        (_, Tm::Def(d, _)) => Some((None, d)),
        _ => None,
    }
}

/// If `ty` is the type of a seal whose term is a definition applied to proofs, and its base is that definition's type
/// with or without its leading hypotheses: the base, the definition, and how many hypotheses were left off.
/// `sent`: the type that the kernel holds.
fn stated(
    over: Showing<'_>,
    ty: TmId,
    levels: usize,
    sent: impl Fn(DefId) -> Option<TmId>,
) -> Option<(TmId, DefId, u32)> {
    let ts = over.terms();
    let Tm::SubTy(base, _, mut term) = ts.get(ty) else {
        return None;
    };
    while let Tm::App(f, x) = ts.get(term)
        && ts.get(x) == Tm::Prf
    {
        term = f;
    }
    let Tm::Def(d, _) = ts.get(term) else {
        return None;
    };
    let its = sent(d).filter(|_| {
        over.items()
            .def(d)
            .is_some_and(|it| it.level_names.len() <= levels)
    })?;
    let mut past = (its, 0);
    while let Tm::Pi(_, face, a) = ts.get(past.0)
        && let Tm::PrfType(_) = ts.get(face)
    {
        past = (a, past.1 + 1);
    }
    let found = [(its, 0), past].into_iter().find(|it| it.0 == base);
    found.map(|it| (base, d, it.1))
}

fn at_a_limit(resource: Resource, reads: Vec<(ItemRef, ReadKind)>, cost: TaskCost) -> Answer {
    let said = Said::Limit(ResourceLimitExceeded {
        resource,
        bytes: 0,
        limit: 0,
        steps: cost.steps,
    });
    Answer { said, reads, cost }
}

pub fn answer(mut b: Bytes<'_>) -> Option<Answer> {
    let said = match b.byte()? {
        0 => Said::Yes,
        1 => Said::Differ,
        2 => Said::No(String::from_utf8_lossy(b.bytes()?).into()),
        _ => Said::Limit(ResourceLimitExceeded {
            resource: *LIMITS.get(b.byte()? as usize)?,
            bytes: b.number()?,
            limit: b.number()?,
            steps: b.number()?,
        }),
    };
    let cost = TaskCost {
        toil: (b.number::<u128>()?.checked_sub(1).map(|it| it as u64)).or((!matches!(
            said,
            Said::Limit(_)
        ))
        .then_some(0)),
        steps: b.number()?,
        peak_store_bytes: b.number()?,
        peak_charged_bytes: b.number()?,
        store_census: Vec::new(),
    };
    let mut reads = Vec::new();
    while let Some(kind) = b.byte() {
        use ReadKind::{Answer, Body, Interface, Rank};
        let item = numbered(kind >> 2, b.number()?);
        reads.push((item, [Interface, Body, Answer, Rank][kind as usize & 3]));
    }
    Some(Answer { said, reads, cost })
}

impl<K: Kernel + ?Sized> Client<K> {
    fn judged(
        &self,
        over: Showing<'_>,
        limits: Limits,
        (first, in_two): (&[DefId], bool),
        levels: &[Arc<str>],
        statement: Statement,
    ) -> Answer {
        let first = Vec::from_iter(first.iter().filter(|d| over.items().def(**d).is_some()));
        let (kind, terms) = match statement {
            Statement::Holds { ty, tm } => (if in_two { 3 } else { 0 }, vec![ty, tm]),
            Statement::EqualTypes { a, b } => (1, vec![a, b]),
            Statement::Equal { ty, a, b } => (2, vec![a, b, ty]),
        };
        self.checked(over, limits, |w| {
            w.out.push(part::JUDGE);
            w.nodes(over, terms.iter().copied());
            w.named.extend(first.iter().map(|d| ItemRef::Def(**d)));
            put(&mut w.out, first.len() as u64);
            first.iter().for_each(|d| put(&mut w.out, d.0));
            w.texts(levels.iter().map(|it| &**it));
            w.out.push(kind);
            terms.iter().for_each(|t| w.term(*t));
        })
    }

    fn typed(&self, d: DefId) -> Option<(TmId, [u64; 2])> {
        *self.sent.read().expect(LOST).1.get(d.0 as usize)?
    }

    fn asked(&self, over: Showing<'_>, limits: Limits, asked: Asked<'_>) -> Answer {
        let head = |w: &mut Writer, item| {
            let (table, id) = number(item);
            w.own = matches!(item, ItemRef::Data(_)).then_some(item);
            w.out.push(part::DEF + table);
            put(&mut w.out, id);
        };
        let (new, mut answer) = match asked {
            Asked::Keep(d, levels, a, None) => {
                let is_a_type = Statement::EqualTypes { a, b: a };
                let answer = self.judged(over, limits, (&[], false), levels, is_a_type);
                let waits = self.sent.read().expect(LOST).get(ItemRef::Def(d)) != Some(true);
                if waits && matches!(answer.said, Said::Yes) {
                    self.took(self.unchecked(over, |w| {
                        w.out.push(part::NO_BODY);
                        put(&mut w.out, d.0);
                    }));
                    self.gifts.fetch_add(1, SeqCst);
                    self.sent.write().expect(LOST).insert(ItemRef::Def(d), true);
                }
                (None, answer)
            }
            Asked::Def {
                id,
                name,
                levels,
                ty,
                body,
                rank,
                mentions,
            } => {
                let holds = body == DefBody::Withheld && name.ends_with(HOLDS) && !self.whole;
                let seal = (body == DefBody::Sealed).then(|| seal(over, ty)).flatten();
                // (a promise may have been kept at another text of the type than the kernel holds)
                let sent = |d| Some(self.typed(d)?.0);
                let by_name = seal.and_then(|_| stated(over, ty, levels.len(), sent));
                let answer = self.checked(over, limits, |w| {
                    head(w, ItemRef::Def(id));
                    (w.stated, w.holds) = (by_name, holds);
                    // (they go over first, since its body may name earlier items alone)
                    w.named.extend(mentions.iter().filter(|_| holds));
                    def(w, over, levels, (ty, body), rank);
                    w.its_face = seal.and_then(|it| it.0);
                });
                if let (Some((face, held)), Said::Yes) = (seal, &answer.said) {
                    let mut opens = self.opens.write().expect(LOST);
                    let waits = face.map(|s| opens.entry(s).or_insert(Some(Vec::new())));
                    if let Some(Some(all)) = waits {
                        all.push(held);
                    } else {
                        drop(opens);
                        self.give(over, held, &mut Vec::new());
                    }
                }
                if holds && matches!(answer.said, Said::Yes) {
                    (self.sent.write().expect(LOST)).has_typed(id, ty, &answer.cost);
                }
                (Some((ItemRef::Def(id), body != DefBody::Withheld)), answer)
            }
            Asked::Pay(d, _, ty, tm)
                if let Some((_, [steps, bytes])) = self.typed(d).filter(|it| it.0 == ty) =>
            {
                let mut answer = self.checked(over, limits, |w| give(w, over, part::FITS, d, tm));
                // (each of the two checks is held to the limits)
                if !matches!(answer.said, Said::Limit(_)) {
                    let cost = &mut answer.cost;
                    cost.steps = cost.steps.max(steps);
                    cost.peak_store_bytes = cost.peak_store_bytes.max(bytes);
                    cost.peak_charged_bytes = cost.peak_charged_bytes.max(bytes);
                }
                (None, answer)
            }
            Asked::Keep(d, levels, ty, Some(tm)) | Asked::Pay(d, levels, ty, tm) => {
                let how = (&[][..], self.typed(d).is_some());
                (
                    None,
                    self.judged(over, limits, how, levels, Statement::Holds { ty, tm }),
                )
            }
            Asked::Written(part) => (None, self.checked(over, limits, |w| w.written(part))),
            Asked::Data(id, sig) => {
                let own = ItemRef::Data(id);
                let answer = self.checked(over, limits, |w| {
                    head(w, own);
                    w.data(over, sig);
                });
                if let Said::Yes = answer.said {
                    self.trusts(id, sig);
                }
                (Some((own, true)), answer)
            }
            Asked::Record(r) => {
                let answer = self.checked(over, limits, |w| {
                    head(w, ItemRef::Record(r.id));
                    w.record(over, r);
                });
                (Some((ItemRef::Record(r.id), true)), answer)
            }
            Asked::Judge(first, levels, statement) => (
                None,
                self.judged(over, limits, (first, false), levels, statement),
            ),
        };
        // (The built-in definitions go with the build.)
        (answer.reads).retain(|it| Some(it.0) != new.map(|new| new.0) && !is_built_in(it.0));
        if let (Some((item, whole)), Said::Yes) = (new, &answer.said) {
            self.sent.write().expect(LOST).insert(item, whole);
        }
        answer
    }
}

impl<K: Kernel + ?Sized> Client<K> {
    /// Asks again as long as a body that the kernel lacked has come.
    fn with_its_bodies(&self, over: Showing<'_>, limits: Limits, asked: Asked<'_>) -> Answer {
        // (The kernel may hold a promised body that this task does not see.)
        let seen = |&(it, kind): &(ItemRef, ReadKind)| match (it, kind) {
            (ItemRef::Def(d), ReadKind::Body) => {
                (over.items().def(d)).is_some_and(|it| it.body != DefBody::Withheld)
            }
            _ => over.items().name_of(it).is_some(),
        };
        loop {
            let gifts = self.gifts.load(SeqCst);
            let mut answer = self.asked(over, limits, asked);
            if !matches!(answer.said, Said::Limit(it) if it.resource == Resource::Body) {
                if answer.reads.iter().all(seen) {
                    return answer;
                }
                answer
                    .reads
                    .retain(|it| over.items().name_of(it.0).is_some());
                return at_a_limit(Resource::Body, answer.reads, answer.cost);
            }
            // (another thread may have given it its body just now)
            let lacks = |it: &ItemRef| self.sent.read().expect(LOST).get(*it) == Some(false);
            let lacked = (answer.reads.iter()).filter_map(|(it, _)| match it {
                ItemRef::Def(d) if lacks(it) => Some((*d, over.items().def(*d)?)),
                _ => None,
            });
            let come = Vec::from_iter(lacked.filter(|it| it.1.body.held().is_some()));
            // (if this task sees every body that was read, the kernel has got the last one meanwhile)
            let meanwhile = answer.reads.iter().all(seen) && self.gifts.load(SeqCst) != gifts;
            if come.is_empty() && !meanwhile {
                return answer;
            }
            let due = std::mem::take(&mut *self.due.lock().expect(LOST));
            (come.into_iter().map(|it| it.0).chain(due)).for_each(|d| self.given(over, d));
        }
    }
}

impl<K: Kernel + ?Sized> Copies for Client<K> {
    fn copy(&self) -> &std::sync::OnceLock<Box<dyn std::any::Any + Send + Sync>> {
        &self.copy
    }

    fn part(&self, over: Showing<'_>, item: (ItemRef, bool)) -> Vec<u8> {
        self.alone(|w| self.on_trust(w, over, item))
    }

    fn gift(&self, over: Showing<'_>, d: DefId, body: TmId) -> Vec<u8> {
        self.alone(|w| give(w, over, part::GIVE | part::ON_TRUST, d, body))
    }

    fn bindings(&self, from: usize) -> Vec<(ItemRef, Vec<u8>)> {
        self.bindings.lock().expect(LOST)[from..].to_vec()
    }
}

impl<K: Kernel + ?Sized> Behind for Client<K> {
    fn ask(&self, over: Showing<'_>, limits: Limits, mut asked: Asked<'_>) -> Answer {
        // (Most seals are never opened, so the kernel judges the body and does not keep it.)
        if let Asked::Def {
            id,
            name,
            levels,
            ty,
            ref mut body,
            ..
        } = asked
            && let DefBody::Checked(tm) = *body
            && name.ends_with(HOLDS)
            && !self.whole
        {
            *body = DefBody::Withheld;
            let first = self.with_its_bodies(over, limits, asked);
            if !matches!(first.said, Said::Yes) {
                return first;
            }
            let keep = Asked::Pay(id, levels, ty, tm);
            let mut answer = self.with_its_bodies(over, limits, keep);
            let mut has: Set<_> = answer.reads.iter().copied().collect();
            (answer.reads).extend(first.reads.into_iter().filter(|it| has.insert(*it)));
            return answer;
        }
        self.with_its_bodies(over, limits, asked)
    }

    fn of_its_limit(&self, met: ResourceLimitExceeded) -> Option<String> {
        // (antt-judge alone counts memory as steps)
        (crate::words::of_rent(met.bytes))
            .filter(|_| met.resource == Resource::Steps && !self.whole)
    }

    fn trusts(&self, id: DataId, sig: &DataSig) {
        self.sigs.lock().expect(LOST).insert(id, sig.clone());
    }

    fn given(&self, over: Showing<'_>, d: DefId) {
        self.give(over, d, &mut Vec::new());
    }

    fn binds(&self, over: Showing<'_>, ext: &str, op: Option<usize>, to: ItemRef) -> bool {
        self.send(over, [to].into_iter(), &mut Vec::new());
        self.idle.lock().expect(LOST).clear();
        let write = |w: &mut Writer| {
            w.out.push(op.map_or(part::LITERALS, |_| part::OPERATION));
            w.text(ext);
            op.inspect(|k| put(&mut w.out, *k as u64));
            put(&mut w.out, number(to).1);
        };
        let said = self.unchecked(over, write);
        if let Said::No(_) = said.said {
            return false;
        }
        self.took(said);
        let alone = self.alone(write);
        self.bindings.lock().expect(LOST).push((to, alone));
        true
    }
}
