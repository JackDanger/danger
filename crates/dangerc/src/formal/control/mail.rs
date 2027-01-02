//! Mailboxes.
//!
//! The network is a count, for each message with its sender and receiver, of the copies that wait
//! to be received. A receive takes any waiting message, so messages overtake each other even in a
//! mailbox that the explorer keeps in order, and a proof covers every order. Where a proof asks for it,
//! the state also says which kinds of message may wait behind which others from the same sender. Loss and duplication
//! choose how many copies a send adds. Beside the counts, the state remembers which messages were
//! ever sent and received: that is what a claim about messages reads, and what most helper facts
//! speak of.
//!
//! What a step cannot do is receive a copy that nobody sent, or one copy twice.

use crate::formal::control::vals::Vals;
use std::collections::{BTreeMap, BTreeSet};

use super::eval::{Eval, Kind, Reading, State, Ty, Val, World};
use super::facts::Keys;
use super::syntax::{known_expression, known_message_pattern, known_statements, refuse, Parsed, Parser, Pattern, Result};
use super::term::{Scalar, Sort, Terms, BOOL, T};
use crate::ast::{Program, ReceiveArm, StmtKind, Timeout, Tokens};
use crate::lexer::{render, Token};
use crate::messages::{Asked, End, How};
pub use crate::messages::{Seen, MACRO};

/// The messages of one kind that a step may speak of before no more are named.
const MOST_KNOWN: usize = 24;

/// What the local that holds a received message for the rest of its arm is called, before the
/// number of the `receive`.
pub const KEPT: &str = "__dg_received_";

/// The receiver's index, the sender's set and the sender's index come before a message's fields.
pub const HEADER: usize = 3;

/// The parts of a key that say between which processes a message goes.
const CHANNEL: [usize; HEADER] = [0, 1, 2];

/// What a claim calls the order of two messages.
pub const BEHIND: &str = "behind";

/// The messages of one variant to one process set.
#[derive(Debug)]
pub struct Family {
    pub to: usize,
    /// `Enum::Variant`, or the message type.
    pub path: String,
    /// Whether its mailbox knows who sent a message.
    pub signed: bool,
    variant: Option<usize>,
    pub fields: Vec<(String, Ty)>,
    copies: Vec<u64>,
    /// The process sets whose code sends it.
    pub senders: Vec<usize>,
}

/// A count or a flag over every message that agrees on the kept parts of its key.
#[derive(Debug, PartialEq, Eq)]
pub struct Tracked {
    pub family: usize,
    pub seen: Seen,
    pub keep: Vec<usize>,
}

/// Two kinds of message to one ordered mailbox. For each sender and receiver the state says whether
/// one of `later` may wait behind one of `earlier`: it never says no when one does.
#[derive(Debug, PartialEq, Eq)]
pub struct Behind {
    pub later: usize,
    pub earlier: usize,
}

/// A process that an end of a channel is.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Side {
    Sender,
    Receiver,
}

/// An arm of a `receive`, for what its names stand for.
#[derive(Debug)]
struct Bound {
    id: usize,
    pattern: Tokens,
    from: Option<String>,
}

/// A numeric field of an ordered mailbox family whose FIFO monotonicity is tracked per channel.
#[derive(Debug, PartialEq, Eq)]
pub struct Mono {
    pub family: usize,
    pub part: usize,
    pub width: u32,
    pub signed: bool,
}

const MONO_SLOTS: [&str; 8] = ["has_sent", "last_sent", "nondec", "strict", "has_recv", "last_recv", "head_known", "head_val"];

#[derive(Debug, Default)]
pub struct Mail {
    /// The arms of each process set that bind a name.
    binds: BTreeMap<(usize, String), Vec<Bound>>,
    pub families: Vec<Family>,
    pub tracked: Vec<Tracked>,
    pub behind: Vec<Behind>,
    pub mono: Vec<Mono>,
    /// Some mailbox keeps its messages in order, which the proof forgets.
    pub reorders: bool,
    pub liveness: bool,
}

#[derive(Clone, Debug)]
pub struct Incoming {
    /// False when the `receive` times out.
    pub took: T,
    pub from: Val,
    pub message: Val,
}

/// What a step may receive.
#[derive(Clone, Debug)]
pub struct Arrival {
    pub took: T,
    pub to: T,
    pub choices: Vec<Choice>,
}

/// One kind of message that may arrive.
#[derive(Clone, Debug)]
pub struct Choice {
    pub family: usize,
    /// The variable for the variant, and this variant's number.
    pub tag: Option<(T, u64)>,
    /// The variable that holds each part of the key.
    pub words: Vec<(usize, T)>,
    pub key: Vec<T>,
}

/// What becomes of a message: its family, its key and when it is this one.
type Take<'t, 'w> = &'t mut dyn FnMut(&mut Eval<'w>, usize, &[T], T);

/// The variables of a fresh value, by their position in the key.
fn raw(world: &World, v: &Val, ty: &Ty, at: &mut usize, out: &mut Vec<(usize, T)>) {
    let mut word = |t: T| {
        out.push((*at, t));
        *at += 1;
    };
    match (v, ty) {
        (Val::Bool(t) | Val::Int { t, .. }, _) => word(*t),
        (Val::Pid { set, index }, _) => {
            word(*set);
            word(*index);
        }
        (Val::Option { some, inner }, Ty::Option(ty)) => {
            word(*some);
            raw(world, inner, ty, at, out);
        }
        (Val::Tuple(parts), Ty::Tuple(types)) => parts.iter().zip(types).for_each(|(p, ty)| raw(world, p, ty, at, out)),
        (Val::Struct(_, values), Ty::Struct(name)) => world.structs[name].iter().for_each(|(f, ty)| raw(world, &values[f], ty, at, out)),
        (Val::Enum { tag, cases, .. }, Ty::Struct(name)) => {
            word(*tag);
            for ((_, fields), case) in world.enums[name].iter().zip(cases) {
                if let Val::Tuple(parts) = case {
                    parts.iter().zip(fields).for_each(|(p, (_, ty))| raw(world, p, ty, at, out));
                }
            }
        }
        _ => {}
    }
}

/// The key of [`Eval::known`] for the messages of a family.
pub fn group(family: usize) -> String {
    format!("message {family}")
}

/// Whether a word of a process says that one message may wait behind another.
pub fn orders(name: &str) -> bool {
    name.strip_prefix("__").and_then(|n| n.strip_prefix(BEHIND)).is_some_and(|n| n.starts_with('('))
}

/// Whether some process may send two kinds of message, or integer-carrying messages, to a mailbox that keeps their order.
pub fn in_order(program: &Program) -> bool {
    let is_int = |ty: &str| {
        matches!(
            ty.trim(),
            "u8" | "u16" | "u32" | "u64" | "u128" | "usize" | "i8" | "i16" | "i32" | "i64" | "i128" | "isize"
        )
    };
    program.procs.iter().enumerate().any(|(to, proc)| {
        let Some(mailbox) = proc.mailbox.as_ref().filter(|m| !m.unordered) else { return false };
        let name = render(&mailbox.message);
        let item = program.rust_items.iter().find(|i| matches!(i.keyword.as_str(), "enum" | "struct") && i.name.as_deref() == Some(&name));
        let kinds = item.filter(|i| i.keyword == "enum").and_then(|i| crate::messages::variants(&i.body)).unwrap_or_default();
        let paths: Vec<String> = kinds.iter().map(|v| format!("{name}::{}", v.name)).collect();
        if (0..program.procs.len()).any(|k| paths.iter().filter(|p| sends(program, k, to, Some(p))).count() > 1) {
            return true;
        }
        let msg_has_int = is_int(&name)
            || kinds.iter().any(|v| v.fields.iter().any(|(_, ty)| is_int(&render(ty))))
            || item.is_some_and(|i| i.keyword == "struct" && i.body.iter().any(|t| is_int(&t.text)));
        msg_has_int && (0..program.procs.len()).any(|k| sends(program, k, to, None))
    })
}

fn slot(seen: Seen, family: usize) -> String {
    format!("{} {family}", seen.word())
}

impl Mail {
    /// Whether the `send` may send a message of this family.
    pub fn takes(&self, program: &Program, s: &crate::ast::Stmt, family: usize) -> bool {
        let f = &self.families[family];
        may_send(program, s, f.to, f.variant.map(|_| f.path.as_str()))
    }

    /// With `ordered`, the state keeps the order of every two kinds of message. If not, only that of those
    /// that a claim or a fact names.
    pub fn of(program: &Program, world: &World, facts: &[&Tokens], ordered: bool, liveness: bool) -> Result<Self> {
        let mut out = Self { liveness, ..Self::default() };
        for (to, proc) in program.procs.iter().enumerate() {
            let Some(mailbox) = &proc.mailbox else { continue };
            out.reorders |= !mailbox.unordered;
            let copies = match (mailbox.lossy, mailbox.duplicating) {
                (false, false) => vec![1],
                (true, false) => vec![0, 1],
                (false, true) => vec![1, 2],
                (true, true) => vec![0, 1, 2],
            };
            let name = render(&mailbox.message);
            let ty = super::eval::parse_ty(&name);
            let mut add = |path: String, variant: Option<usize>, fields: Vec<(String, Ty)>| {
                let senders = (0..program.procs.len()).filter(|k| sends(program, *k, to, variant.map(|_| path.as_str()))).collect();
                out.families.push(Family { to, path, signed: !mailbox.unordered, variant, fields, copies: copies.clone(), senders });
            };
            match (&ty, world.enums.get(&name), world.structs.get(&name)) {
                (_, Some(variants), _) => {
                    for (k, (v, fields)) in variants.iter().enumerate() {
                        add(format!("{name}::{v}"), Some(k), fields.clone());
                    }
                }
                (_, _, Some(fields)) => add(name.clone(), None, fields.clone()),
                _ => add(name.clone(), None, vec![("0".into(), ty.clone())]),
            }
        }
        for (set, proc) in program.procs.iter().enumerate() {
            crate::ast::walk(&proc.body, &mut |s| {
                let StmtKind::Receive { id, arms, .. } = &s.kind else { return };
                for arm in arms {
                    let words = arm.pattern.iter().filter(|t| t.is_ident()).map(|t| t.text.clone());
                    for name in words.chain(arm.from.clone()).collect::<BTreeSet<_>>() {
                        out.binds.entry((set, name)).or_default().push(Bound { id: *id, pattern: arm.pattern.clone(), from: arm.from.clone() });
                    }
                }
            });
        }
        for f in &out.families {
            for (field, ty) in &f.fields {
                if scalars(world, ty).is_none() {
                    let line = program.procs[f.to].line;
                    return refuse(line, format!("the messages of `{}`: `{field}` of `{}` has a type with no fixed size", program.procs[f.to].name, f.path));
                }
            }
        }
        for k in (0..out.families.len()).filter(|k| !out.families[*k].senders.is_empty()) {
            for keep in [&[][..], &[0], &[1, 2]] {
                out.tracked.push(Tracked { family: k, seen: Seen::Waiting, keep: keep.to_vec() });
            }
            out.tracked.push(Tracked { family: k, seen: Seen::Sent, keep: vec![1, 2] });
            out.tracked.push(Tracked { family: k, seen: Seen::Received, keep: vec![0] });
        }
        for inv in program.invariants.iter().chain(&program.lemmas).chain(&program.transitions) {
            out.track(world, &inv.expr)?;
        }
        for fact in facts {
            out.track(world, fact)?;
        }
        if ordered {
            for later in 0..out.families.len() {
                (0..out.families.len()).for_each(|earlier| out.order(later, earlier));
            }
            for (family, f) in out.families.iter().enumerate() {
                if !f.signed || f.senders.is_empty() {
                    continue;
                }
                let mut added = 0usize;
                for (part, (scalar, signed)) in words(world, f).into_iter().enumerate().skip(HEADER) {
                    if liveness && scalar == Scalar::Bool {
                        let flag_wait = Tracked { family, seen: Seen::Waiting, keep: vec![part] };
                        if !out.tracked.contains(&flag_wait) {
                            out.tracked.push(flag_wait);
                        }
                    } else if let Scalar::Bv(width) = scalar {
                        if added < 2 {
                            out.mono.push(Mono { family, part, width, signed });
                            added += 1;
                        }
                    }
                }
            }
        }
        for k in 0..out.families.len() {
            let need_channel = out.behind.iter().any(|b| b.later == k || b.earlier == k)
                || out.mono.iter().any(|m| m.family == k)
                || (liveness && out.families[k].signed && !out.families[k].senders.is_empty());
            if need_channel {
                let waiting = Tracked { family: k, seen: Seen::Waiting, keep: CHANNEL.to_vec() };
                if !out.tracked.contains(&waiting) {
                    out.tracked.push(waiting);
                }
            }
        }
        Ok(out)
    }

    /// Keeps the order of these two, if one process may send both to a mailbox that has one.
    fn order(&mut self, later: usize, earlier: usize) {
        let (a, b) = (&self.families[later], &self.families[earlier]);
        let found = Behind { later, earlier };
        if later != earlier && a.to == b.to && a.signed && a.senders.iter().any(|s| b.senders.contains(s)) && !self.behind.contains(&found) {
            self.behind.push(found);
        }
    }

    fn track(&mut self, world: &World, tokens: &[Token]) -> Result<()> {
        for asked in crate::messages::asked(tokens).iter().filter(|a| a.how == How::Behind) {
            for (later, earlier) in self.pairs(world, asked) {
                self.order(later, earlier);
            }
        }
        for asked in crate::messages::asked(tokens).iter().filter(|a| a.how == How::Is) {
            for (k, f) in self.families.iter().enumerate() {
                if !names(world, asked, f) {
                    continue;
                }
                let found = Tracked { family: k, seen: asked.seen, keep: kept(world, asked, f) };
                if found.keep.len() < sorts(world, f).len() && !self.tracked.contains(&found) {
                    self.tracked.push(found);
                }
            }
        }
        Ok(())
    }

    /// The two kinds that `behind(..)` names, for each mailbox that it speaks of.
    fn pairs(&self, world: &World, asked: &Asked) -> Vec<(usize, usize)> {
        let earlier: String = asked.body.iter().map(|t| t.text.as_str()).collect();
        let of = |k: usize| (0..self.families.len()).filter(|e| self.families[*e].to == self.families[k].to && self.families[*e].path == earlier).map(move |e| (k, e)).collect::<Vec<_>>();
        (0..self.families.len()).filter(|k| names(world, asked, &self.families[*k])).flat_map(of).collect()
    }

    /// What the state calls a per-channel monotonicity map for `self.mono[k]`.
    pub fn mono_name(&self, world: &World, k: usize, slot_kind: &str) -> String {
        let m = &self.mono[k];
        let f = &self.families[m.family];
        format!("mono_{slot_kind}({}.{} to {})", f.path, part_name(world, f, m.part), world.procs[f.to].name)
    }

    fn mono_val(&self, terms: &mut Terms, state: &State, world: &World, k: usize, slot_kind: &str, channel: &[T]) -> T {
        match state.globals[&self.mono_name(world, k, slot_kind)] {
            Val::Map(map) => terms.get(map, channel),
            _ => unreachable!("a mono tracker is a map"),
        }
    }

    /// What the state calls the order `k`.
    pub fn line(&self, world: &World, k: usize) -> String {
        let (later, earlier) = (&self.families[self.behind[k].later], &self.families[self.behind[k].earlier]);
        format!("{BEHIND}({}, {} to {})", later.path, earlier.path, world.procs[later.to].name)
    }

    /// What a process at one end calls the order `k` of its own messages.
    pub fn line_beside(&self, world: &World, k: usize, side: Side) -> String {
        format!("__{} by {}", self.line(world, k), if side == Side::Sender { "sender" } else { "receiver" })
    }

    fn may_wait(&self, terms: &mut Terms, state: &State, world: &World, k: usize, channel: &[T]) -> T {
        match state.globals[&self.line(world, k)] {
            Val::Map(map) => terms.get(map, channel),
            _ => unreachable!("an order is a map"),
        }
    }

    /// How many messages of a kind wait between two processes.
    fn between(&self, terms: &mut Terms, state: &State, world: &World, family: usize, channel: &[T]) -> Option<T> {
        let k = self.tracked.iter().position(|t| (t.family, t.seen, t.keep.as_slice()) == (family, Seen::Waiting, &CHANNEL))?;
        Some(self.read(world, terms, state, k, channel))
    }

    /// Whether one of the messages of order `k` may wait behind the other, from the process in slot
    /// `from` or to the one in slot `to`, or between any two if both are left out.
    fn some_behind(&self, world: &World, terms: &mut Terms, state: &State, k: usize, ends: &dyn Fn(&mut Terms, usize, usize) -> T) -> T {
        let b = &self.behind[k];
        let (to, senders) = (self.families[b.later].to, &self.families[b.later].senders);
        let mut any = Vec::new();
        for (from, sender) in state.slots.iter().enumerate().filter(|(_, s)| senders.contains(&s.set)) {
            for (at, receiver) in state.slots.iter().enumerate().filter(|(_, s)| s.set == to) {
                let set = terms.bv(8, sender.set as u64);
                let may = self.may_wait(terms, state, world, k, &[receiver.index, set, sender.index]);
                let asked = ends(terms, from, at);
                any.push(terms.and(&[sender.exists, receiver.exists, asked, may]));
            }
        }
        terms.or(&any)
    }

    /// What the state calls the total `k`.
    pub fn name(&self, world: &World, k: usize) -> String {
        let t = &self.tracked[k];
        let f = &self.families[t.family];
        let parts: Vec<String> = t.keep.iter().map(|p| part_name(world, f, *p)).collect();
        let parts = if parts.is_empty() { String::new() } else { format!(" by {}", parts.join(", ")) };
        format!("{}({} to {}){parts}", t.seen.word(), f.path, world.procs.get(f.to).map_or("", |p| &p.name))
    }

    /// Adds an empty network to `state`.
    pub fn open(&self, world: &World, terms: &mut Terms, state: &mut State) {
        let (no, zero) = (terms.bool(false), terms.bv(64, 0));
        let blank = |seen| if seen == Seen::Waiting { zero } else { no };
        for k in 0..self.families.len() {
            for seen in [Seen::Sent, Seen::Received, Seen::Waiting] {
                let map = terms.constant_map(blank(seen));
                state.globals.insert(slot(seen, k), Val::Map(map));
            }
        }
        for (k, t) in self.tracked.iter().enumerate() {
            let v = match (t.keep.is_empty(), t.seen) {
                (true, Seen::Waiting) => Val::Int { signed: false, t: zero },
                (true, _) => Val::Bool(no),
                _ => Val::Map(terms.constant_map(blank(t.seen))),
            };
            state.globals.insert(self.name(world, k), v);
        }
        for k in 0..self.behind.len() {
            let none = terms.constant_map(no);
            state.globals.insert(self.line(world, k), Val::Map(none));
        }
        for (k, m) in self.mono.iter().enumerate() {
            let dup = self.families[m.family].copies.contains(&2);
            let z = terms.bv(m.width, 0);
            let yes = terms.bool(true);
            for slot_kind in MONO_SLOTS {
                let init = match slot_kind {
                    "last_sent" | "last_recv" | "head_val" => z,
                    "nondec" => yes,
                    "strict" => terms.bool(!dup),
                    _ => no,
                };
                let map = terms.constant_map(init);
                state.globals.insert(self.mono_name(world, k, slot_kind), Val::Map(map));
            }
        }
    }

    pub fn map(&self, state: &State, seen: Seen, family: usize) -> T {
        match state.globals[&slot(seen, family)] {
            Val::Map(t) => t,
            _ => unreachable!("the network is a map"),
        }
    }

    pub fn read(&self, world: &World, terms: &mut Terms, state: &State, k: usize, key: &[T]) -> T {
        match state.globals[&self.name(world, k)] {
            Val::Map(map) => {
                let key: Vec<T> = self.tracked[k].keep.iter().map(|p| key[*p]).collect();
                terms.get(map, &key)
            }
            Val::Int { t, .. } | Val::Bool(t) => t,
            _ => unreachable!("the network is a map"),
        }
    }

    fn write(&self, world: &World, terms: &mut Terms, state: &mut State, k: usize, key: &[T], (when, value): (T, T)) {
        let name = self.name(world, k);
        let new = match state.globals[&name] {
            Val::Map(map) => {
                let key: Vec<T> = self.tracked[k].keep.iter().map(|p| key[*p]).collect();
                let put = terms.put(map, &key, value);
                Val::Map(terms.ite(when, put, map))
            }
            Val::Int { signed, t } => Val::Int { signed, t: terms.ite(when, value, t) },
            Val::Bool(t) => Val::Bool(terms.ite(when, value, t)),
            _ => unreachable!("the network is a map"),
        };
        state.globals.insert(name, new);
    }

    /// What every reachable network satisfies at the messages in `known`: the state's parts are
    /// updated together, so this needs no proof by the solver.
    pub fn consistent(&self, world: &World, terms: &mut Terms, state: &State, known: &BTreeMap<String, Vec<Vec<T>>>, wraps: bool) -> Vec<T> {
        let mut out = Vec::new();
        let zero = terms.bv(64, 0);
        for f in 0..self.families.len() {
            let keys = known.get(&group(f)).map_or(&[][..], Vec::as_slice);
            let mut waits = Vec::new();
            for key in keys {
                let sent = terms.get(self.map(state, Seen::Sent, f), key);
                let received = terms.get(self.map(state, Seen::Received, f), key);
                let waiting = terms.get(self.map(state, Seen::Waiting, f), key);
                let none = terms.eq(waiting, zero);
                let some = terms.not(none);
                out.extend([terms.implies(received, sent), terms.implies(some, sent)]);
                waits.push(waiting);
            }
            for (k, t) in self.tracked.iter().enumerate().filter(|(_, t)| t.family == f) {
                let map = self.map(state, t.seen, f);
                for (n, key) in keys.iter().enumerate() {
                    let all = self.read(world, terms, state, k, key);
                    if let Some(only) = self.only(world, terms, t, key) {
                        let one = terms.get(map, &only);
                        out.push(terms.eq(one, all));
                    }
                    let one = terms.get(map, key);
                    if t.seen != Seen::Waiting {
                        out.push(terms.implies(one, all));
                        continue;
                    }
                    if !wraps {
                        out.push(terms.cmp("bvule", one, all));
                        for (m, other) in keys.iter().enumerate().take(n) {
                            let (alike, same) = (terms.same_at(key, other, &t.keep), terms.same(key, other));
                            let apart = terms.not(same);
                            let both = terms.and(&[alike, apart]);
                            let rest = terms.bin("bvsub", all, waits[m]);
                            let fits = terms.cmp("bvule", one, rest);
                            out.push(terms.implies(both, fits));
                        }
                    }
                }
            }
        }
        out.extend(self.lined_up(world, terms, state, known, wraps));
        out.retain(|t| terms.as_bool(*t) != Some(true));
        out
    }

    /// The one message with the kept parts of `key`, where nothing else about it can differ: a single
    /// process gets every such message, or sends it, and the rest of the key is kept.
    fn only(&self, world: &World, terms: &mut Terms, t: &Tracked, key: &[T]) -> Option<Vec<T>> {
        let f = &self.families[t.family];
        let single = |terms: &Terms, set: usize| {
            let (lo, hi) = (world.procs[set].lo, world.procs[set].hi);
            (terms.as_bv(lo)?.checked_add(1) == Some(terms.as_bv(hi)?)).then_some(lo)
        };
        let mut only = key.to_vec();
        for at in (0..key.len()).filter(|at| !t.keep.contains(at)) {
            only[at] = match (at, f.senders.as_slice()) {
                (0, _) => single(terms, f.to)?,
                (1, [sender]) => terms.bv(8, *sender as u64),
                (2, [sender]) => single(terms, *sender)?,
                _ => return None,
            };
        }
        Some(only)
    }

    /// What the counts and the orders say of each other between the processes that the messages in
    /// `known` name, and between any two. A message that is never lost was received or still waits.
    fn lined_up(&self, world: &World, terms: &mut Terms, state: &State, known: &Keys, wraps: bool) -> Vec<T> {
        let mut out = Vec::new();
        if self.behind.is_empty() && self.mono.is_empty() {
            return out;
        }
        let zero = terms.bv(64, 0);
        let mut channels: BTreeSet<(usize, Vec<T>)> = BTreeSet::new();
        for (f, family) in self.families.iter().enumerate() {
            for key in known.get(&group(f)).into_iter().flatten() {
                channels.insert((family.to, key[..HEADER].to_vec()));
                if !wraps && !family.copies.contains(&0) {
                    let [sent, received, waiting] = Seen::ALL.map(|seen| terms.get(self.map(state, seen, f), key));
                    let none = terms.eq(waiting, zero);
                    let some = terms.not(none);
                    let there = terms.or(&[received, some]);
                    out.push(terms.implies(sent, there));
                }
            }
            for sender in state.slots.iter().filter(|s| family.senders.contains(&s.set)) {
                let set = terms.bv(8, sender.set as u64);
                channels.extend(state.slots.iter().filter(|r| r.set == family.to).map(|r| (family.to, vec![r.index, set, sender.index])));
            }
        }
        for (to, channel) in channels {
            for (k, b) in self.behind.iter().enumerate().filter(|(_, b)| self.families[b.later].to == to) {
                let may = self.may_wait(terms, state, world, k, &channel);
                for family in [b.later, b.earlier] {
                    let Some(all) = self.between(terms, state, world, family, &channel) else { continue };
                    if !wraps {
                        let none = terms.eq(all, zero);
                        let some = terms.not(none);
                        out.push(terms.implies(may, some));
                        for (total, _) in self.tracked.iter().enumerate().filter(|(_, t)| t.family == family && t.seen == Seen::Waiting && t.keep.len() < HEADER && t.keep.iter().all(|p| *p < HEADER)) {
                            let more = self.read(world, terms, state, total, &channel);
                            out.push(terms.cmp("bvule", all, more));
                        }
                    }
                }
            }
            for (k, m) in self.mono.iter().enumerate().filter(|(_, m)| self.families[m.family].to == to) {
                let has_sent = self.mono_val(terms, state, world, k, "has_sent", &channel);
                let last_sent = self.mono_val(terms, state, world, k, "last_sent", &channel);
                let nondec = self.mono_val(terms, state, world, k, "nondec", &channel);
                let strict = self.mono_val(terms, state, world, k, "strict", &channel);
                let has_recv = self.mono_val(terms, state, world, k, "has_recv", &channel);
                let last_recv = self.mono_val(terms, state, world, k, "last_recv", &channel);
                let head_known = self.mono_val(terms, state, world, k, "head_known", &channel);
                let le = if m.signed { "bvsle" } else { "bvule" };
                if let Some(all) = self.between(terms, state, world, m.family, &channel) {
                    let none = terms.eq(all, zero);
                    let some = terms.not(none);
                    if !wraps {
                        out.push(terms.implies(head_known, some));
                    }
                    out.push(terms.implies(some, has_sent));
                    let not_has_recv = terms.not(has_recv);
                    let first_waiting = terms.and(&[not_has_recv, some]);
                    out.push(terms.implies(first_waiting, head_known));
                    if !wraps {
                        for (total, _) in self.tracked.iter().enumerate().filter(|(_, t)| t.family == m.family && t.seen == Seen::Waiting && t.keep.len() < HEADER && t.keep.iter().all(|p| *p < HEADER)) {
                            let more = self.read(world, terms, state, total, &channel);
                            out.push(terms.cmp("bvule", all, more));
                        }
                    }
                }
                let m_zero = terms.bv(m.width, 0);
                let not_has_recv = terms.not(has_recv);
                let recv_zero = terms.eq(last_recv, m_zero);
                out.push(terms.implies(not_has_recv, recv_zero));
                out.push(terms.implies(strict, nondec));
                let both_sr = terms.and(&[nondec, has_sent, has_recv]);
                let ord_sr = terms.cmp(le, last_recv, last_sent);
                out.push(terms.implies(both_sr, ord_sr));
            }
        }
        for (k, m) in self.mono.iter().enumerate() {
            let dup = self.families[m.family].copies.contains(&2);
            let (le, lt) = if m.signed { ("bvsle", "bvslt") } else { ("bvule", "bvult") };
            for key in known.get(&group(m.family)).into_iter().flatten() {
                let ch = &key[..HEADER];
                let waiting = terms.get(self.map(state, Seen::Waiting, m.family), key);
                let none = terms.eq(waiting, zero);
                let some = terms.not(none);
                let has_sent = self.mono_val(terms, state, world, k, "has_sent", ch);
                let last_sent = self.mono_val(terms, state, world, k, "last_sent", ch);
                let nondec = self.mono_val(terms, state, world, k, "nondec", ch);
                let strict = self.mono_val(terms, state, world, k, "strict", ch);
                let has_recv = self.mono_val(terms, state, world, k, "has_recv", ch);
                let last_recv = self.mono_val(terms, state, world, k, "last_recv", ch);
                let head_known = self.mono_val(terms, state, world, k, "head_known", ch);
                let head_val = self.mono_val(terms, state, world, k, "head_val", ch);
                let val = key[m.part];
                let p_sent = terms.and(&[some, nondec, has_sent]);
                let c_sent = terms.cmp(le, val, last_sent);
                out.push(terms.implies(p_sent, c_sent));
                let p_recv = terms.and(&[some, nondec, has_recv]);
                let c_recv = terms.cmp(le, last_recv, val);
                out.push(terms.implies(p_recv, c_recv));
                if !dup {
                    let p_strict = terms.and(&[some, strict, has_recv]);
                    let c_strict = terms.cmp(lt, last_recv, val);
                    out.push(terms.implies(p_strict, c_strict));
                }
                let p_head = terms.and(&[some, head_known, nondec]);
                let c_head = terms.cmp(le, head_val, val);
                out.push(terms.implies(p_head, c_head));
            }
        }
        out.extend(self.shared_out(world, terms, state));
        out
    }

    /// The count of a process's messages is the sum over those at the other end.
    fn shared_out(&self, world: &World, terms: &mut Terms, state: &State) -> Vec<T> {
        let mut out = Vec::new();
        for (family, f) in self.families.iter().enumerate() {
            let ends = |sets: &[usize]| state.slots.iter().filter(|s| sets.contains(&s.set)).map(|s| (s.set, s.index)).collect::<Vec<_>>();
            if f.senders.iter().chain([&f.to]).any(|s| world.procs[*s].symbolic) {
                continue;
            }
            let (senders, receivers) = (ends(&f.senders), ends(&[f.to]));
            for (keep, mine, theirs) in [(&[0][..], &receivers, &senders), (&[1, 2], &senders, &receivers)] {
                let Some(k) = self.tracked.iter().position(|t| (t.family, t.seen, t.keep.as_slice()) == (family, Seen::Waiting, keep)) else { continue };
                for me in mine {
                    let mut sum = terms.bv(64, 0);
                    let mut whole = Vec::new();
                    for other in theirs {
                        let (from, to) = if keep == [0] { (other, me) } else { (me, other) };
                        let set = terms.bv(8, from.0 as u64);
                        let channel = [to.1, set, from.1];
                        let Some(count) = self.between(terms, state, world, family, &channel) else { break };
                        sum = terms.bin("bvadd", sum, count);
                        whole = channel.to_vec();
                    }
                    if !whole.is_empty() {
                        let all = self.read(world, terms, state, k, &whole);
                        out.push(terms.eq(all, sum));
                    }
                }
            }
        }
        out
    }

    /// What a process calls the total `k` of its own messages.
    pub fn beside(&self, world: &World, k: usize) -> String {
        format!("__{}", self.name(world, k).replace('.', " "))
    }

    /// What the network holds of and for one process, which facts read as if they were its locals.
    pub fn about(&self, world: &World, terms: &mut Terms, state: &State, slot: usize) -> Vec<(String, T, bool)> {
        let me = &state.slots[slot];
        let (set, index) = (me.set, me.index);
        let mine = terms.bv(8, set as u64);
        let mut out = Vec::new();
        for (k, t) in self.tracked.iter().enumerate() {
            let f = &self.families[t.family];
            let known = match t.keep.as_slice() {
                [0] => f.to == set,
                [1, 2] => f.senders.contains(&set),
                _ => false,
            };
            if known {
                let v = self.read(world, terms, state, k, &[index, mine, index]);
                out.push((self.beside(world, k), v, false));
            }
        }
        for (k, b) in self.behind.iter().enumerate() {
            let f = &self.families[b.later];
            if f.senders.iter().chain([&f.to]).any(|s| world.procs[*s].symbolic) {
                continue;
            }
            for (side, is) in [(Side::Sender, f.senders.contains(&set)), (Side::Receiver, f.to == set)] {
                if is {
                    let mine = |terms: &mut Terms, from: usize, to: usize| terms.bool(slot == if side == Side::Sender { from } else { to });
                    out.push((self.line_beside(world, k, side), self.some_behind(world, terms, state, k, &mine), false));
                }
            }
        }
        let single = |terms: &Terms, s: usize| {
            let (lo, hi) = (world.procs[s].lo, world.procs[s].hi);
            (!world.procs[s].symbolic && terms.as_bv(lo).zip(terms.as_bv(hi)).is_some_and(|(l, h)| l.checked_add(1) == Some(h))).then_some(lo)
        };
        for (k, m) in self.mono.iter().enumerate() {
            let f = &self.families[m.family];
            if f.senders.len() != 1 {
                continue;
            }
            let s = f.senders[0];
            let from_single = (set == f.to).then(|| single(terms, s)).flatten();
            let to_single = (set == s).then(|| single(terms, f.to)).flatten();
            let mut add = |terms: &mut Terms, side: &str, ch: [T; HEADER], slots: &[&str]| {
                for slot_kind in slots {
                    let v = self.mono_val(terms, state, world, k, slot_kind, &ch);
                    out.push((format!("__{} by {side}", self.mono_name(world, k, slot_kind)), v, m.signed));
                }
            };
            if let Some(from_idx) = from_single {
                let s_bv = terms.bv(8, s as u64);
                add(terms, "receiver", [index, s_bv, from_idx], &["has_recv", "last_recv", "head_val", "nondec", "strict"]);
            }
            if let Some(to_idx) = to_single {
                let s_bv = terms.bv(8, s as u64);
                add(terms, "sender", [to_idx, s_bv, index], &["has_sent", "last_sent", "head_val", "nondec", "strict"]);
            }
        }
        out
    }

    /// The families that `known` or `roots` actually speak of.
    pub fn touched(&self, world: &World, terms: &Terms, state: &State, roots: &[T], known: &Keys) -> BTreeSet<usize> {
        let mut out = BTreeSet::new();
        for f in 0..self.families.len() {
            if known.get(&group(f)).is_some_and(|k| !k.is_empty()) {
                out.insert(f);
            }
        }
        if out.len() == self.families.len() || roots.is_empty() {
            return out;
        }
        let free = terms.free_all(roots);
        for f in 0..self.families.len() {
            if out.contains(&f) {
                continue;
            }
            if Seen::ALL.iter().any(|seen| free.contains(&self.map(state, *seen, f))) {
                out.insert(f);
                continue;
            }
            let tracked = self.tracked.iter().enumerate().filter(|(_, t)| t.family == f).any(|(k, _)| match state.globals.get(&self.name(world, k)) {
                Some(Val::Map(t) | Val::Int { t, .. } | Val::Bool(t)) => free.contains(t),
                _ => false,
            });
            if tracked {
                out.insert(f);
                continue;
            }
            let ordered = self.behind.iter().enumerate().filter(|(_, b)| b.later == f || b.earlier == f).any(|(k, _)| match state.globals.get(&self.line(world, k)) {
                Some(Val::Map(t)) => free.contains(t),
                _ => false,
            });
            if ordered {
                out.insert(f);
                continue;
            }
            let mono = self.mono.iter().enumerate().filter(|(_, m)| m.family == f).any(|(k, _)| {
                MONO_SLOTS.iter().any(|slot_kind| match state.globals.get(&self.mono_name(world, k, slot_kind)) {
                    Some(Val::Map(t)) => free.contains(t),
                    _ => false,
                })
            });
            if mono {
                out.insert(f);
            }
        }
        out
    }

    /// The counts of all messages against those of each process, which every reachable network
    /// satisfies by construction.
    pub fn balanced(&self, world: &World, terms: &mut Terms, state: &State, families: &BTreeSet<usize>, wraps: bool) -> Vec<T> {
        let mut out = Vec::new();
        for (k, t) in self.tracked.iter().enumerate() {
            if !families.contains(&t.family) {
                continue;
            }
            let f = &self.families[t.family];
            if !self.liveness {
                let sets: Vec<usize> = match t.keep.as_slice() {
                    [0] => vec![f.to],
                    [1, 2] => f.senders.clone(),
                    _ => continue,
                };
                if t.seen != Seen::Waiting {
                    continue;
                }
                let all = self.tracked.iter().position(|o| o.family == t.family && o.seen == t.seen && o.keep.is_empty());
                let Some(all) = all else { continue };
                let all = self.read(world, terms, state, all, &[]);
                let mut sum = terms.bv(64, 0);
                for slot in state.slots.iter().filter(|s| sets.contains(&s.set)) {
                    let set = terms.bv(8, slot.set as u64);
                    let count = self.read(world, terms, state, k, &[slot.index, set, slot.index]);
                    let zero = terms.bv(64, 0);
                    let count = terms.ite(slot.exists, count, zero);
                    if !wraps {
                        let rest = terms.bin("bvsub", all, sum);
                        out.push(terms.cmp("bvule", count, rest));
                    }
                    sum = terms.bin("bvadd", sum, count);
                }
                if sets.iter().all(|s| !world.procs[*s].symbolic) {
                    out.push(terms.eq(sum, all));
                }
                continue;
            }
            if t.seen != Seen::Waiting {
                continue;
            }
            let all = self.tracked.iter().position(|o| o.family == t.family && o.seen == t.seen && o.keep.is_empty());
            let Some(all) = all else { continue };
            let all = self.read(world, terms, state, all, &[]);
            if let [part] = t.keep.as_slice() {
                if *part >= HEADER && words(world, f).get(*part).is_some_and(|(s, _)| *s == Scalar::Bool) {
                    let mut key: Vec<T> = sorts(world, f)
                        .into_iter()
                        .map(|s| match s {
                            Scalar::Bool => terms.bool(false),
                            Scalar::Bv(w) => terms.bv(w, 0),
                            Scalar::Int => terms.int(0),
                        })
                        .collect();
                    let c_false = self.read(world, terms, state, k, &key);
                    key[*part] = terms.bool(true);
                    let c_true = self.read(world, terms, state, k, &key);
                    let sum = terms.bin("bvadd", c_false, c_true);
                    if !wraps {
                        out.push(terms.cmp("bvule", c_false, all));
                        out.push(terms.cmp("bvule", c_true, all));
                    }
                    out.push(terms.eq(sum, all));
                    continue;
                }
            }
            if self.liveness
                && t.keep.as_slice() == CHANNEL
                && !world.procs[f.to].symbolic
                && f.senders.iter().all(|s| !world.procs[*s].symbolic)
            {
                let per_recv = self
                    .tracked
                    .iter()
                    .position(|o| o.family == t.family && o.seen == t.seen && o.keep.as_slice() == [0]);
                let mut total_sum = terms.bv(64, 0);
                for r in state.slots.iter().filter(|s| s.set == f.to) {
                    let mut r_sum = terms.bv(64, 0);
                    for s in state.slots.iter().filter(|s| f.senders.contains(&s.set)) {
                        let set_bv = terms.bv(8, s.set as u64);
                        let count = self.read(world, terms, state, k, &[r.index, set_bv, s.index]);
                        if !wraps {
                            let rest = terms.bin("bvsub", all, total_sum);
                            out.push(terms.cmp("bvule", count, rest));
                        }
                        r_sum = terms.bin("bvadd", r_sum, count);
                        total_sum = terms.bin("bvadd", total_sum, count);
                    }
                    if let Some(pr) = per_recv {
                        let r_all = self.read(world, terms, state, pr, &[r.index]);
                        out.push(terms.eq(r_sum, r_all));
                    }
                }
                out.push(terms.eq(total_sum, all));
                continue;
            }
            let sets: Vec<usize> = match t.keep.as_slice() {
                [0] => vec![f.to],
                [1, 2] => f.senders.clone(),
                _ => continue,
            };
            let mut sum = terms.bv(64, 0);
            for slot in state.slots.iter().filter(|s| sets.contains(&s.set)) {
                let set = terms.bv(8, slot.set as u64);
                let count = self.read(world, terms, state, k, &[slot.index, set, slot.index]);
                let zero = terms.bv(64, 0);
                let count = terms.ite(slot.exists, count, zero);
                if !wraps {
                    let rest = terms.bin("bvsub", all, sum);
                    out.push(terms.cmp("bvule", count, rest));
                }
                sum = terms.bin("bvadd", sum, count);
            }
            if sets.iter().all(|s| !world.procs[*s].symbolic) {
                out.push(terms.eq(sum, all));
            }
        }
        out.retain(|t| terms.as_bool(*t) != Some(true));
        out
    }

    /// One arbitrary message of each kind.
    pub fn any_messages(&self, world: &World, terms: &mut Terms) -> Keys {
        let any = |terms: &mut Terms, f| words(world, f).into_iter().map(|(s, _)| terms.fresh("message", Sort::Scalar(s))).collect();
        self.families.iter().enumerate().map(|(k, f)| (group(k), vec![any(terms, f)])).collect()
    }

    /// Every total over some messages that `roots` reads is above zero only if one of them is. That
    /// message, unknown until now, joins `known`. `told` holds the totals already seen. Where the state
    /// keeps an order, one that a process sent matters even if nothing reads that, since it was received or
    /// still waits.
    pub fn witnesses_from<'a>(&self, world: &World, terms: &mut Terms, state: &State, read: impl Iterator<Item = (T, &'a [T])> + Clone, known: &mut Keys, told: &mut BTreeSet<(usize, Vec<T>)>) -> Vec<T> {
        let mut out = Vec::new();
        for (k, t) in self.tracked.iter().enumerate() {
            let f = &self.families[t.family];
            let posted = t.seen == Seen::Sent && t.keep == [1, 2] && !f.copies.contains(&0) && self.behind.iter().any(|b| b.later == t.family || b.earlier == t.family);
            let common = !posted && matches!((t.seen, t.keep.as_slice()), (Seen::Waiting, [] | [0] | [1, 2] | [0, 1, 2]) | (Seen::Sent, [1, 2]) | (Seen::Received, [0]));
            if common {
                continue;
            }
            let parts: Vec<Vec<T>> = match state.globals[&self.name(world, k)] {
                _ if posted => state.slots.iter().filter(|s| f.senders.contains(&s.set)).map(|s| vec![terms.bv(8, s.set as u64), s.index]).collect(),
                Val::Map(map) => read.clone().filter(|(m, _)| *m == map).map(|(_, key)| key.to_vec()).collect(),
                _ => vec![Vec::new()],
            };
            for part in parts {
                let keys = known.entry(group(t.family)).or_default();
                if keys.len() >= MOST_KNOWN || !told.insert((k, part.clone())) {
                    continue;
                }
                let mut key: Vec<T> = sorts(world, &self.families[t.family]).into_iter().map(|s| terms.fresh("some message", Sort::Scalar(s))).collect();
                for (at, value) in t.keep.iter().zip(&part) {
                    key[*at] = *value;
                }
                let some = |terms: &mut Terms, v: T| {
                    if t.seen == Seen::Waiting {
                        let zero = terms.bv(64, 0);
                        let none = terms.eq(v, zero);
                        terms.not(none)
                    } else {
                        v
                    }
                };
                let all = self.read(world, terms, state, k, &key);
                let all = some(terms, all);
                let one = terms.get(self.map(state, t.seen, t.family), &key);
                let one = some(terms, one);
                out.push(terms.implies(all, one));
                keys.push(key);
            }
        }
        out
    }

    /// The map variables of `state` and the messages or sets they speak of.
    pub fn groups(&self, state: &State) -> BTreeMap<T, String> {
        let mut out = BTreeMap::new();
        for k in 0..self.families.len() {
            for seen in [Seen::Sent, Seen::Received, Seen::Waiting] {
                out.insert(self.map(state, seen, k), group(k));
            }
        }
        for v in state.globals.values().chain(state.slots.iter().flat_map(|s| s.locals.values())) {
            if let Val::Set { name, map, .. } = v {
                out.insert(*map, name.clone());
            }
        }
        out
    }

    /// A message for a counterexample.
    pub fn describe(&self, world: &World, family: usize, key: &[String]) -> String {
        let f = &self.families[family];
        let mut at = HEADER;
        let mut fields = Vec::new();
        for (name, ty) in &f.fields {
            let n = scalars(world, ty).map_or(0, |s| s.len());
            let value = key[at..at + n].join(", ");
            fields.push(format!("{name}: {}", if n == 1 { value } else { format!("({value})") }));
            at += n;
        }
        let from = key[1].parse::<usize>().ok().and_then(|s| world.procs.get(s)).map_or("nobody", |p| &p.name);
        format!("{} {{ {} }} from {from}[{}] to {}[{}]", f.path, fields.join(", "), key[2], world.procs[f.to].name, key[0])
    }
}

fn part_name(world: &World, f: &Family, part: usize) -> String {
    if part < HEADER {
        return ["receiver", "sender set", "sender"][part].into();
    }
    let mut at = HEADER;
    for (name, ty) in &f.fields {
        let n = scalars(world, ty).map_or(0, |s| s.len());
        if part < at + n {
            return if n == 1 { name.clone() } else { format!("{name}.{}", part - at) };
        }
        at += n;
    }
    String::new()
}

/// How a predicate reads each word of a value of `ty` that it calls `name`. Nothing for a word
/// that means something only beside others.
pub fn readings(world: &World, name: &str, ty: &Ty) -> Vec<Option<String>> {
    match ty {
        Ty::Bool | Ty::Int(..) => vec![Some(name.to_owned())],
        Ty::Tuple(all) => all.iter().enumerate().flat_map(|(k, ty)| readings(world, &format!("{name}.{k}"), ty)).collect(),
        Ty::Struct(of) if world.structs.contains_key(of) => world.structs[of].iter().flat_map(|(f, ty)| readings(world, &format!("{name}.{f}"), ty)).collect(),
        Ty::Option(inner) => [vec![Some(format!("{name}.is_some()"))], vec![None; scalars(world, inner).map_or(0, |s| s.len())]].concat(),
        _ => vec![None; scalars(world, ty).map_or(0, |s| s.len())],
    }
}

/// Number of flat scalar words that hold a value of `ty`, without allocating.
pub fn scalar_len(world: &World, ty: &Ty) -> Option<usize> {
    Some(match ty {
        Ty::Unit => 0,
        Ty::Bool | Ty::Int(..) => 1,
        Ty::Pid => 2,
        Ty::Tuple(all) => all.iter().try_fold(0usize, |acc, t| Some(acc + scalar_len(world, t)?))?,
        Ty::Option(inner) => 1 + scalar_len(world, inner)?,
        Ty::Struct(name) => match (world.structs.get(name), world.enums.get(name)) {
            (Some(fields), _) => fields.iter().try_fold(0usize, |acc, (_, t)| Some(acc + scalar_len(world, t)?))?,
            (_, Some(variants)) => {
                let mut total = 1usize;
                for (_, fields) in variants {
                    for (_, t) in fields {
                        total += scalar_len(world, t)?;
                    }
                }
                total
            }
            _ => return None,
        },
        _ => return None,
    })
}

/// Whether every bit pattern of `ty`'s scalar encoding is already canonical.
fn is_always_canonical(world: &World, ty: &Ty) -> bool {
    match ty {
        Ty::Unit | Ty::Bool | Ty::Int(..) | Ty::Pid => true,
        Ty::Tuple(parts) => parts.iter().all(|t| is_always_canonical(world, t)),
        Ty::Struct(name) => world.structs.get(name).is_some_and(|fields| fields.iter().all(|(_, t)| is_always_canonical(world, t))),
        _ => false,
    }
}

/// The words that hold a value of `ty`.
pub fn scalars(world: &World, ty: &Ty) -> Option<Vec<Scalar>> {
    Some(match ty {
        Ty::Unit => Vec::new(),
        Ty::Bool => vec![Scalar::Bool],
        Ty::Int(w, _) => vec![Scalar::Bv(*w)],
        Ty::Pid => vec![Scalar::Bv(8), Scalar::Bv(64)],
        Ty::Tuple(all) => all.iter().map(|t| scalars(world, t)).collect::<Option<Vec<_>>>()?.concat(),
        Ty::Option(inner) => [vec![Scalar::Bool], scalars(world, inner)?].concat(),
        Ty::Struct(name) => match (world.structs.get(name), world.enums.get(name)) {
            (Some(fields), _) => fields.iter().map(|(_, t)| scalars(world, t)).collect::<Option<Vec<_>>>()?.concat(),
            (_, Some(variants)) => {
                let all = variants.iter().flat_map(|(_, fields)| fields).map(|(_, t)| scalars(world, t));
                [vec![Scalar::Bv(8)], all.collect::<Option<Vec<_>>>()?.concat()].concat()
            }
            _ => return None,
        },
        _ => return None,
    })
}

/// Whether each word of a value of `ty` is a signed integer.
fn signs(world: &World, ty: &Ty, out: &mut Vec<bool>) {
    match ty {
        Ty::Int(_, signed) => out.push(*signed),
        Ty::Tuple(all) => all.iter().for_each(|t| signs(world, t, out)),
        Ty::Option(inner) => {
            out.push(false);
            signs(world, inner, out);
        }
        Ty::Struct(name) => {
            if let Some(fields) = world.structs.get(name) {
                fields.iter().for_each(|(_, t)| signs(world, t, out));
            } else if let Some(variants) = world.enums.get(name) {
                out.push(false);
                variants.iter().flat_map(|(_, f)| f).for_each(|(_, t)| signs(world, t, out));
            }
        }
        _ => out.extend(scalars(world, ty).unwrap_or_default().iter().map(|_| false)),
    }
}

/// The words of a family's keys, each with whether it is a signed integer.
pub fn words(world: &World, f: &Family) -> Vec<(Scalar, bool)> {
    let mut signed = vec![false; HEADER];
    f.fields.iter().for_each(|(_, ty)| signs(world, ty, &mut signed));
    sorts(world, f).into_iter().zip(signed).collect()
}

/// The words of a family's keys.
pub fn sorts(world: &World, f: &Family) -> Vec<Scalar> {
    let mut out = vec![Scalar::Bv(64), Scalar::Bv(8), Scalar::Bv(64)];
    out.extend(f.fields.iter().flat_map(|(_, ty)| scalars(world, ty).unwrap_or_default()));
    out
}

/// The key of a message, when it is the one meant, and the names that it binds.
type Placed = (Vec<T>, Vec<T>, Vals);

/// Whether a predicate may speak of the messages of `f`.
fn names(world: &World, asked: &Asked, f: &Family) -> bool {
    f.path == asked.path && asked.to.as_ref().is_none_or(|t| t.name == world.procs[f.to].name)
}

/// Each field with the expression for it, where one is written.
fn written(asked: &Asked, f: &Family) -> Vec<Option<Tokens>> {
    let fields = asked.fields().0;
    let value = |name: &str| fields.iter().find(|(n, v)| n == name && !(v.len() == 1 && v[0].is("_"))).map(|(_, v)| v.clone());
    f.fields.iter().map(|(name, _)| value(name)).collect()
}

/// The parts of a key that a predicate fixes.
fn kept(world: &World, asked: &Asked, f: &Family) -> Vec<usize> {
    let mut out = Vec::new();
    if asked.to.as_ref().is_some_and(|t| t.index.is_some()) {
        out.push(0);
    }
    if let Some(from) = &asked.from {
        out.push(1);
        if from.index.is_some() {
            out.push(2);
        }
    }
    let mut at = HEADER;
    for ((_, ty), e) in f.fields.iter().zip(written(asked, f)) {
        let n = scalars(world, ty).map_or(0, |s| s.len());
        if e.is_some() {
            out.extend(at..at + n);
        }
        at += n;
    }
    out
}

impl<'w> Eval<'w> {
    /// Appends the words of `v`, with zeros in every part that its variant does not use.
    pub fn flatten(&mut self, v: &Val, ty: &Ty, out: &mut Vec<T>, line: u32) -> Result<()> {
        let world = self.world;
        match (v, ty) {
            (Val::Never, _) => {
                let Some(all) = scalars(world, ty) else { return refuse(line, "a message of no fixed size") };
                for s in all {
                    out.push(self.blank(s));
                }
                Ok(())
            }
            (Val::Unit, _) => Ok(()),
            (Val::Bool(t), Ty::Bool) => {
                out.push(*t);
                Ok(())
            }
            (Val::Lit(..), Ty::Int(..)) => {
                let v = self.coerce(v.clone(), ty, line)?;
                self.flatten(&v, ty, out, line)
            }
            (Val::Int { t, .. }, Ty::Int(w, _)) if self.terms.width(*t) == *w => {
                out.push(*t);
                Ok(())
            }
            (Val::Pid { set, index }, Ty::Pid) => {
                out.extend([*set, *index]);
                Ok(())
            }
            (Val::Tuple(parts), Ty::Tuple(types)) if parts.len() == types.len() => {
                parts.iter().zip(types).try_for_each(|(p, ty)| self.flatten(p, ty, out, line))
            }
            (Val::Option { some, inner }, Ty::Option(ty)) => {
                out.push(*some);
                let from = out.len();
                self.flatten(inner, ty, out, line)?;
                self.blank_unless(*some, &mut out[from..]);
                Ok(())
            }
            (Val::Struct(_, values), Ty::Struct(name)) if world.structs.contains_key(name) => {
                world.structs[name].iter().try_for_each(|(f, ty)| self.flatten(&values[f], ty, out, line))
            }
            (Val::Enum { tag, cases, .. }, Ty::Struct(name)) => {
                out.push(*tag);
                for (k, ((_, fields), case)) in world.enums[name].iter().zip(cases).enumerate() {
                    let (from, number) = (out.len(), self.terms.bv(8, k as u64));
                    for (n, (_, ty)) in fields.iter().enumerate() {
                        let part = match case {
                            Val::Tuple(parts) => parts[n].clone(),
                            _ => Val::Never,
                        };
                        self.flatten(&part, ty, out, line)?;
                    }
                    let here = self.terms.eq(*tag, number);
                    self.blank_unless(here, &mut out[from..]);
                }
                Ok(())
            }
            (Val::Opaque(what), _) => refuse(line, what.clone()),
            _ => refuse(line, "a value whose type differs from its message's"),
        }
    }

    fn blank(&mut self, s: Scalar) -> T {
        match s {
            Scalar::Bool => self.terms.bool(false),
            Scalar::Bv(w) => self.terms.bv(w, 0),
            Scalar::Int => self.terms.int(0),
        }
    }

    fn blank_unless(&mut self, used: T, parts: &mut [T]) {
        for part in parts {
            let Sort::Scalar(s) = self.terms.sort(*part) else { unreachable!("a word") };
            let zero = self.blank(s);
            *part = self.terms.ite(used, *part, zero);
        }
    }

    pub fn unflatten(&mut self, ty: &Ty, from: &mut dyn Iterator<Item = T>, line: u32) -> Result<Val> {
        let world = self.world;
        let mut next = || from.next().map_or_else(|| refuse(line, "a message that ends early"), Ok);
        Ok(match ty {
            Ty::Unit => Val::Unit,
            Ty::Bool => Val::Bool(next()?),
            Ty::Int(_, signed) => Val::Int { signed: *signed, t: next()? },
            Ty::Pid => Val::Pid { set: next()?, index: next()? },
            Ty::Tuple(all) => Val::Tuple(all.iter().map(|ty| self.unflatten(ty, from, line)).collect::<Result<_>>()?),
            Ty::Option(inner) => Val::Option { some: next()?, inner: Box::new(self.unflatten(inner, from, line)?) },
            Ty::Struct(name) if world.structs.contains_key(name) => {
                let mut fields = Vals::new();
                for (f, ty) in &world.structs[name] {
                    fields.insert(f.clone(), self.unflatten(ty, from, line)?);
                }
                Val::Struct(name.clone(), fields)
            }
            Ty::Struct(name) if world.enums.contains_key(name) => {
                let tag = next()?;
                let mut cases = Vec::new();
                for (_, fields) in &world.enums[name] {
                    cases.push(Val::Tuple(fields.iter().map(|(_, ty)| self.unflatten(ty, from, line)).collect::<Result<_>>()?));
                }
                Val::Enum { name: name.clone(), tag, cases }
            }
            _ => return refuse(line, "a message of no fixed size"),
        })
    }

    /// Whether `key` is what [`Eval::flatten`] makes of some value.
    pub fn canonical(&mut self, key: &[T], ty: &Ty, line: u32) -> Result<T> {
        if is_always_canonical(self.world, ty) && scalar_len(self.world, ty) == Some(key.len()) {
            return Ok(self.terms.bool(true));
        }
        let v = self.unflatten(ty, &mut key.iter().copied(), line)?;
        let mut again = Vec::new();
        self.flatten(&v, ty, &mut again, line)?;
        let mut parts = vec![self.terms.same(key, &again)];
        self.tags(&v, &mut parts);
        Ok(self.terms.and(&parts))
    }

    /// Unflattens `key` once and returns both the value and its canonicality predicate.
    pub fn canonical_val(&mut self, key: &[T], ty: &Ty, line: u32) -> Result<(Val, T)> {
        let v = self.unflatten(ty, &mut key.iter().copied(), line)?;
        if is_always_canonical(self.world, ty) {
            return Ok((v, self.terms.bool(true)));
        }
        let mut again = Vec::new();
        self.flatten(&v, ty, &mut again, line)?;
        let mut parts = vec![self.terms.same(key, &again)];
        self.tags(&v, &mut parts);
        Ok((v, self.terms.and(&parts)))
    }

    /// What holds of every message that was ever sent.
    pub fn genuine(&mut self, family: usize, key: &[T], line: u32) -> Result<Vec<T>> {
        let world = self.world;
        let f = &world.mail.families[family];
        let sent = self.terms.get(world.mail.map(&self.state, Seen::Sent, family), key);
        let mut senders = Vec::new();
        for s in &f.senders {
            let number = self.terms.bv(8, *s as u64);
            let (this, real) = (self.terms.eq(key[1], number), self.within(*s, key[2]));
            senders.push(self.terms.and(&[this, real]));
        }
        let mut facts = vec![self.terms.or(&senders), self.within(f.to, key[0])];
        let mut at = HEADER;
        for (_, ty) in &f.fields {
            let n = scalar_len(world, ty).unwrap_or(0);
            facts.push(self.canonical(&key[at..at + n], ty, line)?);
            at += n;
        }
        Ok(facts.into_iter().map(|t| self.terms.implies(sent, t)).collect())
    }

    /// Every tag in `v` numbers a variant.
    pub fn tags(&mut self, v: &Val, out: &mut Vec<T>) {
        match v {
            Val::Enum { name, tag, cases } => {
                let most = self.terms.bv(8, self.world.enums[name].len() as u64);
                out.push(self.terms.cmp("bvult", *tag, most));
                cases.iter().for_each(|c| self.tags(c, out));
            }
            Val::Tuple(parts) => parts.iter().for_each(|p| self.tags(p, out)),
            Val::Struct(_, fields) => fields.values().for_each(|p| self.tags(p, out)),
            Val::Option { inner, .. } => self.tags(inner, out),
            _ => {}
        }
    }

    /// One arbitrary value of `ty`, as words.
    pub fn arbitrary_key(&mut self, ty: &Ty, name: &str, line: u32) -> Result<Vec<T>> {
        let Some(all) = scalars(self.world, ty) else { return refuse(line, format!("the elements of `{name}`")) };
        let out: Vec<T> = all.into_iter().map(|s| self.skolem(name, s)).collect();
        Ok(out)
    }

    /// An arbitrary value at which a claim is judged.
    pub fn skolem(&mut self, name: &str, scalar: Scalar) -> T {
        let sort = Sort::Scalar(scalar);
        let kept = if self.seeking == 0 { self.again.pop_front() } else { None };
        let t = match kept {
            Some(t) if self.terms.sort(t) == sort => t,
            _ => self.terms.fresh(name, sort),
        };
        if self.seeking == 0 || matches!(self.reading, Reading::Assume(_)) {
            self.skolems.push(t);
        }
        t
    }

    fn pid(&mut self, set: usize, index: T) -> Val {
        Val::Pid { set: self.terms.bv(8, set as u64), index }
    }

    /// The process a `send` goes to, or a claim's end of a message.
    /// Also returns whether the text names it.
    fn address(&mut self, tokens: &[Token], line: u32) -> Result<(Val, bool)> {
        let named = tokens.first().and_then(|t| self.world.procs.iter().position(|p| p.name == t.text));
        let whole = member(tokens);
        match named {
            Some(set) if tokens.len() == 1 && self.world.procs[set].domain.is_none() => {
                let index = self.world.procs[set].lo;
                Ok((self.pid(set, index), true))
            }
            Some(set) if whole && self.world.procs[set].domain.is_some() => {
                let index = self.tokens(&tokens[2..tokens.len() - 1], line)?;
                let index = match index {
                    Val::Int { t, signed: false } if self.terms.width(t) < 64 => self.terms.resize(t, 64, false),
                    v => self.int(v, 64, line)?,
                };
                Ok((self.pid(set, index), true))
            }
            _ => match self.tokens(tokens, line)? {
                v @ Val::Pid { .. } => Ok((v, false)),
                Val::Opaque(what) => refuse(line, what),
                _ => refuse(line, format!("the address `{}`", render(tokens))),
            },
        }
    }

    fn within(&mut self, set: usize, index: T) -> T {
        let (lo, hi) = (self.world.procs[set].lo, self.world.procs[set].hi);
        let (above, below) = (self.terms.cmp("bvule", lo, index), self.terms.cmp("bvult", index, hi));
        self.terms.and(&[above, below])
    }

    pub fn send(&mut self, target: &[Token], message: &[Token], line: u32) -> Result<()> {
        self.addressed(target, message, line, &mut |e, family, key, when| e.deliver(family, key, when))
    }

    /// Hands each kind of message that this may be to `take`, with its key and when it is this one.
    pub fn addressed(&mut self, target: &[Token], message: &[Token], line: u32, take: Take<'_, 'w>) -> Result<()> {
        let world = self.world;
        let Some(me) = self.me.map(|me| &self.state.slots[me]) else { return refuse(line, "`send` outside a process") };
        let (mine, my_index) = (me.set, me.index);
        let (Val::Pid { set, index }, named) = self.address(target, line)? else { unreachable!("an address is a pid") };
        let path = self.path.clone();
        let path = self.terms.and(&path);
        let mine = self.terms.bv(8, mine as u64);
        let mut typed: Option<(String, Val)> = None;
        let written = message.first().map(|t| &t.text).filter(|n| world.enums.contains_key(*n) || world.structs.contains_key(*n));
        let (mut reached, mut refused) = (Vec::new(), None);
        for (k, f) in world.mail.families.iter().enumerate() {
            let number = self.terms.bv(8, f.to as u64);
            let chosen = self.terms.eq(set, number);
            if self.terms.as_bool(chosen) == Some(false) {
                continue;
            }
            let name = f.path.split("::").next().unwrap_or_default().to_owned();
            if written.is_some_and(|n| *n != name) {
                continue;
            }
            if typed.as_ref().is_none_or(|(n, _)| *n != name) {
                let v = self.typed_tokens(message, &super::eval::parse_ty(&name), line);
                match v {
                    Ok(v) => typed = Some((name.clone(), v)),
                    Err(e) if written.is_some() || self.terms.as_bv(set).is_some() => return Err(e),
                    Err(e) => {
                        refused = Some(e);
                        continue;
                    }
                }
            }
            let v = &typed.as_ref().unwrap().1;
            let (here, values) = match (f.variant, v) {
                (_, Val::Enum { name: other, .. } | Val::Struct(other, _)) if *other != name => continue,
                (Some(n), Val::Enum { tag, cases, .. }) => {
                    let number = self.terms.bv(8, n as u64);
                    let here = self.terms.eq(*tag, number);
                    match &cases[n] {
                        Val::Tuple(values) => (here, values.clone()),
                        _ => continue,
                    }
                }
                (None, Val::Struct(_, values)) => (chosen, f.fields.iter().map(|(n, _)| values[n].clone()).collect()),
                (None, v) => (chosen, vec![v.clone()]),
                _ => return refuse(line, "this message"),
            };
            let when = self.terms.and(&[chosen, here]);
            if self.terms.as_bool(when) == Some(false) {
                continue;
            }
            let exists = self.within(f.to, index);
            let lost = self.terms.implies(when, exists);
            if named {
                self.require(lost, line);
            } else {
                self.facts.push(self.terms.implies(path, lost));
            }
            let mut key = vec![index, mine, my_index];
            for (v, (_, ty)) in values.iter().zip(&f.fields) {
                self.flatten(v, ty, &mut key, line)?;
            }
            reached.push(when);
            take(self, k, &key, when);
        }
        if let Some(refusal) = refused.filter(|_| reached.is_empty()) {
            return Err(refusal);
        }
        let some = self.terms.or(&reached);
        if reached.is_empty() {
            return refuse(line, "this message");
        }
        if self.terms.as_bool(some) != Some(true) && self.terms.as_bv(set).is_some() {
            return refuse(line, "this message");
        }
        self.facts.push(self.terms.implies(path, some));
        Ok(())
    }

    pub fn deliver(&mut self, family: usize, key: &[T], when: T) {
        let world = self.world;
        let mail = &world.mail;
        let copies = match mail.families[family].copies.as_slice() {
            [n] => self.terms.bv(64, *n),
            options => {
                let n = self.terms.fresh("the copies that arrive", Sort::Scalar(Scalar::Bv(64)));
                let each: Vec<T> = options
                    .iter()
                    .map(|k| {
                        let k = self.terms.bv(64, *k);
                        self.terms.eq(n, k)
                    })
                    .collect();
                let fact = self.terms.or(&each);
                self.facts.push(fact);
                n
            }
        };
        let yes = self.terms.bool(true);
        let zero = self.terms.bv(64, 0);
        let lost = self.terms.eq(copies, zero);
        let not_lost = self.terms.not(lost);
        let arrives = self.terms.and(&[when, not_lost]);
        for (k, m) in mail.mono.iter().enumerate().filter(|(_, m)| m.family == family) {
            let dup = mail.families[family].copies.contains(&2);
            let ch = &key[..HEADER];
            let val = key[m.part];
            let before_cnt = mail.between(self.terms, &self.state, world, family, key);
            let was_empty = before_cnt.map(|c| self.terms.eq(c, zero));
            let cur_has_sent = mail.mono_val(self.terms, &self.state, world, k, "has_sent", ch);
            let cur_last_sent = mail.mono_val(self.terms, &self.state, world, k, "last_sent", ch);
            let cur_nondec = mail.mono_val(self.terms, &self.state, world, k, "nondec", ch);
            let cur_strict = mail.mono_val(self.terms, &self.state, world, k, "strict", ch);
            let cur_head_known = mail.mono_val(self.terms, &self.state, world, k, "head_known", ch);
            let cur_head_val = mail.mono_val(self.terms, &self.state, world, k, "head_val", ch);
            let (le_op, lt_op) = if m.signed { ("bvsle", "bvslt") } else { ("bvule", "bvult") };
            let ge = self.terms.cmp(le_op, cur_last_sent, val);
            let gt = self.terms.cmp(lt_op, cur_last_sent, val);
            let not_has_sent = self.terms.not(cur_has_sent);
            let ge_or_first = self.terms.or(&[not_has_sent, ge]);
            let gt_or_first = self.terms.or(&[not_has_sent, gt]);
            let next_nondec = self.terms.and(&[cur_nondec, ge_or_first]);
            let next_strict = if dup { self.terms.bool(false) } else { self.terms.and(&[cur_strict, gt_or_first]) };
            let (next_head_known, next_head_val) = match was_empty {
                Some(empty) => (self.terms.ite(empty, yes, cur_head_known), self.terms.ite(empty, val, cur_head_val)),
                None => (self.terms.bool(false), cur_head_val),
            };
            self.set_mono(k, ch, "nondec", arrives, next_nondec);
            self.set_mono(k, ch, "strict", arrives, next_strict);
            self.set_mono(k, ch, "last_sent", arrives, val);
            self.set_mono(k, ch, "has_sent", arrives, yes);
            self.set_mono(k, ch, "head_known", arrives, next_head_known);
            self.set_mono(k, ch, "head_val", arrives, next_head_val);
        }
        for (k, b) in mail.behind.iter().enumerate().filter(|(_, b)| b.later == family) {
            let Some(before) = mail.between(self.terms, &self.state, world, b.earlier, key) else { continue };
            let (lost, none) = (self.terms.eq(copies, zero), self.terms.eq(before, zero));
            let (arrives, some) = (self.terms.not(lost), self.terms.not(none));
            let when = self.terms.and(&[when, arrives, some]);
            self.line_up(k, key, when, yes);
        }
        for seen in [Seen::Sent, Seen::Waiting] {
            let map = mail.map(&self.state, seen, family);
            let value = if seen == Seen::Sent {
                yes
            } else {
                let now = self.terms.get(map, key);
                self.terms.bin("bvadd", now, copies)
            };
            let put = self.terms.put(map, key, value);
            let map = self.terms.ite(when, put, map);
            self.state.globals.insert(slot(seen, family), Val::Map(map));
        }
        let tracked = mail.tracked.iter().enumerate().filter(|(_, t)| t.family == family);
        for (k, t) in tracked {
            let value = match t.seen {
                Seen::Sent => yes,
                Seen::Received => continue,
                Seen::Waiting => {
                    let now = mail.read(world, self.terms, &self.state, k, key);
                    let next = self.terms.bin("bvadd", now, copies);
                    if t.keep.is_empty() {
                        self.room(when, now, next);
                    }
                    next
                }
            };
            mail.write(world, self.terms, &mut self.state, k, key, (when, value));
        }
    }

    fn line_up(&mut self, k: usize, key: &[T], when: T, may: T) {
        let name = self.world.mail.line(self.world, k);
        let Val::Map(map) = self.state.globals[&name] else { unreachable!("an order is a map") };
        let put = self.terms.put(map, &key[..HEADER], may);
        let map = self.terms.ite(when, put, map);
        self.state.globals.insert(name, Val::Map(map));
    }

    fn set_mono(&mut self, k: usize, channel: &[T], slot_kind: &str, when: T, val: T) {
        let name = self.world.mail.mono_name(self.world, k, slot_kind);
        let Val::Map(map) = self.state.globals[&name] else { unreachable!("a mono tracker is a map") };
        let put = self.terms.put(map, channel, val);
        let map = self.terms.ite(when, put, map);
        self.state.globals.insert(name, Val::Map(map));
    }

    /// Whether a pattern may match some message of a kind.
    fn deferrable(&mut self, family: usize, defers: &[Tokens], line: u32) -> Result<bool> {
        let f = &self.world.mail.families[family];
        let key: Vec<T> = sorts(self.world, f).into_iter().map(|s| self.terms.fresh("any message", Sort::Scalar(s))).collect();
        let mut parts = key[HEADER..].iter().copied();
        let mut values = Vec::new();
        for (_, ty) in &f.fields {
            values.push(self.unflatten(ty, &mut parts, line)?);
        }
        let message = self.message(f, values);
        for defer in defers {
            let pattern = message_pattern(defer, line)?;
            let deferred = self.fits(&pattern, &message, &mut Vals::new(), line)?;
            if self.terms.as_bool(deferred) != Some(false) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn room(&mut self, when: T, count: T, next: T) {
        let mut conds = self.path.clone();
        conds.push(when);
        let active = self.terms.and(&conds);
        let ok = self.terms.cmp("bvule", count, next);
        let fits = self.terms.implies(active, ok);
        self.facts.push(fits);
        self.room.push(fits);
    }

    /// Takes any waiting message for the process that moves, or times out.
    pub fn receive(&mut self, defers: &[Tokens], timeout: bool, line: u32, when: &mut Vec<T>) -> Result<Arrival> {
        let world = self.world;
        let me = &self.state.slots[self.me.expect("a process receives")];
        let (mine, my_index) = (me.set, me.index);
        let took = if timeout { self.terms.fresh("a message arrives", BOOL) } else { self.terms.bool(true) };
        let from = Val::Pid {
            set: self.terms.fresh("the sender's set", Sort::Scalar(Scalar::Bv(8))),
            index: self.terms.fresh("the sender", Sort::Scalar(Scalar::Bv(64))),
        };
        let families: Vec<usize> = (0..world.mail.families.len()).filter(|k| world.mail.families[*k].to == mine).collect();
        let name = world.mail.families[families[0]].path.split("::").next().unwrap_or_default().to_owned();
        let ty = super::eval::parse_ty(&name);
        let message = self.fresh(&ty, "message");
        let mut any = Vec::new();
        let mut keys = Vec::new();
        let mut choices = Vec::new();
        for &k in &families {
            let f = &world.mail.families[k];
            let Val::Pid { set, index } = from else { unreachable!("a sender is a pid") };
            let (here, values, key) = self.keyed(k, [my_index, set, index], &message, line)?;
            let waiting = world.mail.map(&self.state, Seen::Waiting, k);
            let count = self.terms.get(waiting, &key);
            let zero = self.terms.bv(64, 0);
            let none = self.terms.eq(count, zero);
            let some = self.terms.not(none);
            any.push(self.terms.and(&[here, some]));
            let mut words = vec![(1, set), (2, index)];
            let mut at = HEADER;
            for (v, (_, ty)) in values.iter().zip(&f.fields) {
                raw(world, v, ty, &mut at, &mut words);
            }
            let tag = match (&message, f.variant) {
                (Val::Enum { tag, .. }, Some(n)) => Some((*tag, n as u64)),
                _ => None,
            };
            choices.push(Choice { family: k, tag, words, key: key.clone() });
            keys.push((k, key, here));
        }
        let any = self.terms.or(&any);
        when.push(self.terms.implies(took, any));
        let Val::Pid { set, index } = from else { unreachable!("a sender is a pid") };
        let mut senders = Vec::new();
        for s in 0..world.procs.len() {
            let number = self.terms.bv(8, s as u64);
            let (this, real) = (self.terms.eq(set, number), self.within(s, index));
            senders.push(self.terms.and(&[this, real]));
        }
        let real = self.terms.or(&senders);
        when.push(self.terms.implies(took, real));
        self.path.clone_from(when);
        for defer in defers {
            let pattern = message_pattern(defer, line)?;
            let deferred = self.fits(&pattern, &message, &mut Vals::new(), line)?;
            let wanted = self.terms.not(deferred);
            when.push(self.terms.implies(took, wanted));
        }
        for (k, b) in world.mail.behind.iter().enumerate().filter(|(_, b)| world.mail.families[b.earlier].to == mine) {
            let Some((_, key, here)) = keys.iter().find(|(family, ..)| *family == b.earlier) else { continue };
            if self.deferrable(b.later, defers, line)? {
                continue;
            }
            let Some(others) = world.mail.between(self.terms, &self.state, world, b.later, key) else { continue };
            let zero = self.terms.bv(64, 0);
            let none = self.terms.eq(others, zero);
            let may = world.mail.may_wait(self.terms, &self.state, world, k, &key[..HEADER]);
            let first = self.terms.or(&[none, may]);
            let this = self.terms.and(&[took, *here]);
            when.push(self.terms.implies(this, first));
        }
        let mut defer_mono: BTreeSet<usize> = BTreeSet::new();
        let mut checked_defer: BTreeMap<usize, bool> = BTreeMap::new();
        for (k, m) in world.mail.mono.iter().enumerate().filter(|(_, m)| world.mail.families[m.family].to == mine) {
            let deferrable = match checked_defer.get(&m.family) {
                Some(&d) => d,
                None => {
                    let d = self.deferrable(m.family, defers, line)?;
                    checked_defer.insert(m.family, d);
                    d
                }
            };
            if deferrable {
                defer_mono.insert(m.family);
                continue;
            }
            let Some((_, key, here)) = keys.iter().find(|(family, ..)| *family == m.family) else { continue };
            let dup = world.mail.families[m.family].copies.contains(&2);
            let ch = &key[..HEADER];
            let val = key[m.part];
            let head_known = world.mail.mono_val(self.terms, &self.state, world, k, "head_known", ch);
            let head_val = world.mail.mono_val(self.terms, &self.state, world, k, "head_val", ch);
            let nondec = world.mail.mono_val(self.terms, &self.state, world, k, "nondec", ch);
            let strict = world.mail.mono_val(self.terms, &self.state, world, k, "strict", ch);
            let has_recv = world.mail.mono_val(self.terms, &self.state, world, k, "has_recv", ch);
            let last_recv = world.mail.mono_val(self.terms, &self.state, world, k, "last_recv", ch);
            let (le_op, lt_op) = if m.signed { ("bvsle", "bvslt") } else { ("bvule", "bvult") };
            let this = self.terms.and(&[took, *here]);
            let p_head = self.terms.and(&[this, head_known]);
            let c_head = self.terms.eq(val, head_val);
            when.push(self.terms.implies(p_head, c_head));
            let p_nondec = self.terms.and(&[this, nondec, has_recv]);
            let c_nondec = self.terms.cmp(le_op, last_recv, val);
            when.push(self.terms.implies(p_nondec, c_nondec));
            if !dup {
                let p_strict = self.terms.and(&[this, strict, has_recv]);
                let c_strict = self.terms.cmp(lt_op, last_recv, val);
                when.push(self.terms.implies(p_strict, c_strict));
            }
        }
        self.path.clone_from(when);
        for (k, key, here) in keys {
            let when = self.terms.and(&[took, here]);
            self.consume(k, &key, when, &defer_mono);
        }
        self.incoming = Some(Incoming { took, from, message });
        Ok(Arrival { took, to: my_index, choices })
    }

    /// Whether `message` is of the kind `family`, with its fields and its key there.
    fn keyed(&mut self, family: usize, ends: [T; HEADER], message: &Val, line: u32) -> Result<(T, Vec<Val>, Vec<T>)> {
        let f = &self.world.mail.families[family];
        let (here, values) = match (f.variant, message) {
            (Some(n), Val::Enum { tag, cases, .. }) => {
                let number = self.terms.bv(8, n as u64);
                let Val::Tuple(values) = &cases[n] else { unreachable!("a received message has every case") };
                (self.terms.eq(*tag, number), values.clone())
            }
            (None, Val::Struct(_, values)) => (self.terms.bool(true), f.fields.iter().map(|(n, _)| values[n].clone()).collect()),
            (_, v) => (self.terms.bool(true), vec![v.clone()]),
        };
        let mut key = ends.to_vec();
        for (v, (_, ty)) in values.iter().zip(&f.fields) {
            self.flatten(v, ty, &mut key, line)?;
        }
        Ok((here, values, key))
    }

    /// Each message that the process in `slot` may still work on, by kind and key, with the fact that
    /// it was received if it is that one. A step that keeps a message has just received it, and
    /// nothing else writes what it keeps, so this needs no proof by the solver.
    pub fn working_on(&mut self, slot: usize) -> Result<Vec<(usize, Vec<T>, T)>> {
        let world = self.world;
        let me = self.state.slots[slot].clone();
        let mut out = Vec::new();
        for (_, kept) in me.locals.iter().filter(|(name, _)| name.starts_with(KEPT)) {
            let Val::Option { some, inner } = kept else { continue };
            let Val::Tuple(parts) = &**inner else { continue };
            let [Val::Pid { set, index }, message] = parts.as_slice() else { continue };
            for family in (0..world.mail.families.len()).filter(|k| world.mail.families[*k].to == me.set) {
                let (here, _, key) = self.keyed(family, [me.index, *set, *index], message, 0)?;
                let when = self.terms.and(&[*some, here]);
                if self.terms.as_bool(when) == Some(false) {
                    continue;
                }
                let received = self.terms.get(world.mail.map(&self.state, Seen::Received, family), &key);
                out.push((family, key, self.terms.implies(when, received)));
            }
        }
        Ok(out)
    }

    fn consume(&mut self, family: usize, key: &[T], when: T, defer_mono: &BTreeSet<usize>) {
        let world = self.world;
        let mail = &world.mail;
        let (yes, one) = (self.terms.bool(true), self.terms.bv(64, 1));
        for seen in [Seen::Received, Seen::Waiting] {
            let map = mail.map(&self.state, seen, family);
            let value = if seen == Seen::Received {
                yes
            } else {
                let now = self.terms.get(map, key);
                self.terms.bin("bvsub", now, one)
            };
            let put = self.terms.put(map, key, value);
            let map = self.terms.ite(when, put, map);
            self.state.globals.insert(slot(seen, family), Val::Map(map));
        }
        for (k, t) in mail.tracked.iter().enumerate().filter(|(_, t)| t.family == family) {
            let value = match t.seen {
                Seen::Received => yes,
                Seen::Sent => continue,
                Seen::Waiting => {
                    let now = mail.read(world, self.terms, &self.state, k, key);
                    self.terms.bin("bvsub", now, one)
                }
            };
            mail.write(world, self.terms, &mut self.state, k, key, (when, value));
        }
        let (no, zero) = (self.terms.bool(false), self.terms.bv(64, 0));
        for k in (0..mail.behind.len()).filter(|k| [mail.behind[*k].later, mail.behind[*k].earlier].contains(&family)) {
            let Some(left) = mail.between(self.terms, &self.state, world, family, key) else { continue };
            let none = self.terms.eq(left, zero);
            let when = self.terms.and(&[when, none]);
            self.line_up(k, key, when, no);
        }
        let ch = &key[..HEADER];
        for (k, m) in mail.mono.iter().enumerate().filter(|(_, m)| m.family == family) {
            self.set_mono(k, ch, "head_known", when, no);
            self.set_mono(k, ch, "has_recv", when, yes);
            if defer_mono.contains(&family) {
                self.set_mono(k, ch, "nondec", when, no);
                self.set_mono(k, ch, "strict", when, no);
            } else {
                self.set_mono(k, ch, "last_recv", when, key[m.part]);
            }
        }
    }

    /// What `name` stands for in the arm that the process in `slot` is in, or was in last: a part of the
    /// message that the arm took, or the index of its sender. Only the prover keeps that message, so
    /// only a lemma or a saved fact can ask.
    pub fn of_message(&mut self, slot: usize, name: &str, line: u32) -> Result<Val> {
        let world = self.world;
        let set = self.state.slots[slot].set;
        let unknown = || refuse(line, format!("the process local `{name}`"));
        let Some(arms) = world.mail.binds.get(&(set, name.to_owned())) else { return unknown() };
        let mut out: Option<Val> = None;
        for arm in arms {
            let Some(Val::Option { some, inner }) = self.state.slots[slot].locals.get(&format!("{KEPT}{}", arm.id)).cloned() else { continue };
            let Val::Tuple(parts) = *inner else { continue };
            let (fits, mut bound) = self.takes((&arm.pattern, arm.from.as_deref(), None), &parts[0], &parts[1], line)?;
            let v = match bound.remove(name) {
                Some(Val::Pid { index, .. }) => {
                    let senders: BTreeSet<usize> = world.mail.families.iter().filter(|f| f.to == set).flat_map(|f| f.senders.iter().copied()).collect();
                    if senders.len() != 1 {
                        return refuse(line, format!("`{name}`, which may be a process of more than one set"));
                    }
                    Val::Int { signed: false, t: index }
                }
                Some(v) => v,
                None => continue,
            };
            out = Some(match out {
                Some(other) => {
                    let here = self.terms.and(&[some, fits]);
                    self.merge(here, v, other, line)?
                }
                None => v,
            });
        }
        out.map_or_else(unknown, Ok)
    }

    /// Whether `arm` takes a message, with what it binds.
    pub fn takes(&mut self, arm: (&[Token], Option<&str>, Option<&Tokens>), from: &Val, message: &Val, line: u32) -> Result<(T, Vals)> {
        let (pattern, sender, guard) = arm;
        let mut bound = Vals::new();
        let pattern = message_pattern(pattern, line)?;
        let guarded = guard.map(|g| known_expression(g, line)).transpose()?;
        if super::eval::apart(&pattern, guarded.as_deref(), line)?.is_some() {
            return refuse(line, "a guard after alternatives: write an arm for each one");
        }
        let mut fits = self.fits(&pattern, message, &mut bound, line)?;
        if let Some(name) = sender {
            bound.insert(name.to_owned(), from.clone());
        }
        if let (Some(guard), Some(e)) = (guard, guarded) {
            self.scopes.push(bound.clone());
            let v = self.still(&e, "the guard of a `receive`", |s| s.under(fits, true, |s| s.unsigned(|s| s.tokens(guard, line))));
            self.scopes.pop();
            let v = v?;
            let v = self.truth(v, line)?;
            fits = self.terms.and(&[fits, v]);
        }
        Ok((fits, bound))
    }

    /// Runs the arm for the message that the step received.
    pub fn dispatch(&mut self, arms: &[ReceiveArm], timeout: Option<&Timeout>, line: u32, types: &BTreeMap<String, Ty>) -> Result<()> {
        let Some(incoming) = self.incoming.clone() else { return refuse(line, "a `receive` inside a step") };
        self.branch(
            incoming.took,
            line,
            |s| s.arm(arms, &incoming, line, types).map(|()| Val::Unit),
            |s| match timeout {
                Some(t) => s.sequence(&t.body, types).map(|()| Val::Unit),
                None => Ok(Val::Unit),
            },
        )
        .map(|_| ())
    }

    fn arm(&mut self, arms: &[ReceiveArm], incoming: &Incoming, line: u32, types: &BTreeMap<String, Ty>) -> Result<()> {
        let Some(arm) = arms.first() else {
            self.unhandled(line);
            return Ok(());
        };
        let (fits, bound) = self.takes((&arm.pattern, arm.from.as_deref(), arm.guard.as_ref()), &incoming.from, &incoming.message, arm.line)?;
        self.branch(
            fits,
            arm.line,
            |s| {
                s.scopes.push(bound);
                let out = s.sequence(&arm.body, types);
                s.scopes.pop();
                out.map(|()| Val::Unit)
            },
            |s| s.arm(&arms[1..], incoming, line, types).map(|()| Val::Unit),
        )
        .map(|_| ())
    }

    /// The panic of a message that no arm takes.
    pub fn unhandled(&mut self, line: u32) {
        let yes = self.terms.bool(true);
        self.site(yes, line, Kind::Panic);
    }

    /// A predicate about messages in a claim.
    pub fn messages(&mut self, body: &[Token], line: u32) -> Result<Val> {
        let world = self.world;
        let parsed = known_asked(body, line);
        let Some(asked) = parsed.as_ref().as_ref() else { return refuse(line, "a malformed predicate about messages") };
        let families: Vec<usize> = (0..world.mail.families.len()).filter(|k| names(world, asked, &world.mail.families[*k])).collect();
        if asked.how == How::Is {
            return self.whether(asked, &families, line);
        }
        if asked.how == How::Behind {
            return self.any_behind(asked, line);
        }
        let all = asked.how == How::Forall;
        if self.positive.is_none() {
            let mut any = |s: &mut Self| {
                s.positive = Some(all != matches!(s.reading, Reading::Assume(_)));
                s.messages(body, line).map(drop)
            };
            return self.either(line, &mut any, &mut |s| s.messages(body, line));
        }
        let mut found = Vec::new();
        for k in families {
            self.read_at_each(asked, k, &mut found, line)?;
        }
        Ok(Val::Bool(if all { self.terms.and(&found) } else { self.terms.or(&found) }))
    }

    /// The state knows only which messages may wait behind others, so a claim can say that none does.
    fn any_behind(&mut self, asked: &Asked, line: u32) -> Result<Val> {
        let world = self.world;
        if matches!(self.reading, Reading::Claim(_)) && self.positive != Some(false) {
            return refuse(line, "`behind(..)` where a claim needs it to be true: a proof only shows that no message waits behind another");
        }
        let mut wanted = [None, None];
        for (end, wanted) in [&asked.from, &asked.to].into_iter().zip(&mut wanted) {
            let Some(end) = end else { continue };
            let index = match &end.index {
                Some(index) => {
                    let v = self.unsigned(|s| s.tokens(index, line))?;
                    Some(self.int(v, 64, line)?)
                }
                None => None,
            };
            *wanted = Some((set_of(world, end, line)?, index));
        }
        let mut found = Vec::new();
        let pairs = world.mail.pairs(world, asked);
        if pairs.is_empty() {
            return refuse(line, "`behind(..)` for kinds of message that no mailbox takes");
        }
        for (later, earlier) in pairs {
            if later == earlier {
                return refuse(line, "`behind(..)` for two messages of one kind");
            }
            let Some(k) = world.mail.behind.iter().position(|b| *b == Behind { later, earlier }) else { continue };
            let f = &world.mail.families[later];
            if f.senders.iter().chain([&f.to]).any(|s| world.procs[*s].symbolic) {
                return refuse(line, "`behind(..)` for a process set of unknown size");
            }
            let slots: Vec<(usize, T)> = self.state.slots.iter().map(|s| (s.set, s.index)).collect();
            let is = |terms: &mut Terms, slot: usize, end: Option<(usize, Option<T>)>| match end {
                None => terms.bool(true),
                Some((set, _)) if set != slots[slot].0 => terms.bool(false),
                Some((_, None)) => terms.bool(true),
                Some((_, Some(index))) => terms.eq(slots[slot].1, index),
            };
            let ends = |terms: &mut Terms, from: usize, to: usize| {
                let both = [is(terms, from, wanted[0]), is(terms, to, wanted[1])];
                terms.and(&both)
            };
            found.push(world.mail.some_behind(world, self.terms, &self.state, k, &ends));
        }
        Ok(Val::Bool(self.terms.or(&found)))
    }

    fn whether(&mut self, asked: &Asked, families: &[usize], line: u32) -> Result<Val> {
        let world = self.world;
        let mut found = Vec::new();
        for &k in families {
            let f = &world.mail.families[k];
            let zero = self.terms.bv(64, 0);
            let mut key = vec![zero, self.terms.bv(8, 0), zero];
            let (sites, risks) = (self.sites.len(), self.risks.len());
            for (end, at) in [(&asked.to, 0), (&asked.from, 2)] {
                let Some(end) = end else { continue };
                if at == 2 {
                    key[1] = self.terms.bv(8, set_of(world, end, line)? as u64);
                }
                if let Some(index) = &end.index {
                    let v = self.unsigned(|s| s.tokens(index, line))?;
                    key[at] = self.int(v, 64, line)?;
                }
            }
            for ((_, ty), e) in f.fields.iter().zip(written(asked, f)) {
                match e {
                    Some(e) => {
                        let v = self.unsigned(|s| s.typed_tokens(&e, ty, line))?;
                        self.flatten(&v, ty, &mut key, line)?;
                    }
                    None => self.flatten(&Val::Never, ty, &mut key, line)?,
                }
            }
            if self.sites.len() > sites || self.risks.len() > risks {
                match self.reading {
                    Reading::Assume(_) => self.sites.truncate(sites),
                    _ if self.lenient => return refuse(line, "a predicate about messages with a value that may fail to compute"),
                    _ => {}
                }
            }
            let keep = kept(world, asked, f);
            let t = if keep.len() == key.len() {
                self.terms.get(world.mail.map(&self.state, asked.seen, k), &key)
            } else {
                let wanted = Tracked { family: k, seen: asked.seen, keep };
                let Some(at) = world.mail.tracked.iter().position(|t| *t == wanted) else {
                    return refuse(line, "this predicate about messages");
                };
                world.mail.read(world, self.terms, &self.state, at, &key)
            };
            found.push(t);
        }
        if asked.seen != Seen::Waiting {
            return Ok(Val::Bool(self.terms.or(&found)));
        }
        let mut sum = self.terms.bv(64, 0);
        for t in found {
            sum = self.terms.bin("bvadd", sum, t);
        }
        Ok(Val::Int { signed: false, t: sum })
    }

    /// The parts of a quantifier over the messages of one family.
    fn read_at_each(&mut self, asked: &Asked, k: usize, out: &mut Vec<T>, line: u32) -> Result<()> {
        let world = self.world;
        let all = asked.how == How::Forall;
        let f = &world.mail.families[k];
        let Some(generic) = self.arbitrary(all) else { return refuse(line, "a quantifier over messages whose polarity is unclear") };
        let keys = if generic {
            let key = sorts(world, f).into_iter().enumerate();
            let key: Vec<T> = key.map(|(n, s)| self.skolem(&format!("{} {}", f.path, part_name(world, f, n)), s)).collect();
            self.msg_keys.push((k, key.clone()));
            vec![key]
        } else {
            self.partial |= !matches!(self.reading, Reading::Assume(_));
            self.known.at(&group(k))
        };
        let mut ends: Vec<(usize, Option<String>, usize)> = Vec::new();
        for (end, at) in [(&asked.to, 0), (&asked.from, 2)] {
            if let Some(end) = end {
                ends.push((at, end.index.as_ref().map(|i| render(i)), set_of(world, end, line)?));
            }
        }
        let pattern = known_message_pattern(&asked.message, line)?;
        let block = known_statements(&asked.body, line)?;
        let before = self.depth;
        let symbolic = ends.iter().filter(|(_, name, set)| name.is_some() && world.procs[*set].symbolic).count();
        let mut deepest = before;
        let anyone = generic && symbolic > 0 && matches!(self.reading, Reading::Assume(_));
        self.seeking += usize::from(!generic);
        self.hazy += 1;
        let tried = keys.len();
        let mut keys = keys;
        if !generic && matches!(self.reading, Reading::Claim(_)) {
            let key = sorts(world, f).into_iter().map(|s| self.skolem("a message", s)).collect();
            keys.push(key);
        }
        let around = self.probing;
        let map = world.mail.map(&self.state, asked.seen, k);
        let zero = (asked.seen == Seen::Waiting).then(|| self.terms.bv(64, 0));
        let end_members: Vec<Vec<(T, T)>> = ends
            .iter()
            .map(|(_, _, set)| self.state.slots.iter().filter(|s| s.set == *set).map(|s| (s.exists, s.index)).collect())
            .collect();
        let field_lens: Vec<usize> = f.fields.iter().map(|(_, ty)| scalar_len(world, ty).unwrap_or(0)).collect();
        for (n, key) in keys.into_iter().enumerate() {
            self.probing |= n == tried;
            let mut placed: Vec<Placed> = vec![(key, Vec::new(), Vals::new())];
            for ((at, name, set), members) in ends.iter().zip(&end_members) {
                let number = self.terms.bv(8, *set as u64);
                let mut next = Vec::new();
                for (key, guards, bound) in placed {
                    let mut guards = guards;
                    let mut key = key;
                    if *at == 2 {
                        let same_set = self.terms.eq(key[1], number);
                        if self.terms.as_bool(same_set) == Some(false) {
                            continue;
                        }
                        guards.push(same_set);
                        key[1] = number;
                    }
                    let Some(name) = name else {
                        next.push((key, guards, bound));
                        continue;
                    };
                    if anyone && world.procs[*set].symbolic {
                        let mut bound = bound;
                        guards.push(self.within(*set, key[*at]));
                        bound.insert(name.clone(), Val::Int { signed: false, t: key[*at] });
                        next.push((key, guards, bound));
                        continue;
                    }
                    for (exists, index) in members {
                        if self.terms.as_bool(*exists) == Some(false) {
                            continue;
                        }
                        let here = self.terms.eq(key[*at], *index);
                        if self.terms.as_bool(here) == Some(false) {
                            continue;
                        }
                        let (mut key, mut guards, mut bound) = (key.clone(), guards.clone(), bound.clone());
                        guards.extend([here, *exists]);
                        key[*at] = *index;
                        bound.insert(name.clone(), Val::Int { signed: false, t: *index });
                        next.push((key, guards, bound));
                    }
                }
                placed = next;
            }
            for (key, mut guards, mut bound) in placed {
                let there = self.terms.get(map, &key);
                let present = if let Some(zero) = zero {
                    let none = self.terms.eq(there, zero);
                    self.terms.not(none)
                } else {
                    there
                };
                if self.terms.as_bool(present) == Some(false) {
                    continue;
                }
                guards.push(present);
                let mut offset = HEADER;
                let mut values = Vec::with_capacity(f.fields.len());
                for ((_, ty), &n) in f.fields.iter().zip(&field_lens) {
                    let (v, canon) = self.canonical_val(&key[offset..offset + n], ty, line)?;
                    offset += n;
                    guards.push(canon);
                    values.push(v);
                }
                if self.terms.and(&guards) == self.terms.bool(false) {
                    continue;
                }
                let message = self.message(f, values);
                let fits = self.fits(&pattern, &message, &mut bound, line)?;
                guards.push(fits);
                let guard = self.terms.and(&guards);
                if matches!(self.reading, Reading::Assume(_)) && self.terms.as_bool(guard) == Some(false) {
                    continue;
                }
                let (sites, scopes, seeking) = (self.sites.len(), self.scopes.len(), self.seeking);
                self.scopes.push(bound);
                self.depth = before;
                let mut v = self.through(all, false, |s| s.under(guard, true, |s| s.block(&block, None)));
                if anyone && v.is_err() {
                    self.sites.truncate(sites);
                    self.scopes.truncate(scopes + 1);
                    self.seeking = seeking;
                    v = Ok(Val::Bool(self.terms.fresh("what it says", BOOL)));
                }
                deepest = deepest.max(self.depth);
                self.scopes.pop();
                let v = v?;
                let v = self.truth(v, line)?;
                if self.probing && !around {
                    continue;
                }
                out.push(if all { self.terms.implies(guard, v) } else { self.terms.and(&[guard, v]) });
            }
        }
        self.probing = around;
        self.seeking -= usize::from(!generic);
        self.depth = deepest + symbolic;
        if self.depth > 2 && !matches!(self.reading, Reading::Assume(_)) {
            return refuse(line, "a claim that relates more than two processes of sets with a symbolic size");
        }
        Ok(())
    }

    /// What is true of the network where the process in `slot` waits at a `receive` that nothing ends:
    /// each message to it that waits is one that it defers. The messages are read at `known`.
    pub fn unanswered(&mut self, slot: usize, defers: &[Tokens], timeout: bool, line: u32, known: &Keys) -> Result<Vec<T>> {
        if timeout {
            return Ok(vec![self.terms.bool(false)]);
        }
        let world = self.world;
        let (set, me) = (self.state.slots[slot].set, self.state.slots[slot].index);
        let zero = self.terms.bv(64, 0);
        let mut patterns = Vec::new();
        for defer in defers {
            patterns.push(known_message_pattern(defer, line)?);
        }
        let mut out = Vec::new();
        for (family, f) in world.mail.families.iter().enumerate().filter(|(_, f)| f.to == set) {
            let mut keys = known.get(&group(family)).cloned().unwrap_or_default();
            let mine: Vec<T> = sorts(world, f).into_iter().map(|s| self.terms.fresh("any message", Sort::Scalar(s))).collect();
            let kept = keys.len();
            keys.push(mine);
            for (n, key) in keys.iter().enumerate() {
                let mut parts = key[HEADER..].iter().copied();
                let mut values = Vec::new();
                for (_, ty) in &f.fields {
                    values.push(self.unflatten(ty, &mut parts, line)?);
                }
                let message = self.message(f, values);
                let mut deferred = Vec::new();
                for pattern in &patterns {
                    deferred.push(self.fits(pattern, &message, &mut Vals::new(), line)?);
                }
                let deferred = self.terms.or(&deferred);
                if n < kept {
                    let count = self.terms.get(world.mail.map(&self.state, Seen::Waiting, family), key);
                    let (none, here) = (self.terms.eq(count, zero), self.terms.eq(key[0], me));
                    let elsewhere = self.terms.not(here);
                    out.push(self.terms.or(&[elsewhere, none, deferred]));
                } else if self.terms.as_bool(deferred) == Some(false) {
                    let total = world.mail.tracked.iter().position(|t| (t.family, t.seen, t.keep.as_slice()) == (family, Seen::Waiting, &[0]));
                    if let Some(total) = total {
                        let all = world.mail.read(world, self.terms, &self.state, total, &[me]);
                        out.push(self.terms.eq(all, zero));
                    }
                }
            }
        }
        Ok(out)
    }

    /// Whether no message of `family` can match any pattern in `defers`.
    pub fn never_deferred(&mut self, family: usize, defers: &[Tokens], line: u32) -> bool {
        if defers.is_empty() {
            return true;
        }
        let world = self.world;
        let f = &world.mail.families[family];
        let key: Vec<T> = sorts(world, f).into_iter().map(|s| self.terms.fresh("any message", Sort::Scalar(s))).collect();
        let mut parts = key[HEADER..].iter().copied();
        let mut values = Vec::new();
        for (_, ty) in &f.fields {
            let Ok(v) = self.unflatten(ty, &mut parts, line) else { return false };
            values.push(v);
        }
        let message = self.message(f, values);
        let mut deferred = Vec::new();
        for defer in defers {
            let Ok(pattern) = known_message_pattern(defer, line) else { return false };
            let Ok(fits) = self.fits(&pattern, &message, &mut Vals::new(), line) else { return false };
            deferred.push(fits);
        }
        let deferred = self.terms.or(&deferred);
        self.terms.as_bool(deferred) == Some(false)
    }

    fn message(&mut self, f: &Family, values: Vec<Val>) -> Val {
        let name = f.path.split("::").next().unwrap_or_default();
        match f.variant {
            Some(k) => {
                let mut cases = vec![Val::Never; self.world.enums[name].len()];
                cases[k] = Val::Tuple(values);
                Val::Enum { name: name.to_owned(), tag: self.terms.bv(8, k as u64), cases }
            }
            None if self.world.structs.contains_key(name) => {
                Val::Struct(name.to_owned(), f.fields.iter().map(|(n, _)| n.clone()).zip(values).collect())
            }
            None => values.into_iter().next().unwrap_or(Val::Unit),
        }
    }
}

/// Whether an address is `NAME[..]`, and nothing follows the brackets.
fn member(tokens: &[Token]) -> bool {
    let mut depth = 0;
    let closed = tokens.iter().position(|t| {
        depth += i32::from(t.is("[")) - i32::from(t.is("]"));
        depth == 0 && t.is("]")
    });
    tokens.len() > 3 && tokens[1].is("[") && closed == Some(tokens.len() - 1)
}

/// Whether the code of `proc` may send a message of this kind to the set `to`.
fn sends(program: &Program, proc: usize, to: usize, path: Option<&str>) -> bool {
    let mut found = false;
    crate::ast::walk(&program.procs[proc].body, &mut |s| {
        found |= may_send(program, s, to, path);
    });
    found
}

fn may_send(program: &Program, s: &crate::ast::Stmt, to: usize, path: Option<&str>) -> bool {
    let crate::ast::StmtKind::Send { target, message, .. } = &s.kind else { return false };
    let named = target.first().and_then(|t| program.procs.iter().position(|p| p.name == t.text && if p.index.is_some() { member(target) } else { target.len() == 1 }));
    let enumerated = message.len() > 2 && message[1].is("::");
    let this = path.is_none_or(|path| !enumerated || format!("{}::{}", message[0].text, message[2].text) == path);
    this && named.is_none_or(|n| n == to)
}

fn set_of(world: &World, end: &End, line: u32) -> Result<usize> {
    world.procs.iter().position(|p| p.name == end.name).map_or_else(|| refuse(line, format!("the process set `{}`", end.name)), Ok)
}

pub(super) fn known_asked(tokens: &[Token], line: u32) -> std::rc::Rc<Option<Asked>> {
    thread_local! {
        static ASKED: std::cell::RefCell<Parsed<Option<Asked>>> = std::cell::RefCell::new(Parsed::new());
    }
    ASKED.with(|all| all.borrow_mut().get(tokens, line, |t, l| Ok(Asked::read(t, l))).unwrap_or_else(|_| std::rc::Rc::new(None)))
}

pub fn message_pattern(tokens: &[Token], line: u32) -> Result<Pattern> {
    Parser::new(tokens, line).message_pattern()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_val_matches_canonical_and_unflatten_across_types() {
        let mut world = World::default();
        world.structs.insert("Pair".into(), vec![("a".into(), Ty::Bool), ("b".into(), Ty::Int(16, false))]);
        world.enums.insert(
            "Kind".into(),
            vec![
                ("Empty".into(), Vec::new()),
                ("Val".into(), vec![("0".into(), Ty::Int(8, false))]),
            ],
        );
        let mut terms = Terms::default();
        let types = [
            Ty::Unit,
            Ty::Bool,
            Ty::Int(32, false),
            Ty::Pid,
            Ty::Tuple(vec![Ty::Bool, Ty::Int(8, true)]),
            Ty::Struct("Pair".into()),
            Ty::Option(Box::new(Ty::Int(8, false))),
            Ty::Struct("Kind".into()),
        ];
        for ty in &types {
            let expected_len = scalars(&world, ty).unwrap().len();
            assert_eq!(scalar_len(&world, ty), Some(expected_len));
            let key: Vec<T> = scalars(&world, ty).unwrap().into_iter().map(|s| terms.fresh("k", Sort::Scalar(s))).collect();
            let mut eval = Eval::new(&world, &mut terms, State::default());
            let expected_canon = {
                let v = eval.unflatten(ty, &mut key.iter().copied(), 1).unwrap_or_else(|e| panic!("{}", e.what));
                let mut again = Vec::new();
                eval.flatten(&v, ty, &mut again, 1).unwrap_or_else(|e| panic!("{}", e.what));
                let mut parts = vec![eval.terms.same(&key, &again)];
                eval.tags(&v, &mut parts);
                eval.terms.and(&parts)
            };
            let fast_canon = eval.canonical(&key, ty, 1).unwrap_or_else(|e| panic!("{}", e.what));
            let (_, val_canon) = eval.canonical_val(&key, ty, 1).unwrap_or_else(|e| panic!("{}", e.what));
            assert_eq!(fast_canon, expected_canon, "{ty:?}");
            assert_eq!(val_canon, expected_canon, "{ty:?}");
        }
        assert!(is_always_canonical(&world, &Ty::Struct("Pair".into())));
        assert!(!is_always_canonical(&world, &Ty::Option(Box::new(Ty::Int(8, false)))));
        assert!(!is_always_canonical(&world, &Ty::Struct("Kind".into())));
    }
}
