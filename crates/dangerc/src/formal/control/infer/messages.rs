//! What may hold of the messages of a program: guesses about each kind, and what they imply.

use std::collections::{BTreeSet, HashMap};

use super::super::facts::{Arith, Atom, End, Fact, Order, Said, Shape, Who, Word, ORDERS};
use super::super::mail::{words, Seen, HEADER};
use super::super::steps::{System, Transition};
use super::super::term::{Known, Scalar, Terms, Value, T};
use super::plain::{Guesses, Words};
use super::ENTRIES;

/// The numbers that may lie between two parts of a message.
const STEPS: usize = 4;

/// What a word means, where the program gives it no type that says so.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Unit {
    Messages,
    Index,
    Any,
}

pub fn unit(system: &System<'_>, w: &Word) -> Unit {
    match w {
        Word::Copies => Unit::Messages,
        Word::Part(_) => Unit::Index,
        Word::Global(n) | Word::Local(_, n) if n.trim_start_matches('_').starts_with("waiting(") => Unit::Messages,
        Word::Local(_, n) if system.indexes.contains(n) => Unit::Index,
        _ => Unit::Any,
    }
}

/// Counts of messages are worth relating to what the program counts, and to nothing else.
pub fn comparable(system: &System<'_>, a: &Word, b: &Word) -> bool {
    !matches!((unit(system, a), unit(system, b)), (Unit::Messages, Unit::Messages | Unit::Index) | (Unit::Index, Unit::Messages))
}

/// Two parts of a message that a number the program adds lies between.
fn apart(terms: &Terms, parts: &Words) -> Vec<Atom> {
    let steps: BTreeSet<u64> = [0, 1].into_iter().chain(terms.added().into_iter().take(STEPS)).collect();
    let mut out = Vec::new();
    for (k, (a, x)) in parts.iter().enumerate() {
        for (b, y) in &parts[k + 1..] {
            let (Shape::Int(v, false), Shape::Int(w, false)) = (x, y) else { continue };
            let width = *v.max(w);
            let wide = |w: &Word| Box::new(Word::Wide(Box::new(w.clone()), width));
            for n in steps.iter().filter(|n| (**n > 0 || v != w) && (width == 64 || **n < 1 << width)) {
                out.extend([(a, b), (b, a)].map(|(a, b)| {
                    let end = Word::Op(Arith::Plus, wide(b), Box::new(Word::Number(*n)));
                    Atom::Compare(Order::Eq, *wide(a), end)
                }));
            }
        }
    }
    out
}

/// That a part of a message is a number which the program sends there, or no greater.
fn literal(system: &System<'_>, terms: &Terms, family: usize, parts: &Words) -> Vec<Atom> {
    let maps: Vec<T> = system.transitions.iter().map(|t| system.world.mail.map(&t.next, Seen::Waiting, family)).collect();
    let written = terms.written(&maps);
    let mut out = Vec::new();
    for (part, _) in parts {
        let Word::Part(k) = part else { continue };
        let sent: BTreeSet<u64> = written.iter().filter_map(|key| terms.as_bv(*key.get(*k)?)).filter(|n| *k >= HEADER && *n > 1).collect();
        for n in sent.into_iter().take(STEPS) {
            out.extend([Order::Eq, Order::Le].map(|op| Atom::Compare(op, part.clone(), Word::Number(n))));
        }
    }
    out
}

/// Guesses about the messages of each kind: their parts, how many copies wait, and how both relate
/// to the processes at either end.
pub fn guesses(all: &mut Guesses<'_>, terms: &Terms, whos: &[(Who, usize)], (globals, everywhere): (&Words, &[Atom])) {
    let system = all.system;
    let crowd = |set: usize| system.state.slots.iter().filter(|s| s.set == set).count() > 1;
    for (family, f) in system.world.mail.families.iter().enumerate().filter(|(_, f)| !f.senders.is_empty()) {
        let shapes: Vec<Shape> = words(&system.world, f)
            .into_iter()
            .map(|(s, signed)| match s {
                Scalar::Bool => Shape::Bool,
                Scalar::Bv(w) => Shape::Int(w, signed),
                Scalar::Int => Shape::Int(64, true),
            })
            .collect();
        let telling = |k: usize| match k {
            0 => crowd(f.to),
            1 => f.senders.len() > 1,
            2 => f.senders.iter().any(|s| crowd(*s)),
            _ => true,
        };
        let parts: Words = shapes.iter().enumerate().filter(|(k, _)| telling(*k)).map(|(k, s)| (Word::Part(k), *s)).collect();
        let flagged = shapes.iter().enumerate().skip(HEADER).filter(|(_, s)| **s == Shape::Bool);
        let flags: Vec<Option<(usize, bool)>> = [None].into_iter().chain(flagged.flat_map(|(k, _)| [Some((k, true)), Some((k, false))])).collect();
        let apart = apart(terms, &parts);
        let literal = literal(system, terms, family, &parts);
        for seen in [Seen::Sent, Seen::Waiting] {
            let mut about = all.atoms(&parts, globals);
            about.extend(apart.iter().chain(&literal).cloned());
            if seen == Seen::Waiting {
                about.push(Atom::Is(Word::Taken, false));
                about.push(Atom::Compare(Order::Le, Word::Copies, Word::Number(1)));
            }
            for flag in &flags {
                let said = |end| Some(Said { family, seen, flag: *flag, end });
                let mut say = |end, who: &[Who], any: Vec<Atom>| all.add(Fact { said: said(end), ..Fact::new(who.to_vec(), Vec::new(), any) });
                say(End::Sender, &[], Vec::new());
                for atom in about.iter().chain(everywhere) {
                    say(End::Sender, &[], vec![atom.clone()]);
                }
            }
            for (who, slot) in whos {
                let set = system.state.slots[*slot].set;
                let mine = all.locals(*slot);
                let mut own = all.atoms(&mine, &Vec::new());
                own.extend(all.written_locals(terms, *slot, &mine));
                for (part, shape) in &parts {
                    for (local, _) in mine.iter().filter(|(l, other)| other == shape && comparable(system, part, l)) {
                        let ops = if *shape == Shape::Bool { &ORDERS[..0] } else { &ORDERS[..] };
                        own.extend(ops.iter().map(|op| Atom::Compare(*op, part.clone(), local.clone())));
                    }
                }
                let places = all.places(*slot);
                for (end, _) in [(End::Sender, f.senders.contains(&set)), (End::Receiver, f.to == set)].iter().filter(|(_, is)| *is) {
                    for flag in &flags {
                        let mut say = |any: Vec<Atom>| {
                            let said = Some(Said { family, seen, flag: *flag, end: *end });
                            all.add(Fact { said, ..Fact::new(vec![*who], Vec::new(), any) });
                        };
                        own.iter().for_each(|atom| say(vec![atom.clone()]));
                        places.iter().for_each(|at| say(vec![Atom::Here(0, *at, false)]));
                    }
                }
            }
        }
    }
}

/// Whether a fact is one that a reader of the program takes for granted.
pub fn obvious(system: &System<'_>, terms: &Terms, f: &Fact) -> bool {
    let place = f.any.iter().find_map(|a| if let Atom::Here(_, at, false) = a { Some(*at) } else { None });
    let rest: Vec<&Atom> = f.any.iter().filter(|a| !matches!(a, Atom::Here(..))).collect();
    if f.said.is_some() {
        let known = |w: &Word| matches!(w, Word::Part(_) | Word::Wide(..) | Word::Op(..) | Word::Number(_) | Word::Param(_));
        return match rest.as_slice() {
            [] | [Atom::Is(..)] => true,
            [Atom::Compare(Order::Le, Word::Copies, _) | Atom::Compare(Order::Le, Word::Part(_), Word::Number(_))] => true,
            [Atom::Compare(Order::Eq | Order::Ne, a, b)] => f.who.is_empty() && known(a) && known(b),
            _ => false,
        };
    }
    if matches!(rest.as_slice(), [Atom::Is(Word::Local(_, n), false)] if super::super::mail::orders(n)) {
        return true;
    }
    let is_mono = |w: &Word| matches!(w, Word::Local(_, n) if n.starts_with("__mono_"));
    if match rest.as_slice() {
        [Atom::Is(w, _)] if is_mono(w) => true,
        [Atom::Compare(Order::Eq | Order::Ne, w, Word::Number(_))] if is_mono(w) => true,
        [Atom::Compare(_, a @ Word::Local(..), b @ Word::Local(..))] if is_mono(a) || is_mono(b) => true,
        _ => false,
    } {
        return true;
    }
    let ([who], Some(at)) = (f.who.as_slice(), place) else { return false };
    let set = match who {
        Who::Slot(k) => system.state.slots[*k].set,
        Who::Any(set) => *set,
    };
    let begins = system.init.slots.iter().any(|s| s.set == set && terms.as_bv(s.pc) == Some(at));
    let posted = |n: &str| ["__sent(", "__received(", "__waiting("].iter().any(|w| n.starts_with(w));
    let counted = |n: &str| ["sent(", "received(", "waiting("].iter().any(|w| n.starts_with(w));
    match rest.as_slice() {
        [] | [Atom::Is(Word::Local(..), _)] => true,
        [Atom::Compare(_, Word::Local(..), Word::Number(1) | Word::Param(_) | Word::Op(..)) | Atom::Compare(Order::Le, Word::Local(..), Word::Number(_))] => true,
        [Atom::Is(Word::Global(n), false)] => begins && counted(n),
        [Atom::Compare(Order::Eq, Word::Global(n), Word::Number(0))] => begins && counted(n),
        [Atom::Compare(_, Word::Local(_, n), Word::Number(0))] => begins || !posted(n) || matches!(rest[0], Atom::Compare(Order::Eq, ..)),
        [Atom::Compare(Order::Eq | Order::Ne, Word::Local(_, n), Word::Number(_))] => !posted(n),
        _ => false,
    }
}

fn roles(w: &Word, out: &mut [bool]) {
    match w {
        Word::Local(role, _) => out[*role] = true,
        Word::At(_, w) | Word::Wide(w, _) => roles(w, out),
        Word::Op(_, a, b) => {
            roles(a, out);
            roles(b, out);
        }
        _ => {}
    }
}

fn of_message(w: &Word) -> bool {
    match w {
        Word::Part(_) | Word::Copies | Word::Taken => true,
        Word::At(_, w) | Word::Wide(w, _) => of_message(w),
        Word::Op(_, a, b) => of_message(a) || of_message(b),
        _ => false,
    }
}

/// Facts that each imply `f` with one atom fewer, a stronger one, or less said of the message.
fn stronger(f: &Fact) -> Vec<Fact> {
    let mut out = Vec::new();
    let with = |any: Vec<Atom>| Fact { said: f.said.clone(), ..Fact::new(f.who.clone(), f.cells.clone(), any) };
    let (mut read, mut speaks) = (vec![false; f.who.len()], false);
    for (k, atom) in f.any.iter().enumerate() {
        out.push(with(f.any.iter().enumerate().filter(|(n, _)| *n != k).map(|(_, a)| a.clone()).collect()));
        match atom {
            Atom::Here(role, ..) => read[*role] = true,
            Atom::Cover(_) => {}
            Atom::Is(w, _) => {
                roles(w, &mut read);
                speaks |= of_message(w);
            }
            Atom::Compare(op, a, b) => {
                [a, b].into_iter().for_each(|w| roles(w, &mut read));
                speaks |= of_message(a) || of_message(b);
                let above: &[Order] = match op {
                    Order::Le => &[Order::Eq, Order::Lt],
                    Order::Ge => &[Order::Eq, Order::Gt],
                    Order::Ne => &[Order::Lt, Order::Gt],
                    _ => &[],
                };
                for op in above {
                    let mut any = f.any.clone();
                    any[k] = Atom::Compare(*op, a.clone(), b.clone());
                    out.push(with(any));
                }
            }
            Atom::Total(_) => {}
        }
    }
    if let Some(said) = &f.said {
        if said.flag.is_some() {
            out.push(Fact { said: Some(Said { flag: None, ..said.clone() }), ..f.clone() });
        }
        if said.seen == Seen::Waiting {
            out.push(Fact { said: Some(Said { seen: Seen::Sent, ..said.clone() }), ..f.clone() });
        }
        if !speaks {
            out.push(Fact { said: None, ..f.clone() });
        }
        if f.who.len() == 1 && !read[0] {
            out.push(Fact { who: Vec::new(), said: Some(Said { end: End::Sender, ..said.clone() }), ..f.clone() });
        }
    }
    out
}

/// For each guess, those that imply it. While one of them stands, nothing needs to prove it.
pub fn covers(pool: &[Fact]) -> Vec<Vec<usize>> {
    let at: HashMap<&Fact, usize> = pool.iter().enumerate().map(|(k, f)| (f, k)).collect();
    let above = |(k, f): (usize, &Fact)| {
        let twin = Some(at[f]).filter(|other| *other != k);
        twin.into_iter().chain(stronger(f).iter().filter_map(|s| at.get(s).copied())).collect()
    };
    pool.iter().enumerate().map(above).collect()
}

/// The messages that `step` could receive in `state`, each as the values of the
/// variables that stand for it, and the timeout if it has one.
pub fn arrivals(step: &Transition, system: &System<'_>, state: &impl Known, terms: &Terms) -> Vec<Vec<(T, u64)>> {
    let Some(arrival) = &step.arrival else { return Vec::new() };
    let mut out = Vec::new();
    let known = |t: T| terms.as_bv(t).or_else(|| state.word(t));
    let took = terms.as_bool(arrival.took).is_none();
    if !system.world.mail.liveness {
        for choice in &arrival.choices {
            let map = system.world.mail.map(&system.state, Seen::Waiting, choice.family);
            let Some(Value::Table(rows, _)) = state.get(map) else { continue };
            for row in rows.keys().filter(|row| known(arrival.to) == Some(row[0])).take(ENTRIES) {
                let mut set: Vec<(T, u64)> = choice.words.iter().map(|(k, t)| (*t, row[*k])).collect();
                set.extend(choice.tag);
                if took {
                    set.push((arrival.took, 1));
                }
                out.push(set);
            }
        }
        if took {
            out.push(vec![(arrival.took, 0)]);
        }
        return out;
    }
    let set = system.state.slots[step.slot].set;
    let no_defers = system.locations[set]
        .get(step.from)
        .and_then(|l| l.receive())
        .is_some_and(|(defers, _)| defers.is_empty());
    let Some(to) = known(arrival.to) else { return Vec::new() };
    let blocked = |family: usize, ch: &[u64]| -> bool {
        if !no_defers || system.world.mail.behind.is_empty() {
            return false;
        }
        for (k, b) in system.world.mail.behind.iter().enumerate().filter(|(_, b)| b.earlier == family) {
            let line_map = match system.state.globals.get(&system.world.mail.line(&system.world, k)) {
                Some(super::super::eval::Val::Map(m)) => *m,
                _ => continue,
            };
            let may = match state.get(line_map) {
                Some(Value::Table(rows, default)) => rows.get(ch).copied().unwrap_or(default) != 0,
                _ => true,
            };
            if may {
                continue;
            }
            let Some(trk) = system.world.mail.tracked.iter().position(|t| (t.family, t.seen, t.keep.as_slice()) == (b.later, Seen::Waiting, &[0, 1, 2])) else {
                continue;
            };
            let cnt_map = match system.state.globals.get(&system.world.mail.name(&system.world, trk)) {
                Some(super::super::eval::Val::Map(m)) => *m,
                _ => continue,
            };
            if let Some(Value::Table(rows, default)) = state.get(cnt_map) {
                if rows.get(ch).copied().unwrap_or(default) > 0 {
                    return true;
                }
            }
        }
        false
    };
    for choice in &arrival.choices {
        let map = system.world.mail.map(&system.state, Seen::Waiting, choice.family);
        let Some(Value::Table(rows, default)) = state.get(map) else { continue };
        let mut taken = 0usize;
        for (row, &count) in rows.iter() {
            if taken >= ENTRIES {
                break;
            }
            if count == 0 || row.first().copied() != Some(to) {
                continue;
            }
            if row.len() >= HEADER && blocked(choice.family, &row[..HEADER]) {
                continue;
            }
            let mut set: Vec<(T, u64)> = choice.words.iter().map(|(k, t)| (*t, row[*k])).collect();
            set.extend(choice.tag);
            if took {
                set.push((arrival.took, 1));
            }
            out.push(set);
            taken += 1;
        }
        let _ = default;
    }
    if took {
        out.push(vec![(arrival.took, 0)]);
    }
    out
}
