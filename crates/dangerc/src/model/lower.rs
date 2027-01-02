//! Process-body lowering into basic blocks, lock guards, and liveness-tracked step functions.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use crate::ast::*;
use crate::diag::{Error, Result};
use crate::gen;
use super::checked::checked_or_raw;
use crate::lexer::{line_mark, render, Token};
use crate::positions::Points;
use crate::rename::{arm_parts, binders};
use crate::sema::{free_identifiers, Hoisted, ProcInfo, Symbols};

pub(super) const DONE: &str = "u32::MAX";

enum Term {
    Open,
    Goto(usize),
    Branch(String, usize, usize),
    Done,
}

struct Block {
    line: u32,
    prologue: String,
    describe: String,
    boundary: bool,
    head: String,
    /// Whether the step from here takes a lock.
    locks: bool,
    label: Option<String>,
    /// Whether only a broken program of an audit runs it.
    broken: bool,
    /// Original statement identity before `audit::breaks` injects broken clones.
    origin: Option<u32>,
    retry: Option<Retry>,
    guards: Vec<Guard>,
    code: Vec<String>,
    term: Term,
    /// The branch of an `if` that the scenario's held params decide (src/formal/dormant.rs, `decide`).
    decided: Option<bool>,
}

/// A lock held while a block runs: the guard's name, the lock, and which element of an array.
#[derive(Clone)]
struct Guard {
    name: String,
    lock: String,
    index: Option<String>,
    hold: Hold,
}

/// How a region treats its lock. Only an audit's broken programs do anything but own it.
#[derive(Clone, PartialEq)]
enum Hold {
    Owned,
    /// The region works on the lock's value without owning it.
    Ignored,
    /// The region works on a copy that it read a step earlier: the locals holding the copy and
    /// what it was.
    Torn(String, String),
    /// The region never releases the lock.
    Forever,
}

/// For an audit, the outermost loop around a block that only tries again, and the locals it sets.
#[derive(Clone)]
struct Retry {
    number: usize,
    sets: BTreeSet<String>,
}

/// A loop being lowered: where `break` and `continue` go, and how many locks were held outside it.
struct Loop {
    exit: usize,
    again: usize,
    locks_outside: usize,
    matches_outside: usize,
}

struct Lowerer<'a> {
    symbols: &'a Symbols,
    proc: &'a Proc,
    hoisted: &'a [Hoisted],
    prologues: Vec<String>,
    blocks: Vec<Block>,
    guards: Vec<Guard>,
    loops: Vec<Loop>,
    /// The code that forgets the value of each `match` being lowered, innermost last.
    matches: Vec<String>,
    /// How many broken statements of an audit surround the one being lowered.
    broken: usize,
    /// Whether the program tells an audit what its processes read.
    audit: bool,
    retry: Option<Retry>,
    /// Whether a claim reads the messages ever sent, and those ever received.
    remembers: (bool, bool),
    /// The locals to forget when the block that declares them ends.
    forgettable: BTreeSet<String>,
    /// Names referenced in any claim, constraint, or cover (never eliminated or zeroed).
    claimed: &'a BTreeSet<String>,
    /// The params that decide the scenario, at the model's values (src/formal/dormant.rs, `held_values`).
    held: &'a BTreeMap<String, i128>,
}


#[allow(clippy::too_many_arguments)]
pub(super) fn process(
    audit: bool,
    proc: &Proc,
    info: &ProcInfo,
    symbols: &Symbols,
    remembers: (bool, bool),
    points: &Points,
    claimed: &BTreeSet<String>,
    held: &BTreeMap<String, i128>,
) -> Result<(String, Vec<String>, BTreeSet<String>)> {
    let forgettable = crate::scopes::forgettable(&proc.body, claimed);
    let mut lowerer = Lowerer {
        forgettable,
        claimed,
        symbols,
        proc,
        hoisted: &info.hoisted,
        prologues: Vec::new(),
        blocks: Vec::new(),
        guards: Vec::new(),
        loops: Vec::new(),
        matches: Vec::new(),
        broken: 0,
        audit,
        retry: None,
        remembers,
        held,
    };
    let entry = lowerer.new_block(proc.line, "start".into(), true);
    let end = lowerer.lower(&proc.body, entry)?;
    lowerer.blocks[end].term = Term::Done;

    // Conservative backward liveness across the lowered CFG.
    // Locals not live at any boundary (and not pinned by claims/index/audit) are omitted from
    // `__{n}Locals` and emitted as plain `let mut` locals inside `step_{n}`.
    // Locals live at only a subset of boundaries are reset to their default value when a step
    // exits at any other boundary (or `__DONE`), preventing dead values from multiplying states.
    let live_at = if audit {
        Vec::new()
    } else {
        boundary_liveness(&lowerer.blocks, &info.hoisted)
    };
    let proc_index = proc.index.as_ref().map(|(v, _, _)| v.as_str());
    let is_pinned = |h: &Hoisted| audit || proc_index == Some(h.name.as_str()) || claimed.contains(&h.name);
    let mut eliminated = BTreeSet::new();
    let mut live_pcs: Vec<Option<Vec<usize>>> = Vec::with_capacity(info.hoisted.len());
    for (idx, h) in info.hoisted.iter().enumerate() {
        if is_pinned(h) {
            live_pcs.push(None);
        } else if live_at[idx].is_empty() {
            eliminated.insert(h.name.clone());
            live_pcs.push(Some(Vec::new()));
        } else {
            live_pcs.push(Some(live_at[idx].clone()));
        }
    }
    let kept: Vec<&Hoisted> = info.hoisted.iter().filter(|h| !eliminated.contains(&h.name)).collect();

    let n = &proc.name;
    let mut out = String::new();
    let has_mail = !symbols.message_types.is_empty();
    let has_locks = !symbols.mutexes.is_empty();
    let has_pending = has_mail || has_locks;
    let plain = kept.iter().all(|h| blank(&h.ty) == "Default::default()");
    let derived = if plain { ", Default" } else { "" };
    writeln!(out, "#[derive(Clone, PartialEq, Eq, Hash, Debug{derived})]\npub struct __{n}Locals {{\n    pub pc: u32,").unwrap();
    for (label, &repeated) in &info.linearization_labels {
        let ty = if repeated { "bool" } else { "u8" };
        writeln!(out, "    pub __point_{label}: {ty},").unwrap();
    }
    if has_mail {
        out.push_str("    pub __pending: Vec<danger_rt::Pending<__Message>>,\n");
    } else if has_locks {
        out.push_str("    pub __pending: Vec<danger_rt::Pending<()>>,\n");
    }
    for h in &kept {
        writeln!(out, "    {}pub {}: {},", line_mark(h.line), h.name, saved_type(&h.ty)).unwrap();
    }
    if symbols.weak_orderings() {
        out.push_str("    /// Whether this wait's first failed load is recorded: on hardware the wait spins, and a failed\n    /// load can race with the store that ends it.\n    pub __waited: bool,\n");
    }
    out.push_str("}\n\n");

    if !plain {
        let pending = if has_pending { "__pending: Vec::new(), " } else { "" };
        let waited = if symbols.weak_orderings() { "__waited: false, " } else { "" };
        let markers: String = info
            .linearization_labels
            .iter()
            .map(|(label, &repeated)| if repeated { format!("__point_{label}: false, ") } else { format!("__point_{label}: 0, ") })
            .collect();
        let fields: String = kept
            .iter()
            .map(|h| format!("{}: {}, ", h.name, if saved_type(&h.ty) == h.ty { blank(&h.ty) } else { "Default::default()".into() }))
            .collect();
        writeln!(out, "impl Default for __{n}Locals {{\n    fn default() -> Self {{ Self {{ pc: 0, {pending}{waited}{markers}{fields}}} }}\n}}\n").unwrap();
    }

    writeln!(out, "impl __{n}Locals {{").unwrap();
    if has_pending {
        out.push_str("    pub fn done(&self) -> bool { self.pc == __DONE && self.__pending.is_empty() }\n");
    } else {
        out.push_str("    pub fn done(&self) -> bool { self.pc == __DONE }\n");
    }
    // Whether the call has returned: its code is done, though deferred unlocks and sends may still
    // be pending. Those release a lock or deliver a message after the body's last step, so a
    // completion linearization point is the step that returns, not the one that drains them.
    out.push_str("    pub fn returned(&self) -> bool { self.pc == __DONE }\n");
    writeln!(out, "    pub fn started(&self) -> bool {{ self.pc != {entry} }}").unwrap();
    out.push_str("    pub fn panicked(&self) -> bool { false }\n");

    let mut methods: Vec<(String, Vec<usize>)> = Vec::new();
    for (id, b) in lowerer.blocks.iter().enumerate() {
        if let Some(l) = &b.label {
            let method = format!("at_{l}");
            match methods.iter_mut().find(|(name, _)| *name == method) {
                Some((_, ids)) => ids.push(id),
                None => methods.push((method, vec![id])),
            }
        }
    }
    let stops: Vec<(usize, String)> = lowerer
        .blocks
        .iter()
        .enumerate()
        .filter(|(_, b)| b.boundary && !b.broken)
        .map(|(id, b)| (id, crate::positions::name(&b.describe, b.locks).to_owned()))
        .collect();
    let (ids, stops): (Vec<usize>, Vec<String>) = stops.into_iter().unzip();
    methods.extend(points.methods(&stops).into_iter().map(|(name, at)| {
        let mut matched: Vec<usize> = at.into_iter().map(|k| ids[k]).collect();
        let origins: BTreeSet<u32> = matched.iter().filter_map(|&id| lowerer.blocks[id].origin).collect();
        if !origins.is_empty() {
            matched.extend(
                lowerer
                    .blocks
                    .iter()
                    .enumerate()
                    .filter(|(_, b)| b.boundary && b.broken && b.origin.is_some_and(|o| origins.contains(&o)))
                    .map(|(id, _)| id),
            );
        }
        (name, matched)
    }));
    let after = after_labels(&lowerer.blocks, entry);
    for (label, (ids, end)) in &after {
        let mut pcs: Vec<String> = ids.iter().map(|i| format!("self.pc == {i}")).collect();
        if *end {
            pcs.push("self.pc == __DONE".into());
        }
        let pcs = if pcs.is_empty() { "false".to_owned() } else { pcs.join(" || ") };
        writeln!(out, "    pub fn after_{label}(&self) -> bool {{ {pcs} }}").unwrap();
    }
    methods.extend(after.keys().map(|label| (format!("after_{label}"), Vec::new())));
    for (method, ids) in methods.iter().filter(|(m, _)| !m.starts_with("after_")) {
        let pcs = if ids.is_empty() { "false".to_owned() } else { ids.iter().map(|i| format!("self.pc == {i}")).collect::<Vec<_>>().join(" || ") };
        writeln!(out, "    pub fn {method}(&self) -> bool {{ {pcs} }}").unwrap();
    }
    out.push_str("}\n\n");
    if proc.index.is_none() {
        // A bare label reference to an unindexed proc (`p.at(LABEL)` in an invariant or
        // property) renders the proc's one-element set — `Vec<__{n}Locals>` — because that is
        // what the view binds and what keeps explicit `p[0]` accesses working on the same
        // name. The labels have to be reachable through the set for those references to
        // compile; the set carries them through to its single instance. Indexed procs keep
        // refusing a bare `p.at(...)`: without an index there is no single instance to name.
        let methods: Vec<String> = methods.into_iter().map(|(name, _)| name).chain(["started".into(), "done".into(), "panicked".into()]).collect();
        let signatures: String = methods.iter().map(|m| format!("    fn {m}(&self) -> bool;\n")).collect();
        let bodies: String = methods.iter().map(|m| format!("    fn {m}(&self) -> bool {{ self.first().unwrap().{m}() }}\n")).collect();
        writeln!(out, "pub trait {n}_Labels {{\n{signatures}}}\n\nimpl {n}_Labels for Vec<__{n}Locals> {{\n{bodies}}}\n\n").unwrap();
    }

    if audit {
        let broken: Vec<String> = lowerer.blocks.iter().enumerate().filter(|(_, b)| b.broken).map(|(id, _)| format!("{id} | ")).collect();
        writeln!(out, "fn broken_{n}(pc: u32) -> bool {{ matches!(pc, {}4294967294) }}\n", broken.concat()).unwrap();
        let retry = |answer: &dyn Fn(&Retry) -> String| -> String {
            lowerer.blocks.iter().enumerate().filter_map(|(id, b)| Some(format!("{id} => {}, ", answer(b.retry.as_ref()?)))).collect()
        };
        writeln!(out, "fn retry_{n}(pc: u32) -> u32 {{ match pc {{ {}_ => 0 }} }}\n", retry(&|r| r.number.to_string())).unwrap();
        let sets = |r: &Retry| format!("matches!(name, {})", r.sets.iter().map(|s| format!("\"{s}\"")).chain(["\"\"".into()]).collect::<Vec<_>>().join(" | "));
        writeln!(out, "fn retried_{n}(pc: u32, name: &str) -> bool {{ let _ = name; match pc {{ {}_ => false }} }}\n", retry(&sets)).unwrap();
    }
    writeln!(out, "fn location_{n}(pc: u32) -> &'static str {{\n    match pc {{").unwrap();
    for (id, b) in lowerer.blocks.iter().enumerate() {
        if b.boundary {
            writeln!(out, "        {id} => \"line {}: {}\",", b.line, escape_str(&b.describe)).unwrap();
        }
    }
    out.push_str("        __DONE => \"done\",\n        _ => \"(inside a step)\",\n    }\n}\n\n");

    if has_mail {
        writeln!(
            out,
            "fn step_{n}(__L: &mut __{n}Locals, __g: &mut __Globals, __net: &mut danger_rt::Net<__Message>, __me: usize, __o: &mut danger_rt::Oracle) -> __Status {{"
        )
        .unwrap();
    } else {
        writeln!(
            out,
            "fn step_{n}(__L: &mut __{n}Locals, __g: &mut __Globals, __me: usize, __o: &mut danger_rt::Oracle) -> __Status {{"
        )
        .unwrap();
    }
    if proc.dormant {
        out.push_str("    if !__g.__started[__me] { return __Status::Blocked; }\n");
    }
    writeln!(out, "    let me = Pid::<{}>::new(__me);", gen::message_type(proc)).unwrap();
    match (has_mail, has_locks) {
        (true, true) => out.push_str(
            "    if !__L.__pending.is_empty() {\n        match __L.__pending.remove(0) {\n            danger_rt::Pending::Send(to, message) => __deliver(__net, to, __me, message, __o),\n            danger_rt::Pending::Unlock(lock) => __unlock(__g, lock, __me),\n        }\n        return __Status::Ran;\n    }\n",
        ),
        (true, false) => out.push_str(
            "    if !__L.__pending.is_empty() {\n        if let danger_rt::Pending::Send(to, message) = __L.__pending.remove(0) { __deliver(__net, to, __me, message, __o); }\n        return __Status::Ran;\n    }\n",
        ),
        (false, true) => out.push_str(
            "    if !__L.__pending.is_empty() {\n        if let danger_rt::Pending::Unlock(lock) = __L.__pending.remove(0) { __unlock(__g, lock, __me); }\n        return __Status::Ran;\n    }\n",
        ),
        (false, false) => {}
    }
    out.push_str("    if __L.pc == __DONE { return __Status::Done; }\n    let mut __pc = __L.pc;\n    let mut __step_acquired: u64 = 0;\n");
    for h in &info.hoisted {
        if eliminated.contains(&h.name) {
            writeln!(out, "    {2}let mut {0}: {1} = {3};", h.name, h.ty, line_mark(h.line), empty_value(&h.ty)).unwrap();
        } else {
            let unwrap = if saved_type(&h.ty) == h.ty { "" } else { ".0" };
            let empty = blank(&h.ty);
            let taken = if empty == "Default::default()" { format!("std::mem::take(&mut __L.{})", h.name) } else { format!("std::mem::replace(&mut __L.{}, {empty})", h.name) };
            writeln!(out, "    {2}let mut {0}: {1} = {taken}{unwrap};", h.name, h.ty, line_mark(h.line)).unwrap();
        }
    }
    out.push_str("    let mut __first = true;\n    let __status = 'run: loop {\n        if !__o.tick() { break 'run __Status::Ran; }\n        match __pc {\n");
    for (id, b) in lowerer.blocks.iter().enumerate() {
        writeln!(out, "            {id} => {{").unwrap();
        if b.boundary {
            // Record entry, not departure. The next scheduled step starts at the
            // same label, and deferred sends/unlocks must not count it again.
            if let Some(label) = b.label.as_ref() {
                if let Some(&repeated) = info.linearization_labels.get(label) {
                    if repeated {
                        writeln!(out, "                if !__first {{ __L.__point_{label} = !__L.__point_{label}; }}").unwrap();
                    } else {
                        writeln!(out, "                if !__first {{ __L.__point_{label} = (__L.__point_{label} + 1).min(2); }}").unwrap();
                    }
                }
            }
            out.push_str("                if !__first { break 'run __Status::Ran; }\n                __first = false;\n");
        }
        if !b.prologue.is_empty() {
            writeln!(out, "                {}", b.prologue).unwrap();
        }
        if b.locks && !b.head.is_empty() {
            writeln!(out, "                {}{}", line_mark(b.line), b.head).unwrap();
        }
        out.push_str("                {\n");
        for Guard { name, lock, index, hold } in &b.guards {
            match index {
                _ if matches!(hold, Hold::Torn(..)) => {
                    let Hold::Torn(copy, _) = hold else { unreachable!() };
                    writeln!(out, "                    let {name} = &mut {copy};").unwrap()
                }
                None => writeln!(out, "                    let {name} = &mut __g.{lock};").unwrap(),
                Some(at) => {
                    writeln!(out, "                    let {name} = unsafe {{ &mut *std::ptr::addr_of_mut!(__g.{lock}[{at}]) }};").unwrap();
                }
            }
        }
        if !b.locks && !b.head.is_empty() {
            writeln!(out, "                    {}{}", line_mark(b.line), b.head).unwrap();
        }
        for line in &b.code {
            writeln!(out, "                    {line}").unwrap();
        }
        let term = match &b.term {
            Term::Open => "unreachable!()".to_string(),
            Term::Goto(t) => format!("__pc = {t}; continue 'run;"),
            Term::Branch(cond, t, e) => format!("if {cond} {{ __pc = {t}; }} else {{ __pc = {e}; }} continue 'run;"),
            Term::Done => "__pc = __DONE; break 'run __Status::Ran;".to_string(),
        };
        writeln!(out, "                    {term}\n                }}\n            }}").unwrap();
    }
    out.push_str("            _ => unreachable!(),\n        }\n    };\n    __L.pc = __pc;\n");
    for (idx, h) in info.hoisted.iter().enumerate() {
        if eliminated.contains(&h.name) {
            continue;
        }
        match &live_pcs[idx] {
            None => {
                if saved_type(&h.ty) == h.ty {
                    writeln!(out, "    __L.{0} = {0};", h.name).unwrap();
                } else {
                    writeln!(out, "    __L.{0} = danger_rt::Outcome({0});", h.name).unwrap();
                }
            }
            Some(pcs) => {
                let pat = pcs.iter().map(usize::to_string).collect::<Vec<_>>().join(" | ");
                if saved_type(&h.ty) == h.ty {
                    let empty = blank(&h.ty);
                    writeln!(out, "    __L.{0} = if matches!(__pc, {pat}) {{ {0} }} else {{ {empty} }};", h.name).unwrap();
                } else {
                    writeln!(out, "    __L.{0} = if matches!(__pc, {pat}) {{ danger_rt::Outcome({0}) }} else {{ Default::default() }};", h.name).unwrap();
                }
            }
        }
    }
    out.push_str("    __status\n}\n\n");
    Ok((out.replace("__dg_choose", "__o.choose_range"), stops, eliminated))
}

/// For each hoisted local (indexed into `hoisted`), returns the sorted list of boundary block IDs
/// where that local may be live on entry. Sound and conservative: any identifier occurrence outside
/// the LHS of a top-level unconditional assignment is treated as a read.
fn boundary_liveness(blocks: &[Block], hoisted: &[Hoisted]) -> Vec<Vec<usize>> {
    use std::collections::BTreeMap;
    if hoisted.is_empty() || blocks.is_empty() {
        return vec![Vec::new(); hoisted.len()];
    }
    let name_to_idx: BTreeMap<&str, usize> = hoisted.iter().enumerate().map(|(i, h)| (h.name.as_str(), i)).collect();
    let mut use_sets: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); blocks.len()];
    let mut def_sets: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); blocks.len()];

    let mark_all_used = |use_set: &mut BTreeSet<usize>, def_set: &BTreeSet<usize>| {
        for idx in 0..hoisted.len() {
            if !def_set.contains(&idx) {
                use_set.insert(idx);
            }
        }
    };

    let read = |tokens: &[Token], use_set: &mut BTreeSet<usize>, def_set: &BTreeSet<usize>| {
        let named = tokens.iter().flat_map(Token::names).filter_map(|name| name_to_idx.get(name));
        use_set.extend(named.filter(|idx| !def_set.contains(idx)));
    };

    let add_reads = |text: &str, use_set: &mut BTreeSet<usize>, def_set: &BTreeSet<usize>| {
        if text.trim().is_empty() {
            return;
        }
        let Ok(tokens) = crate::lexer::lex(text) else {
            mark_all_used(use_set, def_set);
            return;
        };
        read(&tokens, use_set, def_set);
    };

    let process_stmts = |text: &str, allow_def: bool, protected: &BTreeSet<String>, use_set: &mut BTreeSet<usize>, def_set: &mut BTreeSet<usize>| {
        if text.trim().is_empty() {
            return;
        }
        let Ok(tokens) = crate::lexer::lex(text) else {
            mark_all_used(use_set, def_set);
            return;
        };
        // Split at top-level `;` so sequential statements in one string are analyzed in order.
        let mut start = 0usize;
        let mut depth = 0i32;
        for i in 0..=tokens.len() {
            let at_end = i == tokens.len();
            let is_semi = !at_end && depth == 0 && tokens[i].is(";");
            if !at_end && !is_semi {
                match tokens[i].text.as_str() {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" => depth -= 1,
                    _ => {}
                }
                continue;
            }
            let st = &tokens[start..i];
            start = i + 1;
            if st.is_empty() {
                continue;
            }
            let is_plain_assign = allow_def
                && st.len() >= 3
                && st[0].is_ident()
                && st[1].is("=")
                && !protected.contains(&st[0].text)
                && !st[2..].iter().any(|t| t.is("break") || t.is("return"));
            if is_plain_assign {
                if let Some(&lhs_idx) = name_to_idx.get(st[0].text.as_str()) {
                    read(&st[2..], use_set, def_set);
                    def_set.insert(lhs_idx);
                    continue;
                }
            }
            read(st, use_set, def_set);
        }
    };

    for (id, b) in blocks.iter().enumerate() {
        let mut protected = BTreeSet::new();
        for g in &b.guards {
            protected.insert(g.name.clone());
        }
        if let Ok(ptoks) = crate::lexer::lex(&b.prologue) {
            for t in ptoks {
                if t.is_ident() {
                    protected.insert(t.text);
                }
            }
        }
        let (use_set, def_set) = (&mut use_sets[id], &mut def_sets[id]);
        add_reads(&b.prologue, use_set, def_set);
        for g in &b.guards {
            if let Some(at) = &g.index {
                add_reads(at, use_set, def_set);
            }
            if let Hold::Torn(copy, before) = &g.hold {
                add_reads(copy, use_set, def_set);
                add_reads(before, use_set, def_set);
            }
        }
        let head_can_break = b.head.contains("break 'run");
        process_stmts(&b.head, !head_can_break, &protected, use_set, def_set);
        for line in &b.code {
            process_stmts(line, true, &protected, use_set, def_set);
        }
        if let Term::Branch(cond, _, _) = &b.term {
            add_reads(cond, use_set, def_set);
        }
    }

    let mut live_in: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); blocks.len()];
    loop {
        let mut changed = false;
        for id in (0..blocks.len()).rev() {
            let mut live_out = BTreeSet::new();
            match &blocks[id].term {
                Term::Goto(t) => live_out.extend(&live_in[*t]),
                Term::Branch(_, t, e) => {
                    live_out.extend(&live_in[*t]);
                    live_out.extend(&live_in[*e]);
                }
                Term::Done | Term::Open => {}
            }
            let mut next_in = use_sets[id].clone();
            for &v in &live_out {
                if !def_sets[id].contains(&v) {
                    next_in.insert(v);
                }
            }
            if next_in != live_in[id] {
                live_in[id] = next_in;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut result = vec![Vec::new(); hoisted.len()];
    for (id, b) in blocks.iter().enumerate() {
        if b.boundary {
            for &idx in &live_in[id] {
                result[idx].push(id);
            }
        }
    }
    result
}

pub(super) fn empty_value(ty: &str) -> String {
    if saved_type(ty) == ty {
        blank(ty)
    } else {
        "Err(Default::default())".into()
    }
}

/// A value of the type before the program gives it one. Rust has no `Default` for a long array.
fn blank(ty: &str) -> String {
    let ty = ty.trim();
    let within = |open: char, close: char| ty.strip_prefix(open).and_then(|rest| rest.strip_suffix(close));
    if let Some((element, _)) = within('[', ']').and_then(|inner| inner.rsplit_once(';')) {
        return format!("std::array::from_fn(|_| {})", blank(element));
    }
    match within('(', ')').filter(|_| ty.contains('[')) {
        Some(inner) => format!("({},)", top_level(inner).into_iter().map(blank).collect::<Vec<_>>().join(", ")),
        None => "Default::default()".into(),
    }
}

/// The parts between the commas outside of any brackets.
fn top_level(list: &str) -> Vec<&str> {
    let (mut depth, mut from, mut parts) = (0, 0, Vec::new());
    for (at, c) in list.char_indices() {
        match c {
            '(' | '[' | '<' | '{' => depth += 1,
            ')' | ']' | '>' | '}' => depth -= 1,
            ',' if depth == 0 => {
                parts.push(&list[from..at]);
                from = at + 1;
            }
            _ => {}
        }
    }
    parts.push(&list[from..]);
    parts.retain(|part| !part.trim().is_empty());
    parts
}

/// How a hoisted local is kept between steps: a `Result` has no default, so it is kept in an
/// `Outcome`.
pub(super) fn saved_type(ty: &str) -> String {
    match ty.strip_prefix("Result").and_then(|rest| rest.trim_start().strip_prefix('<')) {
        Some(rest) => format!("danger_rt::Outcome<{rest}"),
        None => ty.to_string(),
    }
}

pub(super) fn escape_str(text: &str) -> String {
    text.replace('\\', "\\\\").replace('"', "\\\"")
}

fn index_of(place: &Place) -> String {
    place.index.as_ref().map_or("0".to_string(), |i| format!("({}) as usize", checked_or_raw(i)))
}

/// The place as a value: an indexed one is bounds-checked, faulting where an index out of range
/// panicked in a build that unwinds.
fn place_read(place: &Place) -> String {
    match &place.index {
        Some(_) => format!("*::danger_rt::check::ops::at(&__g.{}, ({}))", place.name, index_of(place)),
        None => format!("__g.{}", place.name),
    }
}

/// The place as something a step writes, as [`place_read`].
fn place_write(place: &Place) -> String {
    match &place.index {
        Some(_) => format!("*::danger_rt::check::ops::at_mut(&mut __g.{}, ({}))", place.name, index_of(place)),
        None => format!("__g.{}", place.name),
    }
}

/// The place where either a read or a write goes: an indexed place's index expression, checked.
fn place_model(place: &Place) -> String {
    match &place.index {
        Some(_) => place_read(place),
        None => format!("__g.{}", place.name),
    }
}

impl Lowerer<'_> {
    fn new_block(&mut self, line: u32, describe: String, boundary: bool) -> usize {
        let prologue = self.prologues.join(" ");
        self.blocks.push(Block {
            line,
            prologue,
            describe,
            boundary,
            head: String::new(),
            label: None,
            locks: false,
            broken: self.broken > 0,
            origin: None,
            retry: self.retry.clone(),
            guards: self.guards.clone(),
            code: Vec::new(),
            term: Term::Open,
            decided: None,
        });
        self.blocks.len() - 1
    }

    fn plain(&mut self, line: u32) -> usize {
        self.new_block(line, String::new(), false)
    }

    fn goto(&mut self, from: usize, to: usize) {
        if matches!(self.blocks[from].term, Term::Open) {
            self.blocks[from].term = Term::Goto(to);
        }
    }

    fn boundary(&mut self, cur: usize, s: &Stmt, head: String) -> usize {
        let (describe, origin) = crate::audit::breaks::split_origin(&s.source);
        let b = self.new_block(s.line, describe.to_owned(), true);
        self.blocks[b].head = head;
        self.blocks[b].origin = origin;
        self.goto(cur, b);
        b
    }

    fn tracked(&self) -> bool {
        self.symbols.weak_orderings()
    }

    fn havoc(&self, place: &Place) -> bool {
        self.symbols.havoc.contains(&place.name)
    }

    /// Records an access with the happens-before tracker, and reports a race on a weak access.
    fn access(&self, place: &Place, op: &str, reads: bool, writes: bool, order: Ordering) -> String {
        if !self.tracked() || self.havoc(place) {
            return String::new();
        }
        let source = escape_str(&format!("{op} {}{}", place.name, place.index.as_ref().map_or(String::new(), |i| format!("[{}]", render(i)))));
        format!(
            "if let Some(__other) = __g.__hb.access(__me, loc::{}({}), danger_rt::hb::Access {{ reads: {reads}, writes: {writes}, weak: {}, acquire: {}, release: {} }}) {{ danger_rt::hb::report(format!(\"`{source}` by {{}} races with an access by {{}}, and one of the two is weaker than seqcst\", <__TheModel as danger_rt::Model>::process_name(__me), <__TheModel as danger_rt::Model>::process_name(__other))); }} ",
            place.name,
            index_of(place),
            order != Ordering::SeqCst,
            order.acquires(),
            order.releases()
        )
    }

    /// Notes a value written to a havoc location, which its later loads may return.
    fn written(&self, place: &Place, value: &str) -> String {
        if !self.havoc(place) {
            return String::new();
        }
        match place.index {
            Some(_) => format!("__havoc_init_{0}(__g); __g.{0}__written[{1}].insert({value}); ", place.name, index_of(place)),
            None => format!("__g.{}__written.insert({value}); ", place.name),
        }
    }

    /// The value a plain load returns: the latest write, or on a havoc location any value ever
    /// written there.
    fn loaded(&self, place: &Place) -> String {
        if !self.havoc(place) {
            return place_model(place);
        }
        let set = match place.index {
            Some(_) => format!("{{ __havoc_init_{0}(__g); &__g.{0}__written[{1}] }}", place.name, index_of(place)),
            None => format!("&__g.{}__written", place.name),
        };
        format!("{{ let __values: Vec<_> = ({set}).iter().copied().collect(); __values[__o.choose(__values.len())] }}")
    }

    fn op_expr(&self, op: &Op) -> String {
        match op {
            Op::Load { place, order, .. } => {
                format!("{{ {}{} }}", self.access(place, "load", true, false, *order), self.loaded(place))
            }
            Op::Store { place, order, value, .. } => format!(
                "{{ let __value = {}; {}{}{} = __value; }}",
                checked_or_raw(value),
                self.access(place, "store", false, true, *order),
                self.written(place, "__value"),
                place_write(place)
            ),
            Op::Swap { place, order, value, .. } => format!(
                "{{ let __value = {}; {}{}std::mem::replace(&mut {}, __value) }}",
                checked_or_raw(value),
                self.access(place, "swap", true, true, *order),
                self.written(place, "__value"),
                place_write(place)
            ),
            Op::Fetch { place, order, kind, value, .. } => format!(
                "{{ let __value = {}; {}let __previous = {}; let __next = {}; {}{} = __next; __previous }}",
                checked_or_raw(value),
                self.access(place, "fetch", true, true, *order),
                place_model(place),
                kind.update(),
                self.written(place, "__next"),
                place_write(place)
            ),
            Op::Cas { place, success, failure, weak, old, new, .. } => {
                let spurious = if *weak { "__o.choose(2) == 1 && { __o.spurious = true; true }" } else { "false" };
                format!(
                    "{{ let __old = {}; let __new = {}; let __seen = {}; if __seen == __old && !({spurious}) {{ {}{}{} = __new; Ok(__old) }} else {{ {}Err(__seen) }} }}",
                    checked_or_raw(old),
                    checked_or_raw(new),
                    place_read(place),
                    self.access(place, "cas", true, true, *success),
                    self.written(place, "__new"),
                    place_write(place),
                    self.access(place, "cas", true, false, *failure),
                )
            }
            Op::Fence { .. } => "()".to_string(),
            Op::Choose(range) => format!("__o.choose_range({})", checked_or_raw(range)),
        }
    }

    /// Tells an audit what a process read, for a claim to be held against.
    fn saw(&self, line: u32, what: &str, target: &str, value: &str) -> String {
        if !self.audit || target.starts_with("__danger_") {
            return String::new();
        }
        let site = format!("{line} {what} {target}").bytes().fold(0xcbf2_9ce4_8422_2325_u64, |h, b| (h ^ u64::from(b)).wrapping_mul(0x100_0000_01b3));
        format!(" danger_rt::audit::saw({site}, \"line {line} {}\", {value});", escape_str(what))
    }

    /// Tells an audit where an operation works, whether or not it can go on.
    fn touch(&self, line: u32, op: &Op) -> String {
        let Some(place) = op.place().filter(|p| self.audit && self.broken == 0 && !self.havoc(p)) else { return String::new() };
        let writes = match op {
            Op::Load { .. } => "false".to_string(),
            Op::Cas { old, .. } => format!("{} == ({})", place_model(place), checked_or_raw(old)),
            _ => "true".to_string(),
        };
        let site = crate::audit::breaks::site(&self.proc.name, line, op);
        format!("danger_rt::audit::touch(loc::{}({}), {writes}, {site}); ", place.name, index_of(place))
    }

    fn head_for(&self, line: u32, op: &Op, target: Option<&str>) -> String {
        format!("{}{}", self.touch(line, op), self.head_of(line, op, target))
    }

    fn head_of(&self, line: u32, op: &Op, target: Option<&str>) -> String {
        let read = |target: &str, value: &str| match op.place() {
            Some(place) => self.saw(line, &format!("reads `{}`", place.name), target, value),
            None => String::new(),
        };
        match (op, target) {
            (Op::Load { place, order, until: Some((name, cond)), .. }, target) => {
                let assign = target.map(|t| format!("{t} = __seen;")).unwrap_or_default();
                let access = self.access(place, "load", true, false, *order);
                let first_failure = if access.is_empty() {
                    String::new()
                } else {
                    format!("if !__L.__waited {{ {access}__L.__waited = true; break 'run __Status::Ran; }} ")
                };
                let waited = if access.is_empty() { "" } else { "__L.__waited = false; " };
                format!(
                    "let __seen = {}; if !{{ let {name} = __seen; {} }} {{ {first_failure}break 'run __Status::Blocked; }} {waited}{access}{assign}{}",
                    self.loaded(place),
                    render(cond),
                    read(target.unwrap_or_default(), "&__seen"),
                )
            }
            (_, Some(name)) => format!("{name} = {};{}", self.op_expr(op), read(name, &format!("&{name}"))),
            (_, None) => format!("let _ = {};", self.op_expr(op)),
        }
    }

    fn message_type(&self) -> String {
        gen::message_type(self.proc)
    }

    /// Takes a message into `target`, an `Option<(sender, __Message)>`: `None` is the timeout.
    /// Without a timeout arm the process is disabled until a message is eligible.
    fn receive_head(&self, line: u32, defers: &[Tokens], timeout: bool, target: &str) -> String {
        let deferred: String = defers.iter().map(|d| format!("{} => false, ", render(d))).collect();
        let wanted = format!(
            "|__m: &__Message| -> bool {{ match <{} as __Envelope>::peek(__m).clone() {{ {deferred}_ => true }} }}",
            self.message_type()
        );
        let block = if timeout {
            String::new()
        } else {
            format!("if !__net.has_eligible(__me, {wanted}) {{ break 'run __Status::Blocked; }} ")
        };
        let saw = self.saw(line, "receives", "", "__m");
        let saw = if saw.is_empty() { saw } else { format!(" if let Some((_, __m)) = &{target} {{{saw} }}") };
        let remember = if self.remembers.1 {
            format!(" if let Some((__from, __m)) = &{target} {{ if __remembers_received(__m) {{ __net.note_received(__me, *__from, __m); }} }}")
        } else {
            String::new()
        };
        format!("{block}{target} = __net.receive(__me, {wanted}, {timeout}, __o);{remember}{saw}")
    }

    fn arm_head(&self, arm: &ReceiveArm) -> String {
        let from = arm.from.as_ref().map(|f| gen::from_binding(self.proc, f)).unwrap_or_default();
        let guard = match &arm.guard {
            Some(g) => format!(" if {{ {from} {} }}", checked_or_raw(g)),
            None => String::new(),
        };
        format!("{}{guard}", render(&arm.pattern))
    }

    fn unhandled(&self) -> String {
        format!("__other => {{ ::danger_rt::check::fault(format_args!(\"{} received a message no arm handles: {{:?}}\", __other)); return __Status::Ran; }}", self.proc.name)
    }

    /// Releases a lock, as its own later transition under `--fine`, or when liveness is checked and
    /// this step took the lock: folding the release into the step that took it hides the state
    /// where the lock is held, which can make a weakly fair lasso look unfair
    /// (`proofs/src/Lassos.antt`, `weak_fairness_does_not_carry_over`). An `unfair` process may
    /// stop with any lock held.
    fn unlock(&self, held: &Guard) -> String {
        let index = self.lock_number(&held.lock, held.index.as_deref());
        let taken_here = match index.parse::<usize>() {
            _ if self.proc.unfair => "true".to_string(),
            Ok(0..64) => format!("__step_acquired & (1u64 << {index}) != 0"),
            Ok(_) => "true".to_string(),
            Err(_) => format!("({index} >= 64 || __step_acquired & (1u64 << ({index} % 64)) != 0)"),
        };
        let forget = held.index.as_ref().map(|at| format!(" {at} = 0;")).unwrap_or_default();
        match &held.hold {
            Hold::Owned => {}
            Hold::Ignored | Hold::Forever => return forget,
            Hold::Torn(copy, before) => {
                let at = held.index.as_ref().map(|i| format!("[{i}]")).unwrap_or_default();
                return format!(
                    "if {copy} != {before} {{ __g.{}{at} = {copy}.clone(); }} {copy} = Default::default(); {before} = Default::default();{forget}",
                    held.lock
                );
            }
        }
        // The environment's step is whole: it may stop between steps, never holding a lock.
        if self.proc.environment {
            return format!("__unlock(__g, {index}, __me);{forget}");
        }
        format!(
            "if danger_rt::fine() || (danger_rt::splits_locks() && {taken_here}) {{ __L.__pending.push(danger_rt::Pending::Unlock({index})); }} else {{ __unlock(__g, {index}, __me); }}{forget}"
        )
    }

    fn lock_number(&self, lock: &str, element: Option<&str>) -> String {
        let position = self.symbols.mutexes.keys().position(|m| m == lock).expect("sema checked the lock");
        match element {
            Some(at) => format!("({position} + {} * {at})", self.symbols.mutexes.len()),
            None => position.to_string(),
        }
    }

    /// Unlocks, innermost first, every lock held beyond the first `keep`.
    fn unlock_beyond(&mut self, cur: usize, keep: usize) {
        let held: Vec<Guard> = self.guards[keep..].iter().rev().cloned().collect();
        for lock in held {
            let code = self.unlock(&lock);
            self.blocks[cur].code.push(code);
        }
    }

    /// Resets every operation temporary that `code` reads, except `assigned`, so a dead temporary
    /// does not keep states apart.
    fn reset_temporaries(&self, code: &str, assigned: Option<&str>) -> String {
        let mut resets = String::new();
        let temporary = |name: &str| name.starts_with("__dg_op_") || name.starts_with("__dg_try_");
        for h in self.hoisted.iter().filter(|h| temporary(&h.name) && Some(h.name.as_str()) != assigned) {
            let mentioned = code.match_indices(h.name.as_str()).any(|(at, _)| {
                let after = &code[at + h.name.len()..];
                // A try temporary asked `.is_none()`/`.is_some()` is not read: its value is taken
                // apart in the branch that follows. Both renderings ask: the raw tokens space the
                // dot, the checked emission does not.
                let asks = h.name.starts_with("__dg_try_") && (after.starts_with(" . is_") || after.starts_with(".is_"));
                !asks && !after.starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_')
            });
            if mentioned {
                write!(resets, "{} = {}; ", h.name, empty_value(&h.ty)).unwrap();
            }
        }
        resets
    }

    /// Resets the locals that are declared inside `s`, for where that has ended.
    fn forget(&self, s: &Stmt) -> String {
        let names = crate::scopes::inside(s);
        let mut resets = String::new();
        let own = |h: &&Hoisted| {
            let name = h.name.strip_prefix("__end_").unwrap_or(&h.name);
            self.forgettable.contains(name) && names.contains(name)
        };
        for h in self.hoisted.iter().filter(own) {
            write!(resets, "{} = {}; ", h.name, empty_value(&h.ty)).unwrap();
        }
        resets
    }

    /// Forgets the locals that are declared inside `s` in each of the blocks that follow it.
    fn ends(&mut self, s: &Stmt, blocks: &[usize]) {
        let forget = self.forget(s);
        if !forget.is_empty() {
            blocks.iter().for_each(|&b| self.blocks[b].code.push(forget.clone()));
        }
    }

    /// Whether `s` is a pure local statement that can be deferred into an immediately following
    /// non-blocking atomic operation's boundary block. Returns `Some(true)` if `s` contains a
    /// `choose(..)`, `Some(false)` if it is a pure local binding/assignment without `choose(..)`.
    fn deferrable_local(&self, s: &Stmt) -> Option<bool> {
        if self.audit || s.is_interleaving_point() || s.needs_lowering() {
            return None;
        }
        let proc_index = self.proc.index.as_ref().map(|(v, ..)| v.as_str());
        let ok_name = |name: &str| proc_index != Some(name) && !self.claimed.contains(name);
        let safe_expr = |tokens: &[Token]| !tokens.iter().any(|t| t.is("assert") || t.is("panic"));
        match &s.kind {
            StmtKind::Let { name, aux: false, rhs: Rhs::Op(Op::Choose(range)), .. } if ok_name(name) && safe_expr(range) => Some(true),
            StmtKind::Assign { name, op: Op::Choose(range) } if ok_name(name) && safe_expr(range) => Some(true),
            StmtKind::Let { name, aux: false, rhs: Rhs::Expr(tokens), .. } if ok_name(name) && safe_expr(tokens) => {
                Some(tokens.iter().any(|t| t.is("__dg_choose")))
            }
            StmtKind::Rust(tokens)
                if tokens.len() >= 3
                    && tokens[0].is_ident()
                    && tokens[1].is("=")
                    && ok_name(&tokens[0].text)
                    && safe_expr(&tokens[2..])
                    && self.hoisted.iter().any(|h| !h.aux && h.name == tokens[0].text) =>
            {
                Some(tokens[2..].iter().any(|t| t.is("__dg_choose")))
            }
            _ => None,
        }
    }

    fn is_nonblocking_op_boundary(s: &Stmt) -> bool {
        match &s.kind {
            StmtKind::Let { rhs: Rhs::Op(op), .. } | StmtKind::Assign { op, .. } | StmtKind::OpStmt(op) => {
                op.is_interleaving_point() && !matches!(op, Op::Load { until: Some(_), .. })
            }
            _ => false,
        }
    }

    /// Lowers `stmts` from block `cur` on, and returns the block that they end in.
    fn lower(&mut self, stmts: &[Stmt], mut cur: usize) -> Result<usize> {
        let mut i = 0;
        while i < stmts.len() {
            // Pull a contiguous run of pure local statements containing `choose(..)` into an
            // immediately following non-blocking atomic operation's boundary block so the chosen
            // value is consumed in the same step instead of multiplying state at the boundary.
            if !self.audit && self.deferrable_local(&stmts[i]).is_some() {
                let mut j = i;
                let mut any_choose = false;
                while j < stmts.len() {
                    if let Some(has_choose) = self.deferrable_local(&stmts[j]) {
                        any_choose |= has_choose;
                        j += 1;
                    } else {
                        break;
                    }
                }
                if any_choose && j < stmts.len() && Self::is_nonblocking_op_boundary(&stmts[j]) {
                    let mut prefix = String::new();
                    for d in &stmts[i..j] {
                        let code = self.structured(d, true);
                        let assigned = match &d.kind {
                            StmtKind::Let { name, .. } => Some(name.as_str()),
                            StmtKind::Assign { name, .. } => Some(name.as_str()),
                            StmtKind::Rust(tokens) if tokens.get(1).is_some_and(|t| t.is("=")) => Some(tokens[0].text.as_str()),
                            _ => None,
                        };
                        let resets = self.reset_temporaries(&code, assigned);
                        write!(prefix, "{code} {resets}").unwrap();
                    }
                    let op_stmt = &stmts[j];
                    let (target, op) = match &op_stmt.kind {
                        StmtKind::Let { name, rhs: Rhs::Op(op), .. } | StmtKind::Assign { name, op } => (Some(name.as_str()), op),
                        StmtKind::OpStmt(op) => (None, op),
                        _ => unreachable!(),
                    };
                    let head = format!("{prefix}{}", self.head_for(op_stmt.line, op, target));
                    cur = self.boundary(cur, op_stmt, head);
                    let resets = self.reset_temporaries(&self.op_expr(op), target);
                    self.blocks[cur].code.push(resets);
                    i = j + 1;
                    continue;
                }
            }
            let s = &stmts[i];
            i += 1;
            if !(s.is_interleaving_point() || s.needs_lowering()) {
                let code = self.structured(s, true);
                let assigned = match &s.kind {
                    StmtKind::Let { name, .. } => Some(name.as_str()),
                    StmtKind::Rust(tokens) if tokens.get(1).is_some_and(|t| t.is("=")) => Some(tokens[0].text.as_str()),
                    _ => None,
                };
                let resets = self.reset_temporaries(&code, assigned);
                self.blocks[cur].code.push(code);
                self.blocks[cur].code.push(resets);
                continue;
            }
            match &s.kind {
                StmtKind::Let { name, rhs: Rhs::Op(op), .. } | StmtKind::Assign { name, op } => {
                    let head = self.head_for(s.line, op, Some(name));
                    cur = self.boundary(cur, s, head);
                    let resets = self.reset_temporaries(&self.op_expr(op), Some(name));
                    self.blocks[cur].code.push(resets);
                }
                StmtKind::OpStmt(op) => {
                    let head = self.head_for(s.line, op, None);
                    cur = self.boundary(cur, s, head);
                    let resets = self.reset_temporaries(&self.op_expr(op), None);
                    self.blocks[cur].code.push(resets);
                }
                StmtKind::Pause => cur = self.boundary(cur, s, String::new()),
                StmtKind::Label(name) => {
                    cur = self.boundary(cur, s, String::new());
                    self.blocks[cur].label = Some(name.clone());
                }
                StmtKind::Lock { guard, lock, index, until, body } => {
                    let element = index.as_ref().map(|i| checked_or_raw(i));
                    let at = element.as_ref().map(|i| format!("[{i}]")).unwrap_or_default();
                    let (hold, until) = holds(until.as_deref());
                    let held = Guard { name: guard.clone(), lock: lock.clone(), index: element.clone(), hold: hold.clone() };
                    let condition = match until {
                        Some(cond) => format!("if !{{ let {guard} = &__g.{lock}{at}; {} }} {{ break 'run __Status::Blocked; }} ", checked_or_raw(cond)),
                        None => String::new(),
                    };
                    let hb = if self.tracked() { format!(" __g.__hb.lock(__me, loc::{lock}({}));", element.as_deref().unwrap_or("0")) } else { String::new() };
                    let number = self.lock_number(lock, element.as_deref());
                    let noted = match number.parse::<usize>() {
                        Ok(0..64) => format!(" __step_acquired |= 1u64 << {number};"),
                        Ok(_) => String::new(),
                        Err(_) => format!(" if {number} < 64 {{ __step_acquired |= 1u64 << {number}; }}"),
                    };
                    let first = self.blocks.len();
                    let free = matches!(hold, Hold::Ignored | Hold::Torn(..));
                    let head = if free { condition } else { format!(
                        "if __g.{lock}__owner{at}.is_some() {{ break 'run __Status::BlockedOnLock; }} {condition}__g.{lock}__owner{at} = Some(__me);{hb}{noted}"
                    ) };
                    let looks: String = crate::audit::breaks::looked_at(guard, body)
                        .iter()
                        .map(|field| {
                            let (dot, of) = if field.is_empty() { ("", String::new()) } else { (".", format!("{lock}.{field}")) };
                            self.saw(s.line, &format!("finds `{}`", if of.is_empty() { lock } else { &of }), "", &format!("&__g.{lock}{at}{dot}{field}"))
                        })
                        .collect();
                    let head = format!("{head}{looks}");
                    let acquired = if let Hold::Torn(copy, before) = &hold {
                        let read = self.boundary(cur, s, format!("{head} {copy} = __g.{lock}{at}.clone();"));
                        self.guards.push(held.clone());
                        self.boundary(read, s, format!("{before} = {copy}.clone();"))
                    } else {
                        self.guards.push(held.clone());
                        self.boundary(cur, s, head)
                    };
                    self.blocks[first..].iter_mut().for_each(|b| b.locks = true);
                    let last = self.lower(body, acquired)?;
                    self.guards.pop();
                    let unlock = self.unlock(&held);
                    self.blocks[last].code.push(unlock);
                    self.ends(s, &[last]);
                    cur = last;
                }
                StmtKind::If { cond, then, otherwise } => {
                    let (t, e, join) = (self.plain(s.line), self.plain(s.line), self.plain(s.line));
                    let cond_text = checked_or_raw(cond);
                    self.blocks[cur].term = Term::Branch(cond_text.clone(), t, e);
                    self.blocks[cur].decided = crate::formal::dormant::decide(cond, self.held);
                    let resets = self.reset_temporaries(&cond_text, None);
                    self.blocks[t].code.push(resets.clone());
                    self.blocks[e].code.push(resets);
                    let broken = usize::from(crate::audit::breaks::asks(cond));
                    self.broken += broken;
                    let t_end = self.lower(then, t)?;
                    self.broken -= broken;
                    self.goto(t_end, join);
                    let e_end = self.lower(otherwise.as_deref().unwrap_or(&[]), e)?;
                    self.goto(e_end, join);
                    if broken == 0 {
                        self.ends(s, &[join]);
                    }
                    cur = join;
                }
                StmtKind::While { .. } | StmtKind::Loop { .. } if self.audit && self.retry.is_none() && crate::audit::breaks::retries(s).is_some() => {
                    let sets = crate::audit::breaks::retries(s).expect("the guard asked");
                    let after = self.plain(s.line);
                    self.retry = Some(Retry { number: self.blocks.len(), sets });
                    let end = self.lower(std::slice::from_ref(s), cur)?;
                    self.retry = None;
                    self.goto(end, after);
                    cur = after;
                }
                StmtKind::While { cond, body } => {
                    let (head, inside, exit) = (self.plain(s.line), self.plain(s.line), self.plain(s.line));
                    self.goto(cur, head);
                    self.ends(s, &[head, exit]);
                    self.blocks[head].term = Term::Branch(checked_or_raw(cond), inside, exit);
                    self.loops.push(Loop { exit, again: head, locks_outside: self.guards.len(), matches_outside: self.matches.len() });
                    let end = self.lower(body, inside)?;
                    self.loops.pop();
                    self.goto(end, head);
                    cur = exit;
                }
                StmtKind::Loop { body } => {
                    let (head, exit) = (self.plain(s.line), self.plain(s.line));
                    self.goto(cur, head);
                    self.ends(s, &[head, exit]);
                    self.loops.push(Loop { exit, again: head, locks_outside: self.guards.len(), matches_outside: self.matches.len() });
                    let end = self.lower(body, head)?;
                    self.loops.pop();
                    self.goto(end, head);
                    cur = exit;
                }
                StmtKind::For { var, iter, body } => {
                    let split = top_level_range(iter)
                        .ok_or_else(|| Error::at(s.line, "a `for` loop containing an interleaving point must range over `lo..hi`"))?;
                    let var = crate::sema::for_var(var, s.line);
                    self.blocks[cur].code.push(format!(
                        "{var} = {}; __end_{var} = {};",
                        checked_or_raw(&iter[..split]),
                        checked_or_raw(&iter[split + 1..])
                    ));
                    let (head, inside, step, exit) =
                        (self.plain(s.line), self.plain(s.line), self.plain(s.line), self.plain(s.line));
                    self.goto(cur, head);
                    for child in body {
                        self.ends(child, &[step]);
                    }
                    self.ends(s, &[exit]);
                    self.blocks[head].term = Term::Branch(format!("{var} < __end_{var}"), inside, exit);
                    self.blocks[step].code.push(format!("{var} = ::danger_rt::check::ops::add({var}, 1);"));
                    self.blocks[step].term = Term::Goto(head);
                    self.loops.push(Loop { exit, again: step, locks_outside: self.guards.len(), matches_outside: self.matches.len() });
                    let end = self.lower(body, inside)?;
                    self.loops.pop();
                    self.goto(end, step);
                    cur = exit;
                }
                StmtKind::Receive { id, arms, defers, timeout } if s.receive_needs_arm_lowering() => {
                    let received = format!("__dg_received_{id}");
                    let arm = format!("__dg_arm_{id}");
                    let head = self.receive_head(s.line, defers, timeout.is_some(), &received);
                    cur = self.boundary(cur, s, head);
                    let message = self.message_type();
                    let heads: String = arms.iter().enumerate().map(|(k, a)| format!("{} => {k}, ", self.arm_head(a))).collect();
                    let pick = format!(
                        "{arm} = match {received}.clone() {{ Some((__from, __m)) => match <{message} as __Envelope>::unwrap(__m) {{ {heads}{} }}, None => {} }};",
                        self.unhandled(),
                        arms.len()
                    );
                    self.blocks[cur].code.push(pick);
                    let join = self.plain(s.line);
                    let mut test = cur;
                    for (k, a) in arms.iter().enumerate() {
                        let from = a.from.as_ref().map(|f| format!("let __from = {received}.as_ref().unwrap().0; {}", gen::from_binding(self.proc, f))).unwrap_or_default();
                        self.prologues.push(format!(
                            "let Some(__dg_from_{id}) = {received}.clone() else {{ ::danger_rt::check::fault(format_args!(\"called `Option::unwrap()` on a `None` value\")); return __Status::Ran; }}; let {} = <{message} as __Envelope>::unwrap(__dg_from_{id}.1) else {{ ::danger_rt::check::fault(format_args!(\"internal error: entered unreachable code\")); return __Status::Ran; }}; {from}",
                            render(&a.pattern)
                        ));
                        let body = self.plain(a.body.first().map_or(s.line, |b| b.line));
                        let end = self.lower(&a.body, body)?;
                        self.prologues.pop();
                        let next = self.plain(s.line);
                        self.blocks[test].term = Term::Branch(format!("{arm} == {k}"), body, next);
                        self.blocks[end].code.push(format!("{received} = None;"));
                        self.goto(end, join);
                        test = next;
                    }
                    match timeout {
                        Some(t) => {
                            let end = self.lower(&t.body, test)?;
                            self.goto(end, join);
                        }
                        None => self.goto(test, join),
                    }
                    self.ends(s, &[join]);
                    cur = join;
                }
                StmtKind::Receive { arms, defers, timeout, .. } => {
                    let head = format!("let __got: Option<(usize, __Message)>; {}", self.receive_head(s.line, defers, timeout.is_some(), "__got"));
                    cur = self.boundary(cur, s, head);
                    let handled: Vec<String> = arms
                        .iter()
                        .map(|a| {
                            let from = a.from.as_ref().map(|f| gen::from_binding(self.proc, f)).unwrap_or_default();
                            format!("{} => {{ {from} {} }}", self.arm_head(a), self.structured_block(&a.body, false))
                        })
                        .collect();
                    let on_timeout = match timeout {
                        Some(t) => self.structured_block(&t.body, false),
                        None => "unreachable!()".to_string(),
                    };
                    let dispatch = format!(
                        "match __got {{ Some((__from, __m)) => match <{} as __Envelope>::unwrap(__m) {{ {} {} }}, None => {on_timeout} }}",
                        self.message_type(),
                        handled.join(" "),
                        self.unhandled()
                    );
                    self.blocks[cur].code.push(dispatch);
                }
                StmtKind::Match { id, scrutinee, arms } => {
                    let (matched, arm) = (format!("__dg_match_{id}"), format!("__dg_arm_{id}"));
                    let ty = &self.hoisted.iter().find(|h| h.name == matched).expect("sema hoisted the matched value").ty;
                    let forget = format!("{matched} = {};", empty_value(ty));
                    let value = checked_or_raw(scrutinee);
                    let heads: String = arms.iter().enumerate().map(|(k, (head, _))| format!("{} => {k}, ", render(head))).collect();
                    let resets = self.reset_temporaries(&value, None);
                    self.blocks[cur].code.push(format!("{matched} = ({value}).clone(); {resets}"));
                    self.blocks[cur].code.push(format!("{arm} = match {matched}.clone() {{ {heads} }};"));
                    let join = self.plain(s.line);
                    let mut test = cur;
                    for (k, (head, body)) in arms.iter().enumerate() {
                        let (pattern, _) = arm_parts(head);
                        let binds = !binders(&pattern).is_empty();
                        if binds {
                            self.prologues.push(format!("let ({}) = {matched}.clone() else {{ ::danger_rt::check::fault(format_args!(\"internal error: entered unreachable code\")); return __Status::Ran; }};", render(&pattern)));
                            self.matches.push(forget.clone());
                        }
                        let entry = self.plain(body.first().map_or(s.line, |b| b.line));
                        self.blocks[entry].code.push(format!("{arm} = 0;"));
                        if !binds {
                            self.blocks[entry].code.push(forget.clone());
                        }
                        let end = self.lower(body, entry)?;
                        if binds {
                            self.prologues.pop();
                            self.matches.pop();
                            self.blocks[end].code.push(forget.clone());
                        }
                        self.goto(end, join);
                        if k + 1 == arms.len() {
                            self.goto(test, entry);
                        } else {
                            let next = self.plain(s.line);
                            self.blocks[test].term = Term::Branch(format!("{arm} == {k}"), entry, next);
                            test = next;
                        }
                    }
                    if arms.is_empty() {
                        self.goto(cur, join);
                    }
                    self.ends(s, &[join]);
                    cur = join;
                }
                StmtKind::Block(body) => {
                    cur = self.lower(body, cur)?;
                    self.ends(s, &[cur]);
                }
                StmtKind::Break | StmtKind::Continue => {
                    let target = self.loops.last().expect("sema checks loop nesting");
                    let (to, keep) = (if matches!(s.kind, StmtKind::Break) { target.exit } else { target.again }, target.locks_outside);
                    let forget = self.matches[target.matches_outside..].join(" ");
                    self.unlock_beyond(cur, keep);
                    self.blocks[cur].code.push(forget);
                    if let Some(pause) = stmts.get(i).filter(|s| matches!(s.kind, StmtKind::Pause)) {
                        cur = self.boundary(cur, pause, String::new());
                        i += 1;
                    }
                    self.goto(cur, to);
                    cur = self.plain(s.line);
                }
                StmtKind::Return => {
                    let forget = self.matches.join(" ");
                    self.unlock_beyond(cur, 0);
                    self.blocks[cur].code.push(forget);
                    for s in &self.proc.body {
                        self.ends(s, &[cur]);
                    }
                    if matches!(self.blocks[cur].term, Term::Open) {
                        self.blocks[cur].term = Term::Done;
                    }
                    cur = self.plain(s.line);
                }
                _ => return Err(Error::at(s.line, "this statement may not contain an interleaving point (checker limit)")),
            }
        }
        Ok(cur)
    }

    fn aux_code(&self, tokens: &[Token], value: bool) -> String {
        let mut taken: Vec<&str> = Vec::new();
        let mut bound = String::new();
        for t in free_identifiers(tokens) {
            let name = t.text.as_str();
            if taken.contains(&name) {
                continue;
            }
            if self.symbols.auxes.contains_key(name) {
                write!(bound, "let mut {name} = std::mem::take(&mut __g.{name}); ").unwrap();
                taken.push(name);
            } else if let Some((_, is_array)) = self.symbols.atomics.get(name) {
                let reference = if *is_array { "&" } else { "" };
                write!(bound, "let {name} = {reference}__g.{name}; ").unwrap();
                taken.push(name);
            } else if self.symbols.mutexes.contains_key(name) {
                write!(bound, "let {name} = &__g.{name}; ").unwrap();
                taken.push(name);
            } else if self.proc.index.as_ref().is_none_or(|(index, ..)| index != name)
                && self.hoisted.iter().any(|h| !h.aux && h.name == name && !crate::gen::is_copy_prim(&h.ty))
            {
                // Aux code borrows a real local when it only reads it (`ns.len()`, `ns[i]`);
                // otherwise it clones so a move into aux state (`names = ns`) does not take the
                // value the program keeps (it is written back to the frame after the step).
                // The index and other words are numbers, which nothing moves; a copy of the index
                // would also seem to tell processes apart.
                if crate::array_ref::aux_can_borrow_local(tokens, name) {
                    write!(bound, "let {name} = &{name}; ").unwrap();
                } else {
                    write!(bound, "let {name} = {name}.clone(); ").unwrap();
                }
                taken.push(name);
            }
        }
        let restore: String = taken
            .iter()
            .filter(|n| self.symbols.auxes.contains_key(**n))
            .map(|n| format!("__g.{n} = {n}; "))
            .collect();
        if value {
            format!("{{ {bound}let __value = {{ {} }}; {restore}__value }}", checked_or_raw(tokens))
        } else {
            format!("{{ {bound}{{ {} }} {restore}}}", super::checked::checked_block_or_raw(tokens))
        }
    }

    fn structured_block(&self, body: &[Stmt], tick: bool) -> String {
        let inner: Vec<String> = body.iter().map(|s| self.structured(s, false)).collect();
        let tick = if tick { "if !__o.tick() { return __Status::Ran; } " } else { "" };
        format!("{{ {tick}{} }}", inner.join(" "))
    }

    fn structured(&self, s: &Stmt, hoisted_level: bool) -> String {
        line_mark(s.line) + &self.structured_statement(s, hoisted_level)
    }

    fn structured_statement(&self, s: &Stmt, hoisted_level: bool) -> String {
        match &s.kind {
            StmtKind::Let { name, aux: true, rhs: Rhs::Expr(e), .. } => format!("{name} = {};", self.aux_code(e, true)),
            StmtKind::Let { name, ty, rhs, .. } => {
                let value = match rhs {
                    Rhs::Expr(e) => checked_or_raw(e),
                    Rhs::Op(op) => self.op_expr(op),
                };
                if hoisted_level {
                    format!("{name} = {value};")
                } else {
                    let ty = ty.as_ref().map(|t| format!(": {}", render(t))).unwrap_or_default();
                    format!("let mut {name}{ty} = {value};")
                }
            }
            StmtKind::Assign { name, op } => format!("{name} = {};", self.op_expr(op)),
            StmtKind::OpStmt(op) => format!("let _ = {};", self.op_expr(op)),
            StmtKind::Send { target, message, when } => format!(
                "{{ let (__to, __message) = __addressed({}, {}); {}{}{{ __deliver(__net, __to, __me, __message, __o); }} }}",
                gen::target(target, &self.symbols.procs),
                render(message),
                if self.remembers.0 { "if __remembers_sent(&__message) { __net.note_sent(__to, __me, &__message); } " } else { "" },
                match when {
                    crate::ast::Sending::Apart => "",
                    _ if self.proc.unfair => "if danger_rt::fine() || danger_rt::splits_locks() { __L.__pending.push(danger_rt::Pending::Send(__to, __message)); } else ",
                    _ => "if danger_rt::fine() { __L.__pending.push(danger_rt::Pending::Send(__to, __message)); } else ",
                }
            ),
            StmtKind::Start { proc, member } => format!(
                "{{ let __pid = {}; assert!(!__g.__started[__pid], \"{} was started twice\"); __g.__started[__pid] = true; }}",
                gen::start_target(proc, member),
                proc
            ),
            StmtKind::Aux(tokens) => self.aux_code(tokens, false),
            StmtKind::If { cond, then, otherwise } => {
                let mut text = format!("if {} {}", checked_or_raw(cond), self.structured_block(then, false));
                if let Some(o) = otherwise {
                    write!(text, " else {}", self.structured_block(o, false)).unwrap();
                }
                text
            }
            StmtKind::While { cond, body } => format!("while {} {}", checked_or_raw(cond), self.structured_block(body, true)),
            StmtKind::Loop { body } => format!("loop {}", self.structured_block(body, true)),
            StmtKind::For { var, iter, body } => format!("for {var} in {} {}", checked_or_raw(iter), self.structured_block(body, true)),
            StmtKind::Match { scrutinee, arms, .. } => {
                let arms: Vec<String> = arms
                    .iter()
                    .map(|(pattern, body)| format!("{} => {}", render(pattern), self.structured_block(body, false)))
                    .collect();
                format!("match {} {{ {} }}", checked_or_raw(scrutinee), arms.join(" "))
            }
            StmtKind::Block(body) => self.structured_block(body, false),
            StmtKind::Break => "break;".into(),
            StmtKind::Continue => "continue;".into(),
            StmtKind::Rust(tokens) => super::checked::checked_block_or_raw(tokens),
            StmtKind::Return | StmtKind::Lock { .. } | StmtKind::Label(_) | StmtKind::Pause | StmtKind::Receive { .. } => {
                unreachable!("interleaving points and returns are always lowered")
            }
            StmtKind::Goto(_) => unreachable!("the parser resolves goto"),
        }
    }
}

/// The blocks, and whether the end, that a path from `from` reaches without passing `avoid`.
fn reached(blocks: &[Block], from: usize, avoid: &BTreeSet<usize>) -> (BTreeSet<usize>, bool) {
    let (mut seen, mut end) = (BTreeSet::new(), false);
    let mut left = vec![Some(from)];
    while let Some(at) = left.pop() {
        let Some(at) = at else {
            end = true;
            continue;
        };
        if avoid.contains(&at) || !seen.insert(at) {
            continue;
        }
        match &blocks[at].term {
            Term::Goto(to) => left.push(Some(*to)),
            Term::Branch(_, yes, no) => match blocks[at].decided {
                Some(true) => left.push(Some(*yes)),
                Some(false) => left.push(Some(*no)),
                None => left.extend([Some(*yes), Some(*no)]),
            },
            Term::Done => left.push(None),
            Term::Open => {}
        }
    }
    (seen, end)
}

/// For each label, the boundaries at it or that every path from the start passes it to reach, and whether
/// the end is one: what `p.after(LABEL)` reads. The prover reads the same of its places (src/formal/control/steps.rs).
fn after_labels(blocks: &[Block], entry: usize) -> BTreeMap<String, (Vec<usize>, bool)> {
    let mut labels: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    for (k, b) in blocks.iter().enumerate() {
        if let Some(label) = &b.label {
            labels.entry(label.clone()).or_default().insert(k);
        }
    }
    let (every, end) = reached(blocks, entry, &BTreeSet::new());
    labels
        .into_iter()
        .map(|(name, marks)| {
            let (without, end_without) = reached(blocks, entry, &marks);
            let within = every.difference(&without).copied().filter(|k| blocks[*k].boundary).collect();
            (name, (within, end && !end_without))
        })
        .collect()
}

/// What an audit wrote ahead of a lock's condition, and the condition.
fn holds(until: Option<&[Token]>) -> (Hold, Option<&[Token]>) {
    use crate::audit::breaks::{HELD, TORN, UNLOCKED};
    let Some([mark, number, condition @ ..]) = until else { return (Hold::Owned, until) };
    let hold = match mark.text.as_str() {
        UNLOCKED => Hold::Ignored,
        HELD => Hold::Forever,
        TORN => Hold::Torn(format!("__danger_copy_{}", number.text), format!("__danger_before_{}", number.text)),
        _ => return (Hold::Owned, until),
    };
    (hold, (!condition.is_empty()).then_some(condition))
}

pub(super) fn top_level_range(iter: &[Token]) -> Option<usize> {
    let mut depth = 0i32;
    for (i, t) in iter.iter().enumerate() {
        match t.text.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth -= 1,
            ".." if depth == 0 => return Some(i),
            _ => {}
        }
    }
    None
}

