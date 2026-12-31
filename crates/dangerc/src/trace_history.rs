//! `danger replay FILE.dg --spec S --history H.jsonl`: whether a concurrent history of a real system
//! is linearizable with respect to `spec S`.
//!
//! Each line of the history is one operation, with the times it was invoked and completed:
//!
//! ```text
//! {"id": 1, "effect": "put", "args": [2], "result": 0, "invoke": 10, "complete": 14}
//! {"id": 2, "action": "select", "args": [0], "after": {"rows": [3, 0]}, "invoke": 12, "complete": null}
//! ```
//!
//! An `effect` is a step of the action its effect is bound to, and passes when some answer of the
//! action gives its `result`. An `action` is a step of the action itself, and passes when its guard
//! holds and the variables `after` names agree. One that has no `complete` time (`null`, or
//! `"pending": true`) may have taken effect at any time after its invoke, or never, and its result
//! is not compared. `follows` names ops that it comes after whatever the times say.
//!
//! The search is Wing and Gong's, as Lowe made it practical: it linearizes, one at a time, an op that
//! no unlinearized completed op precedes in real time, and remembers each set of linearized ops with
//! the spec state it led to, so that it never explores the same pair twice. With a bounded number of
//! ops in flight the remembered sets stay small: every op invoked after the earliest outstanding
//! completion is unlinearized, so the set is the ops before that point that are not yet linearized.
//!
//! A history with no order is cut to the shortest prefix (by completion time) that has none: the
//! op whose completion no place of the search got past. The core is then found a little before it:
//! every place the ops before a cut can leave is collected, and each completed op after the cut is
//! relaxed, the latest first, to one that may be left out, while no order from any of those places
//! is left. What stays is the core: ops that no order explains from any state the ops before them
//! can leave, even when every other op after the cut may not have happened.
//!
//! A spec state may be large and a path is as long as the history, so a path keeps every `EVERY`th
//! state and those of its deepest frames, and recomputes the others; the set of the explored keeps
//! a 128-bit digest of each state.

use std::fmt::Write;

use crate::ast::{Program, Spec};
use crate::lexer::render;

/// The search, in the generated replayer's module, over `HState` with `step`, `view` and `hist_effect`.
pub(crate) const HISTORY: &str = r##"
use std::collections::{BTreeSet, HashMap};

/// Whether the sorted `big` holds every element of the sorted `small`.
fn covers(big: &[u32], small: &[u32]) -> bool {
    let mut k = 0;
    small.iter().all(|x| { while k < big.len() && big[k] < *x { k += 1; } k < big.len() && big[k] == *x })
}

struct HOp { line: usize, at: String, raw: String, id: String, effect: bool, name: String, args: Vec<Option<Json>>, result: Option<Json>, after: Option<Json>, invoke: i128, complete: Option<i128>, pending: bool, follows: Vec<usize> }

fn hop_shown(o: &HOp) -> String {
    let args: Vec<String> = o.args.iter().map(|a| a.as_ref().map_or("_".to_string(), Json::show)).collect();
    let what = if o.effect { "effect" } else { "action" };
    let got = if o.effect { o.result.as_ref().map_or(String::new(), |r| format!(" -> {}", r.show())) } else { o.after.as_ref().map_or(String::new(), |a| format!(" after {}", a.show())) };
    let at = |t: i128| if t == i128::MIN { "-".to_string() } else { t.to_string() };
    let done = if o.pending { "pending".to_string() } else { o.complete.map_or("-".into(), at) };
    format!("{}: op {}: {what} {}({}){got}, invoke {}, complete {done}", o.at, o.id, o.name, args.join(", "), at(o.invoke))
}

/// The ops of a history: one JSON object a line, or one document `{"ops": [..]}`.
fn read_history(file: &str, by: Option<&str>, unbounded: &[String]) -> Vec<(String, Vec<HOp>)> {
    let text = std::fs::read_to_string(file).unwrap_or_else(|e| { println!("INVALID: cannot read {file}: {e}"); std::process::exit(4) });
    let mut entries: Vec<(usize, String, String, Json)> = Vec::new();
    match parse(&text) {
        Ok(doc) if doc.get("ops").is_some() => {
            let Some(Json::Arr(ops)) = doc.get("ops") else { println!("INVALID: {file}: `ops` is an array"); std::process::exit(4) };
            for (k, op) in ops.iter().enumerate() { entries.push((k + 1, format!("ops[{k}]"), op.show(), op.clone())); }
        }
        _ => {
            let lines: Vec<&str> = text.lines().collect();
            let torn_end = !text.is_empty() && !text.ends_with('\n');
            for (k, line) in lines.iter().enumerate() {
                if line.trim().is_empty() { continue; }
                match parse(line) {
                    Ok(j) if j.get("history").is_some() || j.get("format").is_some() => {}
                    Ok(j) => entries.push((k + 1, format!("line {}", k + 1), line.trim().to_string(), j)),
                    Err(_) if torn_end && k + 1 == lines.len() => {}
                    Err(e) => { println!("INVALID: line {}: {e}", k + 1); std::process::exit(4) }
                }
            }
        }
    }
    let mut ops: Vec<(String, HOp, Vec<String>)> = Vec::new();
    for (n, at, raw, j) in entries {
        let bad = |why: String| -> ! { println!("INVALID: {at}: {why}"); std::process::exit(4) };
        let outcome = match j.get("outcome") {
            None => None,
            Some(Json::Str(o)) if ["ok", "info", "fail"].contains(&o.as_str()) => Some(o.clone()),
            Some(_) => bad("`outcome` is \"ok\", \"info\" or \"fail\"".into()),
        };
        // A failed op never took effect.
        if outcome.as_deref() == Some("fail") { continue; }
        // `effect` names an effect; `action` an effect bound to the spec if there is one, else its action.
        let (effect, name) = match (j.get("effect"), j.get("action")) {
            (Some(Json::Str(e)), None) => (true, e.clone()),
            (None, Some(Json::Str(a))) => (hist_params(a).is_some_and(|p| p.0), a.clone()),
            _ => bad("each op has a string `effect` or a string `action`, and not both".into()),
        };
        let mut from_result = false;
        let args: Vec<Option<Json>> = match j.get("args") {
            Some(Json::Arr(a)) => a.iter().cloned().map(Some).collect(),
            // Named: in the order of the parameters. A parameter that `args` does not name is read from
            // the op's own field of its name, then from its result's; `mod_` reads `mod`. An action's
            // parameter that none names, and that has a domain, is any value of it.
            None | Some(Json::Obj(_)) => {
                let named: Vec<(String, Json)> = match j.get("args") { Some(Json::Obj(n)) => n.clone(), _ => Vec::new() };
                let Some((_, params, domains)) = hist_params(&name).filter(|p| p.0 == effect) else {
                    bad(format!("`spec` has no {} `{name}` whose parameters the names of `args` could be", if effect { "effect" } else { "action" }))
                };
                let plain = |p: &str| p.strip_suffix('_').unwrap_or(p).to_string();
                if let Some((k, _)) = named.iter().find(|(k, _)| !params.iter().any(|p| *p == k || plain(p) == *k)) { bad(format!("`{name}` has no parameter `{k}` (it has: {})", params.join(", "))); }
                params.iter().zip(domains).map(|(p, domain)| {
                    let look = |obj: Option<&Json>| obj.and_then(|o| o.get(p).or_else(|| o.get(&plain(p)))).cloned();
                    look(j.get("args"))
                        .or_else(|| look(Some(&j)).filter(|_| !["id", "action", "effect", "args", "invoke", "complete", "outcome", "result", "after", "concrete_after", "follows", "pending"].contains(&plain(p).as_str())))
                        .or_else(|| { let r = look(j.get("result")); from_result |= r.is_some(); r })
                        .or_else(|| if !effect && domain { None } else { bad(format!("no value for `{p}` of `{name}`: neither `args`, the op nor its result names it")) })
                }).collect()
            }
            Some(_) => bad("`args` is an array, or an object of the parameters by name".into()),
        };
        let time = |key: &str| match j.get(key) {
            None | Some(Json::Null) => None,
            // A time is an integer; one written as a float (`3100000000.0`) is rounded.
            Some(v) => Some(number(v).or_else(|| match v { Json::Num(f) => f.parse::<f64>().ok().filter(|f| f.is_finite()).map(|f| f.round() as i128), _ => None }).unwrap_or_else(|| bad(format!("`{key}` is no number")))),
        };
        let invoke = time("invoke").unwrap_or(i128::MIN);
        // An op whose effect may come after it returned (`--unbounded NAME`) has no upper bound.
        let complete = if unbounded.contains(&name) { None } else { time("complete") };
        // Without an `outcome`, an op with a `complete` of null is pending; with one, only "info" is.
        let pending = match outcome.as_deref() {
            Some(o) => o == "info",
            None => matches!(j.get("complete"), Some(Json::Null)) || j.get("pending") == Some(&Json::Bool(true)),
        };
        if complete.is_some_and(|c| c < invoke) { bad("it completes before it is invoked".into()); }
        let key = |v: &Json| match v { Json::Str(s) => s.clone(), other => other.show() };
        let id = j.get("id").map(key).unwrap_or_else(|| at.clone());
        let follows = match j.get("follows") { Some(Json::Arr(a)) => a.iter().map(key).collect(), None => Vec::new(), Some(_) => bad("`follows` is an array of op ids".into()) };
        let group = match by { Some(field) => j.get(field).map(key).unwrap_or_default(), None => String::new() };
        // A result of null says nothing.
        let result = j.get("result").filter(|r| **r != Json::Null).cloned();
        let after = match j.get("concrete_after") {
            Some(v) => Some(abstract_json(v, true).unwrap_or_else(|e| bad(format!("after: {e}")))),
            None => j.get("after").map(|v| abstract_json(v, false).unwrap_or_else(|e| bad(format!("after: {e}")))),
        };
        if !effect && result.is_some() && !from_result { bad(format!("`{name}` is an action, which gives no result: bind an `effect` to it that `returns` one, and name the effect")); }
        ops.push((group, HOp { line: n, at: at.clone(), raw, id, effect, name, args, result, after, invoke, complete, pending, follows: Vec::new() }, follows));
    }
    let mut groups: Vec<(String, Vec<HOp>)> = Vec::new();
    let mut names: Vec<(String, Vec<Vec<String>>)> = Vec::new();
    for (group, op, follows) in ops {
        match groups.iter().position(|g| g.0 == group) {
            Some(g) => { groups[g].1.push(op); names[g].1.push(follows); }
            None => { groups.push((group.clone(), vec![op])); names.push((group, vec![follows])); }
        }
    }
    for ((_, ops), (_, follows)) in groups.iter_mut().zip(names) {
        let mut order: Vec<usize> = (0..ops.len()).collect();
        order.sort_by_key(|&i| (ops[i].invoke, ops[i].line));
        let mut at = vec![0usize; ops.len()];
        for (new, &old) in order.iter().enumerate() { at[old] = new; }
        let ids: std::collections::HashMap<String, usize> = ops.iter().enumerate().map(|(k, o)| (o.id.clone(), k)).collect();
        for (old, names) in follows.iter().enumerate() {
            for name in names {
                let Some(&f) = ids.get(name) else { println!("INVALID: {}: `follows` names op {name}, which the history does not have", ops[old].at); std::process::exit(4) };
                ops[old].follows.push(at[f]);
            }
        }
        let mut taken: Vec<Option<HOp>> = std::mem::take(ops).into_iter().map(Some).collect();
        *ops = order.iter().map(|&i| taken[i].take().unwrap()).collect();
    }
    groups
}

/// Its next states, from `s`: none where it cannot happen. A required op's result is compared.
fn hop_apply(o: &HOp, required: bool, s: &HState) -> Vec<HState> {
    let bad = |why: String| -> ! { println!("INVALID: {}: {why}", o.at); std::process::exit(4) };
    let next = if o.effect {
        let args: Vec<Json> = o.args.iter().map(|a| a.clone().unwrap_or(Json::Null)).collect();
        hist_effect(&o.name, s, &args, if required { o.result.as_ref() } else { None })
    } else {
        hist_action(&o.name, s, &o.args).map(|next| {
            if !required { return next; }
            next.into_iter().filter(|t| !o.after.as_ref().is_some_and(|a| differ("after", a, &view(t)).is_some())).collect()
        })
    };
    match next {
        Ok(next) => next,
        Err(why) if why.starts_with("PANIC ") => Vec::new(),
        Err(why) => bad(why),
    }
}

#[derive(PartialEq)]
enum Found { Order(usize), None, GaveUp }

/// A path keeps the spec state of every `EVERY`th depth, and recomputes the others from it: a state
/// may be large, and a path is as deep as the history is long.
const EVERY: usize = 64;

/// How many ops before the culprit the core may reach.
const WINDOW: usize = 24;

/// A state as 128 bits, for the set of the explored: a collision can only hide an order, never
/// make one.
fn digest(s: &HState) -> (u64, u64) {
    use std::hash::{Hash, Hasher};
    let mut a = std::collections::hash_map::DefaultHasher::new();
    s.hash(&mut a);
    let mut b = std::collections::hash_map::DefaultHasher::new();
    0x9e37_79b9_7f4a_7c15u64.hash(&mut b);
    s.hash(&mut b);
    (a.finish(), b.finish())
}

// A frame keeps its state while it is among the deepest `EVERY`, so that a short way back costs nothing.
struct Frame { candidates: Vec<usize>, at: usize, choice: usize, state: Option<HState> }

/// One search: `must` are the ops that have to take effect, and `check` those whose result is compared.
struct Search<'a> {
    ops: &'a [HOp], must: &'a [bool], check: &'a [bool], n: usize,
    lin: Vec<bool>, unlin: BTreeSet<usize>, open: BTreeSet<(i128, usize)>, left: usize,
    // Each place: the ops that must (or that another op follows) and are left, and the state; with the
    // sets of the other ops left that it was explored with. One explored with more of them left covers
    // it, since an op that may be left out only adds orders while it is left.
    seen: HashMap<(usize, Vec<u32>, (u64, u64)), Vec<Vec<u32>>>, stored: usize, followed: Vec<bool>, budget: usize, gave_up: bool,
    path: Vec<(usize, usize)>, saved: Vec<HState>,
    // When it collects, every place where each op that must is linearized: what is left, and the state.
    ends: Option<Vec<(Vec<usize>, HState)>>,
    // The latest earliest-outstanding completion of any place, and its op.
    furthest: Option<(i128, usize)>,
    // An op that may be left out, and if not, goes before every op invoked after this time; and the
    // latest invoke on the path, by depth.
    deadline: Vec<Option<i128>>, latest: Vec<i128>,
}

impl<'a> Search<'a> {
    /// Over the first `n` ops (by invoke), from `done` linearized.
    fn new(ops: &'a [HOp], n: usize, must: &'a [bool], check: &'a [bool], budget: usize, done: &[usize], deadline: Vec<Option<i128>>) -> Self {
        let mut lin = vec![false; n];
        for &i in done { lin[i] = true; }
        let mut followed = vec![false; n];
        for o in &ops[..n] { for &f in &o.follows { if f < n { followed[f] = true; } } }
        Search {
            ops, must, check, n,
            unlin: (0..n).filter(|&i| !lin[i]).collect(),
            open: (0..n).filter(|&i| must[i] && !lin[i]).filter_map(|i| ops[i].complete.map(|c| (c, i))).collect(),
            left: (0..n).filter(|&i| must[i] && !lin[i]).count(),
            lin, seen: HashMap::new(), stored: 0, followed, budget, gave_up: false, path: Vec::new(), saved: Vec::new(), ends: None, furthest: None, deadline, latest: vec![i128::MIN],
        }
    }

    fn mark(&mut self, i: usize, on: bool) {
        self.lin[i] = on;
        if on { self.unlin.remove(&i); } else { self.unlin.insert(i); }
        if self.must[i] {
            if on { self.left -= 1 } else { self.left += 1 }
            if let Some(c) = self.ops[i].complete { if on { self.open.remove(&(c, i)); } else { self.open.insert((c, i)); } }
        }
    }

    /// The state at depth `d` of the path, from the last state it kept.
    fn state_at(&self, d: usize) -> HState {
        let mut s = self.saved[d / EVERY].clone();
        for &(i, choice) in &self.path[d / EVERY * EVERY..d] {
            s = hop_apply(&self.ops[i], self.check[i], &s).into_iter().nth(choice).expect("a step that a path took is there again");
        }
        s
    }

    fn back(&mut self, frames: &[Frame]) -> Option<HState> {
        let (i, _) = self.path.pop()?;
        self.latest.pop();
        if (self.path.len() + 1) % EVERY == 0 { self.saved.pop(); }
        self.mark(i, false);
        Some(match frames.last().and_then(|f| f.state.clone()) { Some(s) => s, None => self.state_at(self.path.len()) })
    }

    /// Whether some order linearizes every op that must, from `start`.
    fn go(&mut self, start: HState) -> bool {
        let mut cur = start;
        self.saved = vec![cur.clone()];
        let mut frames: Vec<Frame> = Vec::new();
        loop {
            // At the depth of the path, in `cur`.
            if self.stored >= self.budget { self.gave_up = true; return false; }
            // Every op invoked after the earliest outstanding completion is unlinearized.
            let bound = self.open.iter().next().map_or(i128::MAX, |c| c.0);
            if let Some(&first) = self.open.iter().next() { if self.furthest.map_or(true, |f| first > f) { self.furthest = Some(first); } }
            let m = self.ops[..self.n].partition_point(|o| o.invoke <= bound);
            let latest = *self.latest.last().unwrap();
            let fixed = |i: usize| self.must[i] || self.followed[i];
            let key: Vec<u32> = self.unlin.range(..m).filter(|&&i| fixed(i)).map(|&i| i as u32).collect();
            // An op past its deadline can no longer be taken, so it is not among the options.
            let options: Vec<u32> = self.unlin.range(..m)
                .filter(|&&i| !fixed(i) && self.deadline.get(i).copied().flatten().map_or(true, |d| d >= latest))
                .map(|&i| i as u32).collect();
            let sets = self.seen.entry((m, key, digest(&cur))).or_default();
            let new = !sets.iter().any(|seen| covers(seen, &options));
            if new { sets.retain(|seen| !covers(&options, seen)); sets.push(options); self.stored += 1; }
            if new {
                if self.left == 0 {
                    match &mut self.ends {
                        None => return true,
                        Some(ends) => ends.push((self.unlin.iter().copied().collect(), cur.clone())),
                    }
                }
                // The ops that must come first: one that may be left out is taken only where it is needed.
                let mut candidates: Vec<usize> = self.unlin.range(..m).copied()
                    .filter(|&i| self.ops[i].follows.iter().all(|&f| f < self.n && self.lin[f]))
                    .filter(|&i| self.deadline.get(i).copied().flatten().map_or(true, |d| d >= latest))
                    .collect();
                // The op that has to take effect soonest first: one that completes later can still take
                // effect after it, and so see more of what came before.
                candidates.sort_by_key(|&i| (!fixed(i), self.ops[i].complete.unwrap_or(i128::MAX), i));
                frames.push(Frame { candidates, at: 0, choice: 0, state: Some(cur.clone()) });
                if frames.len() > EVERY { let old = frames.len() - 1 - EVERY; frames[old].state = None; }
            } else {
                // Explored before: back to the depth above.
                match self.back(&frames) { Some(s) => cur = s, None => return false }
            }
            // The next step of the deepest frame that has one.
            'next: loop {
                let Some(f) = frames.last_mut() else { return false };
                while f.at < f.candidates.len() {
                    let i = f.candidates[f.at];
                    let mut after = hop_apply(&self.ops[i], self.check[i], &cur);
                    // An op that may be left out and here changes nothing is left: taking it only loses it.
                    if !self.must[i] && !self.followed[i] { while f.choice < after.len() && after[f.choice] == cur { f.choice += 1; } }
                    if f.choice < after.len() {
                        let choice = f.choice;
                        f.choice += 1;
                        cur = after.swap_remove(choice);
                        self.mark(i, true);
                        self.path.push((i, choice));
                        let latest = (*self.latest.last().unwrap()).max(self.ops[i].invoke);
                        self.latest.push(latest);
                        if self.path.len() % EVERY == 0 { self.saved.push(cur.clone()); }
                        break 'next;
                    }
                    f.at += 1;
                    f.choice = 0;
                }
                frames.pop();
                match self.back(&frames) { Some(s) => cur = s, None => return false }
            }
        }
    }
}

/// Whether the first `n` ops (by invoke) have an order, with `required` those that must take effect,
/// and how many states it saw.
/// With no order, the op whose completion no place got past: the ops invoked by then are the shortest
/// prefix with no order, since a place past a completion is an order of the ops before it.
fn search(ops: &[HOp], n: usize, required: &[bool], budget: usize) -> (Found, usize, Option<(i128, usize)>) {
    let mut s = Search::new(ops, n, required, required, budget, &[], Vec::new());
    let found = s.go(initial());
    let seen = s.stored;
    (if found { Found::Order((0..n).filter(|&i| s.lin[i] && !required[i]).count()) } else if s.gave_up { Found::GaveUp } else { Found::None }, seen, s.furthest)
}

/// Whether the first `n` ops have no order from any of the places `ends` (of the first `cut` ops).
/// An op that the core relaxes may be left out, and keeps its interval when it is not.
fn none_from(ops: &[HOp], n: usize, cut: usize, required: &[bool], relaxed: &[bool], ends: &[(Vec<usize>, HState)], budget: usize) -> bool {
    let deadline: Vec<Option<i128>> = (0..n).map(|i| if relaxed[i] { ops[i].complete } else { None }).collect();
    ends.iter().all(|(left, state)| {
        let done: Vec<usize> = (0..cut).filter(|i| !left.contains(i)).collect();
        let mut s = Search::new(ops, n, required, required, budget, &done, deadline.clone());
        !s.go(state.clone()) && !s.gave_up
    })
}

pub fn history_main(file: &str, spec: &str, by: Option<&str>, unbounded: &[String], budget: usize, tries: usize) {
    let groups = read_history(file, by, unbounded);
    let total: usize = groups.iter().map(|g| g.1.len()).sum();
    let (mut took, mut seen) = (0usize, 0usize);
    for (group, ops) in &groups {
        let within = if by.is_some() { format!(" with {} = {group}", by.unwrap()) } else { String::new() };
        let all: Vec<bool> = ops.iter().map(|o| !o.pending).collect();
        let (found, states, furthest) = search(ops, ops.len(), &all, budget);
        seen += states;
        match found {
            Found::Order(pending) => { took += pending; continue; }
            Found::GaveUp => {
                println!("UNDECIDED: the search of the {} ops{within} saw {budget} states of `spec {spec}` without an order or the end of the orders: give it more with --budget N", ops.len());
                println!("VERDICT UNDECIDED ops={}", ops.len());
                std::process::exit(2)
            }
            Found::None => {}
        }
        let (mut n, mut required, mut culprit) = (ops.len(), all.clone(), None::<usize>);
        if let Some((c, i)) = furthest {
            n = ops.partition_point(|o| o.invoke <= c);
            required = (0..n).map(|k| all[k] && ops[k].complete.is_some_and(|x| x <= c)).collect();
            culprit = Some(i);
        }
        let upto = match culprit {
            Some(c) => format!("; the {n} ops invoked by the completion of op {} ({}) already have none", ops[c].id, ops[c].at),
            None => String::new(),
        };
        println!("UNLINEARIZABLE: no order of the {} ops{within} of {file} is a run of `spec {spec}`{upto}", ops.len());
        // The core: cut the ops a little before the culprit, take every place the ops before the cut
        // can leave, and relax each completed op after the cut, the latest first, while no order
        // from any of those places is left.
        let last = culprit.unwrap_or(n.saturating_sub(1));
        let from = ops[last.saturating_sub(WINDOW)].invoke;
        let cut = ops[..n].partition_point(|o| o.invoke < from);
        let before: Vec<bool> = (0..cut).map(|i| required[i] && ops[i].complete.is_some_and(|c| c < from)).collect();
        let mut ends: Vec<(Vec<usize>, HState)> = Vec::new();
        {
            let mut s = Search::new(ops, cut, &before, &required, budget, &[], Vec::new());
            s.ends = Some(Vec::new());
            s.go(initial());
            if !s.gave_up { ends = s.ends.take().unwrap_or_default(); }
        }
        let each = (budget / 10).max(10_000);
        let mut core: Vec<usize> = Vec::new();
        let mut relaxed = vec![false; n];
        if !ends.is_empty() && none_from(ops, n, cut, &required, &relaxed, &ends, each) {
            let mut relax: Vec<usize> = (cut..n).filter(|&i| required[i] && Some(i) != culprit).collect();
            relax.sort_by_key(|&i| std::cmp::Reverse((ops[i].complete, i)));
            for &i in relax.iter().take(tries) {
                required[i] = false;
                relaxed[i] = true;
                if !none_from(ops, n, cut, &required, &relaxed, &ends, each) { required[i] = true; relaxed[i] = false; }
            }
            let flying: Vec<usize> = (0..cut).filter(|&i| required[i] && !before[i]).collect();
            core = (cut..n).filter(|&i| required[i]).collect();
            let at = |t: i128| if t == i128::MIN { "the start".to_string() } else { format!("time {t}") };
            let mut states: Vec<String> = Vec::new();
            for (_, st) in &ends {
                let mut shown = view(st).show();
                if shown.len() > 240 { let cut = (0..=240).rev().find(|&k| shown.is_char_boundary(k)).unwrap_or(0); shown.truncate(cut); shown.push_str(" .."); }
                if !states.contains(&shown) { states.push(shown); }
            }
            let more = relax.len().saturating_sub(tries);
            println!("core: {} ops from {} on, which no order explains from any state the {cut} ops before can leave, even when each other op from then on may not have happened (and its result is not compared){}:", core.len(), at(from), if more > 0 { format!(" ({more} more were not tried: --core-tries N)") } else { String::new() });
            for &i in &core { println!("  {}", hop_shown(&ops[i])); }
            if !flying.is_empty() {
                println!("in flight then, as recorded:");
                for &i in &flying { println!("  {}", hop_shown(&ops[i])); }
            }
            println!("the states the ops before can leave ({}): {}{}", states.len(), states.iter().take(3).cloned().collect::<Vec<_>>().join(", "), if states.len() > 3 { ", .." } else { "" });
            core.splice(0..0, flying);
        } else {
            println!("core: not found, since the search of the ops before the culprit saw more than {budget} states: give it more with --budget N");
        }
        println!("CORE [{}]", core.iter().map(|&i| ops[i].raw.as_str()).collect::<Vec<_>>().join(","));
        let at = culprit.unwrap_or(*core.last().unwrap_or(&0));
        println!("VERDICT FAIL first={file}:{} step={}", ops.get(at).map_or(0, |o| o.line), n);
        std::process::exit(1)
    }
    println!("LINEARIZABLE: the {total} ops of {file} are a run of `spec {spec}` in an order their times allow, with {took} of its pending ops taking effect ({seen} states searched)");
    println!("VERDICT PASS checked={total} unchecked=0");
}
"##;

/// `hist_effect`: the states after an effect line of `spec`, from one state of the replayer's own type.
pub(crate) fn effect_states(program: &Program, spec: &Spec, ty: &str) -> String {
    let s = &spec.name;
    let mut out = format!("type HState = {ty};\n#[allow(unused_variables, unused_mut)]\nfn hist_effect(name: &str, danger_s: &{ty}, args: &[Json], result: Option<&Json>) -> Result<Vec<{ty}>, String> {{\n    match name {{\n");
    let into: Vec<String> = spec.vars.iter().map(|v| format!("{0}: danger_s.{0}.clone()", v.name)).collect();
    let back: Vec<String> = spec.vars.iter().map(|v| format!("{0}: d.{0}.clone()", v.name)).collect();
    for e in program.effects.iter().filter(|e| &e.spec == s) {
        let n = &e.name;
        let got: String = e.params.iter().enumerate().map(|(k, (_, ty))| format!("let a{k}: {} = arg(args, {k}, \"`{n}`\")?; ", render(ty))).collect();
        let pass: String = (0..e.params.len()).map(|k| format!(", a{k}.clone()")).collect();
        let ret = e.ret.as_ref().map_or("()".to_string(), |r| render(r));
        writeln!(
            out,
            "        \"{n}\" => {{ if args.len() != {np} {{ return Err(format!(\"`{n}` takes {np} arguments, the history gives {{}}\", args.len())); }} {got}\
             let st = super::__dg_spec_{s} {{ {into} }}; let count = caught(|| super::__dg_eff_{n}_count(&st{pass})).map_err(|p| format!(\"PANIC {{p}}\"))?; let mut out: Vec<{ty}> = Vec::new(); \
             for k in 0..count {{ let mut d = st.clone(); let r: {ret} = caught(|| super::__dg_eff_{n}_take(&mut d{pass}, k)).map_err(|p| format!(\"PANIC {{p}}\"))?; \
             if result.map_or(true, |e| differ(\"result\", e, &r.to_j()).is_none()) {{ let b = {ty} {{ {back} }}; if !out.contains(&b) {{ out.push(b); }} }} }} Ok(out) }}",
            np = e.params.len(),
            into = into.join(", "),
            back = back.join(", "),
        )
        .unwrap();
    }
    let names: Vec<&str> = program.effects.iter().filter(|e| &e.spec == s).map(|e| e.name.as_str()).collect();
    // The parameters of each name an op may give, an effect's before an action's.
    let mut params = String::from("fn hist_params(name: &str) -> Option<(bool, Vec<&'static str>, Vec<bool>)> {\n    match name {\n");
    for e in program.effects.iter().filter(|e| &e.spec == s) {
        let ps: Vec<String> = e.params.iter().map(|(p, _)| format!("{p:?}")).collect();
        writeln!(params, "        {:?} => Some((true, vec![{}], vec![false; {}])),", e.name, ps.join(", "), ps.len()).unwrap();
    }
    for a in spec.actions.iter().filter(|a| !program.effects.iter().any(|e| &e.spec == s && e.name == a.name)) {
        let ps: Vec<String> = a.params.iter().map(|(p, _)| format!("{p:?}")).collect();
        let ds: Vec<&str> = a.params.iter().map(|(_, d)| if d.is_empty() || crate::parser::effects::given_only(d) { "false" } else { "true" }).collect();
        writeln!(params, "        {:?} => Some((false, vec![{}], vec![{}])),", a.name, ps.join(", "), ds.join(", ")).unwrap();
    }
    params.push_str("        _ => None,\n    }\n}\n");
    writeln!(out, "        other => Err(format!(\"`spec {s}` has no effect `{{other}}` bound to it (it has: {})\")),\n    }}\n}}", names.join(", ")).unwrap();
    out.push_str(&params);
    out
}

/// `hist_action`: the states after an action line of `spec`, one for each value of each parameter the
/// line leaves out (from its domain), where the guard holds.
pub(crate) fn action_states(program: &Program, spec: &Spec, ty: &str, known: &std::collections::BTreeSet<String>) -> Result<String, String> {
    let lower = spec.name.to_lowercase();
    let mut out = format!("#[allow(unused_variables, unused_mut, unused_parens, unreachable_code)]\nfn hist_action(danger_name: &str, danger_s: &{ty}, danger_args: &[Option<Json>]) -> Result<Vec<{ty}>, String> {{\n    match danger_name {{\n");
    for a in &spec.actions {
        let np = a.params.len();
        let mut body = String::new();
        let lets: String = spec.vars.iter().map(|v| format!("let {0}: {1} = danger_s.{0}.clone(); ", v.name, render(&v.ty))).collect();
        for (k, (p, domain)) in a.params.iter().enumerate() {
            let t = crate::trace_replay::replay_param_type(program, spec, a, k, domain, known).ok_or_else(|| format!("line {}: nothing says the type of the parameter `{p}` of `{}`", a.line, a.name))?;
            let some = format!("J::from_j(j).map_err(|e| format!(\"argument `{p}` of `{0}`: {{e}}\"))?", a.name);
            if domain.is_empty() || crate::parser::effects::given_only(domain) {
                write!(body, "let danger_v{k}: Vec<{t}> = match &danger_args[{k}] {{ Some(j) => vec![{some}], None => return Err(\"`{p}` of `{0}` has no domain, so the op names it\".into()) }}; ", a.name).unwrap();
            } else {
                let d = render(domain);
                write!(body, "let danger_v{k}: Vec<{t}> = {{ {lets}match &danger_args[{k}] {{ Some(j) => {{ let x: {t} = {some}; if ({d}).contains(&x) {{ vec![x] }} else {{ Vec::new() }} }} None => ({d}).into_iter().collect() }} }}; ").unwrap();
            }
            write!(body, "for {p} in danger_v{k} {{ ").unwrap();
        }
        let pass: String = a.params.iter().map(|(p, _)| format!(", {p}.clone()")).collect();
        write!(body, "let danger_now = danger_s.clone(); if super::danger_spec::guard_{lower}_{0}(&danger_now{pass}) {{ let danger_next = super::danger_spec::spec_{lower}_{0}(danger_now{pass}); if !danger_out.contains(&danger_next) {{ danger_out.push(danger_next); }} }} ", a.name).unwrap();
        body.push_str(&"} ".repeat(np));
        writeln!(
            out,
            "        \"{0}\" => {{ if danger_args.len() != {np} {{ return Err(format!(\"`{0}` takes {np} arguments, the history gives {{}}\", danger_args.len())); }} caught(move || -> Result<Vec<{ty}>, String> {{ let mut danger_out: Vec<{ty}> = Vec::new(); {body}Ok(danger_out) }}).map_err(|p| format!(\"PANIC {{p}}\"))? }}",
            a.name
        )
        .unwrap();
    }
    let names: Vec<&str> = spec.actions.iter().map(|a| a.name.as_str()).collect();
    writeln!(out, "        other => Err(format!(\"`spec {}` has no action `{{other}}` (it has: {})\")),\n    }}\n}}", spec.name, names.join(", ")).unwrap();
    Ok(out)
}
