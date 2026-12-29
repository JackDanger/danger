//! Claims that hold in every state of the original program and fail in a broken one, looked for
//! among the short ones an agent would write: two things never at once, a value fixed or bounded
//! whenever some fact holds, two values that agree or stay in order.

use std::collections::{HashMap, HashSet};
use std::sync::{Arc, Mutex};

use super::{hash_with, telling, Audited, Cell, Gap, Goal, Original, What, COMPARED, OPAQUE};

pub(super) struct Claim {
    /// `invariant`, `property` or `assert`. After an `@` come the lines that need a label for it.
    pub kind: String,
    pub name: String,
    pub expr: String,
    pub breaks: Vec<u32>,
    /// `claim`, or for when that does not stand as the source would state it, `spare`, and then `last`.
    pub turn: &'static str,
}

/// Values the table of the original's states holds at most, and the states kept of each gap.
const TABLE: usize = 40_000_000;
pub(super) const GAP_STATES: usize = 2_000;
const FACTS: usize = 48;
const GUARDS: usize = 24;
const PAIRS: usize = 400;
const KEPT: usize = 16;
/// States of one broken program that a claim is looked for in.
const TARGETS: usize = 6;
/// What an assertion at one line costs, against the cost of a rule about every state.
const HERE: i64 = 6;
/// What a rule worked out from one state costs, and the facts it may have.
const PINNED: i64 = 40;
const PINNED_FACTS: usize = 6;
/// How often claims that hold in a sample of the states are looked for again, with the states that
/// were not in the sample and broke them.
const ROUNDS: usize = 6;
/// The facts that a rule of last resort may have.
const EXACT_FACTS: usize = 12;
const MANY_FACTS: usize = 40;
/// How much a rule gains by naming a value that the difference was explained with.
const NAMED: i64 = 4;
/// How much more it gains by naming such values of two processes, when the difference lies between
/// them, and what it pays for saying only that two answers or choices are not the same.
const BETWEEN: i64 = 6;
const VAGUE: i64 = 6;
/// How much more it gains by saying what that value is, which rules out more than what it is not.
const EXACT: i64 = 2;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Atom {
    Is(usize, i64),
    AtMost(usize, i64),
    AtLeast(usize, i64),
    Same(usize, usize),
    Below(usize, usize),
    Apart(usize, usize),
}

/// Whenever every fact of `when` holds, so does `then`. Without a `then` they never all hold.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct Rule {
    when: Vec<(usize, i64)>,
    then: Option<Atom>,
}

impl Atom {
    fn holds(self, row: &[i64]) -> bool {
        match self {
            Atom::Is(c, v) => row[c] == v,
            Atom::AtMost(c, v) => row[c] <= v,
            Atom::AtLeast(c, v) => row[c] >= v,
            Atom::Same(c, d) => row[c] == row[d],
            Atom::Below(c, d) => row[c] <= row[d],
            Atom::Apart(c, d) => row[c] != row[d],
        }
    }

    fn moved(self, to: &dyn Fn(usize) -> Option<usize>) -> Option<Self> {
        Some(match self {
            Atom::Is(c, v) => Atom::Is(to(c)?, v),
            Atom::AtMost(c, v) => Atom::AtMost(to(c)?, v),
            Atom::AtLeast(c, v) => Atom::AtLeast(to(c)?, v),
            Atom::Same(c, d) => Atom::Same(to(c)?, to(d)?),
            Atom::Below(c, d) => Atom::Below(to(c)?, to(d)?),
            Atom::Apart(c, d) => Atom::Apart(to(c)?, to(d)?),
        })
    }

    fn cells(self) -> Vec<usize> {
        match self {
            Atom::Is(c, _) | Atom::AtMost(c, _) | Atom::AtLeast(c, _) => vec![c],
            Atom::Same(c, d) | Atom::Below(c, d) | Atom::Apart(c, d) => vec![c, d],
        }
    }
}

impl Rule {
    fn holds(&self, row: &[i64]) -> bool {
        !self.when.iter().all(|&(c, v)| row[c] == v) || self.then.is_some_and(|t| t.holds(row))
    }

    fn cells(&self) -> Vec<usize> {
        self.when.iter().map(|&(c, _)| c).chain(self.then.into_iter().flat_map(Atom::cells)).collect()
    }
}

/// Cells that each hold a value.
type Facts = Vec<(usize, i64)>;

/// The least and the greatest value of each cell in some rows, if there are any.
type Ranges = Arc<Option<Vec<(i64, i64)>>>;

/// What the cells hold in the original's states, a column for each cell and each row once. Rows are
/// looked at in blocks of 64, whose answers are the bits of a word.
struct Table {
    cells: Vec<Cell>,
    columns: Vec<Vec<i64>>,
    count: usize,
    /// The rows by their hash.
    index: HashMap<u64, Vec<u32>>,
    /// The ranges where some facts hold, if they ever do. Many broken states ask for the same.
    ranges: Mutex<HashMap<Facts, Ranges>>,
    /// The last cell: every process that must finish has.
    finished: usize,
    few: Vec<bool>,
    params: Vec<(&'static str, &'static str, i64)>,
}

fn row_of<M: Audited>(s: &M::State, buffer: &mut Vec<i64>, all: usize, kept: &[usize], out: &mut Vec<i64>) {
    buffer.clear();
    M::values(s, buffer);
    let whole = buffer.len() == all;
    out.extend(kept.iter().map(|&k| if whole { buffer[k] } else { OPAQUE }));
    let done = (0..M::processes(s)).all(|pid| M::is_daemon(pid) || M::is_done(s, pid));
    out.push(i64::from(done));
}

/// `(0..n)` as every process set's `done()`, for the members that must finish.
fn finished_expr<M: Audited>(processes: usize) -> String {
    let mut sets: Vec<(String, bool)> = Vec::new();
    for pid in (0..processes).filter(|&p| !M::is_daemon(p)) {
        let name = M::process_name(pid);
        let set = (name.split('[').next().unwrap_or_default().to_string(), name.contains('['));
        if !sets.contains(&set) {
            sets.push(set);
        }
    }
    sets.iter()
        .map(|(set, indexed)| if *indexed { format!("forall p in {set} {{ p.done() }}") } else { format!("{set}[0].done()") })
        .collect::<Vec<_>>()
        .join(" && ")
}

pub(super) fn claims<M: Audited>(original: &Original<M::State>, gaps: &[(u32, Gap<M::State>)]) -> Vec<Claim>
where
    M::State: Send + Sync,
{
    let mut found = progress::<M>(original, gaps);
    let init = &original.states[0];
    let every = M::cells(init);
    let mut buffer = Vec::new();
    M::values(init, &mut buffer);
    if buffer.len() != every.len() {
        return found;
    }
    let all = every.len();
    let kept: Vec<usize> = (0..all).filter(|&k| buffer[k] != OPAQUE && every[k].nameable).collect();
    let mut cells: Vec<Cell> = kept.iter().map(|&k| every[k].clone()).collect();
    let finished = cells.len();
    cells.push(Cell { nameable: true, expr: finished_expr::<M>(original.processes), ty: "bool", of: String::new(), coded: false, member: None, element: None, what: What::Done });
    let stride = (original.states.len() * cells.len()).div_ceil(TABLE).max(1);
    let width = cells.len();
    let mut table = Table::new(cells, finished, M::params());
    let mut row = Vec::new();
    for s in original.states.iter().step_by(stride) {
        row.clear();
        row_of::<M>(s, &mut buffer, all, &kept, &mut row);
        table.push(&row);
    }
    table.few = table.columns.iter().map(|column| at_most_eight(column)).collect();

    let broken: Vec<(u32, Vec<i64>)> = gaps
        .iter()
        .filter(|(_, gap)| gap.lost.is_none())
        .map(|(number, gap)| {
            let mut rows = Vec::new();
            for s in gap.states.iter().take(GAP_STATES) {
                row_of::<M>(s, &mut buffer, all, &kept, &mut rows);
            }
            (*number, rows)
        })
        .collect();
    let named = |number: u32| {
        let gap = gaps.iter().find(|(n, _)| *n == number).map(|(_, gap)| gap);
        let odd = gap.map(|g| g.odd.as_slice()).unwrap_or_default();
        (0..table.width()).filter(|&c| odd.contains(&table.cells[c].expr)).collect::<Vec<_>>()
    };
    let named: Vec<Vec<usize>> = broken.iter().map(|(number, _)| named(*number)).collect();
    let mut round = 0;
    let rules = loop {
        let rules = super::in_parallel(broken.len(), || (), |(), k| {
            let rules = table.rules(&broken[k].1, &named[k]);
            if rules.is_empty() { table.pinned(&broken[k].1[..width.min(broken[k].1.len())], &named[k]).map(|rule| (PINNED, rule)).into_iter().collect() } else { rules }
        });
        round += 1;
        if stride == 1 || round > ROUNDS {
            break rules;
        }
        let mut open: Vec<&Rule> = rules.iter().flatten().map(|(_, rule)| rule).collect();
        let before = table.count;
        for s in &original.states {
            row.clear();
            row_of::<M>(s, &mut buffer, all, &kept, &mut row);
            let held = open.len();
            open.retain(|rule| rule.holds(&row));
            if open.len() < held {
                table.push(&row);
            }
        }
        if table.count == before {
            break rules;
        }
    };
    let catches = |rule: &Rule, rows: &[i64]| rows.chunks(width).any(|row| !rule.holds(row));
    let mut covered: HashSet<u32> = HashSet::new();
    let mut picked: Vec<(Rule, Vec<u32>)> = Vec::new();
    let mut spares: Vec<(Rule, Vec<u32>)> = Vec::new();
    for ((number, _), rules) in broken.iter().zip(&rules) {
        if covered.contains(number) {
            continue;
        }
        let best = rules
            .iter()
            .map(|(cost, rule)| {
                let breaks: Vec<u32> = broken.iter().filter(|(n, rows)| !covered.contains(n) && catches(rule, rows)).map(|(n, _)| *n).collect();
                (*cost - 2 * (breaks.len() as i64 - 1).min(4), rule, breaks)
            })
            .min_by_key(|(cost, _, _)| *cost);
        let here = gaps.iter().find(|(n, _)| n == number).and_then(|(_, gap)| gap.here.clone());
        if let (Some((line, holds)), true) = (here, best.as_ref().is_none_or(|(cost, _, _)| *cost > HERE)) {
            covered.insert(*number);
            found.push(Claim { kind: "assert".into(), name: line.to_string(), expr: holds, breaks: vec![*number], turn: "claim" });
            spares.extend(best.map(|(_, rule, _)| (rule.clone(), vec![*number])));
            continue;
        }
        if let Some((_, rule, breaks)) = best {
            covered.extend(&breaks);
            picked.push((rule.clone(), breaks));
        }
    }
    let exact = super::in_parallel(broken.len(), || (), |(), k| {
        let gap = gaps.iter().find(|(n, _)| *n == broken[k].0).map(|(_, gap)| gap)?;
        let ended = gap.ended.as_ref().and_then(|s| table.exact::<M>(s, original.ends(), true, &kept, &named[k]));
        let passed = gap.states.iter().take(TARGETS).find_map(|s| table.exact::<M>(s, original.states.iter(), false, &kept, &named[k]));
        let [mut few, mut many] = [Vec::new(), Vec::new()];
        for ([first, last], kind, always) in ended.map(|e| (e, "property", "always eventually ")).into_iter().chain(passed.map(|p| (p, "invariant", ""))) {
            few.push((kind, first.0, format!("{always}{}", first.1)));
            many.push((kind, last.0, format!("{always}{}", last.1)));
        }
        Some([few, many])
    });
    let first = picked.len();
    for (k, (rule, breaks)) in picked.into_iter().chain(spares).enumerate() {
        let expr = table.expr(&rule);
        found.push(Claim { kind: "invariant".into(), name: format!("suggested_{}", found.len() + 1), expr, breaks, turn: if k < first { "claim" } else { "spare" } });
    }
    for ((number, _), exact) in broken.iter().zip(exact) {
        let [few, many] = exact.unwrap_or_default();
        let first = if covered.contains(number) { "spare" } else { "claim" };
        for (turn, (kind, lines, expr)) in few.into_iter().map(|f| (first, f)).chain(many.into_iter().map(|m| ("last", m))) {
            let kind = if lines.is_empty() { kind.to_string() } else { format!("{kind}@{}", lines.join(",")) };
            found.push(Claim { kind, name: format!("suggested_{}", found.len() + 1), expr, breaks: vec![*number], turn });
        }
    }
    found
}

/// One property for each goal that a break loses.
fn progress<M: Audited>(original: &Original<M::State>, gaps: &[(u32, Gap<M::State>)]) -> Vec<Claim> {
    let mut found: Vec<(Goal, Vec<u32>)> = Vec::new();
    for (number, gap) in gaps {
        let Some(goal) = gap.lost else { continue };
        match found.iter_mut().find(|(g, _)| *g == goal) {
            Some((_, breaks)) => breaks.push(*number),
            None => found.push((goal, vec![*number])),
        }
    }
    let set = |pid: usize| M::process_name(pid).split('[').next().unwrap_or_default().to_string();
    found
        .into_iter()
        .enumerate()
        .map(|(k, (goal, breaks))| {
            let members: Vec<usize> = (0..original.processes).filter(|&p| goal.pid().is_some_and(|pid| set(p) == set(pid))).collect();
            let everyone = members.len() > 1 && members.iter().all(|&pid| original.seen.progress.contains(&goal.of(pid)));
            let expr = goal.expr::<M>();
            let (name, expr) = match (everyone, expr.split_once(']')) {
                (true, Some((_, rest))) => (format!("suggested_{} for i in 0..{}", k + 1, members.len()), format!("{}[i]{rest}", set(members[0]))),
                _ => (format!("suggested_{}", k + 1), expr),
            };
            Claim { kind: "property".into(), name, expr: format!("always eventually {expr}"), breaks, turn: "claim" }
        })
        .collect()
}

fn at_most_eight(column: &[i64]) -> bool {
    let mut values: Vec<i64> = Vec::new();
    column.iter().all(|v| {
        if !values.contains(v) {
            values.push(*v);
        }
        values.len() <= 8
    })
}

/// The rows of one block in which `test` holds.
fn bits(block: &[i64], test: impl Fn(i64) -> bool) -> u64 {
    block.iter().enumerate().fold(0, |set, (k, &v)| set | u64::from(test(v)) << k)
}

fn bits_of_two(a: &[i64], b: &[i64], test: impl Fn(i64, i64) -> bool) -> u64 {
    a.iter().zip(b).enumerate().fold(0, |set, (k, (&a, &b))| set | u64::from(test(a, b)) << k)
}

impl Table {
    fn new(cells: Vec<Cell>, finished: usize, params: Vec<(&'static str, &'static str, i64)>) -> Self {
        let columns = vec![Vec::new(); cells.len()];
        Table { cells, columns, count: 0, index: HashMap::new(), ranges: Mutex::default(), finished, few: Vec::new(), params }
    }

    /// Adds a row that the table does not have.
    fn push(&mut self, row: &[i64]) {
        let same = self.index.entry(super::hash_of(&row)).or_default();
        if same.iter().any(|&k| self.columns.iter().zip(row).all(|(column, v)| column[k as usize] == *v)) {
            return;
        }
        same.push(self.count as u32);
        self.columns.iter_mut().zip(row).for_each(|(column, v)| column.push(*v));
        self.count += 1;
        self.ranges.get_mut().unwrap_or_else(|e| e.into_inner()).clear();
    }

    fn width(&self) -> usize {
        self.cells.len()
    }

    fn blocks(&self) -> usize {
        self.count.div_ceil(64)
    }

    fn block(&self, c: usize, b: usize) -> &[i64] {
        &self.columns[c][b * 64..self.count.min(b * 64 + 64)]
    }

    /// The rows of block `b` in which all these facts hold.
    fn met(&self, when: &[(usize, i64)], b: usize) -> u64 {
        let all = !0 >> (64 - (self.count - b * 64).min(64));
        when.iter().fold(all, |set, &(c, v)| if set == 0 { 0 } else { set & bits(self.block(c, b), |x| x == v) })
    }

    /// The rows of block `b` in which the atom fails.
    fn fails(&self, atom: Atom, b: usize) -> u64 {
        let one = |c: usize| self.block(c, b);
        match atom {
            Atom::Is(c, v) => bits(one(c), |x| x != v),
            Atom::AtMost(c, v) => bits(one(c), |x| x > v),
            Atom::AtLeast(c, v) => bits(one(c), |x| x < v),
            Atom::Same(c, d) => bits_of_two(one(c), one(d), |x, y| x != y),
            Atom::Below(c, d) => bits_of_two(one(c), one(d), |x, y| x > y),
            Atom::Apart(c, d) => bits_of_two(one(c), one(d), |x, y| x == y),
        }
    }

    fn everywhere(&self, rule: &Rule) -> bool {
        (0..self.blocks()).all(|b| {
            let met = self.met(&rule.when, b);
            met == 0 || rule.then.is_some_and(|atom| met & self.fails(atom, b) == 0)
        })
    }

    /// The range of every cell in the rows of `set`, which are those where `when` holds.
    fn ranges(&self, when: &[(usize, i64)], set: &[u64]) -> Ranges {
        let known = |all: &HashMap<_, Ranges>| all.get(when).cloned();
        if let Some(ranges) = known(&self.ranges.lock().unwrap_or_else(|e| e.into_inner())) {
            return ranges;
        }
        let range = |c: usize| {
            let mut range = (i64::MAX, i64::MIN);
            for (b, &met) in set.iter().enumerate().filter(|(_, met)| **met != 0) {
                let block = self.block(c, b);
                if met == !0 {
                    range = block.iter().fold(range, |r, &v| (r.0.min(v), r.1.max(v)));
                    continue;
                }
                let mut left = met;
                while left != 0 {
                    let v = block[left.trailing_zeros() as usize];
                    range = (range.0.min(v), range.1.max(v));
                    left &= left - 1;
                }
            }
            range
        };
        let ranges = Arc::new(set.iter().any(|met| *met != 0).then(|| (0..self.width()).map(range).collect()));
        self.ranges.lock().unwrap_or_else(|e| e.into_inner()).insert(when.to_vec(), Arc::clone(&ranges));
        ranges
    }

    /// The cheapest rules that the original keeps and one of these states breaks.
    fn rules(&self, broken: &[i64], named: &[usize]) -> Vec<(i64, Rule)> {
        let width = self.width();
        let count = broken.len() / width;
        let ends = (1..count).filter(|k| broken[k * width + self.finished] == 1);
        let mut targets: Vec<usize> = (0..count.min(1)).chain(ends.take(TARGETS / 2)).chain(1..count.min(TARGETS)).collect();
        let mut seen = HashSet::new();
        targets.retain(|t| seen.insert(*t));
        targets.truncate(TARGETS);
        let mut best: Vec<(i64, Rule)> = Vec::new();
        for t in targets {
            let mut rules = self.against(&broken[t * width..(t + 1) * width]);
            for (cost, rule) in &mut rules {
                *cost -= if rule.cells().iter().any(|c| named.contains(c)) { NAMED } else { 0 };
                let owners: HashSet<_> = rule.cells().iter().filter(|c| named.contains(c)).filter_map(|&c| self.cells[c].member).collect();
                *cost -= if owners.len() > 1 { BETWEEN } else { 0 };
                *cost -= if matches!(rule.then, Some(Atom::Is(c, _)) if named.contains(&c)) { EXACT } else { 0 };
            }
            rules.sort_by_key(|(cost, _)| *cost);
            rules.truncate(KEPT);
            best.extend(rules);
        }
        let mut wider: Vec<(i64, Rule)> = best;
        wider.sort_by_key(|(cost, _)| *cost);
        let mut seen = HashSet::new();
        wider.retain(|(_, rule)| seen.insert(rule.clone()));
        wider.truncate(KEPT);
        wider
    }

    /// The fewest facts of one broken state that the original never has together, or what the last
    /// of them always is there when the others hold.
    fn pinned(&self, target: &[i64], named: &[usize]) -> Option<Rule> {
        let holds = |c: usize| target.get(c).is_some_and(|&v| v != OPAQUE && !self.cells[c].coded && (v == 1 || matches!(self.cells[c].what, What::Shared | What::Aux | What::Local)));
        let mut when: Vec<(usize, i64)> = (0..self.width()).filter(|&c| holds(c)).map(|c| (c, target[c])).collect();
        if !self.everywhere(&Rule { when: when.clone(), then: None }) {
            return None;
        }
        when.sort_by_key(|&(c, _)| (named.contains(&c), -self.cost(c), c));
        let mut at = 0;
        while at < when.len() {
            let fact = when.remove(at);
            if !self.everywhere(&Rule { when: when.clone(), then: None }) {
                when.insert(at, fact);
                at += 1;
            }
        }
        if when.len() > PINNED_FACTS {
            return None;
        }
        let numeric = |&(c, _): &(usize, i64)| matches!(self.cells[c].what, What::Shared | What::Aux | What::Local);
        let Some(last) = when.iter().rposition(numeric) else { return Some(Rule { when, then: None }) };
        let (c, v) = when.remove(last);
        let mut only: Option<i64> = None;
        for b in 0..self.blocks() {
            let met = self.met(&when, b);
            let block = self.block(c, b);
            if (0..block.len()).any(|k| met & (1 << k) != 0 && *only.get_or_insert(block[k]) != block[k]) {
                when.push((c, v));
                return Some(Rule { when, then: None });
            }
        }
        only.map(|v| Rule { when, then: Some(Atom::Is(c, v)) })
    }

    /// The fewest things about a state that none of the `others` has together, among them where each
    /// process stands and the text of values that have no number, and the lines that need a label for
    /// that. For when nothing shorter tells the two apart. The second is the same with much more of the
    /// state, as a claim about a local or a label adds states that the original did not have.
    fn exact<'s, M: Audited>(&self, s: &M::State, others: impl Iterator<Item = &'s M::State>, ended: bool, kept: &[usize], named: &[usize]) -> Option<[(Vec<String>, String); 2]>
    where
        M::State: 's,
    {
        let place = |s: &M::State, pid: usize| hash_with(0, |h| M::place(s, pid, h));
        let (all, mut buffer, mut row) = (M::cells(s).len(), Vec::new(), Vec::new());
        row_of::<M>(s, &mut buffer, all, kept, &mut row);
        let target = row.clone();
        let texts: HashMap<String, String> = M::describe(s).into_iter().map(|(key, text)| (key.trim_start_matches("aux ").to_string(), text)).collect();
        let mut stands: Vec<(usize, u64, Option<String>, String)> = Vec::new();
        for pid in (0..M::processes(s)).filter(|&pid| !ended && M::labels(s, pid) == 0 && !M::is_done(s, pid)) {
            let at = M::location(s, pid);
            let Some((line, source)) = at.strip_prefix("line ").and_then(|at| at.split_once(':')) else { continue };
            let state = if source.trim_start().starts_with("state ") { "s" } else { "" };
            let owner = super::owner::<M>(pid);
            let (expr, line) = match line.parse::<u32>() {
                _ if source.trim() == "start" => (format!("!{owner}started()"), None),
                Ok(line) => (format!("{owner}at(suggested_at_{line})"), Some(format!("{state}{line}"))),
                Err(_) => continue,
            };
            stands.push((pid, place(s, pid), line, expr));
        }
        let says = |c: usize| {
            let cell = self.cells.get(c)?;
            if !cell.coded {
                let truth = matches!(cell.what, What::Shared | What::Aux | What::Local) || target[c] == 1;
                return truth.then(|| match (cell.ty, target[c]) {
                    ("bool", 0) => format!("!({})", cell.expr),
                    ("bool", _) => format!("({})", cell.expr),
                    (ty, i64::MAX) => format!("{} == {ty}::MAX", cell.expr),
                    (_, v) => format!("{} == {v}", cell.expr),
                });
            }
            let key = cell.expr.trim_start_matches('*');
            let text = texts.get(key).or_else(|| texts.get(&key.replacen("[0]", "", 1)))?;
            Some(format!("format!(\"{{:?}}\", {}) == {text:?}", cell.expr))
        };
        let mut values: Vec<(usize, String)> = (0..self.width()).filter(|&c| target[c] != OPAQUE).filter_map(|c| Some((c, says(c)?))).collect();
        values.sort_by_key(|&(c, _)| (self.cells[c].coded, !named.contains(&c), self.cost(c), c));
        let count = stands.len() + values.len();
        let mut apart = HashSet::new();
        for other in others {
            let mut set = vec![0u64; count.div_ceil(64).max(1)];
            row.clear();
            row_of::<M>(other, &mut buffer, all, kept, &mut row);
            let wrong = stands.iter().map(|&(pid, at, _, _)| place(other, pid) != at).chain(values.iter().map(|&(c, _)| row[c] != target[c]));
            wrong.enumerate().filter(|(_, wrong)| *wrong).for_each(|(f, _)| set[f / 64] |= 1 << (f % 64));
            apart.insert(set);
            if apart.len() > COMPARED {
                return None;
            }
        }
        let mut few = telling(&apart, count);
        if few.is_empty() || few.len() > EXACT_FACTS {
            return None;
        }
        // The program with a claim about a local has states between two steps of its process that it
        // had not before, so the claim says where the process stands. An end has no next step.
        for pid in (0..M::processes(s)).filter(|_| !ended) {
            let owner = super::owner::<M>(pid);
            let own = |c: usize, what: &[What]| self.cells[c].of.starts_with(&owner) && what.contains(&self.cells[c].what);
            if few.iter().any(|&f| f >= stands.len() && own(values[f - stands.len()].0, &[What::Local])) {
                let stand = stands.iter().position(|&(at, _, _, _)| at == pid);
                let label = values.iter().position(|&(c, _)| own(c, &[What::Label, What::Done])).map(|k| stands.len() + k);
                few.extend(stand.or(label).filter(|f| !few.contains(f)));
            }
        }
        let text = |facts: &[usize]| {
            let mut lines: Vec<String> = facts.iter().filter_map(|&f| stands.get(f)?.2.clone()).collect();
            lines.sort_unstable();
            lines.dedup();
            let facts: Vec<&str> = facts.iter().map(|&f| stands.get(f).map_or_else(|| values[f - stands.len()].1.as_str(), |s| s.3.as_str())).collect();
            (lines, format!("!({})", facts.join(" && ")))
        };
        let mut many = few.clone();
        let mut more: Vec<usize> = (0..count).filter(|f| !few.contains(f)).collect();
        more.sort_by_key(|&f| f >= stands.len() && !named.contains(&values[f - stands.len()].0));
        many.extend(more.into_iter().take(MANY_FACTS.saturating_sub(few.len())));
        Some([text(&few), text(&many)])
    }

    fn cost(&self, c: usize) -> i64 {
        match self.cells[c].what {
            What::Label | What::Done => 0,
            What::Shared | What::Aux => 1,
            What::Local => 3,
        }
    }

    fn constant(value: i64) -> i64 {
        if matches!(value, 0 | 1) { 0 } else { 2 }
    }

    fn against(&self, target: &[i64]) -> Vec<(i64, Rule)> {
        let mut found = Vec::new();
        let numeric = |c: usize| matches!(self.cells[c].what, What::Shared | What::Aux | What::Local);
        let mut facts: Vec<(usize, i64)> = (0..self.width())
            .filter(|&c| target[c] != OPAQUE && !self.cells[c].coded && if numeric(c) { self.few[c] } else { target[c] == 1 })
            .map(|c| (c, target[c]))
            .collect();
        facts.sort_by_key(|&(c, v)| (if c == self.finished { -1 } else { self.cost(c) + Self::constant(v) }, c));
        facts.truncate(FACTS);
        let rows_of = |when: &[(usize, i64)]| -> Vec<u64> { (0..self.blocks()).map(|b| self.met(when, b)).collect() };
        let sets: Vec<Vec<u64>> = facts.iter().map(|fact| rows_of(&[*fact])).collect();
        let price = |(c, v): (usize, i64)| self.cost(c) + if numeric(c) { 1 + Self::constant(v) } else { 0 };
        for (i, &fact) in facts.iter().enumerate() {
            if sets[i].iter().all(|w| *w == 0) {
                found.push((2 + 2 * price(fact), Rule { when: vec![fact], then: None }));
                continue;
            }
            for (j, &other) in facts.iter().enumerate().skip(i + 1) {
                if sets[j].iter().any(|w| *w != 0) && sets[i].iter().zip(&sets[j]).all(|(a, b)| a & b == 0) {
                    let values = i64::from(numeric(fact.0)) + i64::from(numeric(other.0));
                    found.push((2 + 2 * values + price(fact) + price(other), Rule { when: vec![fact, other], then: None }));
                }
            }
        }

        let values: Vec<usize> = (0..self.width()).filter(|&c| numeric(c) && target[c] != OPAQUE).collect();
        let whole = |c: usize| self.cells[c].expr == self.cells[c].of;
        let mut pairs: Vec<Atom> = Vec::new();
        for &c in &values {
            for &d in &values {
                let alike = c != d && self.cells[c].ty == self.cells[d].ty && self.cells[c].ty != "bool";
                if alike && target[c] != target[d] && c < d {
                    pairs.push(Atom::Same(c, d));
                }
                if alike && !self.cells[c].coded && target[c] > target[d] {
                    pairs.push(Atom::Below(c, d));
                }
                let others = self.cells[c].member.zip(self.cells[d].member).is_some_and(|(a, b)| a != b);
                if alike && c < d && others && whole(c) && whole(d) && target[c] == target[d] {
                    pairs.push(Atom::Apart(c, d));
                }
            }
        }
        pairs.sort_by_key(|a| a.cells().iter().map(|&c| self.cost(c)).sum::<i64>());
        pairs.truncate(PAIRS);
        let stands = |g: usize| self.cells[facts[g].0].member.filter(|_| !numeric(facts[g].0));
        let singles = facts.len().min(GUARDS);
        let two = (0..facts.len()).flat_map(|a| (a + 1..facts.len()).map(move |b| [a, b]));
        let two = two.filter(|[a, b]| stands(*a).zip(stands(*b)).is_some_and(|(a, b)| a != b)).take(GUARDS);
        let guards = std::iter::once(Vec::new()).chain((0..singles).map(|g| vec![g])).chain(two.map(|pair| pair.to_vec()));
        let guards: Vec<(Facts, Vec<u64>)> = guards
            .map(|guard| {
                let when: Facts = guard.iter().map(|&g| facts[g]).collect();
                let set = match guard[..] {
                    [] => rows_of(&[]),
                    [g] => sets[g].clone(),
                    _ => (0..self.blocks()).map(|b| guard.iter().fold(!0, |set, &g| set & sets[g][b])).collect(),
                };
                (when, set)
            })
            .collect();
        let mut alive: Vec<Vec<Atom>> = vec![Vec::new(); guards.len()];
        for &pair in &pairs {
            let mut kept: Vec<usize> = (0..guards.len()).collect();
            for b in 0..self.blocks() {
                let fails = self.fails(pair, b);
                kept.retain(|&g| guards[g].1[b] & fails == 0);
                if kept.is_empty() {
                    break;
                }
            }
            kept.into_iter().for_each(|g| alive[g].push(pair));
        }
        for ((when, set), alive) in guards.into_iter().zip(alive) {
            let paid = when.iter().map(|&f| 1 + price(f)).sum::<i64>();
            let ranges = self.ranges(&when, &set);
            let Some(ranges) = &*ranges else { continue };
            for (&c, (low, high)) in values.iter().map(|c| (c, ranges[*c])).filter(|(&c, _)| !self.cells[c].coded) {
                let v = target[c];
                let (atom, constant) = if low == high && v != low {
                    (Atom::Is(c, low), 1 + Self::constant(low))
                } else if v > high {
                    (Atom::AtMost(c, high), 4 + Self::constant(high))
                } else if v < low {
                    (Atom::AtLeast(c, low), 4 + Self::constant(low))
                } else {
                    continue;
                };
                found.push((2 + paid + self.cost(c) + constant, Rule { when: when.clone(), then: Some(atom) }));
            }
            for atom in alive {
                let cells = atom.cells();
                let array = |c: usize| self.cells[c].element.and(self.cells[c].expr.split_once('[')).map(|(name, _)| name);
                let elements = array(cells[0]).is_some_and(|a| array(cells[1]) == Some(a));
                let twins = self.cells[cells[0]].member.is_some_and(|(_, m)| self.sibling(cells[1], m) == Some(cells[0]));
                let asked = self.cells[cells[0]].coded && self.cells.iter().any(|c| c.of == self.cells[cells[0]].of && !c.coded);
                let cost = if asked { VAGUE } else { 0 } + cells.iter().map(|&c| self.cost(c)).sum::<i64>() + if elements || matches!(atom, Atom::Apart(..)) && !twins { 4 } else { 0 };
                found.push((2 + paid + cost, Rule { when: when.clone(), then: Some(atom) }));
            }
        }
        found
    }

    /// The rule for every member of the one process set it speaks of, when it holds for each.
    fn for_all(&self, rule: &Rule) -> Option<(usize, usize)> {
        let cells = rule.cells();
        let members: HashSet<(usize, usize)> = cells.iter().filter_map(|&c| self.cells[c].member).collect();
        let [&(set, member)] = members.iter().collect::<Vec<_>>()[..] else { return None };
        if cells.iter().any(|&c| self.cells[c].element.is_some_and(|e| e != member)) {
            return None;
        }
        let count = self.cells.iter().filter_map(|c| c.member).filter(|m| m.0 == set).map(|m| m.1 + 1).max()?;
        let holds = (0..count).all(|k| {
            let to = |c: usize| self.sibling(c, k);
            let when: Option<Vec<(usize, i64)>> = rule.when.iter().map(|&(c, v)| Some((to(c)?, v))).collect();
            let then = match rule.then {
                Some(atom) => atom.moved(&to).map(Some),
                None => Some(None),
            };
            when.zip(then).is_some_and(|(when, then)| self.everywhere(&Rule { when, then }))
        });
        (count > 1 && holds).then_some((member, count))
    }

    /// The two members of one process set that the rule speaks of, and how many there are, when it
    /// holds for each two of more than two.
    fn for_pairs(&self, rule: &Rule) -> Option<(usize, usize, usize)> {
        let cells = rule.cells();
        let mut members: Vec<(usize, usize)> = cells.iter().filter_map(|&c| self.cells[c].member).collect();
        members.sort_unstable();
        members.dedup();
        let [(set, a), (other, b)] = members[..] else { return None };
        if set != other || cells.iter().any(|&c| self.cells[c].element.is_some()) {
            return None;
        }
        let count = self.cells.iter().filter_map(|c| c.member).filter(|m| m.0 == set).map(|m| m.1 + 1).max()?;
        let holds = (0..count * count).filter(|k| k / count != k % count).all(|k| {
            let to = |c: usize| match self.cells[c].member {
                Some((_, m)) => self.sibling(c, if m == a { k / count } else { k % count }),
                None => Some(c),
            };
            let when: Option<Vec<(usize, i64)>> = rule.when.iter().map(|&(c, v)| Some((to(c)?, v))).collect();
            let then = match rule.then {
                Some(atom) => atom.moved(&to).map(Some),
                None => Some(None),
            };
            when.zip(then).is_some_and(|(when, then)| self.everywhere(&Rule { when, then }))
        });
        (count > 2 && holds).then_some((a, b, count))
    }

    /// The same local, label or element for member `k`.
    fn sibling(&self, c: usize, k: usize) -> Option<usize> {
        let cell = &self.cells[c];
        let from = match (cell.member, cell.element) {
            (Some((_, m)), _) | (None, Some(m)) => m,
            (None, None) => return Some(c),
        };
        let wanted = cell.expr.replacen(&format!("[{from}]"), &format!("[{k}]"), 1);
        self.cells.iter().position(|other| other.expr == wanted)
    }

    fn expr(&self, rule: &Rule) -> String {
        if let Rule { when, then: Some(Atom::Is(c, 0)) } = rule {
            if self.cells[*c].ty == "bool" && !when.is_empty() {
                return self.expr(&Rule { when: when.iter().copied().chain([(*c, 1)]).collect(), then: None });
            }
        }
        let all = self.for_all(rule);
        let pairs = self.for_pairs(rule);
        let name = |c: usize| {
            let cell = &self.cells[c];
            if let (Some((a, _, _)), Some((_, m))) = (pairs, cell.member) {
                return cell.expr.replacen(&format!("[{m}]"), if m == a { "[i]" } else { "[j]" }, 1);
            }
            match all {
                Some((member, _)) if cell.member.is_some() || cell.element.is_some() => {
                    cell.expr.replacen(&format!("[{member}]"), "[i]", 1)
                }
                _ => cell.expr.clone(),
            }
        };
        let value = |c: usize, v: i64| {
            let ty = self.cells[c].ty;
            let param = self.params.iter().find(|(_, t, p)| *p == v && *t == ty && v > 2);
            match param {
                Some((name, _, _)) => (*name).to_string(),
                None if v == i64::MAX => format!("{ty}::MAX"),
                None => v.to_string(),
            }
        };
        let is = |c: usize, v: i64, number: &str| match (self.cells[c].ty, v) {
            ("bool", 0) => format!("!({})", name(c)),
            ("bool", _) => name(c),
            _ => format!("{} == {number}", name(c)),
        };
        let when: Vec<String> = rule.when.iter().map(|&(c, v)| is(c, v, &v.to_string())).collect();
        let then = rule.then.map(|atom| match atom {
            Atom::Is(c, v) => is(c, v, &value(c, v)),
            Atom::AtMost(c, v) => format!("{} <= {}", name(c), value(c, v)),
            Atom::AtLeast(c, v) => format!("{} >= {}", name(c), value(c, v)),
            Atom::Same(c, d) => format!("{} == {}", name(c), name(d)),
            Atom::Below(c, d) => format!("{} <= {}", name(c), name(d)),
            Atom::Apart(c, d) => format!("{} != {}", name(c), name(d)),
        });
        let text = match (when.is_empty(), then) {
            (true, Some(then)) => then,
            (false, Some(then)) => format!("!({}) || {then}", when.join(" && ")),
            (_, None) => match &rule.when[..] {
                [(c, v)] if self.cells[*c].ty != "bool" => format!("{} != {v}", name(*c)),
                _ => format!("!({})", when.join(" && ")),
            },
        };
        if let Some((_, _, count)) = pairs {
            return format!("forall i in 0..{count} {{ forall j in 0..{count} {{ i == j || {text} }} }}");
        }
        match all {
            Some((_, count)) => format!("forall i in 0..{count} {{ {text} }}"),
            None => text,
        }
    }
}
