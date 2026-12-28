//! Finds a few helper facts, among all that a search kept, that prove the claims on their own.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use super::super::eval::Kind;
use super::super::facts::Fact;
use super::super::infer::{parts, Case, Search};
use super::super::solver::{Halt, Meter, Solver, Verdict};
use super::super::term::T;
use super::clause::merged;
use super::stuck::shrink;
use super::written::{self, Names};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Item {
    Fact(usize),
    Goal(usize),
}

/// One step of the proof, and the items that it rests on.
struct Need<'k> {
    /// What the step shows, or nothing for the absence of an overflow or panic.
    owner: Option<Item>,
    /// Which case it is, counted from the initial states.
    place: usize,
    case: &'k Case,
    base: Vec<T>,
    shown: Vec<T>,
    used: BTreeSet<Item>,
}

pub struct Kept<'k> {
    pub start: &'k Case,
    pub cases: &'k [Case],
    pub pool: &'k [Fact],
    pub alive: &'k [bool],
    pub proving: &'k [bool],
    pub open: &'k BTreeSet<(u32, Kind)>,
    /// What finding a few may cost. It takes nothing from the search, and the proof stands without it.
    pub meter: &'k Meter,
}

/// The facts of a proof, as the source writes them.
#[derive(Clone, Debug, Default)]
pub struct Written {
    /// Those that each claim needs, by the claim's place among the goals. Nothing if the meter ended
    /// the search for them at once.
    pub few: Option<BTreeMap<usize, Vec<String>>>,
    /// Every one, the shortest first.
    pub all: Vec<String>,
    /// Those of the search that all claims need together.
    pub chosen: Vec<Fact>,
    /// A claim whose proof needs a fact that the source cannot state, and what that fact is about.
    pub unsaid: Option<(String, String)>,
}

impl Kept<'_> {
    fn all(&self) -> impl Iterator<Item = &Case> {
        [self.start].into_iter().chain(self.cases)
    }
}

/// The facts that each claim needs. Where the meter ends the search early, more than it needs.
pub fn facts(search: &mut Search<'_, '_>, names: &Names, kept: &Kept<'_>) -> Result<Written, Halt> {
    let claims: Vec<usize> = (0..search.goals.len())
        .filter(|g| !search.goals[*g].helper)
        .collect();
    let mut text: BTreeMap<Item, String> = BTreeMap::new();
    for (k, fact) in kept.pool.iter().enumerate().filter(|(k, _)| kept.alive[*k]) {
        text.extend(
            written::fact(&search.terms, search.system, names, fact).map(|t| (Item::Fact(k), t)),
        );
    }
    for (g, goal) in search
        .goals
        .iter()
        .enumerate()
        .filter(|(g, goal)| kept.proving[*g] && goal.helper)
    {
        text.insert(Item::Goal(g), goal.name.to_owned());
    }
    let wanted: BTreeSet<Item> = claims.iter().map(|g| Item::Goal(*g)).collect();
    let every: BTreeSet<Item> = text.keys().copied().chain(wanted.iter().copied()).collect();
    let mut z3 = search.solver()?;
    let mut all: Vec<String> = text
        .values()
        .cloned()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    all.sort_by_key(String::len);
    let mut unsaid = None;
    let mut needs = match grown(search, &mut z3, kept, &every, &wanted, &text, &mut unsaid) {
        Ok(needs) => needs,
        Err(Halt::Clock) => return Err(Halt::Clock),
        Err(_) => {
            return Ok(Written {
                all,
                unsaid,
                ..Written::default()
            })
        }
    };
    let whole = |needs: &[Need<'_>]| {
        let places = needs
            .iter()
            .filter(|n| n.owner.is_none())
            .flat_map(|n| &n.used);
        reached(needs, wanted.iter().chain(places).copied().collect())
    };
    let mut few = whole(&needs);
    let mut order: Vec<Item> = few
        .iter()
        .copied()
        .filter(|i| text.contains_key(i))
        .collect();
    order.sort_by_key(|i| (std::cmp::Reverse(text[i].len()), *i));
    for item in order {
        if !few.contains(&item) {
            continue;
        }
        let changed = match without(search, &mut z3, kept.meter, &needs, &few, item, &text) {
            Ok(changed) => changed,
            Err(Halt::Clock) => return Err(Halt::Clock),
            Err(_) => break,
        };
        if let Some(changed) = changed {
            for (n, used) in changed {
                needs[n].used = used;
            }
            few = whole(&needs);
            needs.retain(|n| n.owner.is_none_or(|o| few.contains(&o)));
        }
    }
    search.solvers.lock().unwrap().push(z3);
    let mut out: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    for g in claims {
        let mine = reached(&needs, BTreeSet::from([Item::Goal(g)]));
        out.insert(
            g,
            mine.iter().filter_map(|i| text.get(i).cloned()).collect(),
        );
    }
    let named: BTreeSet<&String> = out.values().flatten().collect();
    let loose: Vec<String> = few
        .iter()
        .filter_map(|i| text.get(i))
        .filter(|t| !named.contains(t))
        .cloned()
        .collect();
    if let Some(first) = out.values_mut().next() {
        first.extend(loose);
    }
    let chosen = few
        .iter()
        .filter_map(|i| {
            if let Item::Fact(k) = i {
                Some(kept.pool[*k].clone())
            } else {
                None
            }
        })
        .collect();
    Ok(Written {
        few: Some(
            out.into_iter()
                .map(|(g, facts)| (g, merged(facts)))
                .collect(),
        ),
        all,
        chosen,
        unsaid: None,
    })
}

/// What each step rests on once `item` is gone, and with it every fact that cannot stand without
/// it. Nothing if a claim falls too.
fn without(
    search: &Search<'_, '_>,
    z3: &mut Solver,
    meter: &Meter,
    needs: &[Need<'_>],
    few: &BTreeSet<Item>,
    item: Item,
    text: &BTreeMap<Item, String>,
) -> Result<Option<BTreeMap<usize, BTreeSet<Item>>>, Halt> {
    let mut gone = BTreeSet::from([item]);
    let mut left = few.clone();
    left.remove(&item);
    let mut changed: BTreeMap<usize, BTreeSet<Item>> = BTreeMap::new();
    loop {
        let shaken = needs.iter().enumerate().find(|(n, need)| {
            need.owner.is_none_or(|o| !gone.contains(&o))
                && !changed.get(n).unwrap_or(&need.used).is_disjoint(&gone)
        });
        let Some((n, need)) = shaken else {
            return Ok(Some(changed));
        };
        match (
            support(
                search,
                z3,
                meter,
                need,
                &left,
                &Cost {
                    needed: &left,
                    text,
                },
            )?,
            need.owner,
        ) {
            (Some(used), _) => drop(changed.insert(n, used)),
            (None, Some(fact)) if text.contains_key(&fact) => {
                gone.insert(fact);
                left.remove(&fact);
            }
            (None, _) => return Ok(None),
        }
    }
}

/// `items` and everything that their steps rest on.
fn reached(needs: &[Need<'_>], mut items: BTreeSet<Item>) -> BTreeSet<Item> {
    let mut left: Vec<Item> = items.iter().copied().collect();
    while let Some(item) = left.pop() {
        for used in needs
            .iter()
            .filter(|n| n.owner == Some(item))
            .flat_map(|n| &n.used)
        {
            if items.insert(*used) {
                left.push(*used);
            }
        }
    }
    items
}

/// The steps that prove `wanted`, every item they rest on, and the absence of each overflow and
/// panic that all of `from` rules out.
fn grown<'k>(
    search: &Search<'_, '_>,
    z3: &mut Solver,
    kept: &'k Kept<'k>,
    from: &BTreeSet<Item>,
    wanted: &BTreeSet<Item>,
    text: &BTreeMap<Item, String>,
    unsaid: &mut Option<(String, String)>,
) -> Result<Vec<Need<'k>>, Halt> {
    let system = search.system;
    let mut needed = wanted.clone();
    let mut needs = Vec::new();
    let mut add = |needed: &mut BTreeSet<Item>, mut need: Need<'k>| -> Result<(), Halt> {
        let used = match known(search, &need, from, &Cost { needed, text }) {
            Some(used) => Some(core(search, z3, kept.meter, &need, &used)?.unwrap_or(used)),
            None => support(search, z3, kept.meter, &need, from, &Cost { needed, text })?,
        };
        let Some(used) = used else {
            let whole: BTreeSet<Item> = (0..kept.pool.len())
                .filter(|k| kept.alive[*k])
                .map(Item::Fact)
                .chain(from.iter().copied())
                .collect();
            let used = support(
                search,
                z3,
                kept.meter,
                &need,
                &whole,
                &Cost { needed, text },
            )?
            .unwrap_or_default();
            let about = used.iter().find_map(|i| {
                if let Item::Fact(k) = i {
                    (!text.contains_key(i)).then_some(&kept.pool[*k])
                } else {
                    None
                }
            });
            let claim = wanted.iter().find(|w| {
                need.owner
                    .is_none_or(|o| reached(&needs, BTreeSet::from([**w])).contains(&o))
            });
            if let (Some(fact), Some(Item::Goal(g))) = (about, claim) {
                *unsaid = Some((
                    search.goals[*g].name.to_owned(),
                    written::subject(system, fact),
                ));
            }
            return Err(Halt::Failed("z3 did not repeat a step of the proof".into()));
        };
        need.used = used;
        needed.extend(need.used.iter().copied());
        needs.push(need);
        Ok(())
    };
    let steps = system
        .transitions
        .iter()
        .map(|s| (s.when.as_slice(), s.sites.as_slice()));
    for (place, (case, (when, sites))) in kept
        .all()
        .zip(
            [(system.starts.as_slice(), &[][..])]
                .into_iter()
                .chain(steps),
        )
        .enumerate()
    {
        for site in sites
            .iter()
            .chain(&case.spilled)
            .filter(|s| !kept.open.contains(&(s.line, s.kind)))
        {
            let base = when
                .iter()
                .chain(&system.shape)
                .chain(&case.network)
                .copied()
                .collect();
            add(
                &mut needed,
                Need {
                    owner: None,
                    place,
                    case,
                    base,
                    shown: vec![site.when],
                    used: BTreeSet::new(),
                },
            )?;
        }
    }
    let mut done: BTreeSet<Item> = BTreeSet::new();
    loop {
        let fresh: Vec<Item> = needed.difference(&done).copied().collect();
        if fresh.is_empty() {
            return Ok(needs);
        }
        for (place, case) in kept.all().enumerate() {
            for item in &fresh {
                let lens = if let Item::Goal(g) = item {
                    case.lens(*g)
                } else {
                    None
                };
                let mut shown: Vec<T> = match (item, lens) {
                    (Item::Fact(k), _) => case.after[*k].clone().unwrap_or_default(),
                    (Item::Goal(_), Some(lens)) => lens.claim.into_iter().collect(),
                    (Item::Goal(g), None) => case.claims[*g].into_iter().collect(),
                };
                shown.retain(|t| search.terms.as_bool(*t) != Some(true));
                if !shown.is_empty() {
                    add(
                        &mut needed,
                        Need {
                            owner: Some(*item),
                            place,
                            case,
                            base: case
                                .given
                                .iter()
                                .chain(lens.map_or(&case.network, |l| &l.network))
                                .copied()
                                .collect(),
                            shown,
                            used: BTreeSet::new(),
                        },
                    )?;
                }
            }
        }
        done.extend(fresh);
    }
}

/// What a step may assume of `from`: that it held before, and for a claim that the facts hold after.
fn assumed(search: &Search<'_, '_>, need: &Need<'_>, from: &BTreeSet<Item>) -> Vec<(Item, T)> {
    let case = need.case;
    let mut out: Vec<(Item, T)> = Vec::new();
    let claim = matches!(need.owner, Some(Item::Goal(_)));
    if let Some((g, lens)) = need.owner.and_then(|o| {
        if let Item::Goal(g) = o {
            Some((g, case.lens(g)?))
        } else {
            None
        }
    }) {
        for item in from {
            match item {
                Item::Fact(k) => match lens.said.iter().find(|(said, _)| said == k) {
                    Some((_, all)) => out.extend(all.iter().map(|t| (*item, *t))),
                    None => out.extend(
                        case.before[*k]
                            .iter()
                            .chain(&case.after[*k])
                            .flatten()
                            .map(|t| (*item, *t)),
                    ),
                },
                Item::Goal(h) => out.extend(
                    lens.known[*h]
                        .iter()
                        .chain(lens.stated.get(*h).filter(|_| *h < g).into_iter().flatten())
                        .map(|t| (*item, *t)),
                ),
            }
        }
        out.retain(|(_, t)| search.terms.as_bool(*t) != Some(true));
        return out;
    }
    let told = matches!(need.owner, Some(Item::Goal(g)) if case.tallies[g].is_none());
    for item in from {
        match item {
            Item::Fact(k) => {
                out.extend(case.before[*k].iter().flatten().map(|t| (*item, *t)));
                if claim {
                    out.extend(case.says(*k).iter().map(|t| (*item, *t)));
                }
            }
            Item::Goal(g) => {
                out.extend(case.known[*g].map(|t| (*item, t)));
                out.extend(case.tallies[*g].filter(|_| told).map(|t| (*item, t)));
            }
        }
    }
    out.retain(|(_, t)| search.terms.as_bool(*t) != Some(true));
    out
}

/// The items that the search itself found enough for `need`, if it says so.
fn known(
    search: &Search<'_, '_>,
    need: &Need<'_>,
    from: &BTreeSet<Item>,
    cost: &Cost<'_>,
) -> Option<BTreeSet<Item>> {
    let Some(Item::Goal(g)) = need.owner else {
        return None;
    };
    let given: HashSet<T> = parts(&search.terms, &need.base).into_iter().collect();
    let mut holders: BTreeMap<T, Vec<Item>> = BTreeMap::new();
    for (item, t) in assumed(search, need, from) {
        for part in parts(&search.terms, &[t]) {
            holders.entry(part).or_default().push(item);
        }
    }
    let mut out = BTreeSet::new();
    for t in search
        .rested
        .get(&(need.place, g))?
        .iter()
        .filter(|t| !given.contains(t))
    {
        let holders = holders.get(t)?;
        if !holders.iter().any(|i| out.contains(i)) {
            out.extend(holders.iter().copied().min_by_key(|i| cost.of(*i)));
        }
    }
    Some(out)
}

/// Those of `among` that the solver says it used to prove `need`, or nothing if it does not say.
fn core(
    search: &Search<'_, '_>,
    z3: &mut Solver,
    meter: &Meter,
    need: &Need<'_>,
    among: &BTreeSet<Item>,
) -> Result<Option<BTreeSet<Item>>, Halt> {
    let terms = &search.terms;
    let from = assumed(search, need, among);
    let hold = need.owner.is_some();
    let (mut declared, mut text) = (
        HashSet::new(),
        String::from(
            "(set-option :produce-unsat-cores true)\n(set-option :smt.core.minimize true)\n",
        ),
    );
    for t in need
        .base
        .iter()
        .chain(from.iter().map(|(_, t)| t))
        .chain(&need.shown)
    {
        terms.declare(*t, &mut declared, &mut text);
    }
    for t in &need.base {
        text.push_str(&format!("(assert {})\n", terms.text(*t)));
    }
    for (n, (_, t)) in from.iter().enumerate() {
        text.push_str(&format!("(assert (! {} :named h{n}))\n", terms.text(*t)));
    }
    let parts: Vec<String> = need
        .shown
        .iter()
        .map(|t| {
            if hold {
                format!("(not {})", terms.text(*t))
            } else {
                terms.text(*t)
            }
        })
        .collect();
    text.push_str(&format!("(assert (or false {}))\n", parts.join(" ")));
    z3.reset()?;
    z3.send(&text)?;
    if z3.check(meter)? != Verdict::Unsat {
        return Ok(None);
    }
    Ok(z3.core()?.map(|names| {
        names
            .into_iter()
            .filter_map(|n| from.get(n))
            .map(|(i, _)| *i)
            .collect()
    }))
}

/// A few items of `among` that prove `need`, or nothing if all of them do not.
///
/// Each state that still breaks the goal asks for one more item that rules it out. An item that
/// other steps need already comes first, then the one that is shortest to read.
fn support(
    search: &Search<'_, '_>,
    z3: &mut Solver,
    meter: &Meter,
    need: &Need<'_>,
    among: &BTreeSet<Item>,
    cost: &Cost<'_>,
) -> Result<Option<BTreeSet<Item>>, Halt> {
    if !search.system.world.mail.families.is_empty() {
        if let Some(used) = core(search, z3, meter, need, among)? {
            return Ok(Some(used));
        }
    }
    let terms = &search.terms;
    let from = assumed(search, need, among);
    let hold = need.owner.is_some();
    let mut declared = HashSet::new();
    let mut text = String::new();
    for t in need
        .base
        .iter()
        .chain(from.iter().map(|(_, t)| t))
        .chain(&need.shown)
    {
        terms.declare(*t, &mut declared, &mut text);
    }
    for t in &need.base {
        text.push_str(&format!("(assert {})\n", terms.text(*t)));
    }
    let parts: Vec<String> = need
        .shown
        .iter()
        .map(|t| {
            if hold {
                format!("(not {})", terms.text(*t))
            } else {
                terms.text(*t)
            }
        })
        .collect();
    text.push_str(&format!("(assert (or false {}))\n", parts.join(" ")));
    z3.reset()?;
    z3.send(&text)?;
    let assert = |some: &BTreeSet<Item>| -> String {
        from.iter()
            .filter(|(i, _)| some.contains(i))
            .map(|(_, t)| format!("(assert {})\n", terms.text(*t)))
            .collect()
    };
    let mut used: BTreeSet<Item> = BTreeSet::new();
    loop {
        z3.send(&format!("(push)\n{}", assert(&used)))?;
        let verdict = z3.check(meter)?;
        let next = match verdict {
            Verdict::Unsat => None,
            Verdict::Sat => {
                let left: Vec<&(Item, T)> =
                    from.iter().filter(|(i, _)| !used.contains(i)).collect();
                let values =
                    z3.values(&left.iter().map(|(_, t)| terms.text(*t)).collect::<Vec<_>>())?;
                let broken = left
                    .iter()
                    .zip(&values)
                    .filter(|(_, v)| *v == "false")
                    .map(|((i, _), _)| *i);
                Some(broken.min_by_key(|i| cost.of(*i)))
            }
            Verdict::Unknown => Some(
                from.iter()
                    .map(|(i, _)| *i)
                    .filter(|i| !used.contains(i))
                    .min_by_key(|i| cost.of(*i)),
            ),
        };
        z3.send("(pop)\n")?;
        match next {
            None => break,
            Some(Some(item)) => drop(used.insert(item)),
            Some(None) => return Ok(None),
        }
    }
    if used.len() < 2 {
        return Ok(Some(used));
    }
    let mut order: Vec<Item> = used.into_iter().collect();
    order.sort_by_key(|i| std::cmp::Reverse(cost.of(*i)));
    let kept = shrink(order, |some| {
        let some = some.iter().map(|i| **i).collect();
        z3.send(&format!("(push)\n{}", assert(&some)))?;
        let verdict = z3.check(meter)?;
        z3.send("(pop)\n")?;
        Ok(verdict == Verdict::Unsat)
    })?;
    Ok(kept.map(|k| k.into_iter().collect()))
}

/// What an item costs a proof that has `needed` already.
struct Cost<'c> {
    needed: &'c BTreeSet<Item>,
    text: &'c BTreeMap<Item, String>,
}

impl Cost<'_> {
    fn of(&self, item: Item) -> (bool, usize, Item) {
        (
            !self.needed.contains(&item),
            self.text.get(&item).map_or(0, String::len),
            item,
        )
    }
}
