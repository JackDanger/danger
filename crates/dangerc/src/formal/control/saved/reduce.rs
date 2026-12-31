//! Finds a few helper facts, among all that a search kept, that prove the claims on their own.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

use super::super::eval::Kind;
use super::super::facts::Fact;
use super::super::infer::{parts, Case, Search};
use super::super::solver::{Halt, Meter, Solver, Verdict};
use super::super::term::{Set, Terms, T};
use super::clause::merged;
use super::stuck::shrink;
use super::written::{self, Names};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Item {
    Fact(usize),
    Goal(usize),
    /// What holds of the counts at a step, by the step's place and its own among those: the step shows
    /// it from the rest, as it does a fact.
    Count(usize, usize),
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

impl Need<'_> {
    /// Whether `shown` is to hold, and not to be ruled out.
    fn holds(&self) -> bool {
        !matches!(self.owner, None | Some(Item::Count(..)))
    }

    /// Says that the step shows the opposite.
    fn broken(&self, terms: &Terms) -> String {
        let parts: Vec<String> = self.shown.iter().map(|t| if self.holds() { format!("(not {})", terms.text(*t)) } else { terms.text(*t) }).collect();
        format!("(assert (or false {}))\n", parts.join(" "))
    }
}

pub struct Kept<'k> {
    pub start: &'k Case,
    pub cases: &'k [Case],
    pub pool: &'k [Fact],
    pub alive: &'k [bool],
    pub proving: &'k [bool],
    pub open: &'k BTreeSet<(u32, Kind)>,
    /// The facts that rule out the panics and overflows, if that is known.
    pub leaned: Option<&'k BTreeSet<usize>>,
    /// What finding a few may cost. It takes nothing from the search, and the proof stands without it.
    pub meter: &'k Meter,
}

/// The facts of a proof, as the source writes them.
#[derive(Clone, Debug, Default)]
pub struct Written {
    /// Those that each claim needs, by the claim's place among the goals. Nothing if the meter ended
    /// the search for them at once.
    pub few: Option<BTreeMap<usize, Vec<String>>>,
    /// Those that rule out each panic and overflow that the proof does.
    pub sites: Vec<String>,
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

    fn counts(&self) -> impl Iterator<Item = Item> + '_ {
        self.all().enumerate().flat_map(|(place, case)| (0..case.settled.len()).map(move |n| Item::Count(place, n)))
    }
}

/// The facts that each claim needs. Where the meter ends the search early, more than it needs.
pub fn facts(search: &mut Search<'_, '_>, names: &Names, kept: &Kept<'_>) -> Result<Written, Halt> {
    let claims: Vec<usize> = (0..search.goals.len()).filter(|g| !search.goals[*g].helper && !search.goals[*g].given).collect();
    if !kept.alive.contains(&true) && !search.goals.iter().zip(kept.proving).any(|(goal, proving)| *proving && goal.helper) {
        return Ok(Written { few: Some(claims.into_iter().map(|g| (g, Vec::new())).collect()), ..Written::default() });
    }
    let mut text: BTreeMap<Item, String> = BTreeMap::new();
    for (k, fact) in kept.pool.iter().enumerate().filter(|(k, _)| kept.alive[*k]) {
        text.extend(written::fact(&search.terms, search.system, names, fact).map(|t| (Item::Fact(k), t)));
    }
    for (g, goal) in search.goals.iter().enumerate().filter(|(g, goal)| kept.proving[*g] && goal.helper) {
        text.insert(Item::Goal(g), goal.name.to_owned());
    }
    let wanted: BTreeSet<Item> = claims.iter().map(|g| Item::Goal(*g)).collect();
    let leaned: BTreeSet<Item> = kept.leaned.into_iter().flatten().map(|k| Item::Fact(*k)).collect();
    let wanted: BTreeSet<Item> = wanted.into_iter().chain(leaned.iter().copied()).collect();
    let every: BTreeSet<Item> = text.keys().copied().chain(wanted.iter().copied()).chain(kept.counts()).collect();
    let ranges = text.keys().filter_map(|i| if let Item::Fact(k) = i { written::ranges(&search.terms, search.system, names, &kept.pool[*k]) } else { None });
    let mut all: Vec<String> = text.values().cloned().chain(ranges).collect::<BTreeSet<_>>().into_iter().collect();
    all.sort_by_key(String::len);
    let mut unsaid = None;
    let mut needs = match grown(search, kept, &every, &wanted, &text, &mut unsaid) {
        Ok(needs) => needs,
        Err(Halt::Clock) => return Err(Halt::Clock),
        Err(halt) => {
            if super::super::solver::tracing() {
                let about = unsaid.as_ref().map_or_else(String::new, |(claim, about)| format!(": `{claim}` needs to know {about}"));
                eprintln!("danger prove: no few facts to save, {halt}{about}");
            }
            return Ok(Written { all, unsaid, ..Written::default() });
        }
    };
    let whole = |needs: &[Need<'_>]| {
        let places = needs.iter().filter(|n| n.owner.is_none()).flat_map(|n| &n.used);
        reached(needs, wanted.iter().chain(places).copied().collect())
    };
    let mut few = whole(&needs);
    let mut order: Vec<Item> = few.iter().copied().filter(|i| text.contains_key(i) && !leaned.contains(i)).collect();
    order.sort_by_key(|i| (std::cmp::Reverse(text[i].len()), *i));
    // What a claim needs of many facts, it needs of fewer. So one that stays now stays for good, and
    // several are tried at a time. Each was tried beside all the others, so one that can go stays for now if a step
    // that did without it, or without one that went before, rests on the other.
    let mut left: VecDeque<Item> = order.into();
    while !left.is_empty() {
        let wave: Vec<Item> = left.drain(..ABREAST.min(left.len())).collect();
        let tried = match abreast(search, &wave, |z3, item| without(search, z3, kept.meter, &needs, &few, *item, &text), |_| false) {
            Ok(tried) => tried,
            Err(Halt::Clock) => return Err(Halt::Clock),
            Err(_) => break,
        };
        let can = wave.into_iter().zip(tried).filter_map(|(item, changed)| Some((item, changed??))).collect();
        let again = dropped(&mut needs, &mut few, whole, can);
        again.into_iter().rev().for_each(|item| left.push_front(item));
        left.retain(|item| few.contains(item));
    }
    let mut out: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    for g in claims {
        let mine = reached(&needs, BTreeSet::from([Item::Goal(g)]));
        out.insert(g, mine.iter().filter_map(|i| text.get(i).cloned()).collect());
    }
    let named: BTreeSet<&String> = out.values().flatten().collect();
    let loose: Vec<String> = few.iter().filter_map(|i| text.get(i)).filter(|t| !named.contains(t)).cloned().collect();
    if let Some(first) = out.values_mut().next() {
        first.extend(loose);
    }
    let places = needs.iter().filter(|n| n.owner.is_none()).flat_map(|n| &n.used).chain(&leaned).copied().collect();
    let sites = merged(reached(&needs, places).iter().filter_map(|i| text.get(i).cloned()).collect());
    let chosen = few.iter().filter_map(|i| if let Item::Fact(k) = i { Some(kept.pool[*k].clone()) } else { None }).collect();
    Ok(Written { few: Some(out.into_iter().map(|(g, facts)| (g, merged(facts))).collect()), sites, all, chosen, unsaid: None })
}

/// Drops from `few` each item that can go together with those before it, and returns the others. Each comes with what the
/// steps rest on without it, as [`without`] says, which stands for a step whatever the others rest on. `whole` says
/// what a proof with these steps needs.
fn dropped(needs: &mut Vec<Need<'_>>, few: &mut BTreeSet<Item>, whole: impl Fn(&[Need<'_>]) -> BTreeSet<Item>, can: Vec<(Item, BTreeMap<usize, BTreeSet<Item>>)>) -> Vec<Item> {
    let (mut gone, mut again) = (BTreeSet::new(), Vec::new());
    for (item, changed) in can {
        if !few.contains(&item) {
            continue;
        }
        let before: Vec<(usize, BTreeSet<Item>)> = changed.into_iter().map(|(n, used)| (n, std::mem::replace(&mut needs[n].used, used))).collect();
        let now = whole(needs);
        gone.insert(item);
        if now.is_disjoint(&gone) {
            *few = now;
        } else {
            gone.remove(&item);
            before.into_iter().for_each(|(n, used)| needs[n].used = used);
            again.push(item);
        }
    }
    needs.retain(|n| n.owner.is_none_or(|o| few.contains(&o)));
    again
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
    let own = meter.apart(DROPPING.min(meter.left()));
    loop {
        let droppable = |owner: Option<Item>| matches!(owner, Some(fact) if text.contains_key(&fact) || matches!(fact, Item::Count(..)));
        let is_shaken = |need: &Need<'_>, n: usize| {
            need.owner.is_none_or(|o| !gone.contains(&o)) && !changed.get(&n).unwrap_or(&need.used).is_disjoint(&gone)
        };
        let shaken = needs
            .iter()
            .enumerate()
            .find(|(n, need)| !droppable(need.owner) && is_shaken(need, *n))
            .or_else(|| needs.iter().enumerate().find(|(n, need)| is_shaken(need, *n)));
        let Some((n, need)) = shaken else { return Ok(Some(changed)) };
        let before = own.spent();
        let shown = support(search, z3, &own, need, &left, &Cost { needed: &left, text });
        meter.charge(own.spent() - before)?;
        if shown.is_ok() {
            meter.absorb(&own);
        }
        let shown = match shown {
            Err(Halt::Work) => None,
            shown => shown?,
        };
        match (shown, need.owner) {
            (Some((used, _)), _) => drop(changed.insert(n, used)),
            (None, Some(fact)) if text.contains_key(&fact) || matches!(fact, Item::Count(..)) => {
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
        for used in needs.iter().filter(|n| n.owner == Some(item)).flat_map(|n| &n.used) {
            if items.insert(*used) {
                left.push(*used);
            }
        }
    }
    items
}

/// The steps that prove `wanted`, every item they rest on, and the absence of each overflow and
/// panic that all of `from` rules out.
fn grown<'k>(search: &Search<'_, '_>, kept: &'k Kept<'k>, from: &BTreeSet<Item>, wanted: &BTreeSet<Item>, text: &BTreeMap<Item, String>, unsaid: &mut Option<(String, String)>) -> Result<Vec<Need<'k>>, Halt> {
    let system = search.system;
    let mut needed = wanted.clone();
    let mut needs = Vec::new();
    let mut add = |needed: &mut BTreeSet<Item>, mut batch: Vec<Need<'k>>| -> Result<(), Halt> {
        // A step prefers what others need already. The steps of a wave prefer the same, so that what one
        // rests on is no matter of time, and the first waves are short, since they choose the most.
        let mut wave = ABREAST;
        while !batch.is_empty() {
            let rest = batch.split_off(wave.min(batch.len()));
            let now = std::mem::replace(&mut batch, rest);
            wave *= 2;
            let cost = Cost { needed, text };
            let used = abreast(search, &now, |z3, need| rests(search, z3, kept.meter, need, from, &cost), Option::is_none)?;
            for (mut need, used) in now.into_iter().zip(used) {
                let Some((used, base)) = used.flatten() else {
                    let whole: BTreeSet<Item> = (0..kept.pool.len()).filter(|k| kept.alive[*k]).map(Item::Fact).chain(from.iter().copied()).collect();
                    let used = support(search, &mut search.guide()?, kept.meter, &need, &whole, &Cost { needed, text })?.unwrap_or_default().0;
                    let about = used.iter().find_map(|i| if let Item::Fact(k) = i { (!text.contains_key(i)).then_some(&kept.pool[*k]) } else { None });
                    let claim = wanted.iter().find(|w| need.owner.is_none_or(|o| reached(&needs, BTreeSet::from([**w])).contains(&o)));
                    if let Some(fact) = about {
                        let name = if let Some(Item::Goal(g)) = claim { search.goals[*g].name } else { "panic" };
                        *unsaid = Some((name.to_owned(), written::subject(system, fact)));
                    }
                    return Err(Halt::Failed("z3 did not repeat a step of the proof".into()));
                };
                need.used = used;
                need.base = base.unwrap_or(need.base);
                needed.extend(need.used.iter().copied());
                needs.push(need);
            }
        }
        Ok(())
    };
    let steps = system.transitions.iter().map(|s| (s.bare.as_ref().unwrap_or(&s.when).as_slice(), s.sites.as_slice()));
    let mut batch = Vec::new();
    for (place, (case, (when, sites))) in kept.all().zip([(system.starts.as_slice(), &[][..])].into_iter().chain(steps)).enumerate() {
        for site in sites.iter().chain(&case.spilled).filter(|s| kept.leaned.is_none() && !kept.open.contains(&(s.line, s.kind))) {
            let base = when.iter().chain(&system.shape).chain(&case.network).copied().collect();
            batch.push(Need { owner: None, place, case, base, shown: vec![site.when], used: BTreeSet::new() });
        }
    }
    add(&mut needed, batch)?;
    let mut done: BTreeSet<Item> = BTreeSet::new();
    loop {
        // What was proved before needs no proof here.
        let given = |i: &Item| matches!(i, Item::Goal(g) if search.goals[*g].given);
        let fresh: Vec<Item> = needed.difference(&done).filter(|i| !given(i)).copied().collect();
        if fresh.is_empty() {
            return Ok(needs);
        }
        let mut batch = Vec::new();
        for (place, case) in kept.all().enumerate() {
            for item in &fresh {
                if matches!(item, Item::Count(at, _) if *at != place) {
                    continue;
                }
                let lens = match item {
                    Item::Goal(g) => case.lens(*g),
                    Item::Count(..) => case.aside.as_ref(),
                    Item::Fact(_) => None,
                };
                let mut shown: Vec<T> = match (item, lens) {
                    (Item::Fact(k), _) => case.after[*k].clone().unwrap_or_default(),
                    (Item::Count(_, n), _) => vec![case.settled[*n].unless],
                    (Item::Goal(_), Some(lens)) => lens.claim.into_iter().collect(),
                    (Item::Goal(g), None) => case.claims[*g].into_iter().collect(),
                };
                shown.retain(|t| search.terms.as_bool(*t) != Some(true));
                if !shown.is_empty() {
                    batch.push(Need { owner: Some(*item), place, case, base: case.given.iter().chain(lens.map_or(&case.network, |l| &l.network)).copied().collect(), shown, used: BTreeSet::new() });
                }
            }
        }
        add(&mut needed, batch)?;
        done.extend(fresh);
    }
}

/// What a step may assume of `from`: that it held before, and for a claim that the facts hold after.
fn assumed(search: &Search<'_, '_>, need: &Need<'_>, from: &BTreeSet<Item>) -> Vec<(Item, T)> {
    let case = need.case;
    let mut out: Vec<(Item, T)> = Vec::new();
    let claim = matches!(need.owner, Some(Item::Goal(_)));
    if !matches!(need.owner, Some(Item::Count(..))) {
        let mine = |i: &&Item| matches!(i, Item::Count(at, _) if *at == need.place);
        out.extend(from.iter().filter(mine).filter_map(|i| if let Item::Count(_, n) = i { Some((*i, case.settled[*n].gives)) } else { None }));
    }
    let lens = need.owner.and_then(|o| match o {
        Item::Goal(g) => Some((g, case.lens(g)?)),
        Item::Count(..) => Some((0, case.aside.as_ref()?)),
        Item::Fact(_) => None,
    });
    let count = matches!(need.owner, Some(Item::Count(..)));
    if let Some((g, lens)) = lens {
        for item in from {
            match item {
                Item::Fact(k) => match lens.said.iter().find(|(said, _)| said == k) {
                    Some((_, all)) => out.extend(all.iter().map(|t| (*item, *t))),
                    None => out.extend(case.before[*k].iter().chain(case.after[*k].iter().filter(|_| !count)).flatten().map(|t| (*item, *t))),
                },
                Item::Count(..) => {}
                Item::Goal(h) => out.extend(lens.known[*h].iter().chain(lens.stated.get(*h).filter(|_| *h < g).into_iter().flatten()).map(|t| (*item, *t))),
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
            Item::Count(..) => {}
        }
    }
    out.retain(|(_, t)| search.terms.as_bool(*t) != Some(true));
    out
}

/// The items that the search itself found enough for `need`, if it says so, and as much of the step as it used.
fn known(search: &Search<'_, '_>, need: &Need<'_>, from: &BTreeSet<Item>, cost: &Cost<'_>) -> Option<(BTreeSet<Item>, Vec<T>)> {
    let Some(Item::Goal(g)) = need.owner else { return None };
    let given: Set = parts(&search.terms, &need.base).into_iter().collect();
    let mut holders: BTreeMap<T, Vec<Item>> = BTreeMap::new();
    for (item, t) in assumed(search, need, from) {
        for part in parts(&search.terms, &[t]) {
            holders.entry(part).or_default().push(item);
        }
    }
    let rested = search.rested.get(&(need.place, g))?;
    let base = rested.iter().filter(|t| given.contains(t)).copied().collect();
    let mut out = BTreeSet::new();
    for t in rested.iter().filter(|t| !given.contains(t)) {
        let holders = holders.get(t)?;
        if !holders.iter().any(|i| out.contains(i)) {
            out.extend(holders.iter().copied().min_by_key(|i| cost.of(*i)));
        }
    }
    Some((out, base))
}

/// What a step rests on, and the part of it that is enough with that, if less than all of it is known to be.
type Rests = (BTreeSet<Item>, Option<Vec<T>>);

/// What `need` rests on, or nothing if `from` does not prove it.
fn rests(search: &Search<'_, '_>, z3: &mut Solver, meter: &Meter, need: &Need<'_>, from: &BTreeSet<Item>, cost: &Cost<'_>) -> Result<Option<Rests>, Halt> {
    let known = known(search, need, from, cost).map(|(used, base)| (used, Need { base, shown: need.shown.clone(), used: BTreeSet::new(), ..*need }));
    // Most steps keep a fact by the fact itself, which others need already.
    let itself: BTreeSet<Item> = need.owner.into_iter().filter(|o| from.contains(o)).collect();
    if !itself.is_empty() {
        // A step that changes nothing that it reads asks for the same terms, whatever else the step does.
        let before: Set = parts(&search.terms, &assumed(search, need, &itself).into_iter().map(|(_, t)| t).collect::<Vec<_>>()).into_iter().collect();
        if need.holds() && parts(&search.terms, &need.shown).iter().all(|t| before.contains(t)) {
            return Ok(Some((itself, Some(Vec::new()))));
        }
        let need = known.as_ref().map_or(need, |(_, bare)| bare);
        if let Core::Of(core, base) = seen(search, z3, meter, need, &itself, cost, true)? {
            return Ok(Some((core, base.or_else(|| Some(need.base.clone())))));
        }
    }
    let Some((used, bare)) = known else { return support(search, z3, meter, need, from, cost) };
    if let Core::Of(core, base) = core(search, z3, meter, &bare, &used, cost)? {
        return Ok(Some((core, base.or(Some(bare.base)))));
    }
    Ok(Some(if let Core::Of(core, base) = core(search, z3, meter, need, &used, cost)? { (core, base) } else { (used, None) }))
}

/// What `each` says of all of `jobs`, several at a time. Those after one whose answer is the `last`
/// may have none.
fn abreast<J: Sync, O: Send>(search: &Search<'_, '_>, jobs: &[J], each: impl Fn(&mut Solver, &J) -> Result<O, Halt> + Sync, last: impl Fn(&O) -> bool + Sync) -> Result<Vec<Option<O>>, Halt> {
    let workers = std::thread::available_parallelism().map_or(1, usize::from).min(ABREAST).min(jobs.len());
    let (next, end) = (AtomicUsize::new(0), AtomicUsize::new(usize::MAX));
    let work = || -> Result<Vec<(usize, O)>, Halt> {
        let mut z3 = search.guide()?;
        let mut out = Vec::new();
        loop {
            let n = next.fetch_add(1, Relaxed);
            let Some(job) = jobs.get(n).filter(|_| n < end.load(Relaxed)) else { break };
            let said = each(&mut z3, job).inspect_err(|_| end.store(0, Relaxed))?;
            if last(&said) {
                end.fetch_min(n, Relaxed);
            }
            out.push((n, said));
        }
        search.solvers.lock().unwrap().push(z3);
        Ok(out)
    };
    let said: Vec<Result<Vec<(usize, O)>, Halt>> = std::thread::scope(|scope| {
        let others: Vec<_> = (1..workers).map(|_| scope.spawn(work)).collect();
        let mine = work();
        others.into_iter().map(|w| w.join().unwrap()).chain([mine]).collect()
    });
    let mut out: Vec<Option<O>> = jobs.iter().map(|_| None).collect();
    for (n, said) in said.into_iter().collect::<Result<Vec<_>, _>>()?.into_iter().flatten() {
        out[n] = Some(said);
    }
    Ok(out)
}

/// What it may cost to show every step without one fact. Steps that hold take little, and a fact too many in a file
/// costs less than a long search for whether it can go.
const DROPPING: u64 = 2_000_000;
/// How many steps are asked about at a time.
const ABREAST: usize = 8;

/// What the solver says that a step rests on.
enum Core {
    /// These, and as much of the step as [`Rests`] says.
    Of(BTreeSet<Item>, Option<Vec<T>>),
    /// All the items together do not prove it.
    Fails,
    Unsaid,
}

/// Those of `among` that prove `need`, and as much of the step as counts, if that is found without z3. With `glance`
/// only if it is seen at once.
fn seen(search: &Search<'_, '_>, z3: &mut Solver, meter: &Meter, need: &Need<'_>, among: &BTreeSet<Item>, cost: &Cost<'_>, glance: bool) -> Result<Core, Halt> {
    let mut from = assumed(search, need, among);
    from.sort_by_key(|(i, _)| cost.of(*i));
    seen_from(search, z3, meter, need, &from, glance)
}

fn seen_from(search: &Search<'_, '_>, z3: &mut Solver, meter: &Meter, need: &Need<'_>, from: &[(Item, T)], glance: bool) -> Result<Core, Halt> {
    let terms = &search.terms;
    let base = parts(terms, &need.base);
    let (mut declared, mut text) = (Set::default(), String::new());
    let given = || base.iter().chain(from.iter().map(|(_, t)| t));
    given().chain(&need.shown).for_each(|t| terms.declare(*t, &mut declared, &mut text));
    let choices = from.len();
    for (n, t) in from.iter().map(|(_, t)| t).chain(&base).enumerate() {
        text.push_str(&format!("(assert (! {} :named h{n}))\n", terms.text(*t)));
    }
    text.push_str(&need.broken(terms));
    z3.reset()?;
    z3.send(&text)?;
    let (few, given) = match z3.rests(choices, glance, meter)? {
        Ok(found) => found,
        Err(Some(true)) => return Ok(Core::Fails),
        Err(_) => return Ok(Core::Unsaid),
    };
    let few = few.into_iter().filter_map(|n| from.get(n)).map(|(i, _)| *i).collect();
    Ok(Core::Of(few, given.map(|all| all.into_iter().filter_map(|n| base.get(n - choices)).copied().collect())))
}

/// Those of `among` that the solver says it used to prove `need`.
fn core(search: &Search<'_, '_>, z3: &mut Solver, meter: &Meter, need: &Need<'_>, among: &BTreeSet<Item>, cost: &Cost<'_>) -> Result<Core, Halt> {
    let mut from = assumed(search, need, among);
    // A core keeps the first ones where it can.
    from.sort_by_key(|(i, _)| cost.of(*i));
    let seen = seen_from(search, z3, meter, need, &from, false)?;
    if !matches!(seen, Core::Unsaid) {
        return Ok(seen);
    }
    let terms = &search.terms;
    let (mut declared, mut text) = (Set::default(), String::from("(set-option :produce-unsat-cores true)\n(set-option :smt.core.minimize true)\n"));
    for t in need.base.iter().chain(from.iter().map(|(_, t)| t)).chain(&need.shown) {
        terms.declare(*t, &mut declared, &mut text);
    }
    for t in &need.base {
        text.push_str(&format!("(assert {})\n", terms.text(*t)));
    }
    for (n, (_, t)) in from.iter().enumerate() {
        text.push_str(&format!("(assert (! {} :named h{n}))\n", terms.text(*t)));
    }
    text.push_str(&need.broken(terms));
    z3.reset()?;
    z3.send(&text)?;
    Ok(match z3.check(meter)? {
        Verdict::Unsat => z3.core()?.map_or(Core::Unsaid, |names| Core::Of(names.into_iter().filter_map(|n| from.get(n)).map(|(i, _)| *i).collect(), None)),
        Verdict::Sat => Core::Fails,
        Verdict::Unknown => Core::Unsaid,
    })
}

/// A few items of `among` that prove `need`, or nothing if all of them do not.
///
/// Each state that still breaks the goal asks for one more item that rules it out. An item that
/// other steps need already comes first, then the one that is shortest to read.
fn support(search: &Search<'_, '_>, z3: &mut Solver, meter: &Meter, need: &Need<'_>, among: &BTreeSet<Item>, cost: &Cost<'_>) -> Result<Option<Rests>, Halt> {
    if !search.system.world.mail.families.is_empty() {
        match core(search, z3, meter, need, among, cost)? {
            Core::Of(used, base) => return Ok(Some((used, base))),
            Core::Fails => return Ok(None),
            Core::Unsaid => {}
        }
    }
    let terms = &search.terms;
    let from = assumed(search, need, among);
    let mut declared = Set::default();
    let mut text = String::new();
    for t in need.base.iter().chain(from.iter().map(|(_, t)| t)).chain(&need.shown) {
        terms.declare(*t, &mut declared, &mut text);
    }
    for t in &need.base {
        text.push_str(&format!("(assert {})\n", terms.text(*t)));
    }
    text.push_str(&need.broken(terms));
    z3.reset()?;
    z3.send(&text)?;
    let assert = |some: &BTreeSet<Item>| -> String {
        from.iter().filter(|(i, _)| some.contains(i)).map(|(_, t)| format!("(assert {})\n", terms.text(*t))).collect()
    };
    let mut used: BTreeSet<Item> = BTreeSet::new();
    loop {
        z3.send(&format!("(push)\n{}", assert(&used)))?;
        let verdict = z3.check(meter)?;
        let next = match verdict {
            Verdict::Unsat => None,
            Verdict::Sat => {
                let left: Vec<&(Item, T)> = from.iter().filter(|(i, _)| !used.contains(i)).collect();
                let values = z3.values(&left.iter().map(|(_, t)| terms.text(*t)).collect::<Vec<_>>())?;
                let broken = left.iter().zip(&values).filter(|(_, v)| *v == "false").map(|((i, _), _)| *i);
                Some(broken.min_by_key(|i| cost.of(*i)))
            }
            Verdict::Unknown => Some(from.iter().map(|(i, _)| *i).filter(|i| !used.contains(i)).min_by_key(|i| cost.of(*i))),
        };
        z3.send("(pop)\n")?;
        match next {
            None => break,
            Some(Some(item)) => drop(used.insert(item)),
            Some(None) => return Ok(None),
        }
    }
    if used.len() < 2 {
        return Ok(Some((used, None)));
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
    Ok(kept.map(|k| (k.into_iter().collect(), None)))
}

/// What an item costs a proof that has `needed` already.
struct Cost<'c> {
    needed: &'c BTreeSet<Item>,
    text: &'c BTreeMap<Item, String>,
}

impl Cost<'_> {
    /// Of two that are as short, one that says what something is tells more than what it is not.
    fn of(&self, item: Item) -> (bool, usize, bool, Item) {
        let text = self.text.get(&item).map_or("", String::as_str);
        (!self.needed.contains(&item), text.len(), text.contains(" != "), item)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn facts_go_together_unless_a_step_then_rests_on_one_that_went() {
        let case = Case::default();
        let need = |claim: usize, fact: usize| Need { owner: Some(Item::Goal(claim)), place: 0, case: &case, base: Vec::new(), shown: Vec::new(), used: BTreeSet::from([Item::Fact(fact)]) };
        let mut needs = vec![need(0, 1), need(1, 2), need(2, 3)];
        let claims = BTreeSet::from([Item::Goal(0), Item::Goal(1), Item::Goal(2)]);
        let whole = |needs: &[Need<'_>]| reached(needs, claims.clone());
        let mut few = whole(&needs);
        // Either of the first two can stand for the other, and nothing rests on the third.
        let without = |claim: usize, rest: &[usize]| BTreeMap::from([(claim, rest.iter().map(|k| Item::Fact(*k)).collect())]);
        let can = vec![(Item::Fact(1), without(0, &[2])), (Item::Fact(2), without(1, &[1])), (Item::Fact(3), without(2, &[]))];
        assert_eq!(dropped(&mut needs, &mut few, whole, can), [Item::Fact(2)]);
        assert_eq!(few, claims.iter().copied().chain([Item::Fact(2)]).collect());
        assert_eq!(few, whole(&needs));
    }
}
