//! The effects that `--fine` defers: each release of a lock, and each message that joins a step, waits
//! until the step is over, and is then a step of its own. The explorer keeps them in a list. Here each
//! list that a step may leave behind is a location, and locals keep what its effects need.

use crate::formal::control::vals::Vals;
use super::super::eval::{Eval, Ty, Val};
use super::super::mail::{HEADER, scalars};
use super::super::term::{Scalar, T};
use super::{Code, Guard, Head, Location, Result, Term, World, refuse, release};
use crate::ast::{Program, Stmt, StmtKind};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

/// The most lists in a process.
const LISTS: usize = 256;

/// Where a process stands when its effects are done, which is `None` at its end, and the effects, in order.
pub type Lists = BTreeSet<(Option<usize>, Vec<usize>)>;

pub enum Effect<'a> {
    Unlock(Guard),
    Send(&'a Stmt),
}

/// An effect that a step leaves behind, with what the message needs: a local's suffix, and its value.
pub type Left = (usize, Vec<(String, Val)>);

#[derive(Default)]
pub struct Late<'a> {
    pub sites: Vec<Effect<'a>>,
    /// The location of each list.
    lists: BTreeMap<(Option<usize>, Vec<usize>), usize>,
    /// The lists that steps leave behind, while these are not known yet.
    pub found: Option<RefCell<Lists>>,
}

/// The local for `part` of the message after which `left` more effects are to come.
fn local(left: usize, part: &str) -> String {
    format!("__dg_late_{left}_{part}")
}

/// Adds a location for each of the lists.
pub fn place<'a>(late: &mut Late<'a>, at: &mut Vec<Location<'a>>, lists: &Lists, line: u32) -> Result<()> {
    let all: Lists = lists.iter().flat_map(|(to, sites)| (0..sites.len()).map(|from| (*to, sites[from..].to_vec()))).collect();
    if all.len() > LISTS {
        return refuse(line, "a step that defers its effects in too many ways");
    }
    let end = at.len();
    late.lists = all.into_iter().enumerate().map(|(n, list)| (list, end + n)).collect();
    for (to, sites) in late.lists.keys() {
        let left = sites.len() - 1;
        let term = match (left, *to) {
            (0, None) => Term::Done,
            (0, Some(to)) => Term::Goto(to),
            _ => Term::Goto(late.lists[&(*to, sites[1..].to_vec())]),
        };
        let held = sites.iter().filter_map(|site| match &late.sites[*site] {
            Effect::Unlock(guard) => Some(guard.clone()),
            Effect::Send(_) => None,
        });
        let next = to.map(|to| &at[to]);
        let (line, text) = match &late.sites[sites[0]] {
            Effect::Unlock(guard) => (next.map_or(line, |l| l.line), format!("release `{}`", guard.lock)),
            Effect::Send(s) => (s.line, format!("deliver `{}`", s.source.trim().trim_end_matches(';'))),
        };
        let guards = next.map_or(&[][..], Location::holds).iter().cloned().chain(held).collect();
        at.push(Location { line, text, head: Head::None, boundary: true, cut: false, label: None, guards, arms: Vec::new(), code: vec![Code::Perform(sites[0], left)], term, turns: None, patience: super::PATIENCE, within: Vec::new(), within_for: Vec::new(), restarts: None, decided: None });
    }
    Ok(())
}

impl Late<'_> {
    /// The locations that stand for `to` as well, which a process reaches when its effects are done.
    pub fn before(&self, to: u64) -> impl Iterator<Item = u64> + '_ {
        self.lists.iter().filter(move |((at, _), _)| at.is_some_and(|at| at as u64 == to)).map(|(_, k)| *k as u64)
    }

    /// Each location of a list, and where the process stands once its effects are done (`None`: at its end).
    pub fn leads(&self) -> impl Iterator<Item = (u64, Option<usize>)> + '_ {
        self.lists.iter().map(|((to, _), k)| (*k as u64, *to))
    }

    /// The locals that keep what the messages need, once their kinds are known.
    pub fn locals(&self, program: &Program, world: &World) -> Result<BTreeMap<String, Ty>> {
        let mut out = BTreeMap::new();
        for sites in self.lists.keys().map(|(_, sites)| sites) {
            let (site, left) = (sites[0], sites.len() - 1);
            let Effect::Send(s) = &self.sites[site] else { continue };
            for (k, f) in world.mail.families.iter().enumerate().filter(|(k, _)| world.mail.takes(program, s, *k)) {
                let mut words = vec![Scalar::Bv(64)];
                for (_, ty) in &f.fields {
                    let Some(all) = scalars(world, ty) else { return refuse(s.line, "a message of no fixed size") };
                    words.extend(all);
                }
                out.insert(local(left, &format!("to_{k}")), Ty::Bool);
                out.extend(words.into_iter().enumerate().map(|(n, word)| {
                    let ty = if let Scalar::Bv(w) = word { Ty::Int(w, false) } else { Ty::Bool };
                    (local(left, &format!("{k}_{n}")), ty)
                }));
            }
        }
        Ok(out)
    }

    /// The effects that the code at `l` defers.
    pub fn defers<'l>(&self, l: &'l Location<'_>) -> impl Iterator<Item = usize> + 'l {
        l.code.iter().filter_map(|c| if let Code::Defer(site) = c { Some(*site) } else { None })
    }

    /// Whether some step leaves a list behind that begins so.
    pub fn begins(&self, sites: &[usize]) -> bool {
        sites.is_empty() || self.lists.keys().any(|(_, all)| all.starts_with(sites))
    }

    /// Where a process stands that went to `to` and left these effects behind, if any did.
    pub fn end(&self, to: Option<usize>, sites: &[usize]) -> Option<Option<usize>> {
        if sites.is_empty() { Some(to) } else { self.lists.get(&(to, sites.to_vec())).map(|at| Some(*at)) }
    }

    /// Runs the code of an effect up to the effect itself. The index of a lock stays until its release.
    pub fn defer(&self, e: &mut Eval<'_>, site: usize) -> Result<Left> {
        let mut out = Vec::new();
        if let Effect::Send(Stmt { line, kind: StmtKind::Send { target, message, .. }, .. }) = &self.sites[site] {
            e.addressed(target, message, *line, &mut |e, k, key, when| {
                out.push((format!("to_{k}"), Val::Bool(when)));
                let words = key.iter().enumerate().filter(|(n, _)| *n == 0 || *n >= HEADER);
                out.extend(words.enumerate().map(|(n, (_, t))| (format!("{k}_{n}"), word(e, *t))));
            })?;
        }
        Ok((site, out))
    }

    /// Where a step ends that goes to `to` and leaves these effects behind, whose needs it keeps.
    pub fn ends(&self, no: T, locals: &mut Vals, to: Option<usize>, left: &[Left], line: u32) -> Result<Option<usize>> {
        let sites: Vec<usize> = left.iter().map(|(site, _)| *site).collect();
        if let Some(found) = self.found.as_ref().filter(|_| !sites.is_empty()) {
            found.borrow_mut().insert((to, sites));
            return Ok(to);
        }
        let Some(at) = self.end(to, &sites) else { return refuse(line, "a step that defers its effects in this order") };
        for (n, (site, parts)) in left.iter().enumerate() {
            if matches!(self.sites[*site], Effect::Unlock(_)) {
                continue;
            }
            for (_, flag) in locals.iter_mut().filter(|(name, _)| name.starts_with(&local(left.len() - 1 - n, "to_"))) {
                *flag = Val::Bool(no);
            }
            for (part, v) in parts {
                let name = local(left.len() - 1 - n, part);
                let Some(old) = locals.get_mut(&name) else { return refuse(line, "this message") };
                *old = v.clone();
            }
        }
        Ok(at)
    }

    /// The effect itself, with what the step before it kept.
    pub fn perform(&self, e: &mut Eval<'_>, me: usize, site: usize, left: usize) -> Result<()> {
        let s = match &self.sites[site] {
            Effect::Unlock(guard) => return release(e, guard),
            Effect::Send(s) => s,
        };
        let (mine, index) = (e.state.slots[me].set, e.state.slots[me].index);
        let mine = e.terms.bv(8, mine as u64);
        let mut some = Vec::new();
        for k in 0..e.world.mail.families.len() {
            let kept = |e: &Eval<'_>, part: &str| match e.state.slots[me].locals.get(&local(left, part)) {
                Some(Val::Bool(t) | Val::Int { t, .. }) => Some(*t),
                _ => None,
            };
            let Some(when) = kept(e, &format!("to_{k}")) else { continue };
            let words: Vec<T> = (0..).map_while(|n| kept(e, &format!("{k}_{n}"))).collect();
            let key: Vec<T> = [words[0], mine, index].into_iter().chain(words[1..].iter().copied()).collect();
            e.deliver(k, &key, when);
            some.push(when);
        }
        if some.is_empty() {
            return refuse(s.line, "this message");
        }
        let some = e.terms.or(&some);
        e.facts.push(some);
        Ok(())
    }
}

fn word(e: &Eval<'_>, t: T) -> Val {
    match e.terms.sort(t) {
        super::super::term::BOOL => Val::Bool(t),
        _ => Val::Int { signed: false, t },
    }
}
