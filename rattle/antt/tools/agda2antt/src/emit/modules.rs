// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which of a file's named modules become antt modules, and where the file's declarations stand then.
//!
//! An antt module is a file, and of a module and its child only one can use the other (docs/packaging.md §1).
//! A named module 'S' of the file 'F' that has [`AT_LEAST`] declarations, or a folder of overrides, becomes:
//! - 'F.S', which uses 'F', if no declaration outside it needs it and it is no record's;
//! - else 'F.Defs.S', which 'F' passes on as 'F.S'. What it needs of 'F' moves to the private module 'F.Defs',
//!   and 'F' passes that on too. A record that is called like the module goes into it.
//!
//! Any other named module keeps its names in 'F', as 'S-x'. So does one for which neither place will do ([`Plan::lines`]).

use super::{Emitter, cites, collect_refs, module_units, needs, unit_of, use_group, words_cited};
use crate::antt_library::{AnttLibrary, Import};
use crate::names::{Layout, Named};
use crate::syntax::{Defn, QName};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// One or two names read well enough with a dash.
const AT_LEAST: usize = 3;

pub struct Plan {
    pub layouts: Vec<Layout>,
    /// the declarations that an override's '-- drops:' line leaves out
    pub dropped: HashSet<QName>,
    /// for emit-summary.txt: the named modules that keep their dashes though they are large enough, and why
    pub lines: Vec<String>,
    /// the overrides that lie where the other form of a named module would have them, with where they belong
    pub misplaced: Vec<(String, String)>,
}

/// The plan for every file, over names that have not been placed yet.
pub fn plan(em: &Emitter<'_>, library: &AnttLibrary) -> Plan {
    let mut plan = Plan {
        layouts: Vec::new(),
        dropped: HashSet::new(),
        lines: Vec::new(),
        misplaced: Vec::new(),
    };
    let files: BTreeSet<&str> = em.names.all().map(|(_, n)| &*n.file).collect();
    for file in &files {
        let is_file = |child: &str| {
            let child = format!("{file}.{child}");
            (files.iter()).any(|f| *f == child || f.starts_with(&format!("{child}.")))
        };
        let generated = module_units(em, file);
        let of_file: Vec<_> = (em.lib.order.iter())
            .filter_map(|q| Some((q, em.names.get(q).filter(|n| n.file == *file)?)))
            .collect();
        let mut sizes: BTreeMap<&str, usize> = BTreeMap::new();
        for n in generated.iter().map(|q| named(em, q)) {
            if let Some((s, _)) = n.inner.as_ref().filter(|(s, _)| *s != n.local) {
                *sizes.entry(s).or_default() += 1;
            }
        }
        // (so that dumps which hold a part of a module find its overrides)
        let has_overrides = |s: &str| {
            (em.overrides.as_ref()).is_some_and(|dir| dir.join(format!("{file}.{s}")).is_dir())
        };
        let mut modules: BTreeSet<&str> = BTreeSet::new();
        let mut dashed = |s: &str, why: &str| {
            let line = format!("{file}: the names of its module {s} are written {s}-x: {why}");
            plan.lines.push(line);
        };
        for (s, _) in sizes
            .into_iter()
            .filter(|(s, size)| *size >= AT_LEAST || has_overrides(s))
        {
            let namesake = of_file.iter().find(|(_, n)| n.local == s);
            let no_child = |q: &QName| {
                matches!(
                    em.lib.entries[q].defn,
                    Defn::Data { .. } | Defn::DataCons { .. }
                )
            };
            if s == library.name() || s == "Prim" || is_file(s) {
                dashed(s, "a library, or a module below the file, has that name");
            } else if namesake.is_some_and(|(q, _)| no_child(q)) {
                dashed(s, "a data type or a constructor of the file has that name");
            } else {
                modules.insert(s);
            }
        }
        let (units, dropped, (zone, down, low)) = loop {
            let dropped = dropped(em, &generated, &modules);
            let kept = generated.iter().filter(|q| !dropped.contains(q));
            let units: Vec<QName> = kept.cloned().collect();
            match lay(em, library, file, &units, &modules) {
                Ok(laid) => break (units, dropped, laid),
                Err(s) => {
                    dashed(s, "it and the declarations outside it need each other");
                    modules.remove(s);
                }
            }
        };
        plan.dropped.extend(dropped);
        for n in generated.iter().map(|q| named(em, q)) {
            let Some((s, _)) = &n.inner else { continue };
            let (here, other) = (key(n, &modules), key(n, &BTreeSet::from([&**s])));
            let other = if other == here {
                key(n, &[].into())
            } else {
                other
            };
            if read(em, &other).is_some() {
                let path = |(folder, name)| format!("overrides/{folder}/{name}.antt");
                plan.misplaced.push((path(other), path(here)));
            }
        }
        if modules.is_empty() {
            continue;
        }
        let taken = |name: &String| {
            is_file(name)
                || modules.contains(&**name)
                || of_file.iter().any(|(_, n)| n.local == *name)
        };
        let private = (!down.is_empty())
            .then(|| Emitter::primed("Defs").find(|name| !taken(name)))
            .flatten()
            .map(|name| format!("{file}.{name}"));
        let home = |s: &str| match &private {
            Some(private) if down.contains(s) => format!("{private}.{s}"),
            _ => format!("{file}.{s}"),
        };
        let index: HashMap<&QName, usize> = units.iter().zip(0..).collect();
        let moved: Vec<(QName, Option<String>)> = (of_file.iter())
            .filter_map(|(q, n)| {
                let to = match index.get(&unit_of(em, q)) {
                    Some(&i) if low.contains(&i) => None,
                    Some(&i) => Some(zone[i]?),
                    // (no declaration: written where it is used, or dropped)
                    None => Some(*modules.get(&*n.inner.as_ref()?.0)?),
                };
                Some(((*q).clone(), to.map(str::to_string)))
            })
            .collect();
        plan.layouts.push(Layout {
            file: file.to_string(),
            modules: modules.iter().map(|s| (s.to_string(), home(s))).collect(),
            private,
            moved,
        });
    }
    plan
}

fn named<'a>(em: &Emitter<'a>, q: &QName) -> &'a Named {
    em.names.get(q).expect("a unit has a name")
}

/// The folder and the name under which the override of 'n' lies, if 'modules' are antt modules.
fn key<'a>(n: &'a Named, modules: &BTreeSet<&str>) -> (String, &'a str) {
    match &n.inner {
        Some((s, there)) if modules.contains(&**s) => (format!("{}.{s}", n.file), there),
        _ => (n.file.clone(), &n.local),
    }
}

fn read(em: &Emitter<'_>, (folder, name): &(String, &str)) -> Option<String> {
    let folder = em.overrides.as_ref()?.join(folder);
    super::read_override(&folder.join(format!("{name}.antt")))
}

fn drops(text: &str) -> impl Iterator<Item = &str> {
    (text.lines())
        .filter_map(|line| line.trim_start().strip_prefix("-- drops:"))
        .flat_map(str::split_whitespace)
}

/// The declarations that a line '-- drops: a b c' of an override in their folder names (helpers that a replacement no
/// longer uses), unless they have an override, or a generated declaration that stays still mentions them.
fn dropped(em: &Emitter<'_>, units: &[QName], modules: &BTreeSet<&str>) -> HashSet<QName> {
    let mut asked: HashMap<String, HashSet<String>> = HashMap::new();
    let mut is_asked = |(folder, name): (String, &str)| {
        let dir = em.overrides.as_ref().map(|dir| dir.join(&folder));
        let names = asked.entry(folder).or_insert_with(|| {
            let files = dir.and_then(|dir| std::fs::read_dir(dir).ok());
            (files.into_iter().flatten().flatten().map(|f| f.path()))
                .filter(|p| p.extension().is_some_and(|x| x == "antt"))
                .filter_map(|p| std::fs::read_to_string(p).ok())
                .flat_map(|text| drops(&text).map(str::to_string).collect::<Vec<_>>())
                .collect()
        });
        names.contains(name)
    };
    let key = |q: &QName| key(named(em, q), modules);
    let generated = units.iter().filter(|q| read(em, &key(q)).is_none());
    let (mut out, stay): (HashSet<&QName>, HashSet<&QName>) =
        generated.partition(|q| is_asked(key(q)));
    for q in stay
        .into_iter()
        .filter(|_| !out.is_empty())
        .collect::<Vec<_>>()
    {
        let mut refs = Vec::new();
        collect_refs(&em.lib.entries[q], em, &mut refs);
        let mut seen: HashSet<QName> = HashSet::new();
        while let Some(r) = refs.pop() {
            if !seen.insert(r.clone()) {
                continue;
            }
            let u = unit_of(em, &r);
            out.remove(&u);
            if em.is_face_function(&u)
                && let Some(e) = em.lib.entries.get(&u)
            {
                collect_refs(e, em, &mut refs);
            }
        }
    }
    out.into_iter().cloned().collect()
}

/// For each unit the module that holds it; the modules that stand below the private module; the other units that do.
type Laid<'a> = (Vec<Option<&'a str>>, BTreeSet<&'a str>, HashSet<usize>);

/// Where 'units' stand if 'modules' are antt modules. Err: one of them that cannot be.
fn lay<'a>(
    em: &Emitter<'_>,
    library: &AnttLibrary,
    file: &str,
    units: &[QName],
    modules: &BTreeSet<&'a str>,
) -> Result<Laid<'a>, &'a str> {
    if modules.is_empty() {
        return Ok((vec![None; units.len()], BTreeSet::new(), HashSet::new()));
    }
    let local = |i: usize| &*named(em, &units[i]).local;
    let all = || 0..units.len();
    let zone: Vec<Option<&str>> = (units.iter())
        .map(|q| modules.get(&*named(em, q).inner.as_ref()?.0).copied())
        .collect();
    // An override needs what its text names. Its header says so for certain. A word that is spelled like a declaration
    // beside it may be a variable: it takes that declaration along only if the declaration needs no module ('perhaps', 'free').
    let text = |q: &QName| read(em, &key(named(em, q), modules));
    let texts: Vec<Option<String>> = units.iter().map(text).collect();
    let mut declares: Vec<(&str, usize)> = Vec::new();
    for i in all().filter(|&i| zone[i].is_none()) {
        declares.push((local(i), i));
        if let Defn::Data { cons, .. } = &em.lib.entries[&units[i]].defn {
            declares.extend(
                cons.iter()
                    .filter_map(|c| Some((&*em.names.get(c)?.local, i))),
            );
        }
        let text = texts[i].as_deref().unwrap_or_default();
        let heads =
            (text.lines()).filter(|l| !l.starts_with([' ', '-']) && Import::read(l).is_none());
        let heads = heads.filter_map(|l| super::without_marks(l).split(' ').next());
        declares.extend(heads.chain(drops(text)).map(|name| (name, i)));
    }
    let mut need = needs(em, units);
    let mut perhaps: Vec<Vec<usize>> = vec![Vec::new(); units.len()];
    let mut into: Vec<BTreeSet<&str>> = vec![BTreeSet::new(); units.len()];
    for (i, text) in texts.iter().enumerate() {
        let Some(text) = text else { continue };
        need[i].clear();
        for (line, import) in text.lines().filter_map(|l| Some((l, Import::read(l)?))) {
            let (path, listed) = use_group(line).unwrap_or((import.path(), Vec::new()));
            match library.module_at(path).and_then(|m| m.strip_prefix(file)) {
                Some("") => need[i].extend(
                    (declares.iter())
                        .filter(|(name, _)| listed.iter().any(|(l, _)| l == name))
                        .map(|(_, j)| *j),
                ),
                Some(below) => into[i].extend(below.strip_prefix('.').and_then(|s| modules.get(s))),
                None => {}
            }
        }
        if zone[i].is_none() {
            let words = words_cited(text);
            let cited = declares.iter().filter(|(name, _)| cites(&words, name));
            perhaps[i].extend(cited.map(|(_, j)| *j));
        }
    }
    for i in all() {
        into[i].extend(need[i].iter().filter_map(|&j| zone[j]));
        need[i].retain(|&j| zone[j].is_none());
        if let Some(own) = zone[i] {
            into[i].remove(own);
        }
    }
    let reach = |from: &mut dyn Iterator<Item = usize>, next: &dyn Fn(usize) -> Vec<usize>| {
        let (mut seen, mut stack) = (HashSet::new(), from.collect::<Vec<_>>());
        while let Some(i) = stack.pop() {
            if seen.insert(i) {
                stack.extend(next(i));
            }
        }
        seen
    };
    let members = |s: &str| all().filter(|&i| zone[i] == Some(s)).collect::<Vec<_>>();
    let needed_members = |i: usize| into[i].iter().flat_map(|s| members(s)).collect();
    let free = |j: &usize| {
        let below = reach(&mut std::iter::once(*j), &|k| need[k].clone());
        below.into_iter().all(|k| into[k].is_empty())
    };
    // Down go the modules that a declaration outside the modules needs, those that hold a record which the file passes on, and
    // what these need. A definition and a module of one name go down together, since either would hide the other from above.
    let mut namesakes: Vec<usize> = all().filter(|&i| zone[i] == Some(local(i))).collect();
    let (down, low) = loop {
        let outside = all().filter(|&i| zone[i].is_none());
        let mut from = outside.chain(namesakes.iter().flat_map(|&i| members(local(i))));
        let down: BTreeSet<&str> = (reach(&mut from, &needed_members).into_iter())
            .filter_map(|i| zone[i])
            .collect();
        let mut from = all().filter(|&i| down.contains(zone[i].unwrap_or(local(i))));
        let mut low = reach(&mut from, &|i| {
            let perhaps = perhaps[i].iter().copied().filter(free);
            need[i].iter().copied().chain(perhaps).collect()
        });
        low.retain(|&i| zone[i].is_none());
        let parted = |i: &&usize| {
            modules.contains(local(**i)) && !down.contains(local(**i)) && !namesakes.contains(i)
        };
        match low.iter().find(parted) {
            Some(&i) => namesakes.push(i),
            None => break (down, low),
        }
    };
    let woven = all().filter(|i| low.contains(i)).flat_map(|i| &into[i]);
    let in_a_circle = modules.iter().filter(|s| {
        let mut from = members(s).into_iter().flat_map(needed_members);
        (reach(&mut from, &needed_members).into_iter()).any(|i| zone[i] == Some(**s))
    });
    match woven.chain(in_a_circle).next() {
        Some(s) => Err(s),
        None => Ok((zone, down, low)),
    }
}
