// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The signature of a function that is still to be written, from its call in a hole.

use super::split::{fresh, with_edits};
use super::{Bound, Edit, Surface, SurfaceAnalysis, recovery, refine::parts, shown};
use crate::matter::{Matter, implicit_not_determined::Finding};
use crate::report::{DeclKind, Entry, EntryKind, Goal, abridged};
use crate::session::{CheckOptions, Checked, DeclReport};
use crate::token::{Rw, TokKind};
use antt_ide::TokenKind;

/// The answer of [`Surface::helper`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Helper {
    /// `h : T` or `pub h : T`, to stand above the hole's declaration, or above its `mutual` block, at the same margin
    pub signature: String,
    /// the call, with the variables added that `T` cannot take as implicit arguments
    pub call: String,
}

impl Surface {
    /// For the hole `{! h a b !}` that touches `offset`: a signature of `h` and a call that antt accepts with it. A variable that the signature needs and the call does not pass is implicit if it can be. An
    /// argument that is not a variable is replaced by a new variable in the types, if the call still checks. It mostly costs two or three checks. `Err`: why there is none, in words.
    pub fn helper(
        &self,
        text: (&str, &str),
        seen: &SurfaceAnalysis,
        offset: u32,
    ) -> Result<Helper, String> {
        let mut refused = false;
        let found = self.helper_shown(text, seen, offset, (false, &mut refused));
        // (an instance that is found at the hole may not be found above the declaration)
        let again = refused.then(|| self.helper_shown(text, seen, offset, (true, &mut refused)));
        found.or_else(|why| again.and_then(Result::ok).ok_or(why))
    }

    /// `refused_all`: each signature that was tried was refused.
    fn helper_shown(
        &self,
        (path, text): (&str, &str),
        seen: &SurfaceAnalysis,
        offset: u32,
        (implicits_shown, refused_all): (bool, &mut bool),
    ) -> Result<Helper, String> {
        let (hole, goals, inside) = seen.hole_to_fill(text, offset)?;
        let words = parts(&inside, " ");
        let is_a_name = |it: &str| fresh(it, &|_| true) == it;
        let Some((name, args)) = words.split_first().filter(|it| is_a_name(it.0)) else {
            return Err("write the call in the hole, as in `{! helper x y !}`".to_owned());
        };
        if args.iter().any(|it| it.starts_with(['{', '⦃'])) {
            return Err("remove the arguments in `{ }` and `⦃ ⦄` from the call".to_owned());
        }
        let [before] = goals else {
            return Err("this hole is checked in several cases. Split them first".to_owned());
        };
        let mut taken = Vec::from_iter(seen.names_at(hole.start).into_iter().map(|it| it.0));
        taken.extend(seen.names_at(text.len() as u32).into_iter().map(|it| it.0));
        if taken.iter().any(|it| it == name) {
            return Err(format!("`{name}` is taken. Give the function another name"));
        }
        taken.extend(before.context.iter().map(|it| it.name.clone()));
        taken.push(name.to_string());
        // (Each argument is bound by a `let`, so that the goal shows its type and uses its name. Terms go first, since a variable's type may show one.)
        let mut lets = Vec::new();
        for arg in args {
            let new = fresh("w", &|it| !taken.iter().any(|name| name == it));
            let variable = before.context.iter().rfind(|it| it.name == *arg);
            taken.push(new.clone());
            lets.push((new, *arg, variable.map_or(EntryKind::Def, |it| it.kind)));
        }
        let bound = [EntryKind::Def, EntryKind::Term].map(|kind| {
            let its = lets.iter().filter(|it| it.2 == kind);
            String::from_iter(its.map(|(new, arg, _)| format!("let {new} = {arg} in ")))
        });
        let (span, asked) = (hole.into(), format!("({}?)", bound.concat()));
        let at = hole.start + asked.len() as u32 - 2;
        let asked = Edit { span, text: asked };
        let under = |opts| CheckOptions {
            allow_holes: true,
            implicits_shown,
            ..opts
        };
        let first = (self.check_under((path, text), &mut vec![asked.clone()], under))
            .map_err(|why| format!("{why}. Put each argument that isn't a name in parentheses"))?;
        if let Some(refusal) = asked.refused(&first) {
            return Err(abridged(&refusal.words()));
        }
        let goal = (first.decls.iter().flat_map(|d| &d.goals)).find(|g| g.span.start == at);
        let goal = goal.ok_or(super::NO_HOLE)?;
        let top = |d: &&DeclReport| d.span.start <= hole.start && d.kind != DeclKind::Lifted;
        let begins = first.decls.iter().rfind(top).map_or(0, |d| d.span.start);
        let plain = recovery::without_comments(text);
        let (above, line) = (place_above(&plain, begins as usize), module_line(&plain));
        let binder = |name: &str| {
            let holds = |it: &&Bound| it.holds.contains(&hole.start) || line.contains(&it.at);
            (seen.bound.iter().filter(holds)).rfind(|it| it.is_a_variable && it.name == name)
        };
        let stays = |name: &str| binder(name).is_some_and(|it| it.at < begins);
        let own = || (seen.bound.iter()).filter(|it| (begins..hole.start).contains(&it.at));
        let levels = || {
            let levels = own().filter(|it| it.kind == TokenKind::Level);
            Vec::from_iter(levels.map(|it| (&*it.name, &plain[it.at as usize..])))
        };
        let instances = own().filter(|it| plain[..it.at as usize].trim_end().ends_with('⦃'));
        let instances = Vec::from_iter(instances.map(|it| &*it.name));
        let marks = plain.get(above.end..begins as usize).unwrap_or_default();
        let is_pub = marks.split_whitespace().any(|it| it == "pub");
        let mut why = String::new();
        let tries = [(true, &[][..]), (true, &instances), (false, &instances)];
        for (k, (abstracts, instances)) in tries.into_iter().enumerate() {
            if k == 1 && instances.is_empty() {
                continue;
            }
            let mut made = Telescope::of(goal, &stays, (&lets, abstracts), instances)?;
            let mut mark = "";
            loop {
                let ty = made.written();
                if !super::solve::is_whole(&ty) {
                    return Err(format!(
                        "part of the type is undetermined or too long to write out: `{ty}`"
                    ));
                }
                let passed = made.binders.iter().filter_map(|it| it.passed.as_deref());
                let call = Vec::from_iter([*name].into_iter().chain(passed)).join(" ");
                let signature = format!("{mark}{name}{} : {ty}", level_head(&levels(), &ty));
                let margin = &plain[above.clone()];
                let declared = Edit {
                    span: antt_ide::Span::new(above.end, above.end),
                    text: format!("{signature}\n{margin}{name} = ?\n\n{margin}"),
                };
                let called = format!("({call})");
                let mut edits = vec![declared, Edit { span, text: called }];
                let checked = self.check_with((path, text), &mut edits, true)?;
                let written = with_edits(text, &edits).1;
                let Err((refused, open)) = fits(&checked, name, &written, &first) else {
                    return Ok(Helper { signature, call });
                };
                why = refused;
                if made.passes(&open)? {
                } else if is_pub && mark.is_empty() {
                    mark = "pub ";
                } else {
                    break;
                }
            }
        }
        *refused_all = true;
        Err(why)
    }
}

/// Whether `checked` accepts the signature and the call, which stand at `written`, and refuses nothing that `before` accepts. If not: why, and the implicit arguments that are left open.
fn fits(
    checked: &Checked,
    name: &str,
    written: &[std::ops::Range<u32>],
    before: &Checked,
) -> Result<(), (String, Vec<String>)> {
    let [signature, call] = written else {
        let why = "antt can't put the signature and the call in their places because the result wouldn't parse";
        return Err((why.to_owned(), Vec::new()));
    };
    // (by declaration and kind, since the words can name a line that the new signature has moved)
    let is_new = |d: &DeclReport, error: &crate::elab::error::ElabError| {
        let its = before.decls.iter().filter(|it| it.name == d.name);
        !its.flat_map(|it| &it.errors)
            .any(|it| it.kind == error.kind)
    };
    let new = (checked.decls.iter()).flat_map(|d| d.errors.iter().filter(move |it| is_new(d, it)));
    if let Some(error) = checked.stopped.iter().chain(new).next() {
        let open = match error.message.matter() {
            Some(Matter::ImplicitNotDetermined(finding)) => match &**finding {
                Finding::ArgumentThatIsNeverInferred { argument, .. } => vec![argument],
                _ => Vec::new(),
            },
            _ => Vec::new(),
        };
        let open = open.iter().map(|it| it.spelled().to_owned()).collect();
        return Err((abridged(&error.words()), open));
    }
    #[expect(
        clippy::disallowed_methods,
        reason = "the check has ended, and nothing that is cached rests on this"
    )]
    let row = checked
        .table
        .rows()
        .map(|it| it.1)
        .filter(|it| signature.contains(&it.site.span.start))
        .filter(|it| antt_text::names::bare(&it.name) == name)
        .last();
    let positions = row
        .iter()
        .flat_map(|it| it.telescope.iter().zip(&it.determined));
    let mut open =
        positions.filter_map(|(x, how)| x.as_ref().filter(|x| !x.instance && how.is_none()));
    if let Some(last) = open.next_back() {
        let why = format!("the signature does not determine {}", last.shown());
        return Err((why, vec![last.name.clone()]));
    }
    let open = (checked.decls.iter())
        .flat_map(|d| (d.goals.iter().flat_map(|g| &g.decides)).chain(&d.obligations))
        .filter(|it| signature.contains(&it.span.start) || call.contains(&it.span.start));
    let open = Vec::from_iter(open.map(|it| &it.origin));
    let Some(first) = open.first() else {
        return Ok(());
    };
    let why = format!("the call leaves {} undetermined", first.describe);
    Err((
        why,
        open.iter().filter_map(|it| it.binder.clone()).collect(),
    ))
}

/// The margin of the line above which the signature goes: that of the declaration at `at`, or of its `mutual` line.
fn place_above(plain: &str, at: usize) -> std::ops::Range<usize> {
    let margin = |at: usize| {
        let from = plain[..at].rfind('\n').map_or(0, |it| it + 1);
        from..plain.len() - plain[from..].trim_start_matches(' ').len()
    };
    let own = margin(at);
    let further_out = |line: &&str| {
        !line.trim().is_empty() && line.len() - line.trim_start_matches(' ').len() < own.len()
    };
    let around = plain[..own.start].rsplit('\n').find(further_out);
    match around.filter(|it| it.trim() == "mutual") {
        Some(line) => margin(line.as_ptr() as usize - plain.as_ptr() as usize),
        None => own,
    }
}

/// Where the file's `module` line stands, if it has one.
fn module_line(plain: &str) -> std::ops::Range<u32> {
    let ends = |from: usize| {
        let mut breaks = plain[from..].match_indices('\n').map(|it| from + it.0);
        breaks
            .find(|at| !plain[at + 1..].starts_with(' '))
            .unwrap_or(plain.len())
    };
    let all = plain.lines().filter(|it| it.starts_with("mod"));
    let all = all.map(|it| it.as_ptr() as usize - plain.as_ptr() as usize);
    let all = all.map(|from| (from, &plain[from..ends(from)]));
    let is_it = |line: &str| match Vec::from_iter(line.split_whitespace())[..] {
        ["module" | "mod", next, ..] if next.split(['(', '{', '⦃', '[']).next() == Some("_") => {
            false
        }
        ["module", ..] | ["mod", .., "where"] => true,
        _ => false,
    };
    ({ all }.find(|it| is_it(it.1)))
        .map_or(0..0, |(from, it)| from as u32..(from + it.len()) as u32)
}

/// The bytes of a value that is written out, at most: a chain of `let`s can double at each link.
const LONGEST: usize = 4096;

struct Binder {
    name: String,
    ty: String,
    /// what the call passes for it; `None`: it is implicit
    passed: Option<String>,
    is_an_instance: bool,
}

/// The type of the signature.
struct Telescope<'g> {
    goal: &'g Goal,
    /// whether a variable is in scope above the declaration too
    stays: &'g dyn Fn(&str) -> bool,
    /// names that the signature does not bind, each with its value
    spelled_out: Vec<(&'g str, String)>,
    binders: Vec<Binder>,
    result: String,
}

impl<'g> Telescope<'g> {
    /// `lets`: the `let`'s name, the argument, and its kind as a variable or `Def`. `abstracts`: types show a term argument by its `let`'s name. `instances` are bound even if unused.
    fn of(
        goal: &'g Goal,
        stays: &'g dyn Fn(&str) -> bool,
        (lets, abstracts): (&[(String, &str, EntryKind)], bool),
        instances: &[&str],
    ) -> Result<Telescope<'g>, String> {
        let mut made = Telescope {
            goal,
            stays,
            spelled_out: Vec::new(),
            binders: Vec::new(),
            result: String::new(),
        };
        let is_kept = |name: &str| {
            abstracts && (lets.iter()).any(|it| it.0 == name && it.2 == EntryKind::Def)
        };
        // (one pass is enough: a value names earlier entries only)
        for it in goal.context.iter().chain(&goal.opened) {
            if let Some(value) = it.value.as_ref().filter(|_| !is_kept(&it.name)) {
                let value = Some(made.plain(&value.glued)).filter(|it| it.len() <= LONGEST);
                let value = value.unwrap_or("…".to_owned());
                made.spelled_out.push((&it.name, value));
            }
        }
        let mut result = made.plain(goal.goal.as_ref().map_or("?", |it| &it.glued));
        if !goal.boundary.is_empty() {
            let face = |it: &crate::report::Face| {
                let term = it.term.as_ref().map_or("?", |it| &it.glued);
                format!("{} ↦ {}", it.face, made.plain(term))
            };
            let faces = Vec::from_iter(goal.boundary.iter().map(face)).join(" | ");
            result = format!("{} [ {faces} ]", whole(&result));
        }
        if let Some(assumed) = &goal.cofibration {
            result = format!("[ {assumed} ] → {result}");
        }
        made.bind(instances.iter().map(|it| it.to_string()).collect())?;
        for it in &mut made.binders {
            it.is_an_instance = instances.contains(&&*it.name);
        }
        for (new, arg, kind) in lets {
            let typed = if made.entry(new).is_some() { new } else { *arg };
            let ty = (made.type_of(typed)).ok_or_else(|| too_long(arg))?;
            made.bind(names(&ty))?;
            let is_free = *kind != EntryKind::Def && !made.has(arg);
            made.binders.push(Binder {
                name: (if is_free { arg } else { &**new }).to_owned(),
                ty,
                passed: Some(arg.to_string()),
                is_an_instance: false,
            });
        }
        made.bind(names(&result))?;
        made.result = result;
        // (an implicit argument goes first, as far as its type allows)
        for k in 0..made.binders.len() {
            let named = names(&made.binders[k].ty);
            let holds = |it: &Binder| it.passed.is_none() || named.contains(&it.name);
            if made.binders[k].passed.is_none() {
                let to = (made.binders[..k].iter().rposition(holds)).map_or(0, |it| it + 1);
                made.binders[to..=k].rotate_right(1);
            }
        }
        Ok(made)
    }

    fn has(&self, name: &str) -> bool {
        (self.stays)(name) || self.binders.iter().any(|it| it.name == name)
    }

    fn entry(&self, name: &str) -> Option<&'g Entry> {
        self.goal.context.iter().rfind(|it| it.name == name)
    }

    fn type_of(&self, name: &str) -> Option<String> {
        let ty = self.entry(name)?.ty.as_ref().filter(|it| !it.cut)?;
        Some(self.plain(ty.stated.as_ref().unwrap_or(&ty.glued)))
    }

    /// Binds the variables among `named`, and those that their types name, as implicit arguments in the goal's order.
    fn bind(&mut self, mut named: Vec<String>) -> Result<(), String> {
        let mut wanted = Vec::new();
        for it in self.goal.context.iter().rev() {
            if named.contains(&it.name) && it.value.is_none() && !self.has(&it.name) {
                let ty = self.type_of(&it.name).ok_or_else(|| too_long(&it.name))?;
                named.extend(names(&ty));
                wanted.push(Binder {
                    name: it.name.clone(),
                    ty,
                    passed: None,
                    is_an_instance: false,
                });
            }
        }
        self.binders.extend(wanted.into_iter().rev());
        Ok(())
    }

    /// Makes the implicit arguments `open` explicit. Returns whether there was one.
    fn passes(&mut self, open: &[String]) -> Result<bool, String> {
        let mut any = false;
        for k in 0..self.binders.len() {
            let name = self.binders[k].name.clone();
            if self.binders[k].passed.is_none() && open.contains(&name) {
                if !self.entry(&name).is_some_and(|it| it.in_scope) {
                    return Err(format!(
                        "the call needs `{name}`, which isn't in scope here. Name it on the left of `=` first"
                    ));
                }
                (self.binders[k].passed, any) = (Some(name), true);
            }
        }
        Ok(any)
    }

    /// The printed `term`, with each name of [`Self::spelled_out`] replaced by its value.
    fn plain(&self, term: &str) -> String {
        let (mut all, mut end) = (String::new(), 0);
        for (at, name) in heads(term) {
            if let Some((_, new)) = self.spelled_out.iter().rfind(|it| it.0 == name) {
                all = all + &term[end..at] + &whole(new);
                end = at + name.len();
            }
        }
        all + &term[end..]
    }

    fn written(&self) -> String {
        let (mut all, mut after_a_binder) = (String::new(), false);
        for (k, it) in self.binders.iter().enumerate() {
            let (name, ty) = (&it.name, &it.ty);
            let later = self.binders[k + 1..].iter().map(|it| &it.ty);
            let is_named = (later.chain([&self.result])).any(|it| names(it).contains(name));
            let arrow = if after_a_binder { "→ " } else { "" };
            after_a_binder = is_named || it.passed.is_none();
            all += &match it.passed {
                None if it.is_an_instance => format!("⦃{name} : {ty}⦄ "),
                None => crate::names::braces(format!("{name} : {ty}")) + " ",
                _ if is_named => format!("({name} : {ty}) "),
                _ if parts(ty, " → ").len() > 1 => format!("{arrow}({ty}) → "),
                _ => format!("{arrow}{ty} → "),
            };
        }
        all + if after_a_binder { "→ " } else { "" } + &self.result
    }
}

fn too_long(what: &str) -> String {
    format!("the type of `{what}` is too long to write out")
}

/// The plain names of the printed `term` and the first names of its dotted ones, each with its place. Labels, as `x` in `{x = e}`, are left out.
fn heads(term: &str) -> Vec<(usize, String)> {
    use TokKind::{LBrace, LInstance, Name, QName, Semi};
    let plain = shown::without_marks(term);
    let tokens = shown::tokens_of(&plain, 0..plain.len());
    let head = |(k, it): (usize, &crate::token::Token)| {
        let kind = |at: Option<usize>| Some(tokens.get(at?)?.kind);
        let is_a_label = matches!(kind(k.checked_sub(1)), Some(LBrace | LInstance | Semi))
            && matches!(kind(Some(k + 1)), Some(TokKind::Rw(Rw::Eq | Rw::Colon)));
        let first = it.span.text(&plain).split('.').next()?;
        (matches!(it.kind, Name | QName) && !is_a_label)
            .then(|| (it.span.start as usize, first.to_owned()))
    };
    tokens.iter().enumerate().filter_map(head).collect()
}

fn names(term: &str) -> Vec<String> {
    heads(term).into_iter().map(|it| it.1).collect()
}

/// `term`, in parentheses if it has several words.
fn whole(term: &str) -> String {
    match parts(term, " ").len() {
        1 => term.to_owned(),
        _ => format!("({term})"),
    }
}

/// The `{ℓ κ}` for the levels that `ty` names. Each of `levels` is a name and the source from its binder on. A bound that names a level which `ty` lacks is left out, since no call would determine that level.
fn level_head(levels: &[(&str, &str)], ty: &str) -> String {
    let (named, mut wanted) = (names(ty), Vec::<(&str, String)>::new());
    let is_lacking = |it: &String| !named.contains(it) && levels.iter().any(|level| level.0 == it);
    for &(name, from) in levels {
        let end = |it: &str| {
            let mut depth = 0;
            it.find(|c| {
                depth += i32::from(c == '(') - i32::from(c == ')');
                depth < 0 || c == '}'
            })
        };
        let bound = from[name.len()..].trim_start().strip_prefix('≥');
        let bound = (bound.and_then(|it| Some(it[..end(it)?].trim())))
            .filter(|it| !names(it).iter().any(is_lacking));
        if named.iter().any(|it| it == name) && wanted.iter().all(|it| it.0 != name) {
            wanted.push((
                name,
                bound.map_or(name.to_owned(), |it| format!("({name} ≥ {it})")),
            ));
        }
    }
    let inside = match &Vec::from_iter(wanted.iter().map(|it| &*it.1))[..] {
        [] => return String::new(),
        [one] => (one.strip_prefix('(').map_or(*one, |it| &it[..it.len() - 1])).to_owned(),
        all => all.join(" "),
    };
    format!(" {}", crate::names::braces(inside))
}
