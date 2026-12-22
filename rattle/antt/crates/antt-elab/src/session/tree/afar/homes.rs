// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the modules of a library's dependencies that export a name which a file uses and does not have in scope, or asks of another module. It reads their texts, after a check that refused such a name.
//! (The file's own library is left out: a line to one of its modules could close a cycle. Not so where the module that was asked brings the name in itself.)

use super::{Held, Map, OfFiles, first_name, passed_on_beside};
use crate::elab::error::ElabError;
use crate::exports::{self, What};
use crate::hash::TextSet;
use crate::matter::scope::FurtherOfADottedName as Further;
use crate::matter::scope::{Finding, Guess, Hint, Unbound};
use crate::matter::{Added, Matter, NamedItem};
use crate::message::{Import, Message, OwnScope, WhyNot};
use crate::nearest::folded;
use crate::project::Project;
use crate::session::tree::{Found, Header};
use crate::session::{ModuleText, Modules, found};
use crate::token::{ESCAPE_CLOSE, ESCAPE_OPEN, is_name_char};
use antt_terms::StackBudget;
use antt_text::atoms::{atoms, canonical};

/// The most `use` lines that one refusal gives.
const SHOWN: usize = 3;
/// [`exported`] skips a text of more bytes.
const LONGEST_TEXT: usize = 1 << 20;

/// A name that is missing, and what stands before its dot.
type Missed = (String, Option<String>);

/// What `message` misses. For a name in a term, `None` if the message says more, offers a name that is in scope or has the same letters, or the name looks like a variable's.
fn missed(message: &Message) -> Option<Missed> {
    let Matter::Scope(found) = message.matter()? else {
        return None;
    };
    match &**found {
        Finding::NotInScope { what } if matches!(what.why, Unbound::NothingMoreIsKnown) => {
            let name = canonical(what.name.spelled());
            let no_near_name = match &what.guess {
                Some(Guess::DidYouMean {
                    name: near, add, ..
                }) => add.is_some() && folded(near.spelled()) != folded(&name),
                guess => guess.is_none(),
            };
            (no_near_name && !crate::names::like_a_variable(&name) && what.option_of.is_none())
                .then(|| (name.into_owned(), None))
        }
        Finding::NoSuchName { refused, leaf, .. } => match &refused.why {
            WhyNot::NoSuchName { name, .. } if leaf.renamed.is_none() => Some((name.clone(), None)),
            _ => None,
        },
        Finding::NothingBeforeTheDotIsInScope { what }
            if matches!(what.further, Further::PerhapsABindersDot) =>
        {
            let [last, before] = [&what.last, &what.before].map(|it| canonical(it.spelled()));
            Some((last.into_owned(), Some(before.into_owned())))
        }
        _ => None,
    }
}

/// The module that `message` says keeps a name to itself, with that name; and, if a `use` line asked for it, the name that the line was to bring.
fn kept_back(message: &Message) -> Option<(Held, Option<String>)> {
    let Matter::Scope(found) = message.matter()? else {
        return None;
    };
    let (name, hint, brings) = match &**found {
        Finding::NoSuchName { leaf, hint, .. } => {
            let brings = leaf.renamed.as_ref().unwrap_or(&leaf.name);
            (&leaf.name, hint, Some(brings))
        }
        Finding::NoSuchNameBehindAModule { name, hint, .. } => (name, hint, None),
        _ => return None,
    };
    let Hint::PrivateTo { module } = &**hint.as_ref()? else {
        return None;
    };
    let plain = |it: &NamedItem| canonical(it.spelled()).into_owned();
    let held = (module.0.whole()?.to_string(), plain(name));
    Some((held, brings.map(plain)))
}

/// Whether [`tell_where_names_are`] may have something to say of `refusal`.
pub fn misses_a_name(refusal: &ElabError) -> bool {
    missed(&refusal.message).is_some() || kept_back(&refusal.message).is_some()
}

/// Whether `name` has several runs of small letters and digits, so that it may be meant in another case, or with other joints.
fn has_words(name: &str) -> bool {
    let words = name.split(|c: char| !c.is_lowercase() && !c.is_ascii_digit());
    words.filter(|word| !word.is_empty()).nth(1).is_some()
}

/// `name`, and those of its parts by which an operator is looked for: the first, and each that has no letter.
fn keys(name: &str) -> impl Iterator<Item = &str> {
    let parts = atoms(name).enumerate();
    let parts = parts.filter(|(k, part)| *k == 0 || !part.contains(char::is_alphabetic));
    parts.map(|it| it.1).chain([name])
}

/// A module's name, its text, and its refusals.
pub type Reported<'r> = (&'r str, &'r str, Vec<&'r mut ElabError>);

/// Adds to each refusal of a missing name in `modules` the `use` lines that would bring the name. `stack`: the calling thread's.
pub fn tell_where_names_are(project: &Project, stack: StackBudget, modules: Vec<Reported<'_>>) {
    let dependencies = |from: &str| {
        let own = project.library(first_name(from));
        let all = own.iter().flat_map(|it| &project.libraries[*it].deps);
        let all = (all.filter(|it| Some(**it) != own)).map(|it| &project.libraries[*it]);
        Vec::from_iter(
            all.filter(|it| it.src().is_some())
                .map(|it| it.name.clone()),
        )
    };
    let mut files = passed_on_beside(&[], project, Default::default());
    files.reader.through = Some(project.libraries.iter().map(|it| it.name.clone()).collect());
    files.reader.tree.stack = stack;
    let mut modules = modules;
    for it in &mut modules {
        tell_where_kept_names_are(&mut files, it, &dependencies(it.0), stack);
    }
    let refusals = modules.iter().flat_map(|it| &it.2);
    let wanted = TextSet::from_iter(refusals.filter_map(|e| Some(missed(&e.message)?.0)));
    if wanted.is_empty() {
        return;
    }
    let mut files = passed_on_beside(&[], project, Default::default());
    let mut named = Exported::default();
    let letters = wanted.sorted().filter(|it| has_words(it));
    let letters = TextSet::from_iter(letters.map(|it| format!(" {}", folded(it))));
    let mut each = |it: &ModuleText| exported(it, [&wanted, &letters], stack, &mut named);
    (modules.iter()).for_each(|it| files.read(&dependencies(it.0), stack, &mut each));
    (named.values_mut()).for_each(|items| items.sort_by(|a, b| a.0.cmp(&b.0)));
    let mut homes = Homes {
        named,
        files,
        stack,
        items: Map::default(),
    };
    for it in modules {
        let libraries = dependencies(it.0);
        homes.tell(it, &libraries);
    }
}

/// Adds the line for the item to each refusal of a name that the asked module only brings in for itself. It reads no module but those through which the name comes. Such a refusal
/// stays on the list only if the item's own module is out of reach, so that another may pass it on.
fn tell_where_kept_names_are(
    files: &mut OfFiles,
    (from, src, refusals): &mut Reported<'_>,
    libraries: &[String],
    stack: StackBudget,
) {
    let kept = |e: &&mut ElabError| kept_back(&e.message).is_some();
    let parsed = (refusals.iter().any(kept))
        .then(|| crate::parse_file_with(src, stack, &Default::default()).ok());
    let Some((toks, cst)) = parsed.flatten() else {
        return;
    };
    let OfFiles {
        reader, resolve, ..
    } = files;
    let scope = OwnScope::of_a_text(src, &toks, &cst, &[]).among(&resolve.mounts(from));
    let header = Header::of_cst(src, &toks, &cst);
    let has_a_glob = header.paths.iter().any(|it| it.whole.ends_with(".*"));
    let taken = |name: &str| {
        let is = |t| toks.text(src, t) == name;
        has_a_glob || scope.covers(name) || cst.binds(is) || cst.has_a_field(is)
    };
    // `Some(None)`: it stays on the list
    let mut line_for = |(held, brings): (Held, Option<String>)| {
        let meant = reader.meant((&held.0, &held.1), &held.0, true, resolve)?;
        let [(module, item)] = &meant[..] else {
            return None;
        };
        let library = first_name(module);
        let built_in = library == crate::session::PRIM_MODULE_NAME;
        let near = library == first_name(from) || libraries.iter().any(|it| it == library);
        let free = brings.is_some() || !taken(item);
        ((near || built_in) && module != from && free).then_some(())?;
        if !built_in {
            let reach = reader.tree.out_of_a_texts_reach(module, from, resolve);
            if *module == held.0 || reach.is_some() {
                return Some(None);
            }
            let text = resolve.read(module).ok()?;
            let (toks, cst) = crate::parse_file_with(&text.src, stack, &Default::default()).ok()?;
            let mut rows = exports::list(module, &text.src, &toks, &cst).into_iter();
            rows.find(|row| row.name == *item && !matches!(row.what, What::Field { .. }))?;
        }
        let mut line = Import::of(module, item);
        line.name_as = brings.clone().filter(|it| it != item);
        scope.spell(&mut line);
        line.behind_package |= has_a_glob;
        Some(Some(Added::ALibraryHasTheName {
            name: found::spelled(crate::names::written(item).into_owned()),
            respelled: true,
            on_a_line: brings.is_some(),
            lines: vec![line],
        }))
    };
    refusals.retain_mut(
        |refusal| match kept_back(&refusal.message).map(&mut line_for) {
            Some(Some(Some(added))) => {
                (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
                false
            }
            Some(None) => false,
            _ => true,
        },
    );
}

/// By wanted name, the items that have it among their [`keys`]. By a space and the [`folded`] form of a wanted name that [`has_words`], the items that fold to it.
type Exported = std::collections::BTreeMap<String, Vec<Held>>;

/// Whether `src` may export a name of which `is` holds. It goes by the word behind a `pub` and its marks, and by all words below a `pub data`; in doubt it says yes.
pub(crate) fn may_export(src: &str, is: impl Fn(&str) -> bool) -> bool {
    // (the column of the line of a `pub` that has no name yet, and that of a `pub data` whose constructors may follow)
    let (mut marked, mut data) = (None, None);
    let exports = |line: &str| {
        let code = line.trim_start_matches(' ');
        let at = line.len() - code.len();
        if code.is_empty() || code.starts_with("--") {
            return false;
        }
        let goes_on = code.starts_with(['}', ')', ']', '⦄', '!']);
        data = data.filter(|&column| at > column || goes_on);
        if marked.is_none() && data.is_none() && !code.contains("pub") {
            return false;
        }
        let cut = code.split(" --").next().filter(|_| !code.contains('"'));
        let code = cut.unwrap_or(code);
        let mut escaped = false;
        let parts = |c| {
            let was = std::mem::replace(&mut escaped, c != ESCAPE_CLOSE);
            escaped &= was || c == ESCAPE_OPEN;
            !(was || escaped || is_name_char(c))
        };
        let mut words = code.split(parts).filter(|it| !it.is_empty());
        let is = |word| is(&crate::names::spelled(word));
        code.contains("--")
            || code.matches(ESCAPE_OPEN).count() != code.matches(ESCAPE_CLOSE).count()
            || words.any(|word| match word {
                "pub" | "data" => {
                    marked = marked.filter(|it| *it < at).or(marked.map(|_| at));
                    marked = marked.or((word == "pub").then_some(at));
                    data = data.or(marked.filter(|_| word == "data"));
                    false
                }
                "unfoldable" | "abbrev" | "axiom" | "record" | "ruleset" | "unfolding" => false,
                "pattern" | "instance" | "instances" => is(word),
                _ => (marked.take().is_some() || data.is_some()) && is(word),
            })
    };
    src.contains("-}") || src.lines().any(exports)
}

/// Adds what `text` exports. `letters`: the keys that begin with a space.
fn exported(
    text: &ModuleText,
    [wanted, letters]: [&TextSet<String>; 2],
    stack: StackBudget,
    to: &mut Exported,
) {
    let holds = |name: &str| {
        let name = canonical(name);
        keys(&name).any(|it| wanted.contains(it))
            || !letters.is_empty() && letters.contains(&format!(" {}", folded(&name)))
    };
    if text.src.len() > LONGEST_TEXT || !may_export(&text.src, holds) {
        return;
    }
    let Ok((toks, cst)) = crate::parse_file_with(&text.src, stack, &Default::default()) else {
        return;
    };
    let rows = exports::list(&text.name, &text.src, &toks, &cst).into_iter();
    for row in rows.filter(|row| !matches!(row.what, What::Field { .. })) {
        let own = antt_text::names::bare(&row.name);
        let by_letters = format!(" {}", folded(own));
        let keys = keys(own).filter(|it| wanted.contains(*it));
        for key in keys.chain(letters.contains(&by_letters).then_some(&*by_letters)) {
            let (items, item) = (
                to.entry(key.to_string()).or_default(),
                (text.name.clone(), row.name.clone()),
            );
            if !items.contains(&item) {
                items.push(item);
            }
        }
    }
}

/// A path by which a `use` line comes to an item.
struct Way {
    path: String,
    /// the module that the path names
    module: String,
    /// the module that a text must be able to name to write the path
    holder: String,
}

/// An item's ways, and the modules that its module's `use` lines name. First the way by its own module, which loads the least, then the shortest.
type Known = std::rc::Rc<(Vec<Way>, Vec<String>)>;

struct Homes {
    files: OfFiles,
    stack: StackBudget,
    /// what [`exported`] found
    named: Exported,
    /// what [`Homes::known`] found
    items: Map<(Held, bool), Known>,
}

impl Homes {
    fn tell(&mut self, (from, src, refusals): Reported<'_>, libraries: &[String]) {
        let Ok((toks, cst)) = crate::parse_file_with(src, self.stack, &Default::default()) else {
            return;
        };
        if self.files.resolve.named_whole(from).is_err() {
            return;
        }
        let header = Header::of_cst(src, &toks, &cst);
        // (what a glob brings may hide a library's name)
        let has_a_glob = header.paths.iter().any(|it| it.whole.ends_with(".*"));
        let scope = OwnScope::of_a_text(src, &toks, &cst, &[]);
        let scope = scope.among(&self.files.resolve.mounts(from));
        let imported = modules_of(self.found(from, &header));
        let is = |name: &str, t| toks.text(src, t) == name;
        let bound = std::cell::RefCell::new(TextSet::default());
        cst.binds(|t| {
            bound.borrow_mut().insert(toks.text(src, t));
            false
        });
        let bound = bound.into_inner();
        let own = |name: &str| {
            scope.covers(name) || bound.contains(name) || cst.has_a_field(|t| is(name, t))
        };
        let mut told: Map<(Missed, bool), Option<Added>> = Map::default();
        let mut parts = TextSet::default();
        for refusal in refusals {
            let Some(missed) = missed(&refusal.message) else {
                continue;
            };
            // (a refused `use` line itself writes the name, so the file's own names do not rule it out)
            let code = refusal.message.matter().map(|it| it.code());
            let key = (missed, code == Some("module-has-no-such-name"));
            // (the line that is advised for an operator also brings its later parts)
            if parts.contains(&key.0.0) {
                continue;
            }
            let added = told.entry(key).or_insert_with_key(|(missed, on_a_line)| {
                let own = |name: &str| !on_a_line && own(name);
                let (name, before) = missed;
                if own(before.as_ref().unwrap_or(name)) {
                    return None;
                }
                let found = self.lines_for(missed, (from, &imported), libraries, &scope);
                let meant = &found.first()?.1;
                if before.is_none() && own(meant) {
                    return None;
                }
                parts.extend(atoms(meant).skip(1).map(str::to_string));
                let spelled_so = found.iter().filter(|(_, it)| it == meant).take(SHOWN);
                let mut lines = Vec::from_iter(spelled_so.map(|(line, _)| line.clone()));
                (lines.iter_mut()).for_each(|line| line.behind_package |= has_a_glob);
                let whole = (before.iter().map(|it| format!("{it}."))).collect::<String>() + meant;
                Some(Added::ALibraryHasTheName {
                    name: found::spelled(crate::names::written(&whole).into_owned()),
                    respelled: !keys(meant).any(|key| key == name),
                    on_a_line: *on_a_line,
                    lines,
                })
            });
            if let Some(added) = added {
                (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
            }
        }
    }

    /// A line for each item of `libraries` that has the name among its [`keys`], or else folds alike; each with the item's name. For a dotted name the line brings a module or a block that is
    /// named as what stands before the dot. Items outside blocks come first, and of those alike the ones whose module shares more of `imported`.
    fn lines_for(
        &mut self,
        (name, before): &Missed,
        (from, imported): (&str, &[String]),
        libraries: &[String],
        scope: &OwnScope,
    ) -> Vec<(Import, String)> {
        let by_letters = || self.named.get(&format!(" {}", folded(name)));
        let items = (self.named.get(name).or_else(by_letters)).cloned();
        let mut lines = Vec::new();
        for item in items.into_iter().flatten() {
            let own = antt_text::names::bare(&item.1);
            // (an operator's part does not stand behind a module's name)
            if before.is_some() && folded(own) != folded(name) {
                continue;
            }
            // (for an item of named blocks the line brings the innermost)
            let blocks = &item.1[..item.1.len() - own.len()];
            let innermost = blocks.split('.').rfind(|it| !it.is_empty());
            if before.is_some() && innermost.is_some() && innermost != before.as_deref() {
                continue;
            }
            let down = |to: &str| [to, ".", blocks].concat().trim_end_matches('.').to_string();
            let line = |way: &Way| {
                let mut line = match before {
                    Some(_) => Import::module(&down(&way.module)).by_the_path(&down(&way.path)),
                    None => Import::of(&way.module, &item.1).by_the_path(&way.path),
                };
                scope.spell(&mut line);
                line
            };
            // (the other ways want the lines of every module that passes something on)
            lines.extend([false, true].into_iter().find_map(|all| {
                let known = self.known(&item, all);
                let OfFiles {
                    reader, resolve, ..
                } = &mut self.files;
                let way = known.0.iter().find(|way| {
                    libraries.iter().any(|it| it == first_name(&way.holder))
                        && (before.iter()).all(|it| line(way).path.rsplit('.').next() == Some(it))
                        && (reader.tree.out_of_a_texts_reach(&way.holder, from, resolve)).is_none()
                })?;
                let shared = imported.iter().filter(|it| known.1.contains(it)).count();
                let rank = (own != item.1, std::cmp::Reverse(shared), way.path.len());
                Some((rank, line(way), own.to_string()))
            }));
        }
        lines.sort_by_key(|it| it.0);
        lines.dedup_by(|a, b| a.1 == b.1);
        lines.into_iter().map(|it| (it.1, it.2)).collect()
    }

    /// The ways are by the item's module; and, with `all`, by one that passes the item on under its name, and by one that has a line which passes its module on by `mod` lines alone.
    fn known(&mut self, item: &Held, all: bool) -> Known {
        let key = (item.clone(), all);
        if let Some(known) = self.items.get(&key) {
            return known.clone();
        }
        let mut names = Vec::new();
        if all {
            self.files.take_the_lines();
            names = (self.files).may_denote((&item.0, Some(&item.1)), |_| true);
            names.retain(|it| it.1 == item.1);
            names.extend(self.files.may_denote((&item.0, None), |_| true));
            self.files.follow(&names, self.stack);
        }
        let rows = self.files.rows(&names).filter(|row| row.module == item.0);
        let way = |path: String, module: &str, holder: &str| Way {
            path,
            module: module.to_string(),
            holder: holder.to_string(),
        };
        let mut ways = vec![way(item.0.clone(), &item.0, &item.0)];
        for row in rows.cloned().collect::<Vec<_>>() {
            let direct = |(local, it): &(String, Found)| {
                *local == row.spelling && it.all && it.module.as_ref() == Ok(&item.0)
            };
            if row.item.as_ref() == Some(&item.1) {
                ways.push(way(row.holder.clone(), &row.holder, &row.holder));
            } else if row.item.is_none() && self.found_in(&row.holder).iter().any(direct) {
                let path = format!("{}.{}", row.holder, row.spelling);
                ways.push(way(path, &row.module, &row.holder));
            }
        }
        let OfFiles {
            reader, resolve, ..
        } = &mut self.files;
        let mut refused = |it: &str| {
            let header = reader.tree.header_of(it, resolve).ok().flatten();
            header.is_some_and(|it| reader.is_refused(&it, resolve))
        };
        ways.retain(|way| !refused(&way.module) && !refused(&way.holder));
        ways.sort_by_key(|way| (way.holder != item.0, way.path.len(), way.path.clone()));
        let known = Known::new((ways, modules_of(self.found_in(&item.0))));
        self.items.insert(key, known.clone());
        known
    }

    /// Where each path of `header`, the module `of`'s, leads, with the name that it brings.
    fn found(&mut self, of: &str, header: &Header) -> Vec<(String, Found)> {
        let found = (self.files.reader.tree).find_all(header, of, &mut self.files.resolve);
        (header.paths.iter().map(|it| it.local.clone()).zip(found)).collect()
    }

    /// [`Homes::found`] of the header of `module`.
    fn found_in(&mut self, module: &str) -> Vec<(String, Found)> {
        let header = (self.files.reader.tree).header_of(module, &mut self.files.resolve);
        (header.ok().flatten()).map_or(Vec::new(), |it| self.found(module, &it))
    }
}

fn modules_of(found: Vec<(String, Found)>) -> Vec<String> {
    found
        .into_iter()
        .filter_map(|it| it.1.module.ok())
        .collect()
}
