// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an author's import says, from antt's parser alone.

use std::collections::BTreeMap;
use std::collections::BTreeSet;

use antt_elab::cst;
use antt_elab::cst::Decl;
use antt_elab::cst::UseLeaf;
use antt_elab::layout::layout;
use antt_elab::names::Name;
use antt_elab::parse::parse;
use antt_elab::plugin::Plugins;
use antt_elab::plugin::names_in_term;
use antt_elab::span::Span;
use antt_elab::token::Guests;
use antt_elab::token::TokKind;
use antt_elab::token::Tokens;
use antt_elab::token::lex;
use antt_terms::StackBudget;

use crate::outline::Names;
use crate::outline::unescaped;
use crate::project::JOINER;
use crate::project::Path;
use crate::report::NO_LOCATION;
use crate::stacks::on_large_stack;
use crate::term::Snippet;

/// Where an operator takes an argument.
pub(crate) const HOLE: char = '◌';

/// What stands for the module, before its arguments. No import can have such a name, and it fits on any line
/// that has a path.
pub(crate) const APPLIED: &str = "M-";

pub(crate) type Words = BTreeSet<String>;

#[derive(Clone, Hash)]
pub(crate) struct Line {
    pub(crate) from: Path,
    /// What it gives to that module, if that is only levels.
    pub(crate) levels: Vec<Level>,
    /// Otherwise `APPLIED` with all the arguments.
    pub(crate) terms: Option<Snippet>,
    /// What the arguments name.
    pub(crate) words: Words,
    /// The levels and the binders among those.
    pub(crate) generics: Vec<String>,
    pub(crate) brings: Brings,
}

/// The greatest of a constant, and of some steps above each of these levels.
#[derive(Clone, Default, Hash)]
pub(crate) struct Level {
    pub(crate) constant: u32,
    pub(crate) above: BTreeMap<String, u32>,
}

#[derive(Clone, Hash)]
pub(crate) enum Brings {
    /// The module itself, under this name.
    Module(String),
    /// Some of its items, each with its name in a snippet.
    Items(Vec<(String, String)>),
    /// It is refused, since its library is an indirect dependency's.
    Nothing,
}

/// An import's module, the text of its `terms`, and each of its `words`. Any other text has no names.
pub fn names_in_import(text: &str) -> Names {
    let Some(line) = Line::read(text) else {
        return Names(Vec::new());
    };
    let terms = line.terms.map(|it| it.text).unwrap_or_default();
    let mut names = vec![line.from.names().join("."), terms];
    names.extend(line.words);
    Names(names)
}

/// What a snippet's path stands for, if an import brings its first name.
pub fn whole_paths(import: &str, path: &str) -> Names {
    let Some(line) = Line::read(import) else {
        return Names(Vec::new());
    };
    let (first, rest) = path.split_at(path.find('.').unwrap_or(path.len()));
    let from = line.from.names().join(".");

    Names(match &line.brings {
        Brings::Module(alias) if alias == first && !rest.is_empty() => vec![from + rest],
        Brings::Module(_) | Brings::Nothing => Vec::new(),
        Brings::Items(items) => {
            let called = items.iter().filter(|(_, alias)| alias == first);
            Vec::from_iter(called.map(|(item, _)| format!("{from}.{item}{rest}")))
        }
    })
}

impl Line {
    /// The text has to be one import, with no mark such as `pub`.
    pub(crate) fn read(text: &str) -> Option<Line> {
        let text = text.to_string();
        on_large_stack(move |stack| read_line(&text, stack))
    }

    pub(crate) fn may_be_used_by(&self, words: &Words) -> bool {
        let is_used = |name: &String| parts(name).all(|it| words.contains(it));
        match &self.brings {
            Brings::Module(alias) => is_used(alias),
            Brings::Items(items) => items.iter().any(|(_, alias)| is_used(alias)),
            Brings::Nothing => true,
        }
    }
}

/// The words of an operator, or else just the name.
pub(crate) fn parts(name: &str) -> impl Iterator<Item = &str> {
    name.split(HOLE).filter(|it| !it.is_empty())
}

/// The parts of each name that a term takes from the scope around it. Any name in a pattern may be one.
pub(crate) fn free_words(term: &Snippet) -> Option<Words> {
    let text = placed(term);
    on_large_stack(move |stack| free_words_in(&text, stack))
}

fn placed(term: &Snippet) -> String {
    " ".repeat(term.column as usize) + &term.text
}

fn free_words_in(text: &str, stack: StackBudget) -> Option<Words> {
    let (plugins, whole) = (Plugins::default(), Span::new(0, text.len()));
    let names = names_in_term(text, whole, &[], Guests::new(&plugins, stack)).ok()?;

    let free = names.mentioned.iter().filter(|it| it.binder.is_none());
    let matched = names.bound.iter().filter(|it| it.in_pattern);
    let all = free.map(|it| it.head()).chain(matched.map(|it| &*it.name));
    Some(all.flat_map(parts).map(String::from).collect())
}

fn read_line(file: &str, stack: StackBudget) -> Option<Line> {
    let tokens = layout(file, lex(file).ok()?).ok()?;
    let tree = parse(file, &tokens, stack).ok()?;
    let [only] = tree.file[..] else { return None };
    let Decl::Use(line) = tree.decl(only) else {
        return None;
    };

    let (levels, terms) = match &line.applied {
        None => (&[][..], None),
        Some(applied) if applied.rest.is_some() => return None,
        Some(applied) => match &applied.levels {
            Some(levels) => (&levels[..], None),
            None => {
                let ends = [applied.head(&tree), tree.expr_toks(applied.whole).1];
                let [start, end] = ends.map(|it| tokens.span(it).end as usize);
                (&[][..], Some(application(&file[..start], &file[start..end])))
            }
        },
    };
    let levels = levels.iter().map(|it| read_level(file, &tokens, it));
    let levels: Vec<Level> = levels.collect::<Option<_>>()?;
    let words = match &terms {
        Some(terms) => free_words_in(&placed(terms), stack)?,
        None => levels.iter().flat_map(|it| it.above.keys()).cloned().collect(),
    };

    let leaves = tree.uses();
    let (module, brings) = match &leaves[..] {
        [leaf] if leaf.groups.is_empty() => {
            (leaf.path, Brings::Module(name_of(file, &tokens, leaf)?))
        }
        _ => {
            let items = leaves.iter().map(|it| read_item(file, &tokens, it));
            let items = Brings::Items(items.collect::<Option<_>>()?);
            (*leaves.first()?.groups.first()?, items)
        }
    };

    let mut from = Path::default();
    for name in unescaped(tokens.text(file, module)).split('.') {
        // It would reach a library by antt's own name for it, past every check of the path.
        if name.contains(JOINER) {
            return None;
        }
        from.push(name);
    }
    Some(Line {
        from,
        levels,
        terms,
        words,
        generics: Vec::new(),
        brings,
    })
}

/// Blanks all that is before the arguments, and ends it in `APPLIED`. So they keep their lines and columns.
fn application(before: &str, arguments: &str) -> Snippet {
    let mut blank = before.replace(|it| it != '\n', " ");
    blank.truncate(blank.len() - APPLIED.len());
    Snippet {
        text: blank + APPLIED + arguments,
        column: 0,
        location_id: NO_LOCATION,
        level: String::new(),
    }
}

fn read_item(file: &str, tokens: &Tokens, leaf: &UseLeaf) -> Option<(String, String)> {
    let is_plain = leaf.groups.len() == 1 && tokens.kind(leaf.path) == TokKind::Name;
    let item = is_plain.then(|| tokens.text(file, leaf.path).to_string())?;
    Some((item, name_of(file, tokens, leaf)?))
}

/// What a snippet calls it. There is no glob, since an antt name can be almost any token, and the author
/// should spell out each one.
fn name_of(file: &str, tokens: &Tokens, leaf: &UseLeaf) -> Option<String> {
    if leaf.syntax || leaf.glob(file, tokens) {
        return None;
    }
    match leaf.alias {
        Some(alias) => {
            let alias = Name::read_to_bind(tokens.written(file, alias)).ok()?;
            Some(alias.canonical().to_string())
        }
        None => tokens.text(file, leaf.path).rsplit('.').next().map(unescaped),
    }
}

fn read_level(file: &str, tokens: &Tokens, whole: &cst::Level) -> Option<Level> {
    let plus = |steps: u32, number| steps.checked_add(tokens.text(file, number).parse().ok()?);

    let (mut level, mut pending) = (Level::default(), vec![(whole, 0)]);
    while let Some((part, steps)) = pending.pop() {
        match part {
            cst::Level::Num(number) => level.constant = level.constant.max(plus(steps, *number)?),
            cst::Level::Var(name) if tokens.kind(*name) == TokKind::Name => {
                let most = level.above.entry(tokens.text(file, *name).to_string());
                let most = most.or_default();
                *most = steps.max(*most);
            }
            cst::Level::Var(_) => return None,
            cst::Level::Plus(inner, _, number) => pending.push((inner, plus(steps, *number)?)),
            cst::Level::Max(left, _, right) => pending.extend([(&**left, steps), (right, steps)]),
            cst::Level::Paren { inner, .. } => pending.push((inner, steps)),
        }
    }
    Some(level)
}
