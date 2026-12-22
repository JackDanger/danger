// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the names in a text that the editor shows (a goal, a type, a signature, a message) and where each is declared. What antt prints reads back where it is
//! shown, so names are looked up in the file's tables. This is no scope check, and a name may lead to several items.

#![expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "read when the check is over, for the editor's answers: nothing that is saved goes by it"
)]

mod contents;
pub use contents::Member;

use super::{FILE, SurfaceAnalysis};
use crate::ast::GlobalId;
use crate::elab::{KernelRef, Table};
use crate::hash::{Map, TextMap};
use crate::scope::{Brought, FileId, GlobalKind, LeadsTo, Site};
use crate::session::{self, ModuleReport};
use crate::span::Span;
use crate::token::{Rw, TokKind, Token};
use antt_ide::{Analysis, DefSite, TokenKind};
use antt_terms::globals::ItemRef;
use antt_terms::syntax::Tm;
use std::ops::Range;

/// The session that an analysis was made in ([`super::Surface::keeping_the_session`]).
pub(super) struct Kept {
    pub(super) globals: antt_terms::Globals,
    pub(super) table: Table,
    pub(super) modules: Vec<ModuleReport>,
    pub(super) plugins: crate::plugin::Plugins,
    pub(super) stack: antt_terms::StackBudget,
    /// [`session::Checked::file`]
    pub(super) file: FileId,
    pub(super) header: Vec<Brought>,
    /// the table's rows by name, without escapes; an operator also under each of its parts
    pub(super) rows: std::cell::OnceCell<TextMap<String, Vec<GlobalId>>>,
    pub(super) signatures: std::cell::RefCell<Map<FileId, Map<Site, String>>>,
}

/// A declared thing, for the analysis that gave it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ItemShown(GlobalId);

/// A name in a text that is shown.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct NameShown {
    /// its bytes in that text
    pub span: antt_ide::Span,
    pub kind: TokenKind,
    /// where it is declared or bound; empty if unknown
    pub sites: Vec<DefSite>,
    /// what it may mean, each with its whole name; none for a variable or a module
    pub items: Vec<(ItemShown, String)>,
}

/// What a text's names are looked up against: a place in this file, or the imported item whose signature it is.
#[derive(Clone, Copy)]
enum Among {
    Here(u32),
    Declared(GlobalId),
}

/// A bracket that is open.
#[derive(Default)]
struct Open {
    /// the braces of a record
    has_labels: bool,
    past_a_colon: bool,
    /// the record of the value that heads the group, once that is read
    head: Option<Option<GlobalId>>,
    past_its_head: bool,
}

impl SurfaceAnalysis {
    /// The names in `term`, a term or type that antt shows of the place `offset` of the file: one form of a goal there, the type or value of an entry, a hover's type, the signature of the item there.
    /// Empty unless the session was kept.
    pub fn names_shown(&self, offset: u32, term: &str) -> Vec<NameShown> {
        // (a signature is in the names of its own module)
        let mut declared = (self.items_at(offset).into_iter()).filter_map(|it| self.declared(it));
        if let Some((_, names)) = declared.find(|it| it.0 == term) {
            return names;
        }
        let all = 0..term.len();
        self.read(term, std::slice::from_ref(&all), Among::Here(offset))
    }

    /// The same of what `message` quotes between backticks.
    pub fn names_quoted(&self, offset: u32, message: &str) -> Vec<NameShown> {
        let ticks = Vec::from_iter(message.match_indices('`').map(|it| it.0));
        let one = |[from, to]: &[usize; 2]| {
            let quoted = from + 1..*to;
            self.read(message, std::slice::from_ref(&quoted), Among::Here(offset))
        };
        ticks.as_chunks().0.iter().flat_map(one).collect()
    }

    /// The signature that hover shows for `item`, and the names in it.
    pub fn declared(&self, ItemShown(g): ItemShown) -> Option<(String, Vec<NameShown>)> {
        let kept = self.kept.as_ref()?;
        let site = kept.site(g);
        let text = (self.shown.get(&site).cloned())
            .or_else(|| kept.as_written(site))
            .or_else(|| kept.as_admitted(g))?;
        let among = match site.file == FILE {
            true => Among::Here(site.span.start),
            false => Among::Declared(g),
        };
        let label = (text.strip_prefix('(')).and_then(|it| it.split_once(") "));
        let label = label.filter(|(module, _)| !module.contains(' '));
        let from = label.map_or(0, |(module, _)| module.len() + 3);
        // (the heads of the blocks around it bind names of the signature)
        let (tail, end) = (" -- under ", text.len());
        let cut = text.find(tail).unwrap_or(end);
        let parts = [(cut + tail.len()).min(end)..end, from..cut];
        let mut names = self.read(&text, &parts, among);
        names.sort_by_key(|it| it.span.start);
        Some((text, names))
    }

    /// What the name at `offset` of the file means.
    pub fn items_at(&self, offset: u32) -> Vec<ItemShown> {
        let items = self.refs_at(offset).iter().filter_map(|r| r.item);
        items.map(ItemShown).collect()
    }

    /// The name or operator that heads the type of the term at `offset`, of a function's type the result. `None` where no name does.
    pub fn head_of_the_type(&self, offset: u32) -> Option<NameShown> {
        use super::refine::parts;
        let (kept, hover) = (self.kept.as_ref()?, self.hover(offset)?);
        let (ty, names) = match (hover.instantiated, self.items_at(offset).first()) {
            (None, Some(item)) => self.declared(*item)?,
            (here, _) => {
                let ty = here.unwrap_or(hover.declared);
                let names = self.names_shown(offset, &ty);
                (ty, names)
            }
        };
        let stated = *parts(parts(&ty, " -- ").first()?, " in ").last()?;
        let result = *parts(parts(stated, " : ").last()?, " → ").last()?;
        let at = |part: &str| (part.as_ptr() as usize - ty.as_ptr() as usize) as u32;
        let named = |word: &&str| names.iter().find(|it| it.span.start == at(word));
        let words = parts(result, " ");
        let is_a_part = |it: &&NameShown| it.kind == TokenKind::OperatorPart;
        let level = |it: &&NameShown| {
            let its = |(whole, _): &&(std::sync::Arc<str>, _)| **whole == *it.items[0].1;
            (kept.table.home.fixities.iter().find(its)).map(|(_, fixity)| fixity.level)
        };
        // (a closed operator, `∥ A ∥₁`, is a pair of brackets)
        let mut open: Vec<String> = Vec::new();
        let outside = |it: &&NameShown| {
            let word = &ty[it.span.start as usize..it.span.end as usize];
            let name =
                (it.items.first()).map_or("◌", |it| it.1.rsplit('.').next().unwrap_or("◌"));
            if name.starts_with('◌') || name.ends_with('◌') {
                return open.is_empty();
            }
            if open.last().is_some_and(|it| it == name) && name.ends_with(&format!("◌{word}")) {
                open.pop();
            } else if name.starts_with(&format!("{word}◌")) {
                open.push(name.to_owned());
            }
            false
        };
        let parts = words.iter().filter_map(named).filter(is_a_part);
        let loosest = parts.filter(outside).min_by_key(level);
        let head = loosest.or_else(|| named(words.first()?));
        head.filter(|_| !words.contains(&"×")).cloned()
    }

    /// The names in these `parts` of `text`. What a part binds outside all brackets holds in the later parts.
    fn read(&self, text: &str, parts: &[Range<usize>], among: Among) -> Vec<NameShown> {
        use TokKind::{Dot, LBrace, LInstance, LParen, Name, ProjName, QName, Semi};
        let Some(kept) = &self.kept else {
            return Vec::new();
        };
        let plain = without_marks(text);
        let tokens = Vec::from_iter(parts.iter().flat_map(|it| tokens_of(&plain, it.clone())));
        let (mut all, mut open) = (Vec::new(), Vec::<Open>::new());
        // (each with the depth of brackets at which it holds)
        let mut bound: Vec<(&str, usize)> = Vec::new();
        let (mut under_a_binder, mut in_a_pattern, mut after_record) = (false, false, false);
        // (the record of the value before a projection, if it is known)
        let mut record = None;
        for (k, t) in tokens.iter().enumerate() {
            let kind = |at: usize| tokens.get(at).map(|it| it.kind);
            let (word, depth, before) = (t.span.text(&plain), open.len(), record.take());
            let is_bound = |word: &str| bound.iter().any(|it| it.0 == word);
            match t.kind {
                TokKind::Rw(Rw::Lambda) => under_a_binder = true,
                // (`∀ i. φ`, by whatever name)
                TokKind::Name | TokKind::QName
                    if !under_a_binder
                        && [kind(k + 1), kind(k + 2)] == [TokKind::Name, Dot].map(Some) =>
                {
                    under_a_binder = true;
                }
                Dot | TokKind::Eof => under_a_binder = false,
                TokKind::Rw(Rw::Record) => after_record = true,
                TokKind::Rw(Rw::Colon) => open
                    .last_mut()
                    .into_iter()
                    .for_each(|it| it.past_a_colon = true),
                TokKind::Rw(Rw::MapsTo) => in_a_pattern = false,
                LParen | LBrace | LInstance | TokKind::Rw(Rw::LBrack | Rw::Bar) => {
                    if t.kind == TokKind::Rw(Rw::Bar) {
                        bound.retain(|it| it.1 < depth);
                    } else {
                        let has_labels = t.kind == LBrace && std::mem::take(&mut after_record);
                        open.push(Open {
                            has_labels,
                            ..Open::default()
                        });
                    }
                    // (a case of an `elim`, and no face)
                    let ends = |it: &&Token| {
                        matches!(
                            it.kind,
                            TokKind::Rw(Rw::MapsTo | Rw::Eq | Rw::Bar | Rw::RBrack)
                        )
                    };
                    in_a_pattern |= matches!(t.kind, TokKind::Rw(_))
                        && (tokens[k + 1..].iter().find(ends))
                            .is_some_and(|it| it.kind == TokKind::Rw(Rw::MapsTo));
                    continue;
                }
                TokKind::RParen
                | TokKind::RBrace
                | TokKind::RInstance
                | TokKind::Rw(Rw::RBrack) => {
                    record = open.pop().and_then(|it| it.head).flatten();
                    bound.retain(|it| it.1 <= open.len());
                }
                ProjName => {
                    let label = Span::new(t.span.start as usize + 1, t.span.end as usize);
                    record = self.field(kept, (&word[1..], label), before, &mut all);
                }
                Name => {
                    let (last, next) = (k.checked_sub(1).and_then(kind), kind(k + 1));
                    let is_a_label = matches!(next, Some(TokKind::Rw(Rw::Eq | Rw::Colon)))
                        && matches!(last, Some(LBrace | Semi | LInstance));
                    let (first, after) = (
                        tokens[..k]
                            .iter()
                            .rfind(|it| it.kind != Name)
                            .map(|it| it.kind),
                        tokens[k..]
                            .iter()
                            .find(|it| it.kind != Name)
                            .map(|it| it.kind),
                    );
                    let in_a_group = matches!(first, Some(LParen | LBrace | LInstance))
                        && (after == Some(TokKind::Rw(Rw::Colon))
                            || first == Some(LBrace)
                                && after == Some(TokKind::RBrace)
                                && parts.len() > 1);
                    let is_typed = open.last().is_some_and(|it| it.past_a_colon);
                    let is_a_constructor = || {
                        let items = self.items(kept, word, among);
                        let kind = |g: &GlobalId| kept.table.whether_it_waits_or_not(*g).kind;
                        items
                            .iter()
                            .any(|g| matches!(kind(g), GlobalKind::Con { .. }))
                    };
                    if is_a_label && open.last().is_some_and(|it| it.has_labels) {
                        self.field(kept, (word, t.span), None, &mut all);
                    } else if is_a_label && next == Some(TokKind::Rw(Rw::Eq)) {
                    } else if in_a_group {
                        let names = antt_text::atoms::atoms(word).chain([word]);
                        bound.extend(names.map(|it| (it, depth - 1)));
                    } else if in_a_pattern && !is_a_constructor() {
                        let case = open.iter().rposition(|it| it.head.is_none()).unwrap_or(0);
                        bound.push((word, case.min(depth)));
                    } else if under_a_binder && !is_typed
                        || next == Some(Dot)
                        || last == Some(TokKind::Rw(Rw::Let))
                    {
                        bound.push((word, depth));
                    } else if !is_bound(word) {
                        record = self.path(kept, (word, t.span), among, &mut all);
                    }
                }
                QName => match word.split_once('.') {
                    Some((first, _)) if is_bound(first) => {
                        self.labels(kept, (word, t.span), 1, None, &mut all);
                    }
                    _ => record = self.path(kept, (word, t.span), among, &mut all),
                },
                _ => {}
            }
            if let Some(group) = open.last_mut() {
                group.past_its_head |= group.head.is_some() && t.kind != ProjName;
                if !group.past_its_head {
                    group.head = Some(record);
                }
            }
        }
        all
    }

    /// Adds a plain or dotted name. It returns the record type of the value that it names, if that is known.
    fn path(
        &self,
        kept: &Kept,
        (word, at): (&str, Span),
        among: Among,
        all: &mut Vec<NameShown>,
    ) -> Option<GlobalId> {
        let ends = Vec::from_iter(word.match_indices('.').map(|it| it.0).chain([word.len()]));
        let upto = |end: usize| antt_ide::Span::new(at.start as usize, at.start as usize + end);
        if let Among::Here(offset) = among
            && let Some((site, ty)) = self.variable(&word[..ends[0]], offset)
        {
            all.push(NameShown {
                span: upto(ends[0]),
                kind: TokenKind::Variable,
                sites: site.map(DefSite::ThisFile).into_iter().collect(),
                items: Vec::new(),
            });
            let result = ty.and_then(|ty| super::refine::parts(ty, " → ").pop());
            let head = result.and_then(|ty| ty.split_whitespace().next());
            // (an unnamed record type's labels have no declaration)
            let from = 1 + usize::from(head == Some("record"));
            let record = head.and_then(|head| {
                let items = self.items(kept, head, among);
                items.into_iter().find_map(|g| kept.record_meant(g))
            });
            return self.labels(kept, (word, at), from, record, all);
        }
        let found = (ends.iter().enumerate().rev()).find_map(|(k, &end)| {
            let items = self.items(kept, &word[..end], among);
            (!items.is_empty()).then_some((k, end, items))
        });
        let Some((k, end, items)) = found else {
            let module = kept
                .header
                .iter()
                .find(|it| it.item.is_none() && it.spelling == word)?;
            all.push(NameShown {
                span: at.into(),
                kind: TokenKind::Module,
                sites: Vec::from_iter(self.def_site(module.site.into())),
                items: Vec::new(),
            });
            return None;
        };
        let record = kept.record_of_its_value(items[0]);
        // (a type or a constructor has no fields, so this is more likely a module of the same spelling)
        let kind = kept.table.whether_it_waits_or_not(items[0]).kind;
        let has_none = matches!(
            kind,
            GlobalKind::Sort | GlobalKind::Record | GlobalKind::Con { .. }
        );
        if has_none && end < word.len() {
            return None;
        }
        all.push(self.shown(kept, upto(end), &word[..end], items));
        self.labels(kept, (word, at), k + 1, record, all)
    }

    /// Adds the names of `word` from the `from`-th on, as projections of a value of `record`.
    fn labels(
        &self,
        kept: &Kept,
        (word, at): (&str, Span),
        from: usize,
        mut record: Option<GlobalId>,
        all: &mut Vec<NameShown>,
    ) -> Option<GlobalId> {
        for label in word.split('.').skip(from) {
            let start = at.start as usize + (label.as_ptr() as usize - word.as_ptr() as usize);
            let span = Span::new(start, start + label.len());
            record = self.field(kept, (label, span), record, all);
        }
        record
    }

    /// Adds the field `label`: of `record` if that has it, else of each record that does.
    fn field(
        &self,
        kept: &Kept,
        (label, at): (&str, Span),
        record: Option<GlobalId>,
        all: &mut Vec<NameShown>,
    ) -> Option<GlobalId> {
        let of = |g: &GlobalId| match kept.table.whether_it_waits_or_not(*g).kind {
            GlobalKind::Field { record, .. } => Some(record),
            _ => None,
        };
        let mut fields = Vec::from_iter(
            kept.named(label)
                .iter()
                .copied()
                .filter(|g| of(g).is_some()),
        );
        if fields.iter().any(|g| of(g) == record) {
            fields.retain(|g| of(g) == record);
        }
        let next = match fields[..] {
            [] => return None,
            [one] => kept.record_of_its_value(one),
            _ => None,
        };
        all.push(self.shown(kept, at.into(), label, fields));
        next
    }

    /// The variable `name` at `offset`: where it is bound, and its type if a goal there or its binder shows it. At a hole the goals say which variables there are.
    fn variable(&self, name: &str, offset: u32) -> Option<(Option<antt_ide::Span>, Option<&str>)> {
        let is_local = |it: &&super::Bound| it.holds.end != u32::MAX;
        let named = |it: &&super::Bound| it.name == name && it.kind != TokenKind::Definition;
        let above = || (self.bound.iter()).filter(|it| it.at <= offset);
        let here = (above().filter(is_local).filter(named)).rfind(|it| it.holds.contains(&offset));
        // (an implicit argument that no clause names)
        let in_the_signature = || {
            let mut above = above().rev().take_while(is_local);
            above.find(|it| named(it) && it.of_a_signature)
        };
        let site = |it: &super::Bound| antt_ide::Span {
            start: it.at,
            end: it.at + name.len() as u32,
        };
        let Some((_, goals)) = self.hole_at(offset) else {
            let at = site(here?);
            let span = Span::new(at.start as usize, at.end as usize);
            let written = || {
                Some(
                    self.shown
                        .get(&Site { file: FILE, span })?
                        .split_once(" : ")?
                        .1,
                )
            };
            let ty = self.types.get(&span).map(|it| &*it.text).or_else(written);
            return Some((Some(at), ty));
        };
        let mut entries = goals.iter().flat_map(|g| g.context.iter().chain(&g.opened));
        let entry = entries.rfind(|it| it.name == crate::names::spelled(name));
        let is_a_level = here.is_some_and(|it| it.kind == TokenKind::Level);
        (entry.is_some() || is_a_level).then_some(())?;
        let ty = entry.and_then(|it| Some(&*it.ty.as_ref()?.glued));
        Some((here.or_else(in_the_signature).map(site), ty))
    }

    /// What a line of a named block around `offset` brings under `name`.
    fn by_a_line(&self, name: &str, offset: u32) -> Option<&crate::scope::Resolution> {
        let around = super::block_at(&self.blocks, offset).map_or("", |it| &it.1);
        let by = |path| (self.by_lines.iter()).find(|it| it.0.strip_prefix(path) == Some(name));
        Some(&antt_text::show::paths_in(around).rev().find_map(by)?.1)
    }

    /// The items that the whole of `path` may mean.
    fn items(&self, kept: &Kept, path: &str, among: Among) -> Vec<GlobalId> {
        let owners = |(before, _)| self.items_or_members(kept, before, among, &[]);
        let owners = path.rsplit_once('.').map_or(Vec::new(), owners);
        self.items_or_members(kept, path, among, &owners)
    }

    /// The same, where `owners` are what `path` without its last name may mean.
    fn items_or_members(
        &self,
        kept: &Kept,
        path: &str,
        among: Among,
        owners: &[GlobalId],
    ) -> Vec<GlobalId> {
        let path = &*crate::names::spelled(path);
        let (before, last) = path.rsplit_once('.').unwrap_or(("", path));
        let row = |g: GlobalId| kept.table.whether_it_waits_or_not(g);
        let these = |keep: &dyn Fn(GlobalId) -> bool| {
            Vec::from_iter(kept.named(last).iter().copied().filter(|g| keep(*g)))
        };
        let brought = || {
            let a_part = |name: &str| antt_text::atoms::atoms(name).any(|it| it == path);
            let spelled = |it: &&Brought| {
                it.spelling == path || !it.spelling.contains('.') && a_part(&it.spelling)
            };
            Vec::from_iter(kept.header.iter().filter(spelled).filter_map(|it| it.item))
        };
        let or = |found: Vec<GlobalId>, next: &dyn Fn() -> Vec<GlobalId>| match found.is_empty() {
            true => next(),
            false => found,
        };
        // (of `all`, those of the nearest named block around the place under which `path` names one)
        let nearest = |all: Vec<GlobalId>| {
            let around = match among {
                Among::Here(at) => super::block_at(&self.blocks, at).map_or("", |it| &it.1),
                Among::Declared(of) => &row(of).name,
            };
            let under = |block: &str| {
                let is = |g: &GlobalId| {
                    let own = crate::elab::in_its_block(&row(*g).name, row(*g).kind);
                    let rest = if before.is_empty() { own } else { path };
                    row(*g).name.strip_prefix(block) == Some(rest)
                };
                let lines = (self.by_lines.iter()).filter(|_| matches!(among, Among::Here(_)));
                let lines = lines.filter(|it| it.0.strip_prefix(block) == Some(path));
                let lines = lines.filter_map(|it| it.1.item.filter(|_| before.is_empty()));
                Vec::from_iter(all.iter().copied().filter(is).chain(lines))
            };
            let mut found = antt_text::show::paths_in(around).rev().map(under);
            found.find(|it| !it.is_empty()).unwrap_or_default()
        };
        if !before.is_empty() {
            let file = match among {
                Among::Here(_) => kept.file,
                Among::Declared(of) => row(of).site.file,
            };
            let own = nearest(these(&|g| row(g).site.file == file));
            let member = || {
                these(&|g| match row(g).kind {
                    GlobalKind::Con { sort: of } | GlobalKind::Field { record: of, .. } => {
                        owners.contains(&of)
                    }
                    _ => owners
                        .iter()
                        .any(|of| *kept.whole(g) == format!("{}.{last}", kept.whole(*of))),
                })
            };
            let (first, rest) = path.split_once('.').unwrap_or_default();
            let by_a_line = match among {
                Among::Here(at) => self.by_a_line(first, at),
                Among::Declared(_) => None,
            };
            let whole = || {
                let named = |it: &&Brought| it.item.is_none() && it.spelling == first;
                let module = kept.header.iter().find(named).map(|it| it.site);
                let module = by_a_line.map(|it| it.site).or(module);
                let module = module.and_then(|it| kept.modules.iter().find(|m| m.file == it.file));
                let below = module.map(|m| format!("{}.{rest}", m.name));
                let meant = kept.table.home.mounts.meant(path);
                these(&|g| {
                    [&below, &meant]
                        .iter()
                        .any(|it| it.as_deref() == Some(&*kept.whole(g)))
                })
            };
            let here = matches!(among, Among::Here(_)) && by_a_line.is_none();
            let found = or(own, &|| {
                or(if here { brought() } else { Vec::new() }, &whole)
            });
            // (another module's qualifiers aren't known here, so go by what the item mentions)
            let mentioned = || match among {
                Among::Declared(of) => these(&|g| kept.mentions(of, g)),
                // (a constructor without its type, or what a module passes on from a module below it)
                Among::Here(_) => {
                    let meant = kept.table.home.mounts.meant(before).unwrap_or_default();
                    let below = these(&|g| kept.whole(g).starts_with(&format!("{meant}.")));
                    Some(below).filter(|it| it.len() == 1).unwrap_or_default()
                }
            };
            return or(or(found, &member), &mentioned);
        }
        let no_field = |g| !matches!(row(g).kind, GlobalKind::Field { .. });
        let alone = || {
            Some(these(&no_field))
                .filter(|it| it.len() == 1)
                .unwrap_or_default()
        };
        match among {
            Among::Here(offset) => {
                let goals = self
                    .hole_at(offset)
                    .into_iter()
                    .flat_map(|(_, goals)| goals);
                let lines = Vec::from_iter(goals.flat_map(|g| &g.uses));
                let supposed = || {
                    these(&|g| {
                        let whole = kept.whole(g);
                        let brings = |name: &String| {
                            *name == row(g).name || whole.ends_with(&format!(".{name}"))
                        };
                        (lines.iter()).any(|it| {
                            whole.starts_with(&format!("{}.", it.module))
                                && it.names.iter().any(brings)
                        })
                    })
                };
                let own = nearest(these(&|g| row(g).site.file == kept.file && no_field(g)));
                or(or(or(own, &supposed), &brought), &alone)
            }
            Among::Declared(of) => {
                let beside = these(&|g| row(g).site.file == row(of).site.file && no_field(g));
                let beside = nearest(beside);
                // (what an item that waits mentions may have no row yet; no name of a text means an item of a module to which none led)
                let afar = || {
                    let waits = matches!(row(of).kernel, KernelRef::Waiting(_))
                        || row(of).set.if_found().is_err();
                    let home = |g| kept.modules.iter().find(|m| m.file == row(g).site.file);
                    let walked = home(of).map_or(&[][..], |m| &m.walked);
                    let led = |m: &ModuleReport| {
                        m.file == row(of).site.file || walked.iter().any(|it| *it.module == *m.name)
                    };
                    let may = |g| walked.is_empty() || home(g).is_none_or(led);
                    let found = alone().into_iter();
                    (found.filter(|g| !waits && row(*g).site.file != kept.file && may(*g)))
                        .collect()
                };
                or(or(beside, &|| these(&|g| kept.mentions(of, g))), &afar)
            }
        }
    }

    fn shown(
        &self,
        kept: &Kept,
        span: antt_ide::Span,
        word: &str,
        items: Vec<GlobalId>,
    ) -> NameShown {
        let first = kept.table.whether_it_waits_or_not(items[0]);
        let last = word.rsplit('.').next().unwrap_or(word);
        let is_a_part =
            antt_text::atoms::has_a_hole(&first.name) && !antt_text::atoms::has_a_hole(last);
        NameShown {
            span,
            kind: match first.kind {
                _ if is_a_part => TokenKind::OperatorPart,
                kind => crate::print::color_of(kind),
            },
            sites: items
                .iter()
                .filter_map(|g| self.site_of(kept, *g))
                .collect(),
            items: Vec::from_iter(
                items
                    .iter()
                    .map(|g| (ItemShown(*g), kept.whole(*g).to_string())),
            ),
        }
    }

    /// [`Self::def_site`], also for an item that this file doesn't name.
    fn site_of(&self, kept: &Kept, g: GlobalId) -> Option<DefSite> {
        let site = kept.site(g);
        let supplied = (kept.modules.iter()).find(|m| m.file == site.file && m.plugin.is_some());
        if let Some(m) = supplied {
            let placed = (kept.plugins.of_module(&m.name))
                .filter(|_| site.span.is_a_place_of(&m.src, m.handles.len()))
                .and_then(|it| it.place(&m.name, m.path.as_deref(), &m.placed(site.span)));
            if let Some((path, span)) = placed {
                let (path, span) = (path.display().to_string(), span.into());
                return Some(DefSite::OtherFile { path, span });
            }
            if let Some(module) = self.built_modules.get(&site.file).cloned() {
                let name = Some(kept.whole(g).to_string());
                return Some(DefSite::Built { module, name });
            }
        }
        let item = Some(g);
        self.def_site(LeadsTo { site, item })
    }
}

impl Kept {
    fn named(&self, name: &str) -> &[GlobalId] {
        let rows = self.rows.get_or_init(|| {
            let mut rows: TextMap<String, Vec<GlobalId>> = TextMap::default();
            for (g, row) in self.table.rows() {
                // (a field's row is named `Record.field`)
                let name = row.name.rsplit('.').next().unwrap_or_default();
                if antt_text::atoms::has_a_hole(name) {
                    for part in antt_text::atoms::atoms(name) {
                        rows.entry(part.to_owned()).or_default().push(g);
                    }
                }
                rows.entry(name.to_owned()).or_default().push(g);
            }
            rows
        });
        rows.get(&*crate::names::spelled(name))
            .map_or(&[], Vec::as_slice)
    }

    fn whole(&self, g: GlobalId) -> std::sync::Arc<str> {
        session::whole_name_of(&self.globals, &self.table, g)
    }

    fn site(&self, g: GlobalId) -> Site {
        let mut site = self.table.whether_it_waits_or_not(g).site;
        if site.file == self.file {
            site.file = FILE;
        }
        site
    }

    fn as_written(&self, site: Site) -> Option<String> {
        let m = self.modules.iter().find(|m| m.file == site.file)?;
        let mut all = self.signatures.borrow_mut();
        let its = all.entry(m.file).or_insert_with(|| {
            let guests = crate::token::Guests::new(&self.plugins, self.stack);
            session::signatures_of(m, guests)
        });
        let module = self.table.home.mounts.in_a_mark(&m.name);
        Some(format!("({module}) {}", its.get(&site)?))
    }

    fn as_admitted(&self, g: GlobalId) -> Option<String> {
        // (outside a run, reading a row whose item isn't loaded panics)
        self.table.begin_a_run();
        let declared =
            session::declared_as_admitted(&self.globals, &self.table, g, self.stack, None);
        self.table.end_the_run();
        Some(declared?.0)
    }

    /// Whether the kernel's item for `of` mentions that for `g`; if it waits, by the directory of its checked file.
    fn mentions(&self, of: GlobalId, g: GlobalId) -> bool {
        let item = |g| match self.table.whether_it_waits_or_not(g).kernel {
            KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => Some(ItemRef::Def(d)),
            KernelRef::Sort(s) => Some(ItemRef::Data(s.data)),
            KernelRef::Con(c) => Some(ItemRef::Data(c.data)),
            KernelRef::Record(r) => Some(ItemRef::Record(r)),
            _ => None,
        };
        if let KernelRef::Waiting(n) = self.table.whether_it_waits_or_not(of).kernel {
            let name = |it| crate::artifact::item_name(&self.globals, it).into();
            let name = item(g).map_or_else(|| self.whole(g), name);
            return (self.table.by_need()).needs_from_outside(self.table.waiting(n).item, &name);
        }
        let mentioned = item(of).and_then(|it| match it {
            ItemRef::Def(d) => Some(&self.globals.def(d)?.mentions),
            ItemRef::Data(d) => Some(&self.globals.data(d)?.mentions),
            ItemRef::Record(r) => Some(&self.globals.record(r)?.mentions),
        });
        (mentioned.zip(item(g))).is_some_and(|(all, it)| all.contains(&it))
    }

    /// The record that `g` is, or stands for as a type.
    fn record_meant(&self, g: GlobalId) -> Option<GlobalId> {
        match self.table.whether_it_waits_or_not(g).kernel {
            KernelRef::Record(_) => Some(g),
            KernelRef::Def(d) => self.record_at(self.globals.def(d)?.body.term()?),
            _ => None,
        }
    }

    /// The record that the type of `g` returns, if any.
    fn record_of_its_value(&self, g: GlobalId) -> Option<GlobalId> {
        match self.table.whether_it_waits_or_not(g).kernel {
            KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => {
                self.record_at(self.globals.def(d)?.ty)
            }
            _ => None,
        }
    }

    fn record_at(&self, mut t: antt_terms::syntax::TmId) -> Option<GlobalId> {
        // (bounded, since definitions unfold)
        for _ in 0..256 {
            t = match self.globals.terms().get(t) {
                Tm::App(t, _) | Tm::Lam(_, t) | Tm::Pi(_, _, t) | Tm::SubTy(t, ..) => t,
                Tm::Def(d, _) => self.globals.def(d)?.body.term()?,
                Tm::RecordTy(r, _) => {
                    return (self.table).row_of_item(antt_text::copy::Referent::Record(r));
                }
                _ => return None,
            };
        }
        None
    }
}

/// `text` with blanks for the characters that antt's prints have and its lexer refuses.
pub(super) fn without_marks(text: &str) -> String {
    let blank = |c: char| match "‹›…▢⊢≔".contains(c) {
        true => " ".repeat(c.len_utf8()),
        false => c.to_string(),
    };
    text.chars().map(blank).collect()
}

/// The tokens of that `part` of `text`; where it does not lex whole, word by word.
pub(super) fn tokens_of(text: &str, part: Range<usize>) -> Vec<Token> {
    let lexed = |piece: &str| {
        let by = (piece.as_ptr() as usize - text.as_ptr() as usize) as u32;
        let moved = move |mut t: Token| {
            (t.span.start, t.span.end) = (t.span.start + by, t.span.end + by);
            t
        };
        Some(crate::token::lex(piece).ok()?.toks.into_iter().map(moved))
    };
    let piece = &text[part];
    lexed(piece).map_or_else(
        || {
            piece
                .split_whitespace()
                .filter_map(lexed)
                .flatten()
                .collect()
        },
        Vec::from_iter,
    )
}
