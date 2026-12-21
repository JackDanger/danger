// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The members of a module, a type or a record value.

use super::{Among, ItemShown, Kept, NameShown};
use crate::ast::GlobalId;
use crate::ide::{
    Surface, SurfaceAnalysis, analyze_in, located, normal::using, refine::parts, split::fresh,
};
use crate::scope::{GlobalKind, ModuleExports};
use antt_ide::{DefSite, TokenKind};

/// A name that a module has, a constructor of a data type or a field of a record.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Member {
    /// as it is written after the dot
    pub name: String,
    pub kind: TokenKind,
    /// [`SurfaceAnalysis::declared`] with `items` left empty, or the type that a goal shows; `None` for a module, and where no type is at hand
    pub declared: Option<(String, Vec<NameShown>)>,
    pub site: Option<DefSite>,
}

impl Surface {
    /// The members of what `name` means at `offset`: of a data type its constructors, of a declared record or a value of one its fields, of a module the names that this text sees, its modules first. An empty `name`
    /// asks what the text itself declares. `seen` is this front end's analysis of `text`. It costs a check if that has not kept its session, one for an item of the cache that the text doesn't use (two, the second with all imports loaded, if the text stops at an error), and one or two for a path that no `use` line brings.
    /// `Err`: why there are none, in words.
    pub fn contents(
        &self,
        (path, text): (&str, &str),
        seen: &SurfaceAnalysis,
        offset: u32,
        name: &str,
    ) -> Result<Vec<Member>, String> {
        let kept_as = |text: &str, whole: bool| {
            let (mut options, by) = (self.options.clone(), self.enablers.as_ref());
            options.session_wanted |= whole;
            let resolver = (self.resolver.as_deref(), self.held.as_deref());
            analyze_in(path.as_ref(), text, options, resolver, (by, true, None))
        };
        let kept_of = |text: &str| kept_as(text, false);
        let again = seen.kept.is_none().then(|| kept_of(text));
        let seen = again.as_ref().unwrap_or(seen);
        let stopped = "antt stopped at an error in this file. Fix that first";
        let kept = (seen.kept.as_ref().filter(|it| !it.header.is_empty())).ok_or(stopped)?;
        if name.is_empty() {
            let child = |(at, site): &(crate::span::Span, Option<DefSite>)| {
                module(at.text(text), site.clone())
            };
            let own = kept.table.rows().filter(|(g, row)| {
                (row.site.file == kept.file && seen.shown.contains_key(&kept.site(*g)))
                    && !matches!(row.kind, GlobalKind::Field { .. } | GlobalKind::Lifted)
                    && row.site.span.text(text) == crate::names::shown(&row.name)
            });
            let items = seen.members(kept, own.map(|(g, row)| (&*row.name, g)));
            let blocks = seen.blocks.iter().filter_map(|it| it.1.strip_suffix('.'));
            let blocks = blocks.filter(|it| !it.contains('.'));
            let blocks = std::collections::BTreeSet::from_iter(blocks).into_iter();
            let blocks = blocks.map(|it| module(&crate::names::shown(it), None));
            let modules = seen.children.iter().map(child).chain(blocks);
            return Ok(modules.chain(items).collect());
        }
        let none = format!("`{name}` isn't a module, a data type, a record or a record value here");
        // (an item of the cache enters when a declaration uses it; if the check stops short of that, all is loaded)
        let of_a_type = |(text, seen): (&str, &SurfaceAnalysis), name: &str, offset: u32| {
            let used = || Some(kept_of(&using(text, name, offset as usize)));
            let has_entered = |it: &SurfaceAnalysis| !it.waits(name, offset);
            let enter = || (used().filter(has_entered)).unwrap_or_else(|| kept_as(text, true));
            let entered = seen.waits(name, offset).then(enter);
            (entered.as_ref().unwrap_or(seen)).members_of_a_type(name, offset)
        };
        // (what a line of a named block around brings under the name hides the header's)
        let by_a_line = seen.by_a_line(&crate::names::spelled(name), offset);
        if let Some(its) =
            by_a_line.and_then(|it| it.item.and_then(|_| of_a_type((text, seen), name, offset)))
        {
            return Ok(its);
        }
        let its = |it: &crate::scope::Resolution| {
            (kept.modules.iter()).find(|m| it.item.is_none() && m.file == it.site.file)
        };
        let module = by_a_line.and_then(its).map(|m| &*m.name);
        let name = module.unwrap_or(name);
        let of = |(text, seen): (&str, &SurfaceAnalysis), name: &str, offset: u32| {
            let of_a_type = of_a_type((text, seen), name, offset);
            // (the header's table has the text's outermost blocks as they are at its end)
            let outside = crate::ide::block_at(&seen.blocks, offset).is_none();
            let near = seen
                .of_a_block(name, offset)
                .filter(|_| !outside || name.contains('.'));
            let Some(its) = near.or_else(|| self.behind(path, seen, name)) else {
                return of_a_type;
            };
            let others = (of_a_type.into_iter().flatten()).filter(|it| !its.contains(it));
            Some(Vec::from_iter(others).into_iter().chain(its).collect())
        };
        let first = name.split('.').next().unwrap_or_default();
        let taken = seen.names_at(text.len() as u32);
        let is_offered = (seen.names_at(offset).iter().chain(&taken))
            .any(|it| it.0 == name || it.0 == first && it.1 == TokenKind::Variable);
        let offered =
            || of((text, seen), name, offset).or_else(|| seen.fields_in_the_goal(name, offset));
        let is_offered = is_offered || seen.of_a_block(name, offset).is_some();
        if let Some(all) = (is_offered && module.is_none()).then(offered).flatten() {
            return Ok(all);
        }
        if name.contains(char::is_whitespace) {
            return Err(none);
        }
        // (an added `use` line brings `name` in: as a module, then as an item)
        let alias = fresh("it", &|name| taken.iter().all(|it| it.0 != name));
        let item = (name.rsplit_once('.'))
            .map(|(of, it)| format!("from {of} use {} as {alias}\n", crate::names::in_a_list(it)));
        let lines = [format!("use {name} as {alias}\n")].into_iter().chain(item);
        let brought = |line: String| of((&line, &kept_of(&line)), &alias, 0);
        lines
            .into_iter()
            .map(|it| it + text)
            .find_map(brought)
            .ok_or(none)
    }

    /// The members of the module that the header of `seen`'s text names `name`.
    fn behind(&self, path: &str, seen: &SurfaceAnalysis, name: &str) -> Option<Vec<Member>> {
        let kept = seen.kept.as_ref()?;
        let is_it = |it: &&crate::scope::Brought| it.item.is_none() && it.spelling == name;
        let file = (kept.header.iter().find(is_it))
            .filter(|_| !name.contains('.'))?
            .site
            .file;
        let rows = kept
            .header
            .iter()
            .filter_map(|it| Some((it.spelling.strip_prefix(name)?.strip_prefix('.')?, it)));
        let (items, passed_on): (Vec<_>, Vec<_>) = rows.partition(|it| it.1.item.is_some());
        let mut all = Vec::new();
        let (_, found) = located(path.as_ref(), kept.stack, self.resolver.as_deref());
        if let Some(m) = kept.modules.iter().find(|m| m.file == file)
            && let Ok((here, mut resolve)) = found
        {
            let declared = || {
                let (toks, cst) = crate::parse_file_with(&m.src, kept.stack, &kept.plugins).ok()?;
                let child =
                    |(it, public)| crate::session::Child::new(toks.text(&m.src, it), public);
                Some(cst.mods().into_iter().map(child).collect())
            };
            let children = resolve.children_given(&m.name).or_else(declared);
            let sees_all = ModuleExports::seen_whole_from(&m.name, &here);
            let seen = children.iter().flatten().filter(|it| it.public || sees_all);
            all.extend(seen.map(|it| module(&crate::names::shown(&it.name), None)));
        }
        all.extend(
            (passed_on.iter()).map(|(name, it)| module(name, seen.def_site(it.site.into()))),
        );
        let items = items
            .iter()
            .filter_map(|(name, it)| Some((*name, it.item?)));
        all.extend(seen.members(kept, items.filter(|it| !it.0.contains('@'))));
        Some(all)
    }
}

fn module(name: &str, site: Option<DefSite>) -> Member {
    Member {
        name: name.to_owned(),
        kind: TokenKind::Module,
        declared: None,
        site,
    }
}

impl SurfaceAnalysis {
    /// What the text's named block `name` declares and shows at `offset`.
    fn of_a_block(&self, name: &str, offset: u32) -> Option<Vec<Member>> {
        use antt_text::show::paths_in;
        let around = crate::ide::block_at(&self.blocks, offset).map_or("", |it| &it.1);
        let name = crate::names::spelled(name);
        let block = |path: &str| self.blocks.iter().find(|it| it.1 == path);
        let mut paths = paths_in(around).rev().map(|it| format!("{it}{name}."));
        let path = paths.find(|it| block(it).is_some())?;
        let mut outside = paths_in(&path).filter(|it| !around.starts_with(it)).skip(1);
        outside
            .all(|it| block(it).is_some_and(|it| it.2))
            .then_some(())?;
        let (kept, inside) = (self.kept.as_ref()?, around.starts_with(&path));
        let own = kept.table.rows().filter_map(|(g, row)| {
            let shows = row.site.file == kept.file && (inside || !row.private);
            let name = row
                .name
                .strip_prefix(&path)
                .filter(|it| shows && !it.contains('.'));
            Some((name?, g))
        });
        Some(self.members(kept, own))
    }

    /// Whether `name` is an item that has not entered the session.
    fn waits(&self, name: &str, offset: u32) -> bool {
        self.kept.as_ref().is_some_and(|kept| {
            let kernel = |g| kept.table.whether_it_waits_or_not(g).kernel;
            let items = self.items(kept, name, Among::Here(offset));
            (items.into_iter()).any(|g| matches!(kernel(g), crate::elab::KernelRef::Waiting(_)))
        })
    }

    /// The constructors or fields of the type that `name` is, or of the record type that it has.
    fn members_of_a_type(&self, name: &str, offset: u32) -> Option<Vec<Member>> {
        let kept = self.kept.as_ref()?;
        let (among, at) = (Among::Here(offset), crate::span::Span::new(0, name.len()));
        let row = |g: GlobalId| kept.table.whether_it_waits_or_not(g);
        let a_type = |g: GlobalId| match row(g).kind {
            GlobalKind::Sort => Some(g),
            _ => kept.record_meant(g),
        };
        let its_type = (self.path(kept, (name, at), among, &mut Vec::new()))
            .filter(|_| self.may_have_fields(kept, name, offset));
        let itself = || self.items(kept, name, among).into_iter().find_map(a_type);
        let is_a_variable = self.variable(name, offset).is_some();
        let owner = its_type.or_else(|| itself().filter(|_| !is_a_variable))?;
        let sees_all = row(owner).site.file == kept.file;
        let its = kept.table.rows().filter(|(_, it)| match it.kind {
            GlobalKind::Con { sort } => sort == owner,
            GlobalKind::Field { record, public, .. } => record == owner && (public || sees_all),
            _ => false,
        });
        let named = its.filter_map(|(g, it)| Some((it.name.rsplit('.').next()?, g)));
        Some(self.members(kept, named))
    }

    /// False if `name` is a variable whose type is a function, a product, a variable or the application of an operator that doesn't stand first, or an item with an explicit argument of its own.
    fn may_have_fields(&self, kept: &Kept, name: &str, offset: u32) -> bool {
        let Some((_, ty)) = self.variable(name, offset) else {
            let takes_nothing = |g| {
                let row = kept.table.whether_it_waits_or_not(g);
                let blocks = row.module.blocks.iter().map(|it| it.2 as usize).sum();
                row.telescope.iter().skip(blocks).all(Option::is_some)
            };
            let items = self.items(kept, name, Among::Here(offset));
            return items.into_iter().all(takes_nothing);
        };
        let (ty, names) = ty.map_or(("", Vec::new()), |it| (it, self.names_shown(offset, it)));
        let words = parts(ty, " ");
        let named = |word: &&str| {
            let at = (word.as_ptr() as usize - ty.as_ptr() as usize) as u32;
            names.iter().find(|it| it.span.start == at)
        };
        let head = words.first().and_then(named);
        let is_anothers = |it: &NameShown| {
            it.kind == TokenKind::OperatorPart && head.is_none_or(|head| head.items != it.items)
        };
        let joins = |it: &&str| ["→", "×"].contains(it) || named(it).is_some_and(is_anothers);
        !words.iter().any(joins) && head.is_none_or(|it| it.kind != TokenKind::Variable)
    }

    /// The fields that the goal at `offset` lists below `name`, a variable's projection whose type only computes to a record.
    fn fields_in_the_goal(&self, name: &str, offset: u32) -> Option<Vec<Member>> {
        let name = crate::names::spelled(name);
        let (variable, labels) = name.split_once('.')?;
        let records = &self.hole_at(offset)?.1.first()?.records;
        let record = records.iter().find(|it| it.variable == variable)?;
        let is_below =
            |path: &&Vec<String>| (path.split_last()).is_some_and(|it| it.1.join(".") == labels);
        let member = |path: &Vec<String>| {
            let name = crate::names::shown(&path[path.len() - 1]).into_owned();
            let typed = record.fields.iter().find(|it| it.labels == *path);
            let declared = typed.map(|it| {
                let mut names = self.names_shown(offset, &it.ty.glued);
                let by = (name.len() + " : ".len()) as u32;
                for it in &mut names {
                    (it.span.start, it.span.end) = (it.span.start + by, it.span.end + by);
                    it.items.clear();
                }
                (format!("{name} : {}", it.ty.glued), names)
            });
            Member {
                name,
                kind: TokenKind::Field,
                declared,
                site: None,
            }
        };
        let all = Vec::from_iter(record.paths.iter().filter(is_below).map(member));
        Some(all).filter(|it| !it.is_empty())
    }

    /// In the order of their declarations.
    fn members<'n>(
        &self,
        kept: &Kept,
        items: impl Iterator<Item = (&'n str, GlobalId)>,
    ) -> Vec<Member> {
        let mut items = Vec::from_iter(items);
        items.sort_by_key(|it| kept.table.whether_it_waits_or_not(it.1).site);
        let member = |(name, g): (&str, GlobalId)| {
            let mut declared = self.declared(ItemShown(g));
            (declared.iter_mut().flat_map(|it| &mut it.1)).for_each(|it| it.items.clear());
            Member {
                name: crate::names::shown(&crate::names::spelled(name)).into_owned(),
                kind: crate::print::color_of(kept.table.whether_it_waits_or_not(g).kind),
                declared,
                site: self.site_of(kept, g),
            }
        };
        items.into_iter().map(member).collect()
    }
}
