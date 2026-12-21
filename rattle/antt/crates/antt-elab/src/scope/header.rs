// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a file's header brings into scope for the whole file, and what the session is told of it.

use super::*;
use crate::elab::{HeaderSays, OfTheHeader as Of};
use antt_text::show::Behind;

/// What the scope of a term that a host hands over says of names ([`Scoper::told_of_a_guest`]). Each list is one that a text's header tells the session
/// ([`Scoper::tell_of_the_header`]).
#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct Told {
    pub says: HeaderSays,
    pub heads: Vec<String>,
    pub names: Vec<(String, GlobalId)>,
    /// by text and module
    pub unlisted: Vec<Behind>,
    pub passes: Vec<(String, Passes)>,
    pub qualifiers: Vec<(String, String)>,
    pub covered: Vec<String>,
    pub patterns: Vec<(String, GlobalId)>,
    pub operators: WithFixities<GlobalId>,
    /// names that mean something else in the term, so that an own item of such a name is not written bare
    pub taken: Vec<String>,
    /// Items of the module that are lent under other names alone: the lent name, and the declared one. They go by names, not by rows, since the kernel hides a promised definition from the walk
    /// and may yet refuse it.
    pub renamed: Vec<(String, String)>,
}

type ByName<T> = Vec<(String, T)>;

impl Told {
    /// What holds both in this scope and in `other`: a way to write something counts if both have it, and a spelling is taken if either takes it.
    pub(crate) fn and(mut self, other: &Told) -> Told {
        let either = |mine: &mut Vec<String>, theirs: &[String]| {
            mine.extend_from_slice(theirs);
            mine.sort();
            mine.dedup();
        };
        // (a word that is a qualifier in one scope alone may be an item's name in the other, so it is marked as a name)
        let alone = |of: &Told, not_of: &Told| {
            let heads = of.heads.iter().filter(|head| !not_of.heads.contains(head));
            Vec::from_iter(heads.map(|head| (Of::AsAName, head.clone())))
        };
        let alone = [alone(&self, other), alone(other, &self)].concat();
        (self.says.spellings).extend_from_slice(&other.says.spellings);
        (self.says.words).extend(other.says.words.iter().cloned().chain(alone));
        (self.says.openers).extend_from_slice(&other.says.openers);
        self.says.sort();
        either(&mut self.heads, &other.heads);
        either(&mut self.covered, &other.covered);
        either(&mut self.taken, &other.taken);
        // (what only one of the two leaves unlisted is listed)
        let has = |all: &[Behind], it: &Behind| {
            let from = all.partition_point(|of| (&of.text, &of.module) < (&it.text, &it.module));
            let alike = |of: &&Behind| (&of.text, &of.module) == (&it.text, &it.module);
            all[from..].iter().take_while(alike).any(|of| of == it)
        };
        let list = |of: &Told, beside: &Told| {
            let (mut names, mut passes) = (of.names.clone(), of.passes.clone());
            let alone = |it: &&Behind| !has(&beside.unlisted, it);
            let mut theirs: TextMap<&str, Vec<&str>> = Default::default();
            for (name, _) in beside.names.iter().filter(|_| !of.unlisted.is_empty()) {
                if let Some((text, _)) = name.rsplit_once('.') {
                    theirs.entry(text).or_default().push(name);
                }
            }
            for it in of.unlisted.iter().filter(alone) {
                // (only what the other has too is kept below)
                let few = theirs.get(&*it.text).map_or(&[][..], |all| &all[..]);
                let behind_it = beside.unlisted.binary_search_by(|of| of.text.cmp(&it.text));
                let listed = match behind_it.is_err() && few.len() < it.items.places() {
                    true => it.listed_among(few.iter().copied()),
                    false => Vec::from_iter(it.listed()),
                };
                for (text, g) in listed {
                    passes
                        .extend((!it.passes.is_empty()).then(|| (text.clone(), it.passes.clone())));
                    names.push((text, GlobalId(g)));
                }
            }
            passes.sort_by(|a, b| a.0.cmp(&b.0));
            (names, passes)
        };
        let (their_names, their_passes) = list(other, &self);
        (self.names, self.passes) = list(&self, other);
        let theirs: TextSet<_> = their_names.iter().collect();
        let passes = |of: &[(String, Passes)], name: &str| {
            let at = of.binary_search_by(|it| (*it.0).cmp(name));
            at.ok().map(|at| of[at].1.clone())
        };
        let alike = |name: &str| passes(&self.passes, name) == passes(&their_passes, name);
        (self.names).retain(|it| theirs.contains(&it) && alike(&it.0));
        self.unlisted.retain(|it| has(&other.unlisted, it));
        let theirs: TextSet<_> = other.renamed.iter().collect();
        self.renamed.retain(|it| theirs.contains(&it));
        self.qualifiers.retain(|it| other.qualifiers.contains(it));
        self.patterns.retain(|it| other.patterns.contains(it));
        let named = |g: GlobalId| {
            self.names.iter().any(|it| it.1 == g) || self.unlisted.iter().any(|it| it.has(g.0))
        };
        (self.operators).retain(|it| other.operators.contains(it) && named(it.0));
        self
    }
}

impl<'a, 't> Scoper<'a, 't> {
    /// What [`Admit::brought`] is told; `decls` are the file's declarations. It goes by the file's TEXT alone, so that it is
    /// one answer for the whole file, whenever a text is printed. Left out: what an `open` brings (it stands at the top
    /// level or in a `module _` body, and names what it brings), and what a declaration there would declare. Such a
    /// declaration is refused, but its name is entered, and the file's own names are looked up first.
    /// `also`: names that count as brought though no line asks for them. `unlisted`: as for [`written_behind`].
    pub(super) fn brought_for_good(
        &self,
        decls: &[DeclId],
        also: Vec<(String, GlobalId)>,
        mut unlisted: Option<&mut Unlisted<'_>>,
    ) -> (ByName<GlobalId>, ByName<Passes>) {
        let taken: TextSet<&str> = self.taken_among(decls, false).into_iter().collect();
        let mut names = self.header().imports.asked_alone();
        names.extend(also);
        names.retain(|(s, _)| !taken.contains(&s.as_str()));
        let mut passes = self.header().imports.passing();
        // What a module has that the header brings under a qualifier, `Q.x`. The header's own checks see to it that `Q`
        // names one module ([`Self::qualifier_is_new`]). Left out: a row that a member of an item spelled `Q` covers, and one that denotes
        // several things (constructors that share a spelling). (The display sorts the ways: `antt_text::show::Ways`.)
        //
        // And what stands behind a module that such a module's table has a row for, `Q.AA.x` after `pub use lib.A as AA`, and so on through a chain of
        // them. Each table is taken as the reader of a path takes it ([`Self::module_below`]): the file's own view of the module if
        // the file holds it, else the row's, which is the view from outside.
        let taken = self.taken_before_a_dot(decls);
        for (q, table) in self.header().qualifiers.sorted() {
            if taken.contains(&q.characters()) {
                continue;
            }
            let behind = self.behind_a_qualifier(q.characters(), table, unlisted.as_deref_mut());
            let passing = behind.iter().filter(|b| !b.passes.is_empty());
            passes.extend(passing.map(|b| (b.path.clone(), b.passes.clone())));
            names.extend(behind.into_iter().map(|b| (b.path, b.item)));
        }
        passes.sort_by(|a, b| a.0.cmp(&b.0));
        (names, passes)
    }

    /// What can be written behind `q`, a name for the module of `table`.
    pub(super) fn behind_a_qualifier(
        &self,
        q: &str,
        table: &Arc<ModuleExports>,
        unlisted: Option<&mut Unlisted<'_>>,
    ) -> Vec<Reached> {
        // (Not into a part, nor into a plug-in's module: any question to a table that has syntax counts as going through all of it, [`Asked::of`], whether
        // or not a report prints anything, and nothing would hold that to the row that led there.)
        let below = |from: &ModuleExports, row: &ModuleRow| {
            let a_file = self.plugins.leave_to_a_file(&row.table.module);
            let seen = a_file.then(|| match self.held(&row.table.module) {
                _ if row.table.block_in > 0 => self.as_this_file_sees(&row.table),
                Some(Ok(own_view)) => Arc::clone(own_view),
                _ => Arc::clone(&row.table),
            });
            Some(self.behind_the_row(from, row, seen?))
        };
        // (the item beside a module's name is looked at whatever rows the module has, since a file is not held to all of them)
        let asked = |table: &ModuleExports, beside: Option<GlobalId>| {
            self.asked.behind_a_qualifier(table);
            _ = beside.map(|item| self.fields_or_constructors(item));
        };
        // (the item that is spelled like the module)
        let beside = self.shared(q);
        let covers = |item: GlobalId, row: &Import| self.covers(item, row);
        let table = (table, false);
        // (only a file that prints something is held to the rows that lead to these items)
        self.globals.marks().for_what_is_printed(|| {
            let all = &|_| true;
            written_behind((q, beside), table, &asked, &below, all, &covers, unlisted)
        })
    }

    /// The header has brought its constructors. A name that they share with the file's is the file's from now on, with their fixity.
    pub(super) fn share_constructors_with_the_header(&mut self) {
        let shares = |it: &&str| {
            (self.shares_with_the_header(it) && !self.a_line_waits_with(it))
                && !self.frames[FILE].shared.contains_key(*it)
                && !self.rows().any(|row| row.public && row.spelling == *it)
                && !(self.module_rows()).any(|row| takes_the_name(it, &row.spelling))
                && self.own_child_named(it).is_none()
        };
        let all = self.frames[FILE].below.sorted_where(shares);
        for (name, at) in Vec::from_iter(all.map(|it| (*it.0, it.1[0].0))) {
            if let Some(fixity) = self.fixity_brought(name) {
                let own = self.frames[self.frames.top()].fixities.get(name).copied();
                (self.errors).extend(own.and_then(|own| self.restates(fixity, own).err()));
                let at = own.map_or(at, |it| it.1);
                (self.frames).declare_fixity(name.to_string(), fixity, at, &mut self.ops);
            }
            // (a refused line may have the name)
            if self.lookup_blocks(name).is_none() {
                let fixity = self.frames.fixity(self.frames.top(), name);
                (self.frames).share((FILE, name), (fixity, [true, false]), &mut self.ops);
                self.frames.is_declared_in_the_sections(name);
            }
        }
    }

    /// The fixity with which the header brought `name`. None for a closed operator, whose fixity is never read.
    fn fixity_brought(&self, name: &str) -> Option<Fixity> {
        (self.header().imports.fixity(name)).filter(|_| layers::takes_a_fixity(name))
    }

    /// [`Self::fixity_brought`], if the file's constructors share `name`.
    pub(super) fn shared_fixity(&self, name: &str) -> Option<Fixity> {
        let shared = self.frames[FILE].shared.contains_key(name) || self.a_line_waits_with(name);
        (self.fixity_brought(name)).filter(|_| shared && self.shares_with_the_header(name))
    }

    /// Refuses the fixity `own`, which is given to the shared name at `at`, unless it is the one that was `brought`.
    pub(super) fn restates(&self, brought: Fixity, (own, at): (Fixity, TokIx)) -> SResult<()> {
        match brought == own {
            true => Ok(()),
            false => self.finds_cold(self.span(at), |s| {
                crate::matter::scope::Finding::FixityOfASharedConstructor {
                    name: s.named_at(at),
                    brought: Self::fixity_declared(Some(brought)).expect("given"),
                }
            }),
        }
    }

    /// Whether the file declares constructors alone under `name`, and the header brings some, or may yet.
    fn shares_with_the_header(&self, name: &str) -> bool {
        use layers::Takes::{Constructor, Declaration};
        let (header, all) = (&self.header().imports, self.frames[FILE].below.get(name));
        let takes = |so| all.is_some_and(|all| all.iter().any(|it| it.1 == so));
        (self.shares_names && takes(Constructor) && !takes(Declaration))
            && (matches!(header.denotes(name), Some(Visible::Cons(_)))
                && header.is_asked_for(name, false)
                || self.a_line_waits_with(name))
    }

    fn a_line_waits_with(&self, name: &str) -> bool {
        let mut all = (self.waiting_lines.iter()).flat_map(|it| it.0.leaves(false, false));
        all.any(|it| self.last_name(it.local()) == name)
    }

    /// The texts `Q.x` that mean a member of an item `Q` and not the `x` of the module that the header brings under the same spelling
    /// ([`Self::covered_names`]); and the bare names that constructors share with those that lines bring, which do not say which one is meant.
    pub(crate) fn covered_for_good(&self) -> Vec<String> {
        let waiting = (self.waiting_lines.iter()).flat_map(|it| it.0.leaves(false, false));
        let waiting = (waiting.map(|it| self.last_name(it.local())))
            .filter(|it| self.shares_with_the_header(it));
        let shared = self.frames.outward().flat_map(|(_, f)| {
            let all = f.shared.sorted();
            (all.filter(|it| it.1.1 || f.names.contains_key(it.0))).map(|it| &**it.0)
        });
        (self.covered_names().iter())
            .flat_map(|c| {
                let head = &c.spelling;
                c.names.iter().map(move |x| format!("{head}.{x}"))
            })
            .chain(shared.chain(waiting).map(String::from))
            .collect()
    }

    /// What the header and the text's paths are warned of, in the order of the places. To be asked once the whole text is read and before [`Self::asked`], which hands over what was asked of
    /// other modules' tables and empties the list. A module that is all header asks those tables for the covered names here and nowhere else, so without this its cached file would
    /// outlive an edit that changes them.
    pub(crate) fn header_warnings(&self) -> Vec<HeaderWarning> {
        let mut covered = self.covered_names();
        // (a name may be read more than once)
        covered.extend(self.covered_on_the_way.borrow().iter().cloned());
        covered.sort_by(|a, b| {
            (a.at.start, a.at.end, &a.spelling, &a.names).cmp(&(
                b.at.start,
                b.at.end,
                &b.spelling,
                &b.names,
            ))
        });
        covered.dedup();
        (covered.into_iter().map(HeaderWarning::Covered)).collect()
    }

    /// A path of this text has come to `table`, another module's, which has under `head` an item and the row `row` that denotes a module, and goes on by the one name `member`, a
    /// member of the item, which is what the path then means. What the reader is warned of, if the module has that name too, as another thing
    /// ([`Self::covers`]). `seen`: the module's table as the path would go on by it. `path`: the path as it is written, up to `head`, and whether it stands behind `package`. `at`: where it
    /// stands.
    pub(super) fn covered_behind(
        &self,
        (table, row, seen): (&ModuleExports, &ModuleRow, &ModuleExports),
        (head, member): (&str, &str),
        (path, rooted): (String, bool),
        at: Span,
    ) -> Option<Covered> {
        let [item] = self.asked.named(table, head)[..] else {
            return None;
        };
        let there = self.asked.named(seen, member);
        (there.iter().any(|r| self.covers(item.global, r))).then(|| Covered {
            at,
            spelling: path,
            module: self.as_a_warning_says(&row.table.module),
            names: vec![member.to_string()],
            through: Some(self.as_a_warning_says(&table.module)),
            rooted,
        })
    }

    /// The walk was the reading of the name at `at`: what it met covered on its way is warned of there. Only a reader of names says this ([`Asked::was_the_reading_of`]).
    pub(super) fn what_the_walk_met_covered_stands_at(&self, at: Span) {
        if let Some(covered) = self.covered_by_the_walk.borrow_mut().take() {
            (self.covered_on_the_way.borrow_mut()).push(Covered { at, ..covered });
        }
    }

    /// What the shared spelling `q` covers.
    pub(super) fn covered_under(&self, q: &str, shared: &(GlobalId, Span)) -> Option<Covered> {
        let table = (self.frames.qualifier(q)).filter(|_| self.shared(q) == Some(shared.0))?;
        self.covered_in(table, q, shared)
    }

    pub(super) fn covered_in(
        &self,
        table: &Arc<ModuleExports>,
        q: &str,
        (item, at): &(GlobalId, Span),
    ) -> Option<Covered> {
        let names = self.covered_by(*item, &self.as_this_file_sees(table));
        (!names.is_empty()).then(|| Covered {
            at: *at,
            spelling: q.to_string(),
            module: self.as_a_warning_says(&table.module),
            names,
            through: (self.holds_the_block(table)).then(|| self.as_a_warning_says(table.home())),
            rooted: false,
        })
    }

    /// What the header's shared spellings cover ([`Covered`]), in the order of the places.
    fn covered_names(&self) -> Vec<Covered> {
        let shared = self.frames.lines().flat_map(|it| it.shared.sorted());
        let mut covered = Vec::from_iter(shared.filter_map(|it| self.covered_under(it.0, it.1)));
        covered.sort_by_key(|c| (c.at.start, c.at.end));
        covered
    }

    /// The qualifiers of the header that [`Self::brought_for_good`] goes through, each with the whole name of its module: those from which a path that
    /// is pasted into the file goes down the `mod` lines. So not a qualifier whose line comes to its module through a row: from such a one a path goes down only
    /// where the file could also write the module's own whole path, which is not known here. (A named block has no children, so it is always kept.)
    fn qualifiers_for_good(&self, decls: &[DeclId]) -> Vec<(String, String)> {
        let taken = self.taken_before_a_dot(decls);
        (self.header().qualifiers.sorted())
            .filter(|(q, _)| !taken.contains(&q.characters()))
            .filter(|(_, table)| table.taken_at.is_empty() || self.holds_the_block(table))
            .filter(|(q, table)| {
                table.block_in > 0
                    || !(self.header().through_rows.iter()).any(|(through, _)| through == q)
            })
            .map(|(q, table)| (q.to_string(), table.module.clone()))
            .collect()
    }

    /// Spellings that the file may be able to write and antt does not print by: `lib.A.x`, by the whole name of a module that a `use` line names; if `mounted`,
    /// with the path at which the file's mounts put the library in place of its name, where that is another. They are candidates for [`Self::named_on_a_line`], which tests each. Left out, as in [`Self::brought_for_good`]: those
    /// whose first segment a declaration or an `open` line anywhere in the file takes.
    pub(super) fn written_the_long_way(
        &self,
        (decls, mounted): (&[DeclId], bool),
        sealed: &dyn Fn(GlobalId) -> bool,
    ) -> Vec<(String, OnALine)> {
        let taken = self.taken_before_a_dot(decls);
        let free =
            |path: &str| !taken.contains(&path.split('.').next().expect("a name has a segment"));
        // (Only sealed definitions whose row gives the right to unfold. Those are few, and the test of each spelling looks through the modules that the header names.)
        let rows = |behind: String, table: &ModuleExports| -> Vec<(String, OnALine)> {
            let names = self.asked.all_of(table).some_names();
            let all = (names.not_on_a_shelf().iter()).chain(names.sealed_on_the_shelf(true));
            let all = all.filter(|row| row.unfold && sealed(row.global));
            // (where the path leads to another table, it takes the item to tell whether that has it too)
            let leads_here = std::cell::LazyCell::new(|| {
                let (to, _) = self.module_path(Dotted::plain(&format!("{behind}._")))?;
                Some(to.module == table.module)
            });
            let late = names.late().filter(|it| it.row.unfold);
            let late = late.filter_map(|it| match it.found.get() {
                Some((row, _)) => sealed(row.global).then_some((row, Ok(row.global))),
                None if (*leads_here)? => Some((&it.row, Err(it.of.0.clone()))),
                None => (self.asked.named(table, &it.row.spelling).pop())
                    .map(|row| (row, Ok(row.global))),
            });
            let mut all = Vec::from_iter(all.map(|row| (row, Ok(row.global))).chain(late));
            all.sort_by_key(|it| &it.0.spelling);
            (all.into_iter())
                .map(|(row, it)| (format!("{behind}.{}", row.spelling), it))
                .collect()
        };
        let mut names = Vec::new();
        for (whole, table) in self.taken_from.of_files() {
            let path = match mounted {
                true => self.mounts.written(whole),
                false => whole.into(),
            };
            if free(&path) && mounted == (path != whole) {
                names.extend(rows(path.into_owned(), table));
            }
        }
        names
    }

    /// What [`Admit::can_stand_on_a_line`] is told: of `names`, which are the sealed among what [`Admit::brought`] was told and [`Self::written_the_long_way`],
    /// those that pass the tests of [`Self::unfolded`]. (Asked when the header has been read, with no block of the file open. What the blocks around a group bind
    /// is told with the group: [`Admit::blocks_bind`].)
    pub(super) fn named_on_a_line(&self, names: &[(String, OnALine)]) -> Vec<(String, OnALine)> {
        let unmarked = self.globals.looks().for_words_and_the_editor();
        #[expect(
            clippy::disallowed_methods,
            reason = "the list goes to the unfolding help alone, which is shown only when a declaration is refused"
        )]
        let is_def = |g: GlobalId| unmarked.get(g).kind.may_be_unfolded();
        let from_below = |g: GlobalId| {
            let home = self.homes.get(&self.globals.file_of(g));
            (home.zip(self.module_name.as_deref()))
                .is_some_and(|(home, here)| ModuleExports::seen_whole_from(home, here))
        };
        (names.iter())
            .filter_map(|(spelling, told)| {
                let Ok(told) = told else {
                    return Some((spelling.clone(), told.clone()));
                };
                // (the definition that the line would take the spelling for, and whether its row lets this file unfold it)
                let (g, may) = match self.module_path(Dotted::plain(spelling)) {
                    Some((exports, rest)) => {
                        let named = self.asked.named(&exports, rest);
                        let row = named.iter().find(|i| is_def(i.global))?;
                        (row.global, row.unfold)
                    }
                    // (a dotted spelling that is no module's path here cannot be written: say, a whole name behind a `use`d name that is
                    // spelled like its library)
                    None if spelling.contains('.') => return None,
                    None => (*told, self.may_unfold.contains(told)),
                };
                (g == *told && is_def(g) && (may || from_below(g)))
                    .then(|| (spelling.clone(), Ok(g)))
            })
            .collect()
    }

    /// The spellings that a declaration or an `open` line takes anywhere in the file, whose declarations are `decls`: at the top level,
    /// in a `module _` body or in a `mutual` block. Of a host's term: what the host has bound around it.
    fn taken_anywhere(&self, decls: &[DeclId]) -> Vec<&str> {
        self.taken_among(decls, true)
    }

    /// `in_blocks`: in named blocks too. (A printer knows where their names hold.)
    fn taken_among(&self, decls: &[DeclId], in_blocks: bool) -> Vec<&str> {
        let waiting = (self.waiting_lines.iter()).flat_map(|it| it.0.leaves(false, false));
        let all = self.toks.in_blocks.get().map_or(&[][..], |it| it);
        let inside = |t: &TokIx| all.binary_search_by_key(t, |it| it.0);
        let taken = (self.taken(decls, true).into_iter())
            .filter(|t| in_blocks || !inside(t).is_ok_and(|k| all[k].1.contains('.')))
            .chain(waiting.map(|leaf| leaf.local()))
            .filter_map(|tok| self.text(tok).rsplit('.').next());
        let variables = self.locals.iter().filter_map(|it| it.name.as_deref());
        taken.chain(self.lent()).chain(variables).collect()
    }

    /// What is taken outside the named blocks, and the names of the outermost of them.
    fn taken_before_a_dot(&self, decls: &[DeclId]) -> TextSet<&str> {
        let all = self.toks.in_blocks.get().map_or(&[][..], |it| it);
        let blocks = all.iter().filter(|it| it.2.0 && !it.1.contains('.'));
        let blocks = blocks.map(|it| &*it.1);
        (self.taken_among(decls, false).into_iter().chain(blocks)).collect()
    }

    /// The spellings that a host lends or opens for its term, variables apart, the first name of each dotted path that it lends with no owner, and the names that it refuses.
    fn lent(&self) -> impl Iterator<Item = &str> {
        (self.frames.spellings()).chain(self.names_alone.iter().map(String::as_str))
    }

    /// The spellings that a declaration takes there. They are names of the module; what an `open` line brings is not.
    pub(super) fn declared_anywhere(&self, decls: &[DeclId]) -> Vec<&'a str> {
        let taken = self.taken(decls, false);
        taken.into_iter().map(|tok| self.text(tok)).collect()
    }

    /// Where the names of [`Self::taken_anywhere`] are written, or with no `opened` those of [`Self::declared_anywhere`].
    pub(super) fn taken(&self, decls: &[DeclId], opened: bool) -> Vec<TokIx> {
        let mut taken = Vec::new();
        let mut todo: Vec<DeclId> = decls.to_vec();
        while let Some(d) = todo.pop() {
            match self.cst.decl(self.unwrap_private(d).1) {
                cst::Decl::Module { name: Some(_), .. } if !opened => {}
                cst::Decl::Module { body, .. } => todo.extend(body.items.iter()),
                cst::Decl::Mutual(b) => todo.extend(b.items.iter()),
                cst::Decl::Open(o) if opened => {
                    taken.extend(o.using.items.iter().map(|it| it.local()));
                }
                line @ cst::Decl::Use(u) if opened && !line.is_of_the_header() => {
                    taken.extend(u.leaves(false, false).iter().map(cst::UseLeaf::local));
                }
                cst::Decl::Open(_) => {}
                _ => taken.extend((self.group_names(d).into_iter().flatten()).map(|(tok, ..)| tok)),
            }
        }
        taken
    }

    /// The spellings of the parameters of every `module _` block of the file, whose declarations are `decls`.
    fn parameters_anywhere(&self, decls: &[DeclId]) -> Vec<&'a str> {
        let mut named: Vec<&str> = Vec::new();
        let mut todo: Vec<DeclId> = decls.to_vec();
        while let Some(d) = todo.pop() {
            if let cst::Decl::Module { params, body, .. } = self.cst.decl(self.unwrap_private(d).1)
            {
                todo.extend(body.items.iter());
                for binder in params {
                    if let cst::Binder::Typed(b) | cst::Binder::Implicit(b) = binder {
                        named.extend(b.names.iter().map(|name| self.text(*name)));
                    }
                }
            }
        }
        named
    }

    /// What [`Admit::operators`] is told, and [`Self::opened_alone`] with [`Self::operator_parts`]. `decls` are the file's declarations, whose fixity lines are in the
    /// frame by now, and `brought` is what [`Admit::brought`] was told. It goes by the file's text alone, as [`Self::brought_for_good`] does. Left out: an
    /// operator with a name part that occurs twice among the operators of the file and of its imports. Two that share a part are read
    /// together (spec §2.4, restriction R2), and the other may have no fixity. And one with a part that begins with the opener of a
    /// plug-in's syntax, or that is a name of the file or of its `use` lines too (restriction R1).
    pub(super) fn operators_for_good(
        &self,
        decls: &[DeclId],
        brought: &[(String, GlobalId)],
    ) -> (
        WithFixities<String>,
        WithFixities<GlobalId>,
        [Vec<String>; 2],
    ) {
        let closed = |name: &str| {
            !name.starts_with(antt_text::atoms::HOLE) && !name.ends_with(antt_text::atoms::HOLE)
        };
        let mut all: Vec<&str> = self.taken_anywhere(decls);
        // (a parameter of a `module _` block may be an operator too, and is read together with one that shares a part with it)
        all.extend(self.parameters_anywhere(decls));
        let words: TextSet<&str> =
            (all.iter().copied().chain(self.header().imports.asked())).collect();
        all.extend(self.header().imports.spellings());
        all.retain(|name| atoms::has_a_hole(name));
        all.sort_unstable();
        all.dedup();
        let mut shared: Vec<&str> = all.iter().flat_map(|name| atoms::atoms(name)).collect();
        shared.sort_unstable();
        let mut parts: Vec<String> = shared.iter().map(|part| part.to_string()).collect();
        parts.dedup();
        // (the parts that stand in the list more than once)
        let shared: Vec<&str> = (shared.chunk_by(|a, b| a == b))
            .filter(|same| same.len() > 1)
            .map(|same| same[0])
            .collect();
        // (a token that begins with the opener of syntax that the header brings is lexed as a use of that syntax, and so is a token that
        // is such a syntax's word)
        let opens = |part: &str| {
            (self.syntax.iter()).any(|(known_by, ..)| {
                match known_by.chars().any(char::is_alphanumeric) {
                    true => part == known_by,
                    false => part.starts_with(&**known_by),
                }
            })
        };
        let alone = |name: &str| {
            atoms::atoms(name).all(|part| {
                shared.binary_search(&part).is_err() && !opens(part) && !words.contains(part)
            })
        };
        let fixity = |name| self.frames.fixity(self.frames.top(), name);
        let mut own: WithFixities<String> = (decls.iter())
            .flat_map(|d| self.group_names(*d).into_iter().flatten())
            .map(|(tok, ..)| self.text(tok))
            .filter(|name| fixity::is_operator_name(name) && alone(name))
            .map(|name| (name, fixity(name)))
            .filter(|(name, fixity)| closed(name) || fixity.is_some())
            .map(|(name, fixity)| (name.to_string(), fixity))
            .collect();
        own.sort_by(|a, b| a.0.cmp(&b.0));
        own.dedup_by(|a, b| a.0 == b.0);
        let others = (brought.iter())
            .filter(|(name, _)| {
                !name.contains('.') && fixity::is_operator_name(name) && alone(name)
            })
            .map(|(name, g)| match self.frames.innermost(name) {
                Some(lent) => (name, *g, self.frames.fixity(lent.at, name)),
                None => (name, *g, self.header().imports.fixity_brought(name, *g)),
            })
            .filter(|(name, _, fixity)| closed(name) || fixity.is_some())
            .map(|(_, g, fixity)| (g, fixity))
            .collect();
        // (among them are the names that `open` lines bring and the blocks' parameters, whose fixities are looked at where each is in force)
        let alone = (all.iter().filter(|name| alone(name)))
            .map(|name| name.to_string())
            .collect();
        (own, others, [alone, parts])
    }

    /// The first segments of the qualifiers, sorted; and what [`Admit::header_brings`] is told of them, of the names `items`, of syntax and of libraries, unsorted.
    fn spellings_brought(&self, items: TextSet<&str>) -> (Vec<String>, HeaderSays) {
        let heads: Vec<String> = (self.header().qualifiers.sorted())
            .map(|(q, _)| q.to_string())
            .collect();
        let modules = heads.iter().map(|head| (Of::AModule, head.clone()));
        // (That an item is also brought under a qualifier's first segment is said apart. `Prim` is always such a segment.)
        let both = heads.iter().filter(|head| items.contains(head.as_str()));
        let both = both.map(|head| (Of::AsAName, head.clone()));
        let behind_a_word = self.syntax.iter().filter(|s| s.3.contains(' '));
        let spellings = (items.sorted().map(|it| it.to_string()))
            .chain(heads.iter().cloned())
            .chain(behind_a_word.map(|s| s.3.clone()));
        let says = HeaderSays {
            spellings: spellings.collect(),
            words: (modules.chain(both).chain(self.libraries_named())).collect(),
            passed_on: Vec::new(),
            passed_on_by: Vec::new(),
            taken_from: Vec::new(),
            openers: (self.syntax.iter().filter(|s| !s.3.contains(' ')))
                .map(|s| s.0.clone())
                .collect(),
        };
        (heads, says)
    }

    /// [`HeaderSays::passed_on`], with the best-ranked module ([`antt_text::show::Ways::rank`]) where several pass an item on. Left out: an item that the module itself declares, a private row, a row that denotes several
    /// things or a field, a row under another name than the item's own, and an item from whose own module the header takes names.
    #[expect(
        clippy::disallowed_methods,
        clippy::disallowed_fields,
        reason = "a file whose report asks of an entry is held to what these tables say of the name (session/walks.rs)"
    )]
    fn passed_on(&self) -> (ByName<String>, ByName<crate::elab::PassedOn>) {
        let said = self.globals.looks().as_its_table_says();
        let mut by: TextMap<String, &str> = Default::default();
        let mut by_table = Vec::new();
        for (_, table) in self.taken_from.of_files() {
            let counts = |row: &Import| {
                let file = self.globals.file_of(row.global);
                (row.public
                    && file != table.file
                    && table.passes(row).is_empty()
                    && said.name(row.global) == row.spelling
                    && !said.is_a_field(row.global))
                .then_some(file)
            };
            // (which module a file is holds for every text, but for this file's own items)
            let home = |file| self.homes.get(&file).map(String::as_str);
            let once = (!self.homes.is_empty()).then(|| table.passed_on_once(&counts, &home));
            let once = once.filter(|it| it.1.binary_search(&self.file).is_err());
            by_table.extend(once.map(|it| (table.module.clone(), Arc::clone(&it.0))));
            let rows = once.map_or(table.names.not_on_a_shelf(), |it| &it.2);
            let alone = rows.chunk_by(|a, b| a.spelling == b.spelling);
            for row in alone.filter(|rows| rows.len() == 1).flatten() {
                if counts(row).is_some()
                    && let Some(home) = self.home_of(row.global)
                    && self.taken_from.of_module(home).is_none()
                {
                    let best = by.entry(format!("{home}.{}", row.spelling));
                    let best = best.or_insert(&table.module);
                    *best = std::cmp::min_by_key(*best, &table.module, |it| {
                        antt_text::show::Ways::rank(it)
                    });
                }
            }
        }
        let listed = by.into_sorted().map(|(whole, by)| (whole, by.to_string()));
        (listed.collect(), by_table)
    }

    /// The words of [`Of::BeginsAPath`]. (A host's lines have no text, so they go by the modules that they take names from.)
    fn libraries_named(&self) -> Vec<(Of, String)> {
        let written = self.read_as_libraries.iter().chain(&self.behind_package);
        let entry = |path: &Unmarked<'_>| {
            let first = antt_text::show::first_name(path.characters());
            (Of::BeginsAPath, first.to_string())
        };
        (written.map(entry))
            .chain(self.taken_from().map(|(path, _)| entry(&path)))
            .collect()
    }

    /// What [`Admit::patterns_brought`] is told.
    fn patterns_brought(&self) -> Vec<(String, GlobalId)> {
        #[expect(
            clippy::disallowed_methods,
            reason = "the ids are of rows that the header's lines asked a table for"
        )]
        let said = self.globals.looks().as_its_table_says();
        let marked = |name: &str| {
            let mut all = self.header().imports.held_against(name).map(|m| m.global);
            let one = (all.next()).filter(|g| all.next().is_none() && said.is_a_pattern(*g));
            Some((name.to_string(), one?))
        };
        self.header().imports.asked().filter_map(marked).collect()
    }

    /// Whether `g` is an item of this module, and not of an entry's earlier module, which is the same file.
    fn is_of_this_module(&self, g: GlobalId) -> bool {
        let from = self.modules_begun.last().map_or(0, |it| it.0);
        self.globals.file_of(g) == self.file && g.0 >= from
    }

    /// Whether this module declares `g` under `name`. (A field's row has the field's name alone, which a definition may have too.)
    pub(super) fn is_declared_here_as(&self, name: &str, g: GlobalId) -> bool {
        let row = || self.globals.get(g);
        self.is_of_this_module(g)
            && *row().name == *name
            && !matches!(row().kind, GlobalKind::Field { .. })
    }

    /// What the scope says of names in which this scope checker has read a host's term. `names` has no item of the module, and no constructor, field or operator of the host's earlier modules.
    /// With it come the names that pass terms, for [`Scoped::opened`].
    pub(crate) fn told_of_a_guest(&mut self) -> (Told, Vec<OpenedHere>) {
        let (heads, mut says) =
            self.spellings_brought(self.header().imports.asked().chain(self.lent()).collect());
        says.sort();
        #[expect(
            clippy::disallowed_methods,
            reason = "the ids are of rows of tables that a line names"
        )]
        let said = self.globals.looks().as_its_table_says();
        let declared = (self.held_as).map(|held| Apart {
            here: self.file,
            said,
            held: Some(held),
            beside_a_shelf: true,
            but: &|_| false,
            but_of: &|_| false,
        });
        let (all, operators) = (Vec::new(), self.header().imports.unasked_operators());
        let mut unlisted = Unlisted { all, declared };
        let (mut names, mut passes) = self.brought_for_good(&[], operators, Some(&mut unlisted));
        let mut unlisted = unlisted.all;
        unlisted.sort_by(|a, b| (&a.text, &a.module).cmp(&(&b.text, &b.module)));
        self.those_that_pass_terms_apart(&mut names, &mut passes);
        let free = |name: &&str| self.lookup_local(name).is_none() && !self.is_lent_alone(name);
        let lent = |name: &str| match self.lookup_blocks(name)? {
            Visible::Global(g) => Some((name.to_string(), g)),
            Visible::Cons(all) if all.len() == 1 => Some((name.to_string(), all[0])),
            _ => None,
        };
        names.extend(self.frames.spellings().filter(free).filter_map(lent));
        let as_declared = |name: &str, g: &GlobalId| self.is_declared_here_as(name, *g);
        let declared: Set<GlobalId> = (names.iter())
            .filter_map(|(name, g)| as_declared(name, g).then_some(*g))
            .collect();
        // (Not a constructor: ways go by whole names, which two constructors may share. Nor a field, which is read through its record, nor an operator, whose fixity goes with its name. Nor by a dotted name: a term cannot reach its own module by a path.)
        let renamed = |name: &str, g: &GlobalId| {
            let row = self.globals.get(*g);
            !declared.contains(g)
                && !name.contains('.')
                && !matches!(row.kind, GlobalKind::Con { .. } | GlobalKind::Field { .. })
                && ![name, row.name]
                    .into_iter()
                    .any(antt_text::atoms::has_a_hole)
        };
        names.retain(|(name, g)| self.globals.file_of(*g) != self.file || renamed(name, g));
        let mut taken = says.spellings.clone();
        taken.retain(
            |name| match self.frames.means(name).as_ref().map(|it| &*it.it) {
                Some(Visible::Global(g)) => !as_declared(name, g),
                Some(Visible::Cons(all)) => !all.iter().any(|g| as_declared(name, g)),
                _ => true,
            },
        );
        let mut patterns = self.patterns_brought();
        patterns.retain(|it| names.contains(it));
        let renamed = (names.extract_if(.., |(_, g)| self.is_of_this_module(*g)))
            .map(|(name, g)| (name, self.globals.get(g).name.to_string()))
            .collect();
        let (_, operators, [alone, _]) = self.operators_for_good(&[], &names);
        self.opened_alone = alone;
        let lent = |it| OpenedHere { lent: true, ..it };
        let used = self.used_in_force().into_iter().map(lent).collect();
        let told = Told {
            renamed,
            operators,
            qualifiers: self.qualifiers_for_good(&[]),
            covered: self.covered_for_good(),
            taken,
            says,
            heads,
            names,
            unlisted,
            passes,
            patterns,
        };
        (told, used)
    }

    /// The header has been read, and no declaration yet: tells the session of it ([`Admit::header_brings`] and what is said after it). `decls`: the file's declarations.
    /// `for_a_text`: there is a text, into which a reader can paste a line. If not, what only advice for such a line goes by is left untold
    /// ([`Admit::can_stand_on_a_line`], [`Admit::free_for_a_use_line`]).
    pub(super) fn tell_of_the_header(
        &mut self,
        decls: &[DeclId],
        for_a_text: bool,
        admit: &mut dyn Admit,
    ) -> SResult<()> {
        self.header_told = true;
        let (heads, mut says) = self.spellings_brought(self.header().imports.asked().collect());
        // (where `quote {◌}` is brought in, nothing else is called `quote`)
        let mut behind_a_word = self.syntax.iter().filter(|s| s.3.contains(' '));
        if let Some((word, .., at)) = behind_a_word.find(|s| says.spellings.contains(&s.0)) {
            return self.err(*at, format!("`{word}` begins this syntax, and a name or a module is brought in under that spelling too: bring one of the two in under another name (`… as …`)"));
        }
        // (so that nothing is printed or advised by a name of the prelude's that is refused above the file's own declaration or `open` line)
        let taken = self.taken_anywhere(decls).into_iter();
        let preludes = taken.filter(|name| self.is_the_preludes(name));
        says.spellings.extend(preludes.map(str::to_string));
        // (a child of the module is in the module's scope, where it hides a library of its spelling)
        if self.mentioned.is_some() {
            let declared = self.declared_children().map(|c| c.to_string());
            let given = self.given_children.iter().map(Unmarked::to_string);
            for child in declared.chain(given) {
                says.words.push((Of::AModule, child.clone()));
                // (one named `Prim` hides the prelude's qualifier, which is always among the spellings)
                match child == crate::session::PRIM_MODULE_NAME {
                    true => says.words.push((Of::AChild, child)),
                    false => says.spellings.push(child),
                }
            }
        }
        // (a qualifier's first segment too: in a group that binds it, what could be printed behind it is written otherwise)
        self.brought = says.spellings.clone();
        // (In a text the prelude's operators are printed as what a line brings is, `¬ A`. A module that a host program builds keeps their whole names, since the host may give
        // something else the spelling of a part of one.)
        let preludes = match for_a_text {
            true => self.header().imports.unasked_operators(),
            false => Vec::new(),
        };
        (self.brought).extend(preludes.iter().map(|(name, _)| name.clone()));
        self.brought.sort();
        self.brought.dedup();
        if for_a_text && admit.prints() {
            let names = (0..self.toks.len() as u32).map(TokIx).filter_map(|t| {
                let is_a_name = matches!(self.toks.kind(t), TokKind::Name | TokKind::QName);
                is_a_name.then(|| antt_text::show::first_name(self.text(t)))
            });
            // (a plug-in reads the body of its bracket later, perhaps by a narrower rule for names than antt's)
            let bodies = (0..self.toks.len() as u32).map(TokIx);
            let bodies = bodies.filter(|t| self.toks.kind(*t) == TokKind::SyntaxBody);
            let in_brackets = bodies.map(|t| self.text(t)).flat_map(|body| {
                (body.split(|c| !crate::token::is_name_char(c)))
                    .chain(body.split(|c: char| !c.is_alphanumeric() && c != '_'))
            });
            let known_by = self.syntax.iter().map(|syntax| &*syntax.0);
            let brought = self.brought.iter().map(String::as_str);
            let all = (names
                .chain(in_brackets)
                .chain(self.header().imports.spellings()))
            .chain(brought)
            .chain(known_by)
            .chain(self.taken_anywhere(decls));
            let words: TextSet<&str> = all.flat_map(atoms::atoms).chain([""]).collect();
            (says.words).extend(words.into_sorted().map(|it| (Of::AWord, it.to_string())));
            (says.passed_on, says.passed_on_by) = self.passed_on();
            let tables = self.taken_from.sorted();
            says.taken_from = tables.map(|(_, table)| table.module.clone()).collect();
            let taken = self.taken_anywhere(decls).into_iter();
            let declared = taken.filter(|name| !atoms::has_a_hole(name));
            (says.words).extend(declared.map(|it| (Of::Declared, it.to_string())));
        }
        says.sort();
        admit.header_brings(says);
        admit.qualifiers_begin_with(&heads);
        #[expect(
            clippy::disallowed_methods,
            reason = "the ids are of rows that the header's lines asked a table for"
        )]
        let said = self.globals.looks().as_its_table_says();
        let held = |g| admit.held_as(g);
        // (a line may unfold what this file or a module above declares, whatever its row says)
        let above = |module: &str| {
            let here = self.module_name.as_deref();
            here.is_some_and(|here| ModuleExports::seen_whole_from(module, here))
        };
        let listed = |table: &ModuleExports| table.file == self.file || table.whole;
        let declared = admit.takes_names_unlisted().then_some(Apart {
            here: self.file,
            said,
            held: admit.prints().then_some(&held),
            beside_a_shelf: false,
            but: &listed,
            but_of: &above,
        });
        let all = Vec::new();
        let mut unlisted = Unlisted { all, declared };
        let (mut names, mut passes) = self.brought_for_good(decls, preludes, Some(&mut unlisted));
        let unlisted = unlisted.all;
        self.those_that_pass_terms_apart(&mut names, &mut passes);
        admit.names_pass(passes, unlisted);
        admit.brought(
            &names,
            &self.qualifiers_for_good(decls),
            &self.covered_for_good(),
        );
        admit.patterns_brought(self.patterns_brought());
        #[expect(
            clippy::disallowed_methods,
            reason = "the ids are of rows that the header's lines asked a table for"
        )]
        let said = self.globals.looks().as_its_table_says();
        let named = |name| {
            self.header()
                .imports
                .held_against(name)
                .map(move |m| (name, m.global))
        };
        let instances = (self.header().imports.asked().flat_map(named))
            .filter(|(_, g)| said.is_an_instance(*g))
            .map(|(name, g)| (g, self.header().imports.passes(name, g)));
        admit.instances_brought(instances.collect(), self.globals.for_the_session());
        if for_a_text && admit.prints() {
            let sealed = |g| admit.is_sealed(g);
            // (no mark: a reading by names alone does not come here, and must find the same leaves unused)
            let may_stand = self.leaving_no_mark(|this| {
                let for_a_line = names.iter().filter(|it| sealed(it.1));
                let mut for_a_line = Vec::from_iter(for_a_line.map(|it| (it.0.clone(), Ok(it.1))));
                // (the help takes the first that fits: so those of fewer names first, each kind in its order)
                for_a_line.sort_by_cached_key(|(spelling, _)| spelling.split('.').count());
                for mounted in [false, true] {
                    for_a_line.extend(this.written_the_long_way((decls, mounted), &sealed));
                }
                this.named_on_a_line(&for_a_line)
            });
            admit.can_stand_on_a_line(may_stand);
        }
        if for_a_text {
            let free = |name: &String| {
                !self.src.contains(name.as_str())
                    && self.header().imports.denotes(name).is_none()
                    && self.lookup_frames(name).is_none()
            };
            let free: Vec<String> = (std::iter::once("X".to_string()))
                .chain((1..).map(|k| format!("X{k}")))
                .filter(free)
                .take(crate::report::TRIAL_RUNS as usize + 1)
                .collect();
            let under_a_name: Vec<String> = (self
                .header()
                .qualifiers
                .sorted()
                .map(|(_, table)| table.module.clone()))
            .collect();
            admit.free_for_a_use_line(&free, &under_a_name);
        }
        let (own, others, [alone, parts]) = self.operators_for_good(decls, &names);
        admit.operators(&own, &others);
        (self.opened_alone, self.operator_parts) = (alone, parts);
        Ok(())
    }

    /// [`Self::tell_of_the_header`] for a module that a host builds, whose `use` lines have been read one by one ([`Self::use_line`]). What its groups will declare is not known
    /// yet, so nothing is left out for a declaration's sake, as it is in a text: a name counts as taken from the group on that declares it.
    pub(crate) fn the_stated_lines_are_read(&mut self, admit: &mut dyn Admit) -> SResult<()> {
        self.tell_of_the_header(&[], false, admit)
    }
}
