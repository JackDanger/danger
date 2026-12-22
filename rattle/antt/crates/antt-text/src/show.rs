// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A core term as data, and antt's spelling of it.
//!
//! Printing a term takes two steps. [`crate::copy::Copier`] walks a kernel term and copies it out of the
//! arena into a [`Term`], which owns everything it holds. [`layout`] then spells a `Term` in the core text
//! format. A front end with another syntax writes its own function in `layout`'s place.
//!
//! The two together print what `crate::print::Printer` prints, byte for byte. ([`layout_as`] spells two forms otherwise for a
//! reader of the surface language: [`Syntax::Surface`].)
//!
//! (No name is imported for the whole file: a test in antt-elab reads this file's type definitions to see
//! that none can hold a handle into a session.)

/// How a name is written into the format that a text is meant to be read back by.
pub type NameWriter = for<'s> fn(&'s str) -> std::borrow::Cow<'s, str>;

/// Which language's reader a term is spelled for ([`layout_as`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Syntax {
    /// the core text format, which `crate::parser` reads
    Core,
    /// The core text format, but for the forms that lose nothing by being spelled as the surface language reads them.
    /// A projection is `r.f` where that is read so, and else `(r).f`. A record value whose fields are `0`, `1` and so on is the tuple `(a, b)`.
    /// An implicit argument is written `{x = t}`, or left out where a printed argument determines it ([`Node::Implicit`]).
    /// So is an implicit argument of a record's field where the text tells which record the
    /// field is of; else it is written like an explicit one. The level arguments of an application's head are left
    /// out where its arguments determine them. A path or a cube applied to its dimensions is `p i`. A path
    /// constructor that is given all its data type's parameters is written without them and without its level arguments.
    /// An abstraction over dimensions is `λ i j. t`.
    /// An extension type is `(i j : 𝕀) → A [ φ ↦ u ]`, a system `[ φ ↦ u ]`, a partial element's type
    /// `[ φ ] → A`, a subtype `A [ φ ↦ u ]` if the faces cover its cofibration. An application of
    /// an operator is `a + b` where the file reads it so. A field of a value that an `open` line opened is
    /// written by the name that the line gave it. The true and the false cofibration are `0 = 0` and `0 = 1`.
    /// A face's proof is not written, `u 0`; a partial element is its body; `in_s` and `out_s` are not written; a
    /// composition is `hcom r s a [ φ ↦ j. u ]`, its cap first and without its type; a path type over a line of types is the
    /// extension type. A coercion along a data type's parameters is `tcoe r s (i. X p̄) u`, without the indices of `u`.
    Surface,
}

/// The module that a term is shown to a reader of (`Copier::at_home`). The default is no module.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Home {
    /// what the names of the module's own items begin with: `lib.M.`
    pub prefix: std::sync::Arc<str>,
    /// the same for each module beneath it whose items can stand in a term shown to that reader: `lib.M.S.`. For
    /// a module of an import graph: those that it reaches through its imports
    pub beneath: Vec<std::sync::Arc<str>>,
    /// how the items of OTHER modules (in a host's term: lent own items too) can be written in the module otherwise than by their whole names, because a `use` line of
    /// its header brings them, or brings their module, or a module above theirs, under a qualifier. Whoever sets it answers for this: nowhere in the module does
    /// what is written mean anything else, but where a variable, a label or a `where`-bound function hides its first name, as one
    /// may hide an own item, or a name does that a reader takes the first name for
    pub ways: Ways,
    /// the operators, the module's own and others', that can be used in operator form everywhere in the module: each one's whole
    /// name, sorted. One has a fixity that is in scope in the whole file, or is closed and needs none
    pub operators: std::sync::Arc<[std::sync::Arc<str>]>,
    /// the fixities of those of [`Home::operators`] that have one (a closed operator needs none): each one's whole name, sorted
    pub fixities: std::sync::Arc<[(std::sync::Arc<str>, Fixity)]>,
    /// where libraries are mounted for the module's text
    pub mounts: Mounts,
    /// the openers of the syntax that the module's header brings, `⟦` of `⟦◌⟧`, sorted ([`Home::opens_syntax`])
    pub openers: std::sync::Arc<[String]>,
}

/// The paths at which libraries are mounted for the texts of one library, each with that library's name. Such a text writes the path for the name.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Mounts {
    /// at the top: each begins a path in every text of the library
    pub top: AtTheTop,
    /// In a library's own tree, of whatever library: each by the whole name of the child that it is. The child of that name is the mounted library's root, for every reader.
    pub children: std::sync::Arc<[(String, String)]>,
    /// The paths at which libraries are mounted for themselves, sorted by the library's name: one list for all texts. Those of undeclared libraries lead nowhere from here, and it serves [`Mounts::in_a_mark`] alone.
    pub for_themselves: std::sync::Arc<[(String, String)]>,
    /// the names of the declared dependencies, sorted
    pub declared: std::sync::Arc<[String]>,
    /// the library whose texts these are
    pub of: String,
}

/// [`Mounts::top`], in the order of the paths.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct AtTheTop {
    paths: std::sync::Arc<[(String, String)]>,
    /// the places in `paths`, in the order of the libraries' names
    by_library: std::sync::Arc<[usize]>,
}

impl FromIterator<(String, String)> for AtTheTop {
    fn from_iter<I: IntoIterator<Item = (String, String)>>(all: I) -> AtTheTop {
        let mut paths = Vec::from_iter(all);
        paths.sort_by(|a, b| a.0.cmp(&b.0));
        AtTheTop::over(paths.into())
    }
}

impl std::ops::Deref for AtTheTop {
    type Target = [(String, String)];
    fn deref(&self) -> &Self::Target {
        &self.paths
    }
}

impl AtTheTop {
    /// `paths` must be sorted by path.
    fn over(paths: std::sync::Arc<[(String, String)]>) -> AtTheTop {
        let mut by_library = Vec::from_iter(0..paths.len());
        by_library.sort_by_key(|&at| &paths[at].1);
        let by_library = by_library.into();
        AtTheTop { paths, by_library }
    }

    fn at(&self, path: &str) -> Option<&str> {
        let (at, library) = self[..self.partition_point(|(at, _)| **at <= *path)].last()?;
        (at == path).then_some(library)
    }

    /// The paths at which `library` is mounted.
    pub fn of<'s>(&'s self, library: &'s str) -> impl Iterator<Item = &'s str> {
        let from = (self.by_library).partition_point(|&at| *self[at].1 < *library);
        let all = self.by_library[from..].iter().map(|&at| &self[at]);
        (all.take_while(move |it| it.1 == library)).map(|it| &*it.0)
    }
}

/// What follows `at`, a path of plain names, in `path`, if that begins with it: nothing, or a dot and names.
fn behind<'p>(at: &str, path: &'p str) -> Option<&'p str> {
    (at.split('.').enumerate()).try_fold(path, |rest, (k, name)| {
        let rest = if k == 0 {
            rest
        } else {
            rest.strip_prefix('.')?
        };
        let next = first_name(rest);
        (crate::atoms::canonical(next) == name).then(|| &rest[next.len()..])
    })
}

impl Mounts {
    /// [`Mounts::whole`] of a path that came to a library by another way than its first names: `whole` is the path from that library's name on. `None`: it leads to no mount below that.
    /// With it: how many names of `whole` the new library's name stands for.
    pub fn whole_below(&self, whole: &str) -> Option<(String, usize)> {
        let (below, _) = self.whole(&self.written_by_the_top(whole))?;
        let names = |path: &str| path.split('.').count();
        let fewer = (names(whole) + 1).checked_sub(names(&below))?;
        (fewer > 1).then_some((below, fewer))
    }

    /// [`Mounts::whole_below`], if the path by which the text writes `whole` begins with a mount at the top.
    pub fn below_as_written(&self, whole: &str) -> Option<(String, usize)> {
        self.whole(&crate::atoms::canonical(&self.written(whole)))?;
        self.whole_below(whole)
    }

    /// Whether a mount at the top lies on `whole`, a path from a library's name on, below a place where that library stands: a mount of it, or else its name.
    pub fn cover(&self, whole: &str) -> bool {
        let library = first_name(whole);
        let by_name = self.top.of(library).next().is_none().then_some(library);
        self.top.of(library).chain(by_name).any(|at| {
            let path = format!("{at}{}", &whole[library.len()..]);
            (self.whole(&crate::atoms::canonical(&path)))
                .is_some_and(|(_, names)| names > at.split('.').count())
        })
    }

    /// If `path` begins with one of the paths, the longest: `path` with the library's name in its stead, and how many names that path has.
    pub fn whole(&self, path: &str) -> Option<(String, usize)> {
        if self.top.is_empty() {
            return None;
        }
        let told = |at: &str, library: &str, rest: &str| {
            (format!("{library}{rest}"), at.split('.').count())
        };
        if path.contains(crate::atoms::ESCAPE_OPEN) {
            let begun = (self.top.iter())
                .filter_map(|(at, library)| Some(told(at, library, behind(at, path)?)));
            return begun.max_by_key(|(_, names)| *names);
        }
        let dots = path.rmatch_indices('.').map(|(dot, _)| dot);
        (std::iter::once(path.len()).chain(dots))
            .map(|end| path.split_at(end))
            .find_map(|(at, rest)| Some(told(at, self.top.at(at)?, rest)))
    }

    /// How the text writes the whole name, or the path from a library's name on, `whole`.
    pub fn written<'w>(&self, whole: &'w str) -> std::borrow::Cow<'w, str> {
        let first = first_name(whole);
        match self.only_a_child(first) {
            Some(child) => {
                let below = format!("{child}{}", &whole[first.len()..]);
                self.written_by_the_top(&below).into_owned().into()
            }
            None => self.written_by_the_top(whole),
        }
    }

    /// How a mark shows the whole name of an item that the text cannot write: by the path at which the item's library is mounted for itself, if it has one and is neither the text's own library
    /// nor a declared dependency; else by the text's own mounts.
    pub fn in_a_mark<'w>(&self, whole: &'w str) -> std::borrow::Cow<'w, str> {
        let first = first_name(whole);
        let plain = crate::atoms::canonical(first);
        let near =
            self.of == plain || (self.declared.binary_search_by(|it| (**it).cmp(&plain))).is_ok();
        let from = (self.for_themselves).partition_point(|(_, library)| **library < *plain);
        let its = self.for_themselves[from..].iter();
        let its = its.take_while(|(_, library)| !near && *library == plain);
        match its.min_by_key(|(at, _)| Ways::rank(at)) {
            Some((at, _)) => format!("{at}{}", &whole[first.len()..]).into(),
            None => self.written(whole),
        }
    }

    fn written_by_the_top<'w>(&self, whole: &'w str) -> std::borrow::Cow<'w, str> {
        let first = first_name(whole);
        let plain = crate::atoms::canonical(first);
        let paths = (self.top.of(&plain)).map(|at| format!("{at}{}", &whole[first.len()..]));
        // (of several, the best that no longer mount covers)
        let covered = |path: &str| self.meant(path).as_deref() != Some(whole);
        let best =
            paths.min_by(|a, b| (covered(a), Ways::rank(a)).cmp(&(covered(b), Ways::rank(b))));
        best.map_or(whole.into(), Into::into)
    }

    /// The shortest beginning of `path` that is no folder on the way to a mount, or all of it; and the folder in which that would lie.
    pub fn past_the_folders<'p>(&self, path: &'p str) -> (&'p str, &'p str) {
        let (mut folder, mut past) = ("", "");
        for end in (path.match_indices('.').map(|(dot, _)| dot)).chain([path.len()]) {
            (folder, past) = (past, &path[..end]);
            if !self.lie_below(past) {
                break;
            }
        }
        (past, folder)
    }

    /// Whether the library `name` is mounted, and nothing stands at its name: so the text cannot write that.
    pub fn hide(&self, name: &str) -> bool {
        let name = &*crate::atoms::canonical(name);
        let is_own =
            |(child, library): &(String, String)| library == name && first_name(child) == self.of;
        (self.top.of(name).next().is_some() || self.children.iter().any(is_own))
            && self.whole(name).is_none()
    }

    /// Whether nothing is mounted for these texts, at the top or in their own tree.
    pub fn is_empty(&self) -> bool {
        self.top.is_empty() && self.own().next().is_none()
    }

    fn own(&self) -> impl Iterator<Item = &(String, String)> {
        (self.children.iter()).filter(|(child, _)| first_name(child) == self.of)
    }

    /// The libraries that are mounted in these texts' own tree.
    pub fn own_libraries(&self) -> std::collections::BTreeSet<&str> {
        self.own().map(|(_, library)| &**library).collect()
    }

    /// [`Mounts::child`], by the name of its parent and its own.
    pub fn child_of(&self, parent: &str, child: &str) -> Option<&(String, String)> {
        let is = |whole: &str| {
            whole.len() == parent.len() + 1 + child.len()
                && (whole.strip_prefix(parent)).and_then(|it| it.strip_prefix('.')) == Some(child)
        };
        self.children.iter().find(|(it, _)| is(it))
    }

    /// The child of the whole name `child` and the library that it is, if one is mounted there.
    pub fn child(&self, child: &str) -> Option<&(String, String)> {
        self.children.iter().find(|(it, _)| it == child)
    }

    /// Whether one library is mounted at two places of these texts' own tree.
    pub fn a_library_is_several_children(&self) -> bool {
        let mut met = std::collections::BTreeSet::new();
        self.own().any(|(_, library)| !met.insert(library))
    }

    /// The child by which these texts write the library `name`, if it is mounted in their own tree alone: the first that is listed.
    pub fn only_a_child(&self, name: &str) -> Option<&str> {
        let name = crate::atoms::canonical(name);
        let (child, _) = self.own().find(|(_, library)| *library == name)?;
        self.top.of(&name).next().is_none().then_some(child)
    }

    /// The whole names that `path` from the top may come to: by the mounts at the top, and then through each child at which a library is mounted. Whether a line declares the child, and who
    /// may name it, is not asked.
    pub fn readings(&self, path: &str) -> impl Iterator<Item = String> {
        let whole = (self.whole(path)).map_or(path.to_string(), |(whole, _)| whole);
        let further = |whole: &String| {
            (self.children.iter())
                .find_map(|(child, library)| Some(format!("{library}{}", behind(child, whole)?)))
        };
        // (each step leads into a dependency, and those make no cycle)
        std::iter::successors(Some(whole), further).take(self.children.len() + 1)
    }

    /// The names with which the paths at the top begin.
    pub fn first_names(&self) -> std::collections::BTreeSet<&str> {
        self.top.iter().map(|(at, _)| first_name(at)).collect()
    }

    /// What a text means by `path`, which begins at the top: the path from a library's name on. `None`: it begins with a name that is hidden.
    pub fn meant(&self, path: &str) -> Option<String> {
        let by_name = || (!self.hide(first_name(path))).then(|| path.to_string());
        self.whole(path).map(|(whole, _)| whole).or_else(by_name)
    }

    /// Whether one of the paths goes on below `path`.
    pub fn lie_below(&self, path: &str) -> bool {
        if self.top.is_empty() {
            return false;
        }
        let path = &*crate::atoms::canonical(path);
        let below = |at: &str| at.strip_prefix(path).is_some_and(|it| it.starts_with('.'));
        let before = |(at, _): &(String, String)| at.bytes().lt(path.bytes().chain(*b"."));
        (self.top.get(self.top.partition_point(before))).is_some_and(|(at, _)| below(at))
    }
}

/// How an operator associates (`infix`, `infixl`, `infixr`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Assoc {
    Non,
    Left,
    Right,
}

/// An operator's fixity, as a fixity line of the surface language states it: `infixl 6`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Fixity {
    pub assoc: Assoc,
    pub level: u32,
}

/// What the layout knows of an operator that is written in operator form: whether its name begins and ends with a place, and its
/// fixity, if it has one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Operator {
    pub leads: bool,
    pub trails: bool,
    pub fixity: Option<Fixity>,
}

impl Operator {
    pub fn named(name: &str, fixity: Option<Fixity>) -> Operator {
        Operator {
            leads: name.starts_with(crate::atoms::HOLE),
            trails: name.ends_with(crate::atoms::HOLE),
            fixity,
        }
    }

    /// Whether `operand`, itself in operator form, is read back as this operator's operand at `place` with no parentheses around it
    /// (spec §2.4, "The parser"). Between two parts anything is: what stands there is read to the next part, whatever its level. So
    /// is a closed operator anywhere. Any other has to bind tighter than this one; or as tightly, where both are infix, associate
    /// alike, and the operand stands on the side to which they associate.
    pub fn takes_bare(self, place: Place, operand: Operator) -> bool {
        if place == Place::Between || (!operand.leads && !operand.trails) {
            return true;
        }
        let (Some(own), Some(its)) = (self.fixity, operand.fixity) else {
            return false;
        };
        let side = match place {
            Place::First => Assoc::Left,
            _ => Assoc::Right,
        };
        let infix = |o: Operator| o.leads && o.trails;
        its.level > own.level || (its == own && own.assoc == side && infix(self) && infix(operand))
    }
}

/// The whole names of a program make a tree: `lib`, `lib.M`, `lib.M.x`. A start is a text that stands for one node of it at the top level of a
/// module: `x` for the item `lib.M.x` after `use lib.M.{x}`; `M` for the module `lib.M` after `use lib.M`, or `Q` after `use lib.M as Q`;
/// `Q.x` for each row `x` of the table behind `Q`, an item of that module or one that it passes on from another.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Start {
    /// the node's whole name
    pub node: std::sync::Arc<str>,
    /// what is written for it
    pub text: std::sync::Arc<str>,
    /// the node is a module: behind the text, what lies below the node can be written too
    pub module: bool,
}

/// What a name passes for the parameters of its item's `module` line: a step for each `use` line on the way to the item, the nearest first. Lines in a row that give levels alone are one step, and what stands before levels that name no parameter is left out if more steps follow.
///
/// Beside them may stand fewer steps that come to the same ([`Passes::by_way_of`]). Two are equal if their own steps are.
#[derive(Clone, Debug, Default)]
pub struct Passes(Option<std::sync::Arc<[Vec<Step>; 2]>>);

impl PartialEq for Passes {
    fn eq(&self, other: &Passes) -> bool {
        self.steps() == other.steps()
    }
}

impl Eq for Passes {}

/// What a `use` line gives to a module, over the parameters in scope where the line stands.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    /// `None`: it is over a parameter for which nothing was given, and the scope checker refuses the name
    Levels(Vec<Option<antt_terms::level::Level>>),
    /// levels and terms: the number of the row of the definition that lists them
    Terms(u32),
    /// levels and terms that a host's `let` lists: the number of its binder, and of the row of the definition that its value applies. It stands first, and in no table
    Let(u64, u32),
    /// `(a.b ..)`: what the module at hand is given, whose parameters are those of `a.b`. It stands alone ([`Passes::same`])
    Same,
}

impl Passes {
    pub fn new(levels: Vec<Option<antt_terms::level::Level>>) -> Passes {
        Passes::by((!levels.is_empty()).then_some(Step::Levels(levels)))
    }

    /// What `use (a.b ..)` gives. [`Passes::at`] drops it on either side.
    pub fn same() -> Passes {
        Passes::by([Step::Same])
    }

    /// Nothing, to a module that wants terms and to which no line has given any.
    pub fn wanting() -> Passes {
        Passes::by([Step::Levels(Vec::new()), Step::Levels(vec![None])])
    }

    pub fn is_same(&self) -> bool {
        self.steps() == [Step::Same]
    }

    pub fn by(steps: impl IntoIterator<Item = Step>) -> Passes {
        let steps = Vec::from_iter(steps);
        Passes((!steps.is_empty()).then(|| [steps, Vec::new()].into()))
    }

    /// These steps, worked out by `fewer`, which must come to the same and name no parameter that these do not.
    pub fn by_way_of(&self, fewer: &[Step]) -> Passes {
        Passes(
            self.0
                .as_ref()
                .map(|it| [it[0].clone(), fewer.to_vec()].into()),
        )
    }

    pub fn steps(&self) -> &[Step] {
        self.0.as_deref().map_or(&[], |it| &it[0])
    }

    /// The steps by which to work out what is passed.
    pub fn fewest(&self) -> &[Step] {
        match self.0.as_deref() {
            Some([_, fewer]) if !fewer.is_empty() => fewer,
            _ => self.steps(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    /// The levels, if one step of levels is all.
    pub fn levels(&self) -> &[Option<antt_terms::level::Level>] {
        match self.steps() {
            [Step::Levels(levels)] => levels,
            _ => &[],
        }
    }

    /// The rows of the steps that give terms, among the fewer too.
    pub fn rows(&self) -> impl Iterator<Item = u32> {
        let all = self.0.iter().flat_map(|it| it.iter().flatten());
        all.filter_map(|step| match step {
            Step::Terms(row) | Step::Let(_, row) => Some(*row),
            Step::Levels(_) | Step::Same => None,
        })
    }

    /// Whether the first step names no level parameter but the first `levels`.
    pub fn begins_below(&self, levels: u32) -> bool {
        match self.steps().first() {
            Some(Step::Levels(first)) => first.iter().flatten().all(|l| l.params_below(levels)),
            _ => true,
        }
    }

    /// Whether the item itself gets terms.
    pub fn gives_terms(&self) -> bool {
        matches!(self.steps().last(), Some(Step::Terms(_) | Step::Let(..)))
    }

    /// The binder of [`Step::Let`].
    pub fn binder(&self) -> Option<u64> {
        match self.steps() {
            [Step::Let(it, _), ..] => Some(*it),
            _ => None,
        }
    }

    /// Whether no [`Step::Let`] stands but the first step, among the fewer too.
    pub fn has_no_later_let(&self) -> bool {
        let a_let = |it: &Step| matches!(it, Step::Let(..));
        let (all, fewest) = (self.steps(), self.fewest());
        ![all, fewest].iter().any(|it| it.iter().skip(1).any(a_let))
            && (fewest.first()).is_none_or(|it| !a_let(it) || Some(it) == all.first())
    }

    pub fn all_given(&self) -> bool {
        let lacks = |step: &Step| matches!(step, Step::Levels(levels) if levels.contains(&None));
        !self.steps().iter().any(lacks)
    }

    /// These steps, which begin over the parameters of a `module` line that `takes` so many levels and terms, where `given` is passed for those. With nothing given, levels
    /// that are just those parameters, in order, pass nothing, so that they can be written at the item. Terms over parameters that are not given come to one level, `None`.
    pub fn at(&self, takes: (u32, u32), given: &Passes) -> Passes {
        if self.is_same() {
            return given.clone();
        }
        if given.is_same() {
            return self.clone();
        }
        let nothing = Passes::default();
        let given = match *given == Passes::wanting() {
            true => &nothing,
            false => given,
        };
        let all = self.own_steps_at(takes, given);
        let has = |it: &Passes| it.fewest().len() < it.steps().len();
        if has(&all) || !(has(self) || has(given)) {
            return all;
        }
        let fewest = |it: &Passes| Passes::by(it.fewest().to_vec());
        let fewer = fewest(self).own_steps_at(takes, &fewest(given));
        match fewer.all_given() && fewer.steps().len() < all.steps().len() {
            true => all.by_way_of(fewer.steps()),
            false => all,
        }
    }

    fn own_steps_at(&self, takes: (u32, u32), given: &Passes) -> Passes {
        use antt_terms::level::{Level, LevelParam};
        let Some((first, rest)) = self.steps().split_first() else {
            return Passes::default();
        };
        let itself = |(k, l): (u32, &Option<Level>)| *l == Some(Level::param(LevelParam(k), 0));
        let (before, last) = match given.steps() {
            [before @ .., Step::Levels(last)] => (before, &last[..]),
            all => (all, &[][..]),
        };
        let at = |l: &Option<Level>| {
            let (least, over) = l.as_ref()?.summands();
            let least = Level::from_summands(least, &[])?;
            over.iter().try_fold(least, |l, (p, up)| {
                let given = last.get(p.0 as usize)?.as_ref()?;
                Some(l.max(&given.plus(u32::try_from(*up).ok()?)?))
            })
        };
        let closed = |l: &Option<Level>| l.as_ref().is_some_and(|l| l.params_below(0));
        let none = [Step::Levels(Vec::new())];
        let (before, first) = match first {
            Step::Levels(levels) if !rest.is_empty() && levels.iter().all(closed) => {
                return self.clone();
            }
            Step::Levels(levels)
                if given.is_empty()
                    && rest.is_empty()
                    && levels.len() == takes.0 as usize
                    && (0..).zip(levels).all(itself) =>
            {
                return Passes::default();
            }
            Step::Levels(levels) if !given.gives_terms() => {
                (before, Step::Levels(levels.iter().map(at).collect()))
            }
            Step::Terms(_)
                if !given.gives_terms() && (takes.1 > 0 || takes.0 as usize != last.len()) =>
            {
                return Passes::new(vec![None]);
            }
            // (so that no parameter of the module at hand is taken for one of that line's)
            first if given.is_empty() => (&none[..], first.clone()),
            first => (given.steps(), first.clone()),
        };
        Passes::by(before.iter().chain([&first]).chain(rest).cloned())
    }

    /// The levels for a `module` line with `takes` level parameters at which these steps come to `wanted`, if there are any: the largest, and 0 for a parameter that they do not name.
    pub fn given_for(&self, takes: u32, wanted: &Passes) -> Option<Passes> {
        let [on, at_most] = [self, wanted].map(|it| match it.steps() {
            [Step::Levels(first), ..] => &first[..],
            _ => &[],
        });
        let one = |k: u32| {
            let bounds = on.iter().zip(at_most).filter_map(|(on, most)| {
                let n = on.as_ref()?.summands().1.iter().find(|it| it.0.0 == k)?.1;
                let (least, over) = most.as_ref()?.summands();
                let less = |&(p, up): &(_, u64)| Some((p, up.checked_sub(n)?));
                let over = Vec::from_iter(over.iter().filter_map(less));
                Some((least.saturating_sub(n), over))
            });
            let below_both = |(least, over): (u64, Vec<_>), (its, theirs): (u64, Vec<(_, u64)>)| {
                let in_both =
                    |(p, up): (_, u64)| Some((p, up.min(theirs.iter().find(|it| it.0 == p)?.1)));
                let over = over.into_iter().filter_map(in_both).collect();
                (least.min(its), over)
            };
            let (least, over) = bounds.reduce(below_both).unwrap_or_default();
            antt_terms::level::Level::from_summands(least, &over)
        };
        let given = Passes::new((0..takes).map(one).collect());
        (self.at((takes, 0), &given) == *wanted).then_some(given)
    }

    /// As text, for a hash or a file: `2 0+1 1+0;_` is `{2 ⊔ (ℓ₀ + 1) ⊔ ℓ₁, _}`. A row stands by its `name` behind a `=`, [`Step::Same`] is `..`, and a line ends between two steps. A line `>` stands before the fewer steps.
    pub fn text(&self, name: &dyn Fn(u32) -> String) -> String {
        let one = |l: &Option<antt_terms::level::Level>| match l.as_ref().map(|l| l.summands()) {
            Some((least, over)) => (over.iter()).fold(least.to_string(), |text, (p, up)| {
                format!("{text} {}+{up}", p.0)
            }),
            None => "_".to_string(),
        };
        let step = |step: &Step| match step {
            Step::Levels(levels) => Vec::from_iter(levels.iter().map(one)).join(";"),
            Step::Terms(row) => format!("={}", name(*row)),
            Step::Let(_, row) => format!("let {}", name(*row)),
            Step::Same => "..".to_string(),
        };
        let fewer = (self.0.iter().flat_map(|it| &it[1])).map(step);
        let mut fewer = fewer.peekable();
        let mark = fewer.peek().map(|_| ">".to_string());
        Vec::from_iter(self.steps().iter().map(step).chain(mark).chain(fewer)).join("\n")
    }

    /// [`Passes::text`], read back.
    pub fn of_text(text: &str, row: &dyn Fn(&str) -> Option<u32>) -> Option<Passes> {
        use antt_terms::level::{Level, LevelParam};
        let one = |text: &str| {
            if text == "_" {
                return Some(None);
            }
            let mut words = text.split(' ');
            let least = words.next()?.parse().ok()?;
            let summand = |word: &str| {
                let (p, up) = word.split_once('+')?;
                Some((LevelParam(p.parse().ok()?), up.parse().ok()?))
            };
            let over: Option<Vec<_>> = words.map(summand).collect();
            Level::from_summands(least, &over?).map(Some)
        };
        let step = |text: &str| match text.strip_prefix('=') {
            Some(name) => row(name).map(Step::Terms),
            None if text.is_empty() => Some(Step::Levels(Vec::new())),
            None if text == ".." => Some(Step::Same),
            None => (text.split(';').map(one).collect::<Option<_>>()).map(Step::Levels),
        };
        let (own, fewer) = text.split_once("\n>\n").unwrap_or((text, ""));
        let steps = |text: &str| text.lines().map(step).collect::<Option<Vec<_>>>();
        Some(Passes::by(steps(own)?).by_way_of(&steps(fewer)?))
    }
}

/// What a row of a module's table gives to what it denotes.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Gives {
    /// how many level parameters the module's `module` line has
    pub takes: u32,
    /// over those; `None`: it gives terms
    pub levels: Option<Passes>,
}

impl Gives {
    pub fn of(takes: u32, passes: &Passes) -> Gives {
        use antt_terms::level::{Level, LevelParam};
        if passes.is_same() {
            let own = (0..takes).map(|k| Some(Level::param(LevelParam(k), 0)));
            let levels = Some(Passes::new(own.collect()));
            return Gives { takes, levels };
        }
        let levels = passes.is_empty() || (passes.all_given() && !passes.levels().is_empty());
        let levels = levels.then(|| passes.clone());
        Gives { takes, levels }
    }

    /// What a name gives that is taken through `row`, which denotes the module of this row.
    pub fn through(&self, row: &Gives) -> Gives {
        let at = |own: &Passes| match own.levels().iter().flatten().all(|l| l.params_below(0)) {
            true => Some(own.clone()),
            false => Some(own.at((self.takes, 0), row.levels.as_ref()?)),
        };
        let levels = self.levels.as_ref().and_then(at);
        Gives {
            takes: row.takes,
            levels: levels.filter(Passes::all_given),
        }
    }

    /// What `Display` wrote.
    pub fn read(text: &str) -> Option<Gives> {
        let (takes, levels) = text.split_once(':')?;
        let levels = match levels {
            "=" => None,
            _ => Some(Passes::of_text(&levels.replace(',', " "), &|_| None)?),
        };
        let takes = takes.parse().ok()?;
        Some(Gives { takes, levels })
    }
}

/// One word: `1:1,0+1` is `{ℓ₀ + 1}` over one parameter ([`Passes::text`] with commas for spaces), and `1:=` gives terms.
impl std::fmt::Display for Gives {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let text = |it: &Passes| it.text(&|_| String::new()).replace(' ', ",");
        let levels = self.levels.as_ref().map_or("=".to_string(), text);
        write!(f, "{}:{levels}", self.takes)
    }
}

/// A path to an item through rows that give arguments: `use (module {σ}).{rest}` brings it at what `gives` comes to.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Applying {
    pub module: String,
    pub rest: String,
    pub gives: Gives,
}

impl Applying {
    pub fn path(&self) -> String {
        format!("{}.{}", self.module, self.rest)
    }

    /// The levels for the module, none if the path needs none, at which the item gets the first of `levels`; and how many it gets.
    pub fn given_for(&self, levels: &[antt_terms::level::Level]) -> Option<(Passes, usize)> {
        let gives = self.gives.levels.as_ref()?;
        let passed = gives.levels().len();
        let wanted = Passes::new(levels.get(..passed)?.iter().cloned().map(Some).collect());
        let closed = gives.levels().iter().flatten().all(|l| l.params_below(0));
        let takes = if closed { 0 } else { self.gives.takes };
        Some((gives.given_for(takes, &wanted)?, passed))
    }
}

/// Fails on steps that give terms.
impl crate::wire::Wire for Passes {
    fn put(&self, to: &mut crate::wire::Out) -> Option<()> {
        self.rows().next().is_none().then_some(())?;
        self.text(&|_| String::new()).put(to)
    }

    fn take(from: &mut crate::wire::In<'_>) -> Option<Passes> {
        Passes::of_text(&String::take(from)?, &|_| None)
    }
}

/// The starts that a module's header gives ([`Start`]): the one structure from which a printer reads off how an item is written at a place.
/// Nothing is stored for a place. A nearer name that is spelled like a start's first name hides the start there, and the
/// next one counts ([`Home::written_where`]).
#[derive(Clone, Default, Debug)]
pub struct Ways {
    /// by node, and the starts of one node the best first
    starts: std::sync::Arc<[Start]>,
    /// one of them is a module's
    leads_down: bool,
    /// texts that a module's start would give for an item of the module and that mean something else, sorted ([`Ways::but_not`])
    covered: std::sync::Arc<[std::sync::Arc<str>]>,
    /// in a host's term, the names that mean something else, sorted ([`Ways::but_no_own_item_by`])
    taken: Option<std::sync::Arc<[std::sync::Arc<str>]>>,
    /// starts that stand for an item at certain levels alone, in the order of `starts` ([`Ways::and_at_levels`])
    applied: std::sync::Arc<[(Start, Passes)]>,
    firsts: Firsts,
    /// more starts, each made when its item is asked about ([`Ways::and_behind`])
    behind: Option<std::sync::Arc<Unlisted>>,
    /// of a text that has named blocks
    blocks: Option<Blocks>,
}

/// What the named blocks of a text declare, and where among them a term is shown.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Blocks {
    /// Each name behind its blocks, `X.f`, each block as `X.Y.`, and what a line brings as `X.f `, with whether it is `pub` and whether it is a constructor's; sorted. Of the names outside every block, those that constructors may share.
    names: std::sync::Arc<[(String, bool, bool)]>,
    /// the nearest block around the place, `X.Y.`
    around: std::sync::Arc<str>,
}

/// The beginnings of `name` that end in a dot, from the empty one on.
pub fn paths_in(name: &str) -> impl DoubleEndedIterator<Item = &str> + Clone {
    std::iter::once("").chain(name.match_indices('.').map(|it| &name[..=it.0]))
}

impl Blocks {
    fn named(&self, parts: [&str; 3]) -> &[(String, bool, bool)] {
        let name = parts.concat();
        let rest = &self.names[self.names.partition_point(|it| it.0 < name)..];
        &rest[..rest.partition_point(|it| it.0 == name)]
    }

    fn has(&self, path: &str, name: &str) -> bool {
        (["", "."].iter()).any(|dot| !self.named([path, name, dot]).is_empty())
    }

    fn takes(&self, path: &str, name: &str) -> bool {
        self.has(path, name) || !self.named([path, name, " "]).is_empty()
    }

    /// The blocks around the declaration of the own item `short`, from the text on. (A type may be spelled like a block: its members are not the block's.)
    fn down_to<'s>(&self, short: &'s str) -> Vec<&'s str> {
        let declares = |it: &&str| it.is_empty() || self.has(it, first_name(&short[it.len()..]));
        paths_in(short).take_while(declares).collect()
    }

    /// The ends of `short`, an own item's name, by which it can be written at the place, the shortest first. `None`: a block keeps it.
    fn own<'s>(&self, short: &'s str) -> Option<Vec<&'s str>> {
        let down = self.down_to(short);
        let (shared, below) = down.split_at(down.partition_point(|it| self.around.starts_with(it)));
        let behind = |path: &str| first_name(&short[path.len()..]);
        let dot = |it: &&str| if Some(it) == down.last() { "" } else { "." };
        let shows = |it: &&str| self.named([it, behind(it), dot(it)]).iter().any(|it| it.1);
        below.iter().all(shows).then_some(())?;
        let hides = |near: &str, it: &str| near.len() > it.len() && self.takes(near, behind(it));
        let free = |it: &&&str| !paths_in(&self.around).any(|near| hides(near, it));
        Some(
            shared
                .iter()
                .rev()
                .filter(free)
                .map(|it| &short[it.len()..])
                .collect(),
        )
    }
}

/// The items of a module, where they are too many to list. Each has a place.
pub trait Many: Send + Sync + std::panic::RefUnwindSafe + std::fmt::Debug {
    /// No place is past this.
    fn places(&self) -> usize;
    fn place(&self, name: &str) -> Option<usize>;
    /// `None`: the place is empty.
    fn name(&self, place: usize) -> Option<&str>;
    /// The caller's id for the item at the place.
    fn number(&self, place: usize) -> u32;
    /// Whether the name at the place stands for its item at these levels alone ([`Ways::and_at_levels`]).
    fn takes(&self, place: usize, passes: &Passes) -> bool;
}

/// The starts `text.x` for the items `x` of `module`, which pass `passes`.
#[derive(Clone, Debug)]
pub struct Behind {
    pub text: std::sync::Arc<str>,
    pub module: std::sync::Arc<str>,
    pub passes: Passes,
    pub items: std::sync::Arc<dyn Many>,
}

impl Behind {
    /// Each text, with the number of its item.
    pub fn listed(&self) -> impl Iterator<Item = (String, u32)> {
        let (text, items) = (&self.text, &self.items);
        (0..items.places())
            .filter_map(move |k| Some((format!("{text}.{}", items.name(k)?), items.number(k))))
    }

    /// Those of [`Behind::listed`] whose text is one of `texts`, each once.
    pub fn listed_among<'t>(&self, texts: impl Iterator<Item = &'t str>) -> Vec<(String, u32)> {
        let place = |text: &str| {
            let name = text.strip_prefix(&*self.text)?.strip_prefix('.')?;
            self.items.place(name)
        };
        let found =
            texts.filter_map(|text| Some((text.to_string(), self.items.number(place(text)?))));
        let mut found = Vec::from_iter(found);
        found.sort();
        found.dedup();
        found
    }

    pub fn has(&self, number: u32) -> bool {
        let is = |k| self.items.number(k) == number && self.items.name(k).is_some();
        (0..self.items.places()).any(is)
    }
}

impl PartialEq for Behind {
    fn eq(&self, other: &Behind) -> bool {
        (&self.text, &self.module, &self.passes) == (&other.text, &other.module, &other.passes)
            && (std::sync::Arc::ptr_eq(&self.items, &other.items)
                || self.listed().eq(other.listed()))
    }
}

type AtANode = (Vec<Start>, Vec<(Start, Passes)>);
type Listed = (std::sync::Arc<[Start]>, std::sync::Arc<[(Start, Passes)]>);
type Cells<T> = std::sync::OnceLock<Box<[T]>>;

#[derive(Debug)]
struct Unlisted {
    /// by module, each with whether a name that passes levels is a way
    all: Vec<(Behind, bool)>,
    /// by the first of them that has the item, and by its place there, 64 at a time
    met: Vec<Cells<Cells<std::sync::OnceLock<Box<AtANode>>>>>,
    /// [`Ways::listed`]
    listed: std::sync::OnceLock<Listed>,
    some_pass_levels: bool,
}

impl Unlisted {
    fn of(all: Vec<(Behind, bool)>) -> Option<std::sync::Arc<Unlisted>> {
        let (met, listed) = (
            all.iter().map(|_| Cells::new()).collect(),
            Default::default(),
        );
        let some_pass_levels = all.iter().any(|it| it.1 && !it.0.passes.is_empty());
        let it = Unlisted {
            all,
            met,
            listed,
            some_pass_levels,
        };
        (!it.all.is_empty()).then(|| it.into())
    }

    /// Adds the starts for the item at `place` of the `k`th.
    fn add(&self, (k, place): (usize, usize), (starts, applied): &mut AtANode) {
        let (it, may_pass) = &self.all[k];
        let Some(name) = it.items.name(place) else {
            return;
        };
        let start = Start {
            node: format!("{}.{name}", it.module).into(),
            text: format!("{}.{name}", it.text).into(),
            module: false,
        };
        match !it.passes.is_empty() && it.items.takes(place, &it.passes) {
            true => applied.extend(may_pass.then(|| (start, it.passes.clone()))),
            false => starts.push(start),
        }
    }
}

impl PartialEq for Ways {
    fn eq(&self, other: &Ways) -> bool {
        let address = |it: &Ways| it.behind.as_ref().map(std::sync::Arc::as_ptr);
        let alike = match address(self) == address(other) {
            true => (&self.starts, &self.applied) == (&other.starts, &other.applied),
            false => self.listed() == other.listed(),
        };
        alike
            && (&self.covered, &self.taken) == (&other.covered, &other.taken)
            && self.blocks == other.blocks
    }
}

impl Eq for Ways {}

/// Writes `starts` and `taken` alone, so it serves the ways of [`Term::as_it_is_carried`] only. The lists are not shared by address: they are freed
/// while the rest is written, and the address may be another's then.
impl crate::wire::Wire for Ways {
    fn put(&self, to: &mut crate::wire::Out) -> Option<()> {
        self.starts.to_vec().put(to)?;
        self.taken.as_deref().map(<[_]>::to_vec).put(to)
    }

    fn take(from: &mut crate::wire::In<'_>) -> Option<Ways> {
        use crate::wire::Wire;
        let (all, taken): (_, Option<Vec<_>>) = (Ways::new(Wire::take(from)?), Wire::take(from)?);
        let taken = taken.map(Into::into);
        Some(Ways { taken, ..all })
    }
}

/// One text of [`Ways`] for each first name, sorted by that name. It is made when it is first asked for.
#[derive(Clone, Default, Debug)]
struct Firsts(std::sync::Arc<std::sync::OnceLock<Box<[std::sync::Arc<str>]>>>);

impl Ways {
    /// The starts in any order; one that is given twice counts once.
    pub fn new(mut starts: Vec<Start>) -> Ways {
        starts.sort_by(|a, b| (&a.node, Ways::rank(&a.text)).cmp(&(&b.node, Ways::rank(&b.text))));
        starts.dedup();
        Ways {
            leads_down: starts.iter().any(|start| start.module),
            starts: starts.into(),
            covered: Default::default(),
            taken: Default::default(),
            applied: Default::default(),
            firsts: Default::default(),
            behind: None,
            blocks: None,
        }
    }

    /// From now on the text has named blocks, which have `names` too ([`Blocks`]).
    pub fn among_blocks(&mut self, mut names: Vec<(String, bool, bool)>) {
        names.extend(self.blocks.iter().flat_map(|it| &*it.names).cloned());
        names.sort();
        let (names, around) = (names.into(), "".into());
        self.blocks = Some(Blocks { names, around });
    }

    pub fn has_blocks(&self) -> bool {
        self.blocks.is_some()
    }

    /// The names of the blocks that stand in no other named block, sorted.
    pub fn outermost_blocks(&self) -> impl Iterator<Item = &str> {
        let all = self.blocks.iter().flat_map(|it| &*it.names);
        (all.filter_map(|it| it.0.strip_suffix('.'))).filter(|it| !it.contains('.'))
    }

    pub fn is_an_outermost_block(&self, name: &str) -> bool {
        (self.blocks.iter()).any(|it| !it.named(["", name, "."]).is_empty())
    }

    /// From now on the place lies in the named block `path`, `X.Y.`.
    pub fn stand_in(&mut self, path: &str) {
        (self.blocks.iter_mut()).for_each(|it| it.around = path.into());
    }

    /// The paths of the named blocks around the place, the nearest first, and then the empty one.
    pub fn paths_around(&self) -> impl Iterator<Item = &str> + Clone {
        paths_in(self.blocks.as_ref().map_or("", |it| &it.around)).rev()
    }

    /// Whether a named block around the place declares or brings `word`.
    pub fn a_block_takes(&self, word: &str) -> bool {
        let mut named = self.paths_around().filter(|it| !it.is_empty());
        named.any(|path| self.blocks.iter().any(|it| it.takes(path, word)))
    }

    /// Whether `word` is the name of a named block at the place; unless `alone`, also whether a named block around the place has a name so spelled.
    pub fn a_block_has(&self, word: &str, alone: bool) -> bool {
        let has = |it: &Blocks, path: &str| match alone || path.is_empty() {
            true => !it.named([path, word, "."]).is_empty(),
            false => it.has(path, word),
        };
        (self.blocks.iter()).any(|it| self.paths_around().any(|path| has(it, path)))
    }

    /// These ways, with `all` for those that are not listed.
    pub fn and_behind(self, mut all: Vec<Behind>) -> Ways {
        all.sort_by(|a, b| a.module.cmp(&b.module));
        self.but_behind(all.into_iter().map(|it| (it, true)).collect())
    }

    fn but_behind(mut self, all: Vec<(Behind, bool)>) -> Ways {
        (self.behind, self.firsts) = (Unlisted::of(all), Default::default());
        self
    }

    fn all_behind(&self) -> impl Iterator<Item = &(Behind, bool)> {
        self.behind.iter().flat_map(|it| &it.all)
    }

    /// `starts` and `applied` as the fields of those names have them. A start that is there twice counts once.
    fn in_order((starts, mut applied): AtANode) -> Ways {
        applied.sort_by(|a, b| (&a.0.node, &a.0.text).cmp(&(&b.0.node, &b.0.text)));
        applied.dedup();
        Ways::new(starts).and_at_levels(applied)
    }

    /// `starts` and `applied`, with each start made.
    #[allow(clippy::type_complexity)]
    fn listed(&self) -> (&std::sync::Arc<[Start]>, &std::sync::Arc<[(Start, Passes)]>) {
        let Some(behind) = &self.behind else {
            return (&self.starts, &self.applied);
        };
        let (starts, applied) = behind.listed.get_or_init(|| {
            let mut all = (self.starts.to_vec(), self.applied.to_vec());
            for (k, (it, _)) in behind.all.iter().enumerate() {
                (0..it.items.places()).for_each(|place| behind.add((k, place), &mut all));
            }
            let ordered = Ways::in_order(all);
            (ordered.starts, ordered.applied)
        });
        (starts, applied)
    }

    /// All the starts at `node`, if one of them is not listed.
    fn at_a_node_behind(&self, node: &str) -> Option<&AtANode> {
        fn cells<T: Default>(n: usize) -> Box<[T]> {
            std::iter::repeat_with(T::default).take(n).collect()
        }
        let behind = self.behind.as_ref()?;
        let (module, name) = node.rsplit_once('.')?;
        let from = behind.all.partition_point(|it| *it.0.module < *module);
        let places = || {
            let its = (behind.all.iter().enumerate().skip(from))
                .take_while(|(_, it)| *it.0.module == *module);
            its.filter_map(|(k, it)| Some((k, it.0.items.place(name)?)))
        };
        let (k, place) = places().next()?;
        let all = behind.met[k].get_or_init(|| cells(behind.all[k].0.items.places().div_ceil(64)));
        Some(
            all[place / 64].get_or_init(|| cells(64))[place % 64].get_or_init(|| {
                let mut all = (
                    self.listed_to(node).to_vec(),
                    self.listed_at_levels_to(node).to_vec(),
                );
                places().for_each(|it| behind.add(it, &mut all));
                let ordered = Ways::in_order(all);
                Box::new((ordered.starts.to_vec(), ordered.applied.to_vec()))
            }),
        )
    }

    /// These ways with `applied` for the listed names that pass levels to their items, and so write an item only where its first level arguments are those.
    pub fn and_at_levels(mut self, mut applied: Vec<(Start, Passes)>) -> Ways {
        applied.sort_by(|(a, _), (b, _)| {
            (&a.node, Ways::rank(&a.text)).cmp(&(&b.node, Ways::rank(&b.text)))
        });
        self.applied = applied.into();
        let behind = self.all_behind().cloned().collect();
        self.but_behind(behind)
    }

    /// These ways, for a term whose level parameters may be others than the module's own: a name that passes one of those is no way.
    pub fn at_other_parameters(mut self) -> Ways {
        let closed = |it: &Passes| it.levels().iter().flatten().all(|l| l.params_below(0));
        self.applied = (self.applied.iter().filter(|it| closed(&it.1)).cloned()).collect();
        let behind = (self.all_behind()).map(|(it, may)| (it.clone(), *may && closed(&it.passes)));
        let behind = behind.collect();
        self.but_behind(behind)
    }

    /// [`Ways::less`] those whose first name is one of `names`. `None`: there is none such, listed or not. Only the first call goes through the ways to find that out.
    pub fn less_these<'n>(&self, names: impl Iterator<Item = &'n str>) -> Option<Ways> {
        let all = self.firsts.0.get_or_init(|| {
            let all = self
                .starts
                .iter()
                .chain(self.applied.iter().map(|it| &it.0));
            let behind = self.all_behind().map(|it| &it.0.text);
            let mut all = Vec::from_iter(all.map(|start| &start.text).chain(behind).cloned());
            all.sort_unstable_by(|a, b| first_name(a).cmp(first_name(b)));
            all.dedup_by(|a, b| first_name(a) == first_name(b));
            all.into()
        });
        let begins = |name: &&str| (all.binary_search_by(|it| first_name(it).cmp(name))).is_ok();
        let gone = std::collections::BTreeSet::from_iter(names.filter(begins));
        let left = || all.iter().filter(|it| !gone.contains(first_name(it)));
        (!gone.is_empty()).then(|| Ways {
            firsts: Firsts(std::sync::Arc::new(Box::from_iter(left().cloned()).into())),
            ..self.less(&|first| gone.contains(first))
        })
    }

    /// Whether some start may pass levels ([`Self::and_at_levels`]).
    pub(crate) fn some_pass_levels(&self) -> bool {
        !self.applied.is_empty() || self.behind.iter().any(|it| it.some_pass_levels)
    }

    /// The starts that pass levels to the item `node`, the best first.
    pub fn at_levels_to<'s>(
        &'s self,
        node: &str,
    ) -> impl Iterator<Item = &'s (Start, Passes)> + Clone + use<'s> {
        let all = self.at_a_node_behind(node);
        let all = all.map_or_else(|| self.listed_at_levels_to(node), |it| &it.1);
        all.iter().filter(|it| self.holds_here(&it.0))
    }

    /// Whether no named block around the place has taken the start's first name.
    fn holds_here(&self, start: &Start) -> bool {
        !self.a_block_takes(first_name(&start.text))
    }

    fn listed_at_levels_to(&self, node: &str) -> &[(Start, Passes)] {
        let from = self.applied.partition_point(|it| *it.0.node < *node);
        let upto = from + self.applied[from..].partition_point(|it| *it.0.node == *node);
        &self.applied[from..upto]
    }

    /// These ways, of which none is written by one of the texts `covered`. A module's start `List` may be spelled like a type that the header brings too. Behind
    /// it the type's members are read first, so `List.x` is no way to the module's `x` where the type has a member `x`. A text with no dot is a constructor's name that the module shares with its header.
    pub fn but_not(mut self, mut covered: Vec<std::sync::Arc<str>>) -> Ways {
        covered.sort();
        self.covered = covered.into();
        self
    }

    /// These ways and `more`.
    pub fn and(self, mut more: Vec<Start>) -> Ways {
        if more.is_empty() {
            return self;
        }
        more.extend(self.starts.iter().cloned());
        let behind = self.all_behind().cloned().collect();
        let all = Ways {
            covered: self.covered,
            taken: self.taken,
            applied: self.applied,
            blocks: self.blocks,
            ..Ways::new(more)
        };
        all.but_behind(behind)
    }

    /// These ways, for a host's term in which the names `taken` mean something else: an own item whose short name begins with one of them is not written by that name.
    pub fn but_no_own_item_by(mut self, mut taken: Vec<std::sync::Arc<str>>) -> Ways {
        taken.sort();
        self.taken = Some(taken.into());
        self
    }

    /// Whether how an own item is written can hang on these ways. It holds in every host's term.
    pub fn bear_on_own_items(&self) -> bool {
        self.taken.is_some()
    }

    /// Whether one of the starts is a module's, so that it matters where an item's module ends in its whole name ([`Home::ways_to`]).
    pub fn leads_down(&self) -> bool {
        self.leads_down
    }

    /// Of two texts for one thing the better is the one of fewer names, then of fewer characters, then the first in the order of the texts.
    pub fn rank(text: &str) -> (usize, usize, &str) {
        (text.split('.').count(), text.chars().count(), text)
    }

    /// The starts at the node `node`, the best first.
    pub fn to<'s>(&'s self, node: &str) -> impl Iterator<Item = &'s Start> + use<'s> {
        let all = self.at_a_node_behind(node);
        let all = all.map_or_else(|| self.listed_to(node), |it| &it.0);
        all.iter().filter(|it| self.holds_here(it))
    }

    fn listed_to(&self, node: &str) -> &[Start] {
        let from = self.starts.partition_point(|start| *start.node < *node);
        let upto = from + self.starts[from..].partition_point(|start| *start.node == *node);
        &self.starts[from..upto]
    }

    /// By node, all but those of [`Ways::and_behind`], each of which has a dot.
    pub fn starts(&self) -> impl Iterator<Item = &Start> {
        self.starts.iter().filter(|it| self.holds_here(it))
    }

    /// The starts for whose first name `hidden` answers no: the ways that are left where the other first names are bound anew.
    pub fn less(&self, hidden: &dyn Fn(&str) -> bool) -> Ways {
        let live = |start: &&Start| !hidden(first_name(&start.text));
        // (what is left is in order)
        let starts: std::sync::Arc<[Start]> = self.starts.iter().filter(live).cloned().collect();
        let behind = (self.all_behind()).filter(|it| !hidden(first_name(&it.0.text)));
        Ways {
            behind: Unlisted::of(behind.cloned().collect()),
            leads_down: starts.iter().any(|start| start.module),
            starts,
            covered: self.covered.clone(),
            taken: self.taken.clone(),
            applied: (self.applied.iter().filter(|it| live(&&it.0)).cloned()).collect(),
            firsts: Default::default(),
            blocks: self.blocks.clone(),
        }
    }
}

/// The first name of a dotted text, through which the text is read.
pub fn first_name(text: &str) -> &str {
    text.split_once('.').map_or(text, |(first, _)| first)
}

/// Whether `rest`, what stands behind a dot of a kernel name, begins with a segment that antt made, as `f.@where.g` and `f.@1` go on from `f`: then what stands before that dot is
/// not the item's module. (A symbol does stand behind its module's name.)
fn goes_on_as_a_helper(rest: &str) -> bool {
    use crate::names::{Made, made_first};
    !matches!(made_first(rest), None | Some(Made::Symbol(_)))
}

/// The beginnings of the kernel name `whole` that may be the name of the item's module, the longest first: the first that is a module's name is it. A definition may be spelled like a child
/// of its module, and its helpers are not the child's.
pub fn may_be_its_module(whole: &str) -> impl Iterator<Item = &str> {
    (whole.rmatch_indices('.'))
        .filter(|(dot, _)| !goes_on_as_a_helper(&whole[dot + 1..]))
        .map(|(dot, _)| &whole[..dot])
}

/// How a use of an item is written ([`Ref::written`]). It is settled where the term is copied, since it hangs on the names in view there.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Spelling {
    /// by [`Ref::name`], with `@k` behind it where `k` nearer names of that spelling hide it ([`Ref::past`]): the term was copied for no
    /// module, or no shorter text stands for the item in the module
    ByName,
    /// by its whole name from this byte on: an own item of the module, by its own name
    From(u32),
    /// by this text, which stands for the item itself ([`Start::text`])
    As(std::sync::Arc<str>),
    /// by this text, which stands for a node above the item, a dot, and the item's whole name from this byte on: `Q` and `S.x`
    Behind(std::sync::Arc<str>, u32),
    /// by its whole name, with no mark: shorter texts stand for it in the module, and none can be written at the place. A nearer name
    /// hides each, or the place lies inside the blocks that the item was declared under, where its own name means something else
    Whole,
    /// by this text: the whole path of a module that passes the item on, a dot, and the item's name there, `face.S.x` for `home.A.x`; or a path that goes on from
    /// such a module through rows that denote modules, `face.S.A.x`. No shorter text can be written at the place, and no path leads from there to the item's own module
    /// ([`crate::copy::Copier::knowing_what_lies_out_of_reach`]). It is read through its first name, a library's, as a whole name is
    Through(std::sync::Arc<str>),
    /// by the last name of this path, which a `use` line would bring, with the fixity that it would have ([`crate::copy::Copier::supposing_use_lines`])
    Used(std::sync::Arc<str>, Option<Fixity>),
    /// in a mark, `‹out of reach home.A.x›`: no path leads to the item's module, and no module that the file reaches and could name passes the item or that module on, but by
    /// these paths, which give arguments
    OutOfReach(std::sync::Arc<[Applying]>),
}

impl Home {
    /// An item's name as it is written inside the module: one of the module's own items loses the prefix. A name
    /// under one of the prefixes in `beneath` is another module's, and stays whole. So does a helper of a definition that is spelled like this module.
    pub fn short<'s>(&self, name: &'s str) -> &'s str {
        let under = |b: &std::sync::Arc<str>| {
            (name.strip_prefix(&**b)).is_some_and(|rest| !goes_on_as_a_helper(rest))
        };
        match name.strip_prefix(&*self.prefix) {
            Some(short) if !goes_on_as_a_helper(short) && !self.beneath.iter().any(under) => short,
            _ => name,
        }
    }

    /// [`Home::short`] of an own item, if that is a way to write it: not where a host's term has another name for it, or means something else by this one.
    /// Before it, what is left without the named blocks around the place; and none that a nearer block hides.
    fn bare<'s>(&self, name: &'s str) -> impl Iterator<Item = &'s str> + use<'s> {
        let short = self.short(name);
        let all = self.ways.taken.as_deref().unwrap_or_default();
        let taken = |first: &str| all.binary_search_by(|it| (**it).cmp(first)).is_ok();
        let own = short.len() < name.len()
            && !taken(first_name(short))
            && self.ways.to(name).all(|start| start.module);
        let (one, many) = match self.ways.blocks.as_ref().filter(|_| own) {
            Some(blocks) => (None, self.in_blocks(blocks, short).unwrap_or_default()),
            None => (own.then_some(short), Vec::new()),
        };
        one.into_iter().chain(many)
    }

    /// Whether `name` is an own item whose short name must not be written here.
    pub(crate) fn is_own_and_not_bare(&self, name: &str) -> bool {
        self.short(name).len() < name.len() && self.bare(name).next().is_none()
    }

    /// [`Home::short`], less the named blocks around an own item's declaration.
    pub fn in_its_block<'s>(&self, name: &'s str) -> &'s str {
        let short = self.short(name);
        let own = (self.ways.blocks.as_ref()).filter(|_| short.len() < name.len());
        &short[own.map_or(0, |it| it.down_to(short).last().map_or(0, |it| it.len()))..]
    }

    /// Whether `name` is an own item that a named block keeps from the place: it, or a block on the way to it, is not `pub`, or a member covers it.
    pub fn a_block_keeps(&self, name: &str) -> bool {
        let (blocks, short) = (self.ways.blocks.as_ref(), self.short(name));
        blocks.is_some_and(|it| short.len() < name.len() && self.in_blocks(it, short).is_none())
    }

    /// [`Blocks::own`], less what a member covers of a type that is spelled like a block.
    fn in_blocks<'s>(&self, blocks: &Blocks, short: &'s str) -> Option<Vec<&'s str>> {
        let free = |it: &str| (self.ways.covered.binary_search_by(|c| (**c).cmp(it))).is_err();
        let mut all = blocks.own(short)?;
        let had = all.len();
        all.retain(|it| !it.contains('.') || free(it));
        (had == all.len() || !all.is_empty()).then_some(all)
    }

    /// Every way to write the item `name` in the module otherwise than whole, the best first. `own`: the byte at which the name that the item was
    /// declared under begins in `name`, so that what stands before it is its module's name; `None` for an item that was declared under no
    /// name, which antt made.
    ///
    /// The walk goes from the item's node up the tree of whole names. At the item's node stand the starts that the header gives for the item
    /// itself. At its module's node, and at each module's above that, stand the starts for those modules, and behind such a start's text
    /// comes what is left of the whole name: `x` at `lib.M.S.x`, `S.x` at `lib.M.S`, `Q.S.x` at `lib.M` after `use lib.M as Q`. An own item of
    /// the module has its own name, unless a host's term has another name for it or means something else by that one.
    pub fn ways_to(&self, name: &str, own: Option<u32>) -> Vec<Spelling> {
        let bare = (self.bare(name)).map(|it| Spelling::From((name.len() - it.len()) as u32));
        if self.ways.starts.is_empty() && self.ways.behind.is_none() {
            return bare.collect();
        }
        let at_it = (self.ways.to(name).filter(|start| !start.module))
            .map(|start| Spelling::As(start.text.clone()));
        // (Not through the module's own name, for an own item or an item of a module beneath: a path is read as the module's own only from the roots.)
        let beneath = match name.starts_with(&*self.prefix) {
            true => self.prefix.len(),
            false => 0,
        };
        let above = (name.rmatch_indices('.'))
            .filter(|(dot, _)| *dot >= beneath && own.is_some_and(|own| *dot < own as usize))
            .flat_map(|(dot, _)| {
                (self.ways.to(&name[..dot]).filter(|start| start.module))
                    .map(move |start| Spelling::Behind(start.text.clone(), dot as u32 + 1))
            })
            .filter(|way| {
                let text = way.text(name);
                (self.ways.covered.binary_search_by(|c| (**c).cmp(&*text))).is_err()
            });
        let mut ways: Vec<Spelling> = at_it.chain(bare).chain(above).collect();
        ways.sort_by(|a, b| {
            let (a, b) = (a.text(name), b.text(name));
            Ways::rank(&a).cmp(&Ways::rank(&b))
        });
        // (a row of a qualifier's own module has a start of its own too, of the same text)
        ways.dedup_by(|a, b| a.text(name) == b.text(name));
        ways
    }

    /// [`Home::short`], and an item that the header brings is written in the best way that the header gives for the item itself: by the name that a line
    /// brings it under, or behind its module's qualifier. It is how the item is written at the module's top level, except for an item of a module below a
    /// qualifier's, which only [`Home::ways_to`] knows a way for.
    /// What it gives is `name` itself only if the name is written whole.
    pub fn written<'s>(&'s self, name: &'s str) -> &'s str {
        self.texts(name).next().unwrap_or(name)
    }

    /// The ways to write `name` in this module other than its whole name, the best first: the header's ways for the item itself, then an own item's
    /// name without the module's prefix, where that is a way. Empty if only the whole name will do. It is for whoever asks with a name alone, has a test of their own
    /// for what hides a text at a place, and wants the first text that passes it. ([`Home::written_where`] has the copier's test, and knows the
    /// ways that go down from a module's start too.)
    pub fn texts<'s>(&'s self, name: &'s str) -> impl Iterator<Item = &'s str> {
        let own = self.bare(name);
        let for_it = self.ways.to(name).filter(|start| !start.module);
        for_it.map(|start| &*start.text).chain(own)
    }

    /// The names that pass something to the data type `name`. They pass nothing to a constructor, so any of them can stand before one, `T.c`.
    pub fn texts_before_a_constructor<'s>(
        &'s self,
        name: &str,
    ) -> impl Iterator<Item = &'s str> + use<'s> {
        self.ways.at_levels_to(name).map(|it| &*it.0.text)
    }

    /// How the item `name` is written at a place where `hidden` says of a spelling how many nearer names have it: in the best way that
    /// nothing hides ([`Home::ways_to`], which says what `own` is). A way is hidden by what is spelled like it, or like its first name. With
    /// it: 0 if a way is free or there is none, else how many names hide the best.
    pub fn written_where(
        &self,
        name: &str,
        own: Option<u32>,
        hidden: &dyn Fn(&str) -> usize,
    ) -> (Spelling, usize) {
        Self::first_free(&self.ways_to(name, own), name, hidden)
    }

    /// [`Home::written_where`], given [`Home::ways_to`].
    pub(crate) fn first_free(
        ways: &[Spelling],
        name: &str,
        hidden: &dyn Fn(&str) -> usize,
    ) -> (Spelling, usize) {
        let hiding = |text: &str| match first_name(text) {
            first if first.len() < text.len() => hidden(text) + hidden(first),
            _ => hidden(text),
        };
        let mut past = None;
        for way in ways {
            let hiders = hiding(&way.text(name));
            if hiders == 0 {
                return (way.clone(), 0);
            }
            past.get_or_insert(hiders);
        }
        match past {
            Some(past) => (Spelling::Whole, past),
            None => (Spelling::ByName, 0),
        }
    }

    /// Whether the last part of the whole name `name` is a name that the module's constructors share with constructors of its header ([`Ways::but_not`]),
    /// or those of a named block around the place with what has that name further out.
    pub fn shares_with_the_header(&self, name: &str) -> bool {
        let last = name.rsplit('.').next().unwrap_or(name);
        let in_a_block = |it: &Blocks| {
            let all = paths_in(&it.around).filter(|path| it.has(path, last));
            let constructor = |path| it.named([path, last, ""]).iter().any(|it| it.2);
            all.skip(1).any(constructor)
        };
        (self.ways.covered.binary_search_by(|c| (**c).cmp(last))).is_ok()
            || self.ways.blocks.as_ref().is_some_and(in_a_block)
    }

    /// Whether the item of that whole name is one of [`Home::operators`].
    pub fn in_operator_form(&self, name: &str) -> bool {
        self.operators.binary_search_by(|o| (**o).cmp(name)).is_ok()
    }

    /// Whether `word`, written bare below the header, is read as the beginning of a use of imported syntax.
    pub fn opens_syntax(&self, word: &str) -> bool {
        self.openers.iter().any(|it| word.starts_with(it))
    }

    /// Escapes the first atom of the name that `out` holds from the byte `from` on, if [`Home::opens_syntax`] says yes of it: `«⟦x»` is read as a name.
    fn escape_an_opener(&self, out: &mut String, from: usize) {
        if self.opens_syntax(&out[from..]) {
            let atom = out[from..].find(['.', crate::atoms::HOLE]);
            let to = atom.map_or(out.len(), |len| from + len);
            out.insert(to, crate::atoms::ESCAPE_CLOSE);
            out.insert(from, crate::atoms::ESCAPE_OPEN);
        }
    }

    /// The fixity of the item of that whole name, if it is one of [`Home::fixities`].
    pub fn fixity(&self, name: &str) -> Option<Fixity> {
        let at = self.fixities.binary_search_by(|(o, _)| (**o).cmp(name));
        Some(self.fixities[at.ok()?].1)
    }
}

pub mod trial;

/// A node of a [`Term`]. Of two, the one made later is the greater.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct NodeId(pub(crate) u32);

/// A core term copied out of the arena. It holds no handle into a session.
#[derive(Clone, PartialEq, Eq)]
pub struct Term {
    nodes: Vec<Node>,
    root: NodeId,
    /// the most bytes a display of this term should hold (`Copier::with_output_cap`)
    cap: Option<usize>,
    home: Home,
    /// The nodes of which [`Syntax::Surface`] leaves something out, in order. A head: its level arguments, which the rest of the text
    /// determines. A [`Node::PathCon`]: its
    /// level arguments, and a [`Node::App`] of it to a parameter of its data type: that argument. The type that is expected
    /// of the constructor gives those. The outermost [`Node::ExtLam`] of a run, and the one at which the body of an
    /// `elim`'s case begins within a run: that its binders are dimensions of an extension type, which the expected
    /// type gives too. A [`Node::Con`] of a shared
    /// spelling: its data type, likewise. A [`Node::SubTy`]: its cofibration, which the faces of its system
    /// say again, cut down to it where they are wider. A [`Node::App`] to a face's proof: that proof. A [`Node::App`] to a [`Node::Implicit`] that no text at the
    /// place can write: that argument. A [`Node::LamP`]: its face, which the expected type
    /// gives; without the mark it is written as a system of one row. A [`Node::InS`] and a [`Node::OutS`]: all but what stands under it. A [`Node::Proj`]: its label, that of a record's parent, which antt puts back
    /// when it reads the label after it (`Copier::knowing_the_parents`). A [`Node::HCom`]: its type, which the expected type gives.
    /// A [`Node::TCoe`]: its indices, which are those of its term's type, and the term's text fixes
    /// that. A [`Node::Box`] and a [`Node::Cap`]: the parts of the composite type, which the expected type gives, or the
    /// type of what the cap is taken of. A [`Node::Let`] of a variable, directly under a [`Node::Lam`]: all but its type `A` and its body `u`. It is
    /// `let _ : A = x in u` with `x` the λ's variable, which antt's elaborator makes of `λ (x : A). u` in a definition's body, and it is written so again.
    /// Any other [`Node::Let`]: all but its body ([`without_the_lets_that_show_no_variable`]). A [`Node::Rec`]: the fields that it keeps from the
    /// value that it is [`built_from`], as in `record r { f = e }`.
    quiet: Vec<NodeId>,
    /// Of the [`Node::Con`]s of a shared spelling, in order: those that are written by the short name of the reader's own module where that word is a part of the name of an
    /// operator in scope, each with that name. Each is in `quiet` too, and while it is, [`Syntax::Surface`] writes the name in parentheses, `(x)`.
    own_names: Vec<(NodeId, Ref)>,
    /// The applications of an eliminator up to its scrutinee that [`Syntax::Surface`] writes as one writes an `elim` with its motive, in the order
    /// of their nodes.
    elims: Vec<(NodeId, std::sync::Arc<ElimShape>)>,
    /// The applications of operators that [`Syntax::Surface`] writes in operator form, `a + b`, in order: the outermost
    /// [`Node::App`] of the spine, or the [`Node::Con`]. Each with what decides the parentheses around it.
    infix: Vec<(NodeId, Operator)>,
    /// The [`Node::Proj`]s that [`Syntax::Surface`] writes by a name that an `open` line gave the field, each with that name, in
    /// order. Among them, in the same order, each [`Node::Var`] and [`Node::Sibling`] that is an operator of the blocks around the
    /// place, with its own name: only an application in operator form asks for those.
    opened: Vec<(NodeId, std::sync::Arc<str>)>,
    /// Each `vin` and `vproj`, and each `tcoe` that holds its term's type, in order, with a name that no variable in view and no level parameter has.
    /// The kernel's form of a `vin` or a `vproj` carries the V type's parts, and that of a `tcoe` its term's indices, for which the surface's form has no
    /// place. Where the node is not in `quiet`, [`Syntax::Surface`] writes them in the type of a `let` of that name.
    /// Likewise each `box` and `cap`, with the parts of its composite type, and each `hcom`, with its type. (An `hcom` is not in `quiet` where antt
    /// synthesizes a type, as for an `elim`'s scrutinee, nor where a metavariable or a cut stands in its type.)
    lets: Vec<(NodeId, std::sync::Arc<str>)>,
    /// The [`Node::Lam`]s that stand at an implicit position of a declared telescope by which antt reads the text, each with the position's
    /// name, in order (`Copier::term_read_by_a_signature`). [`Syntax::Surface`] writes such a binder in the position's brackets.
    implicit_binders: Vec<(NodeId, ImplicitName)>,
    /// The `cap`s, `V`s, `vin`s, `vproj`s, `∧`s and `∨`s (and the systems whose faces get a `∧`), in order, at which the bare word means something else than the prelude's: [`Syntax::Surface`] writes `Prim.cap` there, or, if so marked, `package.Prim.cap`.
    behind_prim: Vec<(NodeId, bool)>,
    /// The systems, in order, whose faces are wider than the cofibration of the subtype that they belong to, each with that cofibration. [`Syntax::Surface`] cuts each face down to it.
    wider_faces: Vec<(NodeId, NodeId)>,
    /// The fields that are private to another module, in order: the [`Node::Proj`] or [`Node::Rec`], the field's place in it, and the mark that is written for its label.
    marked_fields: Vec<(NodeId, u32, Ref)>,
    /// [`Term::has_a_field_of_no_known_record`]
    untold_field: bool,
    /// [`Term::stands_in_a_face`]'s nodes, in order
    in_faces: Vec<NodeId>,
    /// The variables and definitions under a projection, in order, whose name is read as the value's also before a dot (`Copier::knowing_what_is_no_value_before_a_dot`).
    values: Vec<NodeId>,
    /// the [`Node::Var`]s that are variables of the context, in order, each with its level
    of_the_context: Vec<(NodeId, u32)>,
    /// the names that a host has put behind theirs, or behind a name in `opened`, where the term is shown: `x.old`
    lent: Vec<std::sync::Arc<str>>,
    /// [`Term::plain`], if it is another
    plain: Option<Box<Term>>,
    /// `plain` shows the same calls
    plain_has_its_calls: bool,
    /// [`Self::supposes_a_line`]
    supposes_a_line: bool,
    /// the calls that are stuck eliminators in the term, on a variable or on a field or an application of one, and mention no variable that the
    /// term binds itself, each with its head and the argument that the function matches on
    calls_read: Vec<[NodeId; 3]>,
}

impl Term {
    /// The most bytes that a display of this term should hold, if its copier was told ([`crate::copy::Copier::with_output_cap`]).
    pub fn cap(&self) -> Option<usize> {
        self.cap
    }

    /// This capped copy, for a sentence that shows only how the term begins. Its text runs to where the copy stopped, and leaves out what the whole text would leave out.
    #[must_use]
    pub fn as_a_beginning(mut self) -> Term {
        self.cap = None;
        if let Some(plain) = &mut self.plain {
            plain.cap = None;
        }
        self
    }

    pub(crate) fn new(nodes: Vec<Node>, root: NodeId, cap: Option<usize>, home: Home) -> Term {
        Term {
            nodes,
            root,
            cap,
            home,
            quiet: Vec::new(),
            own_names: Vec::new(),
            elims: Vec::new(),
            infix: Vec::new(),
            opened: Vec::new(),
            lets: Vec::new(),
            implicit_binders: Vec::new(),
            behind_prim: Vec::new(),
            wider_faces: Vec::new(),
            marked_fields: Vec::new(),
            untold_field: false,
            in_faces: Vec::new(),
            values: Vec::new(),
            of_the_context: Vec::new(),
            lent: Vec::new(),
            plain: None,
            plain_has_its_calls: false,
            supposes_a_line: false,
            calls_read: Vec::new(),
        }
    }

    pub(crate) fn with_nodes_in_faces(mut self, nodes: Vec<NodeId>) -> Term {
        self.in_faces = nodes;
        self
    }

    pub(crate) fn with_the_contexts_variables(mut self, nodes: Vec<(NodeId, u32)>) -> Term {
        self.of_the_context = nodes;
        self
    }

    pub(crate) fn with_what_takes_a_dot(
        mut self,
        values: Vec<NodeId>,
        lent: Vec<std::sync::Arc<str>>,
    ) -> Term {
        (self.values, self.lent) = (values, lent);
        self
    }

    /// Whether the node `id`, a composition, stands in a face of a path constructor's boundary, in the text of the constructor's own declaration
    /// ([`crate::copy::Copier::for_the_text_of_a_data_declaration`]). antt reads a face by a grammar of its own, which has `hcom r s cap [ … ]` and no `let`
    /// (docs/kernel/hits.md, "Faces"). So there a composition is written without its type, in full too ([`Self::is_read_in_one_spelling`]). What stands in a
    /// constructor's other fields is a term like any other.
    fn stands_in_a_face(&self, id: NodeId) -> bool {
        self.in_faces.binary_search(&id).is_ok()
    }

    pub(crate) fn with_the_calls_read(mut self, calls: Vec<[NodeId; 3]>) -> Term {
        self.calls_read = calls;
        self
    }

    /// Of the calls that this shows, that are stuck eliminators in the term and that mention no variable that it binds itself, those that are stuck
    /// on a variable or a definition, or on a field or an application of one: the call, the function, and what it is stuck on, each as `print` gives it, in the
    /// order in which they are shown. (A call that is stuck on another stuck eliminator waits for what that one waits for.) Nothing is made of a call until
    /// it is asked for, and one copy of the term serves them all, of which only the root moves: a long print shows thousands of calls. The call is cut at
    /// `most` bytes; `None` stands for one that is not `wanted`.
    pub fn calls_that_wait<'t, R>(
        &'t self,
        (most, wanted): (usize, impl Fn(&R) -> bool + 't),
        print: impl Fn(&Term) -> R + 't,
    ) -> impl Iterator<Item = Option<[R; 3]>> + 't {
        let mut part: Option<Term> = None;
        self.calls_read.iter().map(move |&[call, function, on]| {
            let part = part.get_or_insert_with(|| Term {
                plain: None,
                calls_read: Vec::new(),
                ..self.clone()
            });
            let mut print = |root, cap| {
                (part.root, part.cap) = (root, cap);
                print(part)
            };
            let call = Some(print(call, Some(most))).filter(&wanted)?;
            Some([call, print(function, self.cap), print(on, self.cap)])
        })
    }

    /// `calls`: this copy shows a call that was read. `used`: it has a [`Spelling::Used`].
    pub(crate) fn beside_the_plain(mut self, plain: Term, (calls, used): (bool, bool)) -> Term {
        assert!(
            plain.plain.is_none(),
            "a copy that shows calls was handed over as another copy's plain copy"
        );
        self.plain = Some(Box::new(plain));
        (self.plain_has_its_calls, self.supposes_a_line) = (!calls, used);
        self
    }

    /// This copy, shown in the place of `stated`, a copy of a term that converts with this one's. Read plainly ([`Self::plain`]) it is `stated` still.
    #[must_use]
    pub fn in_the_place_of(mut self, stated: &Term) -> Term {
        self.plain = Some(Box::new(stated.plain().clone()));
        self.plain_has_its_calls = false;
        self
    }

    /// Whether some call that this shows is a stuck eliminator or a constructor in the term (`Copier::showing_calls`), or this is shown [`Self::in_the_place_of`] another.
    pub fn shows_a_call_that_was_read(&self) -> bool {
        self.plain.is_some() && !self.plain_has_its_calls
    }

    /// Whether a name in it is written as if a `use` line brought it ([`Spelling::Used`]). Known only of a copy that has a plain one beside it.
    pub fn supposes_a_line(&self) -> bool {
        self.supposes_a_line
    }

    /// Whether [`Self::plain`] is another copy.
    pub fn reads_otherwise_plainly(&self) -> bool {
        self.plain.is_some()
    }

    /// The same term with each eliminator shown as the eliminator that it is: the copy that is made where no call is shown at all, and no `use` line is supposed. It is this
    /// copy itself unless [`Self::reads_otherwise_plainly`]. For whoever reads the print in the term's stead, to choose words by what the
    /// term HOLDS: whether it holds an elimination, which names it mentions, whether two terms are one. A string that antt makes of a term to
    /// build words of is made of this too, and a reader may see that string.
    pub fn plain(&self) -> &Term {
        self.plain.as_deref().unwrap_or(self)
    }

    pub(crate) fn with_elims(mut self, elims: Vec<(NodeId, std::sync::Arc<ElimShape>)>) -> Term {
        self.elims = elims;
        self
    }

    pub(crate) fn with_quiet_nodes(mut self, nodes: Vec<NodeId>) -> Term {
        self.quiet = nodes;
        self
    }

    pub(crate) fn with_own_names(mut self, names: Vec<(NodeId, Ref)>) -> Term {
        self.own_names = names;
        self
    }

    pub(crate) fn with_infix_nodes(mut self, nodes: Vec<(NodeId, Operator)>) -> Term {
        self.infix = nodes;
        self
    }

    pub(crate) fn with_lets(mut self, lets: Vec<(NodeId, std::sync::Arc<str>)>) -> Term {
        self.lets = lets;
        self
    }

    pub(crate) fn with_wider_faces(mut self, systems: Vec<(NodeId, NodeId)>) -> Term {
        self.wider_faces = systems;
        self
    }

    pub(crate) fn with_marked_fields(
        mut self,
        fields: Vec<(NodeId, u32, Ref)>,
        untold: bool,
    ) -> Term {
        (self.marked_fields, self.untold_field) = (fields, untold);
        self
    }

    /// Whether a copier that marks private fields met one whose record the declared types did not tell. It has no mark, and may be private all the same.
    pub fn has_a_field_of_no_known_record(&self) -> bool {
        self.untold_field
    }

    /// The fields of `id`, a projection or a record value, that no text can write where the term is shown: each with its place in the node, and its whole name in a mark.
    pub fn marked_fields(&self, id: NodeId) -> impl Iterator<Item = (usize, &Ref)> {
        let from = self.marked_fields.partition_point(|it| it.0 < id);
        let its = self.marked_fields[from..].iter();
        (its.take_while(move |it| it.0 == id)).map(|(_, k, mark)| (*k as usize, mark))
    }

    /// Whether the surface language writes `id` as a tuple, `(a, b)`, which has no place for a mark.
    fn is_a_tuple(&self, id: NodeId) -> bool {
        matches!(self.node(id), Node::Rec(fields) if is_a_tuple(fields))
            && self.marked_fields(id).next().is_none()
    }

    pub(crate) fn with_words_behind_prim(mut self, mut nodes: Vec<(NodeId, bool)>) -> Term {
        nodes.sort_unstable();
        self.behind_prim = nodes;
        self
    }

    /// [`Self::lets`]'s name for `id`, for a reader of the surface syntax.
    fn let_name(&self, syntax: Syntax, id: NodeId) -> Option<&std::sync::Arc<str>> {
        if syntax != Syntax::Surface {
            return None;
        }
        let at = self.lets.binary_search_by_key(&id, |(id, _)| *id).ok()?;
        Some(&self.lets[at].1)
    }

    pub(crate) fn with_implicit_binders(mut self, binders: Vec<(NodeId, ImplicitName)>) -> Term {
        self.implicit_binders = binders;
        self
    }

    /// If the λ `id` stands at an implicit position of a declared telescope by which antt reads the text: that position's name. For a position
    /// named `x`, the surface language binds `y` by `{x = y}`, or `{x}` for `{x = x}`, and takes a plain binder for the next explicit position.
    pub fn implicit_position(&self, id: NodeId) -> Option<&ImplicitName> {
        let at = self
            .implicit_binders
            .binary_search_by_key(&id, |(id, _)| *id);
        Some(&self.implicit_binders[at.ok()?].1)
    }

    pub(crate) fn with_opened_names(mut self, names: Vec<(NodeId, std::sync::Arc<str>)>) -> Term {
        self.opened = names;
        self
    }

    /// The name by which `syntax` writes the projection `id`, if it writes it by one; or the name of the blocks' own operator `id`.
    fn opened_as(&self, syntax: Syntax, id: NodeId) -> Option<&str> {
        if syntax != Syntax::Surface {
            return None;
        }
        let at = self.opened.binary_search_by_key(&id, |(node, _)| *node);
        Some(&self.opened[at.ok()?].1)
    }

    fn is_infix(&self, syntax: Syntax, id: NodeId) -> bool {
        self.operator(syntax, id).is_some()
    }

    /// The operator that the node `id` is an application of, if that is written in operator form.
    fn operator(&self, syntax: Syntax, id: NodeId) -> Option<Operator> {
        if syntax != Syntax::Surface {
            return None;
        }
        let at = self.infix.binary_search_by_key(&id, |(node, _)| *node);
        Some(self.infix[at.ok()?].1)
    }

    /// If [`Syntax::Surface`] writes the application `id` as an `elim`: its parts. (The copier notes none in a copy whose room was used up, so
    /// each part is what the shape says. Should one not be, the answer is `None`, and the kernel's form is written.)
    fn elim_written(&self, syntax: Syntax, id: NodeId) -> Option<ElimWritten<'_>> {
        if syntax != Syntax::Surface {
            return None;
        }
        let at = self.elims.binary_search_by_key(&id, |(id, _)| *id).ok()?;
        let shape = &*self.elims[at].1;
        let (mut args, mut head) = (Vec::new(), id);
        while let Node::App(f, u) = self.node(head) {
            args.push(*u);
            head = *f;
        }
        args.reverse();
        let methods = shape.parameters + shape.motives;
        if !matches!(self.node(head), Node::Elim(..))
            || args.len() != methods + shape.cases.len() + shape.indices + 1
        {
            return None;
        }
        let mut cases = Vec::with_capacity(shape.cases.len());
        for (k, case) in shape.written_cases() {
            let (mut names, mut body) = (Vec::with_capacity(case.binders.len()), args[methods + k]);
            for binder in &case.binders {
                if let CaseBinder::Applied(x) = binder {
                    names.push(&**x);
                    continue;
                }
                let (x, under) = match (binder, self.node(body)) {
                    (CaseBinder::Dimension, Node::ExtLam(x, b)) => (x, b),
                    (CaseBinder::Dimension, _) => return None,
                    (_, Node::Lam(x, b)) => (x, b),
                    _ => return None,
                };
                names.push(&**x);
                body = *under;
            }
            cases.push((case, names, body));
        }
        let motives = match &shape.alone {
            Some((own, _)) => vec![*args.get(shape.parameters + own)?],
            None => args[shape.parameters..methods].to_vec(),
        };
        Some(ElimWritten {
            motives,
            cases,
            scrutinee: *args.last()?,
        })
    }

    fn is_quiet(&self, syntax: Syntax, id: NodeId) -> bool {
        syntax == Syntax::Surface && self.quiet.binary_search(&id).is_ok()
    }

    /// The own name of the constructor at `id`, if that is one of `own_names`.
    fn own_name(&self, id: NodeId) -> Option<&Ref> {
        let at = self
            .own_names
            .binary_search_by_key(&id, |(id, _)| *id)
            .ok()?;
        Some(&self.own_names[at].1)
    }

    /// The module that the term was copied for. Every item's name in the term is whole. A binder may be spelled
    /// like the short name of one of the module's items ([`Home::short`]), and then hides it: [`Ref::past`].
    /// Of a term that was read back from bytes, the ways have only what a display asks for.
    pub fn home(&self) -> &Home {
        &self.home
    }

    pub fn root(&self) -> NodeId {
        self.root
    }

    pub fn node(&self, id: NodeId) -> &Node {
        &self.nodes[id.0 as usize]
    }

    /// Every node of the term, in no order that means anything.
    pub fn nodes(&self) -> impl Iterator<Item = &Node> {
        self.nodes.iter()
    }

    /// Whether the mark in `quiet` on the node `id` stays where antt prints in full. It stays on a form that the surface language reads in one spelling
    /// alone, the one that the mark chooses: `λ i. t` for an abstraction over dimensions, `A [ φ ↦ u ]` for a subtype, `push a i` for a path constructor, without
    /// its type's levels and parameters, `λ (x : A). u` for a binder's annotation, and nothing at all for a face's proof, its binder, a binder at `{_ : A}`, `in_s` and `out_s`. (An
    /// application is marked only for a face's proof, a path constructor's parameter or an implicit argument that no text can write, and a `let` only for such an annotation.) Without the mark a form
    /// would be written that antt refuses when it is pasted.
    /// So too on a composition in a face of a boundary, where its type could only be written in a `let` ([`Self::stands_in_a_face`]).
    fn is_read_in_one_spelling(&self, id: NodeId) -> bool {
        match self.node(id) {
            Node::ExtLam(..)
            | Node::Lam(..)
            | Node::LamP(..)
            | Node::SubTy(..)
            | Node::InS(_)
            | Node::OutS(_)
            | Node::PathCon(..)
            | Node::App(..)
            | Node::Let(..) => true,
            Node::HCom(..) => self.stands_in_a_face(id),
            _ => false,
        }
    }

    /// The term with nothing marked as left out that the surface language can write (implicit arguments, and the nodes in `quiet` but for those of
    /// [`Self::is_read_in_one_spelling`]), nothing in operator form and no projection under an opened name, so that [`Syntax::Surface`] writes them all,
    /// operators prefix. An `elim` stays as one writes it, for the same reason as those nodes. For two texts that are held against
    /// each other where one is cut: a cut may take away the argument that tells,
    /// and the leaf in which a text is cut is written so ([`Leaves`]). A term that is shown because it did not pass its check has
    /// [`Self::in_full_with_whole_operators_kept`].
    #[must_use]
    pub fn with_every_implicit_written(&self) -> Term {
        let mut term = self.clone();
        term.write_paths_in_full(0..self.nodes.len());
        for node in &mut term.nodes {
            if let Node::Implicit(_, _, told) = node {
                *told = false;
            }
        }
        term.quiet.retain(|id| self.is_read_in_one_spelling(*id));
        term.infix.clear();
        term.opened.clear();
        term.plain = (self.plain.as_ref()).map(|p| Box::new(p.with_every_implicit_written()));
        term
    }

    /// Puts `Path A a b` for each of `nodes` that writes it by an operator (`Copier::writing_paths_by`): the next node is that form, over the same parts.
    fn write_paths_in_full(&mut self, nodes: std::ops::Range<usize>) {
        for k in nodes {
            if let Some(&Node::Path(None, a, a0, a1)) = self.nodes.get(k + 1)
                && type_and_ends(&self.nodes, NodeId(k as u32)) == Some([a, a0, a1])
            {
                self.nodes[k] = Node::Path(None, a, a0, a1);
            }
        }
    }

    /// This copy with the arguments written out that were shown as one mark (`Copier::folding_what_is_passed_on`).
    #[must_use]
    pub fn with_no_fold(mut self) -> Term {
        for k in 0..self.nodes.len() {
            if let Node::Sibling(written, whole) = self.nodes[k]
                && let Node::App(..) = self.node(written)
            {
                self.nodes[k] = Node::Sibling(whole, whole);
            }
        }
        self.plain = self.plain.map(|p| Box::new(p.with_no_fold()));
        self
    }

    /// Takes away every mark of [`Self::with_every_implicit_written`] that stands on a node after `after` (if there is one) and up to `last`.
    /// Returns whether there was one.
    fn write_in_full(&mut self, after: Option<NodeId>, last: NodeId) -> bool {
        let within = |id: NodeId| after.is_none_or(|after| after < id) && id <= last;
        let from = after.map_or(0, |after| after.0 as usize + 1);
        let mut any = false;
        self.write_paths_in_full(from..last.0 as usize + 1);
        for node in &mut self.nodes[from..=last.0 as usize] {
            if let Node::Implicit(_, _, told @ true) = node {
                (*told, any) = (false, true);
            }
        }
        let marks = self.quiet.len() + self.infix.len() + self.opened.len();
        let mut quiet = std::mem::take(&mut self.quiet);
        quiet.retain(|id| !within(*id) || self.is_read_in_one_spelling(*id));
        self.quiet = quiet;
        self.infix.retain(|(id, _)| !within(*id));
        self.opened.retain(|(id, _)| !within(*id));
        any || marks != self.quiet.len() + self.infix.len() + self.opened.len()
    }

    /// [`Self::with_every_implicit_written`], except that an application of an operator of which nothing is left out stays in
    /// operator form: `T (n + 0)`, not `T (◌+◌ n 0)`. For a term that is shown because it did not pass its check: what is left out
    /// of an ill-typed term may be the very thing that is wrong with it, and the operator form of such an application leaves
    /// nothing out.
    #[must_use]
    pub fn in_full_with_whole_operators_kept(&self) -> Term {
        let quiet = |id: NodeId| self.quiet.binary_search(&id).is_ok();
        let implicit = |id: NodeId| matches!(self.node(id), Node::Implicit(..));
        let whole = |(id, _): &(NodeId, Operator)| match self.node(*id) {
            Node::Con(_, args) => !quiet(*id) && !args.iter().any(|a| implicit(*a)),
            _ => {
                let mut head = *id;
                while let Node::App(f, u) = self.node(head) {
                    if quiet(head) || implicit(*u) {
                        return false;
                    }
                    head = *f;
                }
                !quiet(head) && self.opened_as(Syntax::Surface, head).is_none()
            }
        };
        let infix = self.infix.iter().copied().filter(whole).collect();
        let mut term = self.with_every_implicit_written();
        term.infix = infix;
        term.plain = (self.plain.as_ref()).map(|p| Box::new(p.in_full_with_whole_operators_kept()));
        term
    }

    /// The term with its implicit arguments, its level arguments and the types of its paths written. An operator that has such arguments is written prefix.
    #[must_use]
    pub(crate) fn with_implicits_shown(&self) -> Term {
        let implicit = |id: &NodeId| matches!(self.node(*id), Node::Implicit(..));
        let has_levels = |id: &NodeId| match self.node(*id) {
            Node::Def(_, ls) | Node::DataTy(_, ls) | Node::RecordTy(_, ls) | Node::Elim(_, ls) => {
                !ls.is_empty()
            }
            _ => false,
        };
        let has_none = |(id, _): &(NodeId, Operator)| {
            let mut head = *id;
            loop {
                head = match self.node(head) {
                    Node::Con(_, args) => return !args.iter().any(implicit),
                    Node::App(_, u) if implicit(u) => return false,
                    Node::App(f, _) | Node::Sibling(f, _) => *f,
                    _ => return !has_levels(&head),
                };
            }
        };
        let mut term = self.with_every_implicit_written();
        term.quiet = self.quiet.clone();
        term.quiet.retain(|id| !has_levels(id));
        term.infix = self.infix.iter().copied().filter(has_none).collect();
        term.opened = self.opened.clone();
        term
    }

    /// The term with each [`Node::Numeral`] written out as the constructors that it stands for, for a front
    /// end whose syntax has no numerals.
    ///
    /// # Panics
    /// If the nodes would then be 2³² or more.
    #[must_use]
    pub fn with_numerals_written_out(&self) -> Term {
        let mut nodes = self.nodes.clone();
        for at in 0..self.nodes.len() {
            let Node::Numeral(digits, items) = &self.nodes[at] else {
                continue;
            };
            let [zero, suc] = &**items;
            let value: u64 = digits.parse().expect("the copier's own digits");
            // (the outermost constructor takes the numeral's place, so that what refers to it still does)
            let mut inner = None;
            for k in 0..=value {
                let node = match inner {
                    None => Node::Con(zero.clone(), Box::new([])),
                    Some(id) => Node::Con(suc.clone(), Box::new([id])),
                };
                if k == value {
                    nodes[at] = node;
                } else {
                    inner = Some(NodeId(
                        u32::try_from(nodes.len()).expect("a term of fewer than 2^32 nodes"),
                    ));
                    nodes.push(node);
                }
            }
        }
        Term {
            nodes,
            root: self.root,
            cap: self.cap,
            home: self.home.clone(),
            // (the nodes that were there keep their places)
            quiet: self.quiet.clone(),
            own_names: self.own_names.clone(),
            elims: self.elims.clone(),
            infix: self.infix.clone(),
            opened: self.opened.clone(),
            lets: self.lets.clone(),
            implicit_binders: self.implicit_binders.clone(),
            behind_prim: self.behind_prim.clone(),
            wider_faces: self.wider_faces.clone(),
            marked_fields: self.marked_fields.clone(),
            untold_field: self.untold_field,
            in_faces: self.in_faces.clone(),
            values: self.values.clone(),
            of_the_context: self.of_the_context.clone(),
            lent: self.lent.clone(),
            plain: (self.plain.as_ref()).map(|p| Box::new(p.with_numerals_written_out())),
            plain_has_its_calls: self.plain_has_its_calls,
            supposes_a_line: self.supposes_a_line,
            calls_read: self.calls_read.clone(),
        }
    }
}

/// The arguments of `f {a} a0 a1`, if the node `id` is that.
pub(crate) fn type_and_ends(nodes: &[Node], id: NodeId) -> Option<[NodeId; 3]> {
    let applied = |id: NodeId| match nodes[id.0 as usize] {
        Node::App(f, u) => Some((f, u)),
        _ => None,
    };
    let (f, a1) = applied(id)?;
    let (f, a0) = applied(f)?;
    match nodes[applied(f)?.1.0 as usize] {
        Node::Implicit(_, a, _) => Some([a, a0, a1]),
        _ => None,
    }
}

/// The term as [`layout`] spells it, which is what a person wants to read. antt-elab also looks through
/// the `Debug` form of its errors for the metavariables that they show.
impl std::fmt::Debug for Term {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("Term")
            .field(&layout(self, None, None))
            .finish()
    }
}

/// A use of a name that cannot be renamed: an item's, a label's.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Ref {
    pub name: std::sync::Arc<str>,
    /// how many nearer names of the same spelling hide it (antt writes `c@k`); 0 for nearly all. For an item that can be written
    /// otherwise than whole in the module that the term was copied for ([`Term::home`]): 0 if one of those ways is free, else how many
    /// names hide the best of them. antt then writes the item's whole name, with no mark
    pub past: u32,
    /// the item is private to another module, or a `where` block binds it, so no text can name it where the term is shown
    /// ([`crate::copy::Copier::marking_what_cannot_be_written`]). antt writes its whole name in a mark, `‹private lib.M.f›` or
    /// `‹where-bound lib.M.f.@where.g›`. Of a variable: it is a binder `_` that was taken for unused and is not written, which should not happen. antt writes `_@0`,
    /// which no reader takes
    pub private: bool,
    /// a nearer name is spelled like the first segment of the item's whole name, its library's, and hides it: a variable, a label, a
    /// `where`-bound function, or something of the file's ([`crate::copy::Copier::knowing_what_hides_a_library`]). Where antt writes the
    /// whole name it then writes it behind [`ROOT_WORD`], `package.lib.M.f`, which nothing hides
    pub rooted: bool,
    /// how antt writes it
    pub written: Spelling,
    /// it is written by one bare word, and where the term is shown that word is a part of the name of an operator in scope: `x` under
    /// `◌x◌` ([`crate::copy::Copier::knowing_the_parts_of_operators`]). The surface language reads such a word as the part, and in parentheses
    /// as the name: antt writes `(x)`
    pub a_part: bool,
}

impl Spelling {
    pub fn is_out_of_reach(&self) -> bool {
        matches!(self, Spelling::OutOfReach(_))
    }

    /// The text, without any mark or [`ROOT_WORD`], for the item of the whole name `name`.
    pub fn text<'s>(&'s self, name: &'s str) -> std::borrow::Cow<'s, str> {
        use std::borrow::Cow::{Borrowed, Owned};
        match self {
            Spelling::ByName | Spelling::Whole | Spelling::OutOfReach(_) => Borrowed(name),
            Spelling::From(at) => Borrowed(&name[*at as usize..]),
            Spelling::As(text) | Spelling::Through(text) => Borrowed(text),
            Spelling::Used(path, _) => Borrowed(path.rsplit('.').next().unwrap_or(path)),
            Spelling::Behind(text, at) => Owned(format!("{text}.{}", &name[*at as usize..])),
        }
    }
}

impl Ref {
    /// The text by which antt writes it, without any mark or [`ROOT_WORD`].
    pub fn text(&self) -> std::borrow::Cow<'_, str> {
        self.written.text(&self.name)
    }

    /// What antt writes for it where no text can name it: a mark, by which the text says of itself that it cannot be read back.
    /// `None` for any other use. `names` writes a name as the text's reader wants it.
    pub fn mark(&self, names: Option<NameWriter>, mounts: &Mounts) -> Option<String> {
        let written = |name: &str| match (names, mounts.in_a_mark(name)) {
            (Some(write), name) => write(&name).into_owned(),
            (None, name) => name.into_owned(),
        };
        match &self.written {
            _ if self.private && crate::names::lifted_out(&self.name) => {
                Some(format!("‹where-bound {}›", written(&self.name)))
            }
            _ if self.private => Some(format!("‹private {}›", written(&self.name))),
            Spelling::OutOfReach(_) => Some(format!("‹out of reach {}›", written(&self.name))),
            _ => None,
        }
    }

    /// [`Ref::text`] of an operator that is written in operator form: that is by one name alone, its own or an `as` name, with nothing before it.
    fn operators_text(&self) -> &str {
        match self.text() {
            std::borrow::Cow::Borrowed(text) => text,
            std::borrow::Cow::Owned(_) => {
                unreachable!(
                    "internal error: the operator `{}` was noted as written in operator form, and its spelling stands behind a qualifier; this is a bug in antt, not in the file being checked: please report this",
                    self.name
                )
            }
        }
    }
}

/// The word that stands for the roots of the names, the libraries, in the surface language: `package.lib.M.x` reads `lib` among them alone,
/// whatever stands around it. It is a reserved word of that language (formerly the
/// word was `root`, whence the constant's name, which other crates use).
pub const ROOT_WORD: &str = "package";

/// A definition or a constructor that a term mentions.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Item {
    Known(Ref),
    /// a constructor that antt writes by its sort, `X.c`: another declaration in view has its name too, or it is the reader's own
    /// module's and a nearer name hides it
    BySort(Ref, std::sync::Arc<str>),
    /// the tables hold no such item: a placeholder, written as it stands
    Lost(Box<str>),
}

/// A universe level, as antt writes it, its parameters' names already written as the copier was told to
/// write them: the kernel gives a level's text and not its parts.
pub type Level = Box<str>;

/// A field of a [`Node::RecTy`]: its label, its type, and the name that binds it if the label does not, `x as x' : A` (only in the surface's part of a [`Node::Parted`]).
pub type FieldOfAType = (std::sync::Arc<str>, NodeId, Option<std::sync::Arc<str>>);

/// One form of core syntax. A binder holds the name chosen for it, which nothing in its scope hides.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Node {
    /// a bound variable: its de Bruijn index, and how it is named where it stands
    Var(u32, Ref),
    /// an index that no binder in view answers to
    Unbound(u32),
    /// A part of the term as its author wrote it (`Copier::showing_as_written`): the text. Both syntaxes write it as it is, in parentheses where it is
    /// nested and is more than one word.
    Written(std::sync::Arc<str>),
    Def(Item, Box<[Level]>),
    Let(std::sync::Arc<str>, NodeId, NodeId, NodeId),
    /// A record type in which a label cannot bind its field. For the surface's syntax: the type with such binders apart, `record {x as x' : ℕ; y : Vec ℕ x}`.
    /// For the core text's: the type as it is, `record {x : ℕ; y : Vec ℕ x@1}`. Or the type of a blank's `let` that the surface's syntax leaves to antt: `_`, and the type. Or what an `elim` matches on, with its type stated and without.
    Parted(NodeId, NodeId),
    /// the type, the term, and a name that no variable in view and no level parameter has, for the `let` that the surface syntax writes
    The(NodeId, NodeId, std::sync::Arc<str>),
    Type(Level),
    /// the binder is named exactly when the codomain mentions it
    Pi(Option<std::sync::Arc<str>>, NodeId, NodeId),
    /// A Π at an implicit position of a declared type's own telescope (`Copier::term_of_a_signature`). [`Syntax::Surface`] writes it `{x : A} → B` or `⦃x : A⦄ → B`, as the
    /// signature has it. It is always named: an argument is given to it by that name. The core text format writes it like a named Π.
    ImplicitPi(ImplicitName, NodeId, NodeId),
    Lam(std::sync::Arc<str>, NodeId),
    App(NodeId, NodeId),
    /// An argument, of an [`Node::App`] or a [`Node::Con`], that stands at an implicit position of its head's telescope
    /// (`Copier::knowing_implicits`): the position's name, the argument, and whether a printed argument determines it, so that
    /// [`Syntax::Surface`] leaves it out. The core text format writes it like any argument.
    Implicit(ImplicitName, NodeId, bool),
    /// a record type whose fields are `0`, `1` and so on; a component is named exactly when a later one
    /// mentions it
    Times(Box<[(Option<std::sync::Arc<str>>, NodeId)]>),
    RecTy(Box<[FieldOfAType]>),
    Rec(Box<[(std::sync::Arc<str>, NodeId)]>),
    Proj(NodeId, std::sync::Arc<str>),
    Meta(u32),
    DataTy(Ref, Box<[Level]>),
    RecordTy(Ref, Box<[Level]>),
    PathCon(Item, Box<[Level]>),
    Elim(Ref, Box<[Level]>),
    Con(Item, Box<[NodeId]>),
    /// An item of a `module _` block applied to the block's own level parameters and variables, shown at a place
    /// inside the block (`Copier::inside_blocks`). There the item's name alone means that. First the item as it is
    /// written there, which is what antt writes; then the whole application. Or an item with a mark for its arguments (`Copier::folding_what_is_passed_on`), and the whole
    Sibling(NodeId, NodeId),
    /// a native literal, in its extension's syntax
    Lit(Box<str>),
    /// A native literal that is too long to be written: the mark that stands for it ([`crate::print::literal`]). A text ends with it, and is cut there.
    TooLong(Box<str>),
    /// a closed term of a data type shaped like the natural numbers ([`crate::copy::unary_shape`]), as a
    /// numeral: the digits, then the type's zero and its successor
    Numeral(Box<str>, Box<[Item; 2]>),
    IType,
    I0,
    I1,
    CofType,
    CofTop,
    CofBot,
    /// The proposition symbol under which some definitions unfold: its kernel name, `lib.M.{g}`, which the core format writes; and those definitions,
    /// each as a use of it is written at the place, which the surface syntax writes: `Υ g`, `Υ {even, odd}`. None of them for a
    /// name that is not so made.
    CofSym(std::sync::Arc<str>, Box<[Ref]>),
    Prf,
    CofEq(NodeId, NodeId),
    CofAnd(NodeId, NodeId),
    CofOr(NodeId, NodeId),
    PrfType(NodeId),
    ILam(std::sync::Arc<str>, NodeId),
    CLam(std::sync::Arc<str>, NodeId),
    LamP(NodeId, NodeId),
    /// `Path A a₀ a₁`, or with a name `PathP (i. A) a₀ a₁`
    Path(Option<std::sync::Arc<str>>, NodeId, NodeId, NodeId),
    /// the binders, the type and the faces, which the binders scope over too
    Ext(Box<[std::sync::Arc<str>]>, NodeId, NodeId),
    /// one layer of an extension type that is not well formed
    ExtLayer(std::sync::Arc<str>, NodeId),
    ExtBody(NodeId, NodeId),
    ExtLam(std::sync::Arc<str>, NodeId),
    /// the head and the dimensions
    ExtApp(NodeId, Box<[NodeId]>),
    SubTy(NodeId, NodeId, NodeId),
    InS(NodeId),
    OutS(NodeId),
    Sys(Box<[(NodeId, NodeId)]>),
    /// `i. body`: the line of a coercion, the tube of a composition
    Bind(std::sync::Arc<str>, NodeId),
    Coe(NodeId, NodeId, NodeId, NodeId),
    FCoe(NodeId, NodeId, NodeId, NodeId),
    /// r, s, the line, the indices, the type of the term if [`Syntax::Surface`] writes it (the line at r, applied to the indices), the term
    TCoe(
        NodeId,
        NodeId,
        NodeId,
        Box<[NodeId]>,
        Option<NodeId>,
        NodeId,
    ),
    /// r, s and the type; the faces with their tubes; the cap
    HCom([NodeId; 3], Box<[(NodeId, NodeId)]>, NodeId),
    /// `V`, `vin` or `vproj`, and its arguments
    Univalence(&'static str, Box<[NodeId]>),
    /// r, s and the type; the faces, each with its tube and its side; the cap
    Box([NodeId; 3], Box<[(NodeId, NodeId, NodeId)]>, NodeId),
    /// r, s and the type; the faces with their tubes; the term
    Cap([NodeId; 3], Box<[(NodeId, NodeId)]>, NodeId),
    /// the copy stopped here: a display of the term is cut before it comes this far
    Cut,
    /// What stands here was not copied. It is an implicit argument that [`Syntax::Surface`] leaves out, or a part of one, for which a capped copy has no room left among
    /// such arguments (`Copier::with_output_cap`). So it stands in the argument of a [`Node::Implicit`]. That is left out, and the surface's text does
    /// not come here, unless the copy turned out to hold something that is always written. A text that does come here, as one that is written in full, is cut here, as at a
    /// [`Node::Cut`].
    Uncopied,
}

/// Binding strength of a printed form, for parentheses (weakest first).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Prec {
    /// λ, let, →
    Binder,
    /// an operator in operator form, `a + b`: in parentheses wherever anything else could bind it
    Op,
    /// `A × B`
    Times,
    /// the cofibration connectives, loosest first: ∨, then ∧, then an equation
    Or,
    And,
    Eqn,
    /// application, and what reads like one
    App,
    /// projection
    Proj,
    /// variables, plain references, bracketed forms
    Atom,
    /// no form binds so: where it is asked for, parentheses are written
    Bracketed,
}

/// At which precedence the head of an application, or of `@`, is written: as `print.rs`'s function
/// of this name, which says why.
fn head_prec(head: &Node) -> Prec {
    match head {
        Node::Type(_) | Node::Ext(..) | Node::Path(..) | Node::ExtLayer(..) => Prec::Atom,
        _ => Prec::App,
    }
}

/// What is still to be written.
enum Todo<'t> {
    Node(NodeId, Prec),
    /// `(i. body)`: the line of a coercion
    Line(NodeId),
    /// `i. body`: the tube of a composition
    Tube(NodeId),
    Text(&'t str),
    Number(u32),
    Name(&'t str),
    /// an implicit argument's name, in its braces
    Label(&'t str),
    /// a record's label
    FieldLabel(&'t str),
    /// a label behind the dot of a projection
    Projected(&'t str),
    Ref(&'t Ref),
    Item(&'t Item),
    Levels(&'t [Level]),
    /// what is written next is the name by which this node refers to something
    NameOf(NodeId),
    /// `}`, kept from a `-` or a `!` before it by a space
    CloseBrace,
    /// this node, whose text began at this byte, is written
    End(NodeId, usize),
    /// the leaf of this number is written ([`Leaves`])
    LeafEnd(usize),
    /// what is written next is noted as this, for the breaker of lines
    Note(Note),
}

/// What the writer notes of the byte at which something begins, for the breaker of lines ([`crate::lines`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Note {
    /// a line may be broken before it
    May(crate::lines::Joint),
    /// it is the bracket that opens a list whose items a separator sets apart
    Opens,
    /// it begins an item of such a list
    Item,
    /// it is the bracket that closes the list
    Closes,
}

/// The LEAVES of a term: what stands under its Πs, its tuple types and its record types, from the root down. `(x : A) → B x × C` has three: `A`, `B x`
/// and `C`. Everything that [`Syntax::Surface`] leaves out of a leaf rests on the application that it stands in, which lies inside the leaf; on a binder
/// that is printed earlier, with its type; or on a line of the goal's context. Nothing rests on a later leaf. So a leaf that a cut text shows whole is read
/// as it would be in the whole text.
struct Leaves {
    /// their roots, in the order in which they are printed. That is also the order of their numbers: a node is copied after its parts, and the
    /// parts in the order in which they are printed (`Copier`). So the nodes of leaf k are among those after root k - 1, up to root k; the others
    /// there are Πs, tuple types and record types, of which nothing is left out, and nodes that no text writes.
    roots: Vec<NodeId>,
    /// for each: whether its text was begun, and at which byte of the text it ended, if it did
    written: Vec<(bool, Option<usize>)>,
}

impl Leaves {
    fn none() -> Leaves {
        Leaves {
            roots: Vec::new(),
            written: Vec::new(),
        }
    }

    fn of(term: &Term) -> Leaves {
        let (mut roots, mut todo) = (Vec::new(), vec![term.root]);
        while let Some(id) = todo.pop() {
            match term.node(id) {
                Node::Pi(_, a, b) | Node::ImplicitPi(_, a, b) => todo.extend([*b, *a]),
                Node::Times(parts) => todo.extend(parts.iter().rev().map(|(_, t)| *t)),
                Node::RecTy(fields) => todo.extend(fields.iter().rev().map(|(_, t, _)| *t)),
                _ => roots.push(id),
            }
        }
        let written = vec![(false, None); roots.len()];
        Leaves { roots, written }
    }

    /// Whether the roots stand in the order of their numbers, as they should: if not, nothing is known of which nodes are a leaf's.
    fn in_order(&self) -> bool {
        self.roots.is_sorted()
    }

    /// The leaves that a text of `len` bytes begins and does not end.
    fn cut_short(&self, len: usize) -> Vec<usize> {
        let open = |(begun, end): &(bool, Option<usize>)| *begun && end.is_none_or(|end| end > len);
        (0..self.roots.len())
            .filter(|&k| open(&self.written[k]))
            .collect()
    }
}

/// Whether the argument `u` of the application `app` is not written in `syntax`.
fn left_out(term: &Term, app: NodeId, u: NodeId, syntax: Syntax) -> bool {
    is_told(term, u, syntax) || syntax == Syntax::Surface && term.is_quiet(syntax, app)
}

/// Whether `u` is an implicit argument or field that is not written in `syntax`, since the reader finds it.
fn is_told(term: &Term, u: NodeId, syntax: Syntax) -> bool {
    syntax == Syntax::Surface
        && matches!(term.node(u), Node::Implicit(x, _, told) if *told || x.has_no_name())
}

/// Puts on `s` the operator `name`, which the node `head` refers to, with `args` in its places: `a + b` for `◌+◌`. An argument that is
/// more than an application stands in parentheses, unless it is in operator form itself and `bare` says of it, at
/// its place, that it is read back as that operand without them.
fn in_operator_form<'t>(
    s: &mut Vec<Todo<'t>>,
    head: NodeId,
    name: &'t str,
    args: &[NodeId],
    bare: impl Fn(Place, NodeId) -> bool,
) {
    let (places, before) = (args.len(), s.len());
    let mut args = args.iter();
    let mut k = 0;
    let mut after_a_part = false;
    for piece in crate::atoms::pieces(name) {
        if s.len() > before {
            s.push(Todo::Text(" "));
        }
        if after_a_part {
            s.push(Todo::Note(Note::May(crate::lines::Joint::Part)));
        }
        match piece {
            crate::atoms::Piece::Hole => {
                k += 1;
                let arg = *args.next().expect("an argument for each place");
                let place = match k {
                    1 if name.starts_with(crate::atoms::HOLE) => Place::First,
                    _ if k == places && name.ends_with(crate::atoms::HOLE) => Place::Last,
                    _ => Place::Between,
                };
                let bare = bare(place, arg);
                s.push(Todo::Node(arg, if bare { Prec::Op } else { Prec::App }));
            }
            crate::atoms::Piece::Atom(part) => s.extend([Todo::NameOf(head), Todo::Name(part)]),
        }
        after_a_part = matches!(piece, crate::atoms::Piece::Atom(_));
    }
}

/// Where an operand stands in an operator's name: before its first part, after its last, or between two parts.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Place {
    First,
    Last,
    Between,
}

/// [`in_operator_form`]'s `bare`, for the application `id`.
fn bare_under(term: &Term, id: NodeId, syntax: Syntax) -> impl Fn(Place, NodeId) -> bool + '_ {
    let own = term.operator(syntax, id);
    move |place, operand| {
        (own.zip(operator_written(term, operand, syntax)))
            .is_some_and(|(own, its)| own.takes_bare(place, its))
    }
}

/// Whether an extension type whose boundary is `sys` is laid out as one writes it: in the surface syntax, if the boundary is a system
/// (and not, say, where the copy was cut).
fn as_written(term: &Term, sys: NodeId, syntax: Syntax) -> bool {
    syntax == Syntax::Surface && matches!(term.node(sys), Node::Sys(_))
}

/// How a function type's codomain `b` must bind. In the surface syntax `(i : 𝕀) → A [ φ ↦ u ]` is ONE form, the extension type. So
/// a subtype that is a codomain stands in parentheses: it is not to be read with the binder before it.
fn codomain(term: &Term, b: NodeId, syntax: Syntax) -> Prec {
    match term.node(b) {
        Node::SubTy(..) if term.is_quiet(syntax, b) => Prec::App,
        _ => Prec::Binder,
    }
}

/// Whether what is written for `id` is `e @ r̄`, which is the core format's form alone. Every atom after `@` is a dimension, so where more is
/// written after it on the same spine, it stands in parentheses: `(e @ r) x`. (The surface syntax writes `e r x`.)
fn is_a_written_at(term: &Term, mut id: NodeId, syntax: Syntax) -> bool {
    while let Some(written) = written_for(term, id, syntax) {
        id = written;
    }
    syntax == Syntax::Core && matches!(term.node(id), Node::ExtApp(..))
}

/// The node that is written where `id` stands, if that is another: a sibling is written as what stands for it; an application whose
/// argument is left out, as its function; a partial element, a λ at `{_ : A}` or a `let` that is written as its body, as the body; an `in_s`, an `out_s` or a projection that is not
/// written, as what stands under it; in the core format an implicit argument, as its term; and a record type that was copied for each syntax, as that syntax's copy.
fn written_for(term: &Term, id: NodeId, syntax: Syntax) -> Option<NodeId> {
    match term.node(id) {
        Node::Sibling(written, _) => Some(*written),
        Node::App(f, u) if left_out(term, id, *u, syntax) => Some(*f),
        Node::Implicit(_, u, _) if syntax == Syntax::Core => Some(*u),
        Node::Parted(_, as_it_is) if syntax == Syntax::Core => Some(*as_it_is),
        Node::Parted(parted, _) => Some(*parted),
        Node::LamP(_, body) | Node::Lam(_, body) if term.is_quiet(syntax, id) => Some(*body),
        Node::Let(_, _, value, body) if term.is_quiet(syntax, id) => {
            (!matches!(term.node(*value), Node::Var(..))).then_some(*body)
        }
        Node::InS(a) | Node::OutS(a) | Node::Proj(a, _) if term.is_quiet(syntax, id) => Some(*a),
        _ => None,
    }
}

/// The level of the built-in `×`, which the surface language reads as an operator, `infixr 2` (spec §2.3).
pub const TIMES_LEVEL: u32 = 2;

/// The number of the metavariable that stands for a part which a read-back left out (`antt_terms::quote::LEFT_OUT`).
const LEFT_OUT: u32 = antt_terms::quote::LEFT_OUT.0;

/// The operator in whose form the node `id` is written, if it is written in operator form. A product none of whose components is
/// named, `A × B`, is: `×` is read as an operator. (One with a named component, `(x : A) × B`, binds its name to the end of the
/// run of terms that it stands in, and keeps its parentheses wherever it is an operand or a domain.)
fn operator_written(term: &Term, mut id: NodeId, syntax: Syntax) -> Option<Operator> {
    loop {
        // (asked of each node that is come to: what is written for a node may be in operator form though the node is not)
        if let Some(operator) = term.operator(syntax, id) {
            return Some(operator);
        }
        if let Node::Times(parts) = term.node(id)
            && syntax == Syntax::Surface
            && parts.iter().all(|(name, _)| name.is_none())
        {
            let fixity = Fixity {
                assoc: Assoc::Right,
                level: TIMES_LEVEL,
            };
            return Some(Operator::named("◌×◌", Some(fixity)));
        }
        id = written_for(term, id, syntax)?;
    }
}

/// How many bytes the labels of a chain of projections take at most in one word, with their dots.
const LONGEST_CHAIN: usize = 64;

/// The labels that stand in one word at the end of a chain of projections: how many bytes they take.
#[derive(Clone, Copy, Default)]
pub struct Chain(usize);

impl Chain {
    /// The chain with `label` behind it, and whether what stands before the label is put in parentheses first. It is where the word would grow too long, so that a line can
    /// be broken before the closing one.
    pub fn then(self, label: &str) -> (Chain, bool) {
        let own = 1 + label.len();
        let anew = self.0 > 0 && self.0 + own > LONGEST_CHAIN;
        let before = if anew { 0 } else { self.0 };
        (Chain(before + own), anew)
    }
}

/// The chain of projections that the surface syntax writes for the projection `id`, the innermost first. With each: whether what stands before its dot is put in parentheses
/// ([`Chain::then`]).
fn chain_of(term: &Term, mut id: NodeId) -> Vec<(NodeId, bool)> {
    let mut chain = Vec::new();
    while let Node::Proj(u, f) = term.node(id)
        && term.opened_as(Syntax::Surface, id).is_none()
    {
        chain.push((id, f));
        id = before_the_dot(term, *u);
    }
    let mut word = Chain::default();
    let settled = chain.into_iter().rev().map(|(id, label)| {
        let anew;
        (word, anew) = word.then(label);
        (id, anew)
    });
    settled.collect()
}

/// The node that the surface syntax writes where `id` stands.
fn before_the_dot(term: &Term, mut id: NodeId) -> NodeId {
    let syntax = Syntax::Surface;
    let by_a_name =
        |id| matches!(term.node(id), Node::Proj(..)) && term.opened_as(syntax, id).is_some();
    while !(term.is_infix(syntax, id) || by_a_name(id))
        && let Some(written) = written_for(term, id, syntax)
    {
        id = written;
    }
    id
}

/// Whether one of the names `lent`, which a host has put behind others, is `head.label` or goes on from it: a reader takes that before a field.
pub fn is_lent_behind<'n>(
    mut lent: impl Iterator<Item = &'n str>,
    head: &str,
    label: &str,
) -> bool {
    lent.any(|name| {
        let behind = name.strip_prefix(head).and_then(|it| it.strip_prefix('.'));
        (behind.and_then(|it| it.strip_prefix(label)))
            .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
    })
}

/// Whether the surface language reads `.label` right behind what is written for `id` as a projection from it. If not, `id` stands in parentheses.
fn takes_the_dot(term: &Term, id: NodeId, label: &str) -> bool {
    let (syntax, id) = (Syntax::Surface, before_the_dot(term, id));
    let free = |name: &str| !is_lent_behind(term.lent.iter().map(|it| &**it), name, label);
    let r = match term.node(id) {
        Node::Proj(..) => return term.opened_as(syntax, id).is_none_or(free),
        Node::Rec(_) => return term.is_a_tuple(id),
        Node::Var(_, r) => r,
        Node::Def(Item::Known(r), ls) if heard(syntax, term, id, ls).is_empty() => r,
        _ => return false,
    };
    // (a part of an operator's name has its parentheses)
    (r.a_part && r.mark(None, &term.home.mounts).is_none())
        || (term.values.binary_search(&id).is_ok() && free(&r.text()))
}

/// Whether the labels are `0`, `1`, …, two at least.
fn is_a_tuple(fields: &[(std::sync::Arc<str>, NodeId)]) -> bool {
    fields.len() >= 2 && (fields.iter().enumerate()).all(|(k, (f, _))| **f == *k.to_string())
}

/// Whether the value at `v` is the field `label` of a variable or of a path of fields from one: that path's node.
fn kept_from(nodes: &[Node], (label, v): &(std::sync::Arc<str>, NodeId)) -> Option<NodeId> {
    let Node::Proj(base, f) = &nodes[v.0 as usize] else {
        return None;
    };
    let mut root = *base;
    while let Node::Proj(of, _) = &nodes[root.0 as usize] {
        root = *of;
    }
    (f == label && matches!(nodes[root.0 as usize], Node::Var(..))).then_some(*base)
}

fn one_path(nodes: &[Node], mut a: NodeId, mut b: NodeId) -> bool {
    loop {
        match (&nodes[a.0 as usize], &nodes[b.0 as usize]) {
            (Node::Proj(x, f), Node::Proj(y, g)) if f == g => (a, b) = (*x, *y),
            (Node::Var(i, _), Node::Var(j, _)) => return i == j,
            _ => return false,
        }
    }
}

/// The value from which a literal that is no tuple keeps the most fields, two at least and not all: the first such field's number, and the value's node there.
pub(crate) fn built_from(
    nodes: &[Node],
    fields: &[(std::sync::Arc<str>, NodeId)],
) -> Option<(usize, NodeId)> {
    let bases: Vec<Option<NodeId>> = fields.iter().map(|it| kept_from(nodes, it)).collect();
    let kept = |base: NodeId| (bases.iter().flatten()).filter(move |b| one_path(nodes, base, **b));
    let (k, base) = (bases.iter().enumerate().rev())
        .filter_map(|(k, base)| Some((k, (*base)?)))
        .max_by_key(|(_, base)| kept(*base).count())?;
    ((2..fields.len()).contains(&kept(base).count()) && !is_a_tuple(fields)).then_some((k, base))
}

/// Whether the component `id` of a product stands bare: it is in operator form, and binds tighter than `×`. (A product that is a
/// component stays in parentheses: `A × (B × C)` and `A × B × C` are different types.)
fn bare_in_a_product(term: &Term, id: NodeId, syntax: Syntax) -> bool {
    operator_written(term, id, syntax).is_some_and(|its| {
        (!its.leads && !its.trails) || its.fixity.is_some_and(|f| f.level > TIMES_LEVEL)
    })
}

/// What the copier tells of an eliminator that is applied up to its scrutinee: how many parameters come before the motives, how many
/// motives there are (one for each type of a `mutual` block), the constructors in the order of their methods, and how many indices come before the scrutinee.
/// `alone`: where nothing is computed at the other types of the block, the one motive and the cases that are written, by their places among
/// `motives` and `cases`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElimShape {
    pub parameters: usize,
    pub motives: usize,
    pub cases: Vec<ElimCase>,
    pub indices: usize,
    pub alone: Option<(usize, Vec<usize>)>,
}

impl ElimShape {
    /// The cases that are written, each with its place among `cases`: all, or in the short form those of the eliminated type.
    fn written_cases(&self) -> impl Iterator<Item = (usize, &ElimCase)> {
        let own = self.alone.as_ref().map(|(_, own)| own);
        (self.cases.iter().enumerate()).filter(move |(k, _)| own.is_none_or(|own| own.contains(k)))
    }
}

/// A constructor as a case names it, and what the case's pattern names, in order: what its method binds, and then [`CaseBinder::Applied`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElimCase {
    pub constructor: Item,
    pub binders: Vec<CaseBinder>,
}

/// The name of an implicit position, and whether its brackets are `⦃ ⦄` and not `{ }`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImplicitName {
    pub name: std::sync::Arc<str>,
    pub instance: bool,
}

impl ImplicitName {
    /// The position is declared `{_ : A}`: no text can bind it or give its argument, and antt takes such a binder only where `A` has one value.
    pub(crate) fn has_no_name(&self) -> bool {
        !self.instance && &*self.name == "_"
    }
}

/// A position in braces.
impl From<&str> for ImplicitName {
    fn from(name: &str) -> ImplicitName {
        ImplicitName {
            name: name.into(),
            instance: false,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CaseBinder {
    /// a field: for an implicit one the name by which a pattern gives it, `{n = k}`
    Field(Option<ImplicitName>),
    /// the hypothesis of the recursive field before it, and whether the body mentions it: `(x → h)` if so
    Hypothesis(bool),
    Dimension,
    /// a dimension that the method does not bind, because it is a path, not an abstraction: the name that the pattern gives it. The case's body is
    /// written applied to it, `merid a i ↦ p a i`. Such binders come last
    Applied(std::sync::Arc<str>),
}

/// [`Term::elim_written`]'s answer: each case with its binders' names and its body.
struct ElimWritten<'t> {
    motives: Vec<NodeId>,
    cases: Vec<(&'t ElimCase, Vec<&'t str>, NodeId)>,
    scrutinee: NodeId,
}

fn prec(term: &Term, id: NodeId, syntax: Syntax) -> Prec {
    // (a node binds as what is written for it does)
    let mut id = id;
    loop {
        if term.is_infix(syntax, id) {
            return Prec::Op;
        }
        match written_for(term, id, syntax) {
            Some(written) => id = written,
            None => break,
        }
    }
    if term.elim_written(syntax, id).is_some() {
        return Prec::Binder;
    }
    match term.node(id) {
        Node::Implicit(..) => Prec::Atom,
        Node::Times(_) => Prec::Times,
        Node::Rec(_) if term.is_quiet(syntax, id) => Prec::App,
        Node::Var(..) | Node::Unbound(_) | Node::RecTy(_) | Node::Rec(_) | Node::Meta(_) => {
            Prec::Atom
        }
        Node::Written(text) if !text.contains(char::is_whitespace) => Prec::Atom,
        // (what the text is, is not known: it may be an application, an operator applied, a λ)
        Node::Written(_) => Prec::Binder,
        Node::Def(_, ls) | Node::PathCon(_, ls) if heard(syntax, term, id, ls).is_empty() => {
            Prec::Atom
        }
        Node::DataTy(_, ls) | Node::RecordTy(_, ls) if ls.is_empty() => Prec::Atom,
        Node::Con(_, args) if args.iter().all(|a| is_told(term, *a, syntax)) => Prec::Atom,
        Node::Lit(_) | Node::TooLong(_) | Node::Numeral(..) | Node::Cut | Node::Uncopied => {
            Prec::Atom
        }
        Node::Proj(..) if syntax == Syntax::Surface => Prec::Atom,
        Node::Proj(..) => Prec::Proj,
        Node::Lam(..) | Node::Let(..) | Node::Pi(..) | Node::ImplicitPi(..) => Prec::Binder,
        Node::The(..) if syntax == Syntax::Surface => Prec::Binder,
        Node::Univalence("vin", _) if term.let_name(syntax, id).is_some() => Prec::Binder,
        Node::HCom(..) if term.let_name(syntax, id).is_some() && !term.is_quiet(syntax, id) => {
            Prec::Binder
        }
        // (a pair has its own parentheses)
        Node::Box(..) if term.is_quiet(syntax, id) => Prec::Atom,
        Node::Box(..) if term.let_name(syntax, id).is_some() => Prec::Binder,
        // (After anything else in a run of terms the surface language reads a system as a boundary of what stands before it. So a
        // system that is no such boundary stands in parentheses wherever it does not start a run: as an argument, after a `×`.)
        Node::Sys(_) if syntax == Syntax::Surface => Prec::Binder,
        Node::CofTop | Node::CofBot if syntax == Syntax::Surface => Prec::Eqn,
        Node::IType
        | Node::I0
        | Node::I1
        | Node::CofType
        | Node::CofTop
        | Node::CofBot
        | Node::Prf
        | Node::PrfType(_)
        | Node::Sys(_)
        | Node::Bind(..) => Prec::Atom,
        Node::CofOr(..) => Prec::Or,
        Node::CofAnd(..) => Prec::And,
        Node::CofEq(..) => Prec::Eqn,
        Node::ILam(..) | Node::CLam(..) | Node::LamP(..) | Node::ExtLam(..) => Prec::Binder,
        Node::Ext(_, _, sys) if as_written(term, *sys, syntax) => Prec::Binder,
        Node::Path(Some(_), ..) if syntax == Syntax::Surface => Prec::Binder,
        Node::SubTy(..) if term.is_quiet(syntax, id) => Prec::Binder,
        _ => Prec::App,
    }
}

/// `term` in the core text format, its names written through `names` and a field's name, where the field is
/// declared, given or projected, through `labels` (`None`: as they are). It does not recurse, so a
/// term of any depth is safe. A term copied with `Copier::with_output_cap(bytes)` is cut at `bytes`, and the
/// text then ends in `crate::print::CUT_MARKER`.
pub fn layout(term: &Term, names: Option<NameWriter>, labels: Option<NameWriter>) -> String {
    lay_out(Syntax::Core, term, names, labels, None, None, None)
}

/// [`layout`] for a reader of `syntax`.
pub fn layout_as(
    syntax: Syntax,
    term: &Term,
    names: Option<NameWriter>,
    labels: Option<NameWriter>,
) -> String {
    lay_out(syntax, term, names, labels, None, None, None)
}

/// [`layout_as`]'s text, and where it names what the term refers to: for each variable, definition, constructor,
/// data type, record type and eliminator in the text, in the text's order, the node and the bytes of the text
/// at which its name is written (a constructor written by its sort: `X.c` whole). Binders and labels are not
/// among them.
pub fn layout_noting_names(
    syntax: Syntax,
    term: &Term,
    names: Option<NameWriter>,
    labels: Option<NameWriter>,
) -> (String, Vec<(NodeId, std::ops::Range<usize>)>) {
    let mut noted = Vec::new();
    let text = lay_out(syntax, term, names, labels, Some(&mut noted), None, None);
    (text, noted)
}

/// [`layout_as`]'s text, and the bytes of each node that the text writes whole, without the parentheses around it. So a run of
/// bytes that is none of these is no part of the term, though it may read like one: `g x` in `f g x`.
pub fn layout_noting_parts(
    syntax: Syntax,
    term: &Term,
    names: Option<NameWriter>,
    labels: Option<NameWriter>,
) -> (String, Vec<std::ops::Range<usize>>) {
    let mut parts = Vec::new();
    let text = lay_out(syntax, term, names, labels, None, Some(&mut parts), None);
    let whole = parts.into_iter().filter(|(_, at)| at.end != usize::MAX);
    (text, whole.map(|(_, at)| at).collect())
}

/// The variables that `term`'s text on one line shows, bound in it or not, by the names that it shows them by: each once, in the order of the text. It
/// goes by the nodes that are written: what stands only in an implicit argument that the surface syntax leaves out, or after a cut, is not counted.
pub fn variables_shown(syntax: Syntax, term: &Term) -> Vec<String> {
    let mut parts = Vec::new();
    lay_out(syntax, term, None, None, None, Some(&mut parts), None);
    let mut found: Vec<(usize, &str)> = (parts.iter())
        .filter_map(|(id, at)| match &term.nodes[id.0 as usize] {
            Node::Var(_, r) => Some((at.start, &*r.name)),
            _ => None,
        })
        .collect();
    found.sort_unstable();
    let mut met = std::collections::BTreeSet::new();
    found.retain(|(_, name)| met.insert(*name));
    found
        .into_iter()
        .map(|(_, name)| name.to_string())
        .collect()
}

/// Whether `term`'s text in the surface syntax is cut, or shows a mark or a variable of the context whose level is `unwritable`. (The mark of a fold does not count.)
pub(crate) fn shows_a_hindrance(term: &Term, unwritable: &dyn Fn(usize) -> bool) -> bool {
    let (mut parts, syntax) = (Vec::new(), Syntax::Surface);
    let text = lay_out(syntax, term, None, None, None, Some(&mut parts), None);
    let of = &term.of_the_context;
    let level = |id| Some(of[of.binary_search_by_key(id, |it| it.0).ok()?].1 as usize);
    text.ends_with(crate::print::CUT_MARKER)
        || text.matches('‹').count() > text.matches(ENDS_A_FOLD).count()
        || (parts.iter().filter_map(|it| level(&it.0))).any(unwritable)
}

/// The whole names of the definitions and declared types whose names `term`'s text in the surface syntax shows.
pub fn items_shown(term: &Term) -> impl Iterator<Item = &str> {
    let (mut names, syntax) = (Vec::new(), Syntax::Surface);
    lay_out(syntax, term, None, None, Some(&mut names), None, None);
    names.into_iter().filter_map(|(id, _)| match term.node(id) {
        Node::Def(Item::Known(r), _) | Node::DataTy(r, _) | Node::RecordTy(r, _) => Some(&*r.name),
        _ => None,
    })
}

/// The chains of projections from a variable of the context that `term`'s text in the surface syntax shows, as far as the text goes: the variable's level, and the labels that are
/// written. Each once, in the order of the text; the beginning of a chain only if it also stands alone. Like [`variables_shown`] it goes by the nodes that are written.
pub fn projections_shown(term: &Term) -> Vec<(u32, Vec<String>)> {
    let mut parts = Vec::new();
    lay_out(
        Syntax::Surface,
        term,
        None,
        None,
        None,
        Some(&mut parts),
        None,
    );
    parts.sort_by_key(|(_, at)| at.start);
    let level = |id: NodeId| {
        let at = term.of_the_context.binary_search_by_key(&id, |(id, _)| *id);
        at.ok().map(|at| term.of_the_context[at].1)
    };
    let mut projected_from = std::collections::BTreeSet::new();
    for (id, _) in &parts {
        if let Node::Proj(of, _) = term.node(*id)
            && before_the_dot(term, *id) == *id
        {
            projected_from.insert(before_the_dot(term, *of));
        }
    }
    let (mut found, mut met) = (Vec::new(), std::collections::BTreeSet::new());
    for (id, _) in parts.iter().filter(|(id, _)| !projected_from.contains(id)) {
        let (mut head, mut labels) = (*id, Vec::new());
        while let Node::Proj(of, label) = term.node(head)
            && before_the_dot(term, head) == head
            && term.opened_as(Syntax::Surface, head).is_none()
        {
            labels.push(label.to_string());
            head = before_the_dot(term, *of);
        }
        labels.reverse();
        if !labels.is_empty()
            && let Some(level) = level(head)
            && met.insert((level, labels.clone()))
        {
            found.push((level, labels));
        }
    }
    found
}

/// `term`, without the `let`s whose value is a metavariable with its spine, or whose type is written `_`, and whose variable the surface's text does not show. antt reads a metavariable as a blank, and only
/// what the text says of the variable decides it. A variable is not shown if it stands only in parts that are left out: an implicit argument that another
/// argument tells, or the type of such a `let`. Of a `let` that stays, a type that holds a mark, or a name that antt made (with an `@`), is written `_`, unless the variable is applied, projected from or eliminated.
pub(crate) fn without_the_lets_that_show_no_variable(mut term: Term) -> Term {
    let of_a_blank = |id: NodeId| {
        let Node::Let(x, ty, value, body) = term.node(id) else {
            return None;
        };
        let mut head = *value;
        while let Node::App(f, _) | Node::ExtApp(f, _) | Node::Proj(f, _) | Node::OutS(f) =
            term.node(head)
        {
            head = *f;
        }
        (matches!(term.node(head), Node::Meta(m) if *m != LEFT_OUT)
            || matches!(term.node(*ty), Node::Written(it) if &**it == "_"))
        .then_some((x, *ty, *value, *body))
    };
    if !(0..term.nodes.len()).any(|id| of_a_blank(NodeId(id as u32)).is_some()) {
        return term;
    }
    let mut parts = Vec::new();
    let text = lay_out(
        Syntax::Surface,
        &term,
        None,
        None,
        None,
        Some(&mut parts),
        None,
    );
    // (of a text that is cut it is not known what the rest shows)
    if text.ends_with(crate::print::CUT_MARKER) {
        return term;
    }
    let laid_out: std::collections::BTreeMap<_, _> = parts.into_iter().collect();
    let mut shown: std::collections::BTreeMap<NodeId, usize> = (laid_out.iter())
        .filter(|(id, _)| matches!(term.node(**id), Node::Var(..)))
        .map(|(id, at)| (*id, at.start))
        .collect();
    let (mut left_out, mut untyped) = (Vec::new(), Vec::new());
    // (A node is made after its parts, so a `let` in another's body comes first, and the body's nodes are those after the value's. Nothing in the scope of a binder hides its name.)
    for id in laid_out.keys() {
        let Some((x, ty, value, body)) = of_a_blank(*id) else {
            continue;
        };
        let is_x = |id: &NodeId| matches!(term.node(*id), Node::Var(_, named) if named.name == *x);
        let (Some(of_ty), Some(of_value)) = (laid_out.get(&ty), laid_out.get(&value)) else {
            continue;
        };
        let needs_its_type = |id: u32| match term.node(NodeId(id)) {
            Node::App(f, u) if is_x(u) && !is_x(f) => {
                let heads = |f: &NodeId| match term.node(*f) {
                    Node::App(g, _) => Some(*g),
                    _ => None,
                };
                let head = std::iter::successors(Some(*f), heads).last();
                head.is_some_and(|it| matches!(term.node(it), Node::Elim(..)))
            }
            Node::App(f, _) | Node::ExtApp(f, _) | Node::Proj(f, _) | Node::OutS(f) => is_x(f),
            _ => false,
        };
        // (the last node that is no longer written, and where its text ends)
        let (last, end) = if !shown.range(value..=body).any(|(id, _)| is_x(id)) {
            left_out.push(*id);
            (value, of_value.end)
        } else if text[of_ty.clone()].contains(['‹', '@'])
            && !(value.0 + 1..=body.0).any(needs_its_type)
        {
            untyped.push(*id);
            (ty, of_ty.end)
        } else {
            continue;
        };
        let with_it: Vec<NodeId> = (shown.range(..=last).rev())
            .take_while(|(_, at)| (of_ty.start..end).contains(at))
            .map(|(id, _)| *id)
            .collect();
        with_it.iter().for_each(|id| _ = shown.remove(id));
    }
    for id in untyped {
        let blank = NodeId(term.nodes.len() as u32);
        if let Node::Let(_, ty, ..) = &mut term.nodes[id.0 as usize] {
            let as_it_is = std::mem::replace(ty, NodeId(blank.0 + 1));
            (term.nodes).extend([Node::Written("_".into()), Node::Parted(blank, as_it_is)]);
        }
    }
    term.quiet.extend(left_out);
    term.quiet.sort_unstable();
    term
}

fn lay_out(
    syntax: Syntax,
    term: &Term,
    names: Option<NameWriter>,
    labels: Option<NameWriter>,
    mut noted: Option<&mut Vec<(NodeId, std::ops::Range<usize>)>>,
    mut parts: Option<&mut Vec<(NodeId, std::ops::Range<usize>)>>,
    mut joints: Option<&mut Vec<(usize, Note)>>,
) -> String {
    // (only a capped text is cut, and only the surface syntax leaves anything out)
    let mut leaves = match (term.cap, syntax) {
        (Some(_), Syntax::Surface) => Leaves::of(term),
        _ => Leaves::none(),
    };
    let (noting, parting) = (noted.as_deref_mut(), parts.as_deref_mut());
    let jointing = joints.as_deref_mut();
    let (mut text, cut) = lay_out_once(
        syntax,
        term,
        names,
        labels,
        noting,
        parting,
        jointing,
        &mut leaves,
    );
    // An implicit argument or a level group is left out on the strength of an argument that is printed after it, and the cut may have
    // taken that one away. So the LEAF in which a text is cut is printed in full, operators prefix.
    // The leaves before it are shown whole, and read as they would in the whole text.
    let left_out = |node: &Node| matches!(node, Node::Implicit(_, _, true));
    let any_left_out = (term.quiet.iter()).any(|id| !term.is_read_in_one_spelling(*id))
        || !term.infix.is_empty()
        || !term.opened.is_empty()
        || term.nodes.iter().any(left_out);
    if !(cut && syntax == Syntax::Surface && any_left_out) {
        return text;
    }
    let mut again = |written: &Term, leaves: &mut Leaves| {
        if let Some(noted) = noted.as_deref_mut() {
            noted.clear();
        }
        if let Some(parts) = parts.as_deref_mut() {
            parts.clear();
        }
        if let Some(joints) = joints.as_deref_mut() {
            joints.clear();
        }
        let (noting, parting) = (noted.as_deref_mut(), parts.as_deref_mut());
        let jointing = joints.as_deref_mut();
        lay_out_once(
            syntax, written, names, labels, noting, parting, jointing, leaves,
        )
    };
    if !leaves.in_order() {
        return again(&term.with_every_implicit_written(), &mut leaves).0;
    }
    let mut written = term.clone();
    // (Written in full a leaf is nearly always longer, and the cut stays in it. An opened name can be longer than its projection, so the cut can move on
    // into the next leaf: that one is then written in full too.)
    loop {
        let shown = text.len() - crate::print::CUT_MARKER.len() - 1;
        let mut changed = false;
        for k in leaves.cut_short(shown) {
            let after = k.checked_sub(1).map(|before| leaves.roots[before]);
            changed |= written.write_in_full(after, leaves.roots[k]);
        }
        if !changed {
            return text;
        }
        leaves.written.fill((false, None));
        let (next, cut) = again(&written, &mut leaves);
        if !cut {
            return next;
        }
        text = next;
    }
}

/// How much room a display by shape has ([`lines_by_shape`]): how many lines, and how many bytes a line, its indentation among them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Room {
    pub lines: usize,
    pub width: usize,
    /// the most bytes that the lines take together, each with a line break and a margin of four columns
    pub bytes: usize,
}

/// What a display by shape writes for a part that it leaves out.
pub const LEFT_OUT_OF_A_SHAPE: &str = "…";

/// How the mark ends that stands for the arguments which are passed on to an item, `‹g..›` (`Copier::folding_what_is_passed_on`).
pub const ENDS_A_FOLD: &str = "..›";

/// [`lines_by_shape`]'s answer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ByShape {
    pub lines: Vec<String>,
    /// Nothing is left out, here or by whoever made the term. The lines are then the type's text with line breaks in it.
    pub whole: bool,
    /// The variables that the type's text on one line shows, bound in it or not, by the names that it shows them by: each once, in the order of the text. (A line
    /// that is cut for width, or rule 7, may then have left one out.) For whoever knows which of them can be written where the term is shown
    pub variables: Vec<String>,
    /// The items that that text shows in a mark, such as `‹private lib.M.f›` or `‹out of reach lib.M.f›`, because no text can name them where the term is shown
    /// ([`Ref::mark`]): each mark as it is written, once, in the order of the text. A text that holds one does not read back
    pub in_marks: Vec<String>,
}

/// A type laid out BY THE SHAPE OF ITS PROOFS: a line for each thing that a proof of it supplies or is given. The rules, with what is left out where
/// `room` is too small, are in the code below. At most `room.lines` lines, if that is two or more, and at most `room.bytes` bytes.
///
/// `None`: there is nothing to lay out. The type is no function type and no product (or it is a function type whose codomain stands in brackets, or to
/// whose codomain the text does not come), and its text fits a line, or cannot be broken over the room's lines with nothing left out.
pub fn lines_by_shape(
    syntax: Syntax,
    term: &Term,
    names: Option<NameWriter>,
    labels: Option<NameWriter>,
    room: Room,
) -> Option<ByShape> {
    let (mut parts, mut notes) = (Vec::new(), Vec::new());
    let text = lay_out(
        syntax,
        term,
        names,
        labels,
        None,
        Some(&mut parts),
        Some(&mut notes),
    );
    let mut at = vec![None; term.nodes.len()];
    for (id, range) in parts {
        at[id.0 as usize] = Some((range.start, range.end));
    }
    let shape = Shape {
        term,
        text: &text,
        at,
        notes,
        room,
    };
    // (a type that is no function type and no product is one line, which is broken if it is too wide)
    let shapeless = !shape.is_laid_out(term.root);
    if shapeless && text.len() <= room.width {
        return None;
    }
    // (Further means more lines. At most `room.lines` runs, each of which stops when it has too many lines.)
    let mut best = shape.as_far_as(0);
    for far in 1..=room.lines {
        let next = shape.as_far_as(far);
        if next.lines.len() > room.lines || bytes_of(&next.lines) > room.bytes {
            break;
        }
        let all = !next.stopped;
        best = next;
        if all {
            break;
        }
    }
    shape.break_what_was_cut(&mut best);
    // (one line that is cut for width shows less than the form on one line, which is cut by the cap alone)
    if shapeless && !best.whole {
        return None;
    }
    let left_out =
        |node: &Node| matches!(node, Node::Cut | Node::TooLong(_) | Node::Meta(LEFT_OUT));
    // A display that leaves something out gives way to the whole text, filled, if the text leaves nothing out and fits the room so.
    if !best.whole
        && !term.nodes.iter().any(left_out)
        && !text.ends_with(crate::print::CUT_MARKER)
        && !text.contains(NOT_REACHED)
        && let Some(lines) = shape.all_filled((0, 0))
    {
        (best.lines, best.whole) = (lines, true);
    }
    // What the text shows, by the NODES that were written. An implicit argument that the surface syntax leaves out is none of them, so what stands only in
    // one is not counted. Not by the text: a name may hold `‹`.
    let mark_of = |item: &Item| match item {
        Item::Known(r) | Item::BySort(r, _) => r.mark(names, &term.home.mounts),
        Item::Lost(_) => None,
    };
    // (where in the text, and what)
    type Found = Vec<(usize, String)>;
    let (mut variables, mut in_marks): (Found, Found) = Default::default();
    for (id, _, field) in &term.marked_fields {
        let by_its_label = matches!(term.node(*id), Node::Rec(_))
            || (!term.is_quiet(syntax, *id) && term.opened_as(syntax, *id).is_none());
        if let (Some((from, _)), true) = (shape.at[id.0 as usize], by_its_label) {
            in_marks.extend(
                field
                    .mark(names, &term.home.mounts)
                    .map(|mark| (from, mark)),
            );
        }
    }
    for (node, at) in term.nodes.iter().zip(&shape.at) {
        let Some((from, _)) = at else { continue };
        match node {
            Node::Var(_, r) => variables.push((*from, r.name.to_string())),
            Node::Def(item, _) | Node::PathCon(item, _) | Node::Con(item, _) => {
                in_marks.extend(mark_of(item).map(|mark| (*from, mark)));
            }
            Node::DataTy(r, _) | Node::RecordTy(r, _) | Node::Elim(r, _) => {
                in_marks.extend(r.mark(names, &term.home.mounts).map(|mark| (*from, mark)));
            }
            _ => {}
        }
    }
    // (the constructors that the cases of a written `elim` name stand in no node)
    for (id, written) in &term.elims {
        let Some((from, _)) = shape.at[id.0 as usize] else {
            continue;
        };
        let marks = written
            .written_cases()
            .filter_map(|(_, case)| mark_of(&case.constructor));
        in_marks.extend(marks.map(|mark| (from, mark)));
    }
    // (each once, in the order of the text)
    let once = |mut found: Found| {
        found.sort();
        let mut met = std::collections::BTreeSet::new();
        found.retain(|(_, name)| met.insert(name.clone()));
        found.into_iter().map(|(_, name)| name).collect::<Vec<_>>()
    };
    Some(ByShape {
        whole: best.whole
            && !term.nodes.iter().any(left_out)
            && !text.ends_with(crate::print::CUT_MARKER),
        lines: best.lines,
        variables: once(variables),
        in_marks: once(in_marks),
    })
}

/// A term's whole text FILLED: as many words on a line as fit the room's width, every line but the first two columns in. The lines are the text with line breaks in
/// it. It is for a text that stands under or beside a goal's own form, and is to take few lines. `(lead, tail)`: how many bytes the caller writes before the first line on that
/// line, and after the last. `None` if something is left out of the text, here or by whoever made the term, if a word is wider than a line, or if the lines take
/// more than the room has.
pub fn lines_filled(
    syntax: Syntax,
    term: &Term,
    names: Option<NameWriter>,
    labels: Option<NameWriter>,
    room: Room,
    (lead, tail): (usize, usize),
) -> Option<Vec<String>> {
    let mut notes = Vec::new();
    let text = lay_out(syntax, term, names, labels, None, None, Some(&mut notes));
    let left_out =
        |node: &Node| matches!(node, Node::Cut | Node::TooLong(_) | Node::Meta(LEFT_OUT));
    if term.nodes.iter().any(left_out)
        || text.ends_with(crate::print::CUT_MARKER)
        || text.contains(NOT_REACHED)
    {
        return None;
    }
    let shape = Shape {
        term,
        text: &text,
        at: vec![None; term.nodes.len()],
        notes,
        room,
    };
    shape.all_filled((lead, tail))
}

/// How many bytes `lines` take of a [`Room`].
fn bytes_of(lines: &[String]) -> usize {
    lines.iter().map(|line| line.len() + 5).sum()
}

/// In [`Shape::at`]: the text was cut before the node's end.
const CUT_WITHIN: usize = usize::MAX;

/// A term with its text on one line, and where in that text each node stands (without the brackets around it).
struct Shape<'t> {
    term: &'t Term,
    text: &'t str,
    /// (from, to); `to` is [`CUT_WITHIN`] for a node that the text begins and does not end; nothing for one that it does not come to
    at: Vec<Option<(usize, usize)>>,
    /// what the writer noted for the breaker of lines, in the order of the text
    notes: Vec<(usize, Note)>,
    room: Room,
}

/// A line of a display that was cut for width, and whose text stands in [`Shape::text`]: it may be broken instead ([`Shape::break_what_was_cut`]).
struct CutLine {
    /// which line
    line: usize,
    /// where its text stands, whole
    text: (usize, usize),
    /// how many bytes of the line stand before the text, and at which column the text begins
    before: (usize, usize),
    /// how many bytes the cut text has
    shown: usize,
}

/// A part of a product.
enum Part<'t> {
    /// as it is written, with its name and its brackets; and its node, if it has no name
    Whole(&'t str, Option<NodeId>),
    /// the text is cut within it, and it has no name: its node, and what there is of it
    Begun(NodeId, &'t str),
    /// the text is cut within it, and it has a name: what there is of it, from its opening bracket on
    CutShort(&'t str),
    /// the text is cut before it
    Lost,
}

/// The lines of one run of [`Shape::as_far_as`].
struct Laid {
    lines: Vec<String>,
    whole: bool,
    /// something lay too far to be shown
    stopped: bool,
    /// how many brackets of the layout's own are open
    open: usize,
    /// the line that ends in closing brackets of the layout's own, if the last one does
    closed: Option<usize>,
    /// the lines that were cut for width
    cut: Vec<CutLine>,
}

const ARROW: &str = " → ";
const TIMES: &str = " × ";

/// What stands in a text for a part that a read-back did not reach within its steps.
pub const NOT_REACHED: &str = "…[not reached]";

/// The most bytes that a line of a display keeps free for closing brackets of the layout's own.
const FOR_CLOSERS: usize = 40;

/// From this column on, what follows a run of arrows stands in the run's own column.
const FURTHEST_IN: usize = 96;

impl Shape<'_> {
    fn start(&self, id: NodeId) -> Option<usize> {
        self.at[id.0 as usize].map(|(from, _)| from)
    }

    /// The text of a node that is written whole.
    fn whole(&self, id: NodeId) -> Option<&str> {
        let (from, to) = self.at[id.0 as usize].filter(|(_, to)| *to != CUT_WITHIN)?;
        Some(&self.text[from..to])
    }

    /// A function type's domain as it is written, binder and brackets and all, and its codomain: if the text comes to the codomain, and that
    /// stands bare behind the arrow.
    fn arrow(&self, id: NodeId) -> Option<(&str, NodeId)> {
        let (Node::Pi(_, _, b) | Node::ImplicitPi(_, _, b)) = self.term.node(id) else {
            return None;
        };
        let domain = self.text[self.start(id)?..self.start(*b)?].strip_suffix(ARROW)?;
        Some((domain, *b))
    }

    /// A product's parts, as far as the text comes.
    fn product(&self, id: NodeId) -> Option<Vec<Part<'_>>> {
        let Node::Times(parts) = self.term.node(id) else {
            return None;
        };
        let mut from = self.start(id)?;
        let mut out = Vec::with_capacity(parts.len());
        for (name, a) in parts {
            match self.at[a.0 as usize] {
                Some((_, CUT_WITHIN)) if name.is_none() => {
                    let rest = self.text[from..].trim_end_matches(crate::print::CUT_MARKER);
                    out.push(Part::Begun(*a, rest.trim_end()));
                }
                // (what stands before the part's own text is `(` or `(x : `, and then a `)` stands after it, unless the text is cut just there)
                Some((start, end))
                    if end != CUT_WITHIN
                        && (start == from || self.text[end..].starts_with(')')) =>
                {
                    let to = end + usize::from(start > from);
                    out.push(Part::Whole(
                        &self.text[from..to],
                        name.is_none().then_some(*a),
                    ));
                    from = to + TIMES.len();
                    continue;
                }
                // (so that a part that is longer than all that is printed still shows how it begins)
                Some((_, CUT_WITHIN)) => {
                    let rest = self.text[from..].trim_end_matches(crate::print::CUT_MARKER);
                    out.push(Part::CutShort(rest.trim_end()));
                }
                _ => out.push(Part::Lost),
            }
            break;
        }
        Some(out)
    }

    fn is_laid_out(&self, id: NodeId) -> bool {
        self.arrow(id).is_some() || self.product(id).is_some()
    }

    /// The display with all that lies at most `far` lines from the first: counted down each branch by itself.
    fn as_far_as(&self, far: usize) -> Laid {
        let mut laid = Laid {
            lines: Vec::new(),
            whole: true,
            stopped: false,
            open: 0,
            closed: None,
            cut: Vec::new(),
        };
        self.lay(&mut laid, self.term.root, (0, "", false), (0, far));
        laid
    }

    /// One line: `lead` at the column `indent`, then `text`, cut to the room, then `after`.
    fn line(&self, laid: &mut Laid, indent: usize, lead: &str, text: &str, after: &str) {
        // (the brackets that are open may all be closed on this line, as far as a line keeps room for them)
        let taken = indent + lead.len() + after.len() + (laid.open + 1).min(FOR_CLOSERS);
        // (however far in it stands, a line keeps room for some words)
        let room = self.room.width.saturating_sub(taken).max(40);
        // (what stands in one bracket from end to end; or, of a part that was cut short, behind its opening bracket, which nothing closes)
        let inner = in_one_bracket(text).filter(|_| text.len() > room);
        let inner = inner.or_else(|| {
            text.strip_prefix('(')
                .filter(|_| leaves_the_first_open(text))
        });
        let shown = match inner {
            // (a binder is kept: `(x : List (…))`, and not `(…)`)
            Some(inner) => format!("({})", cut_by_brackets(inner, room - 2)),
            None => cut_by_brackets(text, room).into_owned(),
        };
        // (a line that is cut for width alone may yet be broken: then nothing of it is left out)
        let from = (text.as_ptr() as usize).wrapping_sub(self.text.as_ptr() as usize);
        match shown.len() == text.len() {
            true => {}
            false
                if from <= self.text.len()
                    && self.text.get(from..from + text.len()) == Some(text) =>
            {
                laid.cut.push(CutLine {
                    line: laid.lines.len(),
                    text: (from, from + text.len()),
                    before: (indent + lead.len(), indent + lead.chars().count()),
                    shown: shown.len(),
                });
            }
            false => laid.whole = false,
        }
        laid.lines
            .push(format!("{:indent$}{lead}{shown}{after}", ""));
    }

    /// Breaks the lines that were cut for width over the lines that the display has left of its room, so that nothing of them is left out
    /// Each by its shape. If one of them is left too wide so, as a deep nest is by its closing brackets, or does not fit in what is left, or they
    /// take more than three times the bytes together that they take filled, all of them again, filled:
    /// as many words on a line as fit. A line that does not fit then either stays cut.
    fn break_what_was_cut(&self, laid: &mut Laid) {
        let (mut broken, mut all) = self.cut_lines_broken(laid, false);
        // (Also where they do fit by their shapes, and take more than three times the bytes so: a nest of some dozens stands each item further in, and most of it is blanks.)
        let bytes = |broken: &[(usize, Vec<String>)]| -> usize {
            broken.iter().map(|(_, lines)| bytes_of(lines)).sum()
        };
        if !laid.cut.is_empty() {
            let filled = self.cut_lines_broken(laid, true);
            if !all || (filled.1 && bytes(&broken) > 3 * bytes(&filled.0)) {
                (broken, all) = filled;
            }
        }
        laid.whole &= all;
        // (from the bottom, so that the numbers of the lines above stay)
        broken.sort_by_key(|(line, _)| std::cmp::Reverse(*line));
        for (line, written) in broken {
            laid.lines.splice(line..=line, written);
        }
        laid.cut.clear();
    }

    /// The whole text filled: as many words on a line as fit, every line but the first two columns in ([`Self::broken`]). `(lead, tail)`: how many bytes stand before
    /// the first line on that line, and after the last. `None` if that takes more than the room has, or a word is wider than a line.
    fn all_filled(&self, (lead, tail): (usize, usize)) -> Option<Vec<String>> {
        let mut lines = Vec::new();
        let whole = (0, self.text.len());
        if !self.broken(whole, (0, lead, tail), (self.room.lines, true), &mut lines) {
            return None;
        }
        let written: Vec<String> = (lines.iter())
            .map(|(column, text)| format!("{:column$}{text}", ""))
            .collect();
        (bytes_of(&written) <= self.room.bytes).then_some(written)
    }

    /// The lines of `laid` that were cut for width, each by its number with the lines that it is broken over, by its shape or `filled`; and whether that is all of
    /// them. The last line comes first, which is the conclusion, then the others from the top. A line whose broken form does not fit what those before it have
    /// left of the room is not among them.
    fn cut_lines_broken(&self, laid: &Laid, filled: bool) -> (Vec<(usize, Vec<String>)>, bool) {
        let mut left = self.room.lines.saturating_sub(laid.lines.len());
        let mut bytes_left = self.room.bytes.saturating_sub(bytes_of(&laid.lines));
        // (the last line but for those that hold closing brackets alone)
        let closers = |line: &String| line.bytes().all(|b| b == b')');
        let last = (laid.lines.iter().rposition(|line| !closers(line))).unwrap_or(0);
        let mut order: Vec<&CutLine> = laid.cut.iter().collect();
        order.sort_by_key(|cut| (cut.line != last, cut.line));
        let mut broken: Vec<(usize, Vec<String>)> = Vec::new();
        for cut in &order {
            let line = &laid.lines[cut.line];
            let (before, after) = (&line[..cut.before.0], &line[cut.before.0 + cut.shown..]);
            let mut lines = Vec::new();
            let place = (cut.before.1, cut.before.0 - cut.before.1, after.len());
            if !self.broken(cut.text, place, (left + 1, filled), &mut lines) {
                continue;
            }
            let mut written: Vec<String> = (lines.iter().enumerate())
                .map(|(k, (column, text))| match k {
                    0 => format!("{before}{text}"),
                    _ => format!("{:column$}{text}", ""),
                })
                .collect();
            written.last_mut().expect("a line").push_str(after);
            let more = bytes_of(&written).saturating_sub(line.len() + 5);
            if more > bytes_left {
                continue;
            }
            (left, bytes_left) = (left + 1 - lines.len(), bytes_left - more);
            broken.push((cut.line, written));
        }
        let all = broken.len() == order.len();
        (broken, all)
    }

    /// The text from `from` to `to`, a term or a run of terms, over lines of at most the room's width: onto `lines`, each with the column at which it
    /// begins. `(column, more, tail)`: at which column the first line's text begins, how many more bytes than columns stand before it, and how many bytes
    /// follow the last line's. The lines are broken by the one breaker
    /// ([`crate::lines`]), at the places that the writer noted: by the text's shape, or, if `filled`, with as many words on each line as fit. `false`: it takes
    /// more than `most` lines, or a line is still too wide. Then `lines` is of no use.
    fn broken(
        &self,
        (from, to): (usize, usize),
        (column, more, tail): (usize, usize, usize),
        (most, filled): (usize, bool),
        lines: &mut Vec<(usize, String)>,
    ) -> bool {
        use crate::lines::{Break, Joint, Lines, Style, Word};
        let text = &self.text[from..to];
        // The words: what stands between the spaces that lie in no string or escaped name. Each with the byte at which it begins. Where the text is filled, a
        // `)` behind another is a word too, with no space before it (`glued`): a deep nest ends in more of them than a line holds. So is one in a long chain of projections.
        let (mut words, mut begins): (Vec<Word>, Vec<usize>) = Default::default();
        let (mut glued, mut after_a_closer) = (Vec::new(), false);
        let (mut depth, mut quoting, mut open) = (0u32, Quoting::default(), Vec::new());
        let first = self.notes.partition_point(|(at, _)| *at < from);
        let mut notes = self.notes[first..]
            .iter()
            .take_while(|(at, _)| *at < to)
            .peekable();
        let mut begun = false;
        for (at, c) in text.char_indices() {
            let outside = quoting.is_outside(c);
            if c == ' ' && outside {
                (begun, after_a_closer) = (false, false);
                continue;
            }
            let in_a_chain = || {
                let noted = self.notes.partition_point(|(noted, _)| *noted < from + at);
                self.notes.get(noted) == Some(&(from + at, Note::May(Joint::Field)))
            };
            if filled && begun && outside && c == ')' && (after_a_closer || in_a_chain()) {
                words.push(Word {
                    width: 0,
                    before: Break::May(match after_a_closer {
                        true => Joint::Closer,
                        false => Joint::Field,
                    }),
                    depth: depth.saturating_sub(1),
                    closes_at: None,
                    item_start: false,
                });
                begins.push(at);
                glued.push(true);
            }
            after_a_closer = outside && c == ')';
            if !begun {
                begun = true;
                let mut word = Word {
                    width: 0,
                    before: Break::No,
                    depth,
                    closes_at: None,
                    item_start: false,
                };
                // (What is noted of a byte before this word's stands inside the word before: `([`. No line can be broken there. Such a list is none for the
                // breaker, but its closer is still its own.)
                while let Some((noted, note)) = notes.next_if(|(noted, _)| *noted <= from + at) {
                    match (note, *noted == from + at) {
                        (Note::Opens, at_a_word) => open.push(at_a_word.then_some(words.len())),
                        (Note::Closes, at_a_word) => {
                            // (a list with nothing in it is none either)
                            if let Some(opener) = open.pop().flatten().filter(|_| at_a_word)
                                && opener + 1 < words.len()
                            {
                                words[opener].closes_at = Some(words.len());
                            }
                            if at_a_word {
                                word.depth = depth.saturating_sub(1);
                            }
                        }
                        (_, false) => {}
                        (Note::May(joint), true) => word.before = Break::May(*joint),
                        (Note::Item, true) => word.item_start = true,
                    }
                }
                words.push(word);
                begins.push(at);
                glued.push(false);
            }
            match c {
                '(' | '{' | '⦃' | '[' if outside => depth += 1,
                ')' | '}' | '⦄' | ']' if outside => depth = depth.saturating_sub(1),
                _ => {}
            }
        }
        let space_after = |k: usize| usize::from(!glued.get(k + 1).is_some_and(|glued| *glued));
        let ends = |k: usize| (begins.get(k + 1)).map_or(text.len(), |next| next - space_after(k));
        for k in 0..words.len() {
            // (with the space after it, if there is one; behind the last stands what follows the text)
            let after = if k + 1 == words.len() {
                tail
            } else {
                space_after(k)
            };
            words[k].width = ends(k) - begins[k] + after + if k == 0 { more } else { 0 };
        }
        let style = Style {
            width: self.room.width,
            max_indent: self.room.width.saturating_sub(40),
            max_levels: 250,
            item: 2,
            piece: 2,
        };
        let mut fitted = Lines::new(&words, style, antt_terms::StackBudget::UNLIMITED);
        match filled {
            true => fitted.fill(column),
            false => fitted.fit(column),
        }
        if fitted.failed() {
            return false;
        }
        let mut k = 0;
        while k < words.len() {
            let line = fitted.of(k);
            let last = (k..words.len())
                .take_while(|j| fitted.of(*j) == line)
                .last()
                .unwrap_or(k);
            let margin = fitted.margin(line).unwrap_or(column);
            let written = &text[begins[k]..ends(last)];
            let tail = if last + 1 == words.len() { tail } else { 0 };
            let more = if k == 0 { more } else { 0 };
            if margin + more + written.len() + tail > self.room.width {
                return false;
            }
            lines.push((margin, written.to_string()));
            k = last + 1;
        }
        lines.len() <= most
    }

    /// A line that says that something is left out.
    fn mark(&self, laid: &mut Laid, indent: usize, lead: &str) {
        laid.whole = false;
        self.line(laid, indent, lead, LEFT_OUT_OF_A_SHAPE, "");
    }

    /// Lays out `id` in brackets of the layout's own.
    fn nest(&self, laid: &mut Laid, id: NodeId, place: (usize, &str, bool), far: (usize, usize)) {
        laid.open += 1;
        self.lay(laid, id, place, far);
        laid.open -= 1;
        let last = laid.lines.len() - 1;
        let bracket = match laid.closed == Some(last) {
            true => ")",
            false => " )",
        };
        // (a long chain closes more brackets than a line has room for: they go on, on a line of their own)
        match laid.lines[last].len() + bracket.len() > self.room.width {
            true => laid.lines.push(")".to_string()),
            false => laid.lines[last].push_str(bracket),
        }
        laid.closed = Some(laid.lines.len() - 1);
    }

    /// Lays out the node `id`. `(indent, lead, goes_on)`: its first line begins with `lead` at the column `indent`, and whether it is a last part, which
    /// goes on in that column. `(now, most)`: how far its first line lies from the display's first, which is not too far, and how far the run
    /// goes. (Each call of it by itself is one further at least: so it goes `most` deep at most, which is at most the room's lines.)
    fn lay(
        &self,
        laid: &mut Laid,
        id: NodeId,
        (indent, lead, goes_on): (usize, &str, bool),
        (now, most): (usize, usize),
    ) {
        let within = indent + lead.chars().count();
        // (a run with too many lines is thrown away: it only has to end)
        let full = laid.lines.len() > self.room.lines;
        if let Some((domain, codomain)) = self.arrow(id) {
            if now == most || full {
                (laid.whole, laid.stopped) = (false, true);
                return self.line(laid, indent, lead, domain, " → …");
            }
            self.line(laid, indent, lead, domain, " →");
            // (A run of arrows stays in one column, as a chain of pairs does, so that the margin does not grow with the number of hypotheses. What follows
            // the last arrow stands two columns further in, up to [`FURTHEST_IN`].)
            let within = match self.arrow(codomain) {
                Some(_) => within,
                None => (within + 2).min(FURTHEST_IN.max(within)),
            };
            return self.lay(laid, codomain, (within, "", false), (now + 1, most));
        }
        let Some(parts) = self.product(id) else {
            return match self.whole(id) {
                Some(text) => self.line(laid, indent, lead, text, ""),
                None => self.mark(laid, indent, lead),
            };
        };
        let column = match goes_on {
            true => indent,
            false => within,
        };
        let Node::Times(all) = self.term.node(id) else {
            unreachable!("a product has parts");
        };
        for (k, part) in parts.into_iter().enumerate() {
            let (at, mark) = match k {
                0 if goes_on => (indent, lead.to_string()),
                0 => (indent, format!("{lead}  ")),
                _ => (column, "× ".to_string()),
            };
            if now + k > most || (full && k > 0) {
                laid.stopped = true;
                self.mark(laid, at, &mark);
                break;
            }
            let far = (now + k, most);
            let node = match part {
                Part::Whole(text, node) => match node.filter(|n| self.is_laid_out(*n)) {
                    Some(n) => n,
                    None => {
                        self.line(laid, at, &mark, text, "");
                        continue;
                    }
                },
                Part::Begun(n, _) if self.is_laid_out(n) => n,
                // (its open brackets are closed behind a mark: [`cut_by_brackets`])
                Part::Begun(_, text) | Part::CutShort(text) if !text.is_empty() => {
                    laid.whole = false;
                    // (the mark stands behind it whether or not a bracket is open there: without one, `f x y` of `f x y z` would read as the whole part)
                    let cut = format!("{text} {LEFT_OUT_OF_A_SHAPE}");
                    self.line(laid, at, &mark, &cut, "");
                    break;
                }
                Part::Begun(..) | Part::CutShort(_) | Part::Lost => {
                    self.mark(laid, at, &mark);
                    break;
                }
            };
            match k > 0 && k + 1 == all.len() {
                true => self.nest(laid, node, (at, "× ( ", true), far),
                // (to go into any other part is one further: so every call of this function by itself goes further)
                false if now + k == most => {
                    laid.stopped = true;
                    self.mark(laid, at, &format!("{mark}( "));
                    let last = laid.lines.len() - 1;
                    laid.lines[last].push_str(" )");
                }
                false => {
                    let far = (now + k + 1, most);
                    self.nest(laid, node, (at, &format!("{mark}( "), false), far);
                }
            }
        }
    }
}

/// Whether `text` begins with a round bracket that it does not close.
fn leaves_the_first_open(text: &str) -> bool {
    let (mut depth, mut quoting) = (0usize, Quoting::default());
    for c in text.chars() {
        match c {
            _ if !quoting.is_outside(c) => {}
            '(' => depth += 1,
            ')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return false;
                }
            }
            _ => {}
        }
    }
    text.starts_with('(') && depth > 0
}

/// What stands inside the brackets, if `text` is one round bracket from its first byte to its last.
fn in_one_bracket(text: &str) -> Option<&str> {
    let inner = text.strip_prefix('(')?.strip_suffix(')')?;
    let (mut depth, mut quoting) = (0usize, Quoting::default());
    for c in inner.chars() {
        match c {
            _ if !quoting.is_outside(c) => {}
            '(' => depth += 1,
            // (the first bracket is closed before the end)
            ')' => depth = depth.checked_sub(1)?,
            _ => {}
        }
    }
    Some(inner)
}

/// Tells which characters of a term's text stand in a string or in an escaped name `«…»`, where a bracket is none. In a string `\` escapes the character after it.
#[derive(Default)]
struct Quoting {
    until: Option<char>,
    escaped: bool,
}

impl Quoting {
    /// Whether `c`, the next character of the text, stands outside every quotation. The quotation marks themselves do not.
    fn is_outside(&mut self, c: char) -> bool {
        match self.until {
            Some(_) if std::mem::take(&mut self.escaped) => {}
            Some('"') if c == '\\' => self.escaped = true,
            Some(end) if c == end => self.until = None,
            Some(_) => {}
            None if c == '"' => self.until = Some('"'),
            None if c == '«' => self.until = Some('»'),
            None => return true,
        }
        false
    }
}

/// What closes the bracket `open`.
fn closer_of(open: char) -> char {
    match open {
        '(' => ')',
        '{' => '}',
        '⦃' => '⦄',
        _ => ']',
    }
}

/// `text`, a term on one line, in at most `room` bytes. What stands in its innermost brackets, round, curly or square, gives way to `…`
/// ([`LEFT_OUT_OF_A_SHAPE`]), then what stands in the next, until it fits. So what is left still shows the term's shape: `f (…) x`. What is no longer
/// than the mark stays: `[]` and `(x)` are not emptied. If the text is too long with every bracket emptied, as much of its beginning is kept as fits, and ` …` follows.
/// A bracket inside a string or an escaped name `«…»` is none. A text that was cut short before, and so leaves brackets open, has them closed behind
/// a mark, also if it fits. So the brackets of what this gives are balanced. (A `room` under four bytes gives the mark.)
pub fn cut_by_brackets(text: &str, room: usize) -> std::borrow::Cow<'_, str> {
    let mark = LEFT_OUT_OF_A_SHAPE;
    // Each pair of brackets: how deep it stands (the outermost: 1), where what stands in it begins and ends, and what closes it if the text does not.
    let mut groups: Vec<(usize, usize, usize, Option<char>)> = Vec::new();
    let (mut open, mut quoting): (Vec<usize>, _) = (Vec::new(), Quoting::default());
    for (at, c) in text.char_indices() {
        match c {
            _ if !quoting.is_outside(c) => {}
            '(' | '{' | '⦃' | '[' => {
                open.push(groups.len());
                groups.push((
                    open.len(),
                    at + c.len_utf8(),
                    text.len(),
                    Some(closer_of(c)),
                ));
            }
            ')' | '}' | '⦄' | ']' => {
                if let Some(group) = open.pop() {
                    (groups[group].2, groups[group].3) = (at, None);
                }
            }
            _ => {}
        }
    }
    if text.len() <= room && open.is_empty() {
        return text.into();
    }
    let deepest = groups.iter().map(|group| group.0).max().unwrap_or(0);
    // (a deep nest costs its length once, and not once for each depth: how much each depth gives up is added up in one pass)
    let mut given_up = vec![0usize; deepest + 2];
    for (depth, from, to, _) in &groups {
        given_up[*depth] += (to - from).saturating_sub(mark.len());
    }
    // (first with nothing emptied: that serves a text that fits, and only leaves brackets open)
    for keep in (0..=deepest).rev() {
        if text.len() - given_up[keep + 1] > room {
            continue;
        }
        let (mut out, mut from) = (String::new(), 0);
        // (whether a bracket that the text leaves open was emptied: what is open inside it is then gone with the rest)
        let mut emptied_an_open_one = false;
        for (_, begins, ends, closes) in groups.iter().filter(|group| group.0 == keep + 1) {
            if ends - begins > mark.len() {
                out.push_str(&text[from..*begins]);
                out.push_str(mark);
                from = *ends;
                emptied_an_open_one |= closes.is_some();
            }
        }
        out.push_str(&text[from..]);
        // (Brackets that the text leaves open lie one inside the other. Those that are still written are closed, behind a mark.)
        let closers: String = (groups.iter().rev())
            .filter(|group| !emptied_an_open_one || group.0 <= keep + 1)
            .filter_map(|group| group.3)
            .collect();
        if !closers.is_empty() && !out.ends_with(mark) {
            out.push_str(mark);
        }
        out.push_str(&closers);
        // (with brackets left open it comes out longer than reckoned, so it is measured)
        if out.len() <= room {
            return out.into();
        }
    }
    // The longest beginning that leaves room for the mark and for closing what it opens, and that does not end within a quotation.
    let (mut end, mut closers) = (0, String::new());
    let (mut open, mut quoting): (Vec<char>, _) = (Vec::new(), Quoting::default());
    for (at, c) in text.char_indices() {
        if at + 1 + mark.len() > room {
            break;
        }
        // (deeper in, less fits; further on, with a bracket closed, more may)
        let closing: usize = open.iter().map(|c| c.len_utf8()).sum();
        if quoting.until.is_none() && at + 1 + mark.len() + closing <= room {
            (end, closers) = (at, open.iter().rev().collect());
        }
        match c {
            _ if !quoting.is_outside(c) => {}
            '(' | '{' | '⦃' | '[' => open.push(closer_of(c)),
            ')' | '}' | '⦄' | ']' => {
                open.pop();
            }
            _ => {}
        }
    }
    match text[..end].trim_end() {
        "" => mark.into(),
        kept if kept.ends_with(['(', '{', '⦃', '[']) => format!("{kept}{mark}{closers}").into(),
        kept => format!("{kept} {mark}{closers}").into(),
    }
}

/// Whether a space must stand between an opening brace of the surface language and `next`, the character after it. Without one the two are read as
/// something other than a brace and what follows: `{-` opens a block comment wherever it stands, and `{!` a probe (except after the dot of a `use`
/// line, where the space does no harm). Whoever writes a brace group for that language asks this. A test in `antt-elab` checks it against the lexer
/// (`tests/lex.rs`, `the_lexer_says_what_a_brace_is_kept_from`).
pub fn open_brace_needs_a_space_before(next: char) -> bool {
    matches!(next, '-' | '!')
}

/// Likewise between `last` and a closing brace after it: `-}` closes a block comment and `!}` a probe. These count only inside a comment or a probe,
/// which is where a reader may paste what is printed.
pub fn close_brace_needs_a_space_after(last: char) -> bool {
    matches!(last, '-' | '!')
}

/// The level arguments `ls` of the head `id` that are written.
fn heard<'t>(syntax: Syntax, term: &'t Term, id: NodeId, ls: &'t [Level]) -> &'t [Level] {
    match term.is_quiet(syntax, id) {
        true => &[],
        false => ls,
    }
}

/// If `body`, which stands directly under `λ x.`, is the `let _ : A = x in u` that keeps the binder's annotation (`Term`'s `quiet`): `A` and `u`.
fn annotation_kept(term: &Term, syntax: Syntax, body: NodeId) -> Option<(NodeId, NodeId)> {
    match term.node(body) {
        Node::Let(_, a, d, u) if term.is_quiet(syntax, body) => {
            matches!(term.node(*d), Node::Var(..)).then_some((*a, *u))
        }
        _ => None,
    }
}

/// The binder `x` of a λ at the implicit position `position` ([`Term::implicit_position`]), in the position's brackets: ` {x}`, or
/// ` {position = x}` where the two differ.
fn binder_in_brackets<'t>(s: &mut Vec<Todo<'t>>, position: &'t ImplicitName, x: &'t str) {
    let (open, close) = brackets(position);
    s.extend([Todo::Text(" "), open, Todo::Label(&position.name)]);
    if *position.name != *x {
        s.extend([Todo::Text(" = "), Todo::Name(x)]);
    }
    s.push(close);
}

/// The brackets in which the surface language writes what stands at the implicit position `x`, its name first.
fn brackets(x: &ImplicitName) -> (Todo<'static>, Todo<'static>) {
    match (
        x.instance,
        x.name.starts_with(open_brace_needs_a_space_before),
    ) {
        (true, _) => (Todo::Text("⦃"), Todo::Text("⦄")),
        (false, true) => (Todo::Text("{ "), Todo::CloseBrace),
        (false, false) => (Todo::Text("{"), Todo::CloseBrace),
    }
}

/// [`lay_out`]'s text, and whether it is cut. What it notes as it writes, if it is asked to: where names are written (`noted`); where each node is written
/// (`parts`); and before which bytes a line may be broken, a list opens and closes, and an item begins (`joints`, for [`crate::lines`]).
fn lay_out_once(
    syntax: Syntax,
    term: &Term,
    names: Option<NameWriter>,
    labels: Option<NameWriter>,
    mut noted: Option<&mut Vec<(NodeId, std::ops::Range<usize>)>>,
    mut parts: Option<&mut Vec<(NodeId, std::ops::Range<usize>)>>,
    mut joints: Option<&mut Vec<(usize, Note)>>,
    leaves: &mut Leaves,
) -> (String, bool) {
    use Todo::{
        CloseBrace, End, FieldLabel, Item as I, Label, LeafEnd, Levels, Line, Name, NameOf,
        Node as N, Number, Projected, Ref as R, Text as T, Tube,
    };
    // (a line may be broken before what is written next, which an arrow, or a function or an argument, stands before)
    const ARROW: Todo<'static> = Todo::Note(Note::May(crate::lines::Joint::Arrow));
    const ARGUMENT: Todo<'static> = Todo::Note(Note::May(crate::lines::Joint::Argument));
    const BODY: Todo<'static> = Todo::Note(Note::May(crate::lines::Joint::Binder));
    const FIELD: Todo<'static> = Todo::Note(Note::May(crate::lines::Joint::Field));
    // (a line is broken between two fields before it is broken inside one)
    const COMPONENT: Todo<'static> = Todo::Note(Note::May(crate::lines::Joint::Separator));
    const OPENS: Todo<'static> = Todo::Note(Note::Opens);
    const ITEM: Todo<'static> = Todo::Note(Note::Item);
    const CLOSES: Todo<'static> = Todo::Note(Note::Closes);
    let names = names.or(Some(crate::print::as_it_is));
    let labels = labels.or(Some(crate::print::a_label_as_it_is));
    let write = |w: Option<NameWriter>, name: &str, out: &mut String| {
        let from = out.len();
        match w {
            Some(write) => out.push_str(&write(name)),
            None => out.push_str(name),
        }
        if syntax == Syntax::Surface {
            term.home.escape_an_opener(out, from);
        }
    };
    // (a name may begin or end with `-` or `!`: a space keeps a brace of the surface language from such a name)
    let open_brace = |first: &str| match syntax {
        Syntax::Surface if first.starts_with(open_brace_needs_a_space_before) => "{ ",
        _ => "{",
    };
    let close_brace = || match syntax {
        Syntax::Surface => CloseBrace,
        Syntax::Core => T("}"),
    };
    let reference = |r: &Ref, out: &mut String| {
        if let Some(mark) = r.mark(names, &term.home.mounts) {
            return out.push_str(&mark);
        }
        // (a whole path: behind `package.` where a nearer name hides its first segment)
        let whole = matches!(
            r.written,
            Spelling::ByName | Spelling::Whole | Spelling::Through(_)
        );
        if r.rooted && syntax == Syntax::Surface && whole {
            out.push_str(ROOT_WORD);
            out.push('.');
        }
        let in_parentheses = r.a_part && syntax == Syntax::Surface;
        if in_parentheses {
            out.push('(');
        }
        write(names, &r.text(), out);
        if r.past > 0 && r.written == Spelling::ByName {
            out.push_str(&format!("@{}", r.past));
        }
        if in_parentheses {
            out.push(')');
        }
    };
    let dotted = |sort: &Ref| Ref {
        a_part: false,
        ..sort.clone()
    };
    let an_item = |item: &Item, out: &mut String| match item {
        Item::Known(r) => reference(r, out),
        // (The surface language reads a constructor behind its data type, however the type is written there: `N.c`, `Q.N.c`,
        // `lib.M.N.c`. The two are of one module, so the constructor's own name is what follows the prefix
        // that stands before the type's.)
        Item::BySort(sort, name) if syntax == Syntax::Surface => {
            // (a dotted name is read as a whole: its first word is no part of an operator's name)
            reference(&dotted(sort), out);
            out.push('.');
            let module = sort.name.rfind('.').map_or(0, |dot| dot + 1);
            let own = name.strip_prefix(&sort.name[..module]).unwrap_or(name);
            write(names, own, out);
        }
        Item::BySort(sort, name) => {
            // (The core format is as it was before that decision: a sort that would stand behind a qualifier is written whole, and so
            // is the constructor.)
            let short = term.home.written(&sort.name);
            if !sort.private && short.contains('.') && *short != *sort.name {
                write(names, &sort.name, out);
                out.push('.');
                return write(names, name, out);
            }
            // (nor does this format know a later way: where the best is hidden, the sort is whole)
            match &sort.written {
                Spelling::As(_) | Spelling::Behind(..) if *sort.text() != *short => {
                    write(names, &sort.name, out)
                }
                _ => reference(&dotted(sort), out),
            }
            out.push('.');
            // (Behind its sort the constructor loses the prefix that the sort's short form loses: theirs is one module.
            // Whether the header brings the constructor too does not matter here. A short form that does not end the sort's name behind a dot is an
            // `as` name: then the module's name goes, as in the surface's form.)
            let prefix = match sort.name.strip_suffix(short) {
                Some(prefix) if prefix.is_empty() || prefix.ends_with('.') => prefix.len(),
                _ => sort.name.rfind('.').map_or(0, |dot| dot + 1),
            };
            let own = name.strip_prefix(&sort.name[..prefix]).unwrap_or(name);
            write(names, own, out);
        }
        Item::Lost(text) => out.push_str(text),
    };
    let mut out = String::new();
    let mut stopped = None;
    // (what is left of the chain of projections that is being written)
    let mut chain = Vec::new();
    let mut todo = vec![N(term.root, Prec::Binder)];
    // (what one node writes, in order; moved onto `todo` last first)
    let mut s: Vec<Todo<'_>> = Vec::new();
    while let Some(next) = todo.pop() {
        let (id, ctx) = match next {
            N(id, ctx) => (id, ctx),
            Line(id) => {
                match term.node(id) {
                    Node::Bind(x, body) => {
                        s.extend([
                            T("("),
                            Name(x),
                            T(". "),
                            BODY,
                            N(*body, Prec::Binder),
                            T(")"),
                        ]);
                    }
                    _ => s.push(N(id, Prec::Atom)),
                }
                todo.extend(s.drain(..).rev());
                continue;
            }
            Tube(id) => {
                match term.node(id) {
                    Node::Bind(x, body) => {
                        s.extend([Name(x), T(". "), BODY, N(*body, Prec::Binder)]);
                    }
                    _ => s.push(N(id, Prec::Binder)),
                }
                todo.extend(s.drain(..).rev());
                continue;
            }
            T(text) => {
                out.push_str(text);
                continue;
            }
            Number(n) => {
                out.push_str(&n.to_string());
                continue;
            }
            Name(name) | Label(name) => {
                write(names, name, &mut out);
                continue;
            }
            FieldLabel(name) => {
                write(labels, name, &mut out);
                continue;
            }
            Projected(name) => {
                let at = out.len();
                write(labels, name, &mut out);
                // (behind the dot a reserved word is read as a label)
                if name.chars().all(char::is_alphabetic) && out[at..] == format!("«{name}»") {
                    out.truncate(at);
                    out.push_str(name);
                }
                continue;
            }
            R(r) => {
                reference(r, &mut out);
                continue;
            }
            I(item) => {
                an_item(item, &mut out);
                continue;
            }
            Levels(ls) => {
                if let Some(first) = ls.first() {
                    out.push(' ');
                    out.push_str(open_brace(first));
                    out.push_str(&ls.join(", "));
                    todo.push(close_brace());
                }
                continue;
            }
            CloseBrace => {
                if out.ends_with(close_brace_needs_a_space_after) {
                    out.push(' ');
                }
                out.push('}');
                continue;
            }
            End(id, from) => {
                if let Some(parts) = parts.as_deref_mut() {
                    parts.push((id, from..out.len()));
                }
                continue;
            }
            LeafEnd(k) => {
                leaves.written[k].1 = Some(out.len());
                continue;
            }
            Todo::Note(note) => {
                if let Some(joints) = joints.as_deref_mut() {
                    joints.push((out.len(), note));
                }
                continue;
            }
            NameOf(id) => {
                let from = out.len();
                match todo.pop() {
                    Some(R(r)) => reference(r, &mut out),
                    Some(I(item)) => an_item(item, &mut out),
                    Some(Name(name)) => write(names, name, &mut out),
                    _ => unreachable!("a name follows"),
                }
                if let Some(noted) = noted.as_deref_mut() {
                    noted.push((id, from..out.len()));
                }
                continue;
            }
        };
        // a capped display: past the cap nothing more is written, and a numeral or a native literal, or the mark for one, is written whole or
        // not at all, since the first digits of a number read as another number
        let whole = match term.node(id) {
            Node::Numeral(text, _) | Node::Lit(text) | Node::TooLong(text) => text.len(),
            _ => 0,
        };
        if term
            .cap
            .is_some_and(|cap| out.len() >= cap || out.len() + whole > cap)
            || matches!(term.node(id), Node::Cut | Node::Uncopied)
        {
            stopped = Some(out.len());
            break;
        }
        if let Node::TooLong(mark) = term.node(id) {
            out.push_str(mark);
            stopped = Some(out.len());
            break;
        }
        let paren = prec(term, id, syntax) < ctx;
        if paren {
            s.push(T("("));
        }
        let from = out.len() + usize::from(paren);
        let sep = |k: usize, between: &'static str| T(if k == 0 { "" } else { between });
        let prim = || match term.behind_prim.binary_search_by_key(&id, |(id, _)| *id) {
            Ok(at) if syntax == Syntax::Surface => match term.behind_prim[at].1 {
                true => T("package.Prim."),
                false => T("Prim."),
            },
            _ => T(""),
        };
        let cof = || match prim() {
            T("") => T(""),
            _ => T("Cof."),
        };
        match term.node(id) {
            // (A variable named `_` is a label's or a declared field's. Core text means it by `_`. The surface language has no spelling for it,
            // and reads a bare `_` as something to be found out: so `_@0`, which it refuses. So too in core text for one that no text can name.)
            Node::Var(_, r) if &*r.name == "_" && (syntax == Syntax::Surface || r.private) => {
                s.extend([Name("_"), T("@0")]);
            }
            Node::Var(_, r) => s.extend([NameOf(id), R(r)]),
            Node::Unbound(i) => s.extend([T("#"), Number(*i)]),
            Node::Written(text) => s.push(T(text)),
            Node::Def(item, ls) | Node::PathCon(item, ls) => {
                s.extend([NameOf(id), I(item), Levels(heard(syntax, term, id, ls))]);
            }
            Node::Let(..) if let Some(u) = written_for(term, id, syntax) => {
                s.push(N(u, Prec::Binder));
            }
            Node::Let(x, a, d, u) => s.extend([
                T("let "),
                Name(x),
                T(" : "),
                ARGUMENT,
                N(*a, Prec::Binder),
                T(" = "),
                ARGUMENT,
                N(*d, Prec::Binder),
                T(" in "),
                ARROW,
                N(*u, Prec::Binder),
            ]),
            Node::Parted(parted, _) if syntax == Syntax::Surface => {
                s.push(N(*parted, Prec::Binder))
            }
            Node::Parted(_, as_it_is) => s.push(N(*as_it_is, Prec::Binder)),
            // (The surface language has no ascription: one writes a typed `let`. Neither the type nor the term stands under its binder.)
            Node::The(a, u, x) if syntax == Syntax::Surface => s.extend([
                T("let "),
                Name(x),
                T(" : "),
                N(*a, Prec::Binder),
                T(" = "),
                N(*u, Prec::Binder),
                T(" in "),
                Name(x),
            ]),
            Node::The(a, u, _) => {
                s.extend([T("the "), N(*a, Prec::Proj), T(" "), N(*u, Prec::Proj)]);
            }
            // (a level after `Type` is an atom)
            Node::Type(l) if l.contains(' ') => s.extend([T("Type ("), T(l), T(")")]),
            Node::Type(l) => s.extend([T("Type "), T(l)]),
            Node::Pi(None, a, b) => {
                // (the arrow binds looser than every operator: `a ≡ b → c`)
                let domain = match operator_written(term, *a, syntax) {
                    Some(_) => Prec::Op,
                    None => Prec::App,
                };
                s.extend([
                    N(*a, domain),
                    T(" → "),
                    ARROW,
                    N(*b, codomain(term, *b, syntax)),
                ]);
            }
            Node::ImplicitPi(x, a, b) if syntax == Syntax::Surface => {
                let (open, close) = brackets(x);
                s.extend([
                    open,
                    Name(&x.name),
                    T(" : "),
                    N(*a, Prec::Binder),
                    close,
                    T(" → "),
                    ARROW,
                    N(*b, codomain(term, *b, syntax)),
                ]);
            }
            Node::Pi(Some(x), a, b) | Node::ImplicitPi(ImplicitName { name: x, .. }, a, b) => s
                .extend([
                    T("("),
                    Name(x),
                    T(" : "),
                    ARGUMENT,
                    N(*a, Prec::Binder),
                    T(") → "),
                    ARROW,
                    N(*b, codomain(term, *b, syntax)),
                ]),
            Node::Lam(..) if let Some(body) = written_for(term, id, syntax) => {
                s.push(N(body, Prec::Binder));
            }
            Node::Lam(..) => {
                s.push(T("λ"));
                let mut body = id;
                while let Node::Lam(x, b) = term.node(body) {
                    let implicit =
                        (term.implicit_position(body)).filter(|_| syntax == Syntax::Surface);
                    let quiet = term.is_quiet(syntax, body);
                    body = *b;
                    match (implicit, annotation_kept(term, syntax, *b)) {
                        _ if quiet => {}
                        (Some(at), _) => binder_in_brackets(&mut s, at, x),
                        (None, Some((a, under))) => {
                            s.extend([T(" ("), Name(x), T(" : "), N(a, Prec::Binder), T(")")]);
                            body = under;
                        }
                        (None, None) => s.extend([T(" "), Name(x)]),
                    }
                }
                s.extend([T(". "), BODY, N(body, Prec::Binder)]);
            }
            // (the parentheses, if any, are this node's)
            Node::Implicit(_, u, _) if syntax == Syntax::Core => s.push(N(*u, Prec::Binder)),
            Node::Implicit(x, u, _) => {
                let (open, close) = brackets(x);
                s.extend([
                    open,
                    Label(&x.name),
                    T(" = "),
                    ARGUMENT,
                    N(*u, Prec::Binder),
                    close,
                ]);
            }
            Node::App(..) if term.is_infix(syntax, id) => {
                // the arguments that are written, the last first, and the head
                let (mut args, mut head) = (Vec::new(), id);
                while let Node::App(f, u) = term.node(head) {
                    if !left_out(term, head, *u, syntax) {
                        args.push(*u);
                    }
                    head = *f;
                }
                args.reverse();
                let name = match (term.node(head), term.opened_as(syntax, head)) {
                    (_, Some(name)) => name,
                    (
                        Node::Def(Item::Known(r), _) | Node::DataTy(r, _) | Node::RecordTy(r, _),
                        None,
                    ) => r.operators_text(),
                    _ => unreachable!("the copier notes an application of a named item"),
                };
                // (a sibling's name is the node that is written for it)
                let named = match term.node(head) {
                    Node::Sibling(written, _) => *written,
                    _ => head,
                };
                in_operator_form(&mut s, named, name, &args, bare_under(term, id, syntax));
            }
            Node::Con(Item::Known(r), args) if term.is_infix(syntax, id) => {
                let name = r.operators_text();
                let written = |a: &NodeId| !is_told(term, *a, syntax);
                let args: Vec<NodeId> = args.iter().copied().filter(written).collect();
                in_operator_form(&mut s, id, name, &args, bare_under(term, id, syntax));
            }
            Node::App(f, u) if left_out(term, id, *u, syntax) => s.push(N(*f, Prec::Binder)),
            // `elim e as P [ c x (y → h) i ↦ t | … ]`; over a `mutual` block `as P Q`
            Node::App(..) if term.elim_written(syntax, id).is_some() => {
                let written = term.elim_written(syntax, id).expect("just asked");
                s.extend([T("elim "), N(written.scrutinee, Prec::Proj), T(" as")]);
                for motive in &written.motives {
                    s.extend([T(" "), ARGUMENT, N(*motive, Prec::Proj)]);
                }
                s.extend([T(" "), OPENS, T("[")]);
                for (k, (case, names, body)) in written.cases.into_iter().enumerate() {
                    s.extend([
                        T(" "),
                        ITEM,
                        T(if k == 0 { "" } else { "| " }),
                        I(&case.constructor),
                    ]);
                    let mut at = 0;
                    while at < names.len() {
                        let named =
                            matches!(case.binders.get(at + 1), Some(CaseBinder::Hypothesis(true)));
                        match &case.binders[at] {
                            CaseBinder::Field(None) if named => {
                                s.extend([
                                    T(" ("),
                                    Name(names[at]),
                                    T(" → "),
                                    Name(names[at + 1]),
                                    T(")"),
                                ]);
                            }
                            CaseBinder::Field(None)
                            | CaseBinder::Dimension
                            | CaseBinder::Applied(_) => s.extend([T(" "), Name(names[at])]),
                            CaseBinder::Field(Some(field)) if field.has_no_name() => {}
                            CaseBinder::Field(Some(field)) => {
                                let (open, close) = brackets(field);
                                s.extend([
                                    T(" "),
                                    open,
                                    Label(&field.name),
                                    T(" = "),
                                    Name(names[at]),
                                    close,
                                ]);
                            }
                            CaseBinder::Hypothesis(_) => {}
                        }
                        at += 1;
                    }
                    let applied = (case.binders.iter())
                        .filter(|binder| matches!(binder, CaseBinder::Applied(_)))
                        .count();
                    let prec = match applied {
                        0 => Prec::Binder,
                        _ => Prec::App,
                    };
                    s.extend([T(" ↦ "), ARGUMENT, N(body, prec)]);
                    for x in &names[names.len() - applied..] {
                        s.extend([T(" "), Name(x)]);
                    }
                }
                s.extend([T(" "), CLOSES, T("]")]);
            }
            Node::App(f, u) => {
                let prec = match is_a_written_at(term, *f, syntax) {
                    true => Prec::Atom,
                    false => head_prec(term.node(*f)),
                };
                // (as `print.rs`: a point constructor has its fields already, and the parentheses end its application)
                match (syntax, term.node(*f)) {
                    (Syntax::Core, Node::Con(..)) => s.extend([T("("), N(*f, prec), T(")")]),
                    _ => s.push(N(*f, prec)),
                }
                s.extend([T(" "), ARGUMENT, N(*u, Prec::Proj)]);
            }
            Node::Times(parts) => {
                for (k, (x, a)) in parts.iter().enumerate() {
                    s.push(sep(k, " × "));
                    if k > 0 {
                        s.push(ARROW);
                    }
                    match x {
                        Some(x) => {
                            s.extend([
                                T("("),
                                Name(x),
                                T(" : "),
                                ARGUMENT,
                                N(*a, Prec::Binder),
                                T(")"),
                            ]);
                        }
                        None if bare_in_a_product(term, *a, syntax) => s.push(N(*a, Prec::Op)),
                        None => s.push(N(*a, Prec::Or)),
                    }
                }
            }
            // (in the surface language `record {x : A; y : B x}`)
            Node::RecTy(fields) => {
                if syntax == Syntax::Surface {
                    s.push(T("record "));
                }
                s.push(T(fields.first().map_or("{", |(f, ..)| open_brace(f))));
                for (k, (f, a, apart)) in fields.iter().enumerate() {
                    s.extend([sep(k, "; "), COMPONENT, FieldLabel(f)]);
                    s.extend(apart.iter().flat_map(|x| [T(" as "), Name(x)]));
                    s.extend([T(" : "), N(*a, Prec::Binder)]);
                }
                s.push(close_brace());
            }
            Node::Rec(fields) if syntax == Syntax::Surface && term.is_a_tuple(id) => {
                s.push(T("("));
                for (k, (_, v)) in fields.iter().enumerate() {
                    s.extend([sep(k, ", "), COMPONENT, N(*v, Prec::Binder)]);
                }
                s.push(T(")"));
            }
            Node::Rec(fields) => {
                let base = (term.is_quiet(syntax, id))
                    .then(|| built_from(&term.nodes, fields))
                    .flatten();
                // (an update writes a field in a mark too, so that the mark shows)
                let mark = |k: usize| term.marked_fields(id).find(|it| it.0 == k);
                let given = |&(k, it): &(usize, &(_, NodeId))| {
                    let both = base.zip(kept_from(&term.nodes, it));
                    both.is_none_or(|((_, base), its)| !one_path(&term.nodes, base, its))
                        || mark(k).is_some()
                };
                s.push(T("record "));
                if let Some((_, base)) = base {
                    s.extend([N(base, Prec::Atom), T(" ")]);
                }
                let first = fields.iter().enumerate().find(given);
                s.push(T(first.map_or("{", |(_, (f, _))| open_brace(f))));
                for (nth, (k, (f, v))) in fields.iter().enumerate().filter(given).enumerate() {
                    s.extend([
                        sep(nth, "; "),
                        COMPONENT,
                        mark(k).map_or(FieldLabel(f), |it| R(it.1)),
                        T(" = "),
                        N(*v, Prec::Binder),
                    ]);
                }
                s.push(close_brace());
            }
            Node::Proj(..) if term.opened_as(syntax, id).is_some() => {
                let name = term.opened_as(syntax, id).expect("asked just now");
                s.extend([NameOf(id), Name(name)]);
            }
            Node::Proj(u, _) if term.is_quiet(syntax, id) => s.push(N(*u, Prec::Binder)),
            Node::Proj(u, f) if syntax == Syntax::Surface => {
                if chain.last().is_none_or(|(next, _)| *next != id) {
                    chain = chain_of(term, id);
                }
                if chain.pop().is_some_and(|(_, anew)| anew) {
                    s.extend([T("("), N(*u, Prec::Binder), FIELD, T(")")]);
                } else if takes_the_dot(term, *u, f) {
                    s.push(N(*u, Prec::Atom));
                } else {
                    s.push(N(*u, Prec::Bracketed));
                }
                let mark = term.marked_fields(id).next();
                s.extend([T("."), mark.map_or(Projected(f), |it| R(it.1))]);
            }
            // (as `print.rs`: a sort's bare name before a dot would be read with the label, as a constructor by its sort)
            Node::Proj(u, f) if matches!(term.node(*u), Node::DataTy(_, ls) if ls.is_empty()) => {
                s.extend([T("("), N(*u, Prec::Proj), T(")."), FieldLabel(f)]);
            }
            Node::Proj(u, f) => {
                let mark = term.marked_fields(id).next();
                s.extend([
                    N(*u, Prec::Proj),
                    T("."),
                    mark.map_or(FieldLabel(f), |it| R(it.1)),
                ]);
            }
            // (a part that a read-back which stops did not come to)
            Node::Meta(LEFT_OUT) => s.extend([T(NOT_REACHED)]),
            Node::Meta(m) => s.extend([T("?"), Number(*m)]),
            Node::DataTy(r, ls) | Node::RecordTy(r, ls) => {
                s.extend([NameOf(id), R(r), Levels(heard(syntax, term, id, ls))]);
            }
            Node::Elim(sort, ls) => s.extend([T("elim "), NameOf(id), R(sort), Levels(ls)]),
            // (the parentheses, if any, are this node's)
            Node::Sibling(written, _) => s.push(N(*written, Prec::Binder)),
            Node::Con(item, args) => {
                match item {
                    Item::BySort(..)
                        if term.is_quiet(syntax, id) && term.own_name(id).is_some() =>
                    {
                        s.extend([NameOf(id)]);
                        s.extend(term.own_name(id).map(R));
                    }
                    // (By the bare name in its own module only. What the header brings under the bare name may be the other data type's
                    // constructor alone, `use M.{K.c}`: the two have one whole name.)
                    Item::BySort(_, name)
                        if term.is_quiet(syntax, id)
                            && (!name.contains('.')
                                || term.home.short(name).len() < name.len()) =>
                    {
                        s.extend([NameOf(id), Name(term.home.short(name))]);
                    }
                    _ => s.extend([NameOf(id), I(item)]),
                }
                for a in args.iter().filter(|a| !is_told(term, **a, syntax)) {
                    s.extend([T(" "), ARGUMENT, N(*a, Prec::Proj)]);
                }
            }
            Node::Lit(text) | Node::Numeral(text, _) => s.push(T(text)),
            Node::IType => s.push(T("𝕀")),
            Node::I0 => s.push(T("0")),
            Node::I1 => s.push(T("1")),
            Node::CofType => s.push(T("𝔽")),
            // (the surface language reads `⊤` and `⊥` as names, and has these for the two)
            Node::CofTop if syntax == Syntax::Surface => s.push(T("0 = 0")),
            Node::CofBot if syntax == Syntax::Surface => s.push(T("0 = 1")),
            Node::CofTop => s.push(T("⊤")),
            Node::CofBot => s.push(T("⊥")),
            // (the symbol is written by the definitions that unfold under it, each as a reference to it is written there)
            Node::CofSym(_, members) if syntax == Syntax::Surface && !members.is_empty() => {
                s.push(T("Υ "));
                match &members[..] {
                    [one] => s.push(R(one)),
                    several => {
                        s.push(T(open_brace(&several[0].text())));
                        for (k, member) in several.iter().enumerate() {
                            if k > 0 {
                                s.push(T(", "));
                            }
                            s.push(R(member));
                        }
                        s.push(CloseBrace);
                    }
                }
            }
            // (the symbol of an item of the reader's own module is written bare)
            Node::CofSym(c, _) => s.extend([T("Υ "), Name(term.home.written(c))]),
            Node::Prf => s.push(T("*")),
            Node::CofEq(a, b) => s.extend([N(*a, Prec::Proj), T(" = "), N(*b, Prec::Proj)]),
            // (both connectives are read left-nested)
            Node::CofAnd(a, b) => {
                s.extend([
                    N(*a, Prec::And),
                    T(" "),
                    prim(),
                    cof(),
                    T("∧ "),
                    N(*b, Prec::Eqn),
                ]);
            }
            Node::CofOr(a, b) => {
                s.extend([
                    N(*a, Prec::Or),
                    T(" "),
                    prim(),
                    cof(),
                    T("∨ "),
                    N(*b, Prec::And),
                ]);
            }
            Node::PrfType(phi) if syntax == Syntax::Surface => {
                s.extend([T("[ "), N(*phi, Prec::Binder), T(" ]")]);
            }
            Node::PrfType(phi) => s.extend([T("["), N(*phi, Prec::Binder), T("]")]),
            Node::ILam(..) | Node::CLam(..) => {
                s.push(T("λ"));
                let mut body = id;
                loop {
                    let (x, sort, b) = match term.node(body) {
                        Node::ILam(x, b) => (x, " : 𝕀)", b),
                        Node::CLam(x, b) => (x, " : 𝔽)", b),
                        _ => break,
                    };
                    s.extend([T(" ("), Name(x), T(sort)]);
                    body = *b;
                }
                s.extend([T(". "), BODY, N(body, Prec::Binder)]);
            }
            // (as one writes it)
            Node::LamP(_, body) if term.is_quiet(syntax, id) => s.push(N(*body, Prec::Binder)),
            Node::LamP(phi, body) if syntax == Syntax::Surface => {
                s.extend([OPENS, T("[ "), ITEM, N(*phi, Prec::Binder), T(" ↦ ")]);
                s.extend([ARGUMENT, N(*body, Prec::Binder), T(" "), CLOSES, T("]")]);
            }
            Node::LamP(phi, body) => s.extend([
                T("λ ["),
                N(*phi, Prec::Binder),
                T("]. "),
                BODY,
                N(*body, Prec::Binder),
            ]),
            // (a path type over a line of types is an extension type like any other)
            Node::Path(Some(x), a, a0, a1) if syntax == Syntax::Surface => s.extend([
                T("("),
                Name(x),
                T(" : 𝕀) → "),
                ARROW,
                N(*a, Prec::App),
                T(" "),
                OPENS,
                T("[ "),
                ITEM,
                Name(x),
                T(" = 0 ↦ "),
                ARGUMENT,
                N(*a0, Prec::Binder),
                T(" "),
                ITEM,
                T("| "),
                Name(x),
                T(" = 1 ↦ "),
                ARGUMENT,
                N(*a1, Prec::Binder),
                T(" "),
                CLOSES,
                T("]"),
            ]),
            Node::Path(x, a, a0, a1) => {
                match x {
                    Some(x) => {
                        s.extend([T("PathP ("), Name(x), T(". "), N(*a, Prec::Binder), T(")")])
                    }
                    None => s.extend([T("Path "), ARGUMENT, N(*a, Prec::Proj)]),
                }
                s.extend([
                    T(" "),
                    ARGUMENT,
                    N(*a0, Prec::Proj),
                    T(" "),
                    ARGUMENT,
                    N(*a1, Prec::Proj),
                ]);
            }
            // (as one writes it)
            Node::Ext(xs, a, sys) if as_written(term, *sys, syntax) => {
                s.push(T("("));
                for (k, x) in xs.iter().enumerate() {
                    s.extend([sep(k, " "), Name(x)]);
                }
                s.extend([
                    T(" : 𝕀) → "),
                    ARROW,
                    N(*a, Prec::App),
                    T(" "),
                    ARGUMENT,
                    N(*sys, Prec::Binder),
                ]);
            }
            Node::Ext(xs, a, sys) => {
                s.push(T("Ext ("));
                for (k, x) in xs.iter().enumerate() {
                    s.extend([sep(k, " "), Name(x)]);
                }
                s.extend([T(". "), N(*a, Prec::Binder), T(") "), N(*sys, Prec::Atom)]);
            }
            Node::ExtLayer(x, b) => {
                s.extend([T("Ext "), Name(x), T(". "), N(*b, Prec::Binder)]);
            }
            Node::ExtBody(a, b) => s.extend([
                T("⟪ExtBody "),
                N(*a, Prec::Atom),
                T(" "),
                N(*b, Prec::Atom),
                T("⟫"),
            ]),
            Node::ExtLam(..) if term.is_quiet(syntax, id) => {
                s.push(T("λ"));
                let mut body = id;
                while let Node::ExtLam(x, b) = term.node(body) {
                    s.extend([T(" "), Name(x)]);
                    body = *b;
                }
                s.extend([T(". "), BODY, N(body, Prec::Binder)]);
            }
            Node::ExtLam(..) => {
                s.push(T("⟨"));
                let (mut body, mut k) = (id, 0);
                while let Node::ExtLam(x, b) = term.node(body) {
                    s.extend([sep(k, " "), Name(x)]);
                    (body, k) = (*b, k + 1);
                }
                s.extend([T("⟩ "), N(body, Prec::Binder)]);
            }
            Node::ExtApp(head, dims) => {
                s.push(N(*head, head_prec(term.node(*head))));
                // (the surface language has one application, `p i`)
                if syntax == Syntax::Core {
                    s.push(T(" @"));
                }
                for r in dims {
                    s.extend([T(" "), ARGUMENT, N(*r, Prec::Atom)]);
                }
            }
            // (quiet where its system's faces cover its cofibration: they say it again, cut down to it if they are wider)
            Node::SubTy(a, _, u) if term.is_quiet(syntax, id) => {
                s.extend([N(*a, Prec::App), T(" "), ARGUMENT, N(*u, Prec::Binder)]);
            }
            Node::SubTy(a, phi, u) => s.extend([
                T("Sub "),
                N(*a, Prec::Proj),
                T(" ["),
                N(*phi, Prec::Binder),
                T(" ↦ "),
                N(*u, Prec::Binder),
                T("]"),
            ]),
            // (never written)
            Node::InS(a) | Node::OutS(a) if term.is_quiet(syntax, id) => {
                s.push(N(*a, Prec::Binder));
            }
            Node::InS(a) => s.extend([T("in_s "), N(*a, Prec::Proj)]),
            Node::OutS(a) => s.extend([T("out_s "), N(*a, Prec::Proj)]),
            // (the brackets need spaces: `[φ` is read as one name, and `[]` too)
            Node::Sys(faces) if syntax == Syntax::Surface => {
                s.extend([OPENS, T("[")]);
                let wider = (term.wider_faces).binary_search_by_key(&id, |(system, _)| *system);
                let within = wider.ok().map(|k| term.wider_faces[k].1);
                for (k, (phi, u)) in faces.iter().enumerate() {
                    s.extend([T(" "), ITEM, T(if k == 0 { "" } else { "| " })]);
                    match within {
                        None => s.push(N(*phi, Prec::Binder)),
                        Some(whole) if faces.len() == 1 => s.push(N(whole, Prec::Binder)),
                        Some(whole) => {
                            s.extend([N(whole, Prec::And), T(" "), prim(), cof(), T("∧ ")]);
                            s.push(N(*phi, Prec::Eqn));
                        }
                    }
                    s.extend([T(" ↦ "), ARGUMENT, N(*u, Prec::Binder)]);
                }
                s.extend([T(" "), CLOSES, T("]")]);
            }
            Node::Sys(faces) => {
                s.push(T("["));
                for (k, (phi, u)) in faces.iter().enumerate() {
                    s.extend([
                        sep(k, " | "),
                        N(*phi, Prec::Binder),
                        T(" ↦ "),
                        N(*u, Prec::Binder),
                    ]);
                }
                s.push(T("]"));
            }
            Node::Bind(..) => s.push(Line(id)),
            Node::Coe(r, to, line, u) | Node::FCoe(r, to, line, u) => s.extend([
                T(match term.node(id) {
                    Node::Coe(..) => "coe ",
                    _ => "fcoe ",
                }),
                N(*r, Prec::Proj),
                T(" "),
                N(*to, Prec::Proj),
                T(" "),
                ARGUMENT,
                Line(*line),
                T(" "),
                ARGUMENT,
                N(*u, Prec::Proj),
            ]),
            // (no indices)
            Node::TCoe(r, to, line, _, _, u) if term.is_quiet(syntax, id) => s.extend([
                T("tcoe "),
                N(*r, Prec::Proj),
                T(" "),
                N(*to, Prec::Proj),
                T(" "),
                ARGUMENT,
                Line(*line),
                T(" "),
                ARGUMENT,
                N(*u, Prec::Proj),
            ]),
            // `tcoe r s (i. X p̄) (let x : X p̄[r/i] ē = u in x)`
            Node::TCoe(r, to, line, _, Some(ty), u) if term.let_name(syntax, id).is_some() => {
                let x = term.let_name(syntax, id).expect("just asked");
                s.extend([
                    T("tcoe "),
                    N(*r, Prec::Proj),
                    T(" "),
                    N(*to, Prec::Proj),
                    T(" "),
                    Line(*line),
                    T(" (let "),
                    Name(x),
                    T(" : "),
                    N(*ty, Prec::Binder),
                    T(" = "),
                    N(*u, Prec::Binder),
                    T(" in "),
                    Name(x),
                    T(")"),
                ]);
            }
            Node::TCoe(r, to, line, indices, _, u) => {
                s.extend([
                    T("tcoe "),
                    N(*r, Prec::Proj),
                    T(" "),
                    N(*to, Prec::Proj),
                    T(" "),
                    Line(*line),
                    T(" ⟨"),
                ]);
                for (k, e) in indices.iter().enumerate() {
                    s.extend([sep(k, ", "), N(*e, Prec::Binder)]);
                }
                s.extend([T("⟩ "), N(*u, Prec::Proj)]);
            }
            // (the cap first and no type, and the brackets need spaces)
            // (`let x : A = hcom r s a [ … ] in x` where its type is to be written)
            Node::HCom([r, to, ty], tubes, cap) if term.let_name(syntax, id).is_some() => {
                let typed = (term.let_name(syntax, id)).filter(|_| !term.is_quiet(syntax, id));
                if let Some(x) = typed {
                    s.extend([T("let "), Name(x), T(" : "), N(*ty, Prec::Binder), T(" = ")]);
                }
                s.push(T("hcom"));
                for x in [r, to, cap] {
                    s.extend([T(" "), ARGUMENT, N(*x, Prec::Proj)]);
                }
                s.extend([T(" "), OPENS, T("[")]);
                for (k, (phi, tube)) in tubes.iter().enumerate() {
                    s.extend([
                        T(" "),
                        ITEM,
                        T(if k == 0 { "" } else { "| " }),
                        N(*phi, Prec::Binder),
                        T(" ↦ "),
                        ARGUMENT,
                        Tube(*tube),
                    ]);
                }
                s.extend([T(" "), CLOSES, T("]")]);
                if let Some(x) = typed {
                    s.extend([T(" in "), Name(x)]);
                }
            }
            // `cap u`, `cap (let x : hcom r s A [ φ ↦ z. B ] = u in x)`
            Node::Cap([r, to, a], tubes, u) if term.let_name(syntax, id).is_some() => {
                let x = term.let_name(syntax, id).expect("just asked");
                s.extend([prim(), T("cap ")]);
                if term.is_quiet(syntax, id) {
                    s.push(N(*u, Prec::Proj));
                } else {
                    s.extend([T("(let "), Name(x), T(" : hcom")]);
                    for part in [r, to, a] {
                        s.extend([T(" "), N(*part, Prec::Proj)]);
                    }
                    s.push(T(" ["));
                    for (k, (phi, tube)) in tubes.iter().enumerate() {
                        s.extend([
                            T(if k == 0 { " " } else { " | " }),
                            N(*phi, Prec::Binder),
                            T(" ↦ "),
                            Tube(*tube),
                        ]);
                    }
                    s.extend([T(" ] = "), N(*u, Prec::Binder), T(" in "), Name(x), T(")")]);
                }
            }
            Node::HCom(head, tubes, last) | Node::Cap(head, tubes, last) => {
                s.push(T(match term.node(id) {
                    Node::HCom(..) => "hcom",
                    _ => "cap",
                }));
                for x in head {
                    s.extend([T(" "), N(*x, Prec::Proj)]);
                }
                s.push(T(" ["));
                for (k, (phi, tube)) in tubes.iter().enumerate() {
                    s.extend([sep(k, " | "), N(*phi, Prec::Binder), T(" ↦ "), Tube(*tube)]);
                }
                s.extend([T("] "), N(*last, Prec::Proj)]);
            }
            // (`v` before the equivalence, and no types)
            Node::Univalence("vproj", args) if term.is_quiet(syntax, id) && args.len() == 5 => {
                s.extend([prim(), T("vproj")]);
                for a in [args[0], args[4], args[3]] {
                    s.extend([T(" "), ARGUMENT, N(a, Prec::Proj)]);
                }
            }
            // `let x : V r A B e = vin r u v in x`, `vproj r (let x : V r A B e = v in x) e`
            Node::Univalence("vin", args)
                if args.len() == 6 && term.let_name(syntax, id).is_some() =>
            {
                let x = term.let_name(syntax, id).expect("just asked");
                s.extend([T("let "), Name(x), T(" : "), prim(), T("V")]);
                for a in &args[..4] {
                    s.extend([T(" "), N(*a, Prec::Proj)]);
                }
                s.extend([T(" = "), prim(), T("vin")]);
                for a in [args[0], args[4], args[5]] {
                    s.extend([T(" "), N(a, Prec::Proj)]);
                }
                s.extend([T(" in "), Name(x)]);
            }
            Node::Univalence("vproj", args)
                if args.len() == 5 && term.let_name(syntax, id).is_some() =>
            {
                let x = term.let_name(syntax, id).expect("just asked");
                s.extend([
                    prim(),
                    T("vproj "),
                    N(args[0], Prec::Proj),
                    T(" (let "),
                    Name(x),
                    T(" : "),
                    prim(),
                    T("V"),
                ]);
                for a in &args[..4] {
                    s.extend([T(" "), N(*a, Prec::Proj)]);
                }
                s.extend([
                    T(" = "),
                    N(args[4], Prec::Binder),
                    T(" in "),
                    Name(x),
                    T(") "),
                    N(args[3], Prec::Proj),
                ]);
            }
            Node::Univalence(kw, args) => {
                s.extend([prim(), T(kw)]);
                for a in args {
                    s.extend([T(" "), N(*a, Prec::Proj)]);
                }
            }
            // `([ φ ↦ u ], a)`, `let x : hcom r s A [ φ ↦ z. B ] = ([ φ ↦ u ], a) in x`
            Node::Box([r, to, a], sides, cap) if term.let_name(syntax, id).is_some() => {
                let typed = (term.let_name(syntax, id)).filter(|_| !term.is_quiet(syntax, id));
                if let Some(x) = typed {
                    s.extend([T("let "), Name(x), T(" : hcom")]);
                    for part in [r, to, a] {
                        s.extend([T(" "), N(*part, Prec::Proj)]);
                    }
                    s.push(T(" ["));
                    for (k, (phi, tube, _)) in sides.iter().enumerate() {
                        s.extend([
                            T(if k == 0 { " " } else { " | " }),
                            N(*phi, Prec::Binder),
                            T(" ↦ "),
                            Tube(*tube),
                        ]);
                    }
                    s.push(T(" ] = "));
                }
                s.push(T("(["));
                for (k, (phi, _, side)) in sides.iter().enumerate() {
                    s.extend([
                        T(if k == 0 { " " } else { " | " }),
                        N(*phi, Prec::Binder),
                        T(" ↦ "),
                        N(*side, Prec::Binder),
                    ]);
                }
                s.extend([T(" ], "), N(*cap, Prec::Binder), T(")")]);
                if let Some(x) = typed {
                    s.extend([T(" in "), Name(x)]);
                }
            }
            Node::Box(head, sides, last) => {
                s.push(T("box"));
                for x in head {
                    s.extend([T(" "), N(*x, Prec::Proj)]);
                }
                s.push(T(" ["));
                for (k, (phi, tube, side)) in sides.iter().enumerate() {
                    s.extend([
                        sep(k, " | "),
                        N(*phi, Prec::Binder),
                        T(" ↦ ("),
                        Tube(*tube),
                        T(") "),
                        N(*side, Prec::Proj),
                    ]);
                }
                s.extend([T("] "), N(*last, Prec::Proj)]);
            }
            Node::Cut | Node::Uncopied | Node::TooLong(_) => {}
        }
        if parts.is_some() {
            s.push(End(id, from));
        }
        if paren {
            s.push(T(")"));
        }
        if let Ok(k) = leaves.roots.binary_search(&id) {
            leaves.written[k].0 = true;
            s.push(LeafEnd(k));
        }
        todo.extend(s.drain(..).rev());
    }
    // (a text with no cap stops too, at a literal that is too long to be written)
    let cap = term.cap.unwrap_or(usize::MAX);
    let cut = stopped.is_some() || out.len() > cap;
    if cut {
        // (a run of binders or arguments is written without a look at the cap: cut back to it)
        let mut end = stopped.unwrap_or(usize::MAX).min(cap).min(out.len());
        while !out.is_char_boundary(end) {
            end -= 1;
        }
        out.truncate(end);
        out.truncate(out.trim_end().len());
        if let Some(noted) = noted {
            noted.retain(|(_, at)| at.end <= out.len());
        }
        if let Some(parts) = parts {
            // (what was begun and not ended: what is still to be ended, and what the cut back has taken the end of)
            parts.extend(todo.iter().filter_map(|next| match next {
                End(id, from) => Some((*id, *from..usize::MAX)),
                _ => None,
            }));
            parts.retain(|(_, at)| at.start <= out.len());
            for (_, at) in parts.iter_mut().filter(|(_, at)| at.end > out.len()) {
                at.end = usize::MAX;
            }
        }
        out.push(' ');
        out.push_str(crate::print::CUT_MARKER);
    }
    (out, cut)
}

impl Term {
    /// This term with those ways alone for which a display of it asks by name. All else that it mentions was spelled when it was copied ([`Ref::written`]).
    /// A display that asks `home` about another name has to be listed here.
    fn as_it_is_carried(&self) -> Term {
        let ways = &self.home.ways;
        let items = self.nodes.iter().flat_map(|node| match node {
            Node::Def(it, _) | Node::PathCon(it, _) | Node::Con(it, _) => std::slice::from_ref(it),
            Node::Numeral(_, two) => &two[..],
            _ => &[],
        });
        let cases = self.elims.iter().flat_map(|it| &it.1.cases);
        let sorts = (items.chain(cases.map(|it| &it.constructor))).filter_map(|it| match it {
            Item::BySort(sort, _) => Some(&sort.name),
            Item::Known(_) | Item::Lost(_) => None,
        });
        let symbols = self.nodes.iter().filter_map(|node| match node {
            Node::CofSym(name, _) => Some(name),
            _ => None,
        });
        let asked = Vec::from_iter(sorts.chain(symbols));
        let starts = asked.iter().flat_map(|name| ways.to(name));
        let taken = ways.taken.as_ref().map(|all| {
            let at = |name: &str| all.binary_search_by(|it| (**it).cmp(name)).ok();
            let firsts = asked.iter().map(|name| first_name(self.home.short(name)));
            let those = std::collections::BTreeSet::from_iter(firsts.filter_map(at));
            those.into_iter().map(|at| all[at].clone()).collect()
        });
        let mut carried = self.clone();
        carried.home.ways = Ways {
            taken,
            ..Ways::new(starts.cloned().collect())
        };
        carried
    }
}

crate::wire!(struct Term as Term::as_it_is_carried, {
    nodes, root, cap, home, quiet, own_names, elims, infix, opened, lets, implicit_binders, behind_prim, wider_faces, marked_fields, untold_field, in_faces, values, of_the_context, lent, plain, plain_has_its_calls, supposes_a_line, calls_read,
});
crate::wire!(struct NodeId(number));
crate::wire!(struct Home { prefix, beneath, ways, operators, fixities, mounts, openers });
crate::wire!(struct Mounts { top, children, for_themselves, declared, of });

impl crate::wire::Wire for AtTheTop {
    fn put(&self, to: &mut crate::wire::Out) -> Option<()> {
        self.paths.put(to)
    }

    fn take(from: &mut crate::wire::In<'_>) -> Option<AtTheTop> {
        let paths = std::sync::Arc::<[(String, String)]>::take(from)?;
        (paths.is_sorted_by_key(|it| &it.0)).then(|| AtTheTop::over(paths))
    }
}
crate::wire!(struct Start { node, text, module });
crate::wire!(struct Fixity { assoc, level });
crate::wire!(
    enum Assoc {
        Non,
        Left,
        Right,
    }
);
crate::wire!(struct Operator { leads, trails, fixity });
crate::wire!(struct Ref { name, past, private, rooted, written, a_part });
crate::wire!(struct Gives { takes, levels });
crate::wire!(struct Applying { module, rest, gives });
crate::wire!(
    enum Spelling {
        ByName,
        From(a),
        As(a),
        Behind(a, b),
        Whole,
        Through(a),
        OutOfReach(a),
        Used(a, b),
    }
);
crate::wire!(
    enum Item {
        Known(a),
        BySort(a, b),
        Lost(a),
    }
);
crate::wire!(struct ElimShape { parameters, motives, cases, indices, alone });
crate::wire!(struct ElimCase { constructor, binders });
crate::wire!(struct ImplicitName { name, instance });
crate::wire!(
    enum CaseBinder {
        Field(a),
        Hypothesis(a),
        Dimension,
        Applied(a),
    }
);
crate::wire!(
    enum Node {
        App(a, b),
        Var(a, b),
        Def(a, b),
        Unbound(a),
        Written(a),
        Let(a, b, c, d),
        Parted(a, b),
        The(a, b, c),
        Type(a),
        Pi(a, b, c),
        ImplicitPi(a, b, c),
        Lam(a, b),
        Implicit(a, b, c),
        Times(a),
        RecTy(a),
        Rec(a),
        Proj(a, b),
        Meta(a),
        DataTy(a, b),
        RecordTy(a, b),
        PathCon(a, b),
        Elim(a, b),
        Con(a, b),
        Sibling(a, b),
        Lit(a),
        TooLong(a),
        Numeral(a, b),
        IType,
        I0,
        I1,
        CofType,
        CofTop,
        CofBot,
        CofSym(a, b),
        Prf,
        CofEq(a, b),
        CofAnd(a, b),
        CofOr(a, b),
        PrfType(a),
        ILam(a, b),
        CLam(a, b),
        LamP(a, b),
        Path(a, b, c, d),
        Ext(a, b, c),
        ExtLayer(a, b),
        ExtBody(a, b),
        ExtLam(a, b),
        ExtApp(a, b),
        SubTy(a, b, c),
        InS(a),
        OutS(a),
        Sys(a),
        Bind(a, b),
        Coe(a, b, c, d),
        FCoe(a, b, c, d),
        TCoe(a, b, c, d, e, f),
        HCom(a, b, c),
        Univalence(a, b),
        Box(a, b, c),
        Cap(a, b, c),
        Cut,
        Uncopied,
    }
);

/// The word of a [`Node::Univalence`]: no other is read back.
impl crate::wire::Wire for &'static str {
    fn put(&self, to: &mut crate::wire::Out) -> Option<()> {
        self.to_string().put(to)
    }

    fn take(from: &mut crate::wire::In<'_>) -> Option<&'static str> {
        let word = String::take(from)?;
        ["V", "vin", "vproj"]
            .into_iter()
            .find(|known| *known == word)
    }
}
