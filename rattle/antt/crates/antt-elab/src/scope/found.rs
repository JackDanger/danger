// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The scope checker's findings as data (`crate::matter::scope`; docs/elaborator/messages-as-data.md): how an error is made of a finding, and the makers of a finding's data.
//!
//! EACH MAKER TAKES THE THING that it makes a datum of: a module's table, a row, a word of a line, an item. None takes a sentence. This is the one file of the scope checker that calls
//! the raw makers (`matter::tests::the_makers_of_a_datum_are_called_in_six_files`).

use super::*;
use crate::matter::scope::{self as home, Finding};
use crate::matter::{NamedItem, NamedModule};

impl ScopeError {
    /// The error of `finding`, found at `span`: its words are the finding's. It takes the home's own type, so that the error's kind and the finding's agree whoever calls. (The other
    /// three kinds get a maker each with their first finding.)
    pub fn of(span: Span, finding: Finding) -> ScopeError {
        ScopeError {
            span,
            message: crate::message::Message::of(finding),
            kind: ScopeErrorKind::Scope,
        }
    }

    /// [`ScopeError::of`] in a change that converts a place: `old` is the expression that made the message before ([`crate::elab::error::ElabError::of_checked`], which looks).
    pub(crate) fn of_checked(
        span: Span,
        finding: Finding,
        old: impl FnOnce() -> crate::message::Message,
    ) -> ScopeError {
        ScopeError {
            span,
            message: crate::elab::error::ElabError::of_checked(span, finding, old).message,
            kind: ScopeErrorKind::Scope,
        }
    }
}

/// A part of an operator's name. (A free function, and known as `crate::scope::name_part`, so that another file which finds something of an operator can call it.)
pub(crate) fn name_part(part: &str) -> crate::matter::NamePart {
    crate::matter::NamePart::of(part)
}

/// Puts `note` after `message`, and notes it as data ([`crate::matter::Added::NotedByTheScopeChecker`]).
pub(super) fn noting(message: &mut crate::message::Message, note: home::Note) {
    let added = crate::matter::Added::NotedByTheScopeChecker { note };
    message.adding(|| Some(added.clone()), |message| added.apply(message));
}

/// `name` as a text writes it, escaped where it must be: how a finding states every name of the language.
fn written(name: &str) -> String {
    crate::names::shown(name).into_owned()
}

/// An operator, by the name that the table of operators keeps for it (`fixity::Operators::name`), by its spelling alone. The operator parser does not ask what the name denotes where it
/// refuses: it knows an operator by its number in the table.
pub(crate) fn operator_named(kept: &str) -> NamedItem {
    let behind = (kept.strip_prefix("package.")).map(crate::names::written_behind_package);
    NamedItem::made(None, None, behind.unwrap_or_else(|| written(kept)), false)
}

/// [`operator_named`] with no escape added: one sentence of the operator parser's prints the name so.
pub(crate) fn operator_as_kept(kept: &str) -> NamedItem {
    NamedItem::made(None, None, kept.to_string(), false)
}

/// A finding with no data, named by one byte, which goes where a sentence went: `self.err(span, Plain::…)`, `self.is_no_pattern(span, Plain::…)`. The finding is made out of line. For a
/// place that hands its message on, to `is_no_pattern` or into a [`ScopeError`] that it builds by hand, where [`Scoper::finds_cold`], which makes the whole refusal, does not fit.
#[derive(Clone, Copy)]
pub(super) enum Plain {
    ConstructorExpectedAtTheHead,
    NameBeingDeclaredInAPattern,
    BoundVariableInAPattern,
    ItemInAPattern,
    ModuleBlockDeclaresNothing,
    UnfoldingLineOfAMember,
    UnfoldingLineOutOfPlace,
    SecondUnfoldingLine,
    NumeralInAPattern,
    QuotedTextInAPattern,
    RestInARecordsValue,
    ListOfATacticInSquareBrackets,
    NestedActionInAPattern,
    NestedActionWhereTheArrowIsAName,
    NestedActionCannotBeLifted,
    NestedActionWithNoDoBlock,
    GoesOnBehindADoBlock,
    NotAPattern,
    PatternExpected,
    ImplicitPatternOfAnotherForm,
    InstanceArgumentWithNoValue,
    HypothesisPatternOfAnotherForm,
    HypothesisPatternInATuple,
    ComponentOfATuplePatternIsNoPattern,
    PatternOfALambdaOrALetOfAnotherForm,
}

impl From<Plain> for crate::message::Message {
    #[inline(never)]
    fn from(which: Plain) -> Self {
        let finding = match which {
            Plain::ConstructorExpectedAtTheHead => Finding::ConstructorExpectedAtTheHead,
            Plain::NameBeingDeclaredInAPattern => Finding::NameBeingDeclaredInAPattern,
            Plain::BoundVariableInAPattern => Finding::BoundVariableInAPattern,
            Plain::ItemInAPattern => Finding::ItemInAPattern,
            Plain::ModuleBlockDeclaresNothing => Finding::ModuleBlockDeclaresNothing,
            Plain::UnfoldingLineOfAMember => Finding::UnfoldingLineOfAMember,
            Plain::UnfoldingLineOutOfPlace => Finding::UnfoldingLineOutOfPlace,
            Plain::SecondUnfoldingLine => Finding::SecondUnfoldingLine,
            Plain::NumeralInAPattern => Finding::NumeralInAPattern,
            Plain::QuotedTextInAPattern => Finding::QuotedTextInAPattern,
            Plain::RestInARecordsValue => Finding::RestInARecordsValue,
            Plain::ListOfATacticInSquareBrackets => Finding::ListOfATacticInSquareBrackets,
            Plain::NestedActionInAPattern => Finding::NestedActionInAPattern,
            Plain::NestedActionWhereTheArrowIsAName => Finding::NestedActionWhereTheArrowIsAName,
            Plain::NestedActionCannotBeLifted => Finding::NestedActionCannotBeLifted,
            Plain::NestedActionWithNoDoBlock => Finding::NestedActionWithNoDoBlock,
            Plain::GoesOnBehindADoBlock => Finding::GoesOnBehindADoBlock,
            Plain::NotAPattern => Finding::NotAPattern,
            Plain::PatternExpected => Finding::PatternExpected,
            Plain::ImplicitPatternOfAnotherForm => Finding::ImplicitPatternOfAnotherForm,
            Plain::InstanceArgumentWithNoValue => Finding::InstanceArgumentWithNoValue,
            Plain::HypothesisPatternOfAnotherForm => Finding::HypothesisPatternOfAnotherForm,
            Plain::HypothesisPatternInATuple => Finding::HypothesisPatternInATuple,
            Plain::ComponentOfATuplePatternIsNoPattern => {
                Finding::ComponentOfATuplePatternIsNoPattern
            }
            Plain::PatternOfALambdaOrALetOfAnotherForm => {
                Finding::PatternOfALambdaOrALetOfAnotherForm
            }
        };
        ScopeError::of(Span::default(), finding).message
    }
}

impl Scoper<'_, '_> {
    /// [`Self::err`] of a finding.
    pub(super) fn finds<T>(&self, span: Span, finding: Finding) -> SResult<T> {
        Err(ScopeError::of(span, finding))
    }

    /// [`Self::finds`] in the change that converts the place. `old`: [`ScopeError::of_checked`].
    pub(super) fn found<T>(
        &self,
        span: Span,
        finding: Finding,
        old: impl FnOnce() -> crate::message::Message,
    ) -> SResult<T> {
        Err(ScopeError::of_checked(span, finding, old))
    }

    /// [`Self::finds`] with the finding made OUT OF LINE. A finding is built by value, at the size of the largest variant, and so are its words' temporaries: inlined, they would lie in
    /// the frame of the function that refuses. Many functions of the scope checker recurse as deep as the text nests, and how deep a text may nest hangs on their frames
    /// (docs/elaborator/messages-as-data.md, section 6).
    #[cold]
    #[inline(never)]
    pub(super) fn finds_cold<T>(
        &self,
        span: Span,
        finding: impl FnOnce(&Self) -> Finding,
    ) -> SResult<T> {
        self.finds(span, finding(self))
    }

    /// [`Self::finds_cold`] in the change that converts the place. `old`: [`ScopeError::of_checked`].
    #[expect(
        dead_code,
        reason = "kept for the next refusal that moves from words to data, where it compares the old words with the new"
    )]
    #[cold]
    #[inline(never)]
    pub(super) fn found_cold<T>(
        &self,
        span: Span,
        finding: impl FnOnce(&Self) -> Finding,
        old: impl FnOnce(&Self) -> crate::message::Message,
    ) -> SResult<T> {
        self.found(span, finding(self), || old(self))
    }

    /// The name that the author wrote at the token `tok`, by its spelling alone: a binder's, a label's, that of something which is being declared, or one that stands where another kind of
    /// thing is read. What it names, if anything, is not looked at.
    pub(super) fn named_at(&self, tok: TokIx) -> NamedItem {
        match self.toks.kind(tok) {
            crate::token::TokKind::Name => Self::name_spelling(self.text(tok)),
            _ => Self::label_spelling(self.text(tok)),
        }
    }

    /// A record's label ([`crate::names::label`]).
    pub(super) fn label_spelling(label: &str) -> NamedItem {
        Self::as_it_is_kept(&crate::names::label(label))
    }

    /// The name in scope that is spelled as `part`, a part of an operator's name, and that was found to be `visible`: the item, where it is one.
    pub(super) fn name_that_a_part_hides(&self, part: &str, visible: &Visible) -> NamedItem {
        match visible {
            Visible::Global(g) => self.item(*g, written(part)),
            // (a constructor that shares its spelling with no other is held so too)
            Visible::Cons(one) if one.len() == 1 => self.item(one[0], written(part)),
            _ => Self::name_spelling(part),
        }
    }

    /// The spelling `name` of one name, no path, which a sentence states and which is not looked up.
    pub(super) fn name_spelling(name: &str) -> NamedItem {
        NamedItem::made(None, None, written(name), false)
    }

    /// A name of the prelude or a symbol of the syntax, with no escape.
    pub(super) fn word_of_antts(word: &str) -> NamedItem {
        NamedItem::made(None, None, word.to_string(), false)
    }

    /// The name by which a call names its tactic, bare or by a path, as antt keeps it. (With no escape: a path may begin with the keyword `package`, which the writer of names would
    /// take for a segment and escape. So a tactic that is brought in as `«in»` is still shown as `in`.)
    pub(super) fn tactic_as_called(written: &str) -> NamedItem {
        NamedItem::made(None, None, written.to_string(), false)
    }

    /// A fixity as data, if there is one.
    pub(super) fn fixity_declared(fixity: Option<Fixity>) -> Option<home::Fixity> {
        fixity.map(|Fixity { assoc, level }| home::Fixity {
            assoc: match assoc {
                cst::Assoc::Non => home::Assoc::Non,
                cst::Assoc::Left => home::Assoc::Left,
                cst::Assoc::Right => home::Assoc::Right,
            },
            level,
        })
    }

    /// A string that a host gave where a name was wanted: kept exactly as given, with no escape added, because the string itself is what is wrong.
    pub(super) fn as_the_host_gave_it(given: &str) -> NamedItem {
        NamedItem::made(None, None, given.to_string(), false)
    }

    /// A name or a key as the caller holds it, with nothing added: the sentence prints it so.
    pub(super) fn as_it_is_kept(name: &str) -> NamedItem {
        NamedItem::made(None, None, name.to_string(), false)
    }

    /// A word of a tactic's own syntax, such as an option's `depth`. It is no name of the language: a call writes it bare, and it is spelled as it is.
    pub(super) fn word_of_a_tactic(word: &str) -> NamedItem {
        NamedItem::made(None, None, word.to_string(), false)
    }

    /// The module that declares `g`, by its whole name, where this check knows it: as [`Self::notes_the_home_of`] finds it, by what the session says of the item's file
    /// ([`Self::with_homes`]), or else by a module at hand that is that file. NOT KNOWN of an item that a module passes on from another which is not at hand, in the check of a term that a
    /// host hands over: `Entry::term` says of no file which module it is. (To say it there would also move what [`Self::field_refused`] and the list of what names led to go by.)
    pub(super) fn home_of(&self, g: GlobalId) -> Option<&str> {
        let file = self.globals.file_of(g);
        if file == self.file {
            // (Rows are added in order, and what `GlobalTable::rewind` takes out again was added within one module. So the item is the module's that was begun last at or before its row.)
            let begun = (self.modules_begun.iter().rev()).find(|(from, _)| *from <= g.0);
            return begun
                .map(|(_, module)| module.as_str())
                .or(self.module_name.as_deref());
        }
        if file == crate::session::PRIM_FILE {
            return Some(crate::session::PRIM_MODULE_NAME);
        }
        self.module_of_the_file(file)
    }

    /// The item `g`, which the sentence spells `spelled`. Its whole name is its module's name and then its own ([`crate::session::Checked::kernel_name`]): the name by which the kernel
    /// holds it, or would if it held such a thing (of a `ruleset` and a tactic it never hears). It has one where this check knows the module.
    pub(super) fn item(&self, g: GlobalId, spelled: String) -> NamedItem {
        let (home, row) = (self.home_of(g), self.globals.get(g));
        let whole = home.map(|home| match row.kind {
            // (a field's row has the field's name alone; the kernel holds its projection function behind the record's name)
            GlobalKind::Field { record, .. } => {
                format!("{home}.{}.{}", self.globals.get(record).name, row.name)
            }
            _ => format!("{home}.{}", row.name),
        });
        NamedItem::made(whole.as_deref(), home, spelled, false)
    }

    /// The item `g`, which the sentence spells by its own name, with no module before it.
    pub(super) fn item_by_its_own_name(&self, g: GlobalId) -> NamedItem {
        self.item(g, written(self.globals.get(g).name))
    }

    /// [`OwnerBehind`] as data.
    pub(super) fn owner(&self, of: &OwnerBehind<'_>) -> home::Owner {
        home::Owner {
            kind: of.kind.clone(),
            item: self.item(of.item, of.written.to_string()),
        }
    }

    /// The name `step`, which a line writes and a table was asked for, and to which the table's rows `rows` answer. Where one row does, the name is that item's. Where none does, or
    /// several constructors share the spelling, it is a spelling alone.
    pub(super) fn named_by(&self, step: &str, rows: &[&Import]) -> NamedItem {
        match rows {
            [one] => self.item(one.global, written(step)),
            _ => NamedItem::made(None, None, written(step), false),
        }
    }

    /// A name of the text, dotted or not, as antt prints such a name ([`Dotted`]), by its spelling alone: it was found to name nothing, or what it names is not what the sentence is about.
    pub(super) fn dotted_name(name: Dotted<'_>) -> NamedItem {
        NamedItem::made(None, None, name.to_string(), false)
    }

    /// A word of an import line that names nothing yet: the name that something gets here, or a path that is still to be walked.
    pub(super) fn word(word: &ImportWord<'_>) -> NamedItem {
        NamedItem::made(None, None, written(word.text), false)
    }

    /// What stands where a name of syntax is to stand. With the shape of one, `⟦◌⟧` or `quote {◌}`, it is no name of the language: it has no escaped form, and is spelled as its plug-in or
    /// the line gives it. So is whatever else holds white space or a bracket, as a host's leaf may give: it has no written form, and the writer of names would take
    /// its braces for a set of names. The rest is stated as a name is.
    pub(super) fn name_of_syntax(name: &str) -> NamedItem {
        let no_name = |c: char| {
            c.is_whitespace() || matches!(c, '(' | ')' | '{' | '}' | '⦃' | '⦄' | '[' | ']')
        };
        let spelled = match crate::plugin::shape(name).is_some() || name.contains(no_name) {
            true => name.to_string(),
            false => written(name),
        };
        NamedItem::made(None, None, spelled, false)
    }

    /// The module whose table is `table`, spelled by its whole name.
    pub(super) fn module_had(&self, table: &ModuleExports) -> NamedModule {
        self.module_spelled(table, &table.module)
    }

    /// The module `name`, a whole name, of which no table need be at hand.
    pub(super) fn module_by_its_name(&self, name: &str) -> NamedModule {
        self.module_named_so(name, name)
    }

    /// [`Self::module_spelled`] of the module `name`, of which no table need be at hand.
    pub(super) fn module_named_so(&self, name: &str, as_it_says: &str) -> NamedModule {
        NamedModule(NamedItem::made(
            Some(name),
            None,
            written(&self.mounts.written(as_it_says)),
            false,
        ))
    }

    /// The module whose table is `table`, which the sentence spells `as_it_says`: the last name of its path, or the path as a line names it.
    pub(super) fn module_spelled(&self, table: &ModuleExports, as_it_says: &str) -> NamedModule {
        self.module_named_so(&table.module, as_it_says)
    }

    /// The module whose table is `table`, which the sentence spells by `text`: a path that is already as a text writes it, its escapes in place, perhaps behind `package.`.
    pub(super) fn module_in_text(table: &ModuleExports, text: String) -> NamedModule {
        NamedModule(NamedItem::made(Some(&table.module), None, text, false))
    }

    /// A line brings the module whose table is `table` in under `under`. (How the line writes the module is not in hand where this is asked: most callers of
    /// [`Self::qualifier_is_new`] give it the module's whole name.)
    pub(super) fn module_brought(
        &self,
        under: &ImportWord<'_>,
        table: &ModuleExports,
    ) -> Box<home::ModuleBrought> {
        Box::new(home::ModuleBrought {
            module: self.module_had(table),
            under: Self::word(under),
        })
    }

    /// How far the item `it` of the line `i` is read: the line takes it from the module whose table is `taken_from`, and the walk down its path has come to `stood_in`, which was
    /// asked for `name`.
    pub(super) fn leaf_read(
        &self,
        i: &ImportWords<'_>,
        it: &ImportItem<'_>,
        taken_from: &ModuleExports,
        stood_in: &ModuleExports,
        name: NamedItem,
    ) -> Box<home::Leaf> {
        // (behind the word `syntax` stand names of syntax)
        let word = |word: &ImportWord<'_>| match it.syntax {
            true => Self::name_of_syntax(word.text),
            false => Self::word(word),
        };
        Box::new(home::Leaf {
            taken_from: self.module_spelled(taken_from, i.module.name.characters()),
            path: word(&it.name),
            renamed: it.rename.as_ref().map(word),
            public: i.public,
            unfoldable: i.unfoldable,
            syntax: it.syntax,
            to_bring: i.form.map(|form| match form {
                LeafForm::Module => home::ToBring::AModule,
                LeafForm::Item => home::ToBring::AnItem,
            }),
            came: match i.written {
                Some(_) => home::Came::Written,
                None => home::Came::AsData,
            },
            module_at: i.module.at,
            stood_in: self.module_had(stood_in),
            name,
        })
    }

    /// The line `i`, whose one leaf `it` stands in no list, as a text writes it with what the leaf brings in a list. It bears the marks of the line that was written, or it would
    /// pass on less. `rooted`: [`Leaf::written`]. `table`: the module in whose table the path ended. `name`: what of the path is left there. With `member` that is a member of the item
    /// which the path names before it, and the list has both, `N.s`, so that what stands before the list is a module's path.
    pub(super) fn with_what_it_brings_in_braces(
        &self,
        i: &ImportWords<'_>,
        it: &ImportItem<'_>,
        rooted: &str,
        table: &ModuleExports,
        (name, member): (&str, bool),
    ) -> Box<crate::message::Import> {
        let whole = format!("{}.{}", i.module.name, it.name.text);
        let before = (whole.strip_suffix(name))
            .and_then(|before| before.strip_suffix('.'))
            .expect("the path ends in the name");
        let (path, brought) = match member {
            false => (before, name.to_string()),
            true => {
                let (path, item) = before.rsplit_once('.').expect("a module and an item");
                (path, format!("{item}.{name}"))
            }
        };
        let line =
            crate::message::Import::of(&table.module, &brought).marked(i.public, i.unfoldable);
        let line = match it.rename {
            Some(new) => line.name_as(new.text),
            None => line,
        };
        Box::new(self.by_a_leafs_path(line, path, rooted))
    }

    /// The line that brings the module `module` itself, for a leaf of the line `i` that stands in braces and whose path `whole` ends at that module: the path with no braces, with the
    /// line's `pub` and the leaf's new name `rename`. (An `unfoldable` has been refused by then.) `rooted`: [`Leaf::written`].
    pub(super) fn on_a_line_of_its_own(
        &self,
        i: &ImportWords<'_>,
        whole: &str,
        rename: Option<&str>,
        rooted: &str,
        module: &str,
    ) -> Box<crate::message::Import> {
        let line = crate::message::Import::module(module).marked(i.public, false);
        // (With no new name the line brings the module under the last name of its path, which is another than the module's own where a row passes the module on under one.)
        let under = rename.unwrap_or_else(|| whole.rsplit('.').next().unwrap_or(whole));
        let line = line.module_as(under);
        Box::new(self.by_a_leafs_path(line, whole, rooted))
    }

    /// The `use` line for the item `name` of `module`; the rest as for [`Self::on_a_line_of_its_own`].
    pub(super) fn its_namesake(
        &self,
        i: &ImportWords<'_>,
        (whole, name): (&str, &str),
        rename: Option<&str>,
        rooted: &str,
        module: &str,
    ) -> Box<crate::message::Import> {
        let mut line = crate::message::Import::of(module, name).marked(i.public, i.unfoldable);
        line.name_as = rename.map(str::to_string);
        Box::new(self.by_a_leafs_path(line, whole, rooted))
    }

    /// `line`, naming its module by `path`, which is a leaf's path or the beginning of one. It begins at a library, also where the leaf goes through a name of the file's own scope,
    /// so it is not the author's text, and is spelled as any line that antt advises, unless the author wrote `package.` ([`Self::behind_the_authors_package`]). `rooted`:
    /// [`Leaf::written`].
    fn by_a_leafs_path(
        &self,
        line: crate::message::Import,
        path: &str,
        rooted: &str,
    ) -> crate::message::Import {
        match rooted.is_empty() {
            true => self.spelled_for_now(line.by_the_path(path)),
            false => self.behind_the_authors_package(line, path),
        }
    }

    /// The remark for a refused `use` path whose first name `first` a glob brings: `glob` is that glob's path from a library's name on, without its `.*`, and `table` is the module's table that
    /// it brings `first` from.
    pub(super) fn brought_by_a_glob_alone(
        &self,
        glob: &str,
        table: &ModuleExports,
        first: &str,
    ) -> Box<home::BroughtByAGlobAlone> {
        let begin = self.on_a_line(&format!("{}.{}", table.module, Unmarked::of(first)));
        Box::new(home::BroughtByAGlobAlone {
            glob: NamedItem::made(None, None, written(glob), false),
            first: NamedItem::made(None, None, written(first), false),
            begin: NamedItem::made(None, None, begin, false),
        })
    }

    /// `line`, spelled for the text as far as that is known now, as [`Self::on_a_line`] spells a path. [`Self::file`] spells it again when all of the text has been read.
    fn spelled_for_now(&self, mut line: crate::message::Import) -> crate::message::Import {
        if self.mentioned.is_some() {
            self.own_scope().spell(&mut line);
        }
        line
    }

    /// `line`, naming its module by `path` behind the `package.` that the author wrote. In a file that is kept as the author's text, whatever the file covers. For a leaf that comes
    /// with a host's term the line says it as data ([`crate::message::Import::behind_package`]), and nothing spells such a line again.
    fn behind_the_authors_package(
        &self,
        line: crate::message::Import,
        path: &str,
    ) -> crate::message::Import {
        match self.mentioned {
            Some(_) => line.by_the_path_as_written(&crate::names::written_behind_package(path)),
            None => crate::message::Import {
                behind_package: true,
                ..line.by_the_path(path)
            },
        }
    }

    /// What is known of `missing`, which the module `module` does not export, if that is `Prim`; `None` of any other module. If it is `Axiom` (in a term that a front end hands over,
    /// where only a line opens that module), or a name that the built-in `Prim.Axiom` exports (`Lem`): the import that brings it, or the name under which
    /// the module is brought in already. Otherwise the reminder that `Prim` is the built-in prelude and never a library's file, so that a name which it lacks is not a user's module being
    /// shadowed. `axiom_alias`: the name under which the file brings the built-in axiom module in, if a line does, be it the module's own last name.
    pub(super) fn of_prim(
        &self,
        axiom_alias: Option<&str>,
        module: &str,
        missing: &str,
    ) -> Option<home::PrimHint> {
        if module != crate::session::PRIM_MODULE_NAME {
            return None;
        }
        let axiom = crate::session::AXIOM_MODULE_NAME;
        if missing == "Axiom" {
            return Some(match axiom_alias {
                Some(alias) => home::PrimHint::AxiomIsBroughtInAs {
                    alias: NamedItem::made(None, None, written(alias), false),
                },
                None => home::PrimHint::AxiomIsNotOpen {
                    add: crate::message::Import::module(axiom),
                },
            });
        }
        if missing == "Native" {
            return Some(home::PrimHint::NoSuchExtension);
        }
        // (a built-in module's table)
        #[expect(
            clippy::disallowed_methods,
            reason = "the build's own table: it goes with the build, which every cached file states"
        )]
        let the_axiom_modules = (self.available.get(axiom))
            .and_then(|e| e.as_ref().ok())
            .map_or(Vec::new(), |e| e.named(missing));
        Some(match the_axiom_modules.is_empty() {
            false => home::PrimHint::BelongsToTheAxiomModule {
                name: self.named_by(missing, &the_axiom_modules),
                add: crate::message::Import::of(axiom, missing),
            },
            true => home::PrimHint::PrimIsThePrelude,
        })
    }

    /// The import `i` clashes with an earlier one ([`Imports::clash`]).
    pub(super) fn clash_found(
        &self,
        i: &Import,
        (earlier, clash): &(GlobalId, Clash),
    ) -> Box<home::Clash> {
        // a constructor by a qualifier of this file's, or else after the module that a line of this file took it from,
        // as that line writes the module
        let origin = |g: GlobalId| {
            let spelled = (self.frames.qualifiers().into_iter())
                .chain(self.taken_from.in_words())
                .find_map(|(q, e)| {
                    let all = self.asked.all_of(e).names_for(self.globals.file_of(g));
                    let export = all.into_iter().find(|export| export.global == g)?;
                    Some(format!("{}.{}", written(q), written(&export.spelling)))
                })
                .unwrap_or_else(|| written(self.globals.get(g).name));
            self.item(g, spelled)
        };
        let declared = Self::fixity_declared;
        Box::new(home::Clash {
            was: origin(*earlier),
            is: origin(i.global),
            under: NamedItem::made(None, None, written(&i.spelling), false),
            why: match clash {
                Clash::OneType(sort) => home::WhyTheyClash::OneType {
                    data_type: self.item(*sort, written(self.globals.get(*sort).name)),
                },
                Clash::Fixity(f) => home::WhyTheyClash::Fixities {
                    was: declared(*f),
                    is: declared(i.fixity),
                },
            },
        })
    }
}
