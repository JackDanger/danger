// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the scope checker hands on, group by group, and to whom ([`Admit`]).

use super::*;

/// An anonymous parametrized block the group stands in.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
pub struct ModuleId(pub u32);

impl ModuleId {
    /// The number of a `module` line's block. `Builder::module_group` never gives it.
    pub const OF_THE_LINE: ModuleId = ModuleId(u32::MAX);

    pub(crate) fn is_named(self) -> bool {
        self.0 >= antt_tree::rows::Block::NAMED && self.0 < u32::MAX - 1
    }
}

/// A declaration group ready for elaboration, with its own term arena. It, its kind and a clause are compared and
/// printed by loops (`scope/nested.rs`).
pub struct Scoped {
    pub ast: Ast,
    pub kind: ScopedKind,
    /// not marked `pub`: its names are for its module and the modules below it. Each member of a `mutual` block says
    /// so for itself; for the block's wrapper, which takes no `pub`, it is always `false` (`Scoper::marks`).
    pub private: bool,
    /// `opaque` and the `unfolding` line as written on a function's signature; the default (neither) on every other kind
    /// of group
    pub sealing: Sealing,
    /// level parameter names in scope for it (enclosing modules' first)
    pub levels: Vec<TokIx>,
    /// the enclosing `module _` blocks, outermost first, each with its telescope scoped into
    /// this group's arena — the leading local context of every term below (spec §4.12) — and the
    /// number of level parameters it declares (the leading ones of `levels`, in the same order).
    /// Two groups share exactly the parameters of the modules they have in common.
    pub modules: Vec<(ModuleId, Vec<Binder>, u32)>,
    /// fixities declared for the group's names in their block (exported with the names)
    pub fixities: Vec<(TokIx, Fixity)>,
    /// the names that `open` lines above the group brought and that are in force where it stands: a text about the group writes
    /// such a field by its name, unless the line was refused: the reader binds such a name, so it is listed, and it only hides what is
    /// spelled like it. And the operators among the parameters and the definitions of the blocks around it.
    /// Empty for a `where`-bound function's group, whose clause's group lists them, and for a group
    /// that is handed over as data
    pub opened: Vec<OpenedHere>,
}

/// Whether `message` refuses a text for an operator whose fixity an `open` line of a `where` block did not bring, or for a name that an `open` line of a record may bring.
pub(crate) fn left_unparsed(message: &crate::message::Message) -> bool {
    use crate::matter::{Matter, scope::Finding};
    matches!(message.matter(), Some(Matter::Scope(found)) if matches!(**found, Finding::RecordOfAnOpenIsNotTold { .. } | Finding::RecordOfAnOpenedFieldIsNotTold))
}

/// Operators, each with its fixity if it has one ([`Admit::operators`]).
pub(super) type WithFixities<T> = Vec<(T, Option<Fixity>)>;

/// A name that an `open` line brought ([`Scoped::opened`]). Or a parameter or a definition of the enclosing `module _` blocks that is an operator
/// and can be used in operator form where the group stands: then `head` is that, there are no `labels`, and there is no `field`. Or, likewise but no `operator`, the names by which a host's
/// text writes a definition or a variable ([`crate::session::entry::GuestScope`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenedHere {
    pub name: String,
    /// the head of the opened value; or the operator itself; of a refused line, the row that stands for its value
    pub head: OpenedFrom,
    /// the labels of the opened value's projections, in order, and then the field's
    pub labels: Vec<String>,
    /// For a path that a host lends: the parameter of the blocks that its first name means, counted as in `head`. None if that name means no parameter.
    pub through: Option<u32>,
    /// the field's entry (its projection function `R.f`); of a line that the scope checker refused, the row that stands for its value. A label of a
    /// record type with no name has no entry, nor has a name whose line was not typed
    pub field: Option<GlobalId>,
    /// the name is an operator's, and can be used in operator form where the group stands: a fixity for it is in force or it
    /// needs none, and it shares no name part with another operator of the file or of its imports
    pub operator: bool,
    /// the fixity that is in force for the name where the group stands, if one is
    pub fixity: Option<Fixity>,
    /// The group's own text binds this spelling (`Declared::rebinds`): the field is never printed by it, yet an unnamed binder still
    /// may not take it, if it is a [`OpenedHere::spelling`]. Set by the session when it admits the group; `false` as the scope checker hands the list over. (It says nothing of an
    /// operator of the blocks' own, which is written by its own name in any case.)
    pub bound_in_the_group: bool,
    /// a host lends it to some term of the group ([`crate::ast::Guest::lent`])
    pub lent: bool,
    /// how many of the group's blocks stand around its line: their parameters do not see the name
    pub under: u32,
}

impl OpenedHere {
    /// The name stands for a field: an `open` line brought it, or a host lends it as a path. Or a `use` line brought it ([`OpenedFrom::Used`], [`OpenedFrom::UsedBehind`]).
    pub fn by_an_open(&self) -> bool {
        !self.labels.is_empty()
            || matches!(self.head, OpenedFrom::Used(..) | OpenedFrom::UsedBehind(_))
    }

    /// The name, for whoever asks what a spelling means at the place. None for a qualifier of the header, of which the header is asked: it is listed only
    /// while some path behind it passes terms, and a checked file is not held to that.
    pub(crate) fn spelling(&self) -> Option<&str> {
        match &self.head {
            OpenedFrom::UsedBehind(all) if all.of_the_header => None,
            _ if self.name.is_empty() => None,
            _ => Some(&self.name),
        }
    }

    /// `all` in the parameters of the block number `k`: a name from further in is taken, and nothing is written by it. `None`: there is none.
    pub(crate) fn above(all: &[OpenedHere], k: usize) -> Option<Arc<[OpenedHere]>> {
        let (here, further_in): (Vec<_>, Vec<_>) = all.iter().partition(|o| o.under as usize <= k);
        let taken = |o: &OpenedHere, name: &str| OpenedHere {
            name: name.to_string(),
            head: OpenedFrom::UsedBehind(Default::default()),
            labels: Vec::new(),
            field: None,
            operator: false,
            ..o.clone()
        };
        let each = |o: &&OpenedHere| Vec::from_iter(o.spellings().map(|name| taken(o, name)));
        let taken = further_in.iter().flat_map(each);
        (!further_in.is_empty()).then(|| here.into_iter().cloned().chain(taken).collect())
    }

    /// [`Self::spelling`]; of an entry with no name, the names that it lists.
    pub(crate) fn spellings(&self) -> impl Iterator<Item = &str> {
        let listed = match &self.head {
            OpenedFrom::UsedBehind(all) if self.name.is_empty() => &all.paths[..],
            _ => &[],
        };
        (self.spelling().into_iter()).chain(listed.iter().map(|it| &*it.1))
    }
}

/// The head of a value that an `open` line opened, or an operator of the blocks' own ([`OpenedHere`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OpenedFrom {
    /// a parameter of the enclosing `module _` blocks, counted from the first of the outermost
    Parameter(u32),
    Global(GlobalId),
    /// an item that a `use` line among the declarations brought, or one that passes terms
    Used(GlobalId, Passes),
    /// the items behind a module's name that such a line brought, or those of them that pass terms
    UsedBehind(Arc<UsedBehind>),
    /// a variable that a host lends behind a name, or whatever it lends behind a variable's, or lends or brings under a name of the prelude's
    Lent,
}

impl OpenedFrom {
    /// The rows that list the arguments which it passes.
    pub(crate) fn lines(&self) -> Vec<GlobalId> {
        match self {
            OpenedFrom::Used(_, passes) => passes.rows().map(GlobalId).collect(),
            OpenedFrom::UsedBehind(all) => all.lines.clone(),
            _ => Vec::new(),
        }
    }
}

/// Paths, each with its item and what it passes, in the order of the items. The groups in the line's scope share it.
#[derive(Debug, Default)]
pub struct UsedBehind {
    pub(crate) paths: Vec<(GlobalId, String, Passes)>,
    /// [`OpenedFrom::lines`], each once
    pub(crate) lines: Vec<GlobalId>,
    /// the line was read with the header, and not where declarations are read; or the name is a named block's
    pub(crate) of_the_header: bool,
    /// what stands for them in a group's key
    pub(crate) in_a_key: std::sync::OnceLock<antt_text::hash::Digest>,
}

impl PartialEq for UsedBehind {
    fn eq(&self, other: &UsedBehind) -> bool {
        std::ptr::eq(self, other)
            || (self.of_the_header, &self.paths) == (other.of_the_header, &other.paths)
    }
}

impl Eq for UsedBehind {}

/// How a dotted name begins that is read by what a host lends ([`Scoper::lent_as`]).
pub(crate) struct LentAs<'s, 't> {
    /// how many names of the text the paths read; together they mean `means` with the projections `fields`
    pub read: usize,
    pub means: Lent<'t>,
    pub fields: &'s [String],
    /// how many of those lead to `means`: fewer than `read` where the last path only adds fields to the thing that it stands behind
    pub(super) reached: usize,
    /// how many names came before one that is also a member of the type reached so far, if one did
    pub a_member: Option<usize>,
}

/// What a function's signature says of unfolding (spec §4.14).
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Sealing {
    /// it is abstract: it equals its body only where a declaration unfolds it. In text every definition is, unless it is
    /// marked `abbrev`; then it has no symbol of its own, and unfolds wherever all that its line names does (with
    /// no line, everywhere). A group that is handed over as data is abstract only if its maker says so
    /// (`crate::build::Group::set_abstract`)
    pub opaque: bool,
    /// marked `unfoldable`: whoever can name it may unfold it. Any other abstract definition is unfolded in its own module
    /// and the modules below it alone
    pub unfoldable: bool,
    /// the definitions named on the `unfolding` line under its signature, each with the place of its name, and then those on the lines of the
    /// `module _` blocks around it (`Scoper::with_the_blocks_lines` has their places): the body, and not the type, is elaborated with them unfolded
    pub unfolding: Vec<(Span, GlobalId)>,
    /// it is an `axiom`: a signature with no clause, which is admitted by its type alone and which
    /// nothing can unfold. It is then `opaque`, not `unfoldable`, and unfolds nothing
    pub axiom: bool,
    /// nobody would edit it, so antt spares two of the runs that add advice to a refusal
    /// (`crate::build::Group::no_unfolding_help` says which). Always false for a group that is read from a text
    pub no_help: bool,
    /// marked `pattern`: its name may head a pattern
    pub pattern: bool,
    /// marked `instance`. The one mark that a member of a `mutual` block or a `where`-bound function has for itself
    pub instance: bool,
    /// `unfolding K = (f, g)`: it declares its symbol alone, and takes nothing of its blocks; its type is a blank ([`crate::build::Group::bundle`])
    pub bundle: bool,
}

impl Sealing {
    /// Of the row of a function's group.
    pub(crate) fn kind(&self) -> GlobalKind {
        match self.bundle {
            true => GlobalKind::Bundle,
            false => GlobalKind::Def,
        }
    }

    /// `pattern` and `instance`
    pub(crate) fn marks(&self) -> (bool, bool) {
        (self.pattern, self.instance)
    }

    /// Whether it says more than `instance`.
    pub(crate) fn speaks_of_a_body(&self) -> bool {
        let instance = self.instance;
        *self
            != Sealing {
                instance,
                ..Sealing::default()
            }
    }

    /// True for an `abbrev` with no `unfolding` line, which unfolds everywhere. Ask it only of a function's or a
    /// `mutual` block's own `Sealing`: every other group, and each member of a block, has the default, which also answers
    /// true.
    pub fn everywhere(&self) -> bool {
        !self.opaque && self.unfolding.is_empty()
    }
}

#[derive(Clone)]
pub enum ScopedKind {
    /// a signature and the clauses that followed it
    Function {
        name: TokIx,
        ty: TmRef,
        clauses: Vec<Clause>,
    },
    Data(DataDecl),
    Record(RecordDecl),
    /// the members were scoped with each other's names visible as siblings
    Mutual(Vec<Scoped>),
    /// an `open t use {…}`: the session checks that the opened value `openee` (scoped at the open's own depth, in this group's arena) is of a
    /// record type which has the fields; `names` is the list, which has at least one name. Under the
    /// first a failure is reported where nothing is defined. With `defines` (a value that is more than a variable or a
    /// definition with projections) the group admits the value as a definition under that name, which no text can write: it has the type
    /// that the value synthesizes, and unfolds everywhere. Without, nothing is admitted
    ///
    /// `record`: the declared record that a front end says the value is of. A text says none
    Open {
        record: Option<GlobalId>,
        openee: TmRef,
        names: Vec<OpenedName>,
        defines: Option<TokIx>,
    },
    /// a `ruleset S = L`: nothing for the kernel — the session reads the members off `list`, a rewriting form's list
    /// scoped like any expression, and enters them in `S`'s row
    Ruleset {
        name: TokIx,
        list: TmRef,
    },
}

/// One name of an `open`'s list: `f`, or `f as h`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenedName {
    /// the fields of the groups that it stands in, outermost first
    pub under: std::sync::Arc<[TokIx]>,
    /// the field's name in its record
    pub field: TokIx,
    /// the name that the field gets where the `open` stands: the same token where there is no `as`
    pub name: TokIx,
    /// What [`Admit::fields_ahead`] said of it, which the declaration's own check must find too. `None`: nothing was said, or the name needs no fixity from its field.
    pub(crate) ahead: Option<RowOpened>,
}

/// [`FieldOpened::row`] and [`FieldOpened::fixity`].
pub(crate) type RowOpened = (Option<GlobalId>, Option<Fixity>);

/// The field that a name of an `open`'s list names, as the value's type says.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FieldOpened {
    /// the field's row, which has its fixity; none for a label of a record type with no name
    pub row: Option<GlobalId>,
    /// The labels of the projections by which the kernel comes to the field from the head of the value, for prints. They are more than the text writes where a
    /// record opens a field. Empty: go by the text. For the `*` of a record's own line: the one name under which the field comes.
    pub labels: Vec<String>,
    /// the fixity that a record on the way declares for the name under which it lists the field; it goes before the row's
    pub fixity: Option<Fixity>,
}

impl From<RowOpened> for FieldOpened {
    fn from((row, fixity): RowOpened) -> FieldOpened {
        let labels = Vec::new();
        FieldOpened {
            row,
            labels,
            fixity,
        }
    }
}

/// One for each name of an `open`'s list ([`Admit::fields_of_the_open`]).
pub type FieldsOpened = Vec<FieldOpened>;

#[derive(Clone)]
pub struct Clause {
    pub span: Span,
    pub lhs: ClauseLhs,
    pub body: TmRef,
    /// `where`-bound groups in order, scoped with this clause's pattern variables as extra
    /// leading locals; each is visible to the later ones and to `body` as `Head::Where`. The block's `open` lines stand among them
    pub where_: Vec<Scoped>,
}

/// The groups in its `where` block, and those in theirs, are freed by a loop, as [`crate::ast::Pat`] is
/// and for the same reason.
impl Drop for Clause {
    fn drop(&mut self) {
        let mut todo = std::mem::take(&mut self.where_);
        while let Some(mut g) = todo.pop() {
            match &mut g.kind {
                ScopedKind::Function { clauses, .. } => {
                    (clauses.iter_mut()).for_each(|c| todo.append(&mut c.where_));
                }
                ScopedKind::Mutual(members) => todo.append(members),
                ScopedKind::Data(_)
                | ScopedKind::Record(_)
                | ScopedKind::Open { .. }
                | ScopedKind::Ruleset { .. } => {}
            }
        }
    }
}

/// Copied by a loop, as [`crate::ast::Pat`] is. The derived `Clone` recurses as deep as `where` blocks
/// nest, and a front end may copy what it has built on a thread with little stack.
impl Clone for Scoped {
    fn clone(&self) -> Scoped {
        enum Step<'a> {
            Down(&'a Scoped),
            Up(&'a Scoped),
        }
        use Step::{Down, Up};
        let (mut todo, mut done) = (vec![Down(self)], Vec::new());
        while let Some(step) = todo.pop() {
            let g = match step {
                Down(g) => {
                    todo.push(Up(g));
                    todo.extend(g.below().rev().map(Down));
                    continue;
                }
                Up(g) => g,
            };
            // (the copies of the groups below it, in their order)
            let mut below = done.split_off(done.len() - g.below().count()).into_iter();
            let kind = match &g.kind {
                ScopedKind::Function { name, ty, clauses } => ScopedKind::Function {
                    name: *name,
                    ty: *ty,
                    clauses: (clauses.iter())
                        .map(|c| Clause {
                            span: c.span,
                            lhs: c.lhs.clone(),
                            body: c.body,
                            where_: below.by_ref().take(c.where_.len()).collect(),
                        })
                        .collect(),
                },
                ScopedKind::Mutual(_) => ScopedKind::Mutual(below.collect()),
                ScopedKind::Data(d) => ScopedKind::Data(d.clone()),
                ScopedKind::Record(r) => ScopedKind::Record(r.clone()),
                ScopedKind::Open {
                    record,
                    openee,
                    names,
                    defines,
                } => ScopedKind::Open {
                    record: *record,
                    openee: *openee,
                    names: names.clone(),
                    defines: *defines,
                },
                &ScopedKind::Ruleset { name, list } => ScopedKind::Ruleset { name, list },
            };
            done.push(Scoped {
                ast: g.ast.clone(),
                kind,
                private: g.private,
                sealing: g.sealing.clone(),
                levels: g.levels.clone(),
                modules: g.modules.clone(),
                fixities: g.fixities.clone(),
                opened: g.opened.clone(),
            });
        }
        done.pop().expect("the root's copy")
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClauseLhs {
    /// `f = e`
    Alias,
    /// `f p̄ = e` / `x ⊕ y = e`: one pattern per argument place, left to right (for an operator,
    /// its holes first, then any further arguments); the spans of `f`'s name parts as written
    Patterns {
        pats: Vec<ArgPat>,
        head_parts: Vec<Span>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DataDecl {
    pub name: TokIx,
    pub params: Vec<Binder>,
    /// the type after the colon: indices then `Type ℓ`
    pub ty: TmRef,
    pub cons: Vec<ConDecl>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConDecl {
    /// several names sharing one type
    pub names: Vec<TokIx>,
    /// scoped under the parameters, with the declaration's (and a mutual block's) sorts and the
    /// constructors declared before it visible as `Head::Sibling`, except where other types' constructors are meant
    pub ty: TmRef,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordDecl {
    pub name: TokIx,
    pub params: Vec<Binder>,
    pub ty: TmRef,
    /// each field's type binds the earlier fields
    pub fields: Vec<(TokIx, TmRef)>,
    /// per field: the token that binds it in the later fields' types: its label's own, unless `as` parts the two
    pub field_binders: Vec<TokIx>,
    /// per field: the fixity the body declared for it, if any
    pub field_fixities: Vec<Option<Fixity>>,
    /// per field: whether it is marked `pub`
    pub field_public: Vec<bool>,
    /// per field: the `open` line under it
    pub field_opened: Vec<Option<FieldLine>>,
}

/// The `open` line under a field of a record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldLine {
    pub public: bool,
    /// its list; none for `*`
    pub names: Vec<OpenedName>,
    /// for each of those names, the fixity that the record's body declares
    pub fixities: Vec<Option<Fixity>>,
    /// For `*`, as [`OpenedName::ahead`]: the place of the `*`, and the row of the first field that it brings, which tells the record.
    pub(crate) ahead: Option<(Span, Option<GlobalId>)>,
}

impl RecordDecl {
    /// [`GlobalKind::Field`]'s `opened`, of the field `k`.
    pub fn opened(&self, k: usize) -> Option<bool> {
        Some(self.field_opened.get(k)?.as_ref()?.public)
    }

    /// The names that the `open` lines list.
    pub fn listed(&self) -> impl Iterator<Item = &OpenedName> {
        (self.field_opened.iter().flatten()).flat_map(|line| &line.names)
    }
}

/// Token text and spans, for a session naming the globals it creates.
#[derive(Copy, Clone)]
pub struct Toks<'a> {
    src: &'a str,
    toks: &'a Tokens,
}

impl<'a> Toks<'a> {
    /// The view of a source text and its tokens. The tokens need not come from antt's lexer
    /// ([`crate::names::NameTable`] makes them for another front end), but each one's span must lie
    /// in `src` on character boundaries, since text is sliced from it.
    pub(crate) fn new(src: &'a str, toks: &'a Tokens) -> Toks<'a> {
        Toks { src, toks }
    }

    /// Whether `at` is a range of the source text on character boundaries: what may be sliced.
    pub fn holds(&self, at: Span) -> bool {
        at.holds_in(self.src)
    }

    /// Whether `at` is a place that something of these tokens' table can stand at: a range of the source text ([`Toks::holds`]), or a ticket
    /// that the table gave out. What may be reported at; only the first may be sliced.
    pub fn is_a_place(&self, at: Span) -> bool {
        at.is_a_place_of(self.src, self.toks.handles.len())
    }

    pub(crate) fn lines(&self) -> std::sync::Arc<crate::span::LineMap> {
        self.toks.lines(self.src)
    }

    /// [`Tokens::declared`]
    pub fn text(&self, t: TokIx) -> &'a str {
        self.toks.declared(self.src, t)
    }

    /// [`Tokens::text`]
    pub fn bare(&self, t: TokIx) -> &'a str {
        self.toks.text(self.src, t)
    }

    /// Where token `t` stands; for a name that stands in no text, its anchor.
    pub fn span(&self, t: TokIx) -> Span {
        self.toks.span(t)
    }

    /// The id of the binder whose name is token `t`.
    pub fn binder_id(&self, t: TokIx) -> BinderId {
        self.toks.binder_id(t)
    }

    /// Where the name that is token `t` comes from.
    pub fn origin(&self, t: TokIx) -> crate::names::Origin<'a> {
        let anchor = self.toks.span(t);
        match self.toks.generated(t) {
            Some((_, g)) if g.given => crate::names::Origin::Given {
                name: &g.text,
                by: &g.by,
                anchor,
            },
            Some((_, g)) => crate::names::Origin::Generated {
                hint: &g.text[..g.hint_len as usize],
                by: &g.by,
                anchor,
            },
            None => crate::names::Origin::Written(anchor),
        }
    }

    /// The binder `id` in words, for a message to whoever built the tree: "named at byte 12 of this
    /// text", "named `x`, a name Rattle generated, anchored at bytes 3..9".
    pub(crate) fn described(&self, id: BinderId) -> String {
        match (id.unwritten_number()).and_then(|n| self.toks.nth_generated(n)) {
            Some(g) => {
                let at = self.toks.span(g.tok);
                format!(
                    "named `{}`, a name {} {}, anchored at {}",
                    crate::names::shown(&g.text),
                    g.by,
                    if g.given { "gave" } else { "generated" },
                    at.in_words()
                )
            }
            None => id.to_string(),
        }
    }

    /// The file's source text.
    pub fn src(&self) -> &'a str {
        self.src
    }

    pub fn tokens(&self) -> &'a Tokens {
        self.toks
    }
}

/// What came of offering a scoped group to the session ([`Admit::announce`]).
#[expect(
    clippy::large_enum_variant,
    reason = "made once for a group and taken apart at once: a box would be an allocation for each group, for nothing"
)]
pub enum Announced {
    /// The session has taken the group, and these are its names, for the scope checker to bind.
    /// Either it keeps the group to admit it later, at [`Admit::admit_kept`] at the latest, or it
    /// has refused and reported it already. The group does not come back.
    Taken(Vec<(TokIx, GlobalId)>),
    /// The group is to be admitted now ([`Admit::admit`]).
    Now(Scoped),
}

/// How a pattern read a bare name ([`Admit::patterns_read`]): the name's place, and a sentence that says what it was read as.
/// - *As a new variable,* though the spelling means an item there (a definition, a type). Whoever wrote `f refl = …` where `refl` is a
///   definition, as a path library's is, may have meant a match. Told once for a spelling, of the first such variable, whatever the
///   group is refused for.
/// - *As a constructor,* because one of that spelling is in scope. Whoever wrote `f no = …` may have meant a variable. Told only where
///   the refusal is that the constructor does not fit that very place (`there_only`): most such patterns are meant.
///
/// And that `M.d.x` was read as a projection, told only where `M.d` is refused as no record (`there_only`). And that `T.below` was read as a derived definition, where `T` has such a constructor too. And that `?0` was read as a blank and not as a hole: told whether or not the elaborator refuses the group (`always`),
/// once for a group.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PatternRead {
    pub at: Span,
    pub said: String,
    pub there_only: bool,
    pub always: bool,
    /// told only if this definition takes no explicit argument
    pub(crate) of_a_constant: Option<GlobalId>,
    /// the name, if it was read as a constructor: the refusal at that very place says so too, since its line is often read alone
    pub(crate) constructor: Option<crate::matter::NamedItem>,
}

/// The note on a printed blank such as `?0`, without the quoted blank that it begins with.
pub(super) const A_PRINTED_BLANK: &str = "is no hole: antt reads it as `_`, with its arguments and projections, as it reads what a goal prints. For a hole, write `?`, or `?name` with a name that is not all digits";

impl PatternRead {
    /// Whether it says that `?0` was read as a blank: a group is told so once.
    pub(crate) fn is_of_a_printed_blank(&self) -> bool {
        self.said.ends_with(A_PRINTED_BLANK)
    }

    pub(crate) fn as_a_note(&self) -> crate::report::Note {
        use crate::report::{Note, NoteKind, is_a_warning};
        let kind = match is_a_warning(&self.said) {
            true => NoteKind::VariableLikeAConstructor,
            false => NoteKind::PatternRead,
        };
        Note::new(self.at, kind, &self.said)
    }
}

/// The session's side of the conversation.
pub trait Admit {
    /// Whether it prints terms or gives advice. If not, the header's words and [`Admit::can_stand_on_a_line`] are left out.
    fn prints(&self) -> bool {
        true
    }

    /// Offer a scoped group. A session that can tell from the group's syntax which names it
    /// declares may declare them, keep the group and admit it later, so that the scope checker
    /// goes on to the next group meanwhile. By default every group is to be admitted now.
    fn announce(
        &mut self,
        _toks: Toks<'_>,
        _globals: &mut GlobalTable,
        group: Scoped,
    ) -> Announced {
        Announced::Now(group)
    }

    /// The file's header is read, and no declaration yet. `names` are the spellings that its `use` lines brought, and `Q.x` for what a
    /// module has that they brought under the qualifier `Q`, each with what it denotes, less those that denote more than one thing
    /// (constructors that share a spelling) and those whose first segment an `open` line or a declaration anywhere in the file takes
    /// too. So each means that one item wherever it is written in the file's own blocks. By default nothing is done with them.
    ///
    /// `qualifiers`: each qualifier of the header from which a path goes down the `mod` lines, with the whole name of its module. Left out: one whose
    /// first segment something in the file takes, and one whose line comes to its module through a row of another.
    ///
    /// `covered`: the texts `Q.x` that are no way to the `x` of the module behind `Q`, since `Q` also means an item that has a member `x`.
    fn brought(
        &mut self,
        _names: &[(String, GlobalId)],
        _qualifiers: &[(String, String)],
        _covered: &[String],
    ) {
    }

    /// Said before [`Admit::brought`]: those of its names that pass levels, with what each passes, sorted; and more names, which are not listed. By default nothing is done with them.
    fn names_pass(
        &mut self,
        _names: Vec<(String, Passes)>,
        _unlisted: Vec<antt_text::show::Behind>,
    ) {
    }

    /// Said right before [`Admit::brought`], with what else the header says of words: every spelling that a `use` line of the header brings, sorted, each once: a name, its own or
    /// an `as` name, whether it denotes one item or several, and the first segment of each qualifier. Unlike what `brought` is told,
    /// these go by the file's text alone, whatever the modules that it names hold. Among them are the prelude's names that the file declares, or opens outside `where` blocks.
    /// By default nothing is done with them.
    fn header_brings(&mut self, _says: crate::elab::HeaderSays) {}

    /// Said between the two: of those spellings, the first segments of the qualifiers, sorted, each once. By the header's text alone too:
    /// also of a qualifier whose module has no row that this file sees. By default nothing is done with them.
    fn qualifiers_begin_with(&mut self, _heads: &[String]) {}

    /// Said right after [`Admit::brought`], for what a refusal proposes: each bare spelling under which a line brings a definition marked `pattern`, with that definition. By default
    /// nothing is done with them.
    fn patterns_brought(&mut self, _names: Vec<(String, GlobalId)>) {}

    /// Said after that: each definition marked `instance` that a line brings under a bare spelling. The session may enter rows in `globals` for them. By default nothing is done.
    fn instances_brought(&mut self, _: Vec<(GlobalId, Passes)>, _globals: &mut GlobalTable) {}

    /// Whether [`Admit::brought`] may lack names behind a qualifier for which [`Admit::names_pass`] has an entry.
    fn takes_names_unlisted(&self) -> bool {
        false
    }

    /// Of a row of another module. The first answer is kept for all files.
    fn held_as(&self, _g: GlobalId) -> Option<HeldAs> {
        None
    }

    /// Whether the kernel holds `g` shut, so that naming it on an `unfolding` line does something.
    fn is_sealed(&self, _g: GlobalId) -> bool {
        false
    }

    /// Said right after [`Admit::brought`]: of those spellings, the ones that an `unfolding` line of the file may write, each with the
    /// definition that it names there. They have passed the tests by which such a line is read. The spelling names a sealed definition. And it
    /// may be unfolded by that spelling: a bare one, if some `use` line brought the definition with the right to; one behind a qualifier,
    /// if its row of that module's table has the right; either, if the file's module is the definition's own or stands below it. By
    /// default nothing is done with them.
    fn can_stand_on_a_line(&mut self, _names: Vec<(String, OnALine)>) {}

    /// Said right after [`Admit::can_stand_on_a_line`]: a few names that a new line `use lib.A as X` of the file could take. None occurs
    /// anywhere in the file's text, not even as a part of a longer word, so nothing in it declares, binds or hides one; and none is
    /// brought unasked. `under_a_name`: the modules that the header brings in under a name already. Such a module can have no second
    /// one ("one name per module in a file"). By default nothing is done with them.
    fn free_for_a_use_line(&mut self, _names: &[String], _under_a_name: &[String]) {}

    /// Said when a file's own text has been read to its end, or to where it stopped: each `use` line that was advised for the text, in a refusal or in a note, is now spelled for
    /// it. `scope` gives what the text's own scope covers ([`OwnScope::spell`]), and is asked only where there is such a line. By default nothing is done.
    fn the_advised_lines_go_by<'s>(&mut self, _scope: &dyn Fn() -> &'s OwnScope) {}

    /// Said right after [`Admit::brought`]: the operators that can be used in operator form wherever they are written in the file's own
    /// blocks. `own` are spellings that the file itself declares at its top level, `others` are among what `brought` was told by a
    /// bare name. Each has a fixity that is in scope in the whole file, which is given with it, or is closed and needs none (spec
    /// §2.4). By default nothing is done with them.
    fn operators(
        &mut self,
        _own: &[(String, Option<Fixity>)],
        _others: &[(GlobalId, Option<Fixity>)],
    ) {
    }

    /// Said just before [`Admit::rebinds`]: every spelling that a binder in the group's own text binds, at any depth, or a parameter of a
    /// `module _` block around it. Somewhere in the group such a spelling means the variable, and hides what stands further out: a
    /// library, say. It follows from the group's text and the blocks' alone. By default nothing is done with them.
    fn binds(&mut self, _all: crate::elab::Binds) {}

    /// Said just before a group is offered ([`Admit::announce`]): of what [`Admit::header_brings`] was told, and of the names
    /// that `open` lines have brought ([`Scoped::opened`]), those that a binder in the group's own text binds, at any depth, or a parameter of a `module _` block that it stands in.
    /// Somewhere in the group such a spelling means the variable. By default nothing is done with them.
    fn rebinds(&mut self, _spellings: Vec<String>) {}

    /// Said just after [`Admit::rebinds`]: how the group's patterns read a bare name that their author may have meant otherwise
    /// ([`PatternRead`]), and how its terms read a dotted name. Most of it is worth saying if the group is refused. By default nothing is done with them.
    fn patterns_read(&mut self, _said: Vec<PatternRead>) {}

    /// Said just before [`Admit::rebinds`]: the names of the parameters of the `module _` blocks around the group, all of them. Of all that
    /// the group binds they alone are in scope where its `unfolding` line stands, and there they hide the first segment of a dotted name
    /// (a qualifier, or the library that a whole name begins with) and no bare name ([`Scoper::unfolded`]). By default nothing is done
    /// with them.
    fn blocks_bind(&mut self, _spellings: Vec<String>) {}

    /// Called after [`Admit::ends`] with more refusals, each beside the place of its refused declaration's name. Ignored by default.
    fn refused_too(&mut self, _more: Vec<(Span, ScopeError)>) {}

    /// Said after [`Admit::ends`]: items of the file that its named blocks pass on, each with its path there.
    fn blocks_pass_on(&mut self, _all: Vec<(GlobalId, String)>) {}

    /// The file has been read to its end, or to where it stopped.
    fn ends(&mut self, _toks: Toks<'_>, _globals: &mut GlobalTable) {}

    /// Admit every group kept so far, in the order they were offered. The scope checker calls it
    /// before it has a group admitted at once, and at the end of the file.
    fn admit_kept(
        &mut self,
        _toks: Toks<'_>,
        _globals: &mut GlobalTable,
    ) -> Result<(), ScopeError> {
        Ok(())
    }

    /// Admit a scoped group (elaborate it, hand it to the kernel), entering the globals it
    /// creates in the table and reporting them by the token that names each, so that later
    /// declarations see them.
    fn admit(
        &mut self,
        toks: Toks<'_>,
        globals: &mut GlobalTable,
        group: &Scoped,
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError>;

    /// Asked once for each `open` line of a block, right after its group is admitted, which is never kept. True if the line defines nothing
    /// ([`ScopedKind::Open`]), and the session refused its value for an error that may be the user's, and has reported it. False where the `open` only depends on what was not
    /// admitted, where a limit was met, or where antt broke. On true, one row is entered for its names
    /// (`Scoper::opened_came_to_nothing`). The default answers `false`.
    fn refused_the_open(&mut self) -> bool {
        false
    }

    /// Asked once for each `open` line of a block, right after its group is admitted and before its names are bound.
    /// `None`: the value was not typed. That is the default, for a reading that elaborates nothing.
    fn fields_of_the_open(&mut self) -> Option<FieldsOpened> {
        None
    }

    /// The fields that an `open` line of a `where` block or of a record's body brings, asked before the text below the line is read. `so_far` is the function or the record, cut off
    /// at the line. Nothing is reported. `None`: they were not found, or nothing is typed here.
    fn fields_ahead(
        &mut self,
        _toks: Toks<'_>,
        _globals: &mut GlobalTable,
        _so_far: &Scoped,
    ) -> Option<FieldsOpened> {
        None
    }

    /// Whether a definition whose body is refused may stand by its signature. If so, one whose clauses do not scope is offered with the refusal for its body.
    fn refused_bodies_stand(&self) -> bool {
        false
    }

    /// Said where the scope checker itself has refused an `open` line, right after [`Admit::unscoped`], which is told of one row alone: the names of the line's list
    /// that the file's own blocks and binders did not bind there yet. The line binds them all the same, for the rest of its block (`Scoper::enter_failed_open`), and each hides what is spelled like
    /// it. A group below the line has them in its list ([`Scoped::opened`]); this says them also where no group follows. By default nothing is done with them.
    fn a_refused_open_binds(&mut self, _names: &[&str]) {}

    /// A declaration group failed scope checking and the scope checker is going on with the next
    /// group. `err` is the group's own error, already recorded, or — of kind `NotChecked` — a note
    /// that it was not checked, for an error reported elsewhere ([`ScopeErrorKind::NotChecked`]). Enter the group's
    /// names — token and the kind the CST gives it — so that later declarations referring to them
    /// resolve, and report the group however the admitter reports things. The default only enters
    /// the names.
    ///
    /// `group` is the token naming the group (for the report); `names` are only those to enter
    /// (a name already visible — a duplicate — is left out); the group's head name (definition,
    /// sort, record) carries the span of its written signature (`f {ℓ} : (x : A) → B`, name through
    /// type), constructors and fields none yet.
    fn unscoped(
        &mut self,
        toks: Toks<'_>,
        globals: &mut GlobalTable,
        file: FileId,
        _group: Option<TokIx>,
        names: &[(TokIx, GlobalKind, Option<Span>)],
        _err: &ScopeError,
    ) -> Vec<(TokIx, GlobalId)> {
        enter_unscoped(toks, globals, file, names)
    }
}

/// The session's side of a scope check that elaborates nothing: each group's names are entered by its syntax alone ([`Scoped::declares`]). So
/// the scope checker reads a whole text by its own rules, with the tables that the real check is given, and says where
/// the text's names lead ([`Scoper::walked`], [`Scoper::sought`]). Whoever runs it takes the rows out of the table again
/// ([`GlobalTable::rewind`]).
pub struct NamesOnly {
    file: FileId,
    /// some group was refused, so not every name of the text was read
    pub unread: bool,
}

impl NamesOnly {
    pub fn new(file: FileId) -> NamesOnly {
        let unread = false;
        NamesOnly { file, unread }
    }
}

impl Admit for NamesOnly {
    fn takes_names_unlisted(&self) -> bool {
        true
    }

    fn prints(&self) -> bool {
        false
    }

    fn admit(
        &mut self,
        toks: Toks<'_>,
        globals: &mut GlobalTable,
        group: &Scoped,
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
        let mut entered = Vec::new();
        group.declares(&mut |tok, kind| {
            let id = globals.push(GlobalEntry {
                name: toks.text(tok).to_string(),
                kind,
                site: Site {
                    file: self.file,
                    span: toks.span(tok),
                },
            });
            entered.push((tok, id));
            id
        });
        Ok(entered)
    }

    fn unscoped(
        &mut self,
        toks: Toks<'_>,
        globals: &mut GlobalTable,
        file: FileId,
        _group: Option<TokIx>,
        names: &[(TokIx, GlobalKind, Option<Span>)],
        _err: &ScopeError,
    ) -> Vec<(TokIx, GlobalId)> {
        self.unread = true;
        enter_unscoped(toks, globals, file, names)
    }
}

/// Enter the names of a group that failed scope checking into the table (for [`Admit::unscoped`]).
/// A constructor's `sort` is the group's sort entered just before it, and a field's `record` the group's record. When a data type declares one
/// constructor name twice, only the first is entered: a name may mean at most one constructor of a
/// data type. Likewise a record's field.
pub fn enter_unscoped(
    toks: Toks<'_>,
    globals: &mut GlobalTable,
    file: FileId,
    names: &[(TokIx, GlobalKind, Option<Span>)],
) -> Vec<(TokIx, GlobalId)> {
    let mut out = Vec::with_capacity(names.len());
    let mut last_sort: Option<GlobalId> = None;
    let mut last_record: Option<GlobalId> = None;
    for (tok, kind, _) in names {
        let kind = match *kind {
            GlobalKind::Con { .. } => match last_sort {
                Some(s) => GlobalKind::Con { sort: s },
                None => GlobalKind::Def,
            },
            GlobalKind::Field {
                index,
                fixity,
                public,
                opened,
                ..
            } => match last_record {
                Some(record) => GlobalKind::Field {
                    record,
                    index,
                    fixity,
                    public,
                    opened,
                },
                // (no record stands before it in the list, so it is nobody's field. antt's own scope checker gives no such list)
                None => continue,
            },
            k => k,
        };
        #[expect(
            clippy::disallowed_methods,
            reason = "of the rows that this call has just entered, for the names of a group that was refused"
        )]
        let entered = |(_, g): &(TokIx, GlobalId)| {
            let row = globals.get(*g);
            let of_one_type = match (row.kind, kind) {
                (GlobalKind::Con { sort: a }, GlobalKind::Con { sort: b }) => a == b,
                (GlobalKind::Field { record: a, .. }, GlobalKind::Field { record: b, .. }) => {
                    a == b
                }
                _ => false,
            };
            of_one_type && row.name == toks.text(*tok)
        };
        if out.iter().any(entered) {
            continue;
        }
        let gid = globals.push(GlobalEntry {
            name: toks.text(*tok).to_string(),
            kind,
            site: Site {
                file,
                span: toks.span(*tok),
            },
        });
        match kind {
            GlobalKind::Sort => last_sort = Some(gid),
            GlobalKind::Record => last_record = Some(gid),
            _ => {}
        }
        out.push((*tok, gid));
    }
    out
}
