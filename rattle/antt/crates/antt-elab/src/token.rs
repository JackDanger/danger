// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tokens and the lexer (spec §2.1).
//!
//! A *name* is a maximal run of characters other than whitespace and `( ) { } ⦃ ⦄ . ; , @ " « »`;
//! a run is then a reserved word, a numeral, a hole, the placeholder, or an identifier — so
//! `[]`, `x=y` and `+_comm` are identifiers while the free-standing `[`, `=`, `|` are reserved.
//! The dot forms four tokens decided here: a qualified name `M.N.f` (no space around any
//! dot; a segment may be a reserved word, `M.in`,
//! or a numeral, `p.0`), a postfix projection `.f`/`.0` (a run right after the dot; the parser
//! says what may stand before it: `(g x).f.0`), the binder dot (a dot followed by whitespace), and an error otherwise.
//! What each segment of a qualified name is, a reserved word, a name or a numeral, is said on demand: [`segments`].
//! `«` and `»` enclose an *escaped name*, `«in»`: one identifier, whatever it spells.
//! A dot right before a brace is a token by itself too, `a.b.{c, d}`: the parser takes it on a `use` line and in the list of an `open` line.
//! In a file whose header imports *syntax* from a plug-in's module (`crate::plugin`), the imported
//! pair of delimiters encloses raw text from the end of the header on: three tokens, the opener,
//! the body and the closer. A word may stand before the pair, `quote { … }`, and is a part of the opener's token.
//! Where the body ends is the plug-in's to say ([`Guests`]).
//! Comments (`--` beginning a run, to end of line; nestable `{- -}`) and runs of blank
//! lines are kept as *trivia* attached to the following token (or to the preceding one when a
//! comment shares its line), for the formatter; every later phase ignores them. (In a raw body nothing is a
//! comment of antt's: the body is its plug-in's.) Columns count
//! code points from 0, for the layout pass.

use crate::error::SyntaxError;
use crate::matter::parse::{Finding, MadeFor, Note, NumeralReadAs};
use crate::message::{Parts, Place};
use crate::span::Span;
use antt_text::atoms;
use antt_text::names::Made;
use std::borrow::Cow;

mod found;
mod header;
use found::ending;
pub(crate) use found::{imported, said_by_antt_text, said_of_a_use};
pub(crate) use header::{
    lex_header, lex_import_line, lex_use_tree, may_show_a_line, syntax_name_spelled, use_tree_end,
};

/// Reserved words: runs that are never identifiers.
#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash)]
pub enum Rw {
    Data,
    Record,
    Where,
    Module,
    Mutual,
    /// `deriving`, which no form uses.
    /// TODO: free the word, with Rattle's road for names that antt cannot spell
    Deriving,
    /// `package`: the first segment of a dotted name, `package.lib.M.x`, where it stands for the libraries themselves ([`segments`]).
    /// No form of the language has it standing alone
    Package,
    /// `use a.b.{c, d.e as f}`: a line of the header that brings names in (docs/packaging.md §1)
    Use,
    /// `mod B`: a line of the header that says that this module has the child `B`
    Mod,
    /// `pub`: in front of a declaration, a field, a `use` or a `mod`: whoever can name this module can name that
    Pub,
    /// `unfoldable`: in front of a definition, a `mutual` block or a `use`, before the other marks
    Unfoldable,
    /// `abbrev`: in front of a definition or a `mutual` block, after `unfoldable` and before `pub`
    Abbreviation,
    /// `axiom`: in front of a signature that has no clauses, where `abbrev` would stand
    Axiom,
    /// `unfold`: opens the term `unfold f in e` (spec §4.15)
    Unfold,
    /// `open t use {…}`: block-scoped names for one record value's fields
    Open,
    /// `unfolding f g`, on the line under a signature: the clauses under it see through `f` and `g` (spec §4.14)
    Unfolding,
    /// `ruleset S = (e₁, ← e₂, T)`: a name for a list of lemmas, for the lists of tactics' calls (spec §4.13)
    Ruleset,
    Let,
    In,
    /// `do`: a block of statements, sugar for `◌>>=◌` and `◌>>◌` (spec §2.3 "`do`")
    Do,
    Elim,
    As,
    Infix,
    Infixl,
    Infixr,
    Type,
    /// `𝕀`
    I,
    /// `𝔽`
    F,
    Coe,
    /// `fcoe`: a coercion between the indices of a data type (spec §4.8)
    Fcoe,
    /// `tcoe`: a coercion along the parameters of a data type that has indices (spec §4.8)
    Tcoe,
    Hcom,
    Com,
    /// `λ`
    Lambda,
    /// `→`
    Arrow,
    /// `×`
    Times,
    Colon,
    /// `=` — defines, or a cofibration equation, by position
    Eq,
    /// `↦`
    MapsTo,
    /// `|`
    Bar,
    /// free-standing `[`
    LBrack,
    /// free-standing `]`
    RBrack,
    /// `_` alone: the placeholder term, or an anonymous binder
    Underscore,
    /// `..`: the fields that a record's pattern leaves out
    Rest,
    /// `from a.b use c, d`. It is not reserved: the lexer takes the name for this word only where it begins such a line
    From,
}

pub(crate) const RESERVED: &[(&str, Rw)] = &[
    ("data", Rw::Data),
    ("record", Rw::Record),
    ("where", Rw::Where),
    ("module", Rw::Module),
    ("mutual", Rw::Mutual),
    ("deriving", Rw::Deriving),
    ("use", Rw::Use),
    ("mod", Rw::Mod),
    ("pub", Rw::Pub),
    (antt_text::show::ROOT_WORD, Rw::Package),
    ("unfoldable", Rw::Unfoldable),
    ("abbrev", Rw::Abbreviation),
    ("axiom", Rw::Axiom),
    ("unfold", Rw::Unfold),
    ("open", Rw::Open),
    ("unfolding", Rw::Unfolding),
    ("ruleset", Rw::Ruleset),
    ("let", Rw::Let),
    ("in", Rw::In),
    ("do", Rw::Do),
    ("elim", Rw::Elim),
    ("as", Rw::As),
    ("infix", Rw::Infix),
    ("infixl", Rw::Infixl),
    ("infixr", Rw::Infixr),
    ("Type", Rw::Type),
    ("𝕀", Rw::I),
    ("𝔽", Rw::F),
    ("coe", Rw::Coe),
    ("fcoe", Rw::Fcoe),
    ("tcoe", Rw::Tcoe),
    ("hcom", Rw::Hcom),
    ("com", Rw::Com),
    ("λ", Rw::Lambda),
    ("→", Rw::Arrow),
    ("×", Rw::Times),
    (":", Rw::Colon),
    ("=", Rw::Eq),
    ("↦", Rw::MapsTo),
    ("|", Rw::Bar),
    ("[", Rw::LBrack),
    ("]", Rw::RBrack),
    ("_", Rw::Underscore),
    ("..", Rw::Rest),
];

/// By length in bytes: a bit for each place in [`RESERVED`] at which a word of that length stands.
const RESERVED_BY_LENGTH: [u64; 11] = {
    let (mut all, mut k) = ([0; 11], 0);
    while k < RESERVED.len() {
        all[RESERVED[k].0.len()] |= 1 << k;
        k += 1;
    }
    all
};

impl Rw {
    pub fn spelling(self) -> &'static str {
        RESERVED
            .iter()
            .find(|(_, r)| *r == self)
            // (the one word that is not reserved)
            .map_or("from", |(s, _)| *s)
    }

    pub fn lookup(word: &str) -> Option<Rw> {
        let mut of_its_length = *RESERVED_BY_LENGTH.get(word.len())?;
        while of_its_length != 0 {
            let (s, r) = RESERVED[of_its_length.trailing_zeros() as usize];
            if s.as_bytes()[0] == word.as_bytes()[0] && s == word {
                return Some(r);
            }
            of_its_length &= of_its_length - 1;
        }
        None
    }

    /// It may stand in front of a declaration.
    pub(crate) fn is_a_mark(self) -> bool {
        matches!(
            self,
            Rw::Unfoldable | Rw::Abbreviation | Rw::Axiom | Rw::Pub
        )
    }

    /// `where`, `mutual` and `do` open layout blocks (spec §2.2).
    pub fn opens_block(self) -> bool {
        matches!(self, Rw::Where | Rw::Mutual | Rw::Do)
    }

    /// Spelled like a name (alphanumeric: `coe`, `in`, `Type`, and also `λ`, `𝕀`, `𝔽`) — what a
    /// user may try to use as a binder, as opposed to punctuation (`→`, `:`, `[`).
    pub fn is_wordlike(self) -> bool {
        self.spelling().chars().all(char::is_alphanumeric)
    }

    /// The word written as a NAME, `«in»`, for a message to someone who meant it as one. `None` for what
    /// is not spelled like a name, and for `deriving`, which the lexer refuses escaped too.
    pub(crate) fn escaped(self) -> Option<String> {
        (self.is_wordlike() && self != Rw::Deriving)
            .then(|| format!("{ESCAPE_OPEN}{}{ESCAPE_CLOSE}", self.spelling()))
    }

    /// ", or write it escaped wherever it is a name: `«in»`" if the word can be a name, else nothing.
    pub(crate) fn or_escaped(self) -> String {
        self.escaped().map_or(String::new(), |name| {
            format!(", or write it escaped wherever it is a name: `{name}`")
        })
    }

    /// "`in` is a reserved word; if it was meant as a name, rename it", and the escape.
    pub(crate) fn if_meant_as_a_name(self) -> String {
        format!(
            "`{}` is {}; if it was meant as a name, rename it{}",
            self.spelling(),
            self.described(),
            self.or_escaped()
        )
    }

    /// What the word is, for a message to someone who wrote it as a NAME — a binder, a
    /// declaration, a use of a variable — and met its grammar instead: "a reserved word", and for some
    /// what it is for.
    pub fn described(self) -> String {
        match self {
            Rw::Do => "a reserved word (it opens a `do` block)".to_string(),
            Rw::Unfold => "a reserved word (it opens the form `unfold f in e`)".to_string(),
            Rw::Ruleset => "a reserved word (it declares a named list of lemmas)".to_string(),
            Rw::Package => format!("a reserved word ({PACKAGE_STANDS_ONLY})"),
            Rw::From => "the beginning of an import here, because a `use` follows it".to_string(),
            _ => "a reserved word".to_string(),
        }
    }
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum TokKind {
    /// An identifier (possibly an operator name like `◌+◌` or a section like `∷◌`).
    Name,
    /// A qualified name `M.N.f`: two or more segments.
    QName,
    Numeral(u32),
    /// A numeral too large for `u32`: accepted as a term, never as a level, fixity or projection.
    BigNumeral,
    /// A quoted text, `"…"`: the span includes the quotes (`antt_text::quoted`).
    Text,
    Rw(Rw),
    /// `.f` — the span includes the dot.
    ProjName,
    /// `.k`
    ProjNum(u32),
    /// The binder dot.
    Dot,
    /// `?`
    Hole,
    /// `?name`. Also `?12`, which is no hole ([`is_a_printed_blank`]), and `?ℓ3`, which is none where a level is read
    /// ([`is_a_printed_level_blank`])
    NamedHole,
    /// `{!`
    HoleOpen,
    /// `!}`
    HoleClose,
    /// The opener of an imported syntax (`⟦`; [`Tokens::syntax`]). Always followed by its
    /// [`TokKind::SyntaxBody`] and [`TokKind::SyntaxClose`].
    SyntaxOpen,
    /// The raw text between the two delimiters, possibly empty, possibly of several lines.
    SyntaxBody,
    SyntaxClose,
    LParen,
    RParen,
    LBrace,
    RBrace,
    /// `⦃`
    LInstance,
    /// `⦄`
    RInstance,
    Semi,
    Comma,
    /// Virtual layout tokens (spec §2.2): block open, item separator, block close. They have
    /// no written form; their span is empty, at the token they precede.
    VOpen,
    VSep,
    VClose,
    Eof,
}

impl TokKind {
    pub fn opens_bracket(self) -> bool {
        matches!(
            self,
            TokKind::LParen
                | TokKind::LBrace
                | TokKind::LInstance
                | TokKind::Rw(Rw::LBrack)
                | TokKind::HoleOpen
        )
    }

    pub fn closes_bracket(self) -> bool {
        matches!(
            self,
            TokKind::RParen
                | TokKind::RBrace
                | TokKind::RInstance
                | TokKind::Rw(Rw::RBrack)
                | TokKind::HoleClose
        )
    }

    /// The closer of an opener.
    pub fn closer(self) -> Option<TokKind> {
        match self {
            TokKind::LParen => Some(TokKind::RParen),
            TokKind::LBrace => Some(TokKind::RBrace),
            TokKind::LInstance => Some(TokKind::RInstance),
            TokKind::Rw(Rw::LBrack) => Some(TokKind::Rw(Rw::RBrack)),
            TokKind::HoleOpen => Some(TokKind::HoleClose),
            _ => None,
        }
    }

    pub fn is_virtual(self) -> bool {
        matches!(self, TokKind::VOpen | TokKind::VSep | TokKind::VClose)
    }
}

/// Comments and blank-line runs, kept for the formatter.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Trivium {
    /// A line comment (without its newline) or a block comment, verbatim.
    Comment(Span),
    /// This many blank lines.
    Blank(u32),
}

/// An index into [`Tokens::toks`].
#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash, PartialOrd, Ord, Default)]
pub struct TokIx(pub u32);

impl TokIx {
    pub fn ix(self) -> usize {
        self.0 as usize
    }

    /// Whether [`Tokens::passed_over`] or [`Tokens::twin_of`] gave it. Only a field's is ever a label.
    pub(crate) fn is_inserted(self) -> bool {
        self.0 & INSERTED != 0
    }
}

const INSERTED: u32 = 1 << 31;

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct Token {
    pub kind: TokKind,
    pub span: Span,
    /// 0-based physical line and code-point column.
    pub line: u32,
    pub col: u32,
    /// Ranges into [`Tokens::trivia`]: comments and blank lines before this token, and
    /// comments after it on its own line.
    pub leading: (u32, u32),
    pub trailing: (u32, u32),
}

/// A token that no stream holds, its name, and the `of` of [`Tokens::field_passed_over`].
type Inserted = (Token, Box<str>, Option<(u32, usize, usize)>);

/// A lexed file.
#[derive(Clone, Debug, Default)]
pub struct Tokens {
    pub toks: Vec<Token>,
    pub trivia: Vec<Trivium>,
    /// not the lexer's: name tokens another front end minted over its own text
    /// ([`crate::names::NameTable`]), in the order it minted them and with nothing between them but
    /// the tokens of the terms that antt read for it (`crate::session::entry::Entry::term`).
    /// What joins a file's tokens back into text must not be asked of these.
    pub minted: bool,
    /// The tokens that spell another name than their text: those written with an escape (`«in»`, `M.«in».f`, `.«in»`).
    /// By where their spans start, in order: each with the name that it spells ([`name_spelled`],
    /// [`Tokens::text`]), and whether it counts as written with an escape ([`Tokens::is_escaped`]). And, on a `use` line, the name of a syntax that stands behind a word, with its one spelling:
    /// `quote {◌}`, however the spaces stand. And the path of `from a.b use *`, which spells `a.b.*`.
    pub spelled_otherwise: Vec<(u32, Box<str>, bool)>,
    /// The tokens that stand in no text: names that a front end generated or gave
    /// ([`crate::names::Origin::Generated`], [`crate::names::Origin::Given`]), in rising order of
    /// their numbers in `toks`. A file that antt's lexer read has none of its own: those that a
    /// plug-in makes while the file is scope-checked are among what grew ([`Piece`]).
    pub generated: Vec<GeneratedTok>,
    /// The host's handle for each ticket that was asked for, by the ticket's number ([`crate::names::NameTable::place`]). A file that antt's
    /// lexer read has none.
    pub handles: Vec<crate::span::Handle>,
    /// The syntax that the file's header imports, in the order written ([`SyntaxImport`]).
    pub syntax: Vec<SyntaxImport>,
    /// the tokens added since the text was lexed ([`Tokens::grow`])
    pub(crate) grown: crate::appended::Appended<Piece>,
    /// the inserted tokens, numbered apart from the stream
    pub(crate) inserted: crate::appended::Appended<Inserted>,
    /// [`Tokens::lines`], with the length of the text
    pub(crate) lines: std::sync::OnceLock<(usize, std::sync::Arc<crate::span::LineMap>)>,
    /// [`Tokens::declared`], in the order of the tokens; the parser sets it
    pub(crate) in_blocks: std::sync::OnceLock<std::sync::Arc<[crate::cst::InABlock]>>,
}

/// The token of a name that stands in no text ([`Tokens::generated`]). Its [`Token::span`] is its
/// ANCHOR, the place that a message about the name points at: nothing is read there.
#[derive(Clone, Debug)]
pub struct GeneratedTok {
    pub tok: TokIx,
    /// a GIVEN name: a name like a written one, which text may cite by its spelling. Otherwise no
    /// text names it.
    pub given: bool,
    /// What [`Tokens::text`] gives for it. For a given name this is the name, and for a generated
    /// binder the hint. For a name generated to declare by it is `hint.@generated`
    /// ([`Made::Generated`]).
    pub text: Box<str>,
    /// how much of `text` is the hint or the name: all of it but for a name generated to declare by
    pub hint_len: u32,
    /// who made it: a noun phrase of the maker's choosing
    pub by: std::sync::Arc<str>,
}

/// One syntax import of a file's header: `syntax ⟦◌⟧`, `syntax quote {◌}`, or `syntax ⟦◌⟧ as ⟪◌⟫`, in a group
/// of a `use` line (`crate::plugin::MARKER`). From the end of the header on, `open` where a token
/// starts begins a body of raw text that ends at a `close`: at which, the exporting module's plug-in says
/// (`crate::plugin::Plugin::extent`). With a `word`, it is the word as a whole token, spaces, and `open` that begin the body,
/// and the word is reserved (`crate::plugin::shape`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SyntaxImport {
    pub word: Option<Box<str>>,
    pub open: Box<str>,
    pub close: Box<str>,
    /// the module that the item is taken from, as it is spelled (the paths of the groups around the item, joined by
    /// dots, less the delimiters of any escape), and where the innermost of those paths stands
    pub module: Box<str>,
    pub module_at: Span,
    /// how `module` was named: by a `use` line of a text, with its segments, or by a host, whole
    pub path: ImportPath,
    /// the export's own name there
    pub export: Box<str>,
    /// where the item's local name stands: the alias if there is one, else the export's name. (Of
    /// a line given as data, this and `module_at` are where the host's text writes the word, if the line
    /// says where, and otherwise where the host's text says what the line says.)
    pub item: Span,
}

/// How the module of a [`SyntaxImport`] was named, which the string [`SyntaxImport::module`] alone does not show. For a host that has to know the path's first name, or the names
/// below it, and would otherwise cut the string at its dots.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ImportPath {
    /// A `use` line of a text wrote it.
    Written {
        /// The line has `package.` right behind its `use`, so the path begins at the libraries: what [`crate::cst::UseLeaf::rooted`] says of the line's leaves
        /// ([`behind_package`]). `package` is no segment, and `module` does not contain it.
        rooted: bool,
        /// The segments of the paths of all the groups around the item, the outermost group's first: `L`, `a`, `b` for `use L.{a.b.{syntax ⟦◌⟧}}`. There is at least one. Their
        /// texts, joined by dots, are `module`.
        segments: Box<[PathSegment]>,
    },
    /// A host gave the leaf as data ([`crate::session::entry::GuestScope::syntax`]). `module` is the names of [`crate::session::entry::GuestUse::path`] with dots between, and no
    /// segments are made: the host has them.
    Given,
}

/// One segment of a module's path as a text writes it ([`ImportPath::Written`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PathSegment {
    /// its characters, less the delimiters of an escape: `in` for `«in»`. This is the segment as it stands in a module's name ([`antt_text::atoms::canonical`])
    pub text: Box<str>,
    /// where it stands in the text, the delimiters of an escape included
    pub at: Span,
}

impl SyntaxImport {
    /// Whether `text`, the text of a [`TokKind::SyntaxOpen`], opens a use of this import.
    pub fn opens(&self, text: &str) -> bool {
        match &self.word {
            None => text == &*self.open,
            Some(word) => (text.strip_prefix(&**word))
                .is_some_and(|rest| rest.trim_start_matches(' ') == &*self.open),
        }
    }

    /// The opener in its one spelling: `⟦`, `quote {`.
    pub fn opener(&self) -> String {
        match &self.word {
            None => self.open.to_string(),
            Some(word) => format!("{word} {}", self.open),
        }
    }

    /// Whether a file cannot bring in both: they have one word, or neither has a word and they have one opener.
    fn clashes_with(&self, other: &SyntaxImport) -> bool {
        self.word == other.word && (self.word.is_some() || self.open == other.open)
    }
}

/// Tokens added to a stream through a shared reference, numbered on from those before. The scope
/// checker holds a file's tokens shared for as long as it runs, and the tree it makes names tokens
/// by number; a term that a plug-in finds inside a raw body is lexed only then, and a name that a
/// plug-in generates is made only then.
#[derive(Clone, Debug)]
pub(crate) struct Piece {
    /// the number of its first token
    base: u32,
    toks: Vec<Token>,
    spelled_otherwise: Vec<(u32, Box<str>, bool)>,
    /// those of `toks` that stand in no text, as [`Tokens::generated`] holds the stream's own
    generated: Vec<GeneratedTok>,
    /// how many names that stand in no text the stream had before this piece: such names are
    /// numbered in one sequence, the stream's own first
    generated_before: u32,
}

impl Tokens {
    /// The line map of `src`, the text of these tokens. It is made once, since each refusal that names a place asks for it.
    pub(crate) fn lines(&self, src: &str) -> std::sync::Arc<crate::span::LineMap> {
        let new = || std::sync::Arc::new(crate::span::LineMap::new(src));
        let (len, kept) = self.lines.get_or_init(|| (src.len(), new()));
        if *len == src.len() {
            kept.clone()
        } else {
            new()
        }
    }

    /// What the text at `span` must write for its `do` blocks if it is put on one line: a `;` where a line begins a statement, and brackets round a block that would not end where it
    /// does, or that ends the text. Each with the byte at which it goes, in order: `(` at the start of a token, the others at the end of one.
    pub(crate) fn layout_on_one_line(&self, span: Span) -> Vec<(u32, &'static str)> {
        let (mut marks, mut open, mut end) = (Vec::new(), Vec::new(), span.start);
        let from = self.toks.partition_point(|t| t.span.start < span.start);
        let mut all = &self.toks[from..];
        all = &all[..all.partition_point(|t| !self.minted && t.span.end <= span.end)];
        while let [before @ .., last] = all
            && (last.kind.is_virtual() || last.kind == TokKind::Eof)
        {
            all = before;
        }
        for (k, t) in all.iter().enumerate() {
            match t.kind {
                TokKind::Rw(Rw::Do) => {
                    open.push(marks.len());
                    marks.push((t.span.start, ""));
                }
                TokKind::VSep if end > span.start => marks.push((end, ";")),
                TokKind::VClose if let Some(at) = open.pop() => {
                    let brackets = match all[k + 1].kind {
                        // (in a record's braces a `;` is the record's)
                        TokKind::RBrace | TokKind::Semi => marks[at..].iter().any(|m| m.1 == ";"),
                        TokKind::VClose | TokKind::Comma | TokKind::Rw(Rw::Bar) => false,
                        kind => !kind.closes_bracket(),
                    };
                    if brackets {
                        marks[at].1 = "(";
                        marks.push((end, ")"));
                    }
                }
                _ => {}
            }
            if !t.kind.is_virtual() {
                end = t.span.end;
            }
        }
        if let Some(&at) = open.first() {
            marks[at].1 = "(";
            marks.push((end, ")"));
        }
        marks.retain(|m| !m.1.is_empty());
        marks
    }

    pub fn get(&self, t: TokIx) -> &Token {
        match self.toks.get(t.ix()) {
            Some(tok) => tok,
            None => self.get_grown(t),
        }
    }

    #[cold]
    fn get_grown(&self, t: TokIx) -> &Token {
        if let Some((tok, ..)) = self.was_inserted(t) {
            return tok;
        }
        let p = self.piece_of(t).expect("a token of this stream");
        &p.toks[(t.0 - p.base) as usize]
    }

    /// A name for the field `⦃name⦄` that the constructor pattern at `at` does not write. It is a label, and names a binder of its own as a [`Tokens::twin_of`] does. `of`: the constructor's
    /// [`crate::ast::GlobalId`], the field's position, and how many of the pattern's written arguments come before the field.
    pub(crate) fn field_passed_over(&self, name: &str, of: (u32, usize, usize), at: Span) -> TokIx {
        self.passed_over(name, Some(of), at)
    }

    /// A name for a `⦃name⦄` that the text does not write; `of` as in [`Tokens::field_passed_over`].
    pub(crate) fn passed_over(
        &self,
        name: &str,
        of: Option<(u32, usize, usize)>,
        at: Span,
    ) -> TokIx {
        let tok = Token {
            kind: TokKind::Name,
            span: at,
            line: 0,
            col: 0,
            leading: (0, 0),
            trailing: (0, 0),
        };
        self.insert((tok, name.into(), of))
    }

    /// A new token that reads as `t`, and names a binder of its own that no text can write ([`crate::ast::BinderId::inserted`]). It is new each time, since a host may use `t` twice.
    pub(crate) fn twin_of(&self, src: &str, t: TokIx) -> TokIx {
        self.insert((*self.get(t), self.text(src, t).into(), None))
    }

    fn insert(&self, it: Inserted) -> TokIx {
        // (helper threads share one stream, so the number comes with the place)
        let n = self.inserted.numbered(it);
        assert!(n < INSERTED as usize, "a number below the mark");
        TokIx(n as u32 | INSERTED)
    }

    /// The constructor and the field's position, if [`Tokens::field_passed_over`] gave `t`.
    pub(crate) fn field_of(&self, t: TokIx) -> Option<(u32, usize)> {
        (self.was_inserted(t)?.2).map(|(constructor, position, _)| (constructor, position))
    }

    /// How many written arguments stand before the field that `t` names, if [`Tokens::field_passed_over`] gave `t`.
    pub(crate) fn written_before(&self, t: TokIx) -> Option<usize> {
        Some(self.was_inserted(t)?.2?.2)
    }

    fn was_inserted(&self, t: TokIx) -> Option<&Inserted> {
        let n = t.is_inserted().then_some(t.0 & !INSERTED);
        self.inserted.get(n? as usize)
    }

    /// The piece that holds `t`, which is none of the stream's own tokens.
    fn piece_of(&self, t: TokIx) -> Option<&Piece> {
        // (in most texts each piece is one token, the label of an `r.f`)
        let counted = self.grown.get(t.ix().checked_sub(self.toks.len())?);
        if let Some(p) = counted.filter(|p| p.base == t.0 && !p.toks.is_empty()) {
            return Some(p);
        }
        // (the last piece that begins at or before `t`: they stand in the order of their numbers)
        let (mut from, mut to) = (0, self.grown.len());
        while from < to {
            let mid = from + (to - from) / 2;
            match self.grown.get(mid)?.base <= t.0 {
                true => from = mid + 1,
                false => to = mid,
            }
        }
        let p = self.grown.get(from.checked_sub(1)?)?;
        (((t.0 - p.base) as usize) < p.toks.len()).then_some(p)
    }

    pub fn kind(&self, t: TokIx) -> TokKind {
        self.get(t).kind
    }

    pub fn span(&self, t: TokIx) -> Span {
        self.get(t).span
    }

    /// The number that the next token added by [`Tokens::grow`] gets.
    pub(crate) fn end(&self) -> u32 {
        (self.grown.last()).map_or(self.toks.len() as u32, |p| p.base + p.toks.len() as u32)
    }

    /// Add the tokens of `more`, a stream of its own over the same text (a stretch of it lexed, or
    /// one name made), after all there are: the first gets the number [`Tokens::end`] gave before
    /// the call. Their trivia is let go.
    pub(crate) fn grow(&self, more: Tokens) {
        let mut toks = more.toks;
        for t in &mut toks {
            (t.leading, t.trailing) = ((0, 0), (0, 0));
        }
        let base = self.end();
        assert!(
            toks.len() < (INSERTED - base) as usize,
            "numbers below the mark"
        );
        let mut generated = more.generated;
        for g in &mut generated {
            g.tok.0 += base;
        }
        let generated_before = (self.grown.last()).map_or(self.generated.len() as u32, |p| {
            p.generated_before + p.generated.len() as u32
        });
        self.grown.push(Piece {
            base,
            toks,
            spelled_otherwise: more.spelled_otherwise,
            generated,
            generated_before,
        });
    }

    /// (tests) For a copy of `live`: adds what `live` has grown by since, each token under its number there.
    #[cfg(test)]
    pub(crate) fn grow_as(&self, live: &Tokens) {
        while let Some(piece) = live.piece_of(TokIx(self.end())) {
            assert_eq!(piece.base, self.end(), "the two streams have parted");
            self.grown.push(piece.clone());
        }
    }

    /// Move what [`Tokens::grow`] added into the stream proper, each token under its number: for an
    /// owner that goes on to push tokens of its own ([`crate::names::NameTable`]).
    pub(crate) fn settle(&mut self) {
        let escapes = self.spelled_otherwise.len();
        for mut piece in self.grown.take() {
            assert_eq!(
                piece.base as usize,
                self.toks.len(),
                "a grown piece does not start where the tokens end"
            );
            assert_eq!(
                piece.generated_before as usize,
                self.generated.len(),
                "a grown piece's generated names do not start where the table's end"
            );
            self.toks.append(&mut piece.toks);
            self.spelled_otherwise.append(&mut piece.spelled_otherwise);
            self.generated.append(&mut piece.generated);
        }
        if self.spelled_otherwise.len() > escapes {
            self.spelled_otherwise.sort_by_key(|e| e.0);
        }
    }

    /// Brings `self` up to date with `live`, of which it is a copy that was taken when `live` had fewer tokens, or none: for whoever reads a
    /// stream's tokens after its owner is gone, while the owner still adds to it ([`crate::print::Kept`]). A token keeps its number, and what it
    /// spells, for good. So only what has come since is copied, and keeping a copy up to date costs what one copy at the end would.
    pub(crate) fn catch_up(&mut self, live: &Tokens) {
        // (pieces that are not settled have no place in the lists below: not met where an owner hands its tokens over between two terms)
        if live.grown.len() > 0 || self.toks.len() > live.toks.len() {
            *self = live.clone();
            return;
        }
        self.minted = live.minted;
        self.toks.extend_from_slice(&live.toks[self.toks.len()..]);
        (self.generated).extend_from_slice(&live.generated[self.generated.len()..]);
        (self.handles).extend_from_slice(&live.handles[self.handles.len()..]);
        // (these are kept in the order of their places, so a new one may stand anywhere; few streams have many)
        if self.spelled_otherwise.len() != live.spelled_otherwise.len() {
            self.spelled_otherwise.clone_from(&live.spelled_otherwise);
        }
        if self.trivia.len() != live.trivia.len() {
            self.trivia.clone_from(&live.trivia);
        }
        if self.syntax.len() != live.syntax.len() {
            self.syntax.clone_from(&live.syntax);
        }
        self.in_blocks.clone_from(&live.in_blocks);
    }

    /// The places of [`crate::cst::Cst::declared_in_blocks`].
    pub fn declared_in_blocks(&self) -> impl Iterator<Item = TokIx> {
        self.in_blocks
            .get()
            .into_iter()
            .flat_map(|it| &**it)
            .filter_map(|it| (!it.1.ends_with(' ')).then_some(it.0))
    }

    /// [`Tokens::text`]; of a name that is declared at `t` in named blocks, behind their names: `X.f`.
    pub fn declared<'s>(&'s self, src: &'s str, t: TokIx) -> &'s str {
        (self.in_a_block(t)).map_or_else(|| self.text(src, t), |it| &it.1)
    }

    pub(crate) fn in_a_block(&self, t: TokIx) -> Option<&crate::cst::InABlock> {
        let all = self.in_blocks.get()?;
        Some(&all[all.binary_search_by_key(&t, |it| it.0).ok()?]).filter(|it| !it.1.ends_with(' '))
    }

    /// What token `t` spells. For a name this is the name, in its canonical spelling ([`name_spelled`]);
    /// [`Tokens::written`] is the text as it stands. A name that stands in no
    /// text spells what its maker gave it ([`GeneratedTok::text`]).
    pub fn text<'s>(&'s self, src: &'s str, t: TokIx) -> &'s str {
        if let Some((_, g)) = self.generated(t) {
            return &g.text;
        }
        match self.spelled_otherwise(t) {
            Some((spelled, _)) => spelled,
            None => self.span(t).text(src),
        }
    }

    /// Token `t` as it stands in `src`, escapes and all. (For a name that stands in no text: its
    /// [`Tokens::text`].)
    pub fn written<'s>(&'s self, src: &'s str, t: TokIx) -> &'s str {
        match (self.generated(t), self.was_inserted(t)) {
            (Some((_, g)), _) => &g.text,
            (_, Some((_, name, _))) => name,
            _ => self.span(t).text(src),
        }
    }

    /// If token `t` stands in no text (a generated or a given name): its number among the stream's
    /// names that stand in none, and what was made of it.
    pub fn generated(&self, t: TokIx) -> Option<(u32, &GeneratedTok)> {
        // (one of the stream's own tokens asks nothing of the pieces)
        let (before, table) = match t.ix() < self.toks.len() {
            true => (0, &self.generated),
            false => {
                let p = self.piece_of(t)?;
                (p.generated_before, &p.generated)
            }
        };
        // (no file of antt's own has any)
        if table.is_empty() {
            return None;
        }
        let n = table.binary_search_by_key(&t, |g| g.tok).ok()?;
        Some((before + n as u32, &table[n]))
    }

    /// The name that [`Tokens::generated`] numbers `n`. (For a message: it goes through the pieces
    /// one by one.)
    pub(crate) fn nth_generated(&self, n: u32) -> Option<&GeneratedTok> {
        (self.generated.get(n as usize)).or_else(|| {
            (self.grown.iter())
                .find_map(|p| p.generated.get(n.checked_sub(p.generated_before)? as usize))
        })
    }

    /// The id of the binder whose name is token `t`: the one road from a name to its binder's id.
    pub fn binder_id(&self, t: TokIx) -> crate::ast::BinderId {
        match self.generated(t) {
            _ if t.is_inserted() => crate::ast::BinderId::inserted(t.0),
            Some((n, g)) if g.given => crate::ast::BinderId::given(n),
            Some((n, _)) => crate::ast::BinderId::generated(n),
            None => crate::ast::BinderId::at(self.span(t)),
        }
    }

    /// Whether token `t` is written with an escape: then it is a name (a qualified one, a
    /// projection's), whatever it spells. (So too for the name of a syntax that stands behind a word.)
    pub fn is_escaped(&self, t: TokIx) -> bool {
        self.spelled_otherwise(t)
            .is_some_and(|(_, escaped)| escaped)
    }

    /// The `..` with which the braces of a record end, if they do; `close` is the closing brace.
    pub fn rest_before(&self, close: TokIx) -> Option<TokIx> {
        let semi = u32::from(self.kind(TokIx(close.0 - 1)) == TokKind::Semi);
        Some(TokIx(close.0 - 1 - semi)).filter(|t| self.kind(*t) == TokKind::Rw(Rw::Rest))
    }

    /// What token `t` spells, if that is not its text, and whether it is written with an escape.
    fn spelled_otherwise(&self, t: TokIx) -> Option<(&str, bool)> {
        // (one of the stream's own tokens asks nothing of the pieces: a body starts where the
        // first token of the term inside it does, and that one's escape is not the body's)
        let table = match t.ix() < self.toks.len() {
            true => &self.spelled_otherwise,
            false if let Some((_, name, _)) = self.was_inserted(t) => return Some((name, false)),
            false => &self.piece_of(t)?.spelled_otherwise,
        };
        // (few files have any; and escapes are found by place, where a generated name only points)
        if table.is_empty() || self.generated(t).is_some() {
            return None;
        }
        let span = self.span(t);
        // (a virtual token stands, empty, where the token after it starts)
        if span.start == span.end {
            return None;
        }
        let k = table.binary_search_by_key(&span.start, |e| e.0).ok()?;
        Some((&*table[k].1, table[k].2))
    }

    pub fn leading(&self, t: TokIx) -> &[Trivium] {
        let (a, b) = self.get(t).leading;
        &self.trivia[a as usize..b as usize]
    }

    pub fn trailing(&self, t: TokIx) -> &[Trivium] {
        let (a, b) = self.get(t).trailing;
        &self.trivia[a as usize..b as usize]
    }

    pub fn len(&self) -> usize {
        self.toks.len()
    }
}

// The characters no text may hold, and the message for each: one rule for both front ends, kept
// in the core format's lexer.
use antt_text::lexer::{forbidden, is_forbidden};

const fn is_delimiter(c: char) -> bool {
    matches!(
        c,
        '(' | ')'
            | '{'
            | '}'
            | '⦃'
            | '⦄'
            | '.'
            | ';'
            | ','
            | '@'
            | '"'
            | ESCAPE_OPEN
            | ESCAPE_CLOSE
    )
}

/// Where the word `package` can stand, for [`Rw::described`].
const PACKAGE_STANDS_ONLY: &str = "it stands only before a module's whole path, `package.lib.M.x`, and there it stands for the libraries themselves";

/// Whether `path`, the token right behind the `use` or `from` that begins a line of `src`, had `package.` before it, which the lexer leaves out of the token: `use package.a.b`.
/// Nothing else can stand so: between that word and its path the lexer takes white space and comments, and a comment does not end in that word and a dot.
pub fn behind_package(src: &str, path: Span) -> bool {
    src.get(..path.start as usize)
        .is_some_and(|before| before.ends_with("package."))
}

/// [`behind_package`] for the first token `path` of a `use` tree that stands by itself at `at` of `src` ([`lex_use_tree`]): the word must stand in the stretch. What a host's own
/// text has before the stretch is not antt's.
pub(crate) fn rooted_in(src: &str, at: Span, path: Span) -> bool {
    path.start as usize >= at.start as usize + "package.".len() && behind_package(src, path)
}

/// The delimiters of an escaped atom, `«in»` (§2.1; Lean's).
pub use antt_text::atoms::{ESCAPE_CLOSE, ESCAPE_OPEN, HOLE};

/// The name that `written` spells, `written` being a name as antt's own text writes it, dotted or not: its canonical spelling
/// ([`antt_text::atoms`]). Every road from text to a name goes through here.
pub fn name_spelled(written: &str) -> Cow<'_, str> {
    atoms::canonical(written)
}

/// The first atom of `name`, an undotted name in its canonical spelling, that would not lex as a name by itself
/// (`in` in `◌in◌`, `0` in `count◌0`): its byte offset in `name`, the atom, and what it is.
pub(crate) fn part_not_a_name(name: &str) -> Option<(usize, &str, String)> {
    let mut off = 0;
    for piece in atoms::pieces(name) {
        let len = match piece {
            atoms::Piece::Hole => HOLE.len_utf8(),
            atoms::Piece::Atom(atom) => {
                if let Some(what) = not_a_name(atom) {
                    return Some((off, atom, what));
                }
                atom.len()
            }
        };
        off += len;
    }
    None
}

/// Whether `word` is `?` and then digits alone, as antt prints a metavariable that is not yet solved. Where a term is read, such a word is
/// read as `_` is, so that a goal which shows one can be pasted back. It names no hole.
pub(crate) fn is_a_printed_blank(word: &str) -> bool {
    (word.strip_prefix('?')).is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
}

/// Whether `word` is `?ℓ` and then digits alone, as antt prints a level that is not yet solved. Where a level is read, such a word is read as
/// `_` is. Where a term is read, it is the hole named `ℓ3`, as before: antt prints none there.
pub(crate) fn is_a_printed_level_blank(word: &str) -> bool {
    (word.strip_prefix("?ℓ"))
        .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
}

/// May occur inside a name run. Forbidden characters are errors wherever met and are excluded
/// here so a run stops in front of one.
pub fn is_name_char(c: char) -> bool {
    match ASCII_IN_A_NAME.get(c as usize) {
        Some(known) => *known,
        None => !is_delimiter(c) && !is_forbidden(c),
    }
}

/// Whether `word` is an ASCII letter and then ASCII name characters alone, and does not begin `b'` as a byte literal does. By itself the lexer reads such a word as one token: a reserved word or a name.
pub(crate) fn is_a_plain_word(word: &str) -> bool {
    let in_a_name = |b: u8| ASCII_IN_A_NAME.get(b as usize) == Some(&true);
    (word.as_bytes().first()).is_some_and(u8::is_ascii_alphabetic)
        && word.bytes().all(in_a_name)
        && !word.starts_with("b'")
}

/// [`is_name_char`] of the ASCII characters: the printable ones, but for the delimiters.
const ASCII_IN_A_NAME: [bool; 128] = {
    let (mut all, mut c) = ([false; 128], 0u8);
    while c < 128 {
        all[c as usize] = c.is_ascii_graphic() && !is_delimiter(c as char);
        c += 1;
    }
    all
};

// ------------------------------------------------------------- what is a comment, by characters alone
//
// THE rule (spec §2.1), for antt's own text, wherever that stands. It does not reach into the raw body of a
// use of imported syntax, which is its plug-in's from the opener to the closer. Outside a comment and outside
// a quoted text: `--` begins a comment to the line's end where nothing stands before it, or a space, a line's
// end, or one of `( ) { } ⦃ ⦄ . ; , @ " »` (the delimiters but `«`), and `{-` opens a comment wherever it
// stands, which its `-}` closes; inside one only `{-` and `-}` count, byte by byte, and they nest. A `"` begins a
// quoted text if a `"` that no backslash takes along closes it on its line (`antt_text::quoted::extent`), and in
// a quoted text nothing begins a comment; nor does anything begin in a byte literal, `b'"'` ([`byte_at`]). A `"` that is not so closed is a character like any other. The lexer
// below finds comments and texts where a token starts, and refuses there a `--` or a `"` that the rule does not take
// for one. So on a text that the lexer accepts and that holds no use of imported syntax, its comments are the rule's.

/// Whether a `--` at byte `at` of `src` begins a comment: by a closed list of characters, so that a host can
/// mirror the rule exactly. After any other character it does not. That is a name character, `«`, or a character that
/// no text of antt's may hold (`is_forbidden`). In antt's text that one is refused wherever it stands, whatever the dashes
/// after it are taken for. A host's own text may hold one.
fn dashes_begin_a_comment(src: &str, at: usize) -> bool {
    (src[..at].chars().next_back())
        .is_none_or(|c| c == ' ' || c == '\n' || (is_delimiter(c) && c != ESCAPE_OPEN))
}

/// The byte literal that stands at byte `at` of `src` as a word of its own, behind no dot: where it ends, and its number.
pub(crate) fn byte_at(src: &str, at: usize) -> Option<(usize, u8)> {
    let goes_on = |c| is_name_char(c) || c == '.' || c == ESCAPE_OPEN;
    if src.as_bytes()[at] != b'b' || src[..at].chars().next_back().is_some_and(goes_on) {
        return None;
    }
    let (len, n) = antt_text::quoted::byte(&src[at..])?;
    let alone = !src[at + len..].chars().next().is_some_and(is_name_char);
    alone.then_some((at + len, n))
}

/// Where quoted texts begin, for one walk through a text from left to right.
#[derive(Default)]
pub(crate) struct Quotes {
    /// no `"` before this byte begins a text
    none_before: usize,
}

impl Quotes {
    /// If a quoted text or a byte literal begins at byte `at` of `src`, which lies outside every comment and quoted text: where it ends.
    pub(crate) fn text_at(&mut self, src: &str, at: usize) -> Option<usize> {
        if let Some((end, _)) = byte_at(src, at) {
            return Some(end);
        }
        if src.as_bytes()[at] != b'"' || at < self.none_before {
            return None;
        }
        let len = antt_text::quoted::extent(&src[at..]);
        if len.is_none() {
            // No later `"` of the line is closed either: a backslash took each along, so from each the look to the
            // line's end would go as this one went. (So a line is looked through once, however many it holds.)
            self.none_before = src[at..].find('\n').map_or(src.len(), |k| at + k);
        }
        len.map(|len| at + len)
    }
}

/// Where the comment whose `{-` stands at byte `start` of `src` ends, past its `-}`. `None`: the text ends
/// first.
fn block_comment_end(src: &str, start: usize) -> Option<usize> {
    // (bytes: in UTF-8 an ASCII character's byte stands for nothing else)
    let text = src.as_bytes();
    let (mut at, mut depth) = (start, 0u32);
    while at < text.len() {
        if text[at..].starts_with(b"{-") {
            depth += 1;
            at += 2;
        } else if text[at..].starts_with(b"-}") {
            depth -= 1;
            at += 2;
            if depth == 0 {
                return Some(at);
            }
        } else {
            at += 1;
        }
    }
    None
}

/// Which of antt's two kinds of comment a comment is ([`crate::plugin::comments_by_kind`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Comment {
    /// `-- …`, to the end of its line
    Line,
    /// `{- … -}`
    Block {
        /// its `-}` stands in the text that was read. If not, the comment runs to that text's end
        closed: bool,
    },
}

/// If a comment begins at byte `at` of `src`, which lies outside every comment and quoted text: where it ends, and
/// which it is. A `{-` that nothing closes runs to the text's end.
fn comment_at(src: &str, at: usize) -> Option<(usize, Comment)> {
    let rest = &src.as_bytes()[at..];
    if rest.starts_with(b"{-") {
        let end = block_comment_end(src, at);
        let closed = end.is_some();
        Some((end.unwrap_or(src.len()), Comment::Block { closed }))
    } else if rest.starts_with(b"--") && dashes_begin_a_comment(src, at) {
        let end = src[at..].find('\n').map_or(src.len(), |k| at + k);
        Some((end, Comment::Line))
    } else {
        None
    }
}

/// What the rule passes over.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Passed {
    Comment(Comment),
    Text,
}

/// The comments and the quoted texts (byte literals among them) of `src` that begin at byte `at` or later and before byte `to`, in order. `at`
/// lies outside every comment and quoted text.
pub(crate) struct PassedOver<'s> {
    src: &'s str,
    at: usize,
    to: usize,
    quotes: Quotes,
}

impl<'s> PassedOver<'s> {
    pub(crate) fn new(src: &'s str, at: usize, to: usize) -> PassedOver<'s> {
        let quotes = Quotes::default();
        PassedOver {
            src,
            at,
            to,
            quotes,
        }
    }
}

impl Iterator for PassedOver<'_> {
    type Item = (Span, Passed);

    fn next(&mut self) -> Option<(Span, Passed)> {
        let text = self.src.as_bytes();
        while self.at < self.to {
            let start = self.at;
            if matches!(text[start], b'-' | b'{')
                && let Some((end, comment)) = comment_at(self.src, start)
            {
                self.at = end;
                return Some((Span::new(start, end), Passed::Comment(comment)));
            }
            if let Some(end) = self.quotes.text_at(self.src, start) {
                self.at = end;
                return Some((Span::new(start, end), Passed::Text));
            }
            self.at += 1;
        }
        None
    }
}

/// The comments among [`PassedOver`], each with which it is.
pub(crate) fn comments(
    src: &str,
    at: usize,
    to: usize,
) -> impl Iterator<Item = (Span, Comment)> + '_ {
    PassedOver::new(src, at, to).filter_map(|(span, what)| match what {
        Passed::Comment(comment) => Some((span, comment)),
        Passed::Text => None,
    })
}

/// [`crate::plugin::body_end`] with comments, quoted texts and byte literals passed over: a delimiter in one does not count. `Err`:
/// a `{-` at that byte is met first, which nothing closes. (Public as [`crate::plugin::pair_end`].)
pub(crate) fn pair_end(
    src: &str,
    from: usize,
    open: &str,
    close: &str,
) -> Result<Option<usize>, usize> {
    let (text, open, close) = (src.as_bytes(), open.as_bytes(), close.as_bytes());
    let (mut at, mut depth, mut quotes) = (from, 0usize, Quotes::default());
    while at < text.len() {
        if matches!(text[at], b'-' | b'{')
            && let Some((end, comment)) = comment_at(src, at)
        {
            if matches!(comment, Comment::Block { closed: false }) {
                return Err(at);
            }
            at = end;
        } else if let Some(end) = quotes.text_at(src, at) {
            at = end;
        } else if text[at..].starts_with(close) {
            if depth == 0 {
                return Ok(Some(at));
            }
            depth -= 1;
            at += close.len();
        } else if text[at..].starts_with(open) {
            depth += 1;
            at += open.len();
        } else {
            at += 1;
        }
    }
    Ok(None)
}

/// What a `{-` at byte `at` that nothing closes is told.
pub(crate) fn unterminated_comment(at: usize) -> SyntaxError {
    SyntaxError::finds(Span::new(at, at + 2), || Finding::BlockCommentNotClosed)
}

struct Lexer<'s> {
    src: &'s str,
    pos: usize,
    line: u32,
    line_start: usize,
    out: Tokens,
    /// newlines crossed since the last token or comment
    newlines: u32,
    /// start, in `out.trivia`, of the trivia not yet attached to a token
    pending: usize,
    /// how many `{!` are open: `!}` is split off a name run only inside a hole
    holes: u32,
    /// how many braces are open in the list of an `open` line, `use {a, f.{b}}`
    listed: u32,
    /// the `open` or `from` line that is being read
    listing: Option<Listing>,
    /// where the last look for a `use` that found none has ended: a `from` before it begins no declaration
    no_use_before: usize,
    /// of the first so many tokens, how many brackets they leave open
    brackets: (usize, i32),
    /// the text is a file: in a term or a host's tree `from` is a name
    of_a_file: bool,
    /// the token is read for the header, where a line's arguments are read with no syntax in force
    in_the_header: bool,
    /// the column already counted on the current line: of byte offset `counted.0`
    counted: (usize, u32),
    /// the text begins with the tree of a `use` line, behind a host's own word for `use` ([`lex_use_tree`])
    begins_behind_use: bool,
    /// the text is one whole import line of a host's, which has no layout ([`lex_import_line`])
    a_hosts_line: bool,
    guests: Guests<'s>,
}

/// A line that has a list behind its `use`.
#[derive(Clone, Copy)]
struct Listing {
    /// `open` or `from`
    word: Rw,
    /// where the line begins, its marks counted in
    column: u32,
    /// its `use` has been read
    used: bool,
}

/// Outside brackets, it stands between no `from` and its `use`. (A term's later line may begin with the name `from`: a `use` behind it stands behind a `where`.)
pub(crate) fn ends_the_look_for_a_use(kind: TokKind) -> bool {
    use Rw::{Colon, Do, Eq, In, Let, Mutual, Open, Where};
    matches!(
        kind,
        TokKind::Semi | TokKind::Rw(Colon | Eq | Where | Mutual | Open | Let | In | Do)
    )
}

/// What the lexer asks where a use of imported syntax opens: the plug-ins at hand, each of which says where
/// a use of its own syntax ends ([`crate::plugin::Plugin::extent`]), and the budget of the calling thread's
/// stack, against which a nest of the two lexers is probed.
#[derive(Clone, Copy)]
pub struct Guests<'a> {
    pub(crate) plugins: Option<&'a crate::plugin::Plugins>,
    pub(crate) stack: antt_terms::StackBudget,
}

impl<'a> Guests<'a> {
    /// No list of plug-ins: every use of imported syntax ends by its counted pair, which the caller asks for by this. Nothing probes the stack.
    pub(crate) const NONE: Guests<'static> = Guests::none_on(antt_terms::StackBudget::UNLIMITED);

    /// [`Guests::NONE`] with the thread's budget, for a whole file: the lexer parses a header with a syntax error.
    pub(crate) const fn none_on(stack: antt_terms::StackBudget) -> Guests<'static> {
        let plugins = None;
        Guests { plugins, stack }
    }

    pub fn new(plugins: &'a crate::plugin::Plugins, stack: antt_terms::StackBudget) -> Guests<'a> {
        Guests {
            plugins: Some(plugins),
            stack,
        }
    }
}

/// [`lex_with`] with no plug-in: every use of imported syntax ends where its pair, counted, says
/// ([`crate::plugin::LexScope::pair`]).
pub fn lex(src: &str) -> Result<Tokens, SyntaxError> {
    lex_with(src, Guests::NONE)
}

pub fn lex_with(src: &str, guests: Guests<'_>) -> Result<Tokens, SyntaxError> {
    if !Span::reaches(src.len()) {
        return Err(SyntaxError::finds(Span::at(0), || Finding::FileTooLarge));
    }
    let mut lx = Lexer::new(src, 0, (0, 0), &[], guests);
    header::read_a_file(&mut lx)?;
    Ok(lx.out)
}

/// Lex the stretch `at` of `src`, which holds a term and no header, with `syntax` in force
/// throughout. Spans, lines and columns are those of `src`; the last token is an `Eof` at the
/// stretch's end. `at` is a range of `src` on character boundaries, and `lines` is `src`'s map.
///
/// `syntax` may come of leaves that a host gave as data, which nobody has looked at: two with one word, or with no word and
/// one opener, are refused here as a file's header is, at the second.
pub(crate) fn lex_stretch(
    src: &str,
    at: Span,
    syntax: &[SyntaxImport],
    lines: &crate::span::LineMap,
    guests: Guests<'_>,
) -> Result<Tokens, SyntaxError> {
    lex_stretch_on(src, at, syntax, lines.line_of(at.start), guests)
}

/// [`lex_stretch`] with no map of `src`: the lines are counted from the stretch's first. Spans and columns are those of
/// `src`. Nothing of `src` is read before the line that the stretch begins on. For a caller who shows nobody a token's
/// line as a line of `src`, which a parser's refusal does in its words.
pub(crate) fn lex_stretch_for_spans(
    src: &str,
    at: Span,
    syntax: &[SyntaxImport],
    guests: Guests<'_>,
) -> Result<Tokens, SyntaxError> {
    let line_start = src[..at.start as usize].rfind('\n').map_or(0, |i| i + 1);
    lex_stretch_on(src, at, syntax, (0, line_start as u32), guests)
}

/// [`lex_stretch`], told the line that the stretch begins on and where that line starts.
fn lex_stretch_on(
    src: &str,
    at: Span,
    syntax: &[SyntaxImport],
    begins: (u32, u32),
    guests: Guests<'_>,
) -> Result<Tokens, SyntaxError> {
    for (k, s) in syntax.iter().enumerate() {
        if let Some(other) = syntax[..k].iter().find(|o| o.clashes_with(s)) {
            return Err(SyntaxError::finds(s.item, || {
                Finding::OpenerOfTwoSyntaxes {
                    second: imported(s),
                    earlier: imported(other),
                    earlier_at: None,
                }
            }));
        }
    }
    let src = &src[..at.end as usize];
    let mut lx = Lexer::new(src, at.start as usize, begins, syntax, guests);
    lx.run()?;
    // (a tab before the stretch has no fixed width, so the first line's columns can't be compared with those of later lines)
    let (before, stretch) = src[begins.1 as usize..].split_at((at.start - begins.1) as usize);
    if stretch.trim_end().contains('\n')
        && let Some(tab) = before.find('\t')
    {
        return Err(lx.bad_char(begins.1 as usize + tab, '\t'));
    }
    Ok(lx.out)
}

/// Where the antt text that begins at byte `from` of `src` ends, for a reader of another language around
/// it ([`crate::plugin::LexScope::antt`]): the offset of the first token that is written `until` and stands
/// outside every bracket of antt's opened since `from` (`( )`, `{ }`, `[ ]`, `{! !}`) and outside every use of
/// `syntax`, which is in force throughout. The text is lexed and not parsed, but a closer that meets an open bracket
/// of another kind is refused, at that bracket.
pub(crate) fn antt_end(
    src: &str,
    from: usize,
    until: &str,
    syntax: &[SyntaxImport],
    guests: Guests<'_>,
) -> Result<usize, SyntaxError> {
    // (nobody sees these tokens, so neither their lines nor their columns)
    let mut lx = Lexer::new(src, from, (0, from as u32), syntax, guests);
    lx.out.toks.reserve(64);
    // (the brackets that are open, each by its kind and its place)
    let (mut seen, mut open): (usize, Vec<(TokKind, Span)>) = (0, Vec::new());
    loop {
        let more = lx.token()?;
        // (a use of syntax is three tokens, none of which is looked at)
        for t in &lx.out.toks[seen..] {
            let syntax = matches!(
                t.kind,
                TokKind::SyntaxOpen | TokKind::SyntaxBody | TokKind::SyntaxClose
            );
            if open.is_empty() && !syntax && t.kind != TokKind::Eof && t.span.text(src) == until {
                return Ok(t.span.start as usize);
            }
            if t.kind.opens_bracket() {
                open.push((t.kind, t.span));
            } else if t.kind.closes_bracket() {
                match open.pop() {
                    None => return Err(a_closer_amiss(src, until, t, None)),
                    Some((kind, _)) if kind.closer() == Some(t.kind) => {}
                    // (a closer of another kind: most often the `until` itself, after a bracket that the author forgot to close)
                    Some(opener) => return Err(a_closer_amiss(src, until, t, Some(opener))),
                }
            }
        }
        seen = lx.out.toks.len();
        if !more {
            return Err(antt_text_goes_on(
                src,
                until,
                from,
                open.last().map(|o| o.1),
            ));
        }
    }
}

/// `Lexer::word_use`'s refusal of the word of the imported syntax `s`, which stands at `at` with no opener after it. (Out of line, with the next: `word_use` stands once in the stack for
/// each level of a nest of plug-ins' syntaxes.)
#[cold]
#[inline(never)]
fn a_word_with_no_opener(s: &SyntaxImport, at: Span) -> SyntaxError {
    SyntaxError::finds(at, || Finding::WordOfASyntaxWithNoOpener {
        syntax: imported(s),
    })
}

/// `Lexer::word_use`'s refusal of `{-` or `{!` (`next` is its second character) where the body of the imported syntax `s` would begin, at byte `body`.
#[cold]
#[inline(never)]
fn a_brace_that_is_another_token(s: &SyntaxImport, body: usize, next: char) -> SyntaxError {
    SyntaxError::finds(Span::new(body - 1, body + 1), || {
        Finding::BraceOfASyntaxIsAnotherToken {
            syntax: imported(s),
            comment: next == '-',
        }
    })
}

/// [`antt_end`]'s refusal of the closer `t`, which meets no open bracket, or `opener`, one of another kind. (Out of line, with the next: `antt_end` stands once in the stack for each
/// level of a nest of plug-ins' syntaxes.)
#[cold]
#[inline(never)]
fn a_closer_amiss(
    src: &str,
    until: &str,
    t: &Token,
    opener: Option<(TokKind, Span)>,
) -> SyntaxError {
    let Some((kind, at)) = opener else {
        return SyntaxError::finds(t.span, || Finding::CloserOfNothingInAnttText {
            closer: crate::parse::token_of(t.kind, t.span.text(src)),
            until: ending(until),
        });
    };
    let wanted = kind.closer().expect("an opener");
    SyntaxError::finds(at, || Finding::BracketOfAnttTextClosedByAnother {
        opener: crate::parse::quoted(at.text(src)),
        closer: crate::parse::token_of(t.kind, t.span.text(src)),
        wanted: crate::parse::token_of(wanted, ""),
    })
}

/// [`antt_end`]'s refusal of a text that ends before its `until` comes; `innermost`: the innermost bracket that is still open.
#[cold]
#[inline(never)]
fn antt_text_goes_on(src: &str, until: &str, from: usize, innermost: Option<Span>) -> SyntaxError {
    match innermost {
        Some(innermost) => {
            SyntaxError::finds(innermost, || Finding::BracketOfAnttTextNeverClosed {
                opener: crate::parse::quoted(innermost.text(src)),
                until: ending(until),
            })
        }
        None => SyntaxError::finds(Span::at(from), || Finding::AnttTextNeverEnds {
            until: ending(until),
        }),
    }
}

/// One name token at `at` of `src`, in a stream of its own, for [`Tokens::grow`]: a name minted at
/// its place, as `crate::names::NameTable` mints them. `lines` is `src`'s map.
pub(crate) fn one_name(src: &str, at: Span, lines: &crate::span::LineMap) -> Tokens {
    one_name_spelling(src, at, lines, name_spelled(at.text(src)))
}

/// [`one_name`], for a token that spells `name`, whatever stands at `at`.
pub(crate) fn one_name_spelling(
    src: &str,
    at: Span,
    lines: &crate::span::LineMap,
    name: Cow<'_, str>,
) -> Tokens {
    let (line, line_start) = lines.line_of(at.start);
    // ([`Tokens::spelled_otherwise`])
    let spelled_otherwise = (*name != *at.text(src)).then(|| (at.start, name.into(), true));
    Tokens {
        spelled_otherwise: spelled_otherwise.into_iter().collect(),
        toks: vec![Token {
            kind: TokKind::Name,
            span: at,
            line,
            col: src[line_start as usize..at.start as usize].chars().count() as u32,
            leading: (0, 0),
            trailing: (0, 0),
        }],
        ..Tokens::default()
    }
}

/// [`one_name`] for a name that stands in no text: a given name (`given`), or a binder's generated
/// one, that spells `text`, made by `by` and anchored at `anchor` ([`GeneratedTok`]). The caller sees to it that `anchor` is a place of `src`
/// (`crate::names::may_generate`, for a place that a host gives).
pub(crate) fn one_unwritten(
    src: &str,
    text: &str,
    by: &std::sync::Arc<str>,
    anchor: Span,
    given: bool,
    lines: &crate::span::LineMap,
) -> Tokens {
    let mut one = one_name(src, anchor, lines);
    // (nothing is read at the anchor, an escape neither)
    one.spelled_otherwise.clear();
    one.generated.push(GeneratedTok {
        tok: TokIx(0),
        given,
        text: text.into(),
        hint_len: text.len() as u32,
        by: std::sync::Arc::clone(by),
    });
    one
}

impl<'s> Lexer<'s> {
    /// A lexer at byte `pos` of `src`, told the line that this is on and where that line starts.
    fn new(
        src: &'s str,
        pos: usize,
        (line, line_start): (u32, u32),
        syntax: &[SyntaxImport],
        guests: Guests<'s>,
    ) -> Lexer<'s> {
        Lexer {
            src,
            pos,
            line,
            line_start: line_start as usize,
            out: Tokens {
                syntax: syntax.to_vec(),
                ..Tokens::default()
            },
            newlines: 0,
            pending: 0,
            holes: 0,
            listed: 0,
            listing: None,
            no_use_before: 0,
            brackets: (0, 0),
            of_a_file: false,
            in_the_header: false,
            counted: (0, 0),
            begins_behind_use: false,
            a_hosts_line: false,
            guests,
        }
    }

    fn peek(&self) -> Option<char> {
        self.src[self.pos..].chars().next()
    }

    fn peek_at(&self, at: usize) -> Option<char> {
        self.src.get(at..).and_then(|s| s.chars().next())
    }

    /// Code-point column of byte offset `at` on the current line, counted on from the last
    /// offset asked about (offsets only move forward within a line).
    fn col(&mut self, at: usize) -> u32 {
        if self.counted.0 < self.line_start || self.counted.0 > at {
            self.counted = (self.line_start, 0);
        }
        self.counted.1 += self.src[self.counted.0..at].chars().count() as u32;
        self.counted.0 = at;
        self.counted.1
    }

    /// The error of the finding that `finding` makes, at the character beginning at byte `at` (its span covers that character).
    #[cold]
    #[inline(never)]
    fn finds(&self, at: usize, finding: impl FnOnce() -> Finding) -> SyntaxError {
        let len = self.peek_at(at).map_or(0, char::len_utf8);
        SyntaxError::finds(Span::new(at, at + len), finding)
    }

    /// The refusal of a run of characters at `at` that is taken for a numeral and is not well formed; `why` is [`Numeral::read`]'s word.
    #[cold]
    #[inline(never)]
    fn numeral_ill_formed(&self, at: usize, why: String) -> SyntaxError {
        let said = said_by_antt_text(&why);
        self.finds(at, || Finding::NumeralIllFormed { why: said })
    }

    /// The refusal of the dot at `dot`, which stands right after a name and before what is no segment that a text can write.
    #[cold]
    #[inline(never)]
    fn no_segment_follows(&self, dot: usize) -> SyntaxError {
        let Some((made, _)) = Made::at_the_start_of(&self.src[dot + 1..]) else {
            return self.finds(dot, || Finding::DotAfterANameHasNoUse);
        };
        let of = match made {
            Made::Where => MadeFor::AFunctionOfAWhereBlock,
            Made::Unfolding => MadeFor::ABody,
            Made::Abbrev => MadeFor::AnAbbrevOfABlock,
            Made::Form(_) => MadeFor::AnUnfoldIn,
            _ => MadeFor::SomethingElse,
        };
        self.finds(dot + 1, || Finding::NameThatAnttMade { of })
    }

    /// The refusal of the `--` at `start`, which stands right after a character after which it begins no comment.
    #[cold]
    #[inline(never)]
    fn dashes_begin_no_comment(&self, start: usize) -> SyntaxError {
        let before = self.src[..start].chars().next_back().unwrap_or(' ');
        // (a character of a host's own text, before a stretch of antt's, may be one that is not drawn)
        let not_drawn = antt_text::lexer::forbidden_what(before);
        let said = not_drawn.as_deref().map(said_by_antt_text);
        self.finds(start, || Finding::DashesRightAfterACharacter {
            before: crate::parse::quoted(before.encode_utf8(&mut [0; 4])),
            not_drawn: said,
        })
    }

    #[cold]
    #[inline(never)]
    fn too_large_for_a_projection(&self, at: usize, numeral: &str) -> SyntaxError {
        self.finds(at, || Finding::NumeralTooLargeFor {
            numeral: crate::matter::parse::Token::Numeral {
                text: crate::parse::quoted(numeral),
            },
            read_as: NumeralReadAs::AProjection,
        })
    }

    #[cold]
    #[inline(never)]
    fn bad_char(&self, at: usize, c: char) -> SyntaxError {
        if let Some(message) = forbidden(c) {
            let why = said_by_antt_text(&message);
            self.finds(at, || Finding::ForbiddenCharacter { why })
        } else if c == '@' {
            // (whether it stands in a pattern is not known here)
            let character = crate::parse::quoted("@");
            let mut e = self.finds(at, || Finding::UnexpectedCharacter { character });
            let slip = crate::habits::Slip::AsPattern;
            crate::parse::noting(&mut e.message, Note::SlipOfForm { slip });
            e
        } else {
            self.finds(at, || Finding::UnexpectedCharacter {
                character: crate::parse::quoted(&self.src[at..at + c.len_utf8()]),
            })
        }
    }

    /// Record a comment spanning `start..self.pos` as trivia.
    fn comment(&mut self, start: usize) {
        let triv = Trivium::Comment(Span::new(start, self.pos));
        if self.newlines == 0 && !self.out.toks.is_empty() && self.pending == self.out.trivia.len()
        {
            // on the line of the previous token, with nothing between: it trails that token
            self.out.trivia.push(triv);
            let last = self.out.toks.last_mut().expect("nonempty");
            if last.trailing.0 == last.trailing.1 {
                last.trailing.0 = self.out.trivia.len() as u32 - 1;
            }
            last.trailing.1 = self.out.trivia.len() as u32;
            self.pending = self.out.trivia.len();
        } else {
            self.blank_run();
            self.out.trivia.push(triv);
        }
        self.newlines = 0;
    }

    fn blank_run(&mut self) {
        if self.newlines >= 2 {
            self.out.trivia.push(Trivium::Blank(self.newlines - 1));
        }
    }

    fn emit(&mut self, kind: TokKind, start: usize, end: usize) {
        self.blank_run();
        self.newlines = 0;
        let t = self.out.trivia.len() as u32;
        let col = self.col(start);
        self.out.toks.push(Token {
            kind,
            span: Span::new(start, end),
            line: self.line,
            col,
            leading: (self.pending as u32, t),
            trailing: (t, t),
        });
        self.pending = t as usize;
        self.pos = end;
    }

    /// Read the tokens that are left.
    fn run(&mut self) -> Result<(), SyntaxError> {
        if self.out.toks.last().is_none_or(|t| t.kind != TokKind::Eof) {
            while self.token()? {}
        }
        Ok(())
    }

    /// Read the next token, or the three of a use of imported syntax. `false`: it was the `Eof`.
    #[inline(always)]
    fn token(&mut self) -> Result<bool, SyntaxError> {
        self.skip()?;
        let Some(c) = self.peek() else {
            let at = self.src.len();
            self.emit(TokKind::Eof, at, at);
            return Ok(false);
        };
        let start = self.pos;
        if self.listing.is_some() && self.the_listing_has_ended() {
            self.listing = None;
        }
        if !self.out.syntax.is_empty()
            && let Some(k) = self.opener_at(start)
        {
            self.syntax_use(start, start + self.out.syntax[k].open.len(), k)?;
            return Ok(true);
        }
        match c {
            '(' => self.emit(TokKind::LParen, start, start + 1),
            ')' => self.emit(TokKind::RParen, start, start + 1),
            // (the list of an `open` line: no other `use` has a brace behind it)
            '{' if self.in_a_list_of_fields()
                || self.out.toks.last().map(|t| t.kind) == Some(TokKind::Rw(Rw::Use)) =>
            {
                self.listed += 1;
                self.emit(TokKind::LBrace, start, start + 1)
            }
            // (right after a dot stands a group's brace: `use M.{!}` brings the name `!`)
            '{' if self.peek_at(start + 1) == Some('!')
                && !(self.out.toks.last())
                    .is_some_and(|t| t.kind == TokKind::Dot && t.span.end as usize == start) =>
            {
                self.holes += 1;
                self.emit(TokKind::HoleOpen, start, start + 2)
            }
            '{' => self.emit(TokKind::LBrace, start, start + 1),
            '}' => {
                self.listed = self.listed.saturating_sub(1);
                self.emit(TokKind::RBrace, start, start + 1)
            }
            '⦃' => self.emit(TokKind::LInstance, start, start + c.len_utf8()),
            '⦄' => self.emit(TokKind::RInstance, start, start + c.len_utf8()),
            ';' => self.emit(TokKind::Semi, start, start + 1),
            ',' => self.emit(TokKind::Comma, start, start + 1),
            // (`x@1`, with no space, is the mark that antt prints on a name which a nearer name of its spelling hides, and `_@0` the one on a field whose label,
            // bare, would be read as something else: no surface syntax)
            '@' if (self.src[..start].chars().next_back())
                .is_some_and(|c| is_name_char(c) || c == ESCAPE_CLOSE)
                && self.peek_at(start + 1).is_some_and(|c| c.is_ascii_digit()) =>
            {
                let after = &self.src[start + 1..];
                let digits = after.bytes().take_while(u8::is_ascii_digit).count();
                // (a numeral or `_`: antt's surface print marks those with 0 alone, and nothing else with 0)
                let reads_otherwise = matches!(
                    self.out.toks.last().map(|t| t.kind),
                    Some(TokKind::Numeral(_) | TokKind::BigNumeral | TokKind::Rw(Rw::Underscore))
                );
                return Err(match (&after[..digits] == "0", reads_otherwise) {
                    (true, true) => self.finds(start, || Finding::NameWithTheMarkZero),
                    (false, false) => self.finds(start, || Finding::NameWithAMark),
                    // (`n@0`, `1@1`: nothing that antt's surface print writes)
                    _ => self.bad_char(start, '@'),
                });
            }
            '.' => self.dot(start)?,
            '"' => self.text(start)?,
            'b' if let Some((end, n)) = byte_at(self.src, start) => {
                self.emit(TokKind::Numeral(n.into()), start, end)
            }
            c if is_name_char(c) || c == ESCAPE_OPEN => self.name(start)?,
            ESCAPE_CLOSE => {
                return Err(self.finds(start, || Finding::EscapeCloserWithNoOpener));
            }
            c => return Err(self.bad_char(start, c)),
        }
        Ok(true)
    }

    /// The quoted text whose opening quote stands at `start`.
    #[inline(never)]
    fn text(&mut self, start: usize) -> Result<(), SyntaxError> {
        let (len, _) = antt_text::quoted::scan(&self.src[start..]).map_err(|fault| {
            let why = said_by_antt_text(&fault.why);
            self.finds(start + fault.at, || Finding::QuotedTextIllFormed { why })
        })?;
        let (src, to) = (self.src, start + len);
        if let Some((i, c)) = src[start..to]
            .char_indices()
            .find(|&(_, c)| is_forbidden(c))
        {
            return Err(self.bad_char(start + i, c));
        }
        self.emit(TokKind::Text, start, to);
        Ok(())
    }

    /// The imported syntax whose opener stands at `start`, where a token starts: of two, the longer
    /// opener's.
    #[inline(never)]
    fn opener_at(&self, start: usize) -> Option<usize> {
        let rest = &self.src[start..];
        (self.out.syntax.iter().enumerate())
            .filter(|(_, s)| s.word.is_none() && rest.starts_with(&*s.open))
            .max_by_key(|(_, s)| s.open.len())
            .map(|(k, _)| k)
    }

    /// The run `start..end` is the word of the imported syntax `k`, written by itself: a use follows, its opener after
    /// spaces on this line. In this file the word means nothing else.
    #[inline(never)]
    fn word_use(&mut self, start: usize, end: usize, k: usize) -> Result<(), SyntaxError> {
        let s = &self.out.syntax[k];
        let spaces = self.src[end..].len() - self.src[end..].trim_start_matches(' ').len();
        if !self.src[end + spaces..].starts_with(&*s.open) {
            return Err(a_word_with_no_opener(s, Span::new(start, end)));
        }
        let body = end + spaces + s.open.len();
        // (`{-` is one token, a comment's opener, and `{!` one, a hole's: by the longest match no `{` stands there, so the opener is not
        // there. Further in, the body is its plug-in's)
        if &*s.open == "{"
            && let Some(next @ ('-' | '!')) = self.peek_at(body)
        {
            return Err(a_brace_that_is_another_token(s, body, next));
        }
        self.syntax_use(start, body, k)
    }

    /// One use of imported syntax `k`, whose opener stands at `start..body`: the opener, the raw body up
    /// to the matching closer, the closer.
    #[inline(never)]
    fn syntax_use(&mut self, start: usize, body: usize, k: usize) -> Result<(), SyntaxError> {
        let opener = Span::new(start, body);
        let end = crate::plugin::extent(self.src, opener, k, &self.out.syntax, self.guests)?;
        self.emit(TokKind::SyntaxOpen, start, body);
        // (held to what a comment's text is held to, and for the same reasons)
        self.pos = end;
        self.check_comment_text(body)?;
        self.emit(TokKind::SyntaxBody, body, end);
        self.crossed(body, end);
        self.emit(
            TokKind::SyntaxClose,
            end,
            end + self.out.syntax[k].close.len(),
        );
        Ok(())
    }

    /// Skip spaces, newlines and comments, recording trivia.
    fn skip(&mut self) -> Result<(), SyntaxError> {
        loop {
            let Some(c) = self.peek() else { return Ok(()) };
            match c {
                ' ' => self.pos += 1,
                '\n' => {
                    self.pos += 1;
                    self.newlines += 1;
                    self.line += 1;
                    self.line_start = self.pos;
                }
                '-' if self.src[self.pos..].starts_with("--") => {
                    let start = self.pos;
                    // (right after `{!`, after the closer of imported syntax, or where a stretch begins)
                    if !dashes_begin_a_comment(self.src, start) {
                        return Err(self.dashes_begin_no_comment(start));
                    }
                    self.pos = self.src[start..]
                        .find('\n')
                        .map_or(self.src.len(), |k| start + k);
                    self.check_comment_text(start)?;
                    self.comment(start);
                }
                '{' if self.src[self.pos..].starts_with("{-") => {
                    let start = self.pos;
                    // (a comment left open is read to the end of the text, and its characters are
                    // looked at first: a hidden one in its `-}` may be why it is open)
                    let closed = self.block_comment();
                    self.check_comment_text(start)?;
                    closed?;
                    self.comment(start);
                }
                _ => return Ok(()),
            }
        }
    }

    /// Comments may hold anything printable, but not the characters that are errors in code:
    /// tabs would make a re-indented comment lie about columns, invisible or bidirectional
    /// controls hide text from a reviewer wherever they are (one inside `-}` hides a comment's
    /// end), and a line or paragraph separator (U+2028/9) inside a line comment would display as a
    /// line break the lexer does not see.
    fn check_comment_text(&self, start: usize) -> Result<(), SyntaxError> {
        match (self.src[start..self.pos].char_indices()).find(|&(_, c)| is_forbidden(c)) {
            Some((i, c)) => Err(self.bad_char(start + i, c)),
            None => Ok(()),
        }
    }

    fn block_comment(&mut self) -> Result<(), SyntaxError> {
        let start = self.pos;
        let end = block_comment_end(self.src, start);
        self.pos = end.unwrap_or(self.src.len());
        self.crossed(start, self.pos);
        end.map(|_| ()).ok_or_else(|| {
            let mut refusal = unterminated_comment(start);
            // (as in `use A.{-x, y}`)
            if self.src[start + 2..].starts_with(|c: char| !c.is_whitespace()) {
                (refusal.message).advise_perhaps(
                    "to put a brace before a name that begins with `-`, leave a space: `{ -`",
                );
            }
            refusal
        })
    }

    /// Count the line breaks of `from..to`, which the lexer has gone over in one step.
    fn crossed(&mut self, from: usize, to: usize) {
        if let Some(n) = self.src[from..to].rfind('\n') {
            self.line += self.src[from..to].bytes().filter(|&b| b == b'\n').count() as u32;
            self.line_start = from + n + 1;
        }
    }

    /// Scan a name run starting at `at` (a name character); returns its end.
    fn scan_run(&self, at: usize) -> Result<usize, SyntaxError> {
        let plain = |b: &&u8| **b != b'!' && ASCII_IN_A_NAME.get(**b as usize) == Some(&true);
        let mut end = at + self.src.as_bytes()[at..].iter().take_while(plain).count();
        while let Some(c) = self.peek_at(end) {
            if c == '!' && self.holes > 0 && self.peek_at(end + 1) == Some('}') && end > at {
                break; // inside a hole `!}` closes it and is its own token
            }
            if is_name_char(c) {
                end += c.len_utf8();
            } else if c == ' ' || c == '\n' || is_delimiter(c) {
                break;
            } else {
                return Err(self.bad_char(end, c));
            }
        }
        Ok(end)
    }

    /// Scan one segment of a name starting at `at`: name runs and escapes `«…»`. An escape is one atom of the name, so on either side of it
    /// stands a hole, `◌«x»◌`, or nothing of the segment. Returns the segment's end, and whether it has an escape.
    fn scan_segment(&self, at: usize) -> Result<(usize, bool), SyntaxError> {
        let (mut end, mut escaped) = (at, false);
        loop {
            if self.peek_at(end) != Some(ESCAPE_OPEN) {
                end = self.scan_run(end)?;
                if self.peek_at(end) != Some(ESCAPE_OPEN) {
                    return self.a_segment(at, end, escaped);
                }
                if !self.src[at..end].ends_with(HOLE) {
                    return Err(self.finds(end, || Finding::EscapeSetTightAfterAPart));
                }
            }
            end = self.scan_escape(end)?;
            escaped = true;
            // (inside a hole `!}` closes it and is its own token, as after a run; and `--` begins a comment)
            let after = &self.src[end..];
            let ends = self.holes > 0 && after.starts_with("!}") || after.starts_with("--");
            match self.peek_at(end) {
                Some(HOLE) => {}
                Some(c) if !ends && (is_name_char(c) || c == ESCAPE_OPEN) => {
                    return Err(self.finds(end, || Finding::PartSetTightAfterAnEscape));
                }
                _ => return self.a_segment(at, end, escaped),
            }
        }
    }

    /// [`Self::scan_segment`]'s answer, unless the segment has holes that do not alternate with parts.
    fn a_segment(
        &self,
        at: usize,
        end: usize,
        escaped: bool,
    ) -> Result<(usize, bool), SyntaxError> {
        let written = &self.src[at..end];
        if !written.is_ascii()
            && written.contains(HOLE)
            && !atoms::alternates(&atoms::canonical(written))
        {
            return Err(self.finds(at, || Finding::HoleOfNoOperator {
                word: crate::parse::quoted(written),
            }));
        }
        Ok((end, escaped))
    }

    /// Scan the escape `«…»` that starts at `at`; returns its end.
    fn scan_escape(&self, at: usize) -> Result<usize, SyntaxError> {
        let inside = at + ESCAPE_OPEN.len_utf8();
        let mut end = inside;
        while let Some(c) = self.peek_at(end).filter(|&c| is_name_char(c) && c != HOLE) {
            end += c.len_utf8();
        }
        match self.peek_at(end) {
            Some(ESCAPE_CLOSE) => {}
            Some(c) if is_forbidden(c) => return Err(self.bad_char(end, c)),
            Some(c) if c != '\n' => {
                return Err(self.finds(end, || Finding::NotInAnEscapedName {
                    character: crate::parse::quoted(&self.src[end..end + c.len_utf8()]),
                }));
            }
            _ => {
                return Err(self.finds(at, || Finding::EscapeNotClosed));
            }
        }
        match &self.src[inside..end] {
            "" => {
                return Err(self.finds(at, || Finding::EmptyEscape));
            }
            "_" => {
                return Err(self.finds(at, || Finding::UnderscoreEscaped));
            }
            hole if hole.starts_with('?') => {
                return Err(self.finds(at, || Finding::QuestionMarkEscaped));
            }
            own @ "deriving" => {
                return Err(self.finds(at, || Finding::OwnSegmentEscaped {
                    text: crate::parse::quoted(own),
                }));
            }
            _ => {}
        }
        Ok(end + ESCAPE_CLOSE.len_utf8())
    }

    /// Emit the token of a name that is written with an escape, and record the name that it spells ([`name_spelled`]).
    fn emit_name(&mut self, kind: TokKind, start: usize, end: usize) {
        let written = &self.src[start..end];
        if let Cow::Owned(spelled) = name_spelled(written) {
            (self.out.spelled_otherwise).push((start as u32, spelled.into(), true));
        }
        self.emit(kind, start, end);
    }

    fn name(&mut self, start: usize) -> Result<(), SyntaxError> {
        if self.holes > 0 && self.src[start..].starts_with("!}") {
            self.holes -= 1;
            self.emit(TokKind::HoleClose, start, start + 2);
            return Ok(());
        }
        let src = self.src;
        let (first_end, first_escaped) = self.scan_segment(start)?;
        let mut end = first_end;
        let mut escaped = first_escaped;
        let mut qualified = false;
        // `M.N.f`: dots with a name character on both sides join runs into one token (in the list of an `open` line each is a field of its own)
        while self.peek_at(end) == Some('.') && !self.in_a_list_of_fields() {
            match self.peek_at(end + 1) {
                Some(c) if is_name_char(c) || c == ESCAPE_OPEN => {
                    let seg_start = end + 1;
                    let (seg_end, with_an_escape) = self.scan_segment(seg_start)?;
                    end = seg_end;
                    qualified = true;
                    if with_an_escape {
                        escaped = true;
                        continue;
                    }
                    let seg = &src[seg_start..end];
                    // a segment is a name, or the number of a positional field, `p.0`: not where all that stands before
                    // the dot is a numeral, which has no fraction, and not a comment opener
                    match word_kind(seg).map_err(|why| self.numeral_ill_formed(seg_start, why))? {
                        TokKind::Numeral(_) | TokKind::BigNumeral
                            if Numeral::read(&src[start..seg_start - 1]).is_some() =>
                        {
                            return Err(self.finds(seg_start - 1, || Finding::NumeralWithAFraction));
                        }
                        TokKind::BigNumeral => {
                            return Err(self.too_large_for_a_projection(seg_start - 1, seg));
                        }
                        _ => {}
                    }
                    if seg.starts_with("--") {
                        return Err(self.finds(seg_start, || Finding::DashesWantASpace));
                    }
                }
                // (a binder's dot follows, or a group's, `a.b.{c, d}`: it is the next token)
                None | Some(' ' | '\n' | '{') => break,
                Some(c) if is_forbidden(c) => return Err(self.bad_char(end + 1, c)),
                Some(_) => return Err(self.no_segment_follows(end)),
            }
        }
        let rooted = qualified
            && !first_escaped
            && word_kind(&src[start..first_end]) == Ok(TokKind::Rw(Rw::Package));
        // (`use package.a.b`: right behind `use` the word is left out of the token, so whoever reads the path sees `a.b`. That the word stood there is asked of the text
        // ([`behind_package`]): the loader reads such a path among the libraries alone, and the formatter writes the word again. Inside a group a path
        // goes on from the group's)
        // (a host's text has a word of its own for `use`, which is no token here: [`lex_use_tree`])
        let before = match &self.out.toks[..] {
            [before @ .., open] if open.kind == TokKind::LParen => before,
            before => before,
        };
        let behind_use = match before.last().map(|t| t.kind) {
            Some(TokKind::Rw(Rw::Use)) => self.listing.is_none(),
            Some(last) => last == TokKind::Rw(Rw::From),
            None => self.out.toks.is_empty() && self.begins_behind_use,
        };
        let start = if rooted && behind_use {
            first_end + 1
        } else {
            start
        };
        // (what is left would itself read as a path behind the keyword)
        if rooted
            && behind_use
            && (segments(src, Span::new(start, end)).next())
                .is_some_and(|next| next.kind == TokKind::Rw(Rw::Package))
        {
            return Err(self.finds(start, || Finding::PackageAfterUsePackage));
        }
        let qualified = qualified && src[start..end].contains('.');
        let kind = if qualified {
            // (its segments also spell generated names, `Sg.tail_pair_0`: no check of their parts)
            TokKind::QName
        } else if escaped {
            TokKind::Name
        } else {
            word_kind(&src[start..end]).map_err(|why| self.numeral_ill_formed(start, why))?
        };
        let kind = match (kind, &src[start..end]) {
            (TokKind::Name, "from" | "*") | (TokKind::Rw(Rw::Open | Rw::Use), _) => {
                self.word_of_a_listing(kind, start, end)
            }
            _ => kind,
        };
        // (a word that begins imported syntax, held as a reserved word is: not in a dotted name, and not escaped)
        if kind == TokKind::Name
            && !escaped
            && !self.out.syntax.is_empty()
            && let Some(k) =
                (self.out.syntax.iter()).position(|s| s.word.as_deref() == Some(&src[start..end]))
        {
            return self.word_use(start, end, k);
        }
        match escaped {
            true => self.emit_name(kind, start, end),
            false => self.emit(kind, start, end),
        }
        Ok(())
    }

    /// In the list of an `open` line.
    fn in_a_list_of_fields(&self) -> bool {
        self.listed > 0 || (self.listing).is_some_and(|it| it.used && it.word == Rw::Open)
    }

    /// Whether the next token is past the end of [`Self::listing`]'s line, by the layout rule.
    #[inline(never)]
    fn the_listing_has_ended(&mut self) -> bool {
        let (Some(line), Some(last)) = (self.listing, self.out.toks.last()) else {
            return false;
        };
        let may_close = !line.used && self.src[self.pos..].starts_with([')', '}', '⦄', ']', '!']);
        let goes_on = last.line == self.line || self.listed > 0 || self.a_hosts_line;
        !goes_on && self.col(self.pos) + u32::from(may_close) <= line.column
    }

    /// The kind of the word at `start..end`, which by itself is a `kind`: `open`, `use`, `from` or `*`. Updates [`Self::listing`].
    #[inline(never)]
    fn word_of_a_listing(&mut self, kind: TokKind, start: usize, end: usize) -> TokKind {
        match (kind, &self.src[start..end], &mut self.listing) {
            (TokKind::Rw(Rw::Use), _, Some(line)) => line.used = true,
            (TokKind::Name, "*", Some(_)) => self.a_glob_behind_use(),
            (TokKind::Rw(Rw::Open), ..) => self.listing = Some(self.begun(Rw::Open, start).0),
            (TokKind::Name, "from", None) if self.a_hosts_line && self.out.toks.is_empty() => {
                self.listing = Some(self.begun(Rw::From, start).0);
                return TokKind::Rw(Rw::From);
            }
            (TokKind::Name, "from", None) if self.of_a_file && start >= self.no_use_before => {
                let (line, heads_it) = self.begun(Rw::From, start);
                if heads_it && !self.in_a_bracket() && self.a_use_follows(line, end) {
                    self.listing = Some(line);
                    return TokKind::Rw(Rw::From);
                }
            }
            _ => {}
        }
        kind
    }

    fn in_a_bracket(&mut self) -> bool {
        let (counted, open) = &mut self.brackets;
        for t in &self.out.toks[*counted..] {
            *open += i32::from(t.kind.opens_bracket()) - i32::from(t.kind.closes_bracket());
        }
        *counted = self.out.toks.len();
        *open > 0
    }

    /// The line that `word`, at `start`, would begin, and whether nothing but marks stands before the word on its line, or in its block.
    fn begun(&mut self, word: Rw, start: usize) -> (Listing, bool) {
        let own = (self.line, self.col(start));
        let toks = &self.out.toks;
        let a_mark = |t: &&Token| matches!(t.kind, TokKind::Rw(word) if word.is_a_mark());
        let first = toks.len() - toks.iter().rev().take_while(a_mark).count();
        let (line, column) = toks.get(first).map_or(own, |t| (t.line, t.col));
        let heads_it = toks[..first]
            .last()
            .is_none_or(|t| t.line < line || matches!(t.kind, TokKind::Rw(Rw::Where | Rw::Mutual)));
        let used = false;
        (Listing { word, column, used }, heads_it)
    }

    /// Whether a `use` follows on `line` from `end` on, outside brackets and before whatever [`ends_the_look_for_a_use`].
    fn a_use_follows(&mut self, line: Listing, end: usize) -> bool {
        let syntax = match self.in_the_header {
            true => &[],
            false => &self.out.syntax[..],
        };
        let begins = (self.line, self.line_start as u32);
        let mut ahead = Lexer::new(self.src, end, begins, syntax, self.guests);
        ahead.listing = Some(line);
        ahead.emit(TokKind::Rw(Rw::From), end, end);
        let mut open = 0usize;
        loop {
            let seen = ahead.out.toks.len();
            self.no_use_before = ahead.pos;
            if ahead.skip().is_err() || ahead.the_listing_has_ended() {
                return false;
            }
            match ahead.token() {
                Ok(true) => {}
                Ok(false) => return false,
                // (what cannot be read is then refused as part of the line)
                Err(_) => {
                    let line = self.src[self.no_use_before..].lines().next();
                    let code = |it: &&str| !it.starts_with("--") && !it.starts_with("{-");
                    let words = line.into_iter().flat_map(|it| it.split(' '));
                    return words.take_while(code).any(|it| it == "use");
                }
            }
            match ahead.out.toks[seen].kind {
                TokKind::Rw(Rw::Use) => return open == 0,
                kind if open == 0 && ends_the_look_for_a_use(kind) => return false,
                kind if kind.closes_bracket() && open == 0 => return false,
                kind => {
                    open += usize::from(kind.opens_bracket());
                    open -= usize::from(kind.closes_bracket());
                }
            }
        }
    }

    /// Before the `*` of `from a.b use *`: the path's token comes to spell `a.b.*`, as that of `use a.b.*` does.
    fn a_glob_behind_use(&mut self) {
        let [.., from, path, used] = &mut self.out.toks[..] else {
            return;
        };
        if (from.kind, used.kind) != (TokKind::Rw(Rw::From), TokKind::Rw(Rw::Use))
            || !matches!(path.kind, TokKind::Name | TokKind::QName)
        {
            return;
        }
        path.kind = TokKind::QName;
        let (table, at) = (&mut self.out.spelled_otherwise, path.span);
        let escaped = table.pop_if(|it| it.0 == at.start);
        let spelled = escaped.as_ref().map_or(at.text(self.src), |it| &it.1);
        table.push((at.start, format!("{spelled}.*").into(), escaped.is_some()));
    }

    fn dot(&mut self, start: usize) -> Result<(), SyntaxError> {
        match self.peek_at(start + 1) {
            None | Some(' ' | '\n' | '{') => {
                self.emit(TokKind::Dot, start, start + 1);
                Ok(())
            }
            Some('.') if self.peek_at(start + 2) != Some('.') => {
                self.emit(TokKind::Rw(Rw::Rest), start, start + 2);
                Ok(())
            }
            // (behind a field in the list of an `open` line)
            Some(_) if self.in_a_list_of_fields() => {
                self.emit(TokKind::Dot, start, start + 1);
                Ok(())
            }
            Some(c) if is_name_char(c) || c == ESCAPE_OPEN => {
                let (end, escaped) = self.scan_segment(start + 1)?;
                if escaped {
                    let place = atoms::as_a_place(&atoms::canonical(&self.src[start + 1..end]));
                    self.emit_name(
                        place.map_or(TokKind::ProjName, TokKind::ProjNum),
                        start,
                        end,
                    );
                    return Ok(());
                }
                let word = &self.src[start + 1..end];
                if word.starts_with("--") {
                    return Err(self.finds(start + 1, || Finding::DashesWantASpace));
                }
                let kind = match Numeral::read(word) {
                    Some(read) => match read
                        .map_err(|why| self.numeral_ill_formed(start + 1, why))?
                        .small()
                    {
                        Some(n) => TokKind::ProjNum(n),
                        None => {
                            return Err(self.too_large_for_a_projection(start, word));
                        }
                    },
                    None => TokKind::ProjName,
                };
                self.emit(kind, start, end);
                Ok(())
            }
            Some(c) if is_forbidden(c) => Err(self.bad_char(start + 1, c)),
            Some(_) => {
                let mut e = self.finds(start, || Finding::DotByItselfHasNoUse);
                if crate::habits::way("...").is_some() && self.src[start..].starts_with("...") {
                    let written = crate::parse::quoted("...");
                    crate::parse::noting(&mut e.message, Note::WrittenSoElsewhere { written });
                }
                Err(e)
            }
        }
    }
}

/// What a run of name characters is when it stands by itself: a numeral, a reserved word, a hole or a name. It is the lexer's one classifier
/// of words. [`Lexer::name`] asks it of a run that no dot joins to another, and [`segments`] asks it of each segment of a dotted name.
/// `Err`: the run is taken for a numeral and is not well formed ([`Numeral::read`]).
fn word_kind(word: &str) -> Result<TokKind, String> {
    if let Some(read) = Numeral::read(word) {
        return read.map(|n| n.small().map_or(TokKind::BigNumeral, TokKind::Numeral));
    }
    Ok(match Rw::lookup(word) {
        Some(r) => TokKind::Rw(r),
        None if word == "?" => TokKind::Hole,
        None if word.starts_with('?') => TokKind::NamedHole,
        None => TokKind::Name,
    })
}

/// One segment of a dotted name ([`segments`]).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Segment<'s> {
    /// what the lexer makes of the segment where it stands by itself
    pub kind: TokKind,
    /// the name that it spells ([`name_spelled`])
    pub text: Cow<'s, str>,
    /// where it stands, the delimiters of an escape included
    pub span: Span,
}

/// The segments of the dotted name that stands at `at` of `src`, in order. `package.lib.«in».0` has four: the reserved word `package`, the
/// names `lib` and `in`, and the numeral `0`.
///
/// The lexer makes one token of a dotted name ([`TokKind::QName`]), and so puts off saying what its segments are. Whoever reads the token
/// asks here. Each segment is classified as a word that stands by itself is, by the same function (`word_kind`), and an escaped segment is a
/// name whatever it spells. So `package.x` begins with a reserved word and `«package».x` with a name, and no later phase compares
/// spellings to tell the two apart. What a reserved word means where it stands is the reader's to say: the scope checker takes `package` as
/// the first segment for the libraries, and every other reserved word, and `package` in a later segment, for the name that it spells.
///
/// The text need not be a token's: a dotted name that antt has printed, or a module's name, is read the same way.
pub fn segments(src: &str, at: Span) -> impl Iterator<Item = Segment<'_>> {
    let mut start = at.start as usize;
    // (no escape holds a dot)
    at.text(src).split('.').map(move |written| {
        let span = Span::new(start, start + written.len());
        start += written.len() + 1;
        let kind = match written.contains(ESCAPE_OPEN) {
            true => TokKind::Name,
            // (a numeral that is not well formed, `0x.f`, has no kind. It counts as a name, which nothing is bound under)
            false => word_kind(written).unwrap_or(TokKind::Name),
        };
        let text = name_spelled(written);
        Segment { kind, text, span }
    })
}

/// A numeral as it is written (spec §2.1): `31`, `1_000`, `0x1f`, `0o37`, `0b1_1111`, `b'a'`.
#[derive(Copy, Clone)]
pub(crate) struct Numeral<'a> {
    /// 10, 16, 8 or 2; 256 for a byte literal, `b'a'`, which `digits` holds whole
    base: u32,
    /// what follows the prefix: digits of that base, with one `_` between some pairs of them
    digits: &'a str,
}

impl<'a> Numeral<'a> {
    /// Reads the run `word`. It is taken for a numeral if it begins with a digit and holds only digits and `_`, or if it
    /// begins with `0x`, `0o` or `0b` (or `0X`, `0O`, `0B`) and goes on in ASCII letters, digits and `_` only.
    /// `None`: it is not a numeral (`0≤n` and `3kg` are names).
    /// `Some(Err(why))`: it is taken for one and is not well formed.
    pub(crate) fn read(word: &'a str) -> Option<Result<Self, String>> {
        if antt_text::quoted::byte(word).is_some_and(|(len, _)| len == word.len()) {
            let (base, digits) = (256, word);
            return Some(Ok(Numeral { base, digits }));
        }
        let (base, in_words) = match word.as_bytes() {
            [b'0', b'x' | b'X', ..] => (16, "hexadecimal"),
            [b'0', b'o' | b'O', ..] => (8, "octal"),
            [b'0', b'b' | b'B', ..] => (2, "binary"),
            [b'0'..=b'9', ..] => (10, "decimal"),
            _ => return None,
        };
        let (prefix, digits) = word.split_at(if base == 10 { 0 } else { 2 });
        let fits = |b: u8| match base {
            10 => b.is_ascii_digit() || b == b'_',
            _ => b.is_ascii_alphanumeric() || b == b'_',
        };
        if !digits.bytes().all(fits) {
            return None;
        }
        let of_digits = |group: &str| !group.is_empty() && group.chars().all(|c| c.is_digit(base));
        let lower = prefix.to_ascii_lowercase();
        if lower == prefix && digits.split('_').all(of_digits) {
            return Some(Ok(Numeral { base, digits }));
        }
        let read_as =
            format!("`{word}` is read as a numeral in {in_words}, since it begins `{prefix}`");
        let or_a_name = format!("or, for a name, write `«{word}»`");
        let groups: Vec<&str> = digits.split('_').filter(|g| !g.is_empty()).collect();
        let mended = groups.join("_");
        Some(Err(
            if let Some(c) = digits.chars().find(|&c| c != '_' && !c.is_digit(base)) {
                format!("{read_as}, and `{c}` is not a digit there: mend it, {or_a_name}")
            } else if mended.is_empty() {
                format!("{read_as}, and it has no digits: add some, as in `{lower}0`, {or_a_name}")
            } else if mended != digits {
                format!(
                    "in a numeral each `_` must stand alone between two digits: write `{lower}{mended}`"
                )
            } else {
                format!("a numeral's prefix is written in lower case: write `{lower}{digits}`")
            },
        ))
    }

    /// Whether `word` is a well-formed numeral.
    pub(crate) fn is(word: &str) -> bool {
        matches!(Numeral::read(word), Some(Ok(_)))
    }

    fn values(self) -> impl Iterator<Item = u32> {
        let byte = antt_text::quoted::byte(self.digits).map(|(_, n)| u32::from(n));
        // (none of a byte's characters: 256 is no base that `to_digit` takes)
        let digits = self.digits.chars().filter(move |_| byte.is_none());
        (byte.into_iter()).chain(digits.filter_map(move |c| c.to_digit(self.base)))
    }

    /// The number, if it fits.
    pub(crate) fn small(self) -> Option<u32> {
        (self.values()).try_fold(0u32, |n, d| n.checked_mul(self.base)?.checked_add(d))
    }

    /// The number in decimal digits. A decimal numeral keeps its leading zeros.
    pub(crate) fn decimal(self) -> std::borrow::Cow<'a, str> {
        if self.base == 10 {
            return match self.digits.contains('_') {
                true => self.digits.replace('_', "").into(),
                false => self.digits.into(),
            };
        }
        // The number is held in limbs of nine decimal digits, lowest first. Digits are taken in eight at a time: every limb is
        // multiplied by the base to the power of how many were taken (2³² at most, so the product fits a u64), and their value
        // is carried in at the lowest. So the time grows with the square of the numeral's length.
        const LIMB: u64 = 1_000_000_000;
        let values: Vec<u32> = self.values().collect();
        let mut limbs: Vec<u64> = Vec::new();
        for eight in values.chunks(8) {
            let scale = u64::from(self.base).pow(eight.len() as u32);
            let mut carry = (eight.iter()).fold(0, |n, &d| n * u64::from(self.base) + u64::from(d));
            for limb in &mut limbs {
                let scaled = *limb * scale + carry;
                (*limb, carry) = (scaled % LIMB, scaled / LIMB);
            }
            while carry > 0 {
                limbs.push(carry % LIMB);
                carry /= LIMB;
            }
        }
        let mut decimal = limbs.pop().unwrap_or(0).to_string();
        for limb in limbs.iter().rev() {
            decimal.push_str(&format!("{limb:09}"));
        }
        decimal.into()
    }
}

/// What `part` lexes as when written alone, if not as a name: [`read_alone`], in words.
pub(crate) fn not_a_name(part: &str) -> Option<String> {
    read_alone(part).map(|read| crate::matter::Wording::of_a_clause_alone(&read))
}

/// What `part` lexes as when written alone, if not as a name.
pub(crate) fn read_alone(part: &str) -> Option<crate::matter::names::ReadAlone> {
    use crate::matter::names::ReadAlone;
    if part.is_empty() {
        None
    } else if let Some(word) = Rw::lookup(part) {
        Some(ReadAlone::ReservedWord { word })
    } else if let Some(read) = Numeral::read(part) {
        Some(match read.is_ok() {
            true => ReadAlone::Numeral,
            false => ReadAlone::MalformedNumeral,
        })
    } else if part.starts_with('?') {
        Some(ReadAlone::Hole)
    } else if part.starts_with("--") {
        Some(ReadAlone::StartOfAComment)
    } else {
        None
    }
}

/// For a syntax error at token `at` of `toks`: the nearest name at or before it in which punctuation is glued
/// to a `_`, or a part is no name, and its place, for [`bad_part_note_of`]. The name is a likely cause: `λ_. t` and `… ↦ _]` lex a name where punctuation was meant,
/// and after `◌↦◌ : …` the clause `A ↦ B = A` does not parse.
pub(crate) fn bad_part_near<'a>(
    src: &'a str,
    toks: &[Token],
    at: usize,
) -> Option<(Place, &'a str)> {
    let upto = toks.len().min(at + 1);
    (toks[..upto].iter().rev())
        .filter(|t| t.kind == TokKind::Name)
        .find_map(|t| {
            let name = t.span.text(src);
            // (a name written escaped is not held to the rule, nor is that of a syntax behind a word, `sum [◌]`)
            if name.starts_with(ESCAPE_OPEN) || name.contains([' ', '(', '{']) {
                return None;
            }
            let bad = atoms::has_a_hole(name) && part_not_a_name(name).is_some();
            (bad || glued_punctuation(name).is_some()).then_some((Place::of(t), name))
        })
}

/// The note on `name`, which stands at `at` ([`bad_part_near`]).
pub(crate) fn bad_part_note_of(at: Place, name: &str) -> Parts {
    let told = match glued_punctuation(name) {
        Some(part) => format!(
            "`{name}` is one name; to write `{part}` itself beside a `_`, put a space between them"
        ),
        None => {
            let (_, part, what) = part_not_a_name(name).expect("it has such a part");
            bad_part_message(name, part, &what)
        }
    };
    crate::m![" (note: at ", at, format!(", {told})")]
}

/// The first piece of `name` that is punctuation (or `λ`) glued to a `_`: more often a missing space (`λ_. t`, `↦ _]`) than a name.
/// Beside a word it is a name like any other, as `×_prop` is.
pub(crate) fn glued_punctuation(name: &str) -> Option<&str> {
    if name.contains(char::is_alphanumeric) && !name.starts_with("λ_") {
        return None;
    }
    let punctuation =
        |part: &&str| Rw::lookup(part).is_some_and(|rw| !rw.is_wordlike() || rw == Rw::Lambda);
    (name.split('_').filter(|part| part.len() < name.len())).find(punctuation)
}

/// The refusal of `name` for its `part`, which is `what`: what happened, the rule, what to do.
pub(crate) fn bad_part_message(name: &str, part: &str, what: &str) -> String {
    format!(
        "the name `{name}` has the part `{part}`, which is {what}; in a name `◌` marks an argument \
         place and each part between those places must itself be a name: rename it"
    )
}

/// A name that begins like a list with no spaces in its brackets: `[a]`, `[a`, `[[1`, `[[]]`.
pub(crate) fn begins_like_a_list(w: &str) -> bool {
    let inside = w.trim_start_matches('[');
    let begins = |c: char| c.is_alphanumeric() || c == '_' || c == ']' && w.starts_with("[[");
    inside.len() < w.len() && inside.starts_with(begins)
}

/// A name that looks like a bracket written tight against its contents: `[i`, `[[i` or `a]` — but not
/// `[]`, `[[◌]]` and the like, which are ordinary names made of brackets.
pub(crate) fn looks_tight_bracket(w: &str) -> bool {
    let inner = |c: Option<char>| c.is_some_and(|c| !matches!(c, '[' | ']' | '_' | HOLE));
    (w.starts_with('[') && !w.ends_with(']') && inner(w.trim_start_matches('[').chars().next()))
        || (w.ends_with(']') && !w.starts_with('[') && inner(w.chars().rev().nth(1)))
}

/// A name with more `]` than `[`, such as `]]` or `[]]`, which may have taken the closer of a `[` that is still open.
pub(crate) fn may_hold_a_closer(w: &str) -> bool {
    !w.contains(['_', HOLE]) && w.matches(']').count() > w.matches('[').count()
}
