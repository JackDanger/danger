// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The names another front end hands antt, with the places in that front end's own source text
//! they stand at.
//!
//! In the scoped tree ([`crate::scope::Scoped`], [`crate::ast`]) a name is a [`TokIx`], an index
//! into one file's token stream, and its text is never stored: it is sliced from the file by the
//! token's span. antt's own scoper gets its tokens from antt's lexer. A front end that reads
//! another language has a file of its own and no such tokens, so it mints them here, each at the
//! name's own place in its file (as a rule one for each occurrence of a name; [`NameRef`] says
//! when more). Every error place and every name
//! in a message then points into that file.
//!
//! A name need not stand in the text ([`Origin`]). It then has an anchor, the place that messages
//! about it point at, and a word on who made it.
//!
//! A GIVEN name ([`NameTable::given`]) is a name like a written one in all but that it stands
//! nowhere: a generated module's export, a generated term's label.
//!
//! A GENERATED name is what a front end makes up as it translates: a variable for a hoisted
//! subterm, the λ of a generated term, a helper declaration. Its spelling is only a hint to show.
//! No text names it, the front end's or antt's, whatever that text spells: the table finds no name
//! by its spelling, and a generated name is mentioned only through the handle that minting it
//! gave ([`crate::build::Var::generated`] for a binder, [`NameTable::generated`] for a declared
//! name). Neither handle is a [`NameRef`], which is what the builder takes for a LABEL, a name that
//! is found by its spelling (a projected field, a named argument, a level parameter). Two kinds
//! of name are a binder and a label in one: a record's field where it is declared, and an implicit binder.
//! There the builder refuses a generated binder as a misuse.
//!
//! The table belongs to the front end. It lends it to the session when it submits a group, as
//! antt's scope checker lends [`crate::scope::Toks`]; nothing here is global.
//!
//! A name is a number in its table, so read in another table it would be another name. The compiler
//! rules that out. A table is made from a [`Brand`], whose lifetime `'t` no other table has. The table, its
//! names and all that is built of them have `'t` in their types, and so has the
//! [`crate::session::entry::Entry`] that reads them. Where things of two tables meet, in one call or in two
//! calls of one entry, the program does not compile. A table may serve several
//! entries.

pub use crate::matter::names::WhyNoName;
use crate::scope::Toks;
use crate::span::{Handle, Placed, Span};
use crate::token::{
    ESCAPE_CLOSE, ESCAPE_OPEN, GeneratedTok, Rw, TokIx, TokKind, Token, Tokens, lex,
};
use antt_text::atoms;
use std::borrow::Cow;
use std::marker::PhantomData;

/// Which table a name is a name of, as a part of its type: an invariant phantom lifetime, as the kernel
/// marks a task's values in `crates/antt-terms/src/store/table.rs`. (The kernel calls this marker `Brand`;
/// here [`Brand`] is what a table is made from.) It takes no room. Every type that holds a name's number
/// has the parameter `'t`, through a field of this type or through a field that has one.
pub(crate) type Mark<'t> = PhantomData<fn(&'t ()) -> &'t ()>;

/// What one [`NameTable`] is made from ([`NameTable::new`] consumes it), and what gives the table, its
/// names and all that is built of them their `'t`. Only [`branded`] makes one. It has no `Clone`,
/// `Copy` or `Default`, so no two tables have one `'t`:
/// ```compile_fail,E0382
/// antt_elab::names::branded(|brand| {
///     let first = antt_elab::names::NameTable::new("x", brand);
///     let second = antt_elab::names::NameTable::new("x", brand);
/// });
/// ```
pub struct Brand<'t>(Mark<'t>);

/// Call `f` with a new [`Brand`]. `f` is written for every `'t`, so inside it `'t` is equal to no other
/// lifetime, another call's `'t` included, and nothing whose type mentions `'t` leaves it (Haskell's
/// `runST`). A front end with several tables nests one call in another.
pub fn branded<R>(f: impl for<'t> FnOnce(Brand<'t>) -> R) -> R {
    f(Brand(PhantomData))
}

/// Whether antt's lexer reads `text` as exactly one name, with nothing around it.
fn is_one_name(text: &str) -> bool {
    match crate::token::is_a_plain_word(text) {
        true => crate::token::Rw::lookup(text).is_none(),
        false => lexes_as_one_name(text),
    }
}

fn lexes_as_one_name(text: &str) -> bool {
    lex(text).is_ok_and(|ts| {
        matches!(ts.toks.as_slice(), [one, eof]
            if one.kind == TokKind::Name
                && eof.kind == TokKind::Eof
                && one.span == Span::new(0, text.len()))
    })
}

/// `name`, qualified or not, as antt's own text writes it, so that it reads back as that one name:
/// a segment that would not is written escaped, `«in»`, `M.«--x»` (§2.1). Every printer
/// that prints into the surface language writes names through this.
///
/// `name` is a name in its canonical spelling ([`antt_text::atoms`]). A name that is one atom needs the escape if bare it would lex as something else (a reserved word, a
/// numeral, the start of a comment), `«in»`, or if it is `←`, which bare is read as a nested action's or a statement's arrow. (`'` has it wherever it stands.) As a segment of a qualified name any other name needs it only if the
/// lexer would refuse it there (`--`) or take it for a numeral (`0x1`; behind a dot `3` is read as the name that it spells), or, as the first segment, would take it for the keyword `package`: a qualified name's segments are
/// held to nothing else. A segment that holds what no escape may hold (white space, a parenthesis, holes that make no operator's name) has no written form, and is written as it is.
pub fn written(name: &str) -> Cow<'_, str> {
    // (no name begins with `?`: so antt writes a hole, a metavariable `?3`, a level metavariable
    // `?ℓ3`, which stand in printed terms where names do. Lean's printer leaves them alone too)
    if name.starts_with('?') {
        return Cow::Borrowed(name);
    }
    // (A proposition symbol is named after the set of definitions that unfold under it, `lib.M.@{double}`, `lib.M.@{even,odd}`.
    // No text can write one. It is shown as the one definition, or as the set: `Υ lib.M.double`,
    // `Υ lib.M.{even, odd}`. A term that is laid out in the surface syntax does not come here for it: it writes each definition as the place can,
    // `Υ double`, `Υ {even, odd}`.)
    if let Some((home, members)) = crate::elab::symbol_members(name) {
        return Cow::Owned(match members[..] {
            [one] => written_plainly(&format!("{home}{one}")).into_owned(),
            _ => {
                let all: Vec<_> = members.iter().map(|m| written_plainly(m)).collect();
                let home = match home.trim_end_matches('.') {
                    "" => String::new(),
                    module => format!("{}.", written_plainly(module)),
                };
                format!("{home}{}", braces(all.join(", ")))
            }
        });
    }
    written_plainly(name)
}

/// Whether `name` looks like a variable's: `x`, `β₁`, `A'`; not `ℕ` or `S¹`.
pub(crate) fn like_a_variable(name: &str) -> bool {
    name.chars().next().is_some_and(|first| {
        first.is_alphabetic()
            && !name[first.len_utf8()..].contains(char::is_alphabetic)
            && (first.is_lowercase() || name.is_ascii())
    })
}

/// [`written`] for a record's label, where a number may stand bare: `record {0 = a}`, `p.0`.
pub fn label(name: &str) -> Cow<'_, str> {
    match atoms::as_a_place(name) {
        Some(_) => Cow::Borrowed(name),
        None => written(name),
    }
}

/// `record { x = p; y = q }`, of labels and parts that are written already; with `rest`, `record { x = p; .. }`.
pub(crate) fn record_pattern(fields: impl Iterator<Item = (String, String)>, rest: bool) -> String {
    let rest = rest.then(|| " ..".to_string());
    let fields: Vec<String> = (fields.map(|(f, p)| format!(" {f} = {p}")).chain(rest)).collect();
    ["record {", &fields.join(";"), " }"].concat()
}

/// [`label`] behind the dot of a projection, where a reserved word is read as a label too.
pub(crate) fn projected(name: &str) -> Cow<'_, str> {
    match name.chars().all(char::is_alphabetic) {
        true => Cow::Borrowed(name),
        false => label(name),
    }
}

/// The projections `labels` from the printed term `head`, as a print has them. `bare`: a dot behind `head` projects from it. If not, it is put in parentheses, unless it has them.
pub(crate) fn chain(head: &str, bare: bool, labels: &[impl AsRef<str>]) -> String {
    use antt_text::show::Chain;
    let mut text = match bare || begins_with_its_parentheses(head) {
        true => head.to_string(),
        false => format!("({head})"),
    };
    // (the labels with which `head` ends count too)
    let own = text[text.rfind(')').unwrap_or(0)..].split('.').skip(1);
    let mut chain = own.fold(Chain::default(), |chain, label| chain.then(label).0);
    for label in labels.iter().map(AsRef::as_ref) {
        let anew;
        (chain, anew) = chain.then(label);
        if anew {
            text = format!("({text})");
        }
        text.push('.');
        text.push_str(&projected(label));
    }
    text
}

/// Whether `text` is a term in parentheses, or projections from one: `(g x)`, `(g x).f`.
fn begins_with_its_parentheses(text: &str) -> bool {
    let mut depth = 0;
    let closed = text.char_indices().find(|(_, c)| {
        depth += i32::from(*c == '(') - i32::from(*c == ')');
        depth == 0
    });
    matches!(closed, Some((at, ')')) if !text[at..].contains([' ', '"']))
}

/// [`written`] for a name that is no proposition symbol's, hole's or metavariable's.
fn written_plainly(name: &str) -> Cow<'_, str> {
    let qualified = name.contains('.');
    let escaped = |text: &str| format!("{ESCAPE_OPEN}{text}{ESCAPE_CLOSE}");
    let escapable = |text: &str| text.chars().all(crate::token::is_name_char);
    // (the segment as it is written, if not as it stands)
    let otherwise = |(place, seg): (usize, &str)| -> Option<String> {
        if seg == "_" || (place > 0 && atoms::as_a_place(seg).is_some()) {
            return None;
        }
        // (behind the name `b'` and a space or a delimiter it would close a byte literal, `b' '`)
        if seg == "'" {
            return Some(escaped(seg));
        }
        if qualified {
            let surprising = seg.starts_with("--")
                || crate::token::Numeral::read(seg).is_some()
                || (place == 0 && Rw::lookup(seg) == Some(Rw::Package));
            return (surprising && escapable(seg)).then(|| escaped(seg));
        }
        // (`←` is a name, but `(← x)` is a nested action and `a ← e` a statement of a `do` block. Escaped it is the name wherever it stands alone; behind a qualifier, `M.←`, it stays bare.)
        let surprising = crate::token::not_a_name(seg).is_some() || seg == "←";
        (surprising && escapable(seg)).then(|| escaped(seg))
    };
    if !name
        .split('.')
        .enumerate()
        .any(|seg| otherwise(seg).is_some())
    {
        return Cow::Borrowed(name);
    }
    let segments: Vec<Cow<'_, str>> = (name.split('.').enumerate())
        .map(|(place, seg)| otherwise((place, seg)).map_or(Cow::Borrowed(seg), Cow::Owned))
        .collect();
    Cow::Owned(segments.join("."))
}

/// The whole name `path` of an item, [`written`] behind the keyword: `package.lib.M.x`, whose `lib` is read among the libraries alone, so that
/// nothing hides it.
pub(crate) fn written_behind_package(path: &str) -> String {
    format!("{}.{}", Rw::Package.spelling(), written(path))
}

/// The byte at which the word ends that says which definition antt derives for a data type under `name`: `ap` in `ap_c`, `tail` in `tail'_c_0`, `below` in `below'`.
fn its_word_ends(name: &str) -> usize {
    let begins = |word: &&str| {
        (name.strip_prefix(word)).is_some_and(|rest| rest.trim_start_matches('\'').starts_with('_'))
    };
    (["ap", "tail"].into_iter().find(begins))
        .map_or(name.trim_end_matches('\'').len(), |word| word.len())
}

/// How a text names, behind a data type, the definition that antt derives for it as `plain`. A constructor has its name first (`taken`), and the definition's word is primed until no
/// constructor has it: `below'`, `ap'_c`. (The word, and not the end: `ap_c'` is the name for a constructor `c'`.)
pub(crate) fn given_way(plain: &str, taken: impl Fn(&str) -> bool) -> String {
    let (mut name, at) = (plain.to_string(), its_word_ends(plain));
    while taken(&name) {
        name.insert(at, '\'');
    }
    name
}

/// `name` without the primes that [`given_way`] puts behind its word.
pub(crate) fn before_it_gave_way(name: &str) -> String {
    let (word, rest) = name.split_at(its_word_ends(name));
    format!("{word}{}", rest.trim_start_matches('\''))
}

/// The operator's name or section that `name` would be with a hole for each `_`, if it looks as if it was meant so: `◌+◌` of `_+_`, but nothing of `max_len` or `_x`.
pub(crate) fn with_holes(name: &str) -> Option<String> {
    let meant = name.replace('_', &atoms::HOLE.to_string());
    let ends = [name.starts_with('_'), name.ends_with('_')];
    let signs = !name.contains(char::is_alphanumeric);
    let looks_so = signs || (ends.contains(&true) && atoms::holes(&meant) > 1);
    (looks_so && meant != name && crate::fixity::is_operator_name(&meant)).then_some(meant)
}

/// Why `name` cannot be a level parameter's, if it cannot: `+`, `⊔` and `≥` are the signs of level
/// expressions, where a parameter so named could not be told from them, written or printed.
pub(crate) fn no_level_name(name: &str) -> Option<crate::message::Message> {
    // (out of line, so that the callers' frames hold no finding)
    #[cold]
    #[inline(never)]
    fn told(name: &str) -> crate::message::Message {
        crate::message::Message::of(
            crate::matter::scope::Finding::SignOfLevelsAsALevelParameter { name: quoted(name) },
        )
    }
    matches!(name, "+" | "⊔" | "≥").then(|| told(name))
}

/// [`written`] of a name held any way a string is held: how a message states a name in its prose,
/// `` format!("`{}` is not in scope", shown(&name)) ``.
pub fn shown<S: AsRef<str> + ?Sized>(name: &S) -> Cow<'_, str> {
    written(name.as_ref())
}

/// `{inside}`, for text that is read back. `{-` opens a comment and `{!` a probe, and `-}` and `!}` close them, so a space separates a brace from a
/// `-` or `!` that would touch it. A slot `▢` or an ellipsis `…` right after the opening brace gets a space on both sides, because the reader may write
/// such a name there: `K { ▢ }`. At the end of a group it gets none, `f {x = ▢}`: there a name is misread only inside a comment or a probe.
pub(crate) fn braces(inside: impl std::fmt::Display) -> String {
    let inside = inside.to_string();
    let (open, close) = brace_pair(&inside);
    format!("{open}{inside}{close}")
}

/// The two braces of [`braces`] around `inside`, for a message that is built of parts.
pub(crate) fn brace_pair(inside: &str) -> (&'static str, &'static str) {
    use antt_text::show::{close_brace_needs_a_space_after, open_brace_needs_a_space_before};
    let to_be_written = inside.starts_with(['▢', '…']);
    let open = if to_be_written || inside.starts_with(open_brace_needs_a_space_before) {
        "{ "
    } else {
        "{"
    };
    let close = if to_be_written || inside.ends_with(close_brace_needs_a_space_after) {
        " }"
    } else {
        "}"
    };
    (open, close)
}

/// [`braces`] around `name` as a message states it ([`shown`]): how a message mentions an implicit binder or field, `{A}`, `{ -A}`.
/// A reader may copy a mention into a file too. (Public for a tactic that is written outside this crate.)
pub fn braced<S: AsRef<str> + ?Sized>(name: &S) -> String {
    braces(shown(name))
}

/// `⦃inside⦄` for an instance argument, else [`braces`].
pub(crate) fn brackets(instance: bool, inside: impl std::fmt::Display) -> String {
    let inside = inside.to_string();
    let (open, close) = bracket_pair(instance, &inside);
    format!("{open}{inside}{close}")
}

/// The two brackets of [`brackets`], as [`brace_pair`] gives braces.
pub(crate) fn bracket_pair(instance: bool, inside: &str) -> (&'static str, &'static str) {
    match instance {
        true => ("⦃", "⦄"),
        false => brace_pair(inside),
    }
}

impl From<&crate::ast::ImplicitBinder> for antt_text::show::ImplicitName {
    fn from(binder: &crate::ast::ImplicitBinder) -> Self {
        antt_text::show::ImplicitName {
            name: binder.name.as_str().into(),
            instance: binder.instance,
        }
    }
}

impl crate::ast::ImplicitBinder {
    /// [`braced`], in the binder's own brackets: `{A}`, `⦃o⦄`.
    pub fn shown(&self) -> String {
        brackets(self.instance, shown(&self.name))
    }

    /// The argument given as `value`: `{A = value}`, `⦃o = value⦄`.
    pub fn given(&self, value: impl std::fmt::Display) -> String {
        brackets(
            self.instance,
            format_args!("{} = {value}", shown(&self.name)),
        )
    }
}

/// `name`, as [`written`] gives it, for the list of a `from` or `open` line: a bare `*` is a glob there, and so it is behind a dot.
pub(crate) fn in_a_list(name: &str) -> Cow<'_, str> {
    match name.strip_suffix('*') {
        Some(path) if path.is_empty() || path.ends_with('.') => {
            format!("{path}{ESCAPE_OPEN}*{ESCAPE_CLOSE}").into()
        }
        _ => name.into(),
    }
}

/// `a.b t` of `(a.b t)`, a module with its arguments ([`crate::message::Import::path_is_text`]); any other path as it is.
pub(crate) fn without_parentheses(path: &str) -> &str {
    let inside = || path.strip_prefix('(')?.strip_suffix(')');
    inside().map_or(path, str::trim)
}

/// `import` as antt writes it, with no newline: `from module use name`, `from module use name as new`, `use module`, `use module as X`, with its marks before it, `unfoldable pub use …`; each name
/// spelled by [`written`].
pub(crate) fn use_line(import: &crate::message::Import) -> String {
    let module = match (import.path_is_text, import.behind_package) {
        (true, _) => Cow::Borrowed(without_parentheses(&import.path)),
        (false, true) => written_behind_package(&import.path).into(),
        (false, false) => written(&import.path),
    };
    let name = |it: &String| in_a_list(&written(it)).into_owned();
    let names = Vec::from_iter(import.names.iter().map(name));
    let names = match &import.name_as {
        Some(new) => format!("{} as {}", names.join(", "), written(new)),
        None => names.join(", "),
    };
    let marks = match (import.unfoldable, import.public) {
        (true, true) => "unfoldable pub ",
        (true, false) => "unfoldable ",
        (false, true) => "pub ",
        (false, false) => "",
    };
    let line = match names {
        names if names.is_empty() => format!("{marks}use {module}"),
        names => format!("{marks}from {module} use {names}"),
    };
    match (&import.renamed, &import.module_as) {
        // (a stand-in, and no name: `X`, `…`)
        (Some(name), _) => format!("{line} as {name}"),
        // (The last name of the path is the name that a line with no `as` gives. The two are held to each other without the marks of an escape, which a path that is text has.)
        (None, Some(name))
            if (import.path.rsplit('.').next())
                .is_some_and(|last| atoms::canonical(last) == atoms::canonical(name)) =>
        {
            line
        }
        (None, Some(name)) => format!("{line} as {}", written(name)),
        (None, None) => line,
    }
}

/// A name of the surface language: a sequence of atoms and holes. It is what a host hands antt wherever antt takes a
/// name. A host makes one from what it knows: [`Name::atom`] from the characters of a name of its own, [`Name::of`] from an operator's pieces,
/// [`Name::read`] from a stretch of text that is written in antt's own notation. A host itself never writes or reads a `«` or a `»`.
///
/// ```
/// use antt_elab::names::{Name, Piece};
/// let max_len = Name::atom("max_len").unwrap();
/// assert_eq!(max_len.characters(), Some("max_len"));
/// assert_eq!(max_len.to_string(), "max_len");
/// assert_eq!(Name::atom("in").unwrap().to_string(), "«in»");
/// let plus = Name::of([Piece::Hole, Piece::Atom("+"), Piece::Hole]).unwrap();
/// assert_eq!(plus, Name::read("◌+◌").unwrap());
/// assert_eq!(max_len, Name::read("max_len").unwrap());
/// ```
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Name {
    /// its canonical spelling ([`antt_text::atoms`])
    canonical: Box<str>,
}

/// One piece of a [`Name`].
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Piece<'n> {
    /// an argument's place
    Hole,
    /// an atom, by its characters: `max_len`, with no mark around it
    Atom(&'n str),
}

/// Why a [`Name`] was not made. Its `Display` says it in words. (`why` is boxed so that a `Result` which holds this stays small: the makers' callers stand on a text's nest.)
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct NotAName {
    pub why: Box<WhyNoName>,
}

impl std::fmt::Display for NotAName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&said(&self.why))
    }
}

/// The message of the error that is made of such a refusal: its matter is [`crate::matter::scope::Finding::NameRefused`].
impl From<Box<WhyNoName>> for crate::message::Message {
    fn from(why: Box<WhyNoName>) -> crate::message::Message {
        crate::message::Message::of(crate::matter::scope::Finding::NameRefused { why })
    }
}

/// The refusal `why` as a message that another refusal holds.
pub(crate) fn held(why: Box<WhyNoName>) -> crate::matter::HeldMessage {
    let message = crate::message::Message::from(why);
    let kind = message.matter().expect("it is made of one").kind();
    crate::matter::HeldMessage::of(kind, message)
}

/// What `why` says.
fn said(why: &WhyNoName) -> String {
    crate::message::Message::from(Box::new(why.clone())).to_string()
}

/// A string that was handed over, or a piece of the text, as a sentence quotes it.
fn quoted(text: &str) -> crate::matter::Quoted {
    crate::parse::quoted(text)
}

impl std::error::Error for NotAName {}

impl NotAName {
    /// The same refusal for a door that reports a place.
    pub fn at(self, at: Span) -> NameRefused {
        NameRefused { at, why: self.why }
    }
}

impl Name {
    /// The name that is the one atom of these characters, whatever they spell: `max_len`, `in`, `--x`.
    /// Refused: what no escape can hold (nothing at all, white space, one of `( ) { } ⦃ ⦄ . ; , @ "`, `«`, `»` or `◌`), a lone `_`, what
    /// begins with `?`, and `deriving`.
    pub fn atom(characters: &str) -> Result<Name, NotAName> {
        let nowhere = Span::new(0, 0);
        if characters.contains([ESCAPE_OPEN, ESCAPE_CLOSE, atoms::HOLE]) {
            let why = Box::new(WhyNoName::HoldsAMarkOfTheEscape {
                characters: quoted(characters),
            });
            return Err(NotAName { why });
        }
        spells_a_name(characters, nowhere).map_err(|refused| NotAName { why: refused.why })?;
        Ok(Name {
            canonical: characters.into(),
        })
    }

    /// The name that is made of these pieces: an operator's. Holes and atoms alternate, with at least one of each. Each atom is held to what
    /// [`Name::atom`] asks, and none is a reserved word: `if`, hole, `then`, hole is a name, and hole, `in`, hole is not.
    pub fn of<'p>(pieces: impl IntoIterator<Item = Piece<'p>>) -> Result<Name, NotAName> {
        let mut canonical = String::new();
        for piece in pieces {
            match piece {
                Piece::Hole => canonical.push(antt_text::atoms::HOLE),
                Piece::Atom(characters) => canonical.push_str(&Name::atom(characters)?.canonical),
            }
        }
        if !atoms::alternates(&canonical) {
            let why = Box::new(WhyNoName::PiecesDoNotAlternate {
                spelled: quoted(&canonical),
            });
            return Err(NotAName { why });
        }
        if let Some((_, atom, _)) = crate::token::part_not_a_name(&canonical) {
            let why = Box::new(WhyNoName::AtomOfAnOperatorIsNoName {
                atom: quoted(atom),
                operator: quoted(&canonical),
                read_alone_as: crate::token::read_alone(atom).expect("it is no name"),
            });
            return Err(NotAName { why });
        }
        Ok(Name {
            canonical: canonical.into(),
        })
    }

    /// The name that `text` spells in antt's own notation, as a file writes it and as antt prints it: `◌+◌` is the operator, `max_len` and `«in»` are
    /// atoms. Refused: what antt's lexer does not read as exactly one undotted name.
    pub fn read(text: &str) -> Result<Name, NotAName> {
        match is_one_name(text) {
            // (the lexer takes any word that holds an escape for a name: `?◌«x»`. What it spells is held to what every name is held to)
            true => Name::of_canonical(&crate::token::name_spelled(text)),
            false => {
                // (what is no name either way has its own words; a reserved word is a name only as an atom)
                let why = match spells_a_name(text, Span::new(0, 0)) {
                    Err(refused) => refused.why,
                    Ok(()) => Box::new(WhyNoName::WrittenOtherwiseInAText {
                        text: quoted(text),
                        written: quoted(&written(text)),
                    }),
                };
                Err(NotAName { why })
            }
        }
    }

    /// The name of this canonical spelling: what antt's doors out give for a name ([`crate::token::Tokens::text`], [`NameTable::text`], a report's name, a
    /// row's spelling). It differs from what antt's text writes in this: every atom stands bare in it, also one that a text must
    /// escape, `in` or `--x`. Refused: what is no name's canonical spelling, such as `f.g`, `_` or `copy◌in`.
    pub fn of_canonical(spelling: &str) -> Result<Name, NotAName> {
        // (the caller did not choose this string, so the message does not ask for another name)
        if atoms::has_a_hole(spelling)
            && let Some((_, atom, _)) = crate::token::part_not_a_name(spelling)
        {
            let why = Box::new(WhyNoName::CanonicalSpellingWouldHoldNoName {
                spelling: quoted(spelling),
                atom: quoted(atom),
                read_alone_as: crate::token::read_alone(atom).expect("it is no name"),
            });
            return Err(NotAName { why });
        }
        let pieces = atoms::pieces(spelling).map(|piece| match piece {
            atoms::Piece::Hole => Piece::Hole,
            atoms::Piece::Atom(atom) => Piece::Atom(atom),
        });
        let name = match atoms::has_a_hole(spelling) {
            true => Name::of(pieces),
            false => Name::atom(spelling),
        };
        name.map_err(|e| NotAName {
            why: Box::new(WhyNoName::NoCanonicalSpelling {
                spelling: quoted(spelling),
                why: held(e.why),
            }),
        })
    }

    /// [`Name::read`], for a word of antt's own notation that BINDS or declares the name. A word with a hole that is no operator's name, `count◌0`, is refused in the words that a file gets.
    pub fn read_to_bind(text: &str) -> Result<Name, NotAName> {
        let as_written = atoms::canonical(text);
        if atoms::has_a_hole(&as_written) && as_written.chars().all(crate::token::is_name_char) {
            if let Some((_, part, _)) = crate::token::part_not_a_name(&as_written) {
                let why = Box::new(WhyNoName::PartIsNoName {
                    name: quoted(&as_written),
                    part: quoted(part),
                    read_alone_as: crate::token::read_alone(part).expect("it is no name"),
                });
                return Err(NotAName { why });
            }
            if !crate::fixity::is_operator_name(&as_written) {
                let why = Box::new(WhyNoName::HolesAndPartsDoNotAlternate {
                    name: quoted(&as_written),
                });
                return Err(NotAName { why });
            }
        }
        Name::read(text)
    }

    /// Its pieces, in order, each atom by its characters.
    pub fn pieces(&self) -> impl Iterator<Item = Piece<'_>> + Clone {
        atoms::pieces(&self.canonical).map(|piece| match piece {
            atoms::Piece::Hole => Piece::Hole,
            atoms::Piece::Atom(atom) => Piece::Atom(atom),
        })
    }

    /// The characters of a name that is one atom. `None`: it has a hole.
    pub fn characters(&self) -> Option<&str> {
        (!atoms::has_a_hole(&self.canonical)).then_some(&*self.canonical)
    }

    /// As antt's own text writes it, so that it reads back as this name: `max_len`, `«in»`, `◌+◌`, `x`. [`std::fmt::Display`] gives the same.
    pub fn written(&self) -> Cow<'_, str> {
        written(&self.canonical)
    }

    /// Its canonical spelling: what antt keeps a name as, and what its doors out give ([`crate::token::Tokens::text`], a report's name).
    pub fn canonical(&self) -> &str {
        &self.canonical
    }
}

impl std::fmt::Display for Name {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.written())
    }
}

/// The name that `text` spells, `text` being a name as antt's own text writes it or as antt prints
/// it ([`written`]'s inverse; [`crate::token::name_spelled`]).
pub fn spelled(text: &str) -> Cow<'_, str> {
    crate::token::name_spelled(text)
}

/// A name minted at one place of a [`NameTable`]'s source text. Mint one per binder's name,
/// declared name, field or use. Minting twice at one place gives two different `NameRef`s, and each
/// declaration needs one of its own. (The pun `{n}`, a field's name that is also the variable it
/// binds, is one `NameRef`.) In the scoped tree a binder whose name is written is known by the place
/// of its name, `ast::BinderId`, not by its `NameRef`: two such binders at one place cannot be told
/// apart, so neither may stand in the other's scope.
#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
pub struct NameRef<'t> {
    tok: TokIx,
    /// a written `_`: a binder that takes a slot and has no usable name
    underscore: bool,
    table: Mark<'t>,
}

impl<'t> NameRef<'t> {
    /// The token it is in the table's token stream: what the scoped tree stores.
    pub fn tok(self) -> TokIx {
        self.tok
    }

    /// Whether this is a written `_`. No front end holds such an occurrence ([`crate::build::Blank::at`] gives it the binder).
    pub fn is_underscore(self) -> bool {
        self.underscore
    }

    /// The `NameRef` of a token of a file's own token stream that names something (a name, a
    /// `?name` hole, a `.f` projection: only the token's number is kept): antt's own scope checker
    /// has the file's tokens and no [`NameTable`] (whose `from_toks` copies every token). The caller
    /// must not pass a written `_` ([`NameRef::of_underscore_tok`]).
    pub(crate) fn of_name_tok(tok: TokIx) -> NameRef<'t> {
        NameRef {
            tok,
            underscore: false,
            table: PhantomData,
        }
    }

    /// (tests) The same number as a name of any table. The toy plug-in of the crate's tests keeps names
    /// from one call of `Plugin::build` to another, and each call has a `'t` of its own.
    #[cfg(test)]
    pub(crate) fn of_any_table<'u>(self) -> NameRef<'u> {
        NameRef {
            tok: self.tok,
            underscore: self.underscore,
            table: PhantomData,
        }
    }

    /// The `NameRef` of a written `_` token of a file's own token stream.
    pub(crate) fn of_underscore_tok(tok: TokIx) -> NameRef<'t> {
        NameRef {
            tok,
            underscore: true,
            table: PhantomData,
        }
    }
}

/// A name that a front end generated to DECLARE something by ([`NameTable::generated`]): a function
/// or a `where`-function. It is no [`NameRef`], so it cannot stand where a name is found by its
/// spelling. One declaration needs one of its own, as with a [`NameRef`].
#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
pub struct GeneratedRef<'t> {
    tok: TokIx,
    table: Mark<'t>,
}

impl GeneratedRef<'_> {
    /// The token it is in the table's token stream: what the scoped tree stores.
    pub(crate) fn tok(self) -> TokIx {
        self.tok
    }
}

/// Where a name of a [`NameTable`] comes from.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Origin<'a> {
    /// It stands in the front end's text, at this place.
    Written(Span),
    /// The front end gave it, and it stands in no text. In everything else it is a name like a
    /// written one: text may cite it by its spelling.
    Given {
        /// the name itself
        name: &'a str,
        /// who gave it: a noun phrase of the maker's choosing ("Rattle's plug-in"), for messages
        by: &'a str,
        /// the place that messages about it point at; nothing is read there
        anchor: Span,
    },
    /// The front end made it up, it stands in no text, and no text names it.
    Generated {
        /// what antt shows for it; where two names in scope would read alike, antt tells them
        /// apart as it does for any two binders (`x`, `x'`)
        hint: &'a str,
        /// who made it: a noun phrase of the maker's choosing ("Rattle's plug-in"), for messages
        by: &'a str,
        /// the place in the front end's text that messages about the name point at. Nothing is
        /// read there, and any number of generated names may share one.
        anchor: Span,
    },
}

/// Why [`NameTable::name`] refused a name: where, and why. A spelling antt cannot read as a name
/// may be the user's doing (their language may allow it); a place that is outside the text, or
/// that holds other text, is a bug in the front end, and the words say so.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct NameRefused {
    pub at: Span,
    pub why: Box<WhyNoName>,
}

impl std::fmt::Display for NameRefused {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&said(&self.why))
    }
}

impl std::error::Error for NameRefused {}

/// A front end's source text and the name occurrences minted over it so far.
///
/// A name is a number in its table, and `'t` in a name's type says which table ([`Brand`]). The table has
/// no `Clone`: a copy would have the same `'t`, and the two would grow apart and give one number to two
/// names.
/// ```compile_fail,E0277
/// fn has<T: Clone>() {}
/// has::<antt_elab::names::NameTable<'static, 'static>>();
/// ```
pub struct NameTable<'src, 't> {
    src: &'src str,
    /// of the [`Brand`] that it was made from: no other table has its `'t`
    table: Mark<'t>,
    toks: GivenBack,
    lines: crate::span::LineMap,
    /// where a name that has a hole was minted as the text that stands there ([`NameTable::spelling`])
    as_they_stand: crate::hash::Set<u32>,
}

/// Where a table's tokens go when it is dropped.
pub(crate) type Back = std::sync::Arc<std::sync::Mutex<Tokens>>;

struct GivenBack(Tokens, Option<Back>);

impl std::ops::Deref for GivenBack {
    type Target = Tokens;
    fn deref(&self) -> &Tokens {
        &self.0
    }
}

impl std::ops::DerefMut for GivenBack {
    fn deref_mut(&mut self) -> &mut Tokens {
        &mut self.0
    }
}

impl Drop for GivenBack {
    fn drop(&mut self) {
        if let Some(Ok(mut back)) = self.1.as_ref().map(|back| back.lock()) {
            *back = std::mem::take(&mut self.0);
        }
    }
}

impl<'src, 't> NameTable<'src, 't> {
    pub(crate) fn gives_back(&self) -> bool {
        self.toks.1.is_some()
    }

    pub(crate) fn gives_back_to(&mut self, back: &Back) {
        self.toks.1 = Some(back.clone());
    }

    /// An empty table over `source`: every span handed to this table and to the builder is a byte range of that text, or a ticket of this
    /// table ([`NameTable::place`]).
    ///
    /// # Panics
    /// If `source` is 2 GiB or larger: spans cannot say its places.
    pub fn new(source: &'src str, brand: Brand<'t>) -> NameTable<'src, 't> {
        assert!(
            Span::reaches(source.len()),
            "a name table over a text of 2 GiB or more"
        );
        NameTable {
            src: source,
            table: brand.0,
            toks: GivenBack(
                Tokens {
                    minted: true,
                    ..Tokens::default()
                },
                None,
            ),
            lines: crate::span::LineMap::new(source),
            as_they_stand: Default::default(),
        }
    }

    /// (tests) An empty table over `source` that shares its `'t` with every other table made so: for the
    /// crate's tests of what is checked as the program runs, which hand one table's names to another.
    #[cfg(test)]
    pub(crate) fn unbranded(source: &'src str) -> NameTable<'src, 'static> {
        NameTable::new(source, Brand(PhantomData))
    }

    /// The table of a file antt's own lexer read: each of its tokens is a [`NameRef`] already
    /// ([`NameTable::of_token`]). For the crate's own use (its tests drive the entry with antt's
    /// scope checker this way): a front end mints its names through [`NameTable::name`], the one
    /// place a spelling is checked.
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "only the tests drive the entry with antt's own scope checker"
        )
    )]
    pub(crate) fn from_toks(toks: Toks<'src>) -> NameTable<'src, 't> {
        NameTable {
            src: toks.src(),
            table: PhantomData,
            toks: GivenBack(toks.tokens().clone(), None),
            lines: crate::span::LineMap::new(toks.src()),
            as_they_stand: Default::default(),
        }
    }

    /// One occurrence of `name` at `at`. (A written `_` is no name: it is a binder alone, [`crate::build::Blank::at`].) Refused unless `at` is a range of the
    /// source on character boundaries that holds the name's characters: for the atom `in` the text `in`, as the host's language
    /// writes it, or `«in»`, as antt's does. Refused too if another name was minted at that place before: one place has one name.
    pub fn name(&mut self, name: &Name, at: Span) -> Result<NameRef<'t>, NameRefused> {
        stands_at(self.src, name, at)?;
        self.spelling(at, name)?;
        Ok(NameRef::of_name_tok(self.push(TokKind::Name, at)))
    }

    /// The token at `at` spells `name`: noted if that is not the text that stands there ([`Tokens::spelled_otherwise`]). What a token spells is
    /// found by where it starts, so one place has one name: a second mint there that spells another is refused.
    fn spelling(&mut self, at: Span, name: &Name) -> Result<(), NameRefused> {
        // (a text with no hole and no escape is one atom, and is its canonical spelling)
        if !at.text(self.src).contains([ESCAPE_OPEN, atoms::HOLE]) {
            return Ok(());
        }
        let name = match name.canonical() == at.text(self.src) {
            true => Cow::Borrowed(name.canonical()),
            false => Cow::Owned(name.canonical().to_string()),
        };
        let table = &mut self.toks.spelled_otherwise;
        let found = table.binary_search_by_key(&at.start, |entry| entry.0);
        let before = match found {
            Ok(k) => Some(&*table[k].1),
            Err(_) if self.as_they_stand.contains(&at.start) => Some(at.text(self.src)),
            Err(_) => None,
        };
        if let Some(before) = before.filter(|before| **before != *name) {
            let why = Box::new(WhyNoName::MadeOtherwiseBefore {
                before: quoted(before),
                now: quoted(&name),
            });
            return Err(NameRefused { at, why });
        }
        match (found, name) {
            (Err(place), Cow::Owned(name)) => table.insert(place, (at.start, name.into(), true)),
            (_, Cow::Borrowed(_)) => drop(self.as_they_stand.insert(at.start)),
            (Ok(_), Cow::Owned(_)) => {}
        }
        Ok(())
    }

    /// One occurrence of the name `name` that stands nowhere in the text ([`Origin::Given`]): what
    /// a generated module exports, the label of a generated projection or named argument, an
    /// implicit binder of a generated signature. Refused unless `anchor` is a range of the source on character boundaries or a ticket of this table.
    /// `by` names who gave it, as for a generated name.
    ///
    /// It is a [`NameRef`], and goes wherever a written occurrence goes. What it declares is
    /// entered and exported under `name`, so a written declaration of the same spelling in the module is a
    /// duplicate. As a binder it is known by its number in this table, not by its anchor, so two
    /// at one anchor may stand in each other's scope; a goal lists it as in scope.
    pub fn given(
        &mut self,
        name: &Name,
        by: &str,
        anchor: Span,
    ) -> Result<NameRef<'t>, NameRefused> {
        self.may_generate(name.canonical(), anchor)?;
        let tok = self.push_generated(name, name.canonical(), by, anchor, true);
        Ok(NameRef::of_name_tok(tok))
    }

    /// One occurrence of the numbered LABEL `k`, as `0` in `record { 0 = a }`, that stands nowhere in the text. `by` and `anchor` are as for [`NameTable::given`].
    ///
    /// This goes where a record's label goes and nowhere else: a field of a declared record or of a record type with no name (through [`crate::build::Var::of`]:
    /// the later fields' types may mention that binder, as a text does by `«0»`), a field of a record's value, a part of a record's pattern. (`e.k` is [`crate::build::Group::proj_n`].)
    pub fn numbered(&mut self, k: u32, by: &str, anchor: Span) -> Result<NameRef<'t>, NameRefused> {
        let text = k.to_string();
        self.may_generate(&text, anchor)?;
        let tok = self.push(TokKind::Numeral(k), anchor);
        self.toks.generated.push(GeneratedTok {
            tok,
            given: true,
            hint_len: text.len() as u32,
            text: text.into(),
            by: by.into(),
        });
        Ok(NameRef::of_name_tok(tok))
    }

    /// A new generated name to DECLARE a function or a `where`-function by ([`Origin::Generated`]).
    /// Refused unless `anchor` is a range of the source on character boundaries or a ticket of this table.
    ///
    /// antt enters the declaration as `hint.@generated`: that is its name in reports, and in module `M`
    /// its kernel name is `M.hint.@generated`. No text can declare or cite that
    /// ([`GeneratedTok::text`]), a written `hint` stands beside it, and the module does not export
    /// it: a later group mentions it by the id that
    /// [`crate::session::entry::Submitted::generated`] gives. The module and the hint are all that
    /// identifies a function so declared, from run to run too. So two functions of one hint in one
    /// module are a duplicate definition, as two of one written name are: a front end that
    /// generates several numbers its hints, counting anew each time that it makes the module
    /// ([`crate::plugin::Plugin::fill`] may be called again). (A `where`-function is named under its function, as a
    /// written one is: `f.@where.hint.@generated`, with `.@again-2` behind it under a second clause.)
    ///
    /// A report is tied to its kernel item by its name and its place
    /// ([`crate::session::entry::Entry::kernel_views`]). So declarations of different hints may share
    /// an anchor, and two of one hint, in two modules of one entry, are to have an anchor each.
    pub fn generated(
        &mut self,
        hint: &Name,
        by: &str,
        anchor: Span,
    ) -> Result<GeneratedRef<'t>, NameRefused> {
        self.may_generate(hint.canonical(), anchor)?;
        let text = antt_text::names::Made::Generated.below(hint.canonical());
        let tok = self.push_generated(hint, &text, by, anchor, false);
        Ok(GeneratedRef {
            tok,
            table: PhantomData,
        })
    }

    /// A new generated name for a BINDER ([`crate::build::Var::generated`], which is how a front
    /// end reaches this).
    pub(crate) fn generated_binder(
        &mut self,
        hint: &Name,
        by: &str,
        anchor: Span,
    ) -> Result<TokIx, NameRefused> {
        self.may_generate(hint.canonical(), anchor)?;
        Ok(self.push_generated(hint, hint.canonical(), by, anchor, false))
    }

    /// [`may_generate`], but that the anchor may also be a ticket of this table.
    fn may_generate(&self, hint: &str, anchor: Span) -> Result<(), NameRefused> {
        match anchor.placed() {
            // (that the hint is a name, its type says)
            Placed::Ticket(_) if self.toks().is_a_place(anchor) => Ok(()),
            _ => may_generate(self.src, hint, anchor),
        }
    }

    /// A place for what stands in no text: a ticket, which goes wherever a place in the source text goes that nothing is read at: a node's
    /// `at`, the anchor of a given or a generated name, the place of a refusal. `handle` is the host's own name for what it builds there.
    /// antt keeps it, and hands it back with whatever it reports at the ticket ([`crate::session::ModuleReport::placed`]).
    ///
    /// Each call gives a new ticket. One ticket may serve many nodes. Two things that a person is to tell apart in a report get one each.
    /// (Four questions antt still answers by whether one place lies in, or before, another: a known fault.) antt's own texts, built again at tickets, check as they do as texts, with a
    /// ticket for each place of the text and with one for each group: the tests `tickets::the_accepted_texts_check_alike_…` hold that, and
    /// say what they leave in the text.
    ///
    /// A ticket lies in itself alone, and before or after nothing in the text.
    ///
    /// # Panics
    /// If the table has given out 2³¹ tickets.
    pub fn place(&mut self, handle: Handle) -> Span {
        let ticket = Span::ticket(self.toks.handles.len()).expect("a table has tickets enough");
        self.toks.handles.push(handle);
        ticket
    }

    fn push_generated(
        &mut self,
        hint: &Name,
        text: &str,
        by: &str,
        anchor: Span,
        given: bool,
    ) -> TokIx {
        let tok = self.push(TokKind::Name, anchor);
        let hint = hint.canonical();
        // (one maker as a rule makes many names)
        let by = match self.toks.generated.last() {
            Some(last) if &*last.by == by => std::sync::Arc::clone(&last.by),
            _ => by.into(),
        };
        self.toks.generated.push(GeneratedTok {
            tok,
            given,
            text: text.into(),
            hint_len: hint.len() as u32,
            by,
        });
        tok
    }

    /// What `n` was generated with: an [`Origin::Generated`].
    pub fn origin(&self, n: GeneratedRef<'t>) -> Origin<'_> {
        self.toks().origin(n.tok)
    }

    /// A written `_` at `at`: a binder that takes a slot and has no usable name. The source must
    /// have a `_` there (text is sliced from it, and the elaborator knows such a binder by that
    /// text). A front end comes by one as a [`crate::build::Blank`] alone, which only binders take: so none declares an item by it, which no text can do
    /// either.
    pub(crate) fn underscore(&mut self, at: Span) -> Result<NameRef<'t>, NameRefused> {
        in_source(self.src, "_", at)?;
        Ok(NameRef::of_underscore_tok(
            self.push(TokKind::Rw(Rw::Underscore), at),
        ))
    }

    /// The occurrence a token of this table is. The caller must not pass a generated name's
    /// ([`NameTable::generated_ref`] tells).
    ///
    /// # Panics
    /// If `tok` is not a token of this table, or is a generated name's.
    pub(crate) fn of_token(&self, tok: TokIx) -> NameRef<'t> {
        assert!(
            self.generated_ref(tok).is_none(),
            "asked for the occurrence of a generated name, which stands in no text"
        );
        match self.toks.kind(tok) == TokKind::Rw(Rw::Underscore) {
            true => NameRef::of_underscore_tok(tok),
            false => NameRef::of_name_tok(tok),
        }
    }

    /// The generated name a token of this table is, if it is one.
    pub(crate) fn generated_ref(&self, tok: TokIx) -> Option<GeneratedRef<'t>> {
        (self.toks.generated(tok).filter(|(_, g)| !g.given)).map(|_| GeneratedRef {
            tok,
            table: PhantomData,
        })
    }

    /// What `n` spells.
    pub fn text(&self, n: NameRef<'t>) -> &str {
        // (what it spells. A minted token's text is the name itself; one that antt read for
        // `crate::session::entry::Entry::term` may be written with an escape)
        self.toks.text(self.src, n.tok)
    }

    /// Where `n` stands; for a given name, its anchor.
    pub fn span(&self, n: NameRef<'t>) -> Span {
        self.toks.span(n.tok)
    }

    /// The source text the table is over.
    pub fn source(&self) -> &'src str {
        self.src
    }

    /// Whether `at` is a range of the source on character boundaries: what text may be sliced at.
    pub fn holds(&self, at: Span) -> bool {
        self.toks().holds(at)
    }

    /// Whether `at` is such a range or a ticket of this table ([`NameTable::place`]): what the session asks of every span of a submitted
    /// group.
    pub fn is_a_place(&self, at: Span) -> bool {
        self.toks().is_a_place(at)
    }

    /// The table's own tokens and its line map, for [`crate::session::entry::Entry::term`], which has antt's lexer add the
    /// tokens of a stretch of the text.
    pub(crate) fn tokens_and_lines(&mut self) -> (&mut Tokens, &crate::span::LineMap) {
        (&mut self.toks, &self.lines)
    }

    pub(crate) fn tokens_mut(&mut self) -> &mut Tokens {
        &mut self.toks
    }

    /// What the session and the elaborator read names through.
    pub fn toks(&self) -> Toks<'_> {
        Toks::new(self.src, &self.toks)
    }

    fn push(&mut self, kind: TokKind, at: Span) -> TokIx {
        // (line and column as the lexer counts them: 0-based, columns in code points; a ticket stands on no line)
        let (line, col) = match at.placed() {
            Placed::Ticket(_) => (1, 1),
            Placed::Written | Placed::Nowhere => self.lines.line_col(self.src, at.start),
        };
        let ix = TokIx(self.toks.toks.len() as u32);
        assert!(!ix.is_inserted(), "a number below the mark");
        self.toks.toks.push(Token {
            kind,
            span: at,
            line: line as u32 - 1,
            col: col as u32 - 1,
            leading: (0, 0),
            trailing: (0, 0),
        });
        ix
    }
}

// What is asked before a name is made, of a text alone: antt's own scope checker, which makes names
// for a plug-in (`crate::plugin::Scope`), has the file's text and tokens and no table.

/// What [`NameTable::name`] asks before it mints `name` at `at` of `src`: that the place holds the name's characters, with or without marks.
pub(crate) fn stands_at(src: &str, name: &Name, at: Span) -> Result<(), NameRefused> {
    in_source(src, name.canonical(), at)
}

/// Whether `text` is what antt's lexer reads as one name, bare or escaped; `at` is the place
/// that a refusal gives.
pub(crate) fn spells_a_name(text: &str, at: Span) -> Result<(), NameRefused> {
    let refuse = |why: WhyNoName| {
        Err(NameRefused {
            at,
            why: Box::new(why),
        })
    };
    if text.is_empty() {
        return refuse(WhyNoName::Empty);
    }
    if text == "_" {
        return refuse(WhyNoName::Underscore);
    }
    // (an escape takes every plain word but `deriving`, so the lexer need not be asked)
    if crate::token::is_a_plain_word(text) && text != "deriving" {
        return Ok(());
    }
    // (what antt's text writes escaped is a name too: `«in»`, `«--x»`)
    if !text.contains([ESCAPE_OPEN, ESCAPE_CLOSE])
        && is_one_name(&format!("{ESCAPE_OPEN}{text}{ESCAPE_CLOSE}"))
    {
        return Ok(());
    }
    // (no name, then: what follows finds the words for why)
    match lex(text) {
        Ok(ts) => match ts.toks.as_slice() {
            [one, eof] if one.kind == TokKind::Name && eof.kind == TokKind::Eof => {
                if one.span != Span::new(0, text.len()) {
                    return refuse(WhyNoName::SpaceOrACommentAround { text: quoted(text) });
                }
                if ts.is_escaped(TokIx(0)) {
                    return refuse(WhyNoName::HandedOverEscaped { text: quoted(text) });
                }
            }
            [eof] if eof.kind == TokKind::Eof => {
                return refuse(WhyNoName::NothingButSpaceOrAComment { text: quoted(text) });
            }
            [one, eof] if eof.kind == TokKind::Eof => {
                return match one.kind {
                    // (`deriving`, a reserved word that no escape makes a name of)
                    TokKind::Rw(rw) => refuse(WhyNoName::ReservedWord {
                        text: quoted(text),
                        word: rw,
                    }),
                    k => refuse(WhyNoName::ReadAs {
                        text: quoted(text),
                        token: crate::parse::token_of(k, one.span.text(text)),
                    }),
                };
            }
            _ => {
                return refuse(WhyNoName::MoreThanOneWord { text: quoted(text) });
            }
        },
        Err(e) => {
            let kind = crate::elab::error::ElabError::from(e.clone()).kind;
            // (A place that the message names is a place of `text`, and a report would look it up in the module's text: such a message is held in words alone.)
            let names_a_place = (e.message.found().iter())
                .any(|part| matches!(part, crate::message::Part::Place(_)));
            let message = match names_a_place {
                true => e.message.finding().into(),
                false => e.message,
            };
            let refused = crate::matter::HeldMessage::of(kind, message);
            return refuse(WhyNoName::NotLexed {
                text: quoted(text),
                refused,
            });
        }
    }
    Ok(())
}

/// What is asked before a name that stands in no text is made over `src`, given or generated: that `anchor` is a place.
pub(crate) fn may_generate(src: &str, hint: &str, anchor: Span) -> Result<(), NameRefused> {
    if !anchor.holds_in(src) {
        let in_the_text = anchor.start <= anchor.end && anchor.end as usize <= src.len();
        use crate::matter::names::{FaultOfAnAnchor as Fault, GivenAsAnAnchor as Given};
        let fault = match (anchor.placed(), in_the_text) {
            (Placed::Ticket(_), _) => Fault::NoTicketOfTheTable,
            (_, true) => Fault::NotBetweenCharacters,
            (_, false) => Fault::OutsideTheText { bytes: src.len() },
        };
        return Err(NameRefused {
            at: anchor,
            why: Box::new(WhyNoName::AnchorIsNoPlace {
                name: quoted(hint),
                anchor: match anchor.placed() {
                    Placed::Ticket(number) => Given::Ticket { number },
                    Placed::Written | Placed::Nowhere => Given::Bytes {
                        start: anchor.start,
                        end: anchor.end,
                    },
                },
                fault,
            }),
        });
    }
    Ok(())
}

fn in_source(src: &str, text: &str, at: Span) -> Result<(), NameRefused> {
    if !at.holds_in(src) {
        return Err(NameRefused {
            at,
            why: Box::new(WhyNoName::PlaceIsNoPieceOfTheText {
                name: quoted(text),
                start: at.start,
                end: at.end,
            }),
        });
    }
    let there = at.text(src);
    // (a host's language writes `in` for the atom that antt's text writes `«in»`)
    if atoms::canonical(there) != text {
        return Err(NameRefused {
            at,
            why: Box::new(WhyNoName::PlaceHoldsOtherText {
                name: quoted(text),
                there: quoted(there),
            }),
        });
    }
    Ok(())
}
