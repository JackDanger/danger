// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where a use of imported syntax ends (`crate::plugin::Plugin::extent`), and what is a comment of
//! antt's, with two guests that are not the toy of `super::plugin`.
//!
//! WORDS (root `Words`, `⟪◌⟫`): bare words and strings, `"…"`. A string may hold the closer, an odd bracket,
//! anything but a `"`. A use stands for the number of characters in its strings.
//!
//! TMPL (root `Tmpl`, `⟦◌⟧`): bare words and holes, `${ antt }`, each of which is handed back to antt in the
//! middle of the guest's own reading. A use stands for the sum of its holes.

use super::nm;
use crate::build::{Argument, Node};
use crate::error::SyntaxErrorKind;
use crate::fmt::{FmtScope, format_with};
use crate::hash::Map;
use crate::plugin::{
    Bracket, LexScope, Opening, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins,
    comments, delimiters, uses_in_file, uses_in_file_with, uses_in_term,
};
use crate::session::{CheckOptions, Checked, Status, check_with};
use crate::span::Span;
use crate::token::{Guests, Tokens, Trivium, lex, lex_with};
use std::sync::Arc;

const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n";

/// The texts of the two guests' modules, which the resolver behind them has.
pub(super) const TEXTS: [(&str, &str); 4] = [
    ("Words.Nat", NAT),
    ("Words.Say", "use Words.Nat\n"),
    ("Tmpl.Nat", NAT),
    ("Tmpl.Sum", "use Tmpl.Nat\n"),
];

/// A module that its plug-in does not build: its text is in [`TEXTS`].
fn module(syntax: &[&str]) -> Result<PluginModule, String> {
    Ok(PluginModule {
        built: None,
        syntax: syntax.iter().map(|s| s.to_string()).collect(),
        identity: String::new(),
        keeps_its_imports: false,
    })
}

/// `name` of `nat`, a copy of [`NAT`].
fn of_nat(cx: &mut Scope<'_, '_, '_>, nat: &str, name: &str, at: Span) -> Node {
    let found = cx.export(nat, &nm(name));
    match name {
        "◌+◌" => cx.group().global(found[0], at),
        _ => cx.group().constructor_ref(found, at),
    }
}

// --------------------------------------------------------------------------------------- Words

/// What the guest does wrong, for the tests of what antt holds a plug-in to.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
enum Fault {
    #[default]
    None,
    /// `extent` answers this many bytes before the right place (a negative number: after it)
    Off(isize),
    /// `extent` refuses at the text's first byte
    RefusesElsewhere,
    /// `extent` asks antt to read from the text's first byte
    AsksElsewhere,
}

#[derive(Default)]
struct Words(Fault);

/// The strings of Words' text `text` from byte `from` to the `close` that stands in none, and where that
/// stands.
fn strings(text: &str, from: usize, close: &str) -> Result<(Vec<Span>, usize), Refusal> {
    let (mut at, mut found) = (from, Vec::new());
    while at < text.len() {
        if text[at..].starts_with(close) {
            return Ok((found, at));
        }
        if text[at..].starts_with('"') {
            let Some(n) = text[at + 1..].find('"') else {
                return Err(Refusal::new(
                    Span::new(at, at + 1),
                    "this string is not closed",
                ));
            };
            found.push(Span::new(at + 1, at + 1 + n));
            at += n + 2;
        } else {
            at += text[at..].chars().next().map_or(1, char::len_utf8);
        }
    }
    Err(Refusal::new(Span::at(from), "these words are not closed"))
}

impl Plugin for Words {
    fn root(&self) -> &str {
        "Words"
    }
    fn describe(&self) -> String {
        "the words of antt's tests".into()
    }
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
        Some(crate::session::Child::among(
            ["Words.Nat", "Words.Say"],
            name,
        ))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        match name {
            "Words.Nat" => module(&[]),
            "Words.Say" => module(&["⟪◌⟫"]),
            _ => Err(format!("no module `{name}`")),
        }
    }
    fn extent(&self, at: &Opening<'_>, cx: &mut LexScope<'_>) -> Result<usize, Refusal> {
        let end = strings(cx.text(), at.from, at.close)?.1;
        match self.0 {
            Fault::Off(by) => Ok(end.wrapping_add_signed(-by)),
            Fault::RefusesElsewhere => Err(Refusal::new(Span::at(0), "no")),
            Fault::AsksElsewhere => {
                let refused = cx.antt(0, at.close);
                // (what the plug-in is handed says from where, as data)
                use crate::matter::{Matter, scope::Finding};
                let found = refused.as_ref().err().and_then(|r| r.message.matter());
                assert!(
                    matches!(found, Some(Matter::Scope(found))
                        if matches!(**found, Finding::AskedToReadFromNoPlaceInTheBody { from: 0 })),
                    "{refused:?}"
                );
                refused
            }
            _ => Ok(end),
        }
    }
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        let text = &at.src[..at.whole.end as usize];
        let (strings, end) = strings(text, at.body.start as usize, "⟫")?;
        assert_eq!(end, at.body.end as usize, "where `extent` said");
        let mut n = of_nat(cx, "Words.Nat", "zero", at.whole);
        for _ in strings.iter().flat_map(|s| s.text(at.src).chars()) {
            let suc = of_nat(cx, "Words.Nat", "suc", at.whole);
            n = cx.group().app(suc, Argument::Explicit(n), at.whole);
        }
        Ok(n)
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Ok(at.text().trim().to_string())
    }
}

// ---------------------------------------------------------------------------------------- Tmpl

struct Tmpl;

/// The holes of Tmpl's text `text` from byte `from` to the `close` that stands in none, and where that stands.
/// `antt` says where the antt text that begins at a byte ends.
fn holes(
    text: &str,
    from: usize,
    close: &str,
    antt: &mut dyn FnMut(usize) -> Result<usize, Refusal>,
) -> Result<(Vec<Span>, usize), Refusal> {
    let (mut at, mut found) = (from, Vec::new());
    while at < text.len() {
        if text[at..].starts_with(close) {
            return Ok((found, at));
        }
        if text[at..].starts_with("${") {
            let end = antt(at + 2)?;
            found.push(Span::new(at + 2, end));
            at = end + 1;
        } else {
            at += text[at..].chars().next().map_or(1, char::len_utf8);
        }
    }
    Err(Refusal::new(Span::at(from), "this template is not closed"))
}

impl Plugin for Tmpl {
    fn root(&self) -> &str {
        "Tmpl"
    }
    fn describe(&self) -> String {
        "the templates of antt's tests".into()
    }
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
        Some(crate::session::Child::among(["Tmpl.Nat", "Tmpl.Sum"], name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        match name {
            "Tmpl.Nat" => module(&[]),
            "Tmpl.Sum" => module(&["⟦◌⟧"]),
            _ => Err(format!("no module `{name}`")),
        }
    }
    fn extent(&self, at: &Opening<'_>, cx: &mut LexScope<'_>) -> Result<usize, Refusal> {
        let antt = &mut |from| cx.antt(from, "}");
        Ok(holes(cx.text(), at.from, at.close, antt)?.1)
    }
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        let text = &at.src[..at.whole.end as usize];
        let antt = &mut |from| cx.antt(from, "}");
        let (holes, end) = holes(text, at.body.start as usize, "⟧", antt)?;
        assert_eq!(end, at.body.end as usize, "where `extent` said");
        let mut sum = of_nat(cx, "Tmpl.Nat", "zero", at.whole);
        for hole in holes {
            let term = cx.term(hole)?;
            let plus = of_nat(cx, "Tmpl.Nat", "◌+◌", at.whole);
            let half = cx.group().app(plus, Argument::Explicit(sum), at.whole);
            sum = cx.group().app(half, Argument::Explicit(term), at.whole);
        }
        Ok(sum)
    }
    /// The text as written, but for the holes, which antt lays out.
    fn format(&self, at: &Bracket<'_>, cx: &mut FmtScope<'_>) -> Result<String, Refusal> {
        let text = &at.src[..at.whole.end as usize];
        let antt = &mut |from| cx.antt(from, "}");
        let (holes, _) = holes(text, at.body.start as usize, "⟧", antt)?;
        let (mut out, mut from) = (String::new(), at.body.start as usize);
        for hole in holes {
            out += &at.written[from..hole.start as usize];
            let term = cx.term(hole, cx.place())?;
            // (the brace written after a `--` comment would be a part of it)
            let ends_in_a_comment = (comments(&term, Span::new(0, term.len())).last())
                .is_some_and(|c| c.end as usize == term.len() && c.text(&term).starts_with("--"));
            out += &format!(" {term}{}", if ends_in_a_comment { "\n" } else { " " });
            from = hole.end as usize;
        }
        Ok(out + &at.written[from..at.body.end as usize])
    }
}

// ------------------------------------------------------------------------------------- running

fn with_words(fault: Fault) -> Plugins {
    Plugins::new(vec![Arc::new(Words(fault)), Arc::new(Tmpl)]).expect("two roots")
}

pub(super) fn both() -> Plugins {
    with_words(Fault::None)
}

struct Ran {
    checked: Checked,
    values: Map<String, String>,
}

/// `entry` checked beside the library modules `files`.
fn run_among(
    plugins: impl FnOnce() -> Plugins + Send + 'static,
    files: &[(&str, &str)],
    entry: &str,
) -> Ran {
    let map: Map<String, String> = (files.iter())
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .collect();
    let entry = entry.to_string();
    super::with_large_stack(move |stack| {
        let mut map = map;
        map.extend(TEXTS.map(|(name, text)| (name.to_string(), text.to_string())));
        // (with the texts of the toy of `super::plugin`, which some tests here run)
        let mut resolve = WithPlugins::new(super::plugin::behind(map), plugins())
            .expect("each root is a library");
        let checked = check_with(
            &entry,
            crate::session::TEXT_MODULE,
            &mut resolve,
            CheckOptions::on(stack),
        );
        let values = (checked.decls.iter())
            .filter(|d| d.status == Status::Admitted)
            .filter_map(|d| Some((d.name.clone(), checked.normal_form(&d.name).ok()?)))
            .collect();
        Ran { checked, values }
    })
}

const WORDS: &str = "from Words.Nat use ℕ\nfrom Words.Say use syntax ⟪◌⟫\n\n";
const TMPL: &str = "from Tmpl.Nat use suc, zero, ℕ\nfrom Tmpl.Sum use syntax ⟦◌⟧\n\nabbrev pub one : ℕ\none = suc zero\n\n";

/// The value of `a`, where the text after `head` is `a : ℕ`, `a = body`: how many `suc` it has.
#[track_caller]
fn value(head: &str, body: &str) -> usize {
    let ran = run_among(both, &[], &format!("{head}abbrev a : ℕ\na = {body}\n"));
    let stopped = &ran.checked.stopped;
    assert!(stopped.is_none(), "{body}: {stopped:?}");
    let a = ran.checked.decls.last().expect("a");
    assert_eq!(a.status, Status::Admitted, "{body}: {:?}", a.errors);
    ran.values["a"].matches("suc").count()
}

/// What stops the same text, or is said of `a`: the message, and the text at its place.
#[track_caller]
fn refused_under(fault: Fault, head: &str, body: &str) -> (String, String) {
    let src = format!("{head}abbrev a : ℕ\na = {body}\n");
    let ran = run_among(move || with_words(fault), &[], &src);
    let e = match &ran.checked.stopped {
        Some(e) => e,
        None => (ran.checked.decls.last().and_then(|a| a.errors.first()))
            .unwrap_or_else(|| panic!("{body}: accepted")),
    };
    (e.message.finding(), e.span.text(&src).to_string())
}

#[track_caller]
fn refused(head: &str, body: &str) -> (String, String) {
    refused_under(Fault::None, head, body)
}

fn formatted_under(fault: Fault, src: &str) -> Result<String, String> {
    let src = src.to_string();
    super::with_large_stack(move |stack| {
        format_with(&src, stack, &with_words(fault)).map_err(|e| e.message.finding())
    })
}

fn formatted(src: &str) -> Result<String, String> {
    formatted_under(Fault::None, src)
}

// ------------------------------------------------------------------- the rule, on characters alone

fn comment_texts(src: &str) -> Vec<&str> {
    (comments(src, Span::new(0, src.len())).into_iter())
        .map(|c| c.text(src))
        .collect()
}

#[test]
fn what_is_a_comment() {
    for (src, found) in [
        ("a -- b\nc", vec!["-- b"]),
        ("--", vec!["--"]),
        ("a ---b", vec!["---b"]),
        // inside a run, as in antt's names
        ("a--b x-->y i-- ⟦--x⟧", vec![]),
        // after a delimiter, but for the one that opens an escaped name
        (
            "(--a\n)--b\n{--c-}\n}--d\n.--e\n;--f\n,--g\n@--h\n\"--i\n»--j",
            vec![
                "--a", "--b", "{--c-}", "--d", "--e", "--f", "--g", "--h", "--i", "--j",
            ],
        ),
        ("«--x» y", vec![]),
        // a block comment opens anywhere, and nests
        ("a{- b {- c -} d -}e", vec!["{- b {- c -} d -}"]),
        ("{--}x", vec!["{--}"]),
        ("{-}-}x", vec!["{-}-}"]),
        // inside one, only the two signs count, byte by byte
        ("{- x--} -}", vec!["{- x--}"]),
        ("{- -- -} x", vec!["{- -- -}"]),
        ("-- {- \nx", vec!["-- {- "]),
        ("x -} y", vec![]),
        // what nothing closes runs to the end
        ("a {- b", vec!["{- b"]),
    ] {
        assert_eq!(comment_texts(src), found, "{src:?}");
    }
    // what stands before a stretch's first byte is looked at
    assert_eq!(comments("a--b", Span::new(1, 4)), vec![]);
    assert_eq!(comments("a --b", Span::new(2, 5)), vec![Span::new(2, 5)]);
}

/// After which characters `--` begins a comment is a closed list, which a host can mirror. Every character is asked.
#[test]
fn dashes_begin_a_comment_after_a_closed_list_of_characters() {
    let list = [
        ' ', '\n', '(', ')', '{', '}', '⦃', '⦄', '.', ';', ',', '@', '"', '»',
    ];
    let mut differ = 0;
    for c in (0..=0x10_FFFF).filter_map(char::from_u32) {
        let listed = list.contains(&c);
        let the_old_rule = !(crate::token::is_name_char(c) || c == '«');
        let forbidden = antt_text::lexer::is_forbidden(c);
        assert!(listed == the_old_rule || forbidden, "{c:?}");
        assert!(!(listed && forbidden), "{c:?}");
        differ += usize::from(listed != the_old_rule);
        let src = format!("{c}-- x");
        let want = Vec::from_iter(listed.then(|| Span::new(c.len_utf8(), src.len())));
        // as the character before a stretch
        let found = comments(&src, Span::new(c.len_utf8(), src.len()));
        assert_eq!(found, want, "{c:?}");
        // and within one (but `{-` opens a block comment, and of three dashes the first two begin the comment)
        if c != '{' && c != '-' {
            assert_eq!(comments(&src, Span::new(0, src.len())), want, "{c:?}");
        }
    }
    assert!(
        differ > 1000,
        "the old rule took dashes after each forbidden character: {differ}"
    );
    assert_eq!(comment_texts("-- x"), ["-- x"]);
    // such a character is refused wherever it stands, whatever the dashes after it are taken for: in code, in a comment,
    // in a quoted text and in a plug-in's body
    for src in [
        "x = y\t-- c\n",
        "x = y -- a\t-- c\n",
        "x = \"a\t-- c\"\n",
        "from Rattle.b use syntax ⟦◌⟧\nx = ⟦y\t-- ⟧\n z⟧\n",
        "from Rattle.b use syntax ⟦◌⟧\nx = ⟦y\t-- c⟧\n",
    ] {
        let e = lex(src).expect_err(src);
        assert!(e.render(src).contains("tab character"), "{}", e.render(src));
    }
    // a host's own text may hold one, right before a stretch of antt's: there the dashes are refused, and the character,
    // which is not drawn, is named
    let host = "fn f() {\t-- c\n x }";
    let at = Span::new(host.find('-').unwrap(), host.len() - 2);
    let e = uses_in_term(host, at, &[]).expect_err("dashes after a tab");
    let said = e.message.finding();
    assert!(
        said.contains("right after a character that no text of antt's may hold (tab character (U+0009)) is not a comment"),
        "{said}"
    );
}

/// The comments that the lexer found: its trivia.
fn lexed_comments(toks: &Tokens) -> Vec<Span> {
    (toks.trivia.iter())
        .filter_map(|t| match t {
            Trivium::Comment(at) => Some(*at),
            Trivium::Blank(_) => None,
        })
        .collect()
}

/// On a text that the lexer accepts and that holds no use of imported syntax, its comments are the rule's. (In a raw body nothing is a
/// comment of antt's: [`a_raw_body_is_its_plugins_comments_and_quotes_included`].)
#[test]
fn the_lexer_finds_the_comments_that_the_rule_finds() {
    let mut texts: Vec<(String, String)> = [
        "a = {! -- x\n !}\n",
        "a = {!{- x -}!}\n",
        "a = «--x» -- y\n",
        "a = M.«--».«--z»\n",
        "a = (--x\n  b) {--} c\n",
        "a = x-- -->y {- -- -} z--{- w -}--v\n",
        "a = f b'\"' -- \"c\nb = q.b'\"' -- \"\n",
    ]
    .into_iter()
    .map(|s| (s.to_string(), s.to_string()))
    .collect();
    let made_up = texts.len();
    // the library, the ports and the surface fixtures, those that are to be rejected too
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut dirs = vec![
        root.join("lib"),
        root.join("port"),
        root.join("fixtures/surface"),
    ];
    while let Some(dir) = dirs.pop() {
        for entry in std::fs::read_dir(&dir).expect("a folder of texts") {
            let path = entry.expect("an entry").path();
            let name = path.display().to_string();
            if path.is_dir() {
                dirs.push(path);
            } else if name.ends_with(".antt") && !name.ends_with(".core.antt") {
                texts.push((name, std::fs::read_to_string(&path).expect("a text")));
            }
        }
    }
    assert!(texts.len() > 1500, "the texts were found: {}", texts.len());
    let (mut lexed, mut some) = (0, 0);
    for (k, (name, src)) in texts.iter().enumerate() {
        let toks = match lex(src) {
            Ok(toks) => toks,
            Err(e) if k < made_up => panic!("{name}: {}", e.message.finding()),
            Err(_) => continue,
        };
        let found = lexed_comments(&toks);
        (lexed, some) = (lexed + 1, some + found.len());
        assert_eq!(found, comments(src, Span::new(0, src.len())), "{name}");
    }
    assert!(
        lexed > 1500 && some > 5000,
        "{lexed} texts, {some} comments"
    );
}

/// Where a token of antt's starts right after a name character, `--` would be a comment to a lexer that
/// goes by tokens and none to the rule. It is refused.
#[test]
fn dashes_right_after_a_name_character_are_refused_where_a_token_starts() {
    let said = |before: char| {
        format!(
            "`--` right after `{before}` is not a comment, and no name begins with `--`: put a space before it to make it a comment"
        )
    };
    let at = |src: &str, before: char| {
        let e = lex(src).expect_err(src);
        assert_eq!(e.message.finding(), said(before), "{src}");
        e.span.start as usize
    };
    let src = "a = {!--x\n !}\n";
    assert_eq!(at(src, '!'), src.find("--").unwrap());
    let src = "from M use syntax ⟦◌⟧\na = ⟦1⟧--x\n";
    assert_eq!(at(src, '⟧'), src.find("--").unwrap());
    // with a space each is a comment
    assert!(lex("a = {! --x\n !}\n").is_ok());
    assert!(lex("from M use syntax ⟦◌⟧\na = ⟦1⟧ --x\n").is_ok());
    // the first byte of a stretch: the toy's `⌜◌⌝` hands its whole body to antt
    let toys = || Plugins::new(vec![Arc::new(super::plugin::Toy::new(1))]).expect("one toy");
    let src = "from Sample.Nat use ℕ, zero\nfrom Sample.Arith use syntax ⌜◌⌝\n\nabbrev pub a : ℕ\na = ⌜--x\n zero ⌝\n";
    let ran = run_among(toys, &[], src);
    let e = &ran.checked.decls.last().expect("a").errors[0];
    assert_eq!(
        (e.message.finding(), e.span.start as usize),
        (said('⌜'), src.find("--").unwrap())
    );
}

/// A closer may begin with a dash: no comment of antt's begins in a raw body, so none takes a closer along. An opener may too, unless it
/// is `-` alone or begins with two.
#[test]
fn a_delimiter_may_begin_with_a_dash() {
    assert_eq!(delimiters("⟦◌⟧-"), Some(("⟦", "⟧-")));
    assert_eq!(delimiters("-⟦◌⟧"), Some(("-⟦", "⟧")));
    assert_eq!(delimiters("⟦◌-⟧"), Some(("⟦", "-⟧")));
    assert_eq!(delimiters("-◌+"), None);
    assert_eq!(bodies("from M use syntax ⟦◌-⟧\na = ⟦ b --⟧\n"), [" b -"]);
}

// ------------------------------------------------------------- the default: the pair, counted blind

/// The bodies of `src`, by the lexer with no plug-in.
fn bodies(src: &str) -> Vec<&str> {
    (uses_in_file(src).expect("lexes").into_iter())
        .map(|u| u.body.text(src))
        .collect()
}

#[test]
fn the_pair_is_counted_and_nothing_else_is_looked_at() {
    let head = "from M use syntax ⟦◌⟧\n";
    for (text, found) in [
        ("a = ⟦1 + ⟦2⟧⟧ ⟦3⟧", vec!["1 + ⟦2⟧", "3"]),
        // (what reads like a comment of antt's is none)
        ("a = ⟦1 -- ⟧ b", vec!["1 -- "]),
        ("a = ⟦1 {- ⟧ b", vec!["1 {- "]),
        ("a = ⟦--x⟧ ⟦a--⟧", vec!["--x", "a--"]),
        // (nor is a string known for one)
        ("a = ⟦\"⟧ ⟦\"⟧", vec!["\"", "\""]),
    ] {
        let src = format!("{head}{text}\n");
        assert_eq!(bodies(&src), found, "{text}");
    }
    let src = format!("{head}a = ⟦ 1 ⟦ ⟧\n");
    let e = lex(&src).expect_err("not closed");
    let said = e.message.finding();
    assert!(said.contains("is not closed by a `⟧`"), "{said}");
    assert!(said.contains("counted wherever it stands"), "{said}");
    assert_eq!(e.span.text(&src), "⟦");
}

/// The toy of `super::plugin` never heard of comments, and is shown its body as it stands: it refuses the dashes.
#[test]
fn a_plugin_is_shown_its_body_as_it_stands() {
    let toys = || Plugins::new(vec![Arc::new(super::plugin::Toy::new(1))]).expect("one toy");
    let src = "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub a : ℕ\na = ⟦2 -- two\n  + 3⟧\n";
    let ran = run_among(toys, &[], src);
    let a = (ran.checked.decls.iter().find(|d| d.name == "a")).expect("a");
    assert_eq!(a.status, Status::Rejected, "{:?}", a.errors);
    assert_eq!(
        a.errors[0].span.text(src).chars().next(),
        Some('-'),
        "{:?}",
        a.errors
    );
}

// --------------------------------------------------------------------------------------- Words

#[test]
fn a_guest_with_strings_says_where_it_ends() {
    // the closer, an odd bracket and a brace in a string; odd brackets, dots and signs outside
    assert_eq!(value(WORDS, "⟪ \"a ⟫ b (\" ⟫"), 7);
    assert_eq!(value(WORDS, "⟪ ) } ] 1.5 a.b @ ; , \"{\" ⟫"), 1);
    assert_eq!(value(WORDS, "⟪⟫"), 0);
    // several lines, which stand where they like
    assert_eq!(value(WORDS, "⟪ \"ab\"\n\"c\"\n  ⟫"), 3);
    // several uses in one antt term
    let head = format!("from Words.Nat use ◌+◌\n{WORDS}");
    assert_eq!(value(&head, "⟪ \"⟫\" ⟫ + (⟪ \"ab\" ⟫ + ⟪\"\"⟫)"), 3);
}

/// From the opener on the text is the plug-in's, until its `extent` says stop. So what reads like a comment or a
/// quoted text of antt's in a raw body is none: to Words, dashes and braces are bare words, and a string goes on to its quote.
#[test]
fn a_raw_body_is_its_plugins_comments_and_quotes_included() {
    assert_eq!(value(WORDS, "⟪ \"ab\" -- \"cde\" ⟫"), 5);
    assert_eq!(value(WORDS, "⟪ \"ab\" {- \"cde\" ⟫"), 5);
    assert_eq!(value(WORDS, "⟪ a--b \"c--d\" x-- ⟫"), 4);
    assert_eq!(value(WORDS, "⟪ \"a -- b\" \"{-\" ⟫"), 8);
    // (a string that goes over a line's end is whole)
    assert_eq!(value(WORDS, "⟪ \"a\n -- b\" ⟫"), 7);
    // after the closer antt's rule holds again
    assert_eq!(value(WORDS, "⟪ \"ab\" {- ⟫ -- ⟪ \"c\" ⟫"), 2);
    assert_eq!(value(WORDS, "⟪ \"ab\" ⟫ {- ⟪ -}"), 2);
}

/// The rule of comments where quotes stand, by characters alone (`crate::plugin::comments`). What one odd
/// `"` can do ends with its line.
#[test]
fn in_a_quoted_text_nothing_begins_a_comment_and_an_odd_quote_is_bounded_by_its_line() {
    let comments = |src: &str| -> Vec<String> {
        (crate::plugin::comments(src, Span::new(0, src.len())).iter())
            .map(|c| c.text(src).to_string())
            .collect()
    };
    let none: [&str; 0] = [];
    assert_eq!(comments("\"a -- b\" \"{-\" -- c"), ["-- c"]);
    assert_eq!(comments("\"a \\\" -- b\" -- c"), ["-- c"]);
    assert_eq!(comments("b'\"' -- c \""), ["-- c \""]);
    // a quote in a comment begins no text
    assert_eq!(
        comments("{- \" -} x -- c \"\ny -- d"),
        ["{- \" -}", "-- c \"", "-- d"]
    );
    // alone on its line an odd quote begins nothing
    assert_eq!(comments("x \" y -- c"), ["-- c"]);
    assert_eq!(comments("x \" y {- c\n\" -}"), ["{- c\n\" -}"]);
    // with another one later on the line, be it in what would be a comment, it encloses a text
    assert_eq!(comments("x \" y -- says \"hi"), none);
    assert_eq!(comments("x \" {- \" y -}"), none);
    // and the next line starts afresh
    assert_eq!(comments("x \" y -- says \"hi\nz -- c"), ["-- c"]);
}

/// A use ends where its plug-in says, whatever follows the closer on its line. (Words' strings may go over a line's end, so to Words
/// the first quote here is closed on the next line.)
#[test]
fn what_follows_the_closer_does_not_move_it() {
    assert_eq!(value(WORDS, "⟪ \"b\n\" ⟫ -- \""), 2);
    assert_eq!(value(WORDS, "⟪ \"b\n\" ⟫\n  -- \""), 2);
}

/// A line is looked through for a closing quote once, however many quotes it holds that a backslash takes along.
#[test]
fn a_long_line_of_quotes_that_nothing_closes_costs_its_length() {
    let src = format!("\"{} -- c", "\\\"".repeat(200_000));
    let watch = std::time::Instant::now();
    let found = crate::plugin::comments(&src, Span::new(0, src.len()));
    assert_eq!(found.len(), 1);
    // (about a millisecond; looked through anew from each quote, 40,000,000,000 bytes)
    let took = watch.elapsed();
    assert!(
        took < std::time::Duration::from_secs(2),
        "[needs a calm machine] {took:?}"
    );
}

#[test]
fn the_guests_refusal_is_an_error_of_the_text_at_its_place() {
    let (said, at) = refused(WORDS, "⟪ \"a ⟫");
    assert_eq!((&*said, &*at), ("this string is not closed", "\""));
    let (said, _) = refused(WORDS, "⟪ a");
    assert_eq!(said, "these words are not closed");
}

/// With no plug-in at hand a use ends by the pair. So a front end whose plug-in has an `extent` of its own
/// hands the plug-in over.
#[test]
fn the_uses_of_a_file_are_listed_with_the_plugins_or_by_the_pair() {
    let src = format!("{WORDS}a = ⟪ \"⟫\" ⟫\n");
    // (by the pair the use ends in the string, and antt's lexer then meets the quote and the second closer)
    let by_the_pair = uses_in_file(&src).expect_err("the rest does not lex");
    let said = by_the_pair.message.finding();
    assert!(said.contains("no closing quote on its line"), "{said}");
    let plugins = both();
    let guests = Guests::new(&plugins, antt_terms::StackBudget::UNLIMITED);
    let uses = uses_in_file_with(&src, guests).expect("lexes");
    assert_eq!(uses.len(), 1);
    assert_eq!(uses[0].body.text(&src), " \"⟫\" ");
    assert_eq!((&*uses[0].module, &*uses[0].export), ("Words.Say", "⟪◌⟫"));
}

/// The import graph is made before anything is parsed, from each module's header alone, with no plug-in asked. So what
/// reads like a `use` line in a guest's text further down is none, though the pair alone would end the use before it.
#[test]
fn the_scan_for_imports_reads_no_line_out_of_a_guests_text() {
    let m = format!("{WORDS}abbrev pub m : ℕ\nm = ⟪ \"⟫\nuse Nowhere\" ⟫\n");
    let entry = "from M use m\nfrom Words.Nat use ℕ\n\nabbrev pub a : ℕ\na = m\n";
    let ran = run_among(both, &[("M", &m)], entry);
    assert!(ran.checked.stopped.is_none(), "{:?}", ran.checked.stopped);
    assert_eq!(ran.values["a"].matches("suc").count(), 13);
}

// ---------------------------------------------------------------------------------------- Tmpl

#[test]
fn a_guest_hands_the_middle_of_its_text_back_to_antt() {
    assert_eq!(value(TMPL, "⟦ total: ${ one } and ${ suc one }. ⟧"), 3);
    assert_eq!(value(TMPL, "⟦⟧"), 0);
    // antt's own braces in the hole
    let head = format!("{TMPL}abbrev id : {{A : Type 0}} → A → A\nid x = x\n\n");
    assert_eq!(value(&head, "⟦ ${ id {A = ℕ} (id {A = ℕ} one) } ⟧"), 1);
    // a name of antt's that holds the guest's closer, at which the pair would have ended the use
    let head = format!("{TMPL}abbrev x⟧ : ℕ\nx⟧ = suc one\n\n");
    assert_eq!(value(&head, "⟦ ${ x⟧ } ${one} ⟧"), 3);
    // the guest in antt in the guest
    assert_eq!(
        value(TMPL, "⟦ a ${ suc ⟦ b ${ one } ${ ⟦${one}⟧ } ⟧ } ⟧"),
        3
    );
    // the other guest in antt in the guest, with this one's closer and a brace in its string: it is read,
    // and is a number of the other guest's
    let head = format!("from Words.Say use syntax ⟪◌⟫\n{TMPL}");
    let (said, at) = refused(&head, "⟦ ${ ⟪ \"⟧ }\" ⟫ } ⟧");
    assert!(said.contains("Words.Nat.ℕ"), "{said}");
    assert!(at.contains("⟪ \"⟧ }\" ⟫"), "{at}");
}

/// In the antt that a guest hands back, antt's rule holds again. In the guest's own words around it, it does not.
#[test]
fn a_comment_in_the_antt_in_the_guest_is_one() {
    let body = "⟦ ${ one -- } ⟧\n } ${ {- } ⟧ -} one } -- ${ one } ⟧";
    assert_eq!(value(TMPL, body), 3);
}

#[test]
fn antt_says_what_is_wrong_with_its_text_in_the_guest() {
    let (said, at) = refused(TMPL, "⟦ ${ one ⟧");
    assert!(
        said.contains("the antt text that begins here never ends"),
        "{said}"
    );
    assert_eq!(at, "");
    let (said, at) = refused(TMPL, "⟦ ${ one ) } ⟧");
    assert!(said.contains("closes nothing"), "{said}");
    assert_eq!(at, ")");
    let (said, at) = refused(TMPL, "⟦ ${ suc (one } ⟧");
    assert!(
        said.contains("this `(` is not closed: a `}` stands where its `)` should"),
        "{said}"
    );
    assert_eq!(at, "(");
    let (said, at) = refused(TMPL, "⟦ ${ \" } ⟧");
    assert!(said.contains("no closing quote on its line"), "{said}");
    assert_eq!(at, "\"");
}

#[test]
fn the_holes_of_a_template_are_laid_out_by_antt() {
    let src = format!("{TMPL}a : ℕ\na = ⟦ x ${{suc   one}} --\n  ${{   one {{- }} -}} }} ⟧\n");
    let out = formatted(&src).expect("formats");
    let wanted = format!("{TMPL}a : ℕ\na = ⟦ x ${{ suc one }} --\n  ${{ one {{- }} -}} }} ⟧\n");
    assert_eq!(out, wanted);
    assert_eq!(formatted(&out).as_ref(), Ok(&out));
    // what antt lays out may end in a comment, after which the guest breaks the line
    let src = format!("{TMPL}abbrev a : ℕ\na = ⟦ ${{ one -- c\n  }} ⟧\n");
    let out = formatted(&src).expect("formats");
    assert_eq!(
        out,
        format!("{TMPL}abbrev a : ℕ\na = ⟦ ${{ one  -- c\n}} ⟧\n")
    );
    assert_eq!(formatted(&out).as_ref(), Ok(&out));
}

/// A syntax for whose module no plug-in is at hand is refused for what it is, at its import, though its first use stands in the body of
/// another plug-in's syntax: that plug-in is not blamed.
#[test]
fn a_missing_plugin_is_not_laid_on_the_plugin_around_its_use() {
    let src = format!("from Other.M use syntax ⟪◌⟫\n{TMPL}abbrev a : ℕ\na = ⟦ ${{ ⟪ x ⟫ }} ⟧\n");
    let plugins = Plugins::new(vec![Arc::new(Tmpl)]).expect("one");
    let guests = Guests::new(&plugins, antt_terms::StackBudget::UNLIMITED);
    let e = lex_with(&src, guests).expect_err("no plug-in owns `Other`");
    assert_eq!(e.span.text(&src), "Other.M");
    assert_eq!(
        e.message.finding(),
        crate::plugin::not_registered("Other.M").words()
    );
    let wanted: serde_json::Value = serde_json::from_str(r#"{"code":"no-plug-in-for-an-imported-syntax","refused":{"root":"Other","why":"no-plugin","written":"Other.M"},"syntax":{"close":"⟫","export":"⟪◌⟫","module":"Other.M","open":"⟪","word":null}}"#).expect("it is JSON");
    assert_eq!(super::matter_syntax::of_a_syntax_error(&e, &src), wanted);
    super::matter_syntax::says(
        &e,
        "module `Other.M`: this import brings syntax, which only a plug-in's module exports, and no plug-in is registered for `Other` here; check or format this file with the program that embeds antt together with that plug-in (antt's docs/surface-syntax.md, on imported syntax)",
    );
}

/// The two lexers call each other once per level of a nest, through a `dyn Plugin` that
/// tools/recursion-audit cannot follow. antt asks for stack at each opener.
#[test]
fn a_nest_of_the_two_lexers_deeper_than_the_stack_is_refused() {
    const STACK: usize = 4 << 20;
    let nest = |deep: usize| {
        let (open, close) = ("⟦${".repeat(deep), "}⟧".repeat(deep));
        format!("{TMPL}abbrev a : ℕ\na = {open}one{close}\n")
    };
    let on_a_small_stack = |src: String| {
        let thread = std::thread::Builder::new().stack_size(STACK);
        let ran = thread.spawn(move || {
            let stack = antt_terms::StackBudget::at_thread_entry(STACK);
            let plugins = both();
            lex_with(&src, Guests::new(&plugins, stack))
                .map(|t| t.toks.len())
                .map_err(|e| {
                    let matter = super::matter_syntax::of_a_syntax_error(&e, &src);
                    super::matter_syntax::says(&e, "deep nesting: reading this needs more than the 4 MiB of stack the checker runs with — it is nested deeper than the reader can follow (a limit of this build of the checker, not a judgment about the input; inputs close to it may pass on one build and not another)");
                    (e.kind, e.message.finding(), matter)
                })
        });
        ran.expect("spawns").join().expect("no stray panic")
    };
    assert!(on_a_small_stack(nest(10)).is_ok());
    let (kind, message, matter) = on_a_small_stack(nest(20_000)).expect_err("too deep");
    assert_eq!(kind, SyntaxErrorKind::ResourceLimit, "{message}");
    assert_eq!(
        matter,
        serde_json::json!({"code": "text-nests-too-deep-to-read", "stack_mib": 4})
    );
}

// ------------------------------------------------------------------ what antt holds a plug-in to

#[test]
fn an_answer_that_cannot_be_is_the_plugins_fault() {
    let no_place = "which is no place in the text after the `⟪`";
    for (fault, text, what) in [
        (Fault::Off(1), "⟪ \"é\" ⟫", "where no `⟫` stands"),
        (Fault::Off(3), "⟪ \"é\" ⟫", no_place),
        (Fault::Off(100), "⟪ \"é\" ⟫", no_place),
        (Fault::Off(-100), "⟪ \"é\" ⟫", no_place),
        (Fault::RefusesElsewhere, "⟪ a ⟫", "refused it at bytes 0..0"),
        (
            Fault::AsksElsewhere,
            "⟪ a ⟫",
            "asked antt to read from byte 0",
        ),
    ] {
        let (said, at) = refused_under(fault, WORDS, text);
        assert!(said.contains(what), "{what}: {said}");
        let whose = "a bug in the plug-in (the words of antt's tests), not in this text";
        assert!(said.contains(whose), "{said}");
        assert_eq!(at, "⟪", "{what}");
    }
}

/// The same as data, every field.
#[test]
fn an_answer_that_cannot_be_has_its_fields() {
    let mut wrong = Vec::new();
    for (k, (fault, text, wanted)) in [
        (Fault::Off(1), "⟪ \"é\" ⟫", r#"{"code":"plug-in-says-wrongly-where-a-use-ends","fault":{"byte":87,"form":"answered-where-no-closer-stands"},"plugin":"the words of antt's tests","syntax":{"close":"⟫","export":"⟪◌⟫","module":"Words.Say","open":"⟪","word":null}}"#),
        (Fault::Off(3), "⟪ \"é\" ⟫", r#"{"code":"plug-in-says-wrongly-where-a-use-ends","fault":{"byte":85,"form":"answered-no-place"},"plugin":"the words of antt's tests","syntax":{"close":"⟫","export":"⟪◌⟫","module":"Words.Say","open":"⟪","word":null}}"#),
        (Fault::RefusesElsewhere, "⟪ a ⟫", r#"{"code":"plug-in-says-wrongly-where-a-use-ends","fault":{"end":0,"form":"refused-at-no-place","saying":{"not_yet_data":"what-was-said-of-a-use-of-a-syntax"},"start":0},"plugin":"the words of antt's tests","syntax":{"close":"⟫","export":"⟪◌⟫","module":"Words.Say","open":"⟪","word":null}}"#),
        (Fault::AsksElsewhere, "⟪ a ⟫", r#"{"code":"plug-in-says-wrongly-where-a-use-ends","fault":{"byte":0,"form":"asked-to-read-from-no-place"},"plugin":"the words of antt's tests","syntax":{"close":"⟫","export":"⟪◌⟫","module":"Words.Say","open":"⟪","word":null}}"#),
    ]
    .into_iter()
    .enumerate()
    {
        let src = format!("{WORDS}abbrev a : ℕ\na = {text}\n");
        let plugins = with_words(fault);
        let guests = Guests::new(&plugins, antt_terms::StackBudget::UNLIMITED);
        let e = lex_with(&src, guests).expect_err("the plug-in is blamed");
        let found = super::matter_syntax::of_a_syntax_error(&e, &src);
        let wanted: serde_json::Value = serde_json::from_str(wanted).expect(wanted);
        if found != wanted {
            wrong.push(format!("ROW {k} FOUND {found}"));
        }
        super::matter_syntax::says(&e, ["the plug-in that says where this use of `⟪◌⟫` ends answered byte 87, where no `⟫` stands: a bug in the plug-in (the words of antt's tests), not in this text", "the plug-in that says where this use of `⟪◌⟫` ends answered byte 85, which is no place in the text after the `⟪`: a bug in the plug-in (the words of antt's tests), not in this text", "the plug-in that says where this use of `⟪◌⟫` ends refused it at bytes 0..0, which is no place in the text at or after the `⟪`, saying \"no\": a bug in the plug-in (the words of antt's tests), not in this text", "the plug-in that says where this use of `⟪◌⟫` ends asked antt to read from byte 0, which is no place in the body: a bug in the plug-in (the words of antt's tests), not in this text"][k]);
    }
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
}
