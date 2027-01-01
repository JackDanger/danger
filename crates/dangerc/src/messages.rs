//! Claims about messages.
//!
//! `sent(Msg::Vote { ballot: b, .. } from acceptor[a] to proposer[p])` says whether that `send` ever
//! ran, `received(..)` whether some process ever took such a message, and `waiting(..)` counts those
//! sent and not yet received. What is left out may be anything. `forall Msg::Vote { ballot, .. }
//! from acceptor[a] in sent { .. }` binds every name in the pattern, as a `match` arm does.
//! `behind(Msg::Stop, Msg::Vote from acceptor[a] to proposer[p])` says whether some message of the
//! first kind waits behind one of the second from the same sender, in a mailbox that keeps the order.
//!
//! `sugar::quantify` turns each into `__dg_messages!(HOW SEEN; MESSAGE; FROM; TO; BODY)`, which the
//! explorer and the prover each give the same meaning.

use std::fmt::Write as _;

use crate::ast::{Mailbox, Proc, Program, Tokens};
use crate::diag::{Error, Result};
use crate::lexer::{render, Token};
use crate::sugar::{matching_close, quantify, split_top, toks};

pub const MACRO: &str = "__dg_messages";

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Seen {
    Sent,
    Received,
    Waiting,
}

impl Seen {
    pub const ALL: [Seen; 3] = [Seen::Sent, Seen::Received, Seen::Waiting];

    pub fn parse(word: &str) -> Option<Self> {
        Some(match word {
            "sent" => Seen::Sent,
            "received" => Seen::Received,
            "waiting" => Seen::Waiting,
            _ => return None,
        })
    }

    pub fn word(self) -> &'static str {
        match self {
            Seen::Sent => "sent",
            Seen::Received => "received",
            Seen::Waiting => "waiting",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum How {
    /// A message with these fields.
    Is,
    /// A message of this kind behind one of the kind that the body names.
    Behind,
    Forall,
    Exists,
}

/// A process set, and what stands between its brackets.
#[derive(Clone, Debug)]
pub struct End {
    pub name: String,
    pub index: Option<Tokens>,
}

/// A predicate about messages, taken apart.
#[derive(Clone, Debug)]
pub struct Asked {
    pub how: How,
    pub seen: Seen,
    /// The message as written: field values for [`How::Is`], and otherwise a pattern.
    pub message: Tokens,
    /// `Enum::Variant`, or the message type.
    pub path: String,
    pub from: Option<End>,
    pub to: Option<End>,
    pub body: Tokens,
    pub line: u32,
}

fn end(tokens: &[Token]) -> Option<End> {
    let name = tokens.first()?.text.clone();
    let index = (tokens.len() > 3).then(|| tokens[2..tokens.len() - 1].to_vec());
    Some(End { name, index })
}

impl Asked {
    /// Reads the arguments of the marker macro.
    pub fn read(body: &[Token], line: u32) -> Option<Self> {
        let parts = split_top(body, ";");
        let [head, message, from, to, body] = parts.as_slice() else { return None };
        let how = match head.first()?.text.as_str() {
            "is" => How::Is,
            "behind" => How::Behind,
            "forall" => How::Forall,
            _ => How::Exists,
        };
        let path: String = message.iter().take_while(|t| t.is_ident() || t.is("::")).map(|t| t.text.as_str()).collect();
        Some(Asked {
            how,
            seen: Seen::parse(&head.get(1)?.text)?,
            message: message.clone(),
            path,
            from: end(from),
            to: end(to),
            body: body.clone(),
            line,
        })
    }

    /// Whether what stands between the brackets of its ends is a value, and not a name to bind.
    fn is_exact(&self) -> bool {
        matches!(self.how, How::Is | How::Behind)
    }

    pub fn type_name(&self) -> &str {
        self.path.split("::").next().unwrap_or_default()
    }

    /// The fields written, by name or position, and whether `..` stands for the rest.
    pub fn fields(&self) -> (Vec<(String, Tokens)>, bool) {
        let Some(open) = self.message.iter().position(|t| t.is("{") || t.is("(")) else { return (Vec::new(), true) };
        let named = self.message[open].is("{");
        let mut out = Vec::new();
        let mut rest = false;
        for part in split_top(&self.message[open + 1..self.message.len() - 1], ",").iter().filter(|p| !p.is_empty()) {
            if part[0].is("..") {
                rest = true;
            } else if !named {
                out.push((out.len().to_string(), part.clone()));
            } else if part.len() == 1 {
                out.push((part[0].text.clone(), part.clone()));
            } else {
                out.push((part[0].text.clone(), part[2..].to_vec()));
            }
        }
        (out, rest)
    }
}

/// Every predicate about messages in `tokens`, outermost first, with where its macro starts and ends.
fn find(tokens: &[Token]) -> Vec<(usize, usize, Asked)> {
    let mut out = Vec::new();
    for (i, t) in tokens.iter().enumerate() {
        if t.text != MACRO {
            continue;
        }
        let Some(close) = matching_close(tokens, i + 2) else { continue };
        if let Some(asked) = Asked::read(&tokens[i + 3..close], t.line) {
            out.push((i, close, asked));
        }
    }
    out
}

pub fn asked(tokens: &[Token]) -> Vec<Asked> {
    find(tokens).into_iter().map(|(_, _, a)| a).collect()
}

fn path_end(tokens: &[Token], mut i: usize) -> Option<usize> {
    let starts = tokens.get(i).is_some_and(|t| t.is_ident() && t.text.starts_with(char::is_uppercase));
    if !starts {
        return None;
    }
    i += 1;
    while tokens.get(i).is_some_and(|t| t.is("::")) && tokens.get(i + 1).is_some_and(Token::is_ident) {
        i += 2;
    }
    Some(i)
}

struct Written {
    message: Tokens,
    from: Tokens,
    to: Tokens,
    end: usize,
}

/// `PATH FIELDS [from PROC] [to PROC]` at `at`.
fn message(tokens: &[Token], at: usize) -> Option<Written> {
    let mut i = path_end(tokens, at)?;
    if tokens.get(i).is_some_and(|t| t.is("{") || t.is("(")) {
        i = matching_close(tokens, i)? + 1;
    }
    let mut out = Written { message: tokens[at..i].to_vec(), from: Vec::new(), to: Vec::new(), end: i };
    for word in ["from", "to"] {
        if !tokens.get(i).is_some_and(|t| t.is(word)) || !tokens.get(i + 1).is_some_and(Token::is_ident) {
            continue;
        }
        let start = i + 1;
        i += 2;
        if tokens.get(i).is_some_and(|t| t.is("[")) {
            i = matching_close(tokens, i)? + 1;
        }
        let end = tokens[start..i].to_vec();
        if word == "from" { out.from = end } else { out.to = end }
    }
    out.end = i;
    Some(out)
}

fn marker(how: &str, seen: &str, w: &Written, body: &[Token], line: u32) -> Tokens {
    let mut out = toks(&format!("{MACRO}!({how} {seen};"), line);
    for part in [&w.message, &w.from, &w.to] {
        out.extend(part.iter().cloned());
        out.extend(toks(";", line));
    }
    out.extend(body.iter().cloned());
    out.extend(toks(")", line));
    out
}

/// The sugar at `at`, as the marker macro and the token after it.
pub fn sugar(tokens: &[Token], at: usize) -> Result<Option<(Tokens, usize)>> {
    let t = &tokens[at];
    let is = |k: usize, text: &str| tokens.get(k).is_some_and(|t| t.is(text));
    if !t.is_ident() || (at > 0 && (is(at - 1, ".") || is(at - 1, "fn") || is(at - 1, "::"))) {
        return Ok(None);
    }
    if Seen::parse(&t.text).is_some() && is(at + 1, "(") {
        let plain = is(at + 3, ")") || is(at + 3, ",");
        let Some(written) = message(tokens, at + 2).filter(|_| !plain) else { return Ok(None) };
        if !is(written.end, ")") {
            let found = tokens.get(written.end).map_or("the end", |t| &t.text);
            return Err(Error::at(
                t.line,
                format!("`{}(..)` takes one message, as in `{0}(Msg::Vote {{ ballot: 1, .. }} from voter[k] to counter)`, and `{found}` follows it here", t.text),
            ));
        }
        let end = written.end + 1;
        let written = Written { message: fields(&written.message)?, from: quantify(&written.from)?, to: quantify(&written.to)?, end };
        return Ok(Some((marker("is", &t.text, &written, &[], t.line), end)));
    }
    if t.is("behind") && is(at + 1, "(") && is(at + 3, "::") {
        let end = path_end(tokens, at + 2).filter(|end| is(*end, ","));
        let found = end.and_then(|end| Some((tokens[at + 2..end].to_vec(), message(tokens, end + 1)?)));
        let Some((later, written)) = found.filter(|(_, w)| is(w.end, ")") && !w.message.last().is_some_and(|t| t.is("}") || t.is(")"))) else {
            return Err(Error::at(t.line, "`behind(..)` takes two kinds of message, without their fields, as in `behind(Msg::Stop, Msg::Vote from voter[k] to counter)`"));
        };
        let end = written.end + 1;
        let earlier = written.message;
        let written = Written { message: later, from: quantify(&written.from)?, to: quantify(&written.to)?, end };
        return Ok(Some((marker("behind", "waiting", &written, &earlier, t.line), end)));
    }
    if !(t.is("forall") || t.is("exists")) {
        return Ok(None);
    }
    let Some(written) = message(tokens, at + 1) else { return Ok(None) };
    let (seen, open) = (tokens.get(written.end + 1), written.end + 2);
    let range = written.message.len() == 1 && is(at + 2, "in") && !seen.is_some_and(|s| Seen::parse(&s.text).is_some());
    if range {
        return Ok(None);
    }
    let Some(seen) = seen.filter(|s| is(written.end, "in") && Seen::parse(&s.text).is_some() && is(open, "{")) else {
        return Err(Error::at(t.line, format!("`{} MESSAGE [from PROC] [to PROC] in ..` needs `sent`, `received` or `waiting`, then a body in braces", t.text)));
    };
    let Some(close) = matching_close(tokens, open) else { return Err(Error::at(t.line, format!("unclosed body of `{}`", t.text))) };
    let body = quantify(&tokens[open + 1..close])?;
    Ok(Some((marker(&t.text, &seen.text, &written, &body, t.line), close + 1)))
}

/// Applies the sugar inside a message's field values.
fn fields(message: &[Token]) -> Result<Tokens> {
    let Some(open) = message.iter().position(|t| t.is("{") || t.is("(")) else { return Ok(message.to_vec()) };
    let mut out = message[..=open].to_vec();
    out.extend(quantify(&message[open + 1..message.len() - 1])?);
    out.push(message[message.len() - 1].clone());
    Ok(out)
}

pub struct Variant {
    pub name: String,
    /// Each field by name or position, with its type.
    pub fields: Vec<(String, Tokens)>,
}

pub fn named_fields(body: &[Token]) -> Vec<(String, Tokens)> {
    let field = |field: &Tokens| {
        let colon = field.iter().position(|t| t.is(":")).filter(|c| *c > 0)?;
        Some((field[colon - 1].text.clone(), field[colon + 1..].to_vec()))
    };
    split_top(body, ",").iter().filter_map(field).collect()
}

/// The variants of an enum without type parameters.
pub fn variants(body: &[Token]) -> Option<Vec<Variant>> {
    let open = body.iter().position(|t| t.is("{"))?;
    let close = body.iter().rposition(|t| t.is("}"))?;
    if body[..open].iter().any(|t| t.is("<")) {
        return None;
    }
    let mut out = Vec::new();
    for variant in split_top(&body[open + 1..close], ",").iter().filter(|v| !v.is_empty()) {
        let mut start = 0;
        while variant.get(start).is_some_and(|t| t.is("#")) {
            start = matching_close(variant, start + 1)? + 1;
        }
        let (name, rest) = variant.get(start..)?.split_first()?;
        let inner = |rest: &[Token]| rest[1..rest.len() - 1].to_vec();
        let fields = match rest.first() {
            None => Vec::new(),
            Some(t) if t.is("=") => Vec::new(),
            Some(t) if t.is("{") => named_fields(&inner(rest)),
            Some(t) if t.is("(") => {
                let all = split_top(&inner(rest), ",");
                all.into_iter().filter(|p| !p.is_empty()).enumerate().map(|(k, p)| (k.to_string(), p)).collect()
            }
            _ => return None,
        };
        out.push(Variant { name: name.text.clone(), fields });
    }
    (!out.is_empty()).then_some(out)
}

/// The mailboxes that a predicate may speak of.
fn boxes<'p>(program: &'p Program, asked: &Asked) -> Vec<(&'p Proc, &'p Mailbox)> {
    program
        .procs
        .iter()
        .filter(|p| asked.to.as_ref().is_none_or(|to| to.name == p.name))
        .filter_map(|p| Some((p, p.mailbox.as_ref()?)))
        .filter(|(_, m)| render(&m.message) == asked.type_name())
        .collect()
}

fn check_one(program: &Program, asked: &Asked, explored: bool) -> Result<()> {
    let fail = |what: String| Err(Error::at(asked.line, what));
    for end in [&asked.from, &asked.to].into_iter().flatten() {
        let Some(proc) = program.procs.iter().find(|p| p.name == end.name) else {
            return fail(format!("`{}` is not a process", end.name));
        };
        if end.index.is_some() && proc.index.is_none() {
            return fail(format!("`{}` is one process: write it without an index", end.name));
        }
        let binds = end.index.as_ref().is_none_or(|i| i.len() == 1 && i[0].is_ident());
        if !asked.is_exact() && !binds {
            return fail(format!("the brackets after `{}` bind a name for its index here: compare that name in the body", end.name));
        }
    }
    let found = boxes(program, asked);
    if found.is_empty() {
        let whose = asked.to.as_ref().map_or_else(|| "no process".to_owned(), |to| format!("not `{}`", to.name));
        return fail(format!("`{}` is not the message type of a mailbox: {whose} receives it", asked.type_name()));
    }
    if asked.how == How::Behind {
        if let Some((proc, _)) = found.iter().find(|(_, m)| m.unordered) {
            return fail(format!("`behind(..)` asks for the order of messages, and the `unordered` mailbox of `{}` has none", proc.name));
        }
        let earlier = Asked { how: How::Is, message: asked.body.clone(), path: asked.body.iter().map(|t| t.text.as_str()).collect(), body: Vec::new(), ..asked.clone() };
        if earlier.type_name() != asked.type_name() {
            return fail(format!("`{}` and `{}` are not kinds of one message type", asked.path, earlier.path));
        }
        check_one(program, &earlier, explored)?;
    }
    if explored && asked.from.is_some() && asked.seen != Seen::Sent {
        if let Some((proc, _)) = found.iter().find(|(_, m)| m.unordered) {
            return fail(format!(
                "`{}(..)` cannot ask who sent a message to `{}`: an `unordered` mailbox does not say. Ask `sent(..)`, or carry the sender in the message",
                asked.seen.word(),
                proc.name
            ));
        }
    }
    let item = program.rust_items.iter().find(|i| i.name.as_deref() == Some(asked.type_name()));
    let declared: Vec<String> = match asked.path.split_once("::") {
        Some((ty, variant)) => {
            let all = item.filter(|i| i.keyword == "enum").and_then(|i| variants(&i.body)).unwrap_or_default();
            let Some(v) = all.into_iter().find(|v| v.name == variant) else { return fail(format!("`{ty}` has no variant `{variant}`")) };
            v.fields.into_iter().map(|(n, _)| n).collect()
        }
        None if item.is_some_and(|i| i.keyword == "enum") => return fail(format!("name a variant of `{}`", asked.path)),
        None => {
            let body = item.map_or(&[][..], |i| &i.body);
            let open = body.iter().position(|t| t.is("{"));
            open.map_or_else(Vec::new, |open| named_fields(&body[open + 1..body.len() - 1]).into_iter().map(|(n, _)| n).collect())
        }
    };
    let (fields, rest) = asked.fields();
    if let Some((name, _)) = fields.iter().find(|(n, _)| !declared.contains(n)) {
        return fail(format!("`{}` has no field `{name}`", asked.path));
    }
    if let Some(missing) = declared.iter().find(|d| !rest && !fields.iter().any(|(n, _)| n == *d)) {
        return fail(format!("this `{}` leaves out `{missing}`: give it a value, or write `..` for any", asked.path));
    }
    Ok(())
}

/// Whether every message that the fact `tokens` names is one that `program` could send. Only the
/// prover reads a fact, and it knows who sent each message, also in an `unordered` mailbox.
pub fn fits(program: &Program, tokens: &[Token]) -> Result<()> {
    asked(tokens).iter().try_for_each(|a| check_one(program, a, false))
}

pub fn claims(program: &Program) -> Vec<&Tokens> {
    let mut all: Vec<&Tokens> = program.invariants.iter().chain(&program.lemmas).map(|p| &p.expr).collect();
    for p in &program.properties {
        all.extend(p.formula.parts());
    }
    all
}

pub fn check(program: &Program) -> Result<()> {
    for tokens in claims(program) {
        asked(tokens).iter().try_for_each(|a| check_one(program, a, true))?;
    }
    let constraints = program.models.iter().flat_map(|m| &m.constraints);
    let maps = program.refinements.iter().flat_map(|r| r.fields.iter().map(|(_, e)| e));
    let specs = program.specs.iter().flat_map(|s| s.invariants.iter().map(|i| &i.expr));
    let steps = program.transitions.iter().map(|t| &t.expr);
    for tokens in constraints.chain(maps).chain(specs).chain(steps) {
        if let Some(a) = asked(tokens).first() {
            return Err(Error::at(a.line, format!("`{}(..)` belongs in an invariant, a lemma or a property", a.seen.word())));
        }
    }
    Ok(())
}

/// The model program with each predicate about messages as the Rust that the explorer runs.
pub fn expand(program: &Program) -> Program {
    let mut out = program.clone();
    for inv in out.invariants.iter_mut().chain(&mut out.lemmas).chain(&mut out.covers) {
        inv.expr = expanded(program, &inv.expr);
    }
    for p in &mut out.properties {
        for part in p.exprs_mut() {
            *part = expanded(program, part);
        }
    }
    for o in &mut out.overtakes {
        for part in o.parts_mut() {
            *part = expanded(program, part);
        }
    }
    out
}

fn expanded(program: &Program, tokens: &[Token]) -> Tokens {
    let mut out = Vec::new();
    let mut at = 0;
    for (start, close, asked) in find(tokens) {
        if start < at {
            continue;
        }
        out.extend(tokens[at..start].iter().cloned());
        out.extend(toks(&code(program, &asked), asked.line));
        at = close + 1;
    }
    out.extend(tokens[at..].iter().cloned());
    out
}

/// Whether the process numbered `pid` is `end`, or one of `sets` when there is none.
fn belongs(program: &Program, pid: &str, end: Option<&End>, exact: bool) -> String {
    let Some(end) = end else { return "true".into() };
    let n = &end.name;
    let inside = format!("{pid} >= pid::base_{n}() && {pid} < pid::base_{n}() + pid::count_{n}()");
    match &end.index {
        Some(index) if exact => {
            let index = render(&expanded(program, index));
            format!("({inside} && {} == (({index}) as usize))", member(program, n, pid))
        }
        _ => format!("({inside})"),
    }
}

/// The index of the process numbered `pid` in the set `name`.
fn member(program: &Program, name: &str, pid: &str) -> String {
    let start = program.procs.iter().find(|p| p.name == name).map_or_else(String::new, crate::gen::index_start);
    format!("({pid} - pid::base_{name}() + {start})")
}

fn code(program: &Program, asked: &Asked) -> String {
    let exact = asked.is_exact();
    let to: Vec<String> = boxes(program, asked)
        .iter()
        .map(|(p, _)| belongs(program, "__to", Some(&End { name: p.name.clone(), index: asked.to.as_ref().and_then(|t| t.index.clone()) }), exact))
        .collect();
    let ends = format!("({}) && {}", to.join(" || "), belongs(program, "__from", asked.from.as_ref(), exact));
    let peek = format!("<{} as __Envelope>::peek(__m)", asked.type_name());
    let all = match asked.seen {
        Seen::Sent => "__s.net.sent()",
        Seen::Received => "__s.net.received()",
        Seen::Waiting => "__waiting(__s).into_iter()",
    };
    if asked.how == How::Behind {
        let is = |m: &str, path: &str| format!("matches!(<{} as __Envelope>::peek({m}), {path} {{ .. }})", asked.type_name());
        let (later, earlier) = (is("__m", &asked.path), is("__n", &render(&asked.body)));
        return format!(
            "(__s.net.boxes.iter().enumerate().any(|(__to, __all)| __all.iter().enumerate().any(|(__at, &(__from, ref __m))| {ends} && {later} && __all[..__at].iter().any(|(__other, __n)| *__other == __from && {earlier}))))"
        );
    }
    if exact {
        let (fields, _) = asked.fields();
        let mut binds = String::new();
        let mut holds = String::from("true");
        for (k, (name, value)) in fields.iter().enumerate().filter(|(_, (_, v))| !(v.len() == 1 && v[0].is("_"))) {
            write!(binds, "{name}: __f{k}, ").unwrap();
            write!(holds, " && *__f{k} == ({})", render(&expanded(program, value))).unwrap();
        }
        let test = format!("{ends} && match {peek} {{ {} {{ {binds} .. }} => {{ {holds} }}, _ => false }}", asked.path);
        return match asked.seen {
            Seen::Waiting => format!("({all}.filter(|&(__to, __from, __m)| {test}).count())"),
            _ => format!("({all}.any(|(__to, __from, __m)| {test}))"),
        };
    }
    let mut names = String::new();
    for (end, pid) in [(&asked.from, "__from"), (&asked.to, "__to")] {
        if let Some(End { name, index: Some(index) }) = end {
            write!(names, "let {}: usize = {};", render(index), member(program, name, pid)).unwrap();
        }
    }
    let (method, otherwise) = if asked.how == How::Forall { ("all", true) } else { ("any", false) };
    let pattern = match asked.message.iter().any(|t| t.is("{") || t.is("(")) {
        true => render(&asked.message),
        false => format!("{} {{ .. }}", asked.path),
    };
    let body = render(&expanded(program, &asked.body));
    format!(
        "({all}.{method}(|(__to, __from, __m)| if {ends} {{ match {peek}.clone() {{ {pattern} => {{ {names} {{ {body} }} }}, _ => {otherwise} }} }} else {{ {otherwise} }}))"
    )
}

/// The messages whose sending or receipt the explorer has to remember, because a claim asks.
pub struct Remembered {
    kinds: Vec<(Seen, usize, String)>,
    waiting: bool,
}

impl Remembered {
    pub fn of(program: &Program, types: &[String]) -> Self {
        let mut out = Remembered { kinds: Vec::new(), waiting: false };
        for asked in claims(program).into_iter().flat_map(|c| asked(c)) {
            let Some(k) = types.iter().position(|t| t == asked.type_name()) else { continue };
            let kind = (asked.seen, k, asked.path.clone());
            out.waiting |= asked.seen == Seen::Waiting && asked.how != How::Behind;
            if asked.seen != Seen::Waiting && !out.kinds.contains(&kind) {
                out.kinds.push(kind);
            }
        }
        out
    }

    pub fn any(&self, seen: Seen) -> bool {
        self.kinds.iter().any(|(s, ..)| *s == seen)
    }

    /// The functions that a generated checker needs.
    pub fn code(&self, program: &Program) -> String {
        let mut out = String::new();
        for seen in [Seen::Sent, Seen::Received] {
            let arms: Vec<String> = self
                .kinds
                .iter()
                .filter(|(s, ..)| *s == seen)
                .map(|(_, k, path)| format!("__Message::__{k}({path} {{ .. }})"))
                .collect();
            if !arms.is_empty() {
                writeln!(out, "fn __remembers_{}(m: &__Message) -> bool {{ matches!(m, {}) }}\n", seen.word(), arms.join(" | ")).unwrap();
            }
        }
        if self.waiting {
            out.push_str("/// What was sent and not received, including the sends that `--fine` has yet to perform.\nfn __waiting(s: &__State) -> Vec<(usize, usize, &__Message)> {\n    let mut all: Vec<(usize, usize, &__Message)> = Vec::new();\n");
            out.push_str("    for (to, mailbox) in s.net.boxes.iter().enumerate() { all.extend(mailbox.iter().map(|(from, m)| (to, *from, m))); }\n");
            for p in &program.procs {
                writeln!(
                    out,
                    "    for (k, l) in s.{0}.iter().enumerate() {{ for p in &l.__pending {{ if let danger_rt::Pending::Send(to, m) = p {{ all.push((*to, pid::base_{0}() + k, m)); }} }} }}",
                    p.name
                )
                .unwrap();
            }
            out.push_str("    all\n}\n\n");
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use crate::ast::Program;
    use crate::{lexer, parser};

    const MODEL: &str = "enum Msg { Vote { ballot: u64, yes: bool }, Stop }
proc counter mailbox<Msg>(unordered) { receive { Msg::Vote { .. } => {} Msg::Stop => {} } }
proc voter[i in 0..2] mailbox<Msg> { send to counter: Msg::Vote { ballot: 1, yes: true }; receive { _ => {} } }
";

    fn read(claims: &str) -> Result<Program, String> {
        let program = parser::parse(lexer::lex(&format!("{MODEL}{claims}")).unwrap()).map_err(|e| format!("{e:?}"))?;
        super::check(&program).map_err(|e| format!("{e:?}"))?;
        Ok(program)
    }

    #[track_caller]
    fn refused(claim: &str, why: &str) {
        let error = read(&format!("invariant c: {claim};")).err().unwrap_or_else(|| panic!("accepted: {claim}"));
        assert!(error.contains(why), "{error}");
    }

    #[test]
    fn a_claim_about_messages_reads_as_written() {
        for claim in [
            "sent(Msg::Stop to voter[1])",
            "!behind(Msg::Stop, Msg::Vote from counter to voter[0])",
            "!received(Msg::Vote { ballot: 1 + 1, .. } to counter)",
            "waiting(Msg::Vote { ballot: _, yes: true } to counter) <= 2",
            "forall Msg::Vote { ballot, yes } from voter[k] to counter in sent { yes && ballot <= 1 && k < 2 }",
            "forall v in 0..3 { sent(Msg::Vote { ballot: v, .. }) || !(exists Msg::Stop to voter in waiting { true }) }",
        ] {
            read(&format!("invariant c: {claim};\nlemma l: {claim};")).unwrap_or_else(|e| panic!("{claim}: {e}"));
        }
    }

    #[test]
    fn a_step_cannot_speak_of_messages() {
        let error = read("transition t: old.x <= x || sent(Msg::Stop);\nshared x: u8 = 0;").err().unwrap();
        assert!(error.contains("belongs in an invariant"), "{error}");
    }

    #[test]
    fn a_range_may_bind_a_name_in_capitals() {
        let program = read("const MOST: u64 = 3;\ninvariant c: forall N in 0..MOST { exists K in 0..4 { N <= K } };").unwrap();
        assert!(!program.invariants[0].expr.iter().any(|t| t.is(super::MACRO)));
        refused("forall Msg::Stop in 0..3 { true }", "needs `sent`, `received` or `waiting`");
    }

    #[test]
    fn a_function_of_the_same_name_is_still_called() {
        let program = read("const MOST: u64 = 3;\nfn sent(n: u64) -> bool { n < 4 }\ninvariant c: sent(MOST);").unwrap();
        assert!(super::asked(&program.invariants[0].expr).is_empty());
    }

    #[test]
    fn a_wrong_claim_about_messages_is_named() {
        refused("!behind(Msg::Stop, Msg::Vote to counter)", "has none");
        refused("!behind(Msg::Stop, Msg::Halt to voter[0])", "no variant");
        refused("!behind(Msg::Stop, Msg::Vote { yes: true, .. } to voter[0])", "without their fields");
        refused("sent(Msg::Go { .. })", "no variant `Go`");
        refused("sent(Msg::Vote { round: 1, .. })", "no field `round`");
        refused("sent(Msg::Vote { ballot: 1 })", "leaves out `yes`");
        refused("sent(Other::Vote { .. })", "not the message type of a mailbox");
        refused("sent(Msg::Stop to nobody)", "not a process");
        refused("sent(Msg::Stop to counter[0])", "without an index");
        refused("received(Msg::Vote { .. } from voter[0] to counter)", "does not say");
        refused("sent(Msg::Stop, 1)", "takes one message");
        refused("forall Msg::Stop to voter[0] in sent { true }", "bind a name");
        refused("forall Msg::Stop in 0..2 { true }", "needs `sent`, `received` or `waiting`");
    }
}
