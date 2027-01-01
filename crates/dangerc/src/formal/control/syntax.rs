//! The Rust expressions a model step may evaluate, parsed from tokens.

use std::cell::RefCell;
use std::collections::HashMap;
use std::hash::{DefaultHasher, Hash as _, Hasher as _};
use std::rc::Rc;

use crate::lexer::{Kind, Token};

#[derive(Clone, Debug)]
pub struct Expr {
    pub line: u32,
    pub kind: Box<ExprKind>,
}

#[derive(Clone, Debug)]
pub struct Block {
    pub stmts: Vec<Item>,
    pub value: Option<Expr>,
}

#[derive(Clone, Debug)]
pub enum Item {
    Let { line: u32, name: String, mutable: bool, ty: Option<Vec<Token>>, value: Option<Expr> },
    /// `let PATTERN = VALUE;`, where the pattern is not one name.
    Unpack { line: u32, pattern: Pattern, ty: Option<Vec<Token>>, value: Expr },
    Expr(Expr),
}

#[derive(Clone, Debug)]
pub enum Pattern {
    Any,
    Bind(String),
    Int(i128),
    Bool(bool),
    Variant(String, Option<Box<Pattern>>),
    /// A declared struct or enum variant: the fields by name or position that the pattern reads.
    Path(String, Vec<(String, Pattern)>),
    Tuple(Vec<Pattern>),
    Or(Vec<Pattern>),
}

/// The `&mut` of [`ExprKind::Unary`].
pub const MUTABLY: char = 'm';

#[derive(Clone, Debug)]
pub struct LoopClause {
    pub line: u32,
    pub text: String,
    pub expr: Expr,
}

#[derive(Clone, Debug, Default)]
pub struct LoopSpec {
    pub inferred: bool,
    pub invariants: Vec<LoopClause>,
    pub decreases: Vec<LoopClause>,
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Int(i128, Option<String>),
    Bool(bool),
    /// A string literal, which only names a statement: `p.at("store x = 1")`.
    Text(String),
    Name(String),
    Unary(char, Expr),
    Binary(String, Expr, Expr),
    Assign(String, Expr, Expr),
    Cast(Expr, String),
    Call(String, Vec<Expr>),
    Method(Expr, String, Vec<Expr>),
    Field(Expr, String),
    Index(Expr, Expr),
    If(Expr, Block, Option<Expr>),
    Match(Expr, Vec<(Pattern, Option<Expr>, Expr)>),
    Block(Block),
    Array(Vec<Expr>),
    Repeat(Expr, Expr),
    Tuple(Vec<Expr>),
    Struct(String, Vec<(String, Expr)>),
    Range(Expr, Expr, bool),
    Closure(String, Expr),
    /// A closure whose parameter is a pattern.
    Lambda(Pattern, Expr),
    For(String, Expr, Block, LoopSpec),
    While(Expr, Block, LoopSpec),
    Loop(Block, LoopSpec),
    Break,
    Continue,
    Return(Option<Expr>),
    Macro(String, Vec<Token>),
}

pub struct Refusal {
    pub line: u32,
    pub what: String,
}

pub type Result<X> = std::result::Result<X, Refusal>;

pub fn refuse<X>(line: u32, what: impl Into<String>) -> Result<X> {
    Err(Refusal { line, what: what.into() })
}

pub struct Parser<'a> {
    tokens: &'a [Token],
    at: usize,
    line: u32,
}

const LEVELS: &[&[&str]] = &[
    &["||"],
    &["&&"],
    &["==", "!=", "<", ">", "<=", ">="],
    &["|"],
    &["^"],
    &["&"],
    &["<<", ">>"],
    &["+", "-"],
    &["*", "/", "%"],
];

/// What was parsed lately. A proof evaluates the same claims at every step, tens of thousands of
/// times, and takes longer to parse one than to evaluate it.
pub(super) struct Parsed<X>(HashMap<u64, Vec<Known<X>>>);

/// Tokens, their line, and what they say.
type Known<X> = (Vec<Token>, u32, Rc<X>);

const PARSED: usize = 4096;

impl<X> Parsed<X> {
    pub(super) fn new() -> Self {
        Parsed(HashMap::new())
    }

    pub(super) fn get(&mut self, tokens: &[Token], line: u32, parse: fn(&[Token], u32) -> Result<X>) -> Result<Rc<X>> {
        let mut hasher = DefaultHasher::new();
        (tokens.len(), line).hash(&mut hasher);
        tokens.iter().for_each(|t| t.text.hash(&mut hasher));
        let hash = hasher.finish();
        let same = |a: &[Token]| a.len() == tokens.len() && a.iter().zip(tokens).all(|(a, b)| a.line == b.line && a.kind == b.kind && a.text == b.text);
        if let Some((.., found)) = self.0.get(&hash).and_then(|all| all.iter().find(|(t, l, _)| *l == line && same(t))) {
            return Ok(found.clone());
        }
        let new = Rc::new(parse(tokens, line)?);
        if self.0.len() >= PARSED {
            self.0.clear();
        }
        self.0.entry(hash).or_default().push((tokens.to_vec(), line, new.clone()));
        Ok(new)
    }
}

thread_local! {
    static EXPRESSIONS: RefCell<Parsed<Expr>> = RefCell::new(Parsed::new());
    static STATEMENTS: RefCell<Parsed<Block>> = RefCell::new(Parsed::new());
    static PATTERNS: RefCell<Parsed<Pattern>> = RefCell::new(Parsed::new());
}

/// [`expression`], parsed once.
pub fn known_expression(tokens: &[Token], line: u32) -> Result<Rc<Expr>> {
    EXPRESSIONS.with(|all| all.borrow_mut().get(tokens, line, expression))
}

/// [`statements`], parsed once.
pub fn known_statements(tokens: &[Token], line: u32) -> Result<Rc<Block>> {
    STATEMENTS.with(|all| all.borrow_mut().get(tokens, line, statements))
}

/// Message pattern parsed once per thread.
pub fn known_message_pattern(tokens: &[Token], line: u32) -> Result<Rc<Pattern>> {
    PATTERNS.with(|all| all.borrow_mut().get(tokens, line, |tokens, line| Parser::new(tokens, line).message_pattern()))
}

pub fn expression(tokens: &[Token], line: u32) -> Result<Expr> {
    let mut p = Parser::new(tokens, line);
    let e = p.expr(true)?;
    p.finish()?;
    Ok(e)
}

pub fn statements(tokens: &[Token], line: u32) -> Result<Block> {
    let mut p = Parser::new(tokens, line);
    let b = p.items()?;
    p.finish()?;
    Ok(b)
}

/// What the string or byte-string literal `text` spells (`".."`, `b".."`, `r#".."#`, `br#".."#`).
pub fn quoted(text: &str) -> Option<String> {
    let body = text.strip_prefix('b').unwrap_or(text);
    if let Some(raw) = body.strip_prefix('r') {
        let hashes = raw.bytes().take_while(|&b| b == b'#').count();
        let rest = raw.get(hashes..)?.strip_prefix('"')?;
        let end = rest.len().checked_sub(1 + hashes)?;
        if rest.as_bytes()[end] == b'"' && rest.as_bytes()[end + 1..].iter().all(|&b| b == b'#') {
            return Some(rest[..end].to_owned());
        }
        return None;
    }
    let inside = body.strip_prefix('"')?.strip_suffix('"')?;
    let mut out = String::new();
    let mut chars = inside.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next()? {
                'n' => out.push('\n'),
                'r' => out.push('\r'),
                't' => out.push('\t'),
                '0' => out.push('\0'),
                '\\' => out.push('\\'),
                '"' => out.push('"'),
                '\'' => out.push('\''),
                'x' => {
                    let hi = chars.next()?.to_digit(16)?;
                    let lo = chars.next()?.to_digit(16)?;
                    out.push(((hi << 4) | lo) as u8 as char);
                }
                other => out.push(other),
            }
        } else {
            out.push(c);
        }
    }
    Some(out)
}

fn byte_char(text: &str) -> Option<u8> {
    let inside = text.strip_prefix("b'")?.strip_suffix('\'')?;
    let mut chars = inside.chars();
    let c = chars.next()?;
    let b = if c == '\\' {
        match chars.next()? {
            'n' => b'\n',
            'r' => b'\r',
            't' => b'\t',
            '0' => b'\0',
            '\\' => b'\\',
            '\'' => b'\'',
            '"' => b'"',
            'x' => {
                let hi = chars.next()?.to_digit(16)?;
                let lo = chars.next()?.to_digit(16)?;
                ((hi << 4) | lo) as u8
            }
            other if other.is_ascii() => other as u8,
            _ => return None,
        }
    } else if c.is_ascii() {
        c as u8
    } else {
        return None;
    };
    chars.next().is_none().then_some(b)
}

pub fn number(text: &str) -> Option<(i128, Option<String>)> {
    let clean = text.replace('_', "");
    let (body, suffix) = ["usize", "isize", "u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64", "i128"]
        .iter()
        .find(|s| clean.ends_with(**s) && !(clean.starts_with("0x") && !s.starts_with(['u', 'i'])))
        .map_or((clean.as_str(), None), |s| (&clean[..clean.len() - s.len()], Some((*s).to_owned())));
    let value = if let Some(hex) = body.strip_prefix("0x") {
        i128::from_str_radix(hex, 16)
    } else if let Some(bits) = body.strip_prefix("0b") {
        i128::from_str_radix(bits, 2)
    } else if let Some(octal) = body.strip_prefix("0o") {
        i128::from_str_radix(octal, 8)
    } else {
        body.parse()
    };
    value.ok().map(|v| (v, suffix))
}

impl<'a> Parser<'a> {
    pub fn new(tokens: &'a [Token], line: u32) -> Self {
        Parser { tokens, at: 0, line }
    }

    fn peek(&self) -> &str {
        self.nth(0)
    }

    fn nth(&self, n: usize) -> &str {
        match self.tokens.get(self.at + n) {
            Some(t) if t.kind != Kind::Literal => &t.text,
            _ => "",
        }
    }

    fn here(&self) -> u32 {
        self.tokens.get(self.at).or(self.tokens.last()).map_or(self.line, |t| t.line)
    }

    fn eat(&mut self, text: &str) -> bool {
        let hit = self.peek() == text;
        self.at += usize::from(hit);
        hit
    }

    fn expect(&mut self, text: &str) -> Result<()> {
        if self.eat(text) {
            return Ok(());
        }
        let found = self.tokens.get(self.at).map_or("the end", |t| t.text.as_str());
        refuse(self.here(), format!("unsupported syntax: expected `{text}`, found `{found}`"))
    }

    fn finish(&self) -> Result<()> {
        match self.tokens.get(self.at) {
            None => Ok(()),
            Some(t) => refuse(t.line, format!("unsupported syntax at `{}`", t.text)),
        }
    }

    fn ident(&mut self) -> Result<String> {
        match self.tokens.get(self.at) {
            Some(t) if t.is_ident() => {
                self.at += 1;
                Ok(t.text.clone())
            }
            _ => refuse(self.here(), "unsupported syntax: expected a name"),
        }
    }

    fn make(&self, line: u32, kind: ExprKind) -> Expr {
        Expr { line, kind: Box::new(kind) }
    }

    /// The tokens up to `stop` outside brackets, which stays unread.
    pub fn until(&mut self, stops: &[&str]) -> Vec<Token> {
        let start = self.at;
        let mut depth = 0i32;
        while let Some(t) = self.tokens.get(self.at) {
            let text = if t.kind == Kind::Literal { "" } else { t.text.as_str() };
            if depth == 0 && stops.contains(&text) {
                break;
            }
            match text {
                "(" | "[" | "{" | "<" => depth += 1,
                ")" | "]" | "}" | ">" => depth -= 1,
                _ => {}
            }
            self.at += 1;
        }
        self.tokens[start..self.at].to_vec()
    }

    fn block(&mut self) -> Result<Block> {
        self.expect("{")?;
        let b = self.items()?;
        self.expect("}")?;
        Ok(b)
    }

    fn items(&mut self) -> Result<Block> {
        let mut stmts = Vec::new();
        while self.at < self.tokens.len() && self.peek() != "}" {
            let line = self.here();
            if self.eat(";") {
                continue;
            }
            if self.eat("const") {
                let name = self.ident()?;
                self.expect(":")?;
                let ty = Some(self.until(&["=", ";"]));
                self.expect("=")?;
                let value = Some(self.expr(true)?);
                self.expect(";")?;
                stmts.push(Item::Let { line, name, mutable: false, ty, value });
                continue;
            }
            if self.eat("let") {
                let mutable = self.eat("mut");
                if self.nth(1) == "::" || !self.tokens.get(self.at).is_some_and(Token::is_ident) {
                    let pattern = self.single_pattern()?;
                    let ty = if self.eat(":") { Some(self.until(&["=", ";"])) } else { None };
                    self.expect("=")?;
                    let value = self.expr(true)?;
                    self.expect(";")?;
                    stmts.push(Item::Unpack { line, pattern, ty, value });
                    continue;
                }
                let name = self.ident()?;
                let ty = if self.eat(":") { Some(self.until(&["=", ";"])) } else { None };
                let value = if self.eat("=") { Some(self.expr(true)?) } else { None };
                self.expect(";")?;
                stmts.push(Item::Let { line, name, mutable, ty, value });
                continue;
            }
            if self.peek() == "#" && self.nth(1) == "[" {
                // A `#[cfg(..)]` above a statement folds here: the condition is fixed by the
                // build the proof reads the file for, so the statement either stands for the
                // proof or is not part of the model at all.
                match self.statement_cfg()? {
                    Some(false) => {
                        self.skip_the_statement()?;
                        continue;
                    }
                    _ => {}
                }
            }
            let blockish = matches!(self.peek(), "if" | "match" | "for" | "while" | "loop" | "unsafe" | "{" | "#");
            let e = if blockish { self.primary(true)? } else { self.expr(true)? };
            let ends = self.at >= self.tokens.len() || self.peek() == "}";
            if ends {
                return Ok(Block { stmts, value: Some(e) });
            }
            if !self.eat(";") && !blockish {
                return refuse(self.here(), format!("unsupported syntax at `{}`", self.peek()));
            }
            stmts.push(Item::Expr(e));
        }
        Ok(Block { stmts, value: None })
    }

    /// The `#[cfg(..)]` attribute where a statement sits: whether the build the proof reads the
    /// file for keeps it (`true`), leaves it out (`false`), or it says nothing of that (`None`).
    /// `cfg_attr(..)` rides the same value for its plain part; a `#[test]` or rustc-only attribute
    /// the model carries alongside is read as none.
    /// The attribute where a statement sits, resolved against the build the proof reads the file
    /// for: `true` when the statement stays, `false` when the file leaves it out under that
    /// condition, and `None` when what follows says nothing of the kind. The reader takes
    /// `#[cfg(..)]`, the plain part of `#[cfg_attr(..)]`, and the attributes that say nothing a
    /// proof reads (`inline`, `allow`).
    fn statement_cfg(&mut self) -> Result<Option<bool>> {
        while self.peek() == "#" && self.nth(1) == "[" {
            // What the attribute says decides. The loop attributes the reader speaks stay for the
            // path that reads them; an attribute whose tokens the proof never reads is consumed.
            let first = self.at + 2;
            let Some(own) = self.tokens.get(first) else { return refuse(self.here(), "an attribute ends early") };
            if matches!(own.text.as_str(), "invariant" | "decreases") {
                return Ok(None);
            }
            let start = self.here();
            self.at += 2;
            let attr = self.ident()?;
            if !matches!(attr.as_str(), "cfg" | "cfg_attr" | "inline" | "allow") {
                return refuse(start, format!("unsupported attribute `#[{attr}(..)]` inside a function body"));
            }
            if !self.eat("(") {
                continue;
            }
            let inner = self.until_group()?;
            if !self.eat(")") {
                return refuse(start, "an attribute ends early");
            }
            self.expect("]")?;
            let condition = if attr == "cfg" {
                inner
            } else if attr == "cfg_attr" {
                let tokens = crate::lexer::lex(&inner).map_err(|_| Refusal { line: start, what: inner.clone() })?;
                match crate::sugar::split_top(&tokens, ",").into_iter().next() {
                    Some(first) if !first.is_empty() => crate::lexer::render(&first),
                    _ => return refuse(start, "a `cfg_attr(..)` without a condition"),
                }
            } else {
                continue;
            };
            let tokens = crate::cargo::Tokens::lex(&condition).map_err(|why| Refusal { line: start, what: format!("a `cfg` condition the checker cannot read: {why}") })?;
            let cfg = crate::cargo::cfg::Cfg { target_arch: std::env::consts::ARCH.to_owned(), ..crate::cargo::cfg::Cfg::default() };
            let Some(value) = cfg.holds(&tokens, 0, tokens.len()).ok() else {
                return refuse(start, format!("a `cfg` condition the checker cannot fix: `{condition}`"));
            };
            return Ok(Some(value));
        }
        Ok(None)
    }

    /// The balanced `(..)` group of an attribute, as the text it plays.
    fn until_group(&mut self) -> Result<String> {
        let mut depth = 1usize;
        let first = self.at;
        while depth > 0 {
            match self.tokens.get(self.at) {
                Some(t) if matches!(t.text.as_str(), "(" | "{" | "[") => depth += 1,
                Some(t) if matches!(t.text.as_str(), ")" | "}" | "]") => depth -= 1,
                Some(_) => {}
                None => return refuse(self.here(), "an attribute ends early"),
            }
            if depth > 0 {
                self.at += 1;
            }
        }
        let inner = self.tokens[first..self.at].to_vec();
        Ok(crate::lexer::render(&inner))
    }

    /// The statement a false condition left behind: tokens the model carries but the proof does
    /// not read. A `let` runs to its `;`; an `if`, `match`, `for`, `while`, `loop`, plain `{..}`
    /// or `unsafe { .. }` statement runs out at the `}` of the block that opens it, and an `else`
    /// after that block keeps the same statement going.
    fn skip_the_statement(&mut self) -> Result<()> {
        let mut depth = 0usize;
        let mut block = None;
        loop {
            match self.tokens.get(self.at) {
                Some(t) if t.text == ";" && block.is_none() && depth == 0 => {
                    self.at += 1;
                    return Ok(());
                }
                Some(t) if matches!(t.text.as_str(), "(" | "[" | "{") => {
                    depth += 1;
                    if depth == 1 && t.text == "{" && block.is_none() {
                        block = Some(true);
                    }
                    self.at += 1;
                }
                Some(t) if matches!(t.text.as_str(), ")" | "]" | "}") => {
                    if depth == 0 {
                        return refuse(self.here(), "a statement a condition left out");
                    }
                    depth -= 1;
                    self.at += 1;
                    if depth == 0 && block == Some(true) {
                        if self.peek() == "else" {
                            continue;
                        }
                        return Ok(());
                    }
                }
                Some(_) => {
                    self.at += 1;
                }
                None => return Ok(()),
            }
        }
    }

    fn expr(&mut self, structs: bool) -> Result<Expr> {
        let line = self.here();
        if self.eat("|") {
            let by_ref = usize::from(self.peek() == "&");
            if !(self.tokens.get(self.at + by_ref).is_some_and(Token::is_ident) && self.nth(by_ref + 1) == "|") {
                let pattern = self.single_pattern()?;
                self.expect("|")?;
                let body = self.expr(true)?;
                return Ok(self.make(line, ExprKind::Lambda(pattern, body)));
            }
            self.eat("&");
            let name = self.ident()?;
            self.expect("|")?;
            let body = self.expr(true)?;
            return Ok(self.make(line, ExprKind::Closure(name, body)));
        }
        if self.eat("return") {
            let value = if matches!(self.peek(), ";" | "}") || self.at >= self.tokens.len() { None } else { Some(self.expr(structs)?) };
            return Ok(self.make(line, ExprKind::Return(value)));
        }
        let left = self.binary(0, structs)?;
        for op in ["=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="] {
            if self.eat(op) {
                let right = self.expr(structs)?;
                return Ok(self.make(line, ExprKind::Assign(op.trim_end_matches('=').to_owned(), left, right)));
            }
        }
        for (op, inclusive) in [("..", false), ("..=", true)] {
            if self.eat(op) {
                // A range whose end is not written, as `data[d..]` names in an index: what is left
                // after `..` says a value, so ending it there is what those tokens mean.
                let ends = matches!(self.peek(), "]" | ")" | "," | ";");
                let right = if ends {
                    self.make(line, ExprKind::Tuple(Vec::new()))
                } else {
                    self.binary(0, structs)?
                };
                return Ok(self.make(line, ExprKind::Range(left, right, inclusive)));
            }
        }
        Ok(left)
    }

    fn binary(&mut self, level: usize, structs: bool) -> Result<Expr> {
        if level == LEVELS.len() {
            return self.cast(structs);
        }
        let mut left = self.binary(level + 1, structs)?;
        loop {
            let op = self.peek().to_owned();
            if !LEVELS[level].contains(&op.as_str()) {
                return Ok(left);
            }
            let line = self.here();
            self.at += 1;
            let right = self.binary(level + 1, structs)?;
            left = self.make(line, ExprKind::Binary(op, left, right));
        }
    }

    fn cast(&mut self, structs: bool) -> Result<Expr> {
        let mut e = self.unary(structs)?;
        while self.eat("as") {
            let line = self.here();
            let ty = self.ident()?;
            e = self.make(line, ExprKind::Cast(e, ty));
        }
        Ok(e)
    }

    fn unary(&mut self, structs: bool) -> Result<Expr> {
        let line = self.here();
        for op in ["!", "-", "*"] {
            if self.eat(op) {
                let e = self.unary(structs)?;
                return Ok(self.make(line, ExprKind::Unary(op.chars().next().unwrap(), e)));
            }
        }
        if self.eat("&") {
            let op = if self.eat("mut") { MUTABLY } else { '&' };
            let e = self.unary(structs)?;
            return Ok(self.make(line, ExprKind::Unary(op, e)));
        }
        let e = self.primary(structs)?;
        self.postfix(e)
    }

    fn postfix(&mut self, mut e: Expr) -> Result<Expr> {
        loop {
            let line = self.here();
            if self.eat(".") {
                let mut name = match self.tokens.get(self.at) {
                    Some(t) if t.is_ident() || t.kind == Kind::Literal => t.text.clone(),
                    _ => return refuse(line, "unsupported syntax after `.`"),
                };
                self.at += 1;
                if self.peek() == "::" {
                    let ty = match self.tokens.get(self.at..self.at + 4) {
                        Some([_, open, ty, close]) if name == "sum" && open.is("<") && close.is(">") => ty.text.clone(),
                        _ => return refuse(line, format!("the generic call `.{name}::<..>`")),
                    };
                    self.at += 4;
                    name = format!("sum::{ty}");
                }
                e = if self.eat("(") {
                    let args = self.list(")")?;
                    self.make(line, ExprKind::Method(e, name, args))
                } else {
                    self.make(line, ExprKind::Field(e, name))
                };
            } else if self.eat("[") {
                let index = self.expr(true)?;
                self.expect("]")?;
                e = self.make(line, ExprKind::Index(e, index));
            } else {
                return Ok(e);
            }
        }
    }

    fn list(&mut self, close: &str) -> Result<Vec<Expr>> {
        let mut out = Vec::new();
        while !self.eat(close) {
            out.push(self.expr(true)?);
            if !self.eat(",") {
                self.expect(close)?;
                break;
            }
        }
        Ok(out)
    }

    fn primary(&mut self, structs: bool) -> Result<Expr> {
        let line = self.here();
        let Some(t) = self.tokens.get(self.at) else { return refuse(line, "an expression ends early") };
        if self.peek() == ".." || self.peek() == "..=" {
            // A range with no start, as `data[..d]` names in an index.
            let inclusive = self.peek() == "..=";
            self.at += 1;
            let ends = matches!(self.peek(), "]" | ")" | "," | ";");
            let right = if ends {
                self.make(line, ExprKind::Tuple(Vec::new()))
            } else {
                self.binary(0, structs)?
            };
            let left = self.make(line, ExprKind::Tuple(Vec::new()));
            return Ok(self.make(line, ExprKind::Range(left, right, inclusive)));
        }
        if t.kind == Kind::Literal {
            self.at += 1;
            if let Some(text) = quoted(&t.text) {
                return Ok(self.make(line, ExprKind::Text(text)));
            }
            if let Some(b) = byte_char(&t.text) {
                return Ok(self.make(line, ExprKind::Int(i128::from(b), Some("u8".to_owned()))));
            }
            return match number(&t.text) {
                Some((v, suffix)) => Ok(self.make(line, ExprKind::Int(v, suffix))),
                None => refuse(line, format!("the literal `{}`", t.text)),
            };
        }
        if self.eat("(") {
            let mut parts = Vec::new();
            let mut tuple = false;
            while !self.eat(")") {
                parts.push(self.expr(true)?);
                if self.eat(",") {
                    tuple = true;
                } else {
                    self.expect(")")?;
                    break;
                }
            }
            if parts.len() == 1 && !tuple {
                return Ok(parts.remove(0));
            }
            return Ok(self.make(line, ExprKind::Tuple(parts)));
        }
        if self.eat("[") {
            if self.eat("]") {
                return Ok(self.make(line, ExprKind::Array(Vec::new())));
            }
            let first = self.expr(true)?;
            if self.eat(";") {
                let count = self.expr(true)?;
                self.expect("]")?;
                return Ok(self.make(line, ExprKind::Repeat(first, count)));
            }
            let mut parts = vec![first];
            if self.eat(",") {
                parts.extend(self.list("]")?);
            } else {
                self.expect("]")?;
            }
            return Ok(self.make(line, ExprKind::Array(parts)));
        }
        if self.peek() == "{" {
            let b = self.block()?;
            return Ok(self.make(line, ExprKind::Block(b)));
        }
        if self.peek() == "#" && self.nth(1) == "[" {
            let mut spec = LoopSpec::default();
            while self.peek() == "#" && self.nth(1) == "[" {
                let attr_line = self.here();
                self.at += 2;
                let attr = self.ident()?;
                if !matches!(attr.as_str(), "invariant" | "decreases") {
                    return refuse(attr_line, format!("unsupported attribute `#[{attr}(..)]` inside a function body"));
                }
                self.expect("(")?;
                let expr_start = self.at;
                let expr = self.expr(true)?;
                let text = crate::lexer::render(&self.tokens[expr_start..self.at]);
                self.expect(")")?;
                self.expect("]")?;
                let clause = LoopClause { line: attr_line, text, expr };
                if attr == "invariant" {
                    spec.invariants.push(clause);
                } else {
                    spec.decreases.push(clause);
                }
            }
            let loop_line = self.here();
            if self.eat("while") {
                if self.peek() == "let" {
                    return refuse(loop_line, "`while let`");
                }
                let cond = self.expr(false)?;
                let body = self.block()?;
                return Ok(self.make(loop_line, ExprKind::While(cond, body, spec)));
            }
            if self.eat("loop") {
                let body = self.block()?;
                return Ok(self.make(loop_line, ExprKind::Loop(body, spec)));
            }
            if self.eat("for") {
                let var = self.ident()?;
                self.expect("in")?;
                let range = self.expr(false)?;
                let body = self.block()?;
                return Ok(self.make(loop_line, ExprKind::For(var, range, body, spec)));
            }
            return refuse(loop_line, "`#[invariant(..)]` and `#[decreases(..)]` may only be placed on `while`, `loop`, or `for`");
        }
        if !t.is_ident() {
            return refuse(line, format!("unsupported syntax at `{}`", t.text));
        }
        let mut name = self.ident()?;
        match name.as_str() {
            "true" | "false" => return Ok(self.make(line, ExprKind::Bool(name == "true"))),
            "break" | "continue" => {
                if !matches!(self.peek(), ";" | "}" | ",") && self.at < self.tokens.len() {
                    return refuse(line, format!("`{name}` with a label or value"));
                }
                return Ok(self.make(line, if name == "break" { ExprKind::Break } else { ExprKind::Continue }));
            }
            "if" => {
                if self.peek() == "let" {
                    return refuse(line, "`if let`");
                }
                let cond = self.expr(false)?;
                let then = self.block()?;
                let otherwise = if self.eat("else") {
                    let line = self.here();
                    Some(if self.peek() == "if" {
                        self.primary(structs)?
                    } else {
                        let b = self.block()?;
                        self.make(line, ExprKind::Block(b))
                    })
                } else {
                    None
                };
                return Ok(self.make(line, ExprKind::If(cond, then, otherwise)));
            }
            "match" => {
                let on = self.expr(false)?;
                self.expect("{")?;
                let mut arms = Vec::new();
                while !self.eat("}") {
                    let pattern = self.pattern()?;
                    let guard = if self.eat("if") { Some(self.expr(true)?) } else { None };
                    self.expect("=>")?;
                    let body = self.expr(true)?;
                    self.eat(",");
                    arms.push((pattern, guard, body));
                }
                return Ok(self.make(line, ExprKind::Match(on, arms)));
            }
            "while" => {
                if self.peek() == "let" {
                    return refuse(line, "`while let`");
                }
                let cond = self.expr(false)?;
                let body = self.block()?;
                return Ok(self.make(line, ExprKind::While(cond, body, LoopSpec::default())));
            }
            "loop" => {
                let body = self.block()?;
                return Ok(self.make(line, ExprKind::Loop(body, LoopSpec::default())));
            }
            "for" => {
                let var = self.ident()?;
                self.expect("in")?;
                let range = self.expr(false)?;
                let body = self.block()?;
                return Ok(self.make(line, ExprKind::For(var, range, body, LoopSpec::default())));
            }
            "move" | "async" | "let" => return refuse(line, format!("`{name}`")),
            "unsafe" => {
                // A block the model marks unsafe reads as the block it wraps: what the pointer
                // reads through it lands on the array that made it, as the scoped reader says.
                if self.peek() == "{" {
                    let b = self.block()?;
                    return Ok(self.make(line, ExprKind::Block(b)));
                }
                return refuse(line, format!("`{name}`"));
            }
            _ => {}
        }
        while self.eat("::") {
            if self.peek() == "<" {
                let last = name.rsplit("::").next().unwrap_or(&name);
                if last == "Vec" {
                    let mut depth = 0i32;
                    let start = self.at;
                    while let Some(t) = self.tokens.get(self.at) {
                        if t.is("<") {
                            depth += 1;
                        } else if t.is(">") {
                            depth -= 1;
                            if depth == 0 {
                                self.at += 1;
                                break;
                            }
                        } else if t.is(">>") {
                            depth -= 2;
                            if depth <= 0 {
                                self.at += 1;
                                break;
                            }
                        }
                        self.at += 1;
                    }
                    let generic = crate::lexer::render(&self.tokens[start..self.at]);
                    name = format!("{name}::{generic}");
                    continue;
                }
                return refuse(line, format!("the generic path `{name}::<..>`"));
            }
            name = format!("{name}::{}", self.ident()?);
        }
        if self.peek() == "!" && matches!(self.nth(1), "(" | "[" | "{") {
            self.at += 2;
            let mut depth = 1;
            let start = self.at;
            while depth > 0 {
                match self.tokens.get(self.at) {
                    None => return refuse(line, "an unclosed macro call"),
                    Some(t) if t.kind == Kind::Literal => {}
                    Some(t) => match t.text.as_str() {
                        "(" | "[" | "{" => depth += 1,
                        ")" | "]" | "}" => depth -= 1,
                        _ => {}
                    },
                }
                self.at += 1;
            }
            let body = self.tokens[start..self.at - 1].to_vec();
            return Ok(self.make(line, ExprKind::Macro(name, body)));
        }
        if self.eat("(") {
            let args = self.list(")")?;
            return Ok(self.make(line, ExprKind::Call(name, args)));
        }
        let last = name.rsplit("::").next().unwrap_or(&name);
        // The struct of a spec's variables (src/parser/effects.rs) is a type too.
        let is_type = last.chars().next().is_some_and(char::is_uppercase)
            || last.starts_with("__dg_spec_")
            || last
                .strip_prefix("__dg_contract_")
                .and_then(|s| s.rsplit("__").next())
                .is_some_and(|s| s.chars().next().is_some_and(char::is_uppercase));
        if structs && self.peek() == "{" && is_type {
            self.at += 1;
            let mut fields = Vec::new();
            while !self.eat("}") {
                let line = self.here();
                let field = self.ident()?;
                let value = if self.eat(":") { self.expr(true)? } else { self.make(line, ExprKind::Name(field.clone())) };
                fields.push((field, value));
                self.eat(",");
            }
            return Ok(self.make(line, ExprKind::Struct(name, fields)));
        }
        Ok(self.make(line, ExprKind::Name(name)))
    }

    fn pattern(&mut self) -> Result<Pattern> {
        let first = self.single_pattern()?;
        if self.peek() != "|" {
            return Ok(first);
        }
        let mut all = vec![first];
        while self.eat("|") {
            all.push(self.single_pattern()?);
        }
        Ok(Pattern::Or(all))
    }

    /// A pattern for a message, up to the end or `from`.
    pub fn message_pattern(&mut self) -> Result<Pattern> {
        self.pattern()
    }

    fn path_pattern(&mut self, mut name: String) -> Result<Pattern> {
        while self.eat("::") {
            name = format!("{name}::{}", self.ident()?);
        }
        let mut fields = Vec::new();
        if self.eat("(") {
            while !self.eat(")") {
                if self.eat("..") {
                    self.expect(")")?;
                    break;
                }
                fields.push((fields.len().to_string(), self.pattern()?));
                self.eat(",");
            }
        } else if self.eat("{") {
            while !self.eat("}") {
                if self.eat("..") {
                    self.expect("}")?;
                    break;
                }
                let field = self.ident()?;
                let pattern = if self.eat(":") { self.pattern()? } else { Pattern::Bind(field.clone()) };
                fields.push((field, pattern));
                self.eat(",");
            }
        }
        Ok(Pattern::Path(name, fields))
    }

    fn single_pattern(&mut self) -> Result<Pattern> {
        let line = self.here();
        let Some(t) = self.tokens.get(self.at) else { return refuse(line, "a pattern ends early") };
        self.at += 1;
        if t.kind == Kind::Literal {
            return match number(&t.text) {
                Some((v, _)) if !matches!(self.peek(), ".." | "..=" | "...") => Ok(Pattern::Int(v)),
                _ => refuse(line, format!("the pattern `{}`", t.text)),
            };
        }
        match t.text.as_str() {
            "&" | "ref" => return self.single_pattern(),
            "_" => return Ok(Pattern::Any),
            "true" => return Ok(Pattern::Bool(true)),
            "false" => return Ok(Pattern::Bool(false)),
            "(" => {
                let mut parts = Vec::new();
                while !self.eat(")") {
                    parts.push(self.pattern()?);
                    self.eat(",");
                }
                return Ok(Pattern::Tuple(parts));
            }
            _ => {}
        }
        if t.is_ident() && matches!(t.text.as_str(), "Some" | "Ok" | "Err") {
            self.expect("(")?;
            let inner = self.pattern()?;
            self.expect(")")?;
            return Ok(Pattern::Variant(t.text.clone(), Some(Box::new(inner))));
        }
        if t.is("None") {
            return Ok(Pattern::Variant("None".into(), None));
        }
        if t.is_ident() && (self.peek() == "::" || (self.peek() == "{" && t.text.starts_with(char::is_uppercase))) {
            return self.path_pattern(t.text.clone());
        }
        let plain = t.is_ident() && t.text.chars().next().is_some_and(|c| c.is_lowercase() || c == '_');
        if t.is("mut") && self.tokens.get(self.at).is_some_and(Token::is_ident) {
            return self.single_pattern();
        }
        if plain && matches!(self.peek(), "=>" | "if" | ")" | "," | "|" | "}" | "=" | ":" | "from" | "") {
            return Ok(Pattern::Bind(t.text.clone()));
        }
        refuse(line, format!("the pattern at `{}`", t.text))
    }
}
