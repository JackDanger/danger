//! Reads the Rust of a generated checker. What it does not know is an error, never a guess.

use crate::lexer::{Kind, Token};

pub type Read<T> = Result<T, String>;

#[derive(Clone, Debug, PartialEq)]
pub enum Type {
    /// A name with its generics: `u64`, `Vec<u8>`, `danger_rt::Pid<Msg>`. Only the last part of a path is kept.
    Named(String, Vec<Type>),
    Tuple(Vec<Type>),
    /// With its length as the program writes it, empty for a slice.
    Array(Box<Type>, String),
    Ref(Box<Type>),
    /// Not said, or not understood where it does not matter.
    Unknown,
}

#[derive(Clone, Debug)]
pub enum Pattern {
    Any,
    Bind { name: String, by_ref: bool, inner: Option<Box<Pattern>> },
    Literal(Box<Expr>),
    Range(Option<Box<Expr>>, Option<Box<Expr>>, bool),
    /// A unit variant or a constant.
    Path(Vec<String>),
    Tuple(Vec<Pattern>),
    TupleVariant(Vec<String>, Vec<Pattern>),
    /// Whether `..` ends it does not matter, since rustc has seen the program or will.
    Fields(Vec<String>, Vec<(String, Pattern)>),
    Slice(Vec<Pattern>),
    Rest,
    Or(Vec<Pattern>),
    Ref(Box<Pattern>),
}

impl Pattern {
    /// The patterns without `|` that this one stands for, in the order in which Rust tries them.
    pub fn each_alternative(&self) -> Result<Vec<Pattern>, String> {
        let one = |p: &Pattern, made: &dyn Fn(Box<Pattern>) -> Pattern| -> Result<Vec<Pattern>, String> {
            Ok(p.each_alternative()?.into_iter().map(|p| made(Box::new(p))).collect())
        };
        let all = |parts: &[Pattern], made: &dyn Fn(Vec<Pattern>) -> Pattern| -> Result<Vec<Pattern>, String> {
            let mut out: Vec<Vec<Pattern>> = vec![Vec::new()];
            for part in parts {
                let each = part.each_alternative()?;
                out = out.iter().flat_map(|head| each.iter().map(move |p| head.iter().cloned().chain([p.clone()]).collect())).collect();
                if out.len() > 64 {
                    return Err("a guard on so many alternatives".into());
                }
            }
            Ok(out.into_iter().map(made).collect())
        };
        Ok(match self {
            Pattern::Any | Pattern::Literal(_) | Pattern::Range(..) | Pattern::Path(_) | Pattern::Rest | Pattern::Bind { inner: None, .. } => vec![self.clone()],
            Pattern::Bind { name, by_ref, inner: Some(p) } => one(p, &|p| Pattern::Bind { name: name.clone(), by_ref: *by_ref, inner: Some(p) })?,
            Pattern::Ref(p) => one(p, &Pattern::Ref)?,
            Pattern::Tuple(parts) => all(parts, &Pattern::Tuple)?,
            Pattern::Slice(parts) => all(parts, &Pattern::Slice)?,
            Pattern::TupleVariant(path, parts) => all(parts, &|parts| Pattern::TupleVariant(path.clone(), parts))?,
            Pattern::Fields(path, fields) => {
                let parts: Vec<Pattern> = fields.iter().map(|(_, p)| p.clone()).collect();
                all(&parts, &|parts| Pattern::Fields(path.clone(), fields.iter().map(|(name, _)| name.clone()).zip(parts).collect()))?
            }
            Pattern::Or(parts) => {
                let mut out = Vec::new();
                for p in parts {
                    out.extend(p.each_alternative()?);
                }
                if out.len() > 64 {
                    return Err("a guard on so many alternatives".into());
                }
                out
            }
        })
    }
}

#[derive(Clone, Debug)]
pub struct Arm {
    pub pattern: Pattern,
    pub guard: Option<Expr>,
    pub body: Expr,
}

#[derive(Clone, Debug)]
pub struct Block {
    pub statements: Vec<Statement>,
    pub value: Option<Box<Expr>>,
}

#[derive(Clone, Debug)]
pub enum Statement {
    Let(Pattern, Type, Option<Expr>, Option<Block>),
    Expr(Expr),
}

#[derive(Clone, Debug)]
pub enum Expr {
    Int(u128, Option<String>),
    Bool(bool),
    Text(String),
    Char(char),
    Path(Vec<String>, Vec<Type>),
    /// `<T as Trait>::name` and `Vec::<T>::new`.
    Of(Type, String),
    Struct(Vec<String>, Vec<(String, Expr)>, Option<Box<Expr>>),
    Tuple(Vec<Expr>),
    Array(Vec<Expr>),
    Repeat(Box<Expr>, Box<Expr>),
    /// `array::from_fn` with its length and its function.
    Fill(Box<Expr>, Box<Expr>),
    Not(Box<Expr>),
    Minus(Box<Expr>),
    Deref(Box<Expr>),
    Ref(Box<Expr>),
    Binary(String, Box<Expr>, Box<Expr>),
    Assign(Option<String>, Box<Expr>, Box<Expr>),
    Range(Option<Box<Expr>>, Option<Box<Expr>>, bool),
    Field(Box<Expr>, String),
    Index(Box<Expr>, Box<Expr>),
    Call(Box<Expr>, Vec<Expr>),
    Method(Box<Expr>, String, Vec<Type>, Vec<Expr>),
    Cast(Box<Expr>, Type),
    Block(Option<String>, Block),
    If(Box<Expr>, Block, Option<Box<Expr>>),
    Let(Pattern, Box<Expr>),
    Match(Box<Expr>, Vec<Arm>),
    While(Option<String>, Option<Box<Expr>>, Block),
    For(Option<String>, Pattern, Box<Expr>, Block),
    Break(Option<String>, Option<Box<Expr>>),
    Continue(Option<String>),
    Return(Option<Box<Expr>>),
    Try(Box<Expr>),
    Closure { moves: bool, params: Vec<(Pattern, Type)>, body: Box<Expr> },
    Macro(String, Vec<Expr>),
    Matches(Box<Expr>, Pattern, Option<Box<Expr>>),
}

#[derive(Clone, Debug)]
pub struct Function {
    pub params: Vec<(Pattern, Type)>,
    pub result: Type,
    /// Or why it was not read, which only a run that calls it has to know.
    pub body: Read<Block>,
}

#[derive(Clone, Debug)]
pub enum Fields {
    Unit,
    Tuple(Vec<Type>),
    Named(Vec<(String, Type)>),
}

#[derive(Clone, Debug)]
pub enum Item {
    Struct { name: String, fields: Fields, derives: Vec<String> },
    Enum { name: String, variants: Vec<(String, Fields, Option<i128>, bool)>, derives: Vec<String> },
    Function { name: String, function: Function },
    Impl { of: Option<String>, target: Type, functions: Vec<(String, Function)>, constants: Vec<(String, Type, Expr)> },
    Constant { name: String, ty: Type, value: Expr },
    Module { name: String, items: Vec<Item> },
    /// `use a::b as c;`, once per name.
    Use { from: Vec<String>, name: String },
    Alias { name: String, ty: Type },
}

/// Macros that are expressions and take expressions.
const MACROS: &[&str] = &[
    "format", "format_args", "panic", "unreachable", "assert_eq", "assert_ne", "debug_assert_eq", "todo", "unimplemented", "println", "eprintln",
    "print", "eprint", "write", "writeln", "emit", "ask", "vec", "log", "eventlog",
];

pub struct Parser {
    tokens: Vec<Token>,
    at: usize,
}

type Restricted = bool;

impl Parser {
    pub fn new(tokens: Vec<Token>) -> Self {
        Parser { tokens, at: 0 }
    }

    fn peek(&self) -> &str {
        self.nth(0)
    }

    fn nth(&self, n: usize) -> &str {
        self.tokens.get(self.at + n).filter(|t| t.kind != Kind::Literal).map_or("", |t| t.text.as_str())
    }

    fn kind(&self) -> Option<Kind> {
        self.tokens.get(self.at).map(|t| t.kind)
    }

    fn fail<T>(&self, what: &str) -> Read<T> {
        let near: Vec<&str> = self.tokens[self.at.min(self.tokens.len())..].iter().take(6).map(|t| t.text.as_str()).collect();
        Err(format!("{what} at `{}`", near.join(" ")))
    }

    fn eat(&mut self, text: &str) -> bool {
        let found = self.peek() == text;
        self.at += usize::from(found);
        found
    }

    /// Takes the first character of a token that holds two, as in `Vec<Vec<u8>>`.
    fn eat_part(&mut self, text: &str) -> bool {
        if self.eat(text) {
            return true;
        }
        let Some(rest) = self.peek().strip_prefix(text).filter(|_| matches!(self.peek(), ">>" | "&&" | "||" | ">>=" | ">=")).map(str::to_string) else { return false };
        self.tokens[self.at].text = rest;
        true
    }

    fn expect(&mut self, text: &str) -> Read<()> {
        if self.eat(text) { Ok(()) } else { self.fail(&format!("expected `{text}`")) }
    }

    fn name(&mut self) -> Read<String> {
        if self.kind() != Some(Kind::Ident) {
            return self.fail("expected a name");
        }
        self.at += 1;
        Ok(self.tokens[self.at - 1].text.clone())
    }

    /// Skips a group that opens at the next token.
    fn skip_group(&mut self) -> Read<()> {
        let mut depth = 0;
        while self.at < self.tokens.len() {
            match self.peek() {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => depth -= 1,
                _ => {}
            }
            self.at += 1;
            if depth == 0 {
                return Ok(());
            }
        }
        self.fail("unclosed group")
    }

    /// The names in `#[derive(..)]`, and whether `#[default]` is there. A condition on anything but a
    /// `use` could leave the item out.
    fn attributes(&mut self) -> Read<(Vec<String>, bool)> {
        let (mut derives, mut default) = (Vec::new(), false);
        while self.peek() == "#" {
            self.at += 1;
            self.eat("!");
            let start = self.at;
            self.skip_group()?;
            let words: Vec<&str> = self.tokens[start..self.at].iter().map(|t| t.text.as_str()).collect();
            match words.get(1) {
                Some(&"derive") => derives.extend(words[2..].iter().filter(|w| w.starts_with(char::is_alphabetic)).map(|w| w.to_string())),
                Some(&"default") => default = true,
                Some(&"cfg" | &"cfg_attr" | &"path") if self.peek() != "use" => return self.fail("a condition on an item"),
                _ => {}
            }
        }
        Ok((derives, default))
    }

    pub fn file(&mut self) -> Read<Vec<Item>> {
        let mut items = Vec::new();
        while self.at < self.tokens.len() {
            self.item(&mut items)?;
        }
        Ok(items)
    }

    fn generics(&mut self) -> Read<()> {
        if self.peek() != "<" {
            return Ok(());
        }
        let mut depth = 0i32;
        loop {
            match self.peek() {
                "<" => depth += 1,
                ">" => depth -= 1,
                ">>" => depth -= 2,
                "" if self.at >= self.tokens.len() => return self.fail("unclosed generics"),
                _ => {}
            }
            self.at += 1;
            if depth <= 0 {
                return Ok(());
            }
        }
    }

    fn visibility(&mut self) -> Read<()> {
        if self.eat("pub") && self.peek() == "(" {
            self.skip_group()?;
        }
        Ok(())
    }

    fn item(&mut self, items: &mut Vec<Item>) -> Read<()> {
        let (derives, _) = self.attributes()?;
        if self.at >= self.tokens.len() {
            return Ok(());
        }
        self.visibility()?;
        match self.peek() {
            "macro_rules" => {
                self.at += 3;
                self.skip_group()
            }
            "danger_rt" => {
                self.at += 4;
                self.skip_group()?;
                self.expect(";")
            }
            "use" => {
                self.at += 1;
                self.uses(Vec::new(), items)?;
                self.expect(";")
            }
            "trait" => {
                while self.peek() != "{" {
                    if self.at >= self.tokens.len() {
                        return self.fail("unclosed trait");
                    }
                    self.at += 1;
                }
                self.skip_group()
            }
            "type" => {
                self.at += 1;
                let name = self.name()?;
                if self.peek() == "<" {
                    return self.fail("a generic alias");
                }
                self.expect("=")?;
                let ty = self.ty()?;
                items.push(Item::Alias { name, ty });
                self.expect(";")
            }
            "mod" => {
                self.at += 1;
                let name = self.name()?;
                self.expect("{")?;
                let mut inner = Vec::new();
                while !self.eat("}") {
                    if self.peek() == "#" && self.nth(1) == "!" {
                        return self.fail("a module of another dialect");
                    }
                    self.item(&mut inner)?;
                }
                items.push(Item::Module { name, items: inner });
                Ok(())
            }
            "struct" => {
                self.at += 1;
                let name = self.name()?;
                self.generics()?;
                let fields = self.fields()?;
                if !matches!(fields, Fields::Named(_)) {
                    self.expect(";")?;
                }
                items.push(Item::Struct { name, fields, derives });
                Ok(())
            }
            "enum" => {
                self.at += 1;
                let name = self.name()?;
                self.generics()?;
                self.expect("{")?;
                let mut variants = Vec::new();
                while !self.eat("}") {
                    let (_, default) = self.attributes()?;
                    let variant = self.name()?;
                    let fields = self.fields()?;
                    let number = if self.eat("=") {
                        let minus = self.eat("-");
                        match self.unary(false)? {
                            Expr::Int(n, _) => Some(if minus { -(n as i128) } else { n as i128 }),
                            _ => return self.fail("a computed variant number"),
                        }
                    } else {
                        None
                    };
                    variants.push((variant, fields, number, default));
                    self.eat(",");
                }
                items.push(Item::Enum { name, variants, derives });
                Ok(())
            }
            "impl" => {
                self.at += 1;
                self.generics()?;
                let first = self.ty()?;
                let (of, target) = if self.eat("for") {
                    let Type::Named(name, _) = first else { return self.fail("a trait of no name") };
                    (Some(name), self.ty()?)
                } else {
                    (None, first)
                };
                self.expect("{")?;
                let (mut functions, mut constants) = (Vec::new(), Vec::new());
                while !self.eat("}") {
                    self.attributes()?;
                    self.visibility()?;
                    match self.peek() {
                        "type" => {
                            while !self.eat(";") {
                                self.at += 1;
                            }
                        }
                        "const" if self.nth(1) != "fn" => constants.push(self.constant()?),
                        _ => functions.push(self.function()?),
                    }
                }
                items.push(Item::Impl { of, target, functions, constants });
                Ok(())
            }
            "const" | "static" if self.nth(1) != "fn" => {
                let (name, ty, value) = self.constant()?;
                items.push(Item::Constant { name, ty, value });
                Ok(())
            }
            "fn" | "const" => {
                let (name, function) = self.function()?;
                items.push(Item::Function { name, function });
                Ok(())
            }
            _ => self.fail("an unknown item"),
        }
    }

    fn constant(&mut self) -> Read<(String, Type, Expr)> {
        self.at += 1;
        if self.peek() == "mut" {
            return self.fail("a mutable static");
        }
        let name = self.name()?;
        self.expect(":")?;
        let ty = self.ty()?;
        self.expect("=")?;
        let value = self.expr()?;
        self.expect(";")?;
        Ok((name, ty, value))
    }

    fn uses(&mut self, mut from: Vec<String>, items: &mut Vec<Item>) -> Read<()> {
        self.eat("::");
        loop {
            if self.eat("{") {
                while !self.eat("}") {
                    self.uses(from.clone(), items)?;
                    self.eat(",");
                }
                return Ok(());
            }
            if self.eat("*") {
                items.push(Item::Use { from, name: "*".into() });
                return Ok(());
            }
            from.push(self.name()?);
            if !self.eat("::") {
                break;
            }
        }
        let name = if self.eat("as") { self.name()? } else { from.last().cloned().unwrap_or_default() };
        items.push(Item::Use { from, name });
        Ok(())
    }

    fn fields(&mut self) -> Read<Fields> {
        if self.eat("(") {
            let mut all = Vec::new();
            while !self.eat(")") {
                self.attributes()?;
                self.visibility()?;
                all.push(self.ty()?);
                self.eat(",");
            }
            return Ok(Fields::Tuple(all));
        }
        if !self.eat("{") {
            return Ok(Fields::Unit);
        }
        let mut all = Vec::new();
        while !self.eat("}") {
            self.attributes()?;
            self.visibility()?;
            let name = self.name()?;
            self.expect(":")?;
            all.push((name, self.ty()?));
            self.eat(",");
        }
        Ok(Fields::Named(all))
    }

    fn function(&mut self) -> Read<(String, Function)> {
        while matches!(self.peek(), "const" | "unsafe") {
            self.at += 1;
        }
        self.expect("fn")?;
        let name = self.name()?;
        self.generics()?;
        self.expect("(")?;
        let mut params = Vec::new();
        while !self.eat(")") {
            let start = self.at;
            let by_ref = self.eat("&");
            if by_ref && self.kind() == Some(Kind::Lifetime) {
                self.at += 1;
            }
            self.eat("mut");
            if self.eat("self") {
                let own = Type::Named("Self".into(), Vec::new());
                params.push((Pattern::Bind { name: "self".into(), by_ref: false, inner: None }, if by_ref { Type::Ref(Box::new(own)) } else { own }));
            } else {
                self.at = start;
                let pattern = self.pattern()?;
                self.expect(":")?;
                params.push((pattern, self.ty()?));
            }
            self.eat(",");
        }
        let result = if self.eat("->") { self.ty()? } else { Type::Tuple(Vec::new()) };
        if self.peek() == "where" {
            while self.peek() != "{" {
                self.at += 1;
            }
        }
        let start = self.at;
        let body = self.block();
        if body.is_err() {
            self.at = start;
            self.skip_group()?;
        }
        Ok((name, Function { params, result, body }))
    }

    pub fn ty(&mut self) -> Read<Type> {
        if self.eat_part("&") {
            if self.kind() == Some(Kind::Lifetime) {
                self.at += 1;
            }
            self.eat("mut");
            return Ok(Type::Ref(Box::new(self.ty()?)));
        }
        if self.eat("(") {
            let (mut all, mut comma) = (Vec::new(), false);
            while !self.eat(")") {
                all.push(self.ty()?);
                comma = self.eat(",");
            }
            return Ok(if all.len() == 1 && !comma { all.remove(0) } else { Type::Tuple(all) });
        }
        if self.eat("[") {
            let inner = self.ty()?;
            let mut len = String::new();
            if self.eat(";") {
                let start = self.at;
                self.expr()?;
                len = self.tokens[start..self.at].iter().map(|t| t.text.as_str()).collect();
            }
            self.expect("]")?;
            return Ok(Type::Array(Box::new(inner), len));
        }
        if self.eat("!") || self.eat("_") {
            return Ok(Type::Unknown);
        }
        if matches!(self.peek(), "impl" | "dyn") {
            self.at += 1;
            self.bounds()?;
            return Ok(Type::Unknown);
        }
        self.eat("::");
        if self.peek() == "<" {
            return self.fail("a type of a trait");
        }
        let mut name = self.name()?;
        let mut args = Vec::new();
        loop {
            if self.peek() == "<" || self.peek() == "::" && self.nth(1) == "<" {
                self.eat("::");
                self.expect("<")?;
                args.clear();
                while !self.eat_part(">") {
                    if self.kind() == Some(Kind::Lifetime) {
                        self.at += 1;
                    } else {
                        args.push(self.ty()?);
                    }
                    self.eat(",");
                }
            }
            if self.peek() == "(" && matches!(name.as_str(), "Fn" | "FnMut" | "FnOnce") {
                self.skip_group()?;
                if self.eat("->") {
                    self.ty()?;
                }
                return Ok(Type::Unknown);
            }
            if self.peek() != "::" || self.tokens.get(self.at + 1).is_none_or(|t| t.kind != Kind::Ident) {
                break;
            }
            self.at += 1;
            name = self.name()?;
        }
        Ok(Type::Named(name, args))
    }

    fn bounds(&mut self) -> Read<()> {
        loop {
            if self.kind() == Some(Kind::Lifetime) {
                self.at += 1;
            } else {
                self.ty()?;
            }
            if !self.eat("+") {
                return Ok(());
            }
        }
    }

    pub fn block(&mut self) -> Read<Block> {
        self.expect("{")?;
        let mut statements = Vec::new();
        let mut value = None;
        loop {
            while self.eat(";") {}
            if self.eat("}") {
                return Ok(Block { statements, value });
            }
            self.attributes()?;
            match self.peek() {
                "let" => {
                    self.at += 1;
                    let pattern = self.pattern()?;
                    let ty = if self.eat(":") { self.ty()? } else { Type::Unknown };
                    let init = if self.eat("=") { Some(self.expr()?) } else { None };
                    let other = if self.eat("else") { Some(self.block()?) } else { None };
                    self.expect(";")?;
                    statements.push(Statement::Let(pattern, ty, init, other));
                }
                "use" => {
                    // Only names of the audit's own cells are brought in inside a function.
                    while !self.eat(";") {
                        self.at += 1;
                    }
                }
                "macro_rules" => {
                    self.at += 3;
                    self.skip_group()?;
                }
                "fn" | "struct" | "enum" | "const" | "static" | "impl" | "mod" | "trait" | "type" => return self.fail("an item inside a function"),
                _ => {
                    let blockish = matches!(self.peek(), "if" | "match" | "loop" | "while" | "for" | "{" | "unsafe") || self.kind() == Some(Kind::Lifetime);
                    let expr = if blockish { self.block_like()? } else { self.expr()? };
                    let ends = !blockish || self.peek() == "." || self.peek() == "?";
                    let expr = if blockish && ends { let whole = self.postfix(expr)?; self.rest(whole, 0, false)? } else { expr };
                    if self.eat("}") {
                        value = Some(Box::new(expr));
                        return Ok(Block { statements, value });
                    }
                    let semi = self.eat(";");
                    let closed = matches!(self.tokens.get(self.at.wrapping_sub(1)).map(|t| t.text.as_str()), Some("}"));
                    if !semi && !blockish && !closed {
                        return self.fail("expected `;`");
                    }
                    statements.push(Statement::Expr(expr));
                }
            }
        }
    }

    pub fn expr(&mut self) -> Read<Expr> {
        self.assignment(false)
    }

    /// `bare` is set where a `{` ends the expression, as after `if`.
    fn assignment(&mut self, bare: Restricted) -> Read<Expr> {
        let left = self.range(bare)?;
        let op = self.peek().to_string();
        match op.as_str() {
            "=" => {
                self.at += 1;
                Ok(Expr::Assign(None, Box::new(left), Box::new(self.assignment(bare)?)))
            }
            "+=" | "-=" | "*=" | "/=" | "%=" | "^=" | "&=" | "|=" | "<<=" | ">>=" => {
                self.at += 1;
                Ok(Expr::Assign(Some(op[..op.len() - 1].to_string()), Box::new(left), Box::new(self.assignment(bare)?)))
            }
            _ => Ok(left),
        }
    }

    fn starts_expr(&self, bare: Restricted) -> bool {
        match self.kind() {
            None => false,
            Some(Kind::Punct) => matches!(self.peek(), "(" | "[" | "!" | "-" | "*" | "&") || self.peek() == "{" && !bare,
            Some(_) => !matches!(self.peek(), "as" | "else"),
        }
    }

    fn range(&mut self, bare: Restricted) -> Read<Expr> {
        let from = if matches!(self.peek(), ".." | "..=") { None } else { Some(Box::new(self.binary(0, bare)?)) };
        if !matches!(self.peek(), ".." | "..=") {
            return Ok(*from.expect("it did not start with a range"));
        }
        let closed = self.peek() == "..=";
        self.at += 1;
        let to = if self.starts_expr(bare) { Some(Box::new(self.binary(0, bare)?)) } else { None };
        Ok(Expr::Range(from, to, closed))
    }

    fn binary(&mut self, level: u8, bare: Restricted) -> Read<Expr> {
        let left = self.unary(bare)?;
        self.rest(left, level, bare)
    }

    fn rest(&mut self, mut left: Expr, level: u8, bare: Restricted) -> Read<Expr> {
        loop {
            let op = self.peek().to_string();
            let binds = match op.as_str() {
                "||" => 1,
                "&&" => 2,
                "==" | "!=" | "<" | ">" | "<=" | ">=" => 3,
                "|" => 4,
                "^" => 5,
                "&" => 6,
                "<<" | ">>" => 7,
                "+" | "-" => 8,
                "*" | "/" | "%" => 9,
                _ => return Ok(left),
            };
            if binds <= level {
                return Ok(left);
            }
            self.at += 1;
            let right = self.binary(binds, bare)?;
            left = Expr::Binary(op, Box::new(left), Box::new(right));
        }
    }

    fn unary(&mut self, bare: Restricted) -> Read<Expr> {
        let expr = self.prefixed(bare)?;
        self.casts(expr)
    }

    /// An `as` after it is of all of it: `!x as i16` is `(!x) as i16`.
    fn prefixed(&mut self, bare: Restricted) -> Read<Expr> {
        if self.eat("!") {
            Ok(Expr::Not(Box::new(self.prefixed(bare)?)))
        } else if self.eat("-") {
            Ok(Expr::Minus(Box::new(self.prefixed(bare)?)))
        } else if self.eat("*") {
            Ok(Expr::Deref(Box::new(self.prefixed(bare)?)))
        } else if self.eat_part("&") {
            self.eat("mut");
            Ok(Expr::Ref(Box::new(self.prefixed(bare)?)))
        } else {
            let first = self.primary(bare)?;
            self.postfix(first)
        }
    }

    fn casts(&mut self, mut expr: Expr) -> Read<Expr> {
        while self.eat("as") {
            expr = Expr::Cast(Box::new(expr), self.ty()?);
        }
        Ok(expr)
    }

    fn arguments(&mut self, close: &str) -> Read<Vec<Expr>> {
        let mut all = Vec::new();
        while !self.eat(close) {
            all.push(self.expr()?);
            if !self.eat(",") {
                self.expect(close)?;
                break;
            }
        }
        Ok(all)
    }

    fn turbofish(&mut self) -> Read<Vec<Type>> {
        let mut all = Vec::new();
        if self.peek() == "::" && self.nth(1) == "<" {
            self.at += 2;
            while !self.eat_part(">") {
                all.push(self.ty()?);
                self.eat(",");
            }
        }
        Ok(all)
    }

    fn postfix(&mut self, mut expr: Expr) -> Read<Expr> {
        loop {
            if self.eat("?") {
                expr = Expr::Try(Box::new(expr));
            } else if self.eat("(") {
                expr = Expr::Call(Box::new(expr), self.arguments(")")?);
            } else if self.eat("[") {
                let index = self.expr()?;
                self.expect("]")?;
                expr = Expr::Index(Box::new(expr), Box::new(index));
            } else if self.eat(".") {
                let Some(token) = self.tokens.get(self.at).cloned() else { return self.fail("expected a field") };
                self.at += 1;
                if token.kind == Kind::Literal {
                    for part in token.text.split('.') {
                        expr = Expr::Field(Box::new(expr), part.to_string());
                    }
                    continue;
                }
                let generics = self.turbofish()?;
                expr = if self.eat("(") {
                    Expr::Method(Box::new(expr), token.text, generics, self.arguments(")")?)
                } else {
                    Expr::Field(Box::new(expr), token.text)
                };
            } else {
                return Ok(expr);
            }
        }
    }

    fn block_like(&mut self) -> Read<Expr> {
        let label = if self.kind() == Some(Kind::Lifetime) {
            self.at += 2;
            Some(self.tokens[self.at - 2].text.clone())
        } else {
            None
        };
        match self.peek() {
            "unsafe" => {
                self.at += 1;
                Ok(Expr::Block(label, self.block()?))
            }
            "{" => Ok(Expr::Block(label, self.block()?)),
            "if" => {
                self.at += 1;
                let condition = self.condition()?;
                let then = self.block()?;
                let other = if self.eat("else") { Some(Box::new(if self.peek() == "if" { self.block_like()? } else { Expr::Block(None, self.block()?) })) } else { None };
                Ok(Expr::If(Box::new(condition), then, other))
            }
            "match" => {
                self.at += 1;
                let on = self.assignment(true)?;
                self.expect("{")?;
                let mut arms = Vec::new();
                while !self.eat("}") {
                    self.attributes()?;
                    let pattern = self.pattern()?;
                    let guard = if self.eat("if") { Some(self.condition()?) } else { None };
                    self.expect("=>")?;
                    let block = self.peek() == "{";
                    let body = if block { let first = self.block_like()?; if matches!(self.peek(), "." | "?") { self.postfix(first)? } else { first } } else { self.expr()? };
                    arms.push(Arm { pattern, guard, body });
                    if !self.eat(",") && !block && self.peek() != "}" {
                        return self.fail("expected `,`");
                    }
                }
                Ok(Expr::Match(Box::new(on), arms))
            }
            "loop" => {
                self.at += 1;
                Ok(Expr::While(label, None, self.block()?))
            }
            "while" => {
                self.at += 1;
                let condition = self.condition()?;
                Ok(Expr::While(label, Some(Box::new(condition)), self.block()?))
            }
            "for" => {
                self.at += 1;
                let pattern = self.pattern()?;
                self.expect("in")?;
                let over = self.assignment(true)?;
                Ok(Expr::For(label, pattern, Box::new(over), self.block()?))
            }
            _ => self.fail("expected a block"),
        }
    }

    /// A condition, which may bind with `let` in a chain of `&&`.
    fn condition(&mut self) -> Read<Expr> {
        let mut all: Option<Expr> = None;
        loop {
            let one = if self.eat("let") {
                let pattern = self.pattern()?;
                self.expect("=")?;
                Expr::Let(pattern, Box::new(self.binary(2, true)?))
            } else if all.is_none() {
                self.assignment(true)?
            } else {
                self.binary(2, true)?
            };
            all = Some(match all {
                None => one,
                Some(left) => Expr::Binary("&&".into(), Box::new(left), Box::new(one)),
            });
            if !(self.peek() == "&&" || matches!(all, Some(Expr::Binary(..))) && self.peek() == "&&") {
                return Ok(all.expect("there was one"));
            }
            self.at += 1;
        }
    }

    fn label(&mut self) -> Option<String> {
        if self.kind() != Some(Kind::Lifetime) {
            return None;
        }
        self.at += 1;
        Some(self.tokens[self.at - 1].text.clone())
    }

    fn primary(&mut self, bare: Restricted) -> Read<Expr> {
        let Some(token) = self.tokens.get(self.at).cloned() else { return self.fail("expected a value") };
        match token.kind {
            Kind::Literal => {
                self.at += 1;
                return literal(&token.text).map_or_else(|| self.fail("a literal that is not known"), Ok);
            }
            Kind::Lifetime => return self.block_like(),
            _ => {}
        }
        match token.text.as_str() {
            "true" | "false" => {
                self.at += 1;
                Ok(Expr::Bool(token.text == "true"))
            }
            "(" => {
                self.at += 1;
                let (mut all, mut comma) = (Vec::new(), false);
                while !self.eat(")") {
                    all.push(self.expr()?);
                    comma = self.eat(",");
                    if !comma && self.peek() != ")" {
                        return self.fail("expected `)`");
                    }
                }
                Ok(if all.len() == 1 && !comma { all.remove(0) } else { Expr::Tuple(all) })
            }
            "[" => {
                self.at += 1;
                self.list("]")
            }
            "{" | "if" | "match" | "loop" | "while" | "for" | "unsafe" => self.block_like(),
            "break" => {
                self.at += 1;
                let label = self.label();
                let value = if self.starts_expr(bare) { Some(Box::new(self.expr()?)) } else { None };
                Ok(Expr::Break(label, value))
            }
            "continue" => {
                self.at += 1;
                Ok(Expr::Continue(self.label()))
            }
            "return" => {
                self.at += 1;
                Ok(Expr::Return(if self.starts_expr(bare) { Some(Box::new(self.expr()?)) } else { None }))
            }
            "move" | "|" | "||" => {
                let moves = self.eat("move");
                let mut params = Vec::new();
                if !self.eat("||") {
                    self.expect("|")?;
                    while !self.eat("|") {
                        let pattern = self.pattern_one()?;
                        let ty = if self.eat(":") { self.ty()? } else { Type::Unknown };
                        params.push((pattern, ty));
                        self.eat(",");
                    }
                }
                let body = if self.eat("->") {
                    self.ty()?;
                    Expr::Block(None, self.block()?)
                } else {
                    self.expr()?
                };
                Ok(Expr::Closure { moves, params, body: Box::new(body) })
            }
            "<" => {
                self.at += 1;
                let ty = self.ty()?;
                if self.eat("as") {
                    self.ty()?;
                }
                if !self.eat_part(">") {
                    return self.fail("expected `>`");
                }
                self.expect("::")?;
                Ok(Expr::Of(ty, self.name()?))
            }
            _ => self.path(bare),
        }
    }

    fn list(&mut self, close: &str) -> Read<Expr> {
        if self.eat(close) {
            return Ok(Expr::Array(Vec::new()));
        }
        let first = self.expr()?;
        if self.eat(";") {
            let count = self.expr()?;
            self.expect(close)?;
            return Ok(Expr::Repeat(Box::new(first), Box::new(count)));
        }
        let mut all = vec![first];
        if self.eat(",") {
            all.extend(self.arguments(close)?);
        } else {
            self.expect(close)?;
        }
        Ok(Expr::Array(all))
    }

    fn path(&mut self, bare: Restricted) -> Read<Expr> {
        self.eat("::");
        let mut parts = vec![self.name()?];
        let mut generics = Vec::new();
        while self.eat("::") {
            if self.peek() == "<" && parts.last().is_some_and(|name| name == "from_fn") {
                self.at += 1;
                self.expect("_")?;
                self.expect(",")?;
                self.expect("{")?;
                let len = self.expr()?;
                for text in ["}", ",", "_", ">", "("] {
                    self.expect(text)?;
                }
                let made = self.expr()?;
                self.expect(")")?;
                return Ok(Expr::Fill(Box::new(len), Box::new(made)));
            }
            if self.peek() == "<" {
                self.at -= 1;
                generics = self.turbofish()?;
            } else {
                parts.push(self.name()?);
            }
        }
        if self.peek() == "!" && matches!(self.nth(1), "(" | "[" | "{") && !generics.iter().any(|_| true) {
            self.at += 1;
            return self.invocation(parts.pop().unwrap_or_default());
        }
        let last = parts.last().map_or("", String::as_str);
        if self.peek() == "{" && !bare && last.starts_with(|c: char| c.is_uppercase() || c == '_') {
            self.at += 1;
            let (mut fields, mut rest) = (Vec::new(), None);
            while !self.eat("}") {
                if self.eat("..") {
                    rest = Some(Box::new(self.expr()?));
                    continue;
                }
                let name = match self.kind() {
                    Some(Kind::Literal) => {
                        self.at += 1;
                        self.tokens[self.at - 1].text.clone()
                    }
                    _ => self.name()?,
                };
                let value = if self.eat(":") { self.expr()? } else { Expr::Path(vec![name.clone()], Vec::new()) };
                fields.push((name, value));
                self.eat(",");
            }
            return Ok(Expr::Struct(parts, fields, rest));
        }
        Ok(Expr::Path(parts, generics))
    }

    fn invocation(&mut self, name: String) -> Read<Expr> {
        let start = self.at;
        self.at += 1;
        let close = match self.tokens[start].text.as_str() {
            "(" => ")",
            "[" => "]",
            _ => "}",
        };
        match name.as_str() {
            "matches" => {
                let on = self.expr()?;
                self.expect(",")?;
                let pattern = self.pattern()?;
                let guard = if self.eat("if") { Some(Box::new(self.expr()?)) } else { None };
                self.eat(",");
                self.expect(close)?;
                Ok(Expr::Matches(Box::new(on), pattern, guard))
            }
            "cfg" => {
                let words: Vec<String> = self.tokens[self.at..].iter().take(4).map(|t| t.text.clone()).collect();
                self.at = start;
                self.skip_group()?;
                match &words[..] {
                    [feature, equals, name, end] if feature == "feature" && equals == "=" && end == close => Ok(Expr::Macro("cfg".into(), vec![Expr::Text(name.trim_matches('"').to_string())])),
                    _ => self.fail("a condition"),
                }
            }
            "log" => {
                self.at = start;
                self.skip_group()?;
                Ok(Expr::Tuple(Vec::new()))
            }
            "assert" | "debug_assert" => {
                let condition = self.expr()?;
                let shown = format!("assertion failed: {}", crate::lexer::pretty(&self.tokens[start + 1..self.at]));
                let mut args = vec![condition];
                if self.eat(",") {
                    args.extend(self.arguments(close)?);
                } else {
                    self.expect(close)?;
                }
                if args.len() == 1 {
                    args.extend([Expr::Text("{}".into()), Expr::Text(shown)]);
                }
                Ok(Expr::Macro("assert".into(), args))
            }
            "vec" => {
                let list = self.list(close)?;
                Ok(Expr::Macro(name, vec![list]))
            }
            "addr_of_mut" | "addr_of" => {
                let place = self.expr()?;
                self.expect(close)?;
                Ok(Expr::Ref(Box::new(place)))
            }
            _ if MACROS.contains(&name.as_str()) => Ok(Expr::Macro(name, self.arguments(close)?)),
            _ => self.fail("a macro that is not known"),
        }
    }

    pub fn pattern(&mut self) -> Read<Pattern> {
        self.eat("|");
        let first = self.pattern_one()?;
        if self.peek() != "|" {
            return Ok(first);
        }
        let mut all = vec![first];
        while self.eat("|") {
            all.push(self.pattern_one()?);
        }
        Ok(Pattern::Or(all))
    }

    fn pattern_list(&mut self, close: &str) -> Read<(Vec<Pattern>, bool)> {
        let (mut all, mut comma) = (Vec::new(), false);
        while !self.eat(close) {
            all.push(self.pattern()?);
            comma = self.eat(",");
            if !comma && self.peek() != close {
                return self.fail("a pattern that is not known");
            }
        }
        Ok((all, comma))
    }

    fn pattern_one(&mut self) -> Read<Pattern> {
        if self.eat_part("&") {
            self.eat("mut");
            return Ok(Pattern::Ref(Box::new(self.pattern_one()?)));
        }
        if self.eat("_") {
            return Ok(Pattern::Any);
        }
        if self.eat("(") {
            let (mut all, comma) = self.pattern_list(")")?;
            return Ok(if all.len() == 1 && !comma && !matches!(all[0], Pattern::Rest) { all.remove(0) } else { Pattern::Tuple(all) });
        }
        if self.eat("[") {
            return Ok(Pattern::Slice(self.pattern_list("]")?.0));
        }
        if self.peek() == ".." && matches!(self.nth(1), ")" | "]" | "," | "}") {
            self.at += 1;
            return Ok(Pattern::Rest);
        }
        let (by_ref, mutable) = (self.eat("ref"), self.eat("mut"));
        if !by_ref && !mutable && (matches!(self.peek(), "-" | ".." | "..=" | "true" | "false") || self.kind() == Some(Kind::Literal)) {
            return self.pattern_range(None);
        }
        let mut parts = vec![self.name()?];
        while self.eat("::") {
            if self.peek() == "<" {
                self.at -= 1;
                self.turbofish()?;
            } else {
                parts.push(self.name()?);
            }
        }
        if self.eat("(") {
            return Ok(Pattern::TupleVariant(parts, self.pattern_list(")")?.0));
        }
        if self.eat("{") {
            let mut fields = Vec::new();
            while !self.eat("}") {
                if self.eat("..") {
                    continue;
                }
                let (by_ref, _) = (self.eat("ref"), self.eat("mut"));
                let name = self.name()?;
                let pattern = if self.eat(":") { self.pattern()? } else { Pattern::Bind { name: name.clone(), by_ref, inner: None } };
                fields.push((name, pattern));
                self.eat(",");
            }
            return Ok(Pattern::Fields(parts, fields));
        }
        if matches!(self.peek(), ".." | "..=") {
            return self.pattern_range(Some(Expr::Path(parts, Vec::new())));
        }
        if self.eat("@") {
            let inner = Some(Box::new(self.pattern_one()?));
            return Ok(Pattern::Bind { name: parts.remove(0), by_ref, inner });
        }
        let plain = parts.len() == 1 && !parts[0].starts_with(char::is_uppercase) && parts[0] != "__DONE";
        Ok(if plain { Pattern::Bind { name: parts.remove(0), by_ref, inner: None } } else { Pattern::Path(parts) })
    }

    fn pattern_range(&mut self, from: Option<Expr>) -> Read<Pattern> {
        let from = match from {
            None if matches!(self.peek(), ".." | "..=") => None,
            None => Some(self.pattern_value()?),
            from => from,
        };
        if !matches!(self.peek(), ".." | "..=") {
            return Ok(Pattern::Literal(Box::new(from.expect("a pattern has a start or a range"))));
        }
        let closed = self.peek() == "..=";
        self.at += 1;
        let to = if matches!(self.peek(), "=>" | ")" | "," | "|" | "if" | "]" | "}") { None } else { Some(Box::new(self.pattern_value()?)) };
        Ok(Pattern::Range(from.map(Box::new), to, closed))
    }

    fn pattern_value(&mut self) -> Read<Expr> {
        if self.eat("-") {
            return Ok(Expr::Minus(Box::new(self.pattern_value()?)));
        }
        self.primary(true)
    }
}

/// The length of an array as its type writes it.
pub fn length(text: &str) -> Read<Expr> {
    Parser::new(crate::lexer::lex(text).map_err(|e| e.message)?).expr()
}

fn literal(text: &str) -> Option<Expr> {
    if let Some(inner) = text.strip_prefix('"').and_then(|t| t.strip_suffix('"')) {
        return unescaped(inner).map(Expr::Text);
    }
    if let Some(inner) = text.strip_prefix('\'').and_then(|t| t.strip_suffix('\'')) {
        let text = unescaped(inner)?;
        let mut all = text.chars();
        return all.next().filter(|_| all.next().is_none()).map(Expr::Char);
    }
    let digits = text.replace('_', "");
    let (radix, digits) = match digits.get(..2) {
        Some("0x") => (16, &digits[2..]),
        Some("0b") => (2, &digits[2..]),
        Some("0o") => (8, &digits[2..]),
        _ => (10, digits.as_str()),
    };
    let suffixes = ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"];
    let suffix = suffixes.into_iter().filter(|s| digits.ends_with(s)).max_by_key(|s| s.len());
    let digits = suffix.map_or(digits, |s| &digits[..digits.len() - s.len()]);
    u128::from_str_radix(digits, radix).ok().map(|n| Expr::Int(n, suffix.map(str::to_string)))
}

fn unescaped(text: &str) -> Option<String> {
    let mut out = String::new();
    let mut all = text.chars();
    while let Some(c) = all.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        out.push(match all.next()? {
            'n' => '\n',
            't' => '\t',
            'r' => '\r',
            '0' => '\0',
            '\\' => '\\',
            '"' => '"',
            '\'' => '\'',
            'u' => {
                let code: String = all.by_ref().skip_while(|c| *c == '{').take_while(|c| *c != '}').collect();
                char::from_u32(u32::from_str_radix(&code, 16).ok()?)?
            }
            _ => return None,
        });
    }
    Some(out)
}
