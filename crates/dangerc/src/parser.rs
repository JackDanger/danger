use crate::ast::*;
use crate::diag::{Error, Result};
use crate::lexer::{pretty, render, Kind, Token};

const OPS: &[&str] = &[
    "load", "cas", "fetch_add", "fetch_sub", "fetch_or", "fetch_and", "swap", "recv", "recv_timeout", "choose",
];

const STATEMENT_KEYWORDS: &[&str] = &[
    "let", "ghost", "store", "lock", "send", "label", "if", "while", "loop", "for", "match", "break", "continue", "return",
];

const RUST_ITEMS: &[&str] = &["use", "const", "static", "type", "struct", "enum", "fn", "impl", "trait", "mod"];

pub const ATOMIC_PRIMS: &[&str] = &["u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64", "isize", "bool"];

struct Parser {
    tokens: Vec<Token>,
    at: usize,
}

pub fn parse(tokens: Vec<Token>) -> Result<Program> {
    let mut p = Parser { tokens, at: 0 };
    let mut program = Program {
        rust_items: Vec::new(),
        shared: Vec::new(),
        ghosts: Vec::new(),
        procs: Vec::new(),
        invariants: Vec::new(),
        properties: Vec::new(),
        refinements: Vec::new(),
    };
    while !p.done() {
        let attrs = p.attributes()?;
        let line = p.line();
        let word = p.peek_text();
        match word.as_str() {
            "shared" => {
                p.expect_attrs_empty(&attrs, "shared")?;
                p.bump();
                let name = p.ident()?;
                p.expect(":")?;
                let ty = p.until(&["="])?;
                p.expect("=")?;
                let init = p.until(&[";"])?;
                p.expect(";")?;
                let kind = shared_kind(&ty, line)?;
                program.shared.push(Shared { name, ty, kind, init, line });
            }
            "ghost" => {
                p.expect_attrs_empty(&attrs, "ghost")?;
                p.bump();
                let name = p.ident()?;
                p.expect(":")?;
                let ty = p.until(&["="])?;
                p.expect("=")?;
                let init = p.until(&[";"])?;
                p.expect(";")?;
                program.ghosts.push(GhostGlobal { name, ty, init, line });
            }
            "proc" => {
                let only = match render(&attrs).as_str() {
                    "" => None,
                    "# [ model ]" => Some(Only::Model),
                    "# [ native ]" => Some(Only::Native),
                    _ => return Err(Error::at(line, "a `proc` takes only `#[model]` or `#[native]`")),
                };
                p.bump();
                let mut proc = p.proc_item(line)?;
                proc.only = only;
                program.procs.push(proc);
            }
            "invariant" => {
                p.bump();
                let name = p.ident()?;
                let expr = p.braced()?;
                program.invariants.push(Invariant { name, expr });
            }
            "property" => {
                p.bump();
                program.properties.push(p.property()?);
            }
            "refines" => {
                p.bump();
                program.refinements.push(p.refines()?);
            }
            _ => program.rust_items.push(p.rust_item(attrs)?),
        }
    }
    Ok(program)
}

fn shared_kind(ty: &[Token], line: u32) -> Result<SharedKind> {
    if ty.len() == 1 && ATOMIC_PRIMS.contains(&ty[0].text.as_str()) {
        return Ok(SharedKind::Atomic { prim: ty[0].text.clone() });
    }
    if ty.len() >= 5 && ty[0].is("[") && ty[2].is(";") && ty.last().unwrap().is("]") {
        let prim = ty[1].text.clone();
        if ATOMIC_PRIMS.contains(&prim.as_str()) {
            return Ok(SharedKind::AtomicArray { prim, len: ty[3..ty.len() - 1].to_vec() });
        }
    }
    if ty.len() >= 4 && ty[0].is("Mutex") && ty[1].is("<") {
        let mut inner = ty[2..].to_vec();
        match inner.last().map(|t| t.text.as_str()) {
            Some(">") => {
                inner.pop();
            }
            Some(">>") => {
                let last = inner.last_mut().unwrap();
                last.text = ">".into();
            }
            _ => return Err(Error::at(line, "malformed Mutex type")),
        }
        return Ok(SharedKind::Mutex { inner });
    }
    Err(Error::at(
        line,
        format!(
            "shared state must be an atomic integer or bool, an array of them, or Mutex<T>, not `{}`: \
             anything else could be accessed without an interleaving point",
            render(ty)
        ),
    ))
}

impl Parser {
    fn done(&self) -> bool {
        self.at >= self.tokens.len()
    }

    fn line(&self) -> u32 {
        self.tokens.get(self.at).or(self.tokens.last()).map_or(0, |t| t.line)
    }

    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.at)
    }

    fn peek_text(&self) -> String {
        self.peek().map(|t| t.text.clone()).unwrap_or_default()
    }

    fn peek_is(&self, text: &str) -> bool {
        self.peek().is_some_and(|t| t.is(text))
    }

    fn peek_at_is(&self, offset: usize, text: &str) -> bool {
        self.tokens.get(self.at + offset).is_some_and(|t| t.is(text))
    }

    fn bump(&mut self) -> Token {
        let token = self.tokens[self.at].clone();
        self.at += 1;
        token
    }

    fn eat(&mut self, text: &str) -> bool {
        if self.peek_is(text) {
            self.at += 1;
            true
        } else {
            false
        }
    }

    fn expect(&mut self, text: &str) -> Result<()> {
        if self.eat(text) {
            Ok(())
        } else {
            Err(Error::at(self.line(), format!("expected `{text}`, found `{}`", self.peek_text())))
        }
    }

    fn ident(&mut self) -> Result<String> {
        match self.peek() {
            Some(t) if t.kind == Kind::Ident => Ok(self.bump().text),
            _ => Err(Error::at(self.line(), format!("expected a name, found `{}`", self.peek_text()))),
        }
    }

    fn expect_attrs_empty(&self, attrs: &[Token], what: &str) -> Result<()> {
        if attrs.is_empty() {
            Ok(())
        } else {
            Err(Error::at(self.line(), format!("attributes are not allowed on `{what}`")))
        }
    }

    fn attributes(&mut self) -> Result<Tokens> {
        let mut attrs = Vec::new();
        while self.peek_is("#") && self.peek_at_is(1, "[") {
            attrs.push(self.bump());
            attrs.extend(self.balanced()?);
        }
        Ok(attrs)
    }

    fn balanced(&mut self) -> Result<Tokens> {
        let start_line = self.line();
        let mut out = vec![self.bump()];
        let mut depth = 1;
        while depth > 0 {
            if self.done() {
                return Err(Error::at(start_line, "unbalanced delimiter"));
            }
            let t = self.bump();
            if matches!(t.text.as_str(), "(" | "[" | "{") && t.kind == Kind::Punct {
                depth += 1;
            } else if matches!(t.text.as_str(), ")" | "]" | "}") && t.kind == Kind::Punct {
                depth -= 1;
            }
            out.push(t);
        }
        Ok(out)
    }

    fn braced(&mut self) -> Result<Tokens> {
        if !self.peek_is("{") {
            return Err(Error::at(self.line(), format!("expected `{{`, found `{}`", self.peek_text())));
        }
        let mut inner = self.balanced()?;
        inner.remove(0);
        inner.pop();
        Ok(inner)
    }

    fn until(&mut self, stops: &[&str]) -> Result<Tokens> {
        let start_line = self.line();
        let mut out = Vec::new();
        let mut depth = 0i32;
        loop {
            let Some(t) = self.peek() else {
                return Err(Error::at(start_line, format!("expected one of {stops:?} before end of file")));
            };
            if depth == 0 && t.kind != Kind::Literal && stops.contains(&t.text.as_str()) {
                return Ok(out);
            }
            if t.kind == Kind::Punct {
                match t.text.as_str() {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" => {
                        depth -= 1;
                        if depth < 0 {
                            return Err(Error::at(t.line, format!("unexpected `{}`", t.text)));
                        }
                    }
                    _ => {}
                }
            }
            out.push(self.bump());
        }
    }

    fn rust_item(&mut self, attrs: Tokens) -> Result<RustItem> {
        let start_line = self.line();
        let mut only = None;
        let mut kept_attrs = Vec::new();
        let mut i = 0;
        while i < attrs.len() {
            let end = (i + 1..attrs.len()).find(|&j| attrs[j].is("#")).unwrap_or(attrs.len());
            let text = render(&attrs[i..end]);
            match text.as_str() {
                "# [ model ]" => only = Some(Only::Model),
                "# [ native ]" => only = Some(Only::Native),
                _ => kept_attrs.extend_from_slice(&attrs[i..end]),
            }
            i = end;
        }
        let mut body = Vec::new();
        if self.peek_is("pub") {
            body.push(self.bump());
            if self.peek_is("(") {
                body.extend(self.balanced()?);
            }
        }
        let keyword = self.peek_text();
        if !RUST_ITEMS.contains(&keyword.as_str()) {
            return Err(Error::at(
                start_line,
                format!("expected an item (shared, ghost, proc, invariant, property, refines, or a Rust item), found `{keyword}`"),
            ));
        }
        let mut keyword_at = self.at;
        while matches!(self.tokens[keyword_at].text.as_str(), "const" | "unsafe" | "async" | "extern")
            && self.tokens.get(keyword_at + 1).is_some_and(|t| t.is("fn") || t.is("unsafe") || t.is("async"))
        {
            keyword_at += 1;
        }
        let keyword = self.tokens[keyword_at].text.clone();
        let name = self.tokens.get(keyword_at + 1).filter(|t| t.is_ident()).map(|t| t.text.clone());
        let ends_at_semicolon_only = matches!(keyword.as_str(), "use" | "const" | "static" | "type");
        loop {
            if self.done() {
                return Err(Error::at(start_line, "unterminated item"));
            }
            if self.peek_is(";") {
                body.push(self.bump());
                break;
            }
            if self.peek_is("{") || self.peek_is("(") || self.peek_is("[") {
                let opener_is_brace = self.peek_is("{");
                body.extend(self.balanced()?);
                if opener_is_brace && !ends_at_semicolon_only {
                    break;
                }
                continue;
            }
            body.push(self.bump());
        }
        Ok(RustItem { attrs: kept_attrs, body, only, keyword, name })
    }

    fn proc_item(&mut self, line: u32) -> Result<Proc> {
        let name = self.ident()?;
        let mut index = None;
        if self.eat("[") {
            let var = self.ident()?;
            self.expect("in")?;
            let lo = self.until(&[".."])?;
            self.expect("..")?;
            let hi = self.until(&["]"])?;
            self.expect("]")?;
            index = Some((var, lo, hi));
        }
        let (mut daemon, mut unfair, mut unordered) = (false, false, false);
        while !self.peek_is("{") {
            match self.ident()?.as_str() {
                "daemon" => daemon = true,
                "unfair" => unfair = true,
                "unordered" => unordered = true,
                other => return Err(Error::at(self.line(), format!("unknown proc modifier `{other}`"))),
            }
        }
        let body = self.block()?;
        Ok(Proc { name, index, daemon, unfair, unordered, only: None, body, line })
    }

    fn property(&mut self) -> Result<Property> {
        let name = self.ident()?;
        self.expect(":")?;
        let mut forall = None;
        if self.eat("forall") {
            let var = self.ident()?;
            self.expect("in")?;
            let range = self.until(&[":"])?;
            self.expect(":")?;
            forall = Some((var, range));
        }
        let formula = if self.eat("always") {
            self.expect("eventually")?;
            Temporal::AlwaysEventually { p: self.braced()? }
        } else {
            let p = self.braced()?;
            self.expect("~>")?;
            let q = self.braced()?;
            Temporal::LeadsTo { p, q }
        };
        self.expect(";")?;
        Ok(Property { name, forall, formula })
    }

    fn refines(&mut self) -> Result<Refines> {
        let name = self.ident()?;
        self.expect("{")?;
        self.expect("type")?;
        self.expect("=")?;
        let abstract_type = self.until(&[";"])?;
        self.expect(";")?;
        self.expect("map")?;
        let map = self.braced()?;
        self.expect("init")?;
        self.expect("|")?;
        let init_param = self.ident()?;
        self.expect("|")?;
        let init = self.braced()?;
        self.expect("next")?;
        self.expect("|")?;
        let a = self.ident()?;
        self.expect(",")?;
        let b = self.ident()?;
        self.expect("|")?;
        let next = self.braced()?;
        self.expect("}")?;
        Ok(Refines { name, abstract_type, map, init_param, init, next_params: (a, b), next })
    }

    fn block(&mut self) -> Result<Vec<Stmt>> {
        self.expect("{")?;
        let mut stmts = Vec::new();
        while !self.peek_is("}") {
            if self.done() {
                return Err(Error::at(self.line(), "unclosed block"));
            }
            stmts.push(self.stmt()?);
        }
        self.expect("}")?;
        Ok(stmts)
    }

    fn place(&mut self) -> Result<Place> {
        let name = self.ident()?;
        let index = if self.peek_is("[") {
            let mut inner = self.balanced()?;
            inner.remove(0);
            inner.pop();
            Some(inner)
        } else {
            None
        };
        Ok(Place { name, index })
    }

    fn op(&mut self) -> Result<Op> {
        let word = self.bump().text;
        Ok(match word.as_str() {
            "load" => Op::Load(self.place()?),
            "cas" => {
                let place = self.place()?;
                self.expect(",")?;
                let old = self.until(&[","])?;
                self.expect(",")?;
                let new = self.until(&[";"])?;
                Op::Cas(place, old, new)
            }
            "fetch_add" | "fetch_sub" | "fetch_or" | "fetch_and" | "swap" => {
                let kind = match word.as_str() {
                    "fetch_add" => Rmw::FetchAdd,
                    "fetch_sub" => Rmw::FetchSub,
                    "fetch_or" => Rmw::FetchOr,
                    "fetch_and" => Rmw::FetchAnd,
                    _ => Rmw::Swap,
                };
                let place = self.place()?;
                self.expect(",")?;
                Op::Rmw(kind, place, self.until(&[";"])?)
            }
            "recv" => Op::Recv,
            "recv_timeout" => Op::RecvTimeout,
            "choose" => Op::Choose(self.until(&[";"])?),
            _ => unreachable!(),
        })
    }

    fn starts_op(&self) -> bool {
        self.peek().is_some_and(|t| t.is_ident() && OPS.contains(&t.text.as_str()))
            && !self.peek_at_is(1, "!")
            && !self.peek_at_is(1, "(")
    }

    fn stmt(&mut self) -> Result<Stmt> {
        let line = self.line();
        let start = self.at;
        let kind = self.stmt_kind()?;
        let source = pretty(&self.tokens[start..self.at.min(start + 24)]);
        Ok(Stmt { line, source, kind })
    }

    fn stmt_kind(&mut self) -> Result<StmtKind> {
        let word = self.peek_text();
        let is_keyword = STATEMENT_KEYWORDS.contains(&word.as_str());
        let next_is_macro_or_call = !is_keyword && (self.peek_at_is(1, "!") || self.peek_at_is(1, "("));
        if self.peek().is_some_and(|t| t.kind != Kind::Ident) || next_is_macro_or_call {
            if self.peek_is("{") {
                return Ok(StmtKind::Block(self.block()?));
            }
            return self.rust_stmt();
        }
        match word.as_str() {
            "let" => {
                self.bump();
                if !(self.tokens.get(self.at + 1).is_some_and(|t| t.is(":") || t.is("=")) || self.peek_is("mut")) {
                    self.at -= 1;
                    return self.rust_stmt();
                }
                self.eat("mut");
                let name = self.ident()?;
                let ty = if self.eat(":") { Some(self.until(&["="])?) } else { None };
                self.expect("=")?;
                let rhs = self.rhs()?;
                self.expect(";")?;
                Ok(StmtKind::Let { name, ty, ghost: false, rhs })
            }
            "ghost" => {
                self.bump();
                if self.eat("let") {
                    self.eat("mut");
                    let name = self.ident()?;
                    self.expect(":")?;
                    let ty = Some(self.until(&["="])?);
                    self.expect("=")?;
                    let expr = self.until(&[";"])?;
                    self.expect(";")?;
                    Ok(StmtKind::Let { name, ty, ghost: true, rhs: Rhs::Expr(expr) })
                } else {
                    Ok(StmtKind::Ghost(self.braced()?))
                }
            }
            "store" => {
                self.bump();
                let place = self.place()?;
                self.expect("=")?;
                let value = self.until(&[";"])?;
                self.expect(";")?;
                Ok(StmtKind::Store { place, value })
            }
            "lock" => {
                self.bump();
                let name = self.ident()?;
                Ok(StmtKind::Lock { name, body: self.block()? })
            }
            "send" => {
                self.bump();
                let lossy = self.eat("lossy");
                let dest = self.until(&[","])?;
                self.expect(",")?;
                let message = self.until(&[";"])?;
                self.expect(";")?;
                Ok(StmtKind::Send { lossy, dest, message })
            }
            "assert" => {
                self.bump();
                let e = self.until(&[";"])?;
                self.expect(";")?;
                Ok(StmtKind::Assert(e))
            }
            "label" => {
                self.bump();
                let name = self.ident()?;
                self.expect(";")?;
                Ok(StmtKind::Label(name))
            }
            "if" => {
                self.bump();
                let cond = self.until(&["{"])?;
                let then = self.block()?;
                let otherwise = if self.eat("else") {
                    if self.peek_is("if") {
                        Some(vec![self.stmt()?])
                    } else {
                        Some(self.block()?)
                    }
                } else {
                    None
                };
                Ok(StmtKind::If { cond, then, otherwise })
            }
            "while" => {
                self.bump();
                let cond = self.until(&["{"])?;
                Ok(StmtKind::While { cond, body: self.block()? })
            }
            "loop" => {
                self.bump();
                Ok(StmtKind::Loop { body: self.block()? })
            }
            "for" => {
                self.bump();
                let var = self.ident()?;
                let ty = if self.eat(":") { Some(self.until(&["in"])?) } else { None };
                self.expect("in")?;
                let iter = self.until(&["{"])?;
                Ok(StmtKind::For { var, ty, iter, body: self.block()? })
            }
            "match" => {
                self.bump();
                let scrutinee = self.until(&["{"])?;
                self.expect("{")?;
                let mut arms = Vec::new();
                while !self.eat("}") {
                    let pattern = self.until(&["=>"])?;
                    self.expect("=>")?;
                    let body = if self.peek_is("{") {
                        self.block()?
                    } else {
                        let line = self.line();
                        let mut expr = self.until(&[",", "}"])?;
                        let source = render(&expr);
                        expr.push(Token { kind: Kind::Punct, text: ";".into(), line });
                        vec![Stmt { line, source, kind: StmtKind::Rust(expr) }]
                    };
                    self.eat(",");
                    arms.push((pattern, body));
                }
                Ok(StmtKind::Match { scrutinee, arms })
            }
            "break" | "continue" | "return" => {
                self.bump();
                self.expect(";")?;
                Ok(match word.as_str() {
                    "break" => StmtKind::Break,
                    "continue" => StmtKind::Continue,
                    _ => StmtKind::Return,
                })
            }
            _ if self.starts_op() => {
                let op = self.op()?;
                self.expect(";")?;
                Ok(StmtKind::OpStmt(op))
            }
            _ if self.peek_at_is(1, "=")
                && self.tokens.get(self.at + 2).is_some_and(|t| t.is_ident() && OPS.contains(&t.text.as_str())) =>
            {
                let name = self.ident()?;
                self.expect("=")?;
                let op = self.op()?;
                self.expect(";")?;
                Ok(StmtKind::Assign { name, op })
            }
            _ => self.rust_stmt(),
        }
    }

    fn rhs(&mut self) -> Result<Rhs> {
        if self.starts_op() {
            Ok(Rhs::Op(self.op()?))
        } else {
            Ok(Rhs::Expr(self.until(&[";"])?))
        }
    }

    fn rust_stmt(&mut self) -> Result<StmtKind> {
        let mut tokens = self.until(&[";"])?;
        tokens.push(self.bump());
        Ok(StmtKind::Rust(tokens))
    }
}
