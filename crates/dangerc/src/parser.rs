use crate::ast::*;
use crate::diag::{Error, Result};
use crate::lexer::{pretty, render, Kind, Token};
use crate::sugar::{monitor_gotos, quantify, split_top, toks};

const OPS: &[&str] = &["load", "cas", "fetch_add", "fetch_sub", "fetch_or", "fetch_and", "swap", "choose"];

const STATEMENT_KEYWORDS: &[&str] = &[
    "let", "ghost", "store", "lock", "send", "receive", "choose", "announce", "goto", "label", "if", "while", "loop",
    "for", "match", "break", "continue", "return",
];

const RUST_ITEMS: &[&str] = &["use", "const", "static", "type", "struct", "enum", "fn", "impl", "trait", "mod"];

pub const ATOMIC_PRIMS: &[&str] = &["u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64", "isize", "bool"];

struct Parser {
    tokens: Vec<Token>,
    at: usize,
    fresh: usize,
    machine_states: Option<Vec<String>>,
}

pub fn parse(tokens: Vec<Token>) -> Result<Program> {
    let mut p = Parser { tokens, at: 0, fresh: 0, machine_states: None };
    let mut program = Program::default();
    while !p.done() {
        let attrs = p.attributes()?;
        let line = p.line();
        let word = p.peek_text();
        let next_is_ident = p.tokens.get(p.at + 1).is_some_and(Token::is_ident);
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
            "proc" | "machine" => {
                let only = build_only(&attrs, &word, line)?;
                p.bump();
                let mut proc = if word == "proc" { p.proc_item(line)? } else { p.machine(line)? };
                proc.only = only;
                program.procs.push(proc);
            }
            "invariant" | "transition" if next_is_ident => {
                p.expect_attrs_empty(&attrs, &word)?;
                p.bump();
                let invariant = p.named_predicate()?;
                if word == "invariant" {
                    program.invariants.push(invariant);
                } else {
                    program.transitions.push(invariant);
                }
            }
            "property" if next_is_ident => {
                p.expect_attrs_empty(&attrs, "property")?;
                p.bump();
                program.properties.push(p.property()?);
            }
            "spec" if next_is_ident => {
                p.expect_attrs_empty(&attrs, "spec")?;
                p.bump();
                program.specs.push(p.spec(line)?);
            }
            "refines" if next_is_ident => {
                p.expect_attrs_empty(&attrs, "refines")?;
                p.bump();
                program.refinements.push(p.refines(line)?);
            }
            "monitor" if next_is_ident => {
                p.expect_attrs_empty(&attrs, "monitor")?;
                p.bump();
                program.monitors.push(p.monitor(line)?);
            }
            "model" if next_is_ident || p.peek_at_is(1, "{") => {
                p.expect_attrs_empty(&attrs, "model")?;
                p.bump();
                program.models.push(p.model_config(line)?);
            }
            "expect" if p.peek_at_is(1, "[") => {
                let slow = match render(&attrs).as_str() {
                    "" => false,
                    "# [ slow ]" => true,
                    _ => return Err(Error::at(line, "an `expect` takes only `#[slow]`")),
                };
                p.bump();
                program.expectations.push(p.expectation(slow, line)?);
            }
            _ => program.rust_items.push(p.rust_item(attrs)?),
        }
    }
    let monitors: Vec<String> = program.monitors.iter().map(|m| m.name.clone()).collect();
    for m in &program.monitors {
        program.ghosts.push(GhostGlobal {
            name: m.name.clone(),
            ty: toks(&format!("{}Monitor", m.name), m.line),
            init: toks("Default::default()", m.line),
            line: m.line,
        });
    }
    for proc in &mut program.procs {
        announce_to(&mut proc.body, &monitors)?;
    }
    Ok(program)
}

fn build_only(attrs: &[Token], what: &str, line: u32) -> Result<Option<Only>> {
    match render(attrs).as_str() {
        "" => Ok(None),
        "# [ model ]" => Ok(Some(Only::Model)),
        "# [ native ]" => Ok(Some(Only::Native)),
        _ => Err(Error::at(line, format!("a `{what}` takes only `#[model]` or `#[native]`"))),
    }
}

/// `announce E;` becomes ghost code that hands `E` to every monitor; each keeps the events of the
/// type it observes.
fn announce_to(stmts: &mut [Stmt], monitors: &[String]) -> Result<()> {
    for s in stmts {
        if let StmtKind::Announce(event) = &s.kind {
            if monitors.is_empty() {
                return Err(Error::at(s.line, "`announce` needs a `monitor` to observe it"));
            }
            let mut code = Vec::new();
            for m in monitors {
                code.extend(toks(&format!("{m}.observe(&("), s.line));
                code.extend(event.iter().cloned());
                code.extend(toks("));", s.line));
            }
            s.kind = StmtKind::Ghost(code);
            continue;
        }
        match &mut s.kind {
            StmtKind::Lock { body, .. }
            | StmtKind::While { body, .. }
            | StmtKind::Loop { body }
            | StmtKind::For { body, .. }
            | StmtKind::Block(body) => announce_to(body, monitors)?,
            StmtKind::If { then, otherwise, .. } => {
                announce_to(then, monitors)?;
                if let Some(o) = otherwise {
                    announce_to(o, monitors)?;
                }
            }
            StmtKind::Match { arms, .. } => {
                for (_, body) in arms {
                    announce_to(body, monitors)?;
                }
            }
            StmtKind::Receive { arms, timeout, .. } => {
                for arm in arms {
                    announce_to(&mut arm.body, monitors)?;
                }
                if let Some(timeout) = timeout {
                    announce_to(&mut timeout.body, monitors)?;
                }
            }
            _ => {}
        }
    }
    Ok(())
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

    fn index_range(&mut self) -> Result<Option<(String, Tokens, Tokens)>> {
        if !self.eat("[") {
            return Ok(None);
        }
        let var = self.ident()?;
        self.expect("in")?;
        let lo = self.until(&[".."])?;
        self.expect("..")?;
        let hi = self.until(&["]"])?;
        self.expect("]")?;
        Ok(Some((var, lo, hi)))
    }

    fn proc_header(&mut self, line: u32) -> Result<Proc> {
        let name = self.ident()?;
        let index = self.index_range()?;
        let mut proc = Proc {
            name,
            index,
            daemon: false,
            unfair: false,
            strong: false,
            mailbox: Mailbox::default(),
            only: None,
            body: Vec::new(),
            line,
        };
        while !self.peek_is("{") {
            let at = self.line();
            match self.ident()?.as_str() {
                "daemon" => proc.daemon = true,
                "unfair" => proc.unfair = true,
                "strong" => proc.strong = true,
                "mailbox" => {
                    self.expect("(")?;
                    loop {
                        match self.ident()?.as_str() {
                            "unordered" => proc.mailbox.unordered = true,
                            "lossy" => proc.mailbox.lossy = true,
                            "duplicating" => proc.mailbox.duplicating = true,
                            other => {
                                return Err(Error::at(
                                    at,
                                    format!("unknown mailbox discipline `{other}`: expected unordered, lossy or duplicating"),
                                ))
                            }
                        }
                        if !self.eat(",") {
                            break;
                        }
                    }
                    self.expect(")")?;
                }
                other => {
                    return Err(Error::at(at, format!("unknown modifier `{other}`: expected daemon, unfair, strong or mailbox(..)")))
                }
            }
        }
        if proc.unfair && proc.strong {
            return Err(Error::at(line, format!("`{}` cannot be both unfair and strong", proc.name)));
        }
        Ok(proc)
    }

    fn proc_item(&mut self, line: u32) -> Result<Proc> {
        let mut proc = self.proc_header(line)?;
        proc.body = self.block()?;
        Ok(proc)
    }

    /// A P-style machine, desugared to a `proc`: its `var`s become locals, and a loop runs the
    /// current state's `entry` once on arrival, then a `receive` over its handlers. A state with no
    /// handlers is final: the machine stops there.
    fn machine(&mut self, line: u32) -> Result<Proc> {
        let mut proc = self.proc_header(line)?;
        self.expect("{")?;
        let mut body = Vec::new();
        let mut states: Vec<MachineState> = Vec::new();
        let mut start = None;
        let names = self.machine_state_names()?;
        self.machine_states = Some(names.clone());
        while !self.eat("}") {
            let at = self.line();
            if self.eat("var") {
                let name = self.local_name()?;
                self.expect(":")?;
                let ty = self.until(&["="])?;
                self.expect("=")?;
                let init = self.until(&[";"])?;
                self.expect(";")?;
                body.push(Stmt {
                    line: at,
                    source: format!("var {name}"),
                    kind: StmtKind::Let { name, ty: Some(ty), ghost: false, rhs: Rhs::Expr(init) },
                });
                continue;
            }
            if self.eat("start") {
                if start.is_some() {
                    return Err(Error::at(at, "a machine has exactly one `start state`"));
                }
                start = Some(states.len());
            }
            self.expect("state")?;
            let name = self.ident()?;
            self.expect("{")?;
            let entry = if self.eat("entry") { Some(self.block()?) } else { None };
            let (arms, defers, timeout) = self.arms(true)?;
            self.fresh += 1;
            states.push(MachineState { name, line: at, id: self.fresh, entry, arms, defers, timeout });
        }
        self.machine_states = None;
        let start = start.ok_or_else(|| Error::at(line, format!("machine `{}` needs a `start state`", proc.name)))?;
        let stmt = |line: u32, kind: StmtKind| Stmt { line, source: String::new(), kind };
        let rust = |line: u32, text: &str| stmt(line, StmtKind::Rust(toks(text, line)));
        body.push(stmt(
            line,
            StmtKind::Let { name: "__dg_state".into(), ty: Some(toks("u32", line)), ghost: false, rhs: Rhs::Expr(toks(&start.to_string(), line)) },
        ));
        body.push(stmt(
            line,
            StmtKind::Let { name: "__dg_entered".into(), ty: Some(toks("bool", line)), ghost: false, rhs: Rhs::Expr(toks("false", line)) },
        ));
        let mut entries: Vec<Stmt> = Vec::new();
        let mut dispatch: Vec<Stmt> = Vec::new();
        for (k, state) in states.into_iter().enumerate().rev() {
            let cond = toks(&format!("__dg_state == {k}"), state.line);
            if let Some(entry) = state.entry {
                let otherwise = (!entries.is_empty()).then(|| std::mem::take(&mut entries));
                entries = vec![stmt(state.line, StmtKind::If { cond: cond.clone(), then: entry, otherwise })];
            }
            let run = if state.arms.is_empty() && state.defers.is_empty() && state.timeout.is_none() {
                vec![stmt(state.line, StmtKind::Return)]
            } else {
                vec![Stmt {
                    line: state.line,
                    source: format!("state {}", state.name),
                    kind: StmtKind::Receive { id: state.id, arms: state.arms, defers: state.defers, timeout: state.timeout },
                }]
            };
            let otherwise = (!dispatch.is_empty()).then(|| std::mem::take(&mut dispatch));
            dispatch = vec![stmt(state.line, StmtKind::If { cond, then: run, otherwise })];
        }
        let mut arrive = vec![rust(line, "__dg_entered = true;")];
        arrive.extend(entries);
        let step = stmt(line, StmtKind::If { cond: toks("!__dg_entered", line), then: arrive, otherwise: Some(dispatch) });
        body.push(stmt(line, StmtKind::Loop { body: vec![step] }));
        resolve_gotos(&mut body, &names)?;
        proc.body = body;
        Ok(proc)
    }

    fn machine_state_names(&self) -> Result<Vec<String>> {
        let mut names = Vec::new();
        let mut depth = 1;
        let mut i = self.at;
        while let Some(t) = self.tokens.get(i) {
            match t.text.as_str() {
                "{" | "(" | "[" if t.kind == Kind::Punct => depth += 1,
                "}" | ")" | "]" if t.kind == Kind::Punct => {
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                }
                "state" if depth == 1 && t.is_ident() => {
                    if let Some(name) = self.tokens.get(i + 1).filter(|n| n.is_ident()) {
                        names.push(name.text.clone());
                    }
                }
                _ => {}
            }
            i += 1;
        }
        Ok(names)
    }

    /// The arms of a `receive`, or a machine state's handlers (`on PATTERN ..`): each is
    /// `PATTERN [from NAME] [if GUARD] => { .. }`, plus `defer PATTERN;` and one optional
    /// `else [after(DURATION)] => { .. }` for the timeout. Consumes the closing brace.
    fn arms(&mut self, machine: bool) -> Result<(Vec<ReceiveArm>, Vec<Tokens>, Option<Timeout>)> {
        let (mut arms, mut defers, mut timeout) = (Vec::new(), Vec::new(), None);
        while !self.eat("}") {
            let at = self.line();
            if self.done() {
                return Err(Error::at(at, "unclosed receive"));
            }
            if self.eat("defer") {
                defers.push(self.until(&[";"])?);
                self.expect(";")?;
                continue;
            }
            if self.eat("else") {
                if timeout.is_some() {
                    return Err(Error::at(at, "a receive has at most one `else` (timeout) arm"));
                }
                let duration = if self.eat("after") {
                    let mut inner = self.balanced()?;
                    inner.remove(0);
                    inner.pop();
                    Some(inner)
                } else {
                    None
                };
                self.expect("=>")?;
                timeout = Some(Timeout { duration, body: self.block()? });
                self.eat(",");
                continue;
            }
            if machine && !self.eat("on") {
                return Err(Error::at(at, format!("expected `on`, `defer`, `else` or `}}` in a state, found `{}`", self.peek_text())));
            }
            let pattern = self.until(&["from", "if", "=>"])?;
            let from = if self.eat("from") { Some(self.local_name()?) } else { None };
            let guard = if self.eat("if") { Some(self.until(&["=>"])?) } else { None };
            self.expect("=>")?;
            if !self.peek_is("{") {
                return Err(Error::at(self.line(), "a receive arm's body is a block: `=> { .. }`"));
            }
            let body = self.block()?;
            self.eat(",");
            arms.push(ReceiveArm { pattern, from, guard, body });
        }
        Ok((arms, defers, timeout))
    }

    fn named_predicate(&mut self) -> Result<Invariant> {
        let name = self.ident()?;
        self.expect(":")?;
        let expr = quantify(&self.until(&[";"])?)?;
        self.expect(";")?;
        Ok(Invariant { name, expr })
    }

    fn property(&mut self) -> Result<Property> {
        let name = self.ident()?;
        let mut forall = None;
        if self.eat("for") {
            let var = self.ident()?;
            self.expect("in")?;
            let domain = self.until(&[":"])?;
            forall = Some((var, domain));
        }
        self.expect(":")?;
        let line = self.line();
        let body = self.until(&[";"])?;
        self.expect(";")?;
        let formula = if body.first().is_some_and(|t| t.is("always")) && body.get(1).is_some_and(|t| t.is("eventually")) {
            Temporal::AlwaysEventually { p: quantify(&body[2..])? }
        } else if body.first().is_some_and(|t| t.is("eventually")) {
            Temporal::Eventually { p: quantify(&body[1..])? }
        } else {
            let sides = split_top(&body, "~>");
            if sides.len() != 2 || sides.iter().any(|s| s.is_empty()) {
                return Err(Error::at(
                    line,
                    format!("property `{name}` must be `P ~> Q`, `always eventually P` or `eventually P`"),
                ));
            }
            Temporal::LeadsTo { p: quantify(&sides[0])?, q: quantify(&sides[1])? }
        };
        Ok(Property { name, forall, formula })
    }

    fn var(&mut self) -> Result<Var> {
        let name = self.ident()?;
        self.expect(":")?;
        let ty = self.until(&["="])?;
        self.expect("=")?;
        let init = self.until(&[";"])?;
        self.expect(";")?;
        Ok(Var { name, ty, init })
    }

    fn spec(&mut self, line: u32) -> Result<Spec> {
        let name = self.ident()?;
        self.expect("{")?;
        let mut spec = Spec { name, vars: Vec::new(), actions: Vec::new(), invariants: Vec::new(), properties: Vec::new() };
        while !self.eat("}") {
            let at = self.line();
            match self.peek_text().as_str() {
                "var" => {
                    self.bump();
                    spec.vars.push(self.var()?);
                }
                "invariant" => {
                    self.bump();
                    spec.invariants.push(self.named_predicate()?);
                }
                "property" => {
                    self.bump();
                    spec.properties.push(self.property()?);
                }
                "fair" | "action" => {
                    let fair = if self.eat("fair") {
                        Some(if self.eat("strong") { Fairness::Strong } else { Fairness::Weak })
                    } else {
                        None
                    };
                    self.expect("action")?;
                    let name = self.ident()?;
                    self.expect("(")?;
                    let mut params = Vec::new();
                    while !self.eat(")") {
                        let param = self.ident()?;
                        self.expect("in")?;
                        params.push((param, self.until(&[",", ")"])?));
                        self.eat(",");
                    }
                    let guard = if self.eat("when") { Some(quantify(&self.until(&["{"])?)?) } else { None };
                    let body = self.braced()?;
                    spec.actions.push(Action { name, fair, params, guard, body });
                }
                other => {
                    return Err(Error::at(at, format!("expected `var`, `action`, `invariant` or `property` in a spec, found `{other}`")))
                }
            }
        }
        if spec.actions.is_empty() {
            return Err(Error::at(line, format!("spec `{}` has no actions", spec.name)));
        }
        Ok(spec)
    }

    fn refines(&mut self, line: u32) -> Result<Refines> {
        let spec = self.ident()?;
        self.expect("{")?;
        let mut fields = Vec::new();
        while !self.eat("}") {
            let field = self.ident()?;
            self.expect(":")?;
            fields.push((field, quantify(&self.until(&[",", "}"])?)?));
            self.eat(",");
        }
        Ok(Refines { spec, fields, line })
    }

    fn monitor(&mut self, line: u32) -> Result<Monitor> {
        let name = self.ident()?;
        self.expect("observes")?;
        let observes = self.until(&["{"])?;
        self.expect("{")?;
        let mut monitor = Monitor { name, observes, vars: Vec::new(), start: 0, states: Vec::new(), line };
        let mut start = None;
        while !self.eat("}") {
            let at = self.line();
            if self.eat("var") {
                monitor.vars.push(self.var()?);
                continue;
            }
            if self.eat("start") {
                if start.is_some() {
                    return Err(Error::at(at, "a monitor has at most one `start state`"));
                }
                start = Some(monitor.states.len());
            }
            let hot = self.eat("hot");
            self.expect("state")?;
            let state = self.ident()?;
            self.expect("{")?;
            let mut handlers = Vec::new();
            while !self.eat("}") {
                self.expect("on")?;
                let pattern = self.until(&["if", "=>"])?;
                let guard = if self.eat("if") { Some(self.until(&["=>"])?) } else { None };
                self.expect("=>")?;
                let body = self.braced()?;
                self.eat(",");
                handlers.push(Handler { pattern, guard, body });
            }
            monitor.states.push(MonitorState { name: state, hot, handlers });
        }
        if monitor.states.is_empty() {
            return Err(Error::at(line, format!("monitor `{}` has no states", monitor.name)));
        }
        monitor.start = start.unwrap_or(0);
        let names: Vec<String> = monitor.states.iter().map(|s| s.name.clone()).collect();
        let state_enum = format!("{}State", monitor.name);
        for state in &mut monitor.states {
            for handler in &mut state.handlers {
                handler.body = monitor_gotos(&handler.body, &names, &state_enum)?;
            }
        }
        Ok(monitor)
    }

    fn model_config(&mut self, line: u32) -> Result<ModelConfig> {
        let name = if self.peek_is("{") { None } else { Some(self.ident()?) };
        self.expect("{")?;
        let mut values = Vec::new();
        while !self.eat("}") {
            let constant = self.ident()?;
            self.expect("=")?;
            values.push((constant, self.until(&[";"])?));
            self.expect(";")?;
        }
        Ok(ModelConfig { name, values, line })
    }

    fn expectation(&mut self, slow: bool, line: u32) -> Result<Expectation> {
        self.expect("[")?;
        let mut features = Vec::new();
        while !self.eat("]") {
            features.push(self.ident()?);
            self.eat(",");
        }
        let model = if self.eat("model") { Some(self.ident()?) } else { None };
        self.expect("=>")?;
        let verdict = match self.ident()?.as_str() {
            "pass" => Verdict::Pass,
            "violates" => Verdict::Violates(self.ident()?),
            "assertion" => Verdict::Assertion,
            "deadlock" => Verdict::Deadlock,
            other => {
                return Err(Error::at(line, format!("unknown verdict `{other}`: expected pass, violates NAME, assertion or deadlock")))
            }
        };
        self.expect(";")?;
        Ok(Expectation { features, model, verdict, slow, line })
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
            "load" => {
                let place = self.place()?;
                if self.eat("until") {
                    Op::LoadUntil(place, self.until(&[";"])?)
                } else {
                    Op::Load(place)
                }
            }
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
            "choose" => Op::Choose(self.until(&[";"])?),
            _ => unreachable!(),
        })
    }

    fn starts_op(&self) -> bool {
        self.peek().is_some_and(|t| t.is_ident() && OPS.contains(&t.text.as_str()))
            && !self.peek_at_is(1, "!")
            && !self.peek_at_is(1, "(")
            && !(self.peek_is("choose") && self.peek_at_is(1, "{"))
    }

    fn local_name(&mut self) -> Result<String> {
        let line = self.line();
        let name = self.ident()?;
        if name.starts_with("__") {
            return Err(Error::at(line, format!("`{name}`: names starting with `__` are reserved for the compiler")));
        }
        Ok(name)
    }

    fn stmt(&mut self) -> Result<Stmt> {
        let line = self.line();
        let start = self.at;
        let kind = self.stmt_kind()?;
        let source = pretty(&self.tokens[start..self.at.min(start + 24)]);
        Ok(Stmt { line, source, kind })
    }

    fn stmt_kind(&mut self) -> Result<StmtKind> {
        let line = self.line();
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
                let name = self.local_name()?;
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
                    let name = self.local_name()?;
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
                let until = if self.eat("until") { Some(self.until(&["{"])?) } else { None };
                Ok(StmtKind::Lock { name, until, body: self.block()? })
            }
            "send" => {
                self.bump();
                if self.peek_is("lossy") && !self.peek_at_is(1, "to") {
                    return Err(Error::at(line, "message loss belongs to the receiver: declare it `mailbox(lossy)`"));
                }
                let message = self.until(&["to"])?;
                if message.is_empty() {
                    return Err(Error::at(line, "`send` needs a message: `send MESSAGE to TARGET;`"));
                }
                self.expect("to")?;
                let target = self.until(&[";"])?;
                self.expect(";")?;
                Ok(StmtKind::Send { message, target })
            }
            "receive" => {
                self.bump();
                self.expect("{")?;
                let (arms, defers, timeout) = self.arms(false)?;
                self.fresh += 1;
                Ok(StmtKind::Receive { id: self.fresh, arms, defers, timeout })
            }
            "choose" if self.peek_at_is(1, "{") => {
                self.bump();
                self.bump();
                let mut branches: Vec<(String, Vec<Stmt>)> = Vec::new();
                while !self.eat("}") {
                    let name = self.ident()?;
                    if branches.iter().any(|(n, _)| *n == name) {
                        return Err(Error::at(self.line(), format!("`choose` has two branches named `{name}`")));
                    }
                    self.expect("=>")?;
                    branches.push((name, self.block()?));
                    self.eat(",");
                }
                if branches.len() < 2 {
                    return Err(Error::at(line, "`choose { .. }` needs at least two named branches"));
                }
                self.fresh += 1;
                let var = format!("__dg_choice_{}", self.fresh);
                let names: Vec<String> = branches.iter().map(|(n, _)| n.clone()).collect();
                let mut chain: Option<Vec<Stmt>> = None;
                for (k, (name, body)) in branches.into_iter().enumerate().rev() {
                    let kind = StmtKind::If { cond: toks(&format!("{var} == {k}"), line), then: body, otherwise: chain.take() };
                    chain = Some(vec![Stmt { line, source: format!("choose {name}"), kind }]);
                }
                let pick = Stmt {
                    line,
                    source: format!("choose {{ {} }}", names.join(", ")),
                    kind: StmtKind::Let {
                        name: var,
                        ty: Some(toks("usize", line)),
                        ghost: false,
                        rhs: Rhs::Op(Op::Choose(toks(&format!("0..{}", names.len()), line))),
                    },
                };
                let mut body = vec![pick];
                body.extend(chain.unwrap());
                Ok(StmtKind::Block(body))
            }
            "announce" => {
                self.bump();
                let event = self.until(&[";"])?;
                self.expect(";")?;
                Ok(StmtKind::Announce(event))
            }
            "goto" if self.machine_states.is_some() => {
                self.bump();
                let target = self.ident()?;
                self.expect(";")?;
                if !self.peek_is("}") {
                    return Err(Error::at(line, format!("`goto {target};` must be the last statement of its block")));
                }
                Ok(StmtKind::Goto(target))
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
                if matches!(op, Op::LoadUntil(..)) {
                    return Err(Error::at(line, "`load .. until` needs a name for the value: `let x: T = load S until COND;`"));
                }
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

struct MachineState {
    name: String,
    line: u32,
    id: usize,
    entry: Option<Vec<Stmt>>,
    arms: Vec<ReceiveArm>,
    defers: Vec<Tokens>,
    timeout: Option<Timeout>,
}

/// Replaces each `goto STATE;` with the assignments that make the machine's loop enter `STATE`.
fn resolve_gotos(stmts: &mut [Stmt], states: &[String]) -> Result<()> {
    for s in stmts {
        if let StmtKind::Goto(target) = &s.kind {
            let Some(k) = states.iter().position(|n| n == target) else {
                return Err(Error::at(s.line, format!("`goto {target}`: this machine has no state `{target}`")));
            };
            let assign = toks(&format!("__dg_state = {k}; __dg_entered = false;"), s.line);
            let (first, second) = assign.split_at(assign.iter().position(|t| t.is(";")).unwrap() + 1);
            s.kind = StmtKind::Block(vec![
                Stmt { line: s.line, source: s.source.clone(), kind: StmtKind::Rust(first.to_vec()) },
                Stmt { line: s.line, source: s.source.clone(), kind: StmtKind::Rust(second.to_vec()) },
            ]);
            continue;
        }
        match &mut s.kind {
            StmtKind::Lock { body, .. }
            | StmtKind::While { body, .. }
            | StmtKind::Loop { body }
            | StmtKind::For { body, .. }
            | StmtKind::Block(body) => resolve_gotos(body, states)?,
            StmtKind::If { then, otherwise, .. } => {
                resolve_gotos(then, states)?;
                if let Some(o) = otherwise {
                    resolve_gotos(o, states)?;
                }
            }
            StmtKind::Match { arms, .. } => {
                for (_, body) in arms {
                    resolve_gotos(body, states)?;
                }
            }
            StmtKind::Receive { arms, timeout, .. } => {
                for arm in arms {
                    resolve_gotos(&mut arm.body, states)?;
                }
                if let Some(timeout) = timeout {
                    resolve_gotos(&mut timeout.body, states)?;
                }
            }
            _ => {}
        }
    }
    Ok(())
}
