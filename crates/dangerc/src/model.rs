use std::fmt::Write;

use crate::ast::*;
use crate::diag::{Error, Result};
use crate::gen;
use crate::lexer::{render, Token};
use crate::native::escape;
use crate::sema::{free_identifiers, ProcInfo, Symbols};

const DONE: &str = "u32::MAX";

enum Term {
    Open,
    Goto(usize),
    Branch(String, usize, usize),
    Done,
}

struct Block {
    line: u32,
    describe: String,
    boundary: bool,
    head: String,
    label: Option<String>,
    locks: Vec<String>,
    code: Vec<String>,
    term: Term,
}

struct Lowerer<'a> {
    symbols: &'a Symbols,
    blocks: Vec<Block>,
    locks: Vec<String>,
    loops: Vec<(usize, usize)>,
}

pub fn generate(program: &Program, symbols: &Symbols, infos: &[ProcInfo], name: &str, fine: bool) -> Result<String> {
    let mut out = String::from(gen::LINT_ALLOWS);
    out.push_str("use danger_rt::{Invariant, LeadsTo, Refinement, RefinementOf, Status};\n");
    out.push_str("macro_rules! log { ($($t:tt)*) => {} }\n\n");
    out.push_str(&gen::rust_items(program, Only::Model));
    out.push_str(&gen::pid_module(program));
    writeln!(out, "const DONE: u32 = {DONE};\nconst FINE: bool = {fine};\n").unwrap();

    out.push_str("#[derive(Clone, PartialEq, Eq, Hash, Debug)]\npub struct Globals {\n");
    for s in &program.shared {
        match &s.kind {
            SharedKind::Mutex { inner } => {
                writeln!(out, "    pub {}: {},\n    pub {}__owner: Option<usize>,", s.name, render(inner), s.name).unwrap()
            }
            _ => writeln!(out, "    pub {}: {},", s.name, render(&s.ty)).unwrap(),
        }
    }
    for g in &program.ghosts {
        writeln!(out, "    pub {}: {},", g.name, render(&g.ty)).unwrap();
    }
    out.push_str("}\n\nimpl Globals {\n    fn new() -> Self {\n        Globals {\n");
    for s in &program.shared {
        writeln!(out, "            {}: {},", s.name, render(&s.init)).unwrap();
        if matches!(s.kind, SharedKind::Mutex { .. }) {
            writeln!(out, "            {}__owner: None,", s.name).unwrap();
        }
    }
    for g in &program.ghosts {
        writeln!(out, "            {}: {},", g.name, render(&g.init)).unwrap();
    }
    out.push_str("        }\n    }\n}\n\n");

    out.push_str("fn __unlock(g: &mut Globals, lock: usize) {\n    match lock {\n");
    for (k, name) in symbols.mutexes.keys().enumerate() {
        writeln!(out, "        {k} => g.{name}__owner = None,").unwrap();
    }
    out.push_str("        _ => unreachable!(),\n    }\n}\n\n");

    out.push_str("fn __unordered(pid: usize) -> bool {\n");
    for proc in &program.procs {
        if proc.unordered {
            writeln!(out, "    if pid >= pid::base_{0}() && pid < pid::base_{0}() + pid::count_{0}() {{ return true; }}", proc.name)
                .unwrap();
        }
    }
    out.push_str("    false\n}\n\n");

    for (proc, info) in program.procs.iter().zip(infos) {
        out.push_str(&process(proc, info, symbols)?);
    }

    out.push_str("#[derive(Clone, PartialEq, Eq, Hash, Debug)]\npub struct State {\n    pub g: Globals,\n");
    for proc in &program.procs {
        writeln!(out, "    pub {0}: Vec<{0}Locals>,", proc.name).unwrap();
    }
    out.push_str("    pub net: danger_rt::Net<Msg>,\n}\n\n");

    out.push_str(&model_impl(program, symbols, infos));
    for r in &program.refinements {
        let view = gen::state_view(program, symbols, "__s");
        let ty = render(&r.abstract_type);
        writeln!(out, "fn refmap_{}(__s: &State) -> {ty} {{\n{view}{}\n}}", r.name, render(&r.map)).unwrap();
        writeln!(out, "fn refinit_{}({}: &{ty}) -> bool {{ {} }}", r.name, r.init_param, render(&r.init)).unwrap();
        writeln!(
            out,
            "fn refnext_{}({}: &{ty}, {}: &{ty}) -> bool {{ {} }}\n",
            r.name,
            r.next_params.0,
            r.next_params.1,
            render(&r.next)
        )
        .unwrap();
    }
    writeln!(out, "fn main() {{ danger_rt::check::<TheModel>(\"{name}\", danger_rt::Options::from_args()); }}").unwrap();
    Ok(out)
}

fn process(proc: &Proc, info: &ProcInfo, symbols: &Symbols) -> Result<String> {
    let mut lowerer = Lowerer { symbols, blocks: Vec::new(), locks: Vec::new(), loops: Vec::new() };
    let entry = lowerer.new_block(proc.line, "start".into(), true);
    let end = lowerer.lower(&proc.body, entry)?;
    lowerer.blocks[end].term = Term::Done;

    let n = &proc.name;
    let mut out = String::new();
    writeln!(
        out,
        "#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]\npub struct {n}Locals {{\n    pub pc: u32,\n    pub __pending: Vec<danger_rt::Pending<Msg>>,"
    )
    .unwrap();
    for h in &info.hoisted {
        writeln!(out, "    pub {}: {},", h.name, h.ty).unwrap();
    }
    out.push_str("}\n\n");

    writeln!(out, "impl {n}Locals {{").unwrap();
    out.push_str("    pub fn done(&self) -> bool { self.pc == DONE }\n");
    out.push_str("    pub fn at(&self, label: &str) -> bool {\n        match label {\n");
    let mut labels: Vec<(&str, Vec<usize>)> = Vec::new();
    for (id, b) in lowerer.blocks.iter().enumerate() {
        if let Some(l) = &b.label {
            match labels.iter_mut().find(|(name, _)| name == l) {
                Some((_, ids)) => ids.push(id),
                None => labels.push((l, vec![id])),
            }
        }
    }
    for (label, ids) in &labels {
        let pcs: Vec<String> = ids.iter().map(|i| format!("self.pc == {i}")).collect();
        writeln!(out, "            \"{label}\" => {},", pcs.join(" || ")).unwrap();
    }
    writeln!(out, "            other => panic!(\"{n} has no label `{{other}}`\"),\n        }}\n    }}\n}}\n").unwrap();

    writeln!(out, "fn location_{n}(pc: u32) -> &'static str {{\n    match pc {{").unwrap();
    for (id, b) in lowerer.blocks.iter().enumerate() {
        if b.boundary {
            writeln!(out, "        {id} => \"line {}: {}\",", b.line, escape_str(&b.describe)).unwrap();
        }
    }
    out.push_str("        DONE => \"done\",\n        _ => \"(inside a step)\",\n    }\n}\n\n");

    writeln!(
        out,
        "fn step_{n}(L: &mut {n}Locals, __g: &mut Globals, __net: &mut danger_rt::Net<Msg>, me: usize, __o: &mut danger_rt::Oracle) -> Status {{"
    )
    .unwrap();
    out.push_str(
        "    if !L.__pending.is_empty() {\n        match L.__pending.remove(0) {\n            danger_rt::Pending::Send(to, message) => __net.send(to, me, message, __unordered(to)),\n            danger_rt::Pending::Unlock(lock) => __unlock(__g, lock),\n        }\n        return Status::Ran;\n    }\n",
    );
    out.push_str("    if L.pc == DONE { return Status::Done; }\n    let mut __pc = L.pc;\n");
    for h in &info.hoisted {
        writeln!(out, "    let mut {0}: {1} = std::mem::take(&mut L.{0});", h.name, h.ty).unwrap();
    }
    out.push_str("    let mut __first = true;\n    let __status = 'run: loop {\n        __o.tick();\n        match __pc {\n");
    for (id, b) in lowerer.blocks.iter().enumerate() {
        writeln!(out, "            {id} => {{").unwrap();
        if b.boundary {
            out.push_str("                if !__first { break 'run Status::Ran; }\n                __first = false;\n");
        }
        if !b.head.is_empty() {
            writeln!(out, "                {}", b.head).unwrap();
        }
        out.push_str("                {\n");
        for lock in &b.locks {
            writeln!(out, "                    let {lock} = &mut __g.{lock};").unwrap();
        }
        for line in &b.code {
            writeln!(out, "                    {line}").unwrap();
        }
        let term = match &b.term {
            Term::Open => "unreachable!()".to_string(),
            Term::Goto(t) => format!("__pc = {t}; continue 'run;"),
            Term::Branch(cond, t, e) => format!("if {cond} {{ __pc = {t}; }} else {{ __pc = {e}; }} continue 'run;"),
            Term::Done => "__pc = DONE; break 'run Status::Ran;".to_string(),
        };
        writeln!(out, "                    {term}\n                }}\n            }}").unwrap();
    }
    out.push_str("            _ => unreachable!(),\n        }\n    };\n    L.pc = __pc;\n");
    for h in &info.hoisted {
        writeln!(out, "    L.{0} = {0};", h.name).unwrap();
    }
    out.push_str("    __status\n}\n\n");
    Ok(out)
}

fn escape_str(text: &str) -> String {
    text.replace('\\', "\\\\").replace('"', "\\\"")
}

fn place_model(place: &Place) -> String {
    match &place.index {
        Some(index) => format!("__g.{}[({}) as usize]", place.name, render(index)),
        None => format!("__g.{}", place.name),
    }
}

impl Lowerer<'_> {
    fn new_block(&mut self, line: u32, describe: String, boundary: bool) -> usize {
        self.blocks.push(Block {
            line,
            describe,
            boundary,
            head: String::new(),
            label: None,
            locks: self.locks.clone(),
            code: Vec::new(),
            term: Term::Open,
        });
        self.blocks.len() - 1
    }

    fn plain(&mut self, line: u32) -> usize {
        self.new_block(line, String::new(), false)
    }

    fn goto(&mut self, from: usize, to: usize) {
        if matches!(self.blocks[from].term, Term::Open) {
            self.blocks[from].term = Term::Goto(to);
        }
    }

    fn boundary(&mut self, cur: usize, s: &Stmt, head: String) -> usize {
        let b = self.new_block(s.line, s.source.clone(), true);
        self.blocks[b].head = head;
        self.goto(cur, b);
        b
    }

    fn op_expr(&self, op: &Op) -> String {
        match op {
            Op::Load(p) => place_model(p),
            Op::Cas(p, old, new) => format!(
                "{{ let __old = {}; let __new = {}; let __place = &mut {}; if *__place == __old {{ *__place = __new; true }} else {{ false }} }}",
                render(old),
                render(new),
                place_model(p)
            ),
            Op::Rmw(kind, p, v) => {
                let update = match kind {
                    Rmw::FetchAdd => "__previous.wrapping_add(__value)",
                    Rmw::FetchSub => "__previous.wrapping_sub(__value)",
                    Rmw::FetchOr => "__previous | __value",
                    Rmw::FetchAnd => "__previous & __value",
                    Rmw::Swap => "__value",
                };
                format!(
                    "{{ let __value = {}; let __place = &mut {}; let __previous = *__place; *__place = {update}; __previous }}",
                    render(v),
                    place_model(p)
                )
            }
            Op::Recv => "__net.receive(me, __o)".to_string(),
            Op::RecvTimeout => "__net.receive_or_timeout(me, __o)".to_string(),
            Op::Choose(range) => format!("__o.choose_range({})", render(range)),
        }
    }

    fn head_for(&self, op: &Op, target: Option<&str>) -> String {
        let blocking = if matches!(op, Op::Recv) {
            "if !__net.has_message(me) { break 'run Status::Blocked; } "
        } else {
            ""
        };
        match target {
            Some(name) => format!("{blocking}{name} = {};", self.op_expr(op)),
            None => format!("{blocking}let _ = {};", self.op_expr(op)),
        }
    }

    fn lower(&mut self, stmts: &[Stmt], mut cur: usize) -> Result<usize> {
        for s in stmts {
            if !(s.is_interleaving_point() || s.needs_lowering()) {
                let code = self.structured(s, true);
                self.blocks[cur].code.push(code);
                continue;
            }
            match &s.kind {
                StmtKind::Let { name, rhs: Rhs::Op(op), .. } | StmtKind::Assign { name, op } => {
                    let head = self.head_for(op, Some(name));
                    cur = self.boundary(cur, s, head);
                }
                StmtKind::OpStmt(op) => {
                    let head = self.head_for(op, None);
                    cur = self.boundary(cur, s, head);
                }
                StmtKind::Store { place, value } => {
                    let head = format!("{} = {};", place_model(place), render(value));
                    cur = self.boundary(cur, s, head);
                }
                StmtKind::Label(name) => {
                    cur = self.boundary(cur, s, String::new());
                    self.blocks[cur].label = Some(name.clone());
                }
                StmtKind::Lock { name, body } => {
                    let head = format!(
                        "if __g.{name}__owner.is_some() {{ break 'run Status::BlockedOnLock; }} __g.{name}__owner = Some(me);"
                    );
                    self.locks.push(name.clone());
                    let acquired = self.boundary(cur, s, head);
                    let last = self.lower(body, acquired)?;
                    self.locks.pop();
                    let index = self.symbols.mutexes.keys().position(|m| m == name).expect("sema checked the lock");
                    self.blocks[last]
                        .code
                        .push(format!("if FINE {{ L.__pending.push(danger_rt::Pending::Unlock({index})); }} else {{ __g.{name}__owner = None; }}"));
                    cur = last;
                }
                StmtKind::If { cond, then, otherwise } => {
                    if cond.first().is_some_and(|t| t.is("let")) {
                        return Err(Error::at(s.line, "`if let` may not contain an interleaving point (prototype limit)"));
                    }
                    let (t, e, join) = (self.plain(s.line), self.plain(s.line), self.plain(s.line));
                    self.blocks[cur].term = Term::Branch(render(cond), t, e);
                    let t_end = self.lower(then, t)?;
                    self.goto(t_end, join);
                    let e_end = self.lower(otherwise.as_deref().unwrap_or(&[]), e)?;
                    self.goto(e_end, join);
                    cur = join;
                }
                StmtKind::While { cond, body } => {
                    let (head, inside, exit) = (self.plain(s.line), self.plain(s.line), self.plain(s.line));
                    self.goto(cur, head);
                    self.blocks[head].term = Term::Branch(render(cond), inside, exit);
                    self.loops.push((exit, head));
                    let end = self.lower(body, inside)?;
                    self.loops.pop();
                    self.goto(end, head);
                    cur = exit;
                }
                StmtKind::Loop { body } => {
                    let (head, exit) = (self.plain(s.line), self.plain(s.line));
                    self.goto(cur, head);
                    self.loops.push((exit, head));
                    let end = self.lower(body, head)?;
                    self.loops.pop();
                    self.goto(end, head);
                    cur = exit;
                }
                StmtKind::For { var, iter, body, .. } => {
                    let split = top_level_range(iter)
                        .ok_or_else(|| Error::at(s.line, "a `for` loop containing an interleaving point must range over `lo..hi`"))?;
                    self.blocks[cur].code.push(format!(
                        "{var} = {}; __end_{var} = {};",
                        render(&iter[..split]),
                        render(&iter[split + 1..])
                    ));
                    let (head, inside, step, exit) =
                        (self.plain(s.line), self.plain(s.line), self.plain(s.line), self.plain(s.line));
                    self.goto(cur, head);
                    self.blocks[head].term = Term::Branch(format!("{var} < __end_{var}"), inside, exit);
                    self.blocks[step].code.push(format!("{var} += 1;"));
                    self.blocks[step].term = Term::Goto(head);
                    self.loops.push((exit, step));
                    let end = self.lower(body, inside)?;
                    self.loops.pop();
                    self.goto(end, step);
                    cur = exit;
                }
                StmtKind::Block(body) => cur = self.lower(body, cur)?,
                StmtKind::Break | StmtKind::Continue => {
                    let &(exit, again) = self.loops.last().expect("sema checks loop nesting");
                    let target = if matches!(s.kind, StmtKind::Break) { exit } else { again };
                    self.goto(cur, target);
                    cur = self.plain(s.line);
                }
                StmtKind::Return => {
                    if matches!(self.blocks[cur].term, Term::Open) {
                        self.blocks[cur].term = Term::Done;
                    }
                    cur = self.plain(s.line);
                }
                _ => return Err(Error::at(s.line, "this statement may not contain an interleaving point (prototype limit)")),
            }
        }
        Ok(cur)
    }

    fn ghost_code(&self, tokens: &[Token], value: bool) -> String {
        let mut taken: Vec<&str> = Vec::new();
        let mut bound = String::new();
        for t in free_identifiers(tokens) {
            let name = t.text.as_str();
            if taken.contains(&name) {
                continue;
            }
            if self.symbols.ghosts.contains_key(name) {
                write!(bound, "let mut {name} = std::mem::take(&mut __g.{name}); ").unwrap();
                taken.push(name);
            } else if let Some((_, is_array)) = self.symbols.atomics.get(name) {
                let reference = if *is_array { "&" } else { "" };
                write!(bound, "let {name} = {reference}__g.{name}; ").unwrap();
                taken.push(name);
            } else if self.symbols.mutexes.contains_key(name) && !self.locks.iter().any(|l| l == name) {
                write!(bound, "let {name} = &__g.{name}; ").unwrap();
                taken.push(name);
            }
        }
        let restore: String = taken
            .iter()
            .filter(|n| self.symbols.ghosts.contains_key(**n))
            .map(|n| format!("__g.{n} = {n}; "))
            .collect();
        if value {
            format!("{{ {bound}let __value = {{ {} }}; {restore}__value }}", render(tokens))
        } else {
            format!("{{ {bound}{{ {} }} {restore}}}", render(tokens))
        }
    }

    fn structured_block(&self, body: &[Stmt], tick: bool) -> String {
        let inner: Vec<String> = body.iter().map(|s| self.structured(s, false)).collect();
        let tick = if tick { "__o.tick(); " } else { "" };
        format!("{{ {tick}{} }}", inner.join(" "))
    }

    fn structured(&self, s: &Stmt, hoisted_level: bool) -> String {
        match &s.kind {
            StmtKind::Let { name, ghost: true, rhs: Rhs::Expr(e), .. } => format!("{name} = {};", self.ghost_code(e, true)),
            StmtKind::Let { name, ty, rhs, .. } => {
                let value = match rhs {
                    Rhs::Expr(e) => render(e),
                    Rhs::Op(op) => self.op_expr(op),
                };
                if hoisted_level {
                    format!("{name} = {value};")
                } else {
                    let ty = ty.as_ref().map(|t| format!(": {}", render(t))).unwrap_or_default();
                    format!("let mut {name}{ty} = {value};")
                }
            }
            StmtKind::Assign { name, op } => format!("{name} = {};", self.op_expr(op)),
            StmtKind::OpStmt(op) => format!("let _ = {};", self.op_expr(op)),
            StmtKind::Send { lossy, dest, message } => {
                let deliver = "if FINE { L.__pending.push(danger_rt::Pending::Send(__to, __message)); } else { __net.send(__to, me, __message, __unordered(__to)); }";
                let deliver = if *lossy { format!("if __o.choose(2) == 0 {{ {deliver} }}") } else { deliver.to_string() };
                format!("{{ let __to: usize = {}; let __message: Msg = {}; {deliver} }}", render(dest), render(message))
            }
            StmtKind::Ghost(tokens) => self.ghost_code(tokens, false),
            StmtKind::Assert(e) => {
                format!("assert!({}, \"assertion at line {}: {}\");", render(e), s.line, escape(&render(e)))
            }
            StmtKind::If { cond, then, otherwise } => {
                let mut text = format!("if {} {}", render(cond), self.structured_block(then, false));
                if let Some(o) = otherwise {
                    write!(text, " else {}", self.structured_block(o, false)).unwrap();
                }
                text
            }
            StmtKind::While { cond, body } => format!("while {} {}", render(cond), self.structured_block(body, true)),
            StmtKind::Loop { body } => format!("loop {}", self.structured_block(body, true)),
            StmtKind::For { var, iter, body, .. } => {
                format!("for {var} in {} {}", render(iter), self.structured_block(body, true))
            }
            StmtKind::Match { scrutinee, arms } => {
                let arms: Vec<String> = arms
                    .iter()
                    .map(|(pattern, body)| format!("{} => {}", render(pattern), self.structured_block(body, false)))
                    .collect();
                format!("match {} {{ {} }}", render(scrutinee), arms.join(" "))
            }
            StmtKind::Block(body) => self.structured_block(body, false),
            StmtKind::Break => "break;".into(),
            StmtKind::Continue => "continue;".into(),
            StmtKind::Rust(tokens) => render(tokens),
            StmtKind::Return | StmtKind::Store { .. } | StmtKind::Lock { .. } | StmtKind::Label(_) => {
                unreachable!("interleaving points and returns are always lowered")
            }
        }
    }
}

fn top_level_range(iter: &[Token]) -> Option<usize> {
    let mut depth = 0i32;
    for (i, t) in iter.iter().enumerate() {
        match t.text.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth -= 1,
            ".." if depth == 0 => return Some(i),
            _ => {}
        }
    }
    None
}

fn model_impl(program: &Program, symbols: &Symbols, infos: &[ProcInfo]) -> String {
    let mut out = String::from("pub struct TheModel;\n\nimpl danger_rt::Model for TheModel {\n    type State = State;\n\n");
    out.push_str("    fn init() -> State {\n        State {\n            g: Globals::new(),\n");
    for proc in &program.procs {
        let n = &proc.name;
        let index = match &proc.index {
            Some((var, _, _)) => format!("{var}: {} + k, ", gen::index_start(proc)),
            None => String::new(),
        };
        writeln!(out, "            {n}: (0..pid::count_{n}()).map(|k| {n}Locals {{ {index}..Default::default() }}).collect(),").unwrap();
    }
    out.push_str("            net: danger_rt::Net::new(pid::total()),\n        }\n    }\n\n");
    out.push_str("    fn processes(_: &State) -> usize { pid::total() }\n\n");

    let dispatch = |body: &dyn Fn(&Proc) -> String| -> String {
        let mut text = String::new();
        for proc in &program.procs {
            writeln!(
                text,
                "        if pid >= pid::base_{0}() && pid < pid::base_{0}() + pid::count_{0}() {{ let k = pid - pid::base_{0}(); {1} }}",
                proc.name,
                body(proc)
            )
            .unwrap();
        }
        text.push_str("        unreachable!(\"no process {pid}\")\n");
        text
    };
    out.push_str("    fn process_name(pid: usize) -> String {\n");
    out.push_str(&dispatch(&|p| match &p.index {
        Some(_) => format!("return format!(\"{}[{{}}]\", {} + k);", p.name, gen::index_start(p)),
        None => format!("return \"{}\".to_string();", p.name),
    }));
    out.push_str("    }\n\n    fn is_daemon(pid: usize) -> bool {\n");
    out.push_str(&dispatch(&|p| format!("return {};", p.daemon)));
    out.push_str("    }\n\n    fn is_fair(pid: usize) -> bool {\n");
    out.push_str(&dispatch(&|p| format!("return {};", !p.unfair)));
    out.push_str("    }\n\n    fn is_done(s: &State, pid: usize) -> bool {\n");
    out.push_str(&dispatch(&|p| format!("return s.{0}[k].pc == DONE && s.{0}[k].__pending.is_empty();", p.name)));
    out.push_str("    }\n\n    fn location(s: &State, pid: usize) -> String {\n");
    out.push_str(&dispatch(&|p| format!("return location_{0}(s.{0}[k].pc).to_string();", p.name)));
    out.push_str("    }\n\n    fn step(s: &mut State, pid: usize, o: &mut danger_rt::Oracle) -> Status {\n");
    out.push_str("        let State { g, net, .. } = s;\n");
    out.push_str(&dispatch(&|p| format!("return step_{0}(&mut s.{0}[k], g, net, pid, o);", p.name)));
    out.push_str("    }\n\n");

    out.push_str("    fn describe(s: &State) -> Vec<(String, String)> {\n        let mut d = Vec::new();\n");
    for sh in &program.shared {
        writeln!(out, "        d.push((\"{0}\".to_string(), format!(\"{{:?}}\", s.g.{0})));", sh.name).unwrap();
        if matches!(sh.kind, SharedKind::Mutex { .. }) {
            writeln!(
                out,
                "        d.push((\"{0} held by\".to_string(), s.g.{0}__owner.map_or(\"nobody\".to_string(), Self::process_name)));",
                sh.name
            )
            .unwrap();
        }
    }
    for g in &program.ghosts {
        writeln!(out, "        d.push((\"ghost {0}\".to_string(), format!(\"{{:?}}\", s.g.{0})));", g.name).unwrap();
    }
    for (proc, info) in program.procs.iter().zip(infos) {
        let start = gen::index_start(proc);
        writeln!(out, "        for (k, l) in s.{}.iter().enumerate() {{", proc.name).unwrap();
        let prefix = match &proc.index {
            Some(_) => format!("format!(\"{}[{{}}]\", {start} + k)", proc.name),
            None => format!("\"{}\".to_string()", proc.name),
        };
        writeln!(out, "            let who = {prefix};").unwrap();
        writeln!(out, "            d.push((format!(\"{{who}}.pc\"), location_{}(l.pc).to_string()));", proc.name).unwrap();
        out.push_str("            if FINE { d.push((format!(\"{who} pending\"), format!(\"{:?}\", l.__pending))); }\n");
        for h in &info.hoisted {
            if h.name.starts_with("__") || proc.index.as_ref().is_some_and(|(v, _, _)| *v == h.name) {
                continue;
            }
            let ghost = if h.ghost { "ghost " } else { "" };
            writeln!(out, "            d.push((format!(\"{ghost}{{who}}.{0}\"), format!(\"{{:?}}\", l.{0})));", h.name).unwrap();
        }
        out.push_str("        }\n");
    }
    if symbols.message_type_declared {
        out.push_str("        for p in 0..s.net.boxes.len() { d.push((format!(\"mailbox of {}\", Self::process_name(p)), format!(\"{:?}\", s.net.messages(p)))); }\n");
    }
    out.push_str("        d\n    }\n\n");

    let view = gen::state_view(program, symbols, "__s");
    out.push_str("    fn invariants() -> Vec<Invariant<State>> {\n        vec![\n");
    for inv in &program.invariants {
        writeln!(
            out,
            "            Invariant {{ name: \"{}\".to_string(), holds: Box::new(|__s: &State| {{ {view} {} }}) }},",
            inv.name,
            render(&inv.expr)
        )
        .unwrap();
    }
    out.push_str("        ]\n    }\n\n    fn properties() -> Vec<LeadsTo<State>> {\n        let mut all = Vec::new();\n");
    for prop in &program.properties {
        let (p, q) = match &prop.formula {
            Temporal::LeadsTo { p, q } => (render(p), render(q)),
            Temporal::AlwaysEventually { p } => ("true".to_string(), render(p)),
        };
        let (open, close, label) = match &prop.forall {
            Some((var, range)) => (
                format!("for {var} in {} {{", render(range)),
                "}".to_string(),
                format!("format!(\"{}[{{}}]\", {var})", prop.name),
            ),
            None => (String::new(), String::new(), format!("\"{}\".to_string()", prop.name)),
        };
        writeln!(
            out,
            "        {open} all.push(LeadsTo {{ name: {label}, p: Box::new(move |__s: &State| {{ {view} {p} }}), q: Box::new(move |__s: &State| {{ {view} {q} }}) }}); {close}"
        )
        .unwrap();
    }
    out.push_str("        all\n    }\n\n    fn refinements() -> Vec<Box<dyn Refinement<State>>> {\n        vec![\n");
    for r in &program.refinements {
        writeln!(
            out,
            "            Box::new(RefinementOf::<State, {ty}> {{ name: \"{0}\".to_string(), map: refmap_{0}, init: refinit_{0}, next: refnext_{0} }}),",
            r.name,
            ty = render(&r.abstract_type)
        )
        .unwrap();
    }
    out.push_str("        ]\n    }\n}\n\n");
    out
}
