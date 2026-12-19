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
    prologue: String,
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
    proc: &'a Proc,
    prologues: Vec<String>,
    blocks: Vec<Block>,
    locks: Vec<String>,
    loops: Vec<(usize, usize)>,
}

pub fn generate(program: &Program, symbols: &Symbols, infos: &[ProcInfo], name: &str) -> Result<String> {
    let mut out = String::from(gen::LINT_ALLOWS);
    out.push_str("use danger_rt::{Invariant, LeadsTo, Refinement, RefinementOf, Status, Transition};\n");
    out.push_str("macro_rules! log { ($($t:tt)*) => {} }\n\n");
    out.push_str(&gen::rust_items(program, Only::Model));
    out.push_str(&gen::pid_module(program));
    writeln!(out, "const DONE: u32 = {DONE};\n").unwrap();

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

    out.push_str("/// The receiver's mailbox discipline: (unordered, lossy, duplicating).\nfn __discipline(pid: usize) -> (bool, bool, bool) {\n");
    for proc in &program.procs {
        let m = proc.mailbox;
        writeln!(
            out,
            "    if pid >= pid::base_{0}() && pid < pid::base_{0}() + pid::count_{0}() {{ return ({1}, {2}, {3}); }}",
            proc.name, m.unordered, m.lossy, m.duplicating
        )
        .unwrap();
    }
    out.push_str("    unreachable!(\"no process {pid}\")\n}\n\n");
    out.push_str(
        "fn __deliver(net: &mut danger_rt::Net<Msg>, to: usize, from: usize, message: Msg, o: &mut danger_rt::Oracle) {\n    \
         let (unordered, lossy, duplicating) = __discipline(to);\n    \
         let copies = match (lossy, duplicating) { (false, false) => 1, (true, false) => o.choose(2), (false, true) => 1 + o.choose(2), (true, true) => o.choose(3) };\n    \
         for _ in 0..copies { net.send(to, from, message.clone(), unordered); }\n}\n\n",
    );
    for monitor in &program.monitors {
        out.push_str(&monitor_code(monitor));
    }
    for spec in &program.specs {
        out.push_str(&spec_code(spec)?);
    }

    for (proc, info) in program.procs.iter().zip(infos) {
        out.push_str(&process(proc, info, symbols)?);
    }

    out.push_str("#[derive(Clone, PartialEq, Eq, Hash, Debug)]\npub struct State {\n    pub g: Globals,\n");
    for proc in &program.procs {
        writeln!(out, "    pub {0}: Vec<{0}Locals>,", proc.name).unwrap();
    }
    out.push_str("    pub net: danger_rt::Net<Msg>,\n}\n\n");

    out.push_str(&gen::view_struct(program, symbols));
    out.push_str(&model_impl(program, symbols, infos));
    out.push_str("fn __is_initial(s: &State) -> bool {\n    static INITIAL: std::sync::OnceLock<State> = std::sync::OnceLock::new();\n    s == INITIAL.get_or_init(<TheModel as danger_rt::Model>::init)\n}\n\n");
    for r in &program.refinements {
        let view = gen::state_view(program, symbols, "__s");
        let fields: Vec<String> = r.fields.iter().map(|(f, e)| format!("{f}: {{ {} }}", render(e))).collect();
        writeln!(out, "fn refmap_{0}(__s: &State) -> {0} {{\n{view}{0} {{ {1} }}\n}}", r.spec, fields.join(", ")).unwrap();
        writeln!(out, "fn refinit_{0}(a: &{0}) -> bool {{ *a == {0}::init() }}", r.spec).unwrap();
        writeln!(out, "fn refnext_{0}(a: &{0}, b: &{0}) -> bool {{ a.successors().contains(b) }}\n", r.spec).unwrap();
    }
    out.push_str("fn main() {\n    let options = danger_rt::Options::from_args();\n    match std::env::var(\"DANGER_SPEC\").ok().as_deref() {\n        None => {\n");
    for r in &program.refinements {
        let spec = program.specs.iter().find(|s| s.name == r.spec).expect("sema checked the spec");
        if spec.actions.iter().any(|a| a.fair.is_some()) {
            writeln!(out, "            println!(\"refines {0}: checked for safety only; {0}'s fairness is not checked against the program\");", r.spec).unwrap();
        }
    }
    writeln!(out, "            danger_rt::check::<TheModel>(\"{name}\", options)\n        }}").unwrap();
    for spec in &program.specs {
        writeln!(out, "        Some(\"{0}\") => danger_rt::check::<{0}SpecModel>(\"spec {0}\", options),", spec.name).unwrap();
    }
    out.push_str("        Some(other) => {\n            eprintln!(\"no spec named {other}\");\n            std::process::exit(2);\n        }\n    }\n}\n");
    Ok(out)
}

fn process(proc: &Proc, info: &ProcInfo, symbols: &Symbols) -> Result<String> {
    let mut lowerer = Lowerer { symbols, proc, prologues: Vec::new(), blocks: Vec::new(), locks: Vec::new(), loops: Vec::new() };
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
        writeln!(out, "    pub fn at_{label}(&self) -> bool {{ {} }}", pcs.join(" || ")).unwrap();
    }
    out.push_str("}\n\n");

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
        "    if !L.__pending.is_empty() {\n        match L.__pending.remove(0) {\n            danger_rt::Pending::Send(to, message) => __deliver(__net, to, me, message, __o),\n            danger_rt::Pending::Unlock(lock) => __unlock(__g, lock),\n        }\n        return Status::Ran;\n    }\n",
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
        if !b.prologue.is_empty() {
            writeln!(out, "                {}", b.prologue).unwrap();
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
        let prologue = self.prologues.join(" ");
        self.blocks.push(Block {
            line,
            prologue,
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
            Op::LoadUntil(..) => unreachable!("`load .. until` is always an interleaving point, lowered by head_for"),
            Op::Choose(range) => format!("__o.choose_range({})", render(range)),
        }
    }

    fn head_for(&self, op: &Op, target: Option<&str>) -> String {
        match (op, target) {
            (Op::LoadUntil(place, cond), Some(name)) => {
                let place = place_model(place);
                format!("if !{{ let {name} = {place}; {} }} {{ break 'run Status::Blocked; }} {name} = {place};", render(cond))
            }
            (_, Some(name)) => format!("{name} = {};", self.op_expr(op)),
            (_, None) => format!("let _ = {};", self.op_expr(op)),
        }
    }

    /// Takes a message into `target`, an `Option<(sender, Msg)>`: `None` is the timeout. Without a
    /// timeout arm the process is disabled until a message is eligible.
    fn receive_head(&self, defers: &[Tokens], timeout: bool, target: &str) -> String {
        let deferred: String = defers.iter().map(|d| format!("{} => false, ", render(d))).collect();
        let wanted = format!("|__m: &Msg| -> bool {{ match __m.clone() {{ {deferred}_ => true }} }}");
        let block = if timeout {
            String::new()
        } else {
            format!("if !__net.has_eligible(me, {wanted}) {{ break 'run Status::Blocked; }} ")
        };
        format!("{block}{target} = __net.receive(me, {wanted}, {timeout}, __o);")
    }

    fn arm_head(arm: &ReceiveArm) -> String {
        let from = arm.from.as_ref().map(|f| format!("let {f}: usize = __from; ")).unwrap_or_default();
        let guard = match &arm.guard {
            Some(g) => format!(" if {{ {from}{} }}", render(g)),
            None => String::new(),
        };
        format!("{}{guard}", render(&arm.pattern))
    }

    fn unhandled(&self) -> String {
        format!("__other => panic!(\"{} received a message no arm handles: {{:?}}\", __other),", self.proc.name)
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
                StmtKind::Lock { name, until, body } => {
                    let condition = match until {
                        Some(cond) => format!("if !{{ let {name} = &__g.{name}; {} }} {{ break 'run Status::Blocked; }} ", render(cond)),
                        None => String::new(),
                    };
                    let head = format!(
                        "if __g.{name}__owner.is_some() {{ break 'run Status::BlockedOnLock; }} {condition}__g.{name}__owner = Some(me);"
                    );
                    self.locks.push(name.clone());
                    let acquired = self.boundary(cur, s, head);
                    let last = self.lower(body, acquired)?;
                    self.locks.pop();
                    let index = self.symbols.mutexes.keys().position(|m| m == name).expect("sema checked the lock");
                    self.blocks[last]
                        .code
                        .push(format!("if danger_rt::fine() {{ L.__pending.push(danger_rt::Pending::Unlock({index})); }} else {{ __g.{name}__owner = None; }}"));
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
                StmtKind::Receive { id, arms, defers, timeout } if s.receive_needs_arm_lowering() => {
                    let received = format!("__dg_received_{id}");
                    let arm = format!("__dg_arm_{id}");
                    let head = self.receive_head(defers, timeout.is_some(), &received);
                    cur = self.boundary(cur, s, head);
                    let heads: String = arms.iter().enumerate().map(|(k, a)| format!("{} => {k}, ", Self::arm_head(a))).collect();
                    let pick = format!(
                        "{arm} = match {received}.clone() {{ Some((__from, __m)) => match __m {{ {heads}{} }}, None => {} }};",
                        self.unhandled(),
                        arms.len()
                    );
                    self.blocks[cur].code.push(pick);
                    let join = self.plain(s.line);
                    let mut test = cur;
                    for (k, a) in arms.iter().enumerate() {
                        let from = a.from.as_ref().map(|f| format!("let {f}: usize = {received}.as_ref().unwrap().0;")).unwrap_or_default();
                        self.prologues.push(format!(
                            "let {} = {received}.clone().unwrap().1 else {{ unreachable!() }}; {from}",
                            render(&a.pattern)
                        ));
                        let body = self.plain(a.body.first().map_or(s.line, |b| b.line));
                        let end = self.lower(&a.body, body)?;
                        self.prologues.pop();
                        let next = self.plain(s.line);
                        self.blocks[test].term = Term::Branch(format!("{arm} == {k}"), body, next);
                        self.blocks[end].code.push(format!("{received} = None;"));
                        self.goto(end, join);
                        test = next;
                    }
                    match timeout {
                        Some(t) => {
                            let end = self.lower(&t.body, test)?;
                            self.goto(end, join);
                        }
                        None => self.goto(test, join),
                    }
                    cur = join;
                }
                StmtKind::Receive { arms, defers, timeout, .. } => {
                    let head = format!("let __got: Option<(usize, Msg)>; {}", self.receive_head(defers, timeout.is_some(), "__got"));
                    cur = self.boundary(cur, s, head);
                    let handled: Vec<String> = arms
                        .iter()
                        .map(|a| {
                            let from = a.from.as_ref().map(|f| format!("let {f}: usize = __from; ")).unwrap_or_default();
                            format!("{} => {{ {from}{} }}", Self::arm_head(a), self.structured_block(&a.body, false))
                        })
                        .collect();
                    let on_timeout = match timeout {
                        Some(t) => self.structured_block(&t.body, false),
                        None => "unreachable!()".to_string(),
                    };
                    let dispatch = format!(
                        "match __got {{ Some((__from, __m)) => match __m {{ {} {} }}, None => {on_timeout} }}",
                        handled.join(" "),
                        self.unhandled()
                    );
                    self.blocks[cur].code.push(dispatch);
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
            StmtKind::Send { message, target } => format!(
                "{{ let __to: usize = {}; let __message: Msg = {}; if danger_rt::fine() {{ L.__pending.push(danger_rt::Pending::Send(__to, __message)); }} else {{ __deliver(__net, __to, me, __message, __o); }} }}",
                gen::target(target, &self.symbols.procs),
                render(message)
            ),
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
            StmtKind::Return | StmtKind::Store { .. } | StmtKind::Lock { .. } | StmtKind::Label(_) | StmtKind::Receive { .. } => {
                unreachable!("interleaving points and returns are always lowered")
            }
            StmtKind::Announce(_) | StmtKind::Goto(_) => unreachable!("the parser desugars announce and goto"),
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
    out.push_str("    }\n\n    fn is_strong(pid: usize) -> bool {\n");
    out.push_str(&dispatch(&|p| format!("return {};", p.strong)));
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
        out.push_str("            if danger_rt::fine() { d.push((format!(\"{who} pending\"), format!(\"{:?}\", l.__pending))); }\n");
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
    out.push_str(&properties_code(&program.properties, &view, "State"));
    for m in &program.monitors {
        if m.states.iter().any(|s| s.hot) {
            writeln!(
                out,
                "        all.push(LeadsTo {{ name: \"{0}\".to_string(), p: Box::new(|_: &State| true), q: Box::new(|__s: &State| !__s.g.{0}.hot()) }});",
                m.name
            )
            .unwrap();
        }
    }
    out.push_str("        all\n    }\n\n    fn refinements() -> Vec<Box<dyn Refinement<State>>> {\n        vec![\n");
    for t in &program.transitions {
        writeln!(
            out,
            "            Box::new(Transition {{ name: \"{}\".to_string(), holds: Box::new(|__old: &State, __s: &State| {{ {view} let old = View::of(__old); {} }}) }}),",
            t.name,
            render(&t.expr)
        )
        .unwrap();
    }
    for r in &program.refinements {
        writeln!(
            out,
            "            Box::new(RefinementOf::<State, {0}> {{ name: \"{0}\".to_string(), map: refmap_{0}, init: refinit_{0}, next: refnext_{0} }}),",
            r.spec
        )
        .unwrap();
    }
    out.push_str("        ]\n    }\n}\n\n");
    out
}

fn properties_code(properties: &[Property], view: &str, state: &str) -> String {
    let mut out = String::new();
    for prop in properties {
        let (p, q) = match &prop.formula {
            Temporal::LeadsTo { p, q } => (render(p), render(q)),
            Temporal::AlwaysEventually { p } => ("true".to_string(), render(p)),
            Temporal::Eventually { p } => ("__is_initial(__s)".to_string(), render(p)),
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
            "        {open} all.push(LeadsTo {{ name: {label}, p: Box::new(move |__s: &{state}| {{ {view} {p} }}), q: Box::new(move |__s: &{state}| {{ {view} {q} }}) }}); {close}"
        )
        .unwrap();
    }
    out
}

/// A monitor: a ghost state machine that `announce` feeds. Its handlers run inside the announcing
/// step; a `hot` state is an obligation to leave, checked as `always eventually !hot`.
fn monitor_code(m: &Monitor) -> String {
    let n = &m.name;
    let names: Vec<&str> = m.states.iter().map(|s| s.name.as_str()).collect();
    let mut out = format!("#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]\npub enum {n}State {{ {} }}\n\n", names.join(", "));
    out.push_str(&format!("#[derive(Clone, PartialEq, Eq, Hash, Debug)]\npub struct {n}Monitor {{\n    pub state: {n}State,\n"));
    for v in &m.vars {
        writeln!(out, "    pub {}: {},", v.name, render(&v.ty)).unwrap();
    }
    out.push_str("}\n\n");
    let inits: String = m.vars.iter().map(|v| format!(" {}: {},", v.name, render(&v.init))).collect();
    writeln!(
        out,
        "impl Default for {n}Monitor {{\n    fn default() -> Self {{ {n}Monitor {{ state: {n}State::{},{inits} }} }}\n}}\n",
        names[m.start]
    )
    .unwrap();
    let hot: Vec<String> = m.states.iter().filter(|s| s.hot).map(|s| format!("{n}State::{}", s.name)).collect();
    let hot = if hot.is_empty() { "false".to_string() } else { format!("matches!(self.state, {})", hot.join(" | ")) };
    writeln!(out, "impl {n}Monitor {{\n    pub fn hot(&self) -> bool {{ {hot} }}\n").unwrap();
    writeln!(
        out,
        "    pub fn observe(&mut self, __event: &dyn std::any::Any) {{\n        let Some(__event) = __event.downcast_ref::<{}>() else {{ return; }};\n        let __event = __event.clone();\n        let mut __goto: Option<{n}State> = None;",
        render(&m.observes)
    )
    .unwrap();
    for v in &m.vars {
        writeln!(out, "        let mut {0} = self.{0}.clone();", v.name).unwrap();
    }
    out.push_str("        match self.state {\n");
    for state in &m.states {
        let handlers: String = state
            .handlers
            .iter()
            .map(|h| {
                let guard = h.guard.as_ref().map(|g| format!(" if {}", render(g))).unwrap_or_default();
                format!("{}{guard} => {{ {} }} ", render(&h.pattern), render(&h.body))
            })
            .collect();
        writeln!(out, "            {n}State::{} => match __event {{ {handlers}_ => {{}} }},", state.name).unwrap();
    }
    out.push_str("        }\n");
    for v in &m.vars {
        writeln!(out, "        self.{0} = {0};", v.name).unwrap();
    }
    out.push_str("        if let Some(next) = __goto { self.state = next; }\n    }\n}\n\n");
    out
}

/// A spec: its state struct, one successor function per action (each parameter ranges over its
/// domain, evaluated in the state before the step), and a model with one process per action, so
/// `danger check --spec NAME` explores it as TLC would and `fair` actions get their fairness.
fn spec_code(spec: &Spec) -> Result<String> {
    let n = &spec.name;
    let mut out = format!("#[derive(Clone, PartialEq, Eq, Hash, Debug)]\npub struct {n} {{\n");
    for v in &spec.vars {
        writeln!(out, "    pub {}: {},", v.name, render(&v.ty)).unwrap();
    }
    out.push_str("}\n\n");
    let inits: Vec<String> = spec.vars.iter().map(|v| format!("{}: {}", v.name, render(&v.init))).collect();
    let rebuild: Vec<&str> = spec.vars.iter().map(|v| v.name.as_str()).collect();
    writeln!(out, "impl {n} {{\n    pub fn init() -> Self {{ {n} {{ {} }} }}\n", inits.join(", ")).unwrap();
    let by_ref: String = spec.vars.iter().map(|v| format!("let {0} = &self.{0}; ", v.name)).collect();
    for a in &spec.actions {
        writeln!(out, "    pub fn action_{}(&self) -> Vec<Self> {{\n        let mut __out = Vec::new();", a.name).unwrap();
        for (k, (param, domain)) in a.params.iter().enumerate() {
            writeln!(
                out,
                "        let __domain_{k}: Vec<_> = {{ {by_ref}({}).into_iter().map(|__x| __x.clone()).collect() }};\n        for {param} in __domain_{k} {{",
                render(domain)
            )
            .unwrap();
        }
        for v in &spec.vars {
            writeln!(out, "        let mut {0} = self.{0}.clone();", v.name).unwrap();
        }
        let guard = a.guard.as_ref().map_or("true".to_string(), |g| render(g));
        writeln!(out, "        if {guard} {{ {} __out.push({n} {{ {} }}); }}", render(&a.body), rebuild.join(", ")).unwrap();
        for _ in &a.params {
            out.push_str("        }\n");
        }
        out.push_str("        __out\n    }\n\n");
    }
    let all: String = spec.actions.iter().map(|a| format!("all.extend(self.action_{}()); ", a.name)).collect();
    writeln!(out, "    pub fn successors(&self) -> Vec<Self> {{ let mut all = Vec::new(); {all}all }}\n}}\n").unwrap();

    let view: String = spec
        .vars
        .iter()
        .map(|v| {
            if gen::is_copy_prim(&render(&v.ty)) {
                format!("let {0} = __s.{0}; ", v.name)
            } else {
                format!("let {0} = &__s.{0}; ", v.name)
            }
        })
        .collect();
    let list = |f: &dyn Fn(&Action) -> String| spec.actions.iter().map(f).collect::<Vec<_>>().join(", ");
    writeln!(out, "pub struct {n}SpecModel;\n\nimpl danger_rt::Model for {n}SpecModel {{\n    type State = {n};").unwrap();
    writeln!(out, "    fn init() -> {n} {{ {n}::init() }}").unwrap();
    writeln!(out, "    fn processes(_: &{n}) -> usize {{ {} }}", spec.actions.len()).unwrap();
    writeln!(out, "    fn process_name(pid: usize) -> String {{ [{}][pid].to_string() }}", list(&|a| format!("\"{}\"", a.name))).unwrap();
    out.push_str("    fn is_daemon(_: usize) -> bool { true }\n");
    writeln!(out, "    fn is_fair(pid: usize) -> bool {{ [{}][pid] }}", list(&|a| a.fair.is_some().to_string())).unwrap();
    writeln!(out, "    fn is_strong(pid: usize) -> bool {{ [{}][pid] }}", list(&|a| (a.fair == Some(Fairness::Strong)).to_string()))
        .unwrap();
    writeln!(out, "    fn is_done(_: &{n}, _: usize) -> bool {{ false }}").unwrap();
    let arms: String = spec.actions.iter().enumerate().map(|(k, a)| format!("{k} => s.action_{}(), ", a.name)).collect();
    writeln!(
        out,
        "    fn step(s: &mut {n}, pid: usize, o: &mut danger_rt::Oracle) -> Status {{\n        let next = match pid {{ {arms}_ => unreachable!() }};\n        if next.is_empty() {{ return Status::Blocked; }}\n        let k = if next.len() == 1 {{ 0 }} else {{ o.choose(next.len()) }};\n        *s = next.into_iter().nth(k).unwrap();\n        Status::Ran\n    }}"
    )
    .unwrap();
    writeln!(out, "    fn location(_: &{n}, _: usize) -> String {{ String::new() }}").unwrap();
    let describe: String = spec.vars.iter().map(|v| format!("(\"{0}\".to_string(), format!(\"{{:?}}\", s.{0})), ", v.name)).collect();
    writeln!(out, "    fn describe(s: &{n}) -> Vec<(String, String)> {{ vec![{describe}] }}").unwrap();
    out.push_str("    fn invariants() -> Vec<Invariant<Self::State>> {\n        vec![\n");
    for inv in &spec.invariants {
        writeln!(
            out,
            "            Invariant {{ name: \"{}\".to_string(), holds: Box::new(|__s: &{n}| {{ {view}{} }}) }},",
            inv.name,
            render(&inv.expr)
        )
        .unwrap();
    }
    out.push_str("        ]\n    }\n    fn properties() -> Vec<LeadsTo<Self::State>> {\n        let mut all = Vec::new();\n");
    let props = properties_code(&spec.properties, &view, n).replace("__is_initial(__s)", &format!("*__s == {n}::init()"));
    out.push_str(&props);
    out.push_str("        all\n    }\n    fn refinements() -> Vec<Box<dyn Refinement<Self::State>>> { Vec::new() }\n}\n\n");
    Ok(out)
}
