use std::fmt::Write;

use crate::ast::*;
use crate::gen;
use crate::lexer::render;

fn atomic_type(prim: &str) -> String {
    let mut chars = prim.chars();
    let first = chars.next().unwrap().to_ascii_uppercase();
    format!("std::sync::atomic::Atomic{first}{}", chars.as_str())
}

pub fn generate(program: &Program, name: &str) -> String {
    let mut out = String::from(gen::LINT_ALLOWS);
    out.push_str("use std::sync::atomic::Ordering::SeqCst;\nmacro_rules! log { ($($t:tt)*) => { println!($($t)*) } }\n\n");
    out.push_str(&gen::rust_items(program, Only::Native));
    out.push_str(&gen::pid_module(program));

    out.push_str("\npub struct Globals {\n");
    for s in &program.shared {
        let ty = match &s.kind {
            SharedKind::Atomic { prim } => atomic_type(prim),
            SharedKind::AtomicArray { prim, len } => format!("[{}; {}]", atomic_type(prim), render(len)),
            SharedKind::Mutex { inner } => format!("std::sync::Mutex<{}>", render(inner)),
        };
        writeln!(out, "    pub {}: {ty},", s.name).unwrap();
        if matches!(s.kind, SharedKind::Mutex { .. }) {
            writeln!(out, "    pub {}__released: std::sync::Condvar,", s.name).unwrap();
        }
    }
    out.push_str("}\n\nimpl Globals {\n    fn new() -> Self {\n        Globals {\n");
    for s in &program.shared {
        let init = render(&s.init);
        let value = match &s.kind {
            SharedKind::Atomic { prim } => format!("{}::new({init})", atomic_type(prim)),
            SharedKind::AtomicArray { prim, len } => {
                format!("{{ let values: [{prim}; {}] = {init}; values.map({}::new) }}", render(len), atomic_type(prim))
            }
            SharedKind::Mutex { .. } => format!("std::sync::Mutex::new({init})"),
        };
        writeln!(out, "            {}: {value},", s.name).unwrap();
        if matches!(s.kind, SharedKind::Mutex { .. }) {
            writeln!(out, "            {}__released: std::sync::Condvar::new(),", s.name).unwrap();
        }
    }
    out.push_str("        }\n    }\n}\n\n");

    for proc in &program.procs {
        let index = proc.index.as_ref().map(|(var, _, _)| format!(", {var}: usize")).unwrap_or_default();
        writeln!(
            out,
            "fn proc_{}(__g: &'static Globals, __mailboxes: &'static danger_rt::native::Mailboxes<Msg>, me: usize{index}) {{",
            proc.name
        )
        .unwrap();
        let procs = program.procs.iter().map(|p| (p.name.clone(), p.index.is_some())).collect();
        let mut emitter = Emitter { out: String::new(), depth: 1, procs, name: proc.name.clone() };
        emitter.stmts(&proc.body);
        out.push_str(&emitter.out);
        out.push_str("}\n\n");
    }

    out.push_str("fn main() {\n    let started = std::time::Instant::now();\n");
    out.push_str("    let globals: &'static Globals = Box::leak(Box::new(Globals::new()));\n");
    out.push_str("    let mailboxes: &'static danger_rt::native::Mailboxes<Msg> = Box::leak(Box::new(danger_rt::native::Mailboxes::new(pid::total())));\n");
    out.push_str("    let mut waited_for = Vec::new();\n");
    for proc in &program.procs {
        let n = &proc.name;
        let start = gen::index_start(proc);
        let call = if proc.index.is_some() {
            format!("proc_{n}(globals, mailboxes, pid::base_{n}() + k, {start} + k)")
        } else {
            format!("proc_{n}(globals, mailboxes, pid::base_{n}())")
        };
        writeln!(out, "    for k in 0..pid::count_{n}() {{").unwrap();
        writeln!(out, "        let handle = std::thread::Builder::new().name(format!(\"{n}[{{k}}]\")).spawn(move || {call}).unwrap();").unwrap();
        if !proc.daemon {
            out.push_str("        waited_for.push(handle);\n");
        }
        out.push_str("    }\n");
    }
    writeln!(out, "    for handle in waited_for {{ handle.join().expect(\"a process panicked\"); }}").unwrap();
    writeln!(out, "    eprintln!(\"{name}: all non-daemon processes finished in {{:?}}\", started.elapsed());").unwrap();
    out.push_str("    std::process::exit(0);\n}\n");
    out
}

struct Emitter {
    out: String,
    depth: usize,
    procs: std::collections::BTreeMap<String, bool>,
    name: String,
}

pub fn place_native(place: &Place) -> String {
    match &place.index {
        Some(index) => format!("__g.{}[({}) as usize]", place.name, render(index)),
        None => format!("__g.{}", place.name),
    }
}

/// `load S until COND`: spins, then yields, until a load satisfies `COND`. Every store is visible to
/// the next load, so no wake-up can be lost.
fn load_until(name: &str, place: &Place, cond: &[crate::lexer::Token]) -> String {
    format!(
        "{{ let mut __attempt = 0u32; loop {{ let {name} = {}.load(SeqCst); if {} {{ break {name}; }} danger_rt::native::spin_wait(&mut __attempt); }} }}",
        place_native(place),
        render(cond)
    )
}

fn op_native(op: &Op) -> String {
    match op {
        Op::Load(p) => format!("{}.load(SeqCst)", place_native(p)),
        Op::Cas(p, old, new) => {
            format!("{}.compare_exchange({}, {}, SeqCst, SeqCst).is_ok()", place_native(p), render(old), render(new))
        }
        Op::Rmw(kind, p, v) => format!("{}.{}({}, SeqCst)", place_native(p), kind.method(), render(v)),
        Op::LoadUntil(..) => unreachable!("`load .. until` is emitted by load_until, which names its value"),
        Op::Choose(range) => format!("danger_rt::native::choose_range({})", render(range)),
    }
}

impl Emitter {
    fn line(&mut self, text: &str) {
        for _ in 0..self.depth {
            self.out.push_str("    ");
        }
        self.out.push_str(text);
        self.out.push('\n');
    }

    fn block(&mut self, head: &str, body: &[Stmt]) {
        self.line(&format!("{head} {{"));
        self.depth += 1;
        self.stmts(body);
        self.depth -= 1;
        self.line("}");
    }

    fn stmts(&mut self, stmts: &[Stmt]) {
        for s in stmts {
            self.stmt(s);
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        match &s.kind {
            StmtKind::Let { ghost: true, .. } | StmtKind::Ghost(_) | StmtKind::Label(_) => {}
            StmtKind::Let { name, ty, rhs, .. } => {
                let ty = ty.as_ref().map(|t| format!(": {}", render(t))).unwrap_or_default();
                let value = match rhs {
                    Rhs::Expr(e) => render(e),
                    Rhs::Op(Op::LoadUntil(place, cond)) => load_until(name, place, cond),
                    Rhs::Op(op) => op_native(op),
                };
                self.line(&format!("let mut {name}{ty} = {value};"));
            }
            StmtKind::Assign { name, op: Op::LoadUntil(place, cond) } => {
                self.line(&format!("{name} = {};", load_until(name, place, cond)))
            }
            StmtKind::Assign { name, op } => self.line(&format!("{name} = {};", op_native(op))),
            StmtKind::OpStmt(op) => self.line(&format!("{};", op_native(op))),
            StmtKind::Store { place, value } => {
                self.line(&format!("{}.store({}, SeqCst);", place_native(place), render(value)))
            }
            StmtKind::Lock { name, until, body } => {
                self.line("{");
                self.depth += 1;
                self.line(&format!("let mut __guard_{name} = __g.{name}.lock().unwrap();"));
                if let Some(cond) = until {
                    self.line(&format!(
                        "while !{{ let {name} = &*__guard_{name}; {} }} {{ __guard_{name} = __g.{name}__released.wait(__guard_{name}).unwrap(); }}",
                        render(cond)
                    ));
                }
                self.line("{");
                self.depth += 1;
                self.line(&format!("let {name} = &mut *__guard_{name};"));
                self.stmts(body);
                self.depth -= 1;
                self.line("}");
                self.line(&format!("drop(__guard_{name});"));
                self.line(&format!("__g.{name}__released.notify_all();"));
                self.depth -= 1;
                self.line("}");
            }
            StmtKind::Send { message, target } => self.line(&format!(
                "__mailboxes.send({}, me, {});",
                gen::target(target, &self.procs),
                render(message)
            )),
            StmtKind::Receive { arms, defers, timeout, .. } => {
                let deferred: String = defers.iter().map(|d| format!("{} => false, ", render(d))).collect();
                let wait = match timeout {
                    None => "None".to_string(),
                    Some(t) => match &t.duration {
                        Some(d) => format!("Some({})", render(d)),
                        None => "Some(std::time::Duration::from_millis(20))".to_string(),
                    },
                };
                self.line(&format!(
                    "match __mailboxes.receive(me, |__m: &Msg| match __m.clone() {{ {deferred}_ => true }}, {wait}) {{"
                ));
                self.depth += 1;
                self.line("Some((__from, __m)) => match __m {");
                self.depth += 1;
                for arm in arms {
                    let from = arm.from.as_ref().map(|f| format!("let {f}: usize = __from; ")).unwrap_or_default();
                    let guard = arm.guard.as_ref().map(|g| format!(" if {{ {from}{} }}", render(g))).unwrap_or_default();
                    self.line(&format!("{}{guard} => {{", render(&arm.pattern)));
                    self.depth += 1;
                    if !from.is_empty() {
                        self.line(&from);
                    }
                    self.stmts(&arm.body);
                    self.depth -= 1;
                    self.line("}");
                }
                self.line(&format!("__other => panic!(\"{} received a message no arm handles: {{:?}}\", __other),", self.name));
                self.depth -= 1;
                self.line("},");
                match timeout {
                    Some(t) => self.block("None =>", &t.body),
                    None => self.line("None => unreachable!(),"),
                }
                self.depth -= 1;
                self.line("}");
            }
            StmtKind::Announce(_) | StmtKind::Goto(_) => unreachable!("the parser desugars announce and goto"),
            StmtKind::Assert(e) => {
                self.line(&format!("assert!({}, \"assertion at line {}: {}\");", render(e), s.line, escape(&render(e))))
            }
            StmtKind::If { cond, then, otherwise } => {
                self.block(&format!("if {}", render(cond)), then);
                if let Some(o) = otherwise {
                    self.block("else", o);
                }
            }
            StmtKind::While { cond, body } => self.block(&format!("while {}", render(cond)), body),
            StmtKind::Loop { body } => self.block("loop", body),
            StmtKind::For { var, iter, body, .. } => self.block(&format!("for {var} in {}", render(iter)), body),
            StmtKind::Match { scrutinee, arms } => {
                self.line(&format!("match {} {{", render(scrutinee)));
                self.depth += 1;
                for (pattern, body) in arms {
                    self.block(&format!("{} =>", render(pattern)), body);
                }
                self.depth -= 1;
                self.line("}");
            }
            StmtKind::Block(body) => self.block("", body),
            StmtKind::Break => self.line("break;"),
            StmtKind::Continue => self.line("continue;"),
            StmtKind::Return => self.line("return;"),
            StmtKind::Rust(tokens) => self.line(&render(tokens)),
        }
    }
}

pub fn escape(text: &str) -> String {
    text.replace('\\', "\\\\").replace('"', "\\\"").replace('{', "{{").replace('}', "}}")
}
