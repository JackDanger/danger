//! `danger_rt::Model` impl, liveness properties, monitors, refinement specs, and vacuity antecedents.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use crate::ast::*;
use crate::diag::Result;
use crate::gen;
use crate::lexer::{render, Token};
use crate::messages::{Remembered, Seen};
use crate::sema::{ProcInfo, Symbols};

use super::checked::{checked_block_or_raw, checked_or_raw};
use super::lower::top_level_range;
use super::rows::row_type;
use super::types;

/// The step of the proc `restart` (src/parser/restarts.rs): the state the program starts in, with
/// the state of each spec that effects are bound to, every `aux` item and each kept `shared` item as
/// they were, and one restart more. A kept mutex keeps its value; no one holds it.
fn restart_step(program: &Program, restarts: &crate::ast::Restarts) -> String {
    let specs: Vec<String> = program.effects.iter().map(|e| e.spec.clone()).collect();
    let mut keep = String::new();
    for sh in &program.shared {
        if specs.contains(&sh.name) || restarts.keeps.contains(&sh.name) {
            write!(keep, "__fresh.g.{0} = s.g.{0}.clone(); ", sh.name).unwrap();
        }
    }
    for a in &program.auxes {
        write!(keep, "__fresh.g.{0} = s.g.{0}.clone(); ", a.name).unwrap();
    }
    format!(
        "        if pid == pid::base_restart() {{\n            if s.g.__dg_restarts >= ({}) as u64 {{ return __Status::Blocked; }}\n            let mut __fresh = <Self as danger_rt::Model>::init(); {keep}__fresh.g.__dg_restarts += 1; *s = __fresh;\n            return __Status::Ran;\n        }}\n",
        render(&restarts.count)
    )
}

pub(crate) struct WideDomain {
    pub spec: String,
    pub action: String,
    pub param: String,
    pub written: String,
    pub line: u32,
    pub count: u128,
}

impl WideDomain {
    pub(crate) fn message(&self) -> String {
        let _ = (&self.spec, self.line);
        format!(
            "action `{}` ranges parameter `{}` over `{}`, {} values; the explicit checker lists at most {} values per parameter, so it cannot enumerate this domain. Prove the spec with `danger prove`, or narrow the domain for `danger check`.",
            self.action,
            self.param,
            self.written,
            self.count,
            danger_rt::check::MOST_DOMAIN_VALUES
        )
    }
}

pub(crate) fn wide_spec_domain(program: &Program, only_spec: Option<&str>) -> Option<WideDomain> {
    let env = const_env(program);
    let specs: Vec<&Spec> = match only_spec {
        Some(name) => program.specs.iter().filter(|s| s.name == name).collect(),
        None => {
            let referenced: BTreeSet<&str> = program.refinements.iter().map(|r| r.spec.as_str()).collect();
            let chosen: Vec<&Spec> = program.specs.iter().filter(|s| referenced.contains(s.name.as_str())).collect();
            if !chosen.is_empty() {
                chosen
            } else if program.procs.is_empty() && program.specs.len() == 1 {
                vec![&program.specs[0]]
            } else {
                Vec::new()
            }
        }
    };
    let limit = danger_rt::check::MOST_DOMAIN_VALUES as u128;
    for spec in specs {
        for action in &spec.actions {
            for (param, domain) in &action.params {
                if let Some(count) = eval_range_len(domain, &env) {
                    if count > limit {
                        return Some(WideDomain {
                            spec: spec.name.clone(),
                            action: action.name.clone(),
                            param: param.clone(),
                            written: render(domain),
                            line: action.line,
                            count,
                        });
                    }
                }
            }
        }
    }
    None
}

fn const_env(program: &Program) -> BTreeMap<String, i128> {
    let mut env = BTreeMap::new();
    for p in &program.params {
        if let Some(v) = eval_const(&p.value, &env) {
            env.insert(p.name.clone(), v);
        }
    }
    for _ in 0..16 {
        let mut changed = false;
        for item in &program.rust_items {
            if item.keyword != "const" {
                continue;
            }
            let Some(name) = item.name.as_deref() else { continue };
            if env.contains_key(name) {
                continue;
            }
            let Some(eq) = item.body.iter().position(|t| t.text == "=") else { continue };
            let end = item.body.iter().position(|t| t.text == ";").unwrap_or(item.body.len());
            if eq + 1 >= end {
                continue;
            }
            if let Some(v) = eval_const(&item.body[eq + 1..end], &env) {
                env.insert(name.to_owned(), v);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    env
}

fn eval_range_len(tokens: &[Token], env: &BTreeMap<String, i128>) -> Option<u128> {
    let mut depth = 0usize;
    let mut split = None;
    let mut inclusive = false;
    for (i, t) in tokens.iter().enumerate() {
        match t.text.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth = depth.saturating_sub(1),
            ".." | "..=" if depth == 0 => {
                if split.is_some() {
                    return None;
                }
                split = Some(i);
                inclusive = t.text == "..=";
            }
            _ => {}
        }
    }
    let at = split?;
    let lo = eval_const(&tokens[..at], env)?;
    let hi = eval_const(&tokens[at + 1..], env)?;
    if hi < lo {
        return Some(0);
    }
    let diff = hi.checked_sub(lo)? as u128;
    if inclusive {
        diff.checked_add(1)
    } else {
        Some(diff)
    }
}

fn eval_const(tokens: &[Token], env: &BTreeMap<String, i128>) -> Option<i128> {
    let mut p = ConstParser { tokens, pos: 0, env };
    let val = p.parse_bitor()?;
    (p.pos == tokens.len()).then_some(val)
}

struct ConstParser<'a> {
    tokens: &'a [Token],
    pos: usize,
    env: &'a BTreeMap<String, i128>,
}

impl<'a> ConstParser<'a> {
    fn peek(&self) -> Option<&str> {
        self.tokens.get(self.pos).map(|t| t.text.as_str())
    }

    fn take(&mut self) -> Option<&'a str> {
        let s = self.tokens.get(self.pos).map(|t| t.text.as_str())?;
        self.pos += 1;
        Some(s)
    }

    fn parse_bitor(&mut self) -> Option<i128> {
        let mut lhs = self.parse_bitxor()?;
        while self.peek() == Some("|") {
            self.pos += 1;
            lhs |= self.parse_bitxor()?;
        }
        Some(lhs)
    }

    fn parse_bitxor(&mut self) -> Option<i128> {
        let mut lhs = self.parse_bitand()?;
        while self.peek() == Some("^") {
            self.pos += 1;
            lhs ^= self.parse_bitand()?;
        }
        Some(lhs)
    }

    fn parse_bitand(&mut self) -> Option<i128> {
        let mut lhs = self.parse_shift()?;
        while self.peek() == Some("&") {
            self.pos += 1;
            lhs &= self.parse_shift()?;
        }
        Some(lhs)
    }

    fn parse_shift(&mut self) -> Option<i128> {
        let mut lhs = self.parse_add()?;
        loop {
            match self.peek() {
                Some("<<") => {
                    self.pos += 1;
                    let rhs = self.parse_add()?;
                    let shift = u32::try_from(rhs).ok()?;
                    lhs = lhs.checked_shl(shift)?;
                }
                Some(">>") => {
                    self.pos += 1;
                    let rhs = self.parse_add()?;
                    let shift = u32::try_from(rhs).ok()?;
                    lhs = lhs.checked_shr(shift)?;
                }
                _ => return Some(lhs),
            }
        }
    }

    fn parse_add(&mut self) -> Option<i128> {
        let mut lhs = self.parse_mul()?;
        loop {
            match self.peek() {
                Some("+") => {
                    self.pos += 1;
                    lhs = lhs.checked_add(self.parse_mul()?)?;
                }
                Some("-") => {
                    self.pos += 1;
                    lhs = lhs.checked_sub(self.parse_mul()?)?;
                }
                _ => return Some(lhs),
            }
        }
    }

    fn parse_mul(&mut self) -> Option<i128> {
        let mut lhs = self.parse_cast()?;
        loop {
            match self.peek() {
                Some("*") => {
                    self.pos += 1;
                    lhs = lhs.checked_mul(self.parse_cast()?)?;
                }
                Some("/") => {
                    self.pos += 1;
                    let rhs = self.parse_cast()?;
                    lhs = lhs.checked_div(rhs)?;
                }
                Some("%") => {
                    self.pos += 1;
                    let rhs = self.parse_cast()?;
                    lhs = lhs.checked_rem(rhs)?;
                }
                _ => return Some(lhs),
            }
        }
    }

    fn parse_cast(&mut self) -> Option<i128> {
        let mut val = self.parse_unary()?;
        while self.peek() == Some("as") {
            self.pos += 1;
            let ty = self.take()?;
            val = cast_int(val, ty)?;
        }
        Some(val)
    }

    fn parse_unary(&mut self) -> Option<i128> {
        match self.peek() {
            Some("-") => {
                self.pos += 1;
                self.parse_unary()?.checked_neg()
            }
            Some("+") => {
                self.pos += 1;
                self.parse_unary()
            }
            _ => self.parse_atom(),
        }
    }

    fn parse_atom(&mut self) -> Option<i128> {
        let tok = self.take()?;
        if tok == "(" {
            let inner = self.parse_bitor()?;
            if self.take() != Some(")") {
                return None;
            }
            return Some(inner);
        }
        if self.peek() == Some("::") {
            self.pos += 1;
            let member = self.take()?;
            return assoc_const(tok, member);
        }
        if let Some(v) = parse_int_lit(tok) {
            return Some(v);
        }
        self.env.get(tok).copied()
    }
}

fn cast_int(val: i128, ty: &str) -> Option<i128> {
    Some(match ty {
        "u8" => (val as u8) as i128,
        "u16" => (val as u16) as i128,
        "u32" => (val as u32) as i128,
        "u64" => (val as u64) as i128,
        "usize" => (val as usize) as i128,
        "i8" => (val as i8) as i128,
        "i16" => (val as i16) as i128,
        "i32" => (val as i32) as i128,
        "i64" => (val as i64) as i128,
        "isize" => (val as isize) as i128,
        _ => return None,
    })
}

fn assoc_const(ty: &str, member: &str) -> Option<i128> {
    Some(match (ty, member) {
        ("u8", "MIN") | ("u16", "MIN") | ("u32", "MIN") | ("u64", "MIN") | ("usize", "MIN") => 0,
        ("u8", "MAX") => u8::MAX as i128,
        ("u16", "MAX") => u16::MAX as i128,
        ("u32", "MAX") => u32::MAX as i128,
        ("u64", "MAX") => u64::MAX as i128,
        ("usize", "MAX") => usize::MAX as i128,
        ("i8", "MIN") => i8::MIN as i128,
        ("i8", "MAX") => i8::MAX as i128,
        ("i16", "MIN") => i16::MIN as i128,
        ("i16", "MAX") => i16::MAX as i128,
        ("i32", "MIN") => i32::MIN as i128,
        ("i32", "MAX") => i32::MAX as i128,
        ("i64", "MIN") => i64::MIN as i128,
        ("i64", "MAX") => i64::MAX as i128,
        ("isize", "MIN") => isize::MIN as i128,
        ("isize", "MAX") => isize::MAX as i128,
        _ => return None,
    })
}

fn parse_int_lit(raw: &str) -> Option<i128> {
    let mut s = raw.replace('_', "");
    for suffix in ["u128", "i128", "usize", "isize", "u64", "i64", "u32", "i32", "u16", "i16", "u8", "i8"] {
        if let Some(stem) = s.strip_suffix(suffix) {
            if !stem.is_empty() {
                s = stem.to_owned();
                break;
            }
        }
    }
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        i128::from_str_radix(hex, 16).ok()
    } else if let Some(bin) = s.strip_prefix("0b").or_else(|| s.strip_prefix("0B")) {
        i128::from_str_radix(bin, 2).ok()
    } else if let Some(oct) = s.strip_prefix("0o").or_else(|| s.strip_prefix("0O")) {
        i128::from_str_radix(oct, 8).ok()
    } else if !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()) {
        s.parse::<i128>().ok()
    } else {
        None
    }
}

pub(super) fn model_impl(
    program: &Program,
    symbols: &Symbols,
    infos: &[ProcInfo],
    eliminated: &[BTreeSet<String>],
    constraints: &[Tokens],
    symmetry: &str,
    remembered: &Remembered,
) -> String {
    let has_mail = !symbols.message_types.is_empty();
    let has_pending = has_mail || !symbols.mutexes.is_empty();
    let mut out = String::from("pub struct __TheModel;\n\nimpl danger_rt::Model for __TheModel {\n    type State = __State;\n\n");
    out.push_str("    fn snapshots() -> Option<Box<dyn danger_rt::check::packed::Codec<__State>>> {\n        Some(Box::new(__Snapshots::default()))\n    }\n\n");
    out.push_str("    #[allow(clippy::needless_borrow)]\n    fn send_state() -> Option<danger_rt::check::SendState<__State>> {\n        use danger_rt::check::IsSend as _;\n        (&&danger_rt::check::MaybeSend::<__State>::new()).token()\n    }\n\n");
    out.push_str("    fn init() -> __State {\n        __State {\n            g: __Globals::new(),\n");
    for proc in &program.procs {
        let n = &proc.name;
        let index = match &proc.index {
            Some((var, _, _)) => format!("{var}: {} + k, ", gen::index_start(proc)),
            None => String::new(),
        };
        writeln!(out, "            {n}: (0..pid::count_{n}()).map(|k| __{n}Locals {{ {index}..Default::default() }}).collect(),").unwrap();
    }
    if has_mail {
        let open = if remembered.any(Seen::Sent) || remembered.any(Seen::Received) { "remembering" } else { "new" };
        write!(out, "            net: danger_rt::Net::{open}(pid::total()),\n        }}\n    }}\n\n").unwrap();
    } else {
        out.push_str("        }\n    }\n\n");
    }
    out.push_str("    fn processes(_: &__State) -> usize { pid::total() }\n\n");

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
    for f in program.fairness.iter().filter(|f| f.strength == Fairness::Strong) {
        match &f.member {
            Some(member) => writeln!(out, "        if pid == pid::{}(({}) as usize).index() {{ return true; }}", f.proc, render(member)).unwrap(),
            None => writeln!(out, "        if pid >= pid::base_{0}() && pid < pid::base_{0}() + pid::count_{0}() {{ return true; }}", f.proc).unwrap(),
        }
    }
    out.push_str("        false\n    }\n\n");
    if !program.idle.is_empty() {
        out.push_str("    fn is_idle(pid: usize) -> bool {\n");
        out.push_str(&dispatch(&|p| format!("return {};", program.idle.contains(&p.name))));
        out.push_str("    }\n\n");
    }
    let ticks: Vec<String> = program
        .properties
        .iter()
        .filter_map(|p| match &p.formula {
            Temporal::WithinTicks { ticks, .. } => {
                Some(format!("(\"{}\".to_string(), usize::try_from({}).expect(\"a number of ticks\"))", p.name, render(ticks)))
            }
            _ => None,
        })
        .collect();
    if !ticks.is_empty() {
        writeln!(out, "    fn tick_bounds() -> Vec<(String, usize)> {{\n        vec![{}]\n    }}\n", ticks.join(", ")).unwrap();
    }
    out.push_str("    fn is_done(s: &__State, pid: usize) -> bool {\n");
    out.push_str(&dispatch(&|p| {
        let unstarted = if p.dormant { "!s.g.__started[pid] || " } else { "" };
        if has_pending {
            format!("return {unstarted}(s.{0}[k].pc == __DONE && s.{0}[k].__pending.is_empty());", p.name)
        } else {
            format!("return {unstarted}(s.{0}[k].pc == __DONE);", p.name)
        }
    }));
    out.push_str("    }\n\n    fn location(s: &__State, pid: usize) -> String {\n");
    out.push_str(&dispatch(&|p| format!("return location_{0}(s.{0}[k].pc).to_string();", p.name)));
    out.push_str("    }\n\n    fn step(s: &mut __State, pid: usize, o: &mut danger_rt::Oracle) -> __Status {\n");
    let counted = !program.overtakes.is_empty();
    let view = gen::state_view(program, symbols, "__s");
    if counted {
        // Each bypass bound reads the state before the step and after it (ast::Overtake).
        let before: Vec<String> = program
            .overtakes
            .iter()
            .map(|o| format!("(__s.g.{} || (({}) && !({})), {})", o.on(), render(&o.waits), render(&o.until), render(&o.by)))
            .collect();
        writeln!(out, "        let __over_before = {{ let __s: &__State = &*s; {view} [{}] }};", before.join(", ")).unwrap();
        out.push_str("        let __status = (|s: &mut __State, o: &mut danger_rt::Oracle| -> __Status {\n");
    }
    if let Some(restarts) = &program.restarts {
        out.push_str(&restart_step(program, restarts));
    }
    if has_mail {
        out.push_str("        let __State { g, net, .. } = s;\n");
        out.push_str(&dispatch(&|p| format!("return step_{0}(&mut s.{0}[k], g, net, pid, o);", p.name)));
    } else {
        out.push_str("        let __State { g, .. } = s;\n");
        out.push_str(&dispatch(&|p| format!("return step_{0}(&mut s.{0}[k], g, pid, o);", p.name)));
    }
    if counted {
        out.push_str("        })(s, o);\n");
        let after: Vec<String> =
            program.overtakes.iter().map(|o| format!("({}, {}, {}, ({}) as u64)", render(&o.waits), render(&o.by), render(&o.until), render(&o.most))).collect();
        writeln!(out, "        let __over_after = {{ let __s: &__State = &*s; {view} [{}] }};", after.join(", ")).unwrap();
        for (k, o) in program.overtakes.iter().enumerate() {
            let (count, on) = (o.count(), o.on());
            writeln!(
                out,
                "        if matches!(__status, __Status::Ran) {{ let (__waiting, __was) = __over_before[{k}]; let (__w, __is, __done, __most) = __over_after[{k}]; \
                 s.g.{count} = if __done || !__waiting {{ 0 }} else if !__was && __is && s.g.{count} <= __most {{ s.g.{count} + 1 }} else {{ s.g.{count} }}; \
                 s.g.{on} = !__done && (__waiting || __w); }}"
            )
            .unwrap();
        }
        out.push_str("        __status\n");
    }
    out.push_str("    }\n\n");

    out.push_str("    fn describe(s: &__State) -> Vec<(String, String)> {\n        let mut d = Vec::new();\n");
    for sh in &program.shared {
        writeln!(out, "        d.push((\"{0}\".to_string(), format!(\"{{:?}}\", s.g.{0})));", sh.name).unwrap();
        if matches!(sh.kind, SharedKind::Mutex { len: Some(_), .. }) {
            writeln!(
                out,
                "        d.push((\"{0} held by\".to_string(), format!(\"[{{}}]\", s.g.{0}__owner.iter().map(|o| o.map_or(\"nobody\".to_string(), Self::process_name)).collect::<Vec<_>>().join(\", \"))));",
                sh.name
            )
            .unwrap();
        } else if matches!(sh.kind, SharedKind::Mutex { .. }) {
            writeln!(
                out,
                "        d.push((\"{0} held by\".to_string(), s.g.{0}__owner.map_or(\"nobody\".to_string(), Self::process_name)));",
                sh.name
            )
            .unwrap();
        }
    }
    for a in &program.auxes {
        writeln!(out, "        d.push((\"aux {0}\".to_string(), format!(\"{{:?}}\", s.g.{0})));", a.name).unwrap();
    }
    for ((proc, info), elim) in program.procs.iter().zip(infos).zip(eliminated) {
        let start = gen::index_start(proc);
        writeln!(out, "        for (k, l) in s.{}.iter().enumerate() {{", proc.name).unwrap();
        let prefix = match &proc.index {
            Some(_) => format!("format!(\"{}[{{}}]\", {start} + k)", proc.name),
            None => format!("\"{}\".to_string()", proc.name),
        };
        writeln!(out, "            let who = {prefix};").unwrap();
        writeln!(out, "            d.push((format!(\"{{who}}.pc\"), location_{}(l.pc).to_string()));", proc.name).unwrap();
        if has_pending {
            out.push_str("            if danger_rt::fine() { d.push((format!(\"{who} pending\"), format!(\"{:?}\", l.__pending))); }\n");
        }
        for h in &info.hoisted {
            if elim.contains(&h.name) || h.name.starts_with("__") || proc.index.as_ref().is_some_and(|(v, _, _)| *v == h.name) {
                continue;
            }
            let aux = if h.aux { "aux " } else { "" };
            writeln!(out, "            d.push((format!(\"{aux}{{who}}.{0}\"), format!(\"{{:?}}\", l.{0})));", h.name).unwrap();
        }
        out.push_str("        }\n");
    }
    if !symbols.message_types.is_empty() {
        out.push_str("        for p in 0..s.net.boxes.len() { d.push((format!(\"mailbox of {}\", Self::process_name(p)), format!(\"{:?}\", s.net.messages(p)))); }\n");
    }
    out.push_str("        d\n    }\n\n");

    let view = gen::state_view(program, symbols, "__s");
    out.push_str("    fn invariants() -> Vec<__Invariant<__State>> {\n        vec![\n");
    for inv in &program.invariants {
        writeln!(
            out,
            "            __Invariant {{ name: \"{}\".to_string(), holds: Box::new(|__s: &__State| {{ {view} {} }}) }},",
            inv.name,
            checked_or_raw(&inv.expr)
        )
        .unwrap();
    }
    out.push_str("        ]\n    }\n\n");
    out.push_str(&antecedents_code(&program.invariants, &program.covers, &crate::vacuity::fixed_names(program), &view, "__State"));
    out.push_str(&transition_antecedents_code(&program.transitions, &crate::vacuity::fixed_names(program), &view, "__State"));
    out.push_str("    fn constraints() -> Vec<__Invariant<__State>> {\n        vec![\n");
    for (k, c) in constraints.iter().enumerate() {
        writeln!(out, "            __Invariant {{ name: \"constraint {k}\".to_string(), holds: Box::new(|__s: &__State| {{ {view} {} }}) }},", checked_or_raw(c)).unwrap();
    }
    out.push_str("        ]\n    }\n\n    fn properties() -> Vec<__LeadsTo<__State>> {\n        let mut all = Vec::new();\n");
    out.push_str(&properties_code(&program.properties, &crate::vacuity::fixed_names(program), &view, "__State"));
    out.push_str(&properties_code(&program.relied, &crate::vacuity::fixed_names(program), &view, "__State"));
    for m in &program.monitors {
        if m.states.iter().any(|s| s.hot) {
            writeln!(
                out,
                "        all.push(__LeadsTo {{ name: \"{0}\".to_string(), p: Box::new(|_: &__State| true), q: Box::new(|__s: &__State| !__s.g.{0}.hot()), within: None }});",
                m.name
            )
            .unwrap();
        }
    }
    out.push_str("        all\n    }\n\n    fn persistence() -> Vec<__Invariant<__State>> {\n        let mut all = Vec::new();\n");
    out.push_str(&persistence_code(&program.properties, &view, "__State"));
    if has_mail {
        out.push_str("        all\n    }\n\n    fn leaked(s: &__State) -> Option<String> {\n");
        out.push_str("        for (p, mailbox) in s.net.boxes.iter().enumerate() {\n            if let Some((_, m)) = mailbox.iter().find(|(_, m)| m.is_linear()) {\n                return Some(format!(\"{} holds the linear message {:?}, and no process can move to receive it\", Self::process_name(p), m));\n            }\n        }\n        None\n    }\n\n");
    } else {
        out.push_str("        all\n    }\n\n    fn leaked(_: &__State) -> Option<String> { None }\n\n");
    }
    out.push_str(symmetry);
    out.push_str("    fn stands_apart(invariant: &str, pid: usize) -> bool {\n        let process = Self::process_name(pid);\n        let process = process.split('[').next().unwrap_or_default();\n        match invariant {\n");
    for (claim, procs) in crate::cone::apart(program).into_iter().filter(|(_, procs)| !procs.is_empty()) {
        writeln!(out, "            {claim:?} => {procs:?}.contains(&process),").unwrap();
    }
    out.push_str("            _ => false,\n        }\n    }\n\n");
    if symbols.weak_orderings() {
        let decides = crate::covered::covers(program);
        writeln!(out, "    fn weak_orderings() -> bool {{ true }}\n\n    fn mir_decides() -> bool {{ {decides} }}\n").unwrap();
    }
    out.push_str("    fn refinements() -> Vec<Box<dyn __Refinement<__State>>> {\n        vec![\n");
    for t in &program.transitions {
        writeln!(
            out,
            "            Box::new(__Transition {{ name: \"{}\".to_string(), holds: Box::new(|__old: &__State, __s: &__State| {{ {view} let old = __View::of(__old); {} }}) }}),",
            t.name,
            render(&t.expr)
        )
        .unwrap();
    }
    for r in &program.refinements {
        writeln!(
            out,
            "            Box::new({1}::<__State, {0}> {{ name: \"{0}\".to_string(), map: refmap_{0}, init: refinit_{0}, next: refnext_{0} }}),",
            r.spec,
            if r.linearizable.is_empty() { "__RefinementOf" } else { "danger_rt::check::Linearization" }
        )
        .unwrap();
    }
    out.push_str("        ]\n    }\n}\n\n");
    out
}

/// `refines T from S { field: EXPR, .. }`: S's state mapped to T's, which must be T's first state
/// at the start, and on each step of S stay as it is or take a step of T. A function per spec, which
/// its spec model's `refinements()` returns.
pub(super) fn spec_refinement_code(spec: &Spec, program: &Program) -> String {
    let n = &spec.name;
    let mut out = String::new();
    let mut boxed = Vec::new();
    for r in program.spec_refinements.iter().filter(|r| r.from.as_deref() == Some(n.as_str())) {
        let t = &r.spec;
        let view: String = spec
            .vars
            .iter()
            .map(|v| if gen::is_copy_prim(&render(&v.ty)) { format!("let {0} = __s.{0}; ", v.name) } else { format!("let {0} = &__s.{0}; ", v.name) })
            .collect();
        let fields: Vec<String> = r.fields.iter().map(|(f, e)| format!("{f}: ({}).clone()", render(e))).collect();
        writeln!(
            out,
            "#[allow(unused_variables, unused_parens, clippy::all)]\nfn __specmap_{n}_{t}(__s: &{n}) -> {t} {{ {view}{t} {{ {} }} }}\nfn __specinit_{n}_{t}(a: &{t}) -> bool {{ *a == {t}::init() }}\nfn __specnext_{n}_{t}(a: &{t}, b: &{t}) -> bool {{ a.successors().contains(b) }}",
            fields.join(", ")
        )
        .unwrap();
        boxed.push(format!(
            "Box::new(danger_rt::check::RefinementOf::<{n}, {t}> {{ name: \"{t}\".to_string(), map: __specmap_{n}_{t}, init: __specinit_{n}_{t}, next: __specnext_{n}_{t} }})"
        ));
    }
    writeln!(out, "fn __spec_refinements_{n}() -> Vec<Box<dyn __Refinement<{n}>>> {{ vec![{}] }}\n", boxed.join(", ")).unwrap();
    out
}

/// The name and the `for` loop around one property's instances.
fn instances(prop: &Property) -> (String, String, String) {
    match &prop.forall {
        Some((var, range)) => (format!("for {var} in {} {{", instance_range(range)), "}".to_string(), format!("format!(\"{}[{{}}]\", {var})", prop.name)),
        None => (String::new(), String::new(), format!("\"{}\".to_string()", prop.name)),
    }
}

/// A property's `for` loop iterates a proc set so that `{var}` can index the set's locals
/// Vec. A literal range like `0..3` leaves that variable open to usize inference; a
/// param-bounded range like `0..BACKENDS` fixes it at the param's own type, and the Vec
/// index then fails to compile. Cast both range ends to usize, which is a no-op where the
/// range was already of an index type.
fn instance_range(range: &[Token]) -> String {
    match top_level_range(range) {
        Some(i) if i > 0 && i + 1 < range.len() => {
            let (lo, hi) = (&range[..i], &range[i + 1..]);
            format!("({}) as usize..({}) as usize", render(lo), render(hi))
        }
        _ => render(range),
    }
}

fn properties_code(properties: &[Property], fixed: &std::collections::BTreeSet<String>, view: &str, state: &str) -> String {
    let mut out = String::new();
    for prop in properties {
        let (formula, within) = match &prop.formula {
            Temporal::Within { formula, steps } => (&**formula, format!("Some(usize::try_from({}).expect(\"a number of steps\"))", render(steps))),
            // The bound on ticks is `tick_bounds`'s; here it is a `leads_to`.
            Temporal::WithinTicks { formula, .. } => (&**formula, "None".to_owned()),
            formula => (formula, "None".to_owned()),
        };
        let (p, q) = match formula {
            // A left side gated by a param or variant alone is off on purpose where the gate is false:
            // the property then holds at once, and is not reported as never triggered.
            Temporal::LeadsTo { p, q } => match crate::vacuity::fixed_gate(p, fixed) {
                Some((gate, rest)) => (format!("if {gate} {{ {rest} }} else {{ true }}"), format!("if {gate} {{ {} }} else {{ true }}", render(q))),
                None => (checked_or_raw(p), checked_or_raw(q)),
            },
            Temporal::AlwaysEventually { p } => ("true".to_string(), checked_or_raw(p)),
            Temporal::Eventually { p } => ("__is_initial(__s)".to_string(), checked_or_raw(p)),
            Temporal::EventuallyAlways { .. } | Temporal::Within { .. } | Temporal::WithinTicks { .. } => continue,
        };
        let (open, close, label) = instances(prop);
        writeln!(
            out,
            "        {open} all.push(__LeadsTo {{ name: {label}, p: Box::new(move |__s: &{state}| {{ {view} {p} }}), q: Box::new(move |__s: &{state}| {{ {view} {q} }}), within: {within} }}); {close}"
        )
        .unwrap();
    }
    out
}

fn persistence_code(properties: &[Property], view: &str, state: &str) -> String {
    let mut out = String::new();
    for prop in properties {
        let Temporal::EventuallyAlways { p } = &prop.formula else { continue };
        let (open, close, label) = instances(prop);
        writeln!(
            out,
            "        {open} all.push(__Invariant {{ name: {label}, holds: Box::new(move |__s: &{state}| {{ {view} {} }}) }}); {close}",
            checked_or_raw(p)
        )
        .unwrap();
    }
    out
}

/// A monitor: an aux state machine that `announce(e)` feeds. Its handlers run inside the announcing
/// step; a `hot` state is an obligation to leave, checked as `always eventually !hot`.
pub(super) fn monitor_code(m: &Monitor) -> String {
    let n = &m.name;
    let names: Vec<&str> = m.states.iter().map(|s| s.name.as_str()).collect();
    let mut out = format!("#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]\npub enum __{n}State {{ {} }}\n\n", names.join(", "));
    out.push_str(&format!("#[derive(Clone, PartialEq, Eq, Hash, Debug)]\npub struct __{n}Monitor {{\n    pub state: __{n}State,\n"));
    for v in &m.vars {
        writeln!(out, "    pub {}: {},", v.name, render(&v.ty)).unwrap();
    }
    out.push_str("}\n\n");
    let inits: String = m.vars.iter().map(|v| format!(" {}: {},", v.name, render(&v.init))).collect();
    writeln!(
        out,
        "impl Default for __{n}Monitor {{\n    fn default() -> Self {{ __{n}Monitor {{ state: __{n}State::{},{inits} }} }}\n}}\n",
        names[m.start]
    )
    .unwrap();
    let hot: Vec<String> = m.states.iter().filter(|s| s.hot).map(|s| format!("__{n}State::{}", s.name)).collect();
    let hot = if hot.is_empty() { "false".to_string() } else { format!("matches!(self.state, {})", hot.join(" | ")) };
    writeln!(out, "impl __{n}Monitor {{\n    pub fn hot(&self) -> bool {{ {hot} }}\n").unwrap();
    writeln!(
        out,
        "    pub fn observe(&mut self, __event: &dyn std::any::Any) {{\n        let Some(__event) = __event.downcast_ref::<{}>() else {{ return; }};\n        let __event = __event.clone();\n        let mut __goto: Option<__{n}State> = None;",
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
        writeln!(out, "            __{n}State::{} => match __event {{ {handlers}_ => {{}} }},", state.name).unwrap();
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
pub(super) fn spec_code(program: &Program, spec: &Spec, refinements: &[Refines], sources: &[&str], fixed: &std::collections::BTreeSet<String>, names: &types::Names, constraints: &[Tokens]) -> Result<String> {
    let n = &spec.name;
    let by_program = refinements.iter().any(|r| r.spec == spec.name);
    let refined = by_program || !sources.is_empty();
    let mut out = format!("#[derive(Clone, PartialEq, Eq, Hash, Debug)]\npub struct {n} {{\n");
    for v in &spec.vars {
        writeln!(out, "    pub {}: {},", v.name, render(&v.ty)).unwrap();
    }
    out.push_str("}\n\n");
    if spec.vars.iter().all(|v| row_type(&render(&v.ty), names)) {
        let puts: String = spec.vars.iter().map(|v| format!("self.{}.put(out); ", v.name)).collect();
        let takes: String = spec.vars.iter().map(|v| format!("{}: danger_rt::check::rows::Words::take(input)?, ", v.name)).collect();
        writeln!(
            out,
            "impl danger_rt::check::rows::Words for {n} {{\n    fn put(&self, out: &mut Vec<u64>) {{ use danger_rt::check::rows::Words; {puts}}}\n    fn take(input: &mut danger_rt::check::rows::Take<'_>) -> Option<Self> {{ Some({n} {{ {takes}}}) }}\n}}\n"
        )
        .unwrap();
    }
    let inits: Vec<String> = spec.vars.iter().map(|v| format!("{}: {}", v.name, render(&v.init))).collect();
    let rebuild: Vec<&str> = spec.vars.iter().map(|v| v.name.as_str()).collect();
    writeln!(out, "impl {n} {{\n    pub fn init() -> Self {{ {n} {{ {} }} }}\n", inits.join(", ")).unwrap();
    // A domain reads the state: a word by value (`n..=n`), anything else by reference, or as a copy
    // where a domain borrows it (`f(&v)`), as a guard does.
    let by_ref_of = |a: &Action| -> String {
        let read_by: Vec<Token> = a.params.iter().flat_map(|(_, d)| d.iter()).cloned().collect();
        spec.vars
            .iter()
            .map(|v| if gen::is_copy_prim(&render(&v.ty)) { format!("let {0} = self.{0}; ", v.name) } else if crate::array_ref::guard_can_borrow_var(&read_by, &v.name) { format!("let {0} = &self.{0}; ", v.name) } else { format!("let {0} = self.{0}.clone(); ", v.name) })
            .collect()
    };
    for a in &spec.actions {
        let by_ref = by_ref_of(a);
        let bound = refinements
            .iter()
            .filter(|r| r.spec == spec.name)
            .flat_map(|r| &r.linearizable)
            .any(|p| p.action == a.name && (!p.arguments.is_empty() || p.response.as_ref().is_some_and(|resp| resp.spec_var.is_none())));
        let param_tys: Vec<String> = if bound {
            (0..a.params.len())
                .map(|k| {
                    a.types
                        .get(k)
                        .and_then(|t| t.as_ref())
                        .map(|t| render(t))
                        .or_else(|| crate::spec_proof::param_type(program, spec, a, k, &a.params[k].1))
                        .ok_or_else(|| {
                            crate::diag::Error::at(
                                a.line,
                                format!(
                                    "linearization action `{}` parameter `{}` needs an explicit type (`{}: T in ...`)",
                                    a.name, a.params[k].0, a.params[k].0
                                ),
                            )
                        })
                })
                .collect::<Result<Vec<_>>>()?
        } else {
            Vec::new()
        };
        writeln!(out, "    pub fn action_{}(&self) -> Vec<Self> {{", a.name).unwrap();
        if bound {
            let nones = vec!["None"; param_tys.len()].join(", ");
            let sig = param_tys
                .iter()
                .enumerate()
                .map(|(k, ty)| format!("__arg_{k}: Option<&{ty}>"))
                .collect::<Vec<_>>()
                .join(", ");
            writeln!(
                out,
                "        self.__bound_{0}({nones})\n    }}\n    fn __bound_{0}(&self, {sig}) -> Vec<Self> {{",
                a.name
            )
            .unwrap();
        }
        out.push_str("        let mut __out = Vec::new();\n");
        for (k, (param, domain)) in a.params.iter().enumerate() {
            writeln!(
                out,
                "        let __domain_{k}: Vec<{}> = {{ {by_ref}danger_rt::check::spec_domain(({}).into_iter().map(|__x| __x.clone()), {:?}, {:?}, {:?}) }};\n        for {param} in __domain_{k} {{",
                a.types.get(k).and_then(|t| t.as_ref()).map_or("_".to_string(), |t| render(t)),
                render(domain),
                a.name,
                param,
                render(domain)
            )
            .unwrap();
            if bound {
                writeln!(out, "        if __arg_{k}.is_some_and(|__want| *__want != {param}) {{ continue; }}").unwrap();
            }
        }
        if let Some(guard) = &a.guard {
            let mut deferred_clones = Vec::new();
            for v in &spec.vars {
                let copy = gen::is_copy_prim(&render(&v.ty));
                if copy {
                    writeln!(out, "        let {0} = self.{0};", v.name).unwrap();
                    deferred_clones.push(format!("let mut {0} = {0}; ", v.name));
                } else if !crate::array_ref::mentions_ident(guard, &v.name) {
                    deferred_clones.push(format!("let mut {0} = self.{0}.clone(); ", v.name));
                } else if crate::array_ref::guard_can_borrow_var(guard, &v.name) {
                    writeln!(out, "        let {0} = &self.{0};", v.name).unwrap();
                    deferred_clones.push(format!("let mut {0} = self.{0}.clone(); ", v.name));
                } else {
                    writeln!(out, "        let mut {0} = self.{0}.clone();", v.name).unwrap();
                }
            }
            writeln!(out, "        if {} {{ {}{} __out.push({n} {{ {} }}); }}", checked_or_raw(guard), deferred_clones.concat(), checked_block_or_raw(&a.body), rebuild.join(", ")).unwrap();
        } else {
            for v in &spec.vars {
                writeln!(out, "        let mut {0} = self.{0}.clone();", v.name).unwrap();
            }
            writeln!(out, "        {{ {} __out.push({n} {{ {} }}); }}", checked_block_or_raw(&a.body), rebuild.join(", ")).unwrap();
        }
        for _ in &a.params {
            out.push_str("        }\n");
        }
        out.push_str("        __out\n    }\n\n");
    }
    // For a trace: the parameters of each successor `action_NAME` makes, in its order (the body pushes one
    // successor for each parameter tuple whose guard holds, so the guard alone lines them up).
    for a in &spec.actions {
        let by_ref = by_ref_of(a);
        writeln!(out, "    #[allow(unused_mut, unused_variables)]\n    pub fn args_{}(&self) -> Vec<Vec<(String, String)>> {{\n        let mut __out = Vec::new();", a.name).unwrap();
        for (k, (param, domain)) in a.params.iter().enumerate() {
            writeln!(
                out,
                "        let __domain_{k}: Vec<{}> = {{ {by_ref}danger_rt::check::spec_domain(({}).into_iter().map(|__x| __x.clone()), {:?}, {:?}, {:?}) }};\n        for {param} in __domain_{k} {{",
                a.types.get(k).and_then(|t| t.as_ref()).map_or("_".to_string(), |t| render(t)),
                render(domain),
                a.name,
                param,
                render(domain)
            )
            .unwrap();
        }
        let shown: Vec<String> = a.params.iter().map(|(param, _)| format!("(\"{param}\".to_string(), format!(\"{{:?}}\", {param}))")).collect();
        if let Some(guard) = &a.guard {
            for v in &spec.vars {
                if !crate::array_ref::mentions_ident(guard, &v.name) {
                    continue;
                }
                if gen::is_copy_prim(&render(&v.ty)) {
                    writeln!(out, "        let {0} = self.{0};", v.name).unwrap();
                } else if crate::array_ref::guard_can_borrow_var(guard, &v.name) {
                    writeln!(out, "        let {0} = &self.{0};", v.name).unwrap();
                } else {
                    writeln!(out, "        let mut {0} = self.{0}.clone();", v.name).unwrap();
                }
            }
            writeln!(out, "        if {} {{ __out.push(vec![{}]); }}", checked_or_raw(guard), shown.join(", ")).unwrap();
        } else {
            writeln!(out, "        __out.push(vec![{}]);", shown.join(", ")).unwrap();
        }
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
    writeln!(out, "pub struct __{n}SpecModel;\n\nimpl danger_rt::Model for __{n}SpecModel {{\n    type State = {n};").unwrap();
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
        "    fn step(s: &mut {n}, pid: usize, o: &mut danger_rt::Oracle) -> __Status {{\n        let next = match pid {{ {arms}_ => unreachable!() }};\n        if next.is_empty() {{ return __Status::Blocked; }}\n        let k = if next.len() == 1 {{ 0 }} else {{ o.choose(next.len()) }};\n        *s = next.into_iter().nth(k).unwrap();\n        __Status::Ran\n    }}"
    )
    .unwrap();
    writeln!(out, "    fn steps(s: &{n}, pid: usize) -> Option<Vec<{n}>> {{ Some(match pid {{ {arms}_ => unreachable!() }}) }}").unwrap();
    let both: String = spec.actions.iter().enumerate().map(|(k, a)| format!("{k} => (s.action_{0}(), s.args_{0}()), ", a.name)).collect();
    writeln!(
        out,
        "    fn step_args(s: &{n}, pid: usize, next: &{n}) -> Option<Vec<(String, String)>> {{\n        let (succ, args) = match pid {{ {both}_ => unreachable!() }};\n        let k = succ.iter().position(|t| t == next)?;\n        args.into_iter().nth(k)\n    }}"
    )
    .unwrap();
    if spec.vars.iter().all(|v| row_type(&render(&v.ty), names)) {
        writeln!(out, "    fn rows() -> Option<danger_rt::check::rows::Rows<{n}>> {{ Some(danger_rt::check::rows::Rows::of()) }}").unwrap();
    }
    if let Some(normal_code) = spec_normal_code(spec, program)? {
        out.push_str(&normal_code);
    }
    if let Some((conflicts, enablers, visible)) = spec_por_table(spec, program, constraints) {
        let fmt = |v: &[u64]| v.iter().map(u64::to_string).collect::<Vec<_>>().join(", ");
        writeln!(
            out,
            "    fn stubborn_table() -> Option<danger_rt::check::PorTable> {{ Some(danger_rt::check::PorTable {{ conflicts: vec![{}], enablers: vec![{}], visible: {visible} }}) }}",
            fmt(&conflicts),
            fmt(&enablers)
        )
        .unwrap();
    }
    writeln!(out, "    fn location(_: &{n}, _: usize) -> String {{ String::new() }}").unwrap();
    let describe: String = spec.vars.iter().map(|v| format!("(\"{0}\".to_string(), format!(\"{{:?}}\", s.{0})), ", v.name)).collect();
    writeln!(out, "    fn describe(s: &{n}) -> Vec<(String, String)> {{ vec![{describe}] }}").unwrap();
    out.push_str("    fn invariants() -> Vec<__Invariant<Self::State>> {\n        vec![\n");
    for inv in &spec.invariants {
        writeln!(
            out,
            "            __Invariant {{ name: \"{}\".to_string(), holds: Box::new(|__s: &{n}| {{ {view}{} }}) }},",
            inv.name,
            checked_or_raw(&inv.expr)
        )
        .unwrap();
    }
    out.push_str("        ]\n    }\n");
    out.push_str(&antecedents_code(&spec.invariants, &spec.covers, fixed, &view, n));
    out.push_str("    fn properties() -> Vec<__LeadsTo<Self::State>> {\n        let mut all = Vec::new();\n");
    let props = properties_code(&spec.properties, fixed, &view, n).replace("__is_initial(__s)", &format!("*__s == {n}::init()"));
    out.push_str(&props);
    out.push_str("        all\n    }\n");
    // `refines T from THIS { .. }`: each is checked on every step of this spec (src/model.rs `spec_refinement_code`).
    writeln!(out, "    fn refinements() -> Vec<Box<dyn __Refinement<Self::State>>> {{ __spec_refinements_{n}() }}").unwrap();
    if refined {
        writeln!(
            out,
            "    fn constraints() -> Vec<__Invariant<{n}>> {{\n        match __WITHIN_{n}.get() {{\n            Some(reached) => vec![__Invariant {{ name: \"a state of the program\".to_string(), holds: Box::new(|s| reached.states.contains(s)) }}],\n            None => Vec::new(),\n        }}\n    }}"
        )
        .unwrap();
    }
    out.push_str("}\n\n");
    if refined {
        // What the program and each spec that refines this one map to, together.
        let mut each: Vec<String> = Vec::new();
        if by_program {
            each.push(format!("danger_rt::check::within::reached::<__TheModel, {n}>(refmap_{n})"));
        }
        for s in sources {
            each.push(format!("danger_rt::check::within::reached::<__{s}SpecModel, {n}>(__specmap_{s}_{n})"));
        }
        writeln!(
            out,
            "static __WITHIN_{n}: std::sync::OnceLock<danger_rt::check::within::Reached<{n}>> = std::sync::OnceLock::new();\n\nfn __within_{n}() -> &'static danger_rt::check::within::Reached<{n}> {{ __WITHIN_{n}.get_or_init(|| {{ let mut __all = danger_rt::check::within::Reached {{ states: std::collections::HashSet::new(), all: true }}; for __r in [{}] {{ __all.states.extend(__r.states); __all.all &= __r.all; }} __all }}) }}\n",
            each.join(", ")
        )
        .unwrap();
    }
    Ok(out)
}

/// `Model::antecedents`: the guard of each claim that is an implication (see [`crate::vacuity`]),
/// and each `cover` goal, whose name starts with `\u{1e}`.
fn antecedents_code(claims: &[Invariant], covers: &[Invariant], fixed: &std::collections::BTreeSet<String>, view: &str, state: &str) -> String {
    let goals = covers.iter().map(|goal| {
        let name = format!("\u{1e}{}", goal.name);
        format!("            __Invariant {{ name: {name:?}.to_string(), holds: Box::new(|__s: &{state}| {{ {view} {} }}) }},\n", checked_or_raw(&goal.expr))
    });
    let guards: Vec<String> = claims
        .iter()
        .filter_map(|claim| {
            let (rust, text) = crate::vacuity::antecedent(&claim.expr, fixed)?;
            let name = format!("{}\u{1f}{}", claim.name, text);
            Some(format!("            __Invariant {{ name: {name:?}.to_string(), holds: Box::new(|__s: &{state}| {{ {view} {} }}) }},\n", checked_or_raw(&rust)))
        })
        .chain(goals)
        .collect();
    if guards.is_empty() {
        return String::new();
    }
    format!("    fn antecedents() -> Vec<__Invariant<{state}>> {{\n        vec![\n{}        ]\n    }}\n\n", guards.concat())
}

fn transition_antecedents_code(transitions: &[Invariant], fixed: &std::collections::BTreeSet<String>, view: &str, state: &str) -> String {
    let guards: Vec<String> = transitions
        .iter()
        .filter_map(|claim| {
            let (rust, text) = crate::vacuity::antecedent(&claim.expr, fixed)?;
            let name = format!("{}\u{1f}{}", claim.name, text);
            Some(format!(
                "            __Transition {{ name: {name:?}.to_string(), holds: Box::new(|__old: &{state}, __s: &{state}| {{ {view} let old = __View::of(__old); {} }}) }},\n",
                checked_or_raw(&rust)
            ))
        })
        .collect();
    if guards.is_empty() {
        return String::new();
    }
    format!("    fn transition_antecedents() -> Vec<__Transition<{state}>> {{\n        vec![\n{}        ]\n    }}\n\n", guards.concat())
}

fn spec_normal_code(spec: &Spec, program: &Program) -> Result<Option<String>> {
    let Some(fn_name) = spec.normal.as_deref() else { return Ok(None) };
    let n = &spec.name;
    let item = program
        .rust_items
        .iter()
        .find(|i| i.keyword == "fn" && i.name.as_deref() == Some(fn_name))
        .ok_or_else(|| crate::diag::Error::at(spec.line, format!("`normal {fn_name}` in `spec {n}`: no function `{fn_name}`")))?;
    let from = item.body.iter().position(|t| t.is("(")).map(|p| p + 1).ok_or_else(|| {
        crate::diag::Error::at(spec.line, format!("`normal {fn_name}` in `spec {n}`: malformed parameter list"))
    })?;
    let mut depth = 0i32;
    let to = item.body[from..].iter().position(|t| {
        depth += i32::from(t.is("(")) - i32::from(t.is(")"));
        depth < 0
    }).map(|p| from + p).ok_or_else(|| {
        crate::diag::Error::at(spec.line, format!("`normal {fn_name}` in `spec {n}`: unclosed parameter list"))
    })?;
    let params = crate::sugar::split_top(&item.body[from..to], ",");
    let param_ty = |p: &[Token]| -> String {
        p.iter().position(|t| t.is(":")).map_or_else(String::new, |c| render(&p[c + 1..]).replace(' ', ""))
    };
    let body = if params.len() == 1 {
        let ty = param_ty(&params[0]);
        if ty == *n {
            format!("{fn_name}(s)")
        } else if ty == format!("&{n}") {
            format!("{fn_name}(&s)")
        } else if spec.vars.len() == 1 {
            let v0 = &spec.vars[0].name;
            let arg = if ty.starts_with('&') { format!("&s.{v0}") } else { format!("s.{v0}") };
            format!("let mut s = s; s.{v0} = {fn_name}({arg}); s")
        } else {
            return Err(crate::diag::Error::at(
                spec.line,
                format!("`normal {fn_name}` in `spec {n}` expects `fn({n}) -> {n}`, `fn(&{n}) -> {n}`, or {} parameters", spec.vars.len()),
            ));
        }
    } else if params.len() == spec.vars.len() {
        let args: Vec<String> = params
            .iter()
            .zip(&spec.vars)
            .map(|(p, v)| if param_ty(p).starts_with('&') { format!("&s.{}", v.name) } else { format!("s.{}", v.name) })
            .collect();
        let names: Vec<&str> = spec.vars.iter().map(|v| v.name.as_str()).collect();
        format!("let ({0}) = {fn_name}({1}); {n} {{ {0} }}", names.join(", "), args.join(", "))
    } else {
        return Err(crate::diag::Error::at(
            spec.line,
            format!("`normal {fn_name}` in `spec {n}` takes {} parameters, expected 1 or {}", params.len(), spec.vars.len()),
        ));
    };
    Ok(Some(format!(
        "    fn has_normal() -> bool {{ true }}\n    fn normalize(s: {n}) -> {n} {{ {body} }}\n"
    )))
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum PorLoc {
    Var(usize),
    Slot(usize, u64),
}

fn por_overlaps(a: PorLoc, b: PorLoc) -> bool {
    a == b || matches!((a, b), (PorLoc::Var(x), PorLoc::Slot(y, _)) | (PorLoc::Slot(y, _), PorLoc::Var(x)) if x == y)
}

fn por_sets_overlap(xs: &std::collections::BTreeSet<PorLoc>, ys: &std::collections::BTreeSet<PorLoc>) -> bool {
    xs.iter().any(|&x| ys.iter().any(|&y| por_overlaps(x, y)))
}

fn por_const_index(tokens: &[Token], program: &Program) -> Option<u64> {
    let [t] = tokens else { return None };
    let lit = |s: &str| parse_int_lit(s).and_then(|v| u64::try_from(v).ok());
    if let Some(v) = lit(&t.text) {
        return Some(v);
    }
    if t.is_ident() {
        if let Some(p) = program.params.iter().find(|p| p.name == t.text) {
            if let [v] = p.value.as_slice() {
                return lit(&v.text);
            }
        }
        if let Some(c) = program.rust_items.iter().find(|i| i.keyword == "const" && i.name.as_deref() == Some(t.text.as_str())) {
            if let Some(eq) = c.body.iter().position(|tok| tok.is("=")) {
                let tail = &c.body[eq + 1..];
                let end = tail.iter().position(|tok| tok.is(";")).unwrap_or(tail.len());
                if let [v] = &tail[..end] {
                    return lit(&v.text);
                }
            }
        }
    }
    None
}

fn is_assign_op(text: &str) -> bool {
    matches!(text, "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=" | "^=" | "<<=" | ">>=")
}

fn is_readonly_method(name: &str) -> bool {
    matches!(
        name,
        "len"
            | "is_empty"
            | "contains"
            | "get"
            | "iter"
            | "first"
            | "last"
            | "clone"
            | "count_ones"
            | "leading_zeros"
            | "trailing_zeros"
            | "min"
            | "max"
            | "saturating_add"
            | "saturating_sub"
            | "wrapping_add"
            | "wrapping_sub"
            | "checked_add"
            | "checked_sub"
            | "copied"
            | "cloned"
            | "eq"
            | "ne"
            | "cmp"
            | "hash"
            | "to_vec"
            | "as_slice"
    )
}

fn por_scan(
    tokens: &[Token],
    vars: &[&str],
    program: &Program,
    reads: &mut std::collections::BTreeSet<PorLoc>,
    writes: &mut std::collections::BTreeSet<PorLoc>,
) {
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        let after_access = i > 0 && matches!(tokens[i - 1].text.as_str(), "." | "::");
        if !after_access && t.is_ident() {
            if let Some(v) = vars.iter().position(|&name| name == t.text) {
                let mut_ref = i >= 2 && tokens[i - 1].is("mut") && tokens[i - 2].is("&");
                if mut_ref {
                    reads.insert(PorLoc::Var(v));
                    writes.insert(PorLoc::Var(v));
                    i += 1;
                    continue;
                }
                if tokens.get(i + 1).is_some_and(|n| n.is("[")) {
                    let mut depth = 0i32;
                    let mut close = i + 1;
                    while close < tokens.len() {
                        if tokens[close].is("[") {
                            depth += 1;
                        } else if tokens[close].is("]") {
                            depth -= 1;
                            if depth == 0 {
                                break;
                            }
                        }
                        close += 1;
                    }
                    let idx_tokens = if close < tokens.len() { &tokens[i + 2..close] } else { &[] };
                    let mut after = close + 1;
                    while tokens.get(after).is_some_and(|n| n.is("[")) {
                        let mut d = 0i32;
                        while after < tokens.len() {
                            if tokens[after].is("[") {
                                d += 1;
                            } else if tokens[after].is("]") {
                                d -= 1;
                                if d == 0 {
                                    after += 1;
                                    break;
                                }
                            }
                            after += 1;
                        }
                    }
                    let assign = tokens.get(after).filter(|n| is_assign_op(&n.text)).map(|n| n.text.as_str());
                    let mut_method = tokens.get(after).is_some_and(|n| n.is("."))
                        && tokens.get(after + 1).is_some_and(|m| m.is_ident() && !is_readonly_method(&m.text))
                        && tokens.get(after + 2).is_some_and(|p| p.is("("));
                    if let Some(idx) = por_const_index(idx_tokens, program) {
                        let loc = PorLoc::Slot(v, idx);
                        if let Some(op) = assign {
                            writes.insert(loc);
                            if op != "=" {
                                reads.insert(loc);
                            }
                        } else if mut_method {
                            reads.insert(loc);
                            writes.insert(loc);
                        } else {
                            reads.insert(loc);
                        }
                    } else {
                        reads.insert(PorLoc::Var(v));
                        if assign.is_some() || mut_method {
                            writes.insert(PorLoc::Var(v));
                        }
                    }
                    i += 1;
                    continue;
                }
                if tokens.get(i + 1).is_some_and(|n| n.is(".")) {
                    let method_call = tokens.get(i + 2).is_some_and(|m| m.is_ident())
                        && tokens.get(i + 3).is_some_and(|p| p.is("("));
                    if method_call {
                        let method = &tokens[i + 2].text;
                        reads.insert(PorLoc::Var(v));
                        if !is_readonly_method(method) {
                            writes.insert(PorLoc::Var(v));
                        }
                    } else {
                        let mut after = i + 1;
                        while tokens.get(after).is_some_and(|n| n.is(".")) {
                            after += 2;
                        }
                        let assign = tokens.get(after).is_some_and(|n| is_assign_op(&n.text));
                        let tail_mut = tokens.get(after).is_some_and(|n| n.is("("))
                            && after >= 2
                            && !is_readonly_method(&tokens[after - 1].text);
                        reads.insert(PorLoc::Var(v));
                        if assign || tail_mut {
                            writes.insert(PorLoc::Var(v));
                        }
                    }
                    i += 1;
                    continue;
                }
                if let Some(op) = tokens.get(i + 1).filter(|n| is_assign_op(&n.text)).map(|n| n.text.as_str()) {
                    writes.insert(PorLoc::Var(v));
                    if op != "=" {
                        reads.insert(PorLoc::Var(v));
                    }
                } else {
                    reads.insert(PorLoc::Var(v));
                }
            }
        }
        i += 1;
    }
}

fn spec_por_table(spec: &Spec, program: &Program, constraints: &[Tokens]) -> Option<(Vec<u64>, Vec<u64>, u64)> {
    let n = spec.actions.len();
    if !(2..=64).contains(&n) {
        return None;
    }
    let vars: Vec<&str> = spec.vars.iter().map(|v| v.name.as_str()).collect();
    if spec.actions.iter().any(|a| a.params.iter().any(|(p, _)| vars.contains(&p.as_str()))) {
        return None;
    }
    let mut dg_reads = Vec::with_capacity(n);
    let mut all_reads = Vec::with_capacity(n);
    let mut writes = Vec::with_capacity(n);
    for a in &spec.actions {
        let (mut dg, mut ar, mut wr) = (
            std::collections::BTreeSet::new(),
            std::collections::BTreeSet::new(),
            std::collections::BTreeSet::new(),
        );
        for (_, dom) in &a.params {
            por_scan(dom, &vars, program, &mut dg, &mut wr);
            por_scan(dom, &vars, program, &mut ar, &mut wr);
        }
        if let Some(g) = &a.guard {
            por_scan(g, &vars, program, &mut dg, &mut wr);
            por_scan(g, &vars, program, &mut ar, &mut wr);
        }
        por_scan(&a.body, &vars, program, &mut ar, &mut wr);
        dg_reads.push(dg);
        all_reads.push(ar);
        writes.push(wr);
    }
    let mut claim_reads = std::collections::BTreeSet::new();
    let mut dummy_writes = std::collections::BTreeSet::new();
    for inv in spec.invariants.iter().chain(&spec.covers) {
        por_scan(&inv.expr, &vars, program, &mut claim_reads, &mut dummy_writes);
    }
    for c in constraints {
        por_scan(c, &vars, program, &mut claim_reads, &mut dummy_writes);
    }
    let mut conflicts = vec![0u64; n];
    let mut enablers = vec![0u64; n];
    let mut visible = 0u64;
    for i in 0..n {
        if por_sets_overlap(&writes[i], &claim_reads) || por_sets_overlap(&writes[i], &dummy_writes) {
            visible |= 1u64 << i;
        }
        for j in 0..n {
            if i == j
                || por_sets_overlap(&writes[i], &all_reads[j])
                || por_sets_overlap(&writes[i], &writes[j])
                || por_sets_overlap(&writes[j], &all_reads[i])
            {
                conflicts[i] |= 1u64 << j;
            }
            if por_sets_overlap(&writes[j], &dg_reads[i]) {
                enablers[i] |= 1u64 << j;
            }
        }
    }
    let all_mask = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
    let useful = (0..n).any(|i| (visible >> i) & 1 == 0 && (conflicts[i] & all_mask) != all_mask);
    useful.then_some((conflicts, enablers, visible))
}

#[cfg(test)]
mod instance_range_tests {
    use super::instance_range;
    use crate::lexer::lex;

    #[test]
    fn casts_param_bounded_ends_and_keeps_literals_writable() {
        // A param-bounded range: both ends cast to usize (Index on the proc Vec).
        let toks = lex("0.. BACKENDS").unwrap();
        assert_eq!(instance_range(&toks), "(0) as usize..(BACKENDS) as usize");

        // A literal range takes the same shape; usize stays there.
        let toks = lex("0.. 3").unwrap();
        assert_eq!(instance_range(&toks), "(0) as usize..(3) as usize");

        // A parenthesized expression end goes in whole.
        let toks = lex("0.. (N * 2)").unwrap();
        assert_eq!(instance_range(&toks), "(0) as usize..(( N * 2 )) as usize");

        // Without a top-level `..` the range is rendered unchanged; callers that
        // cannot form a range keep their text.
        let toks = lex("ITEMS").unwrap();
        assert_eq!(instance_range(&toks), "ITEMS");
    }

    #[test]
    fn audit_breaks_do_not_shift_at_occurrence_indices() {
        let source = "\
shared cancelled: bool = false;
shared ready: bool = false;
proc Proc[i in 0..1] {
    loop {
        if load ready { break; }
        if load cancelled { break; }
    }
    if load cancelled {
        store ready = true;
    }
}
invariant first_load: Proc[0].at(\"load cancelled\", 1) || !Proc[0].at(\"load cancelled\", 1);
invariant second_load: Proc[0].at(\"load cancelled\", 2) || !Proc[0].at(\"load cancelled\", 2);
";
        let program = crate::parser::parse(lex(source).unwrap()).unwrap().for_build(crate::ast::Only::Model);
        let (symbols, mut infos) = crate::sema::analyze(&program).unwrap();
        let broken = crate::audit::breaks::all(&program, &symbols, &mut infos, &[], true);
        let code = super::super::generated(&broken.program, &symbols, &infos, &[], "test", Some("")).unwrap();
        assert!(!code.contains('\u{1e}'), "origin tag must not leak into generated code");

        // Extract PCs of `location_Proc` for all `load cancelled` blocks.
        // Without the fix, the wait-loop `nowait` break clones the 1st `load cancelled` ahead of the originals,
        // shifting `at("load cancelled", 2)` onto the original 1st load.
        let mut cancel_pcs = Vec::new();
        for line in code.lines() {
            let trimmed = line.trim();
            if let Some((pc, desc)) = trimmed.split_once(" => \"") {
                if let Ok(pc) = pc.parse::<usize>() {
                    if desc.trim_end_matches([',', '"', ';', ' ']).ends_with(": load cancelled") {
                        cancel_pcs.push(pc);
                    }
                }
            }
        }
        assert!(cancel_pcs.len() >= 3, "expected wait-loop clone + 2 original `load cancelled` blocks: {cancel_pcs:?}");

        // Points sorts Asked lexicographically: ("load cancelled", Some(1)) -> __at_0, ("load cancelled", Some(2)) -> __at_1.
        let at0 = code.lines().find(|l| l.contains("pub fn __at_0(&self) -> bool")).expect("missing __at_0");
        let at1 = code.lines().find(|l| l.contains("pub fn __at_1(&self) -> bool")).expect("missing __at_1");

        // The last `load cancelled` block in codegen order is the 2nd original load (after the loop);
        // the earlier ones are the 1st load and its verbatim broken wait-loop clone.
        let second_pc = *cancel_pcs.last().unwrap();
        let first_pcs = &cancel_pcs[..cancel_pcs.len() - 1];

        // __at_0 (`at("load cancelled", 1)`) must match the 1st load + its verbatim broken clone, NOT the 2nd load.
        for pc in first_pcs {
            assert!(at0.contains(&format!("self.pc == {pc}")), "__at_0 should include 1st load pc {pc}: {at0}");
        }
        assert!(!at0.contains(&format!("self.pc == {second_pc}")), "__at_0 must not include 2nd load pc {second_pc}: {at0}");

        // __at_1 (`at("load cancelled", 2)`) must match ONLY the 2nd load, NOT the cloned 1st load.
        assert!(at1.contains(&format!("self.pc == {second_pc}")), "__at_1 should include 2nd load pc {second_pc}: {at1}");
        for pc in first_pcs {
            assert!(!at1.contains(&format!("self.pc == {pc}")), "__at_1 must not include 1st load pc {pc}: {at1}");
        }

        // Also verify `positions::Points::take` rewrites `.at(...)` inside `transitions`.
        let mut with_transition = program.clone();
        with_transition.transitions.push(crate::ast::Invariant {
            name: "step_at".to_owned(),
            expr: lex("Proc[0].at(\"load cancelled\", 2)").unwrap(),
            when: Vec::new(),
            by: None,
            pre: crate::ast::PreScope::Declared,
        });
        let _ = crate::positions::Points::take(&mut with_transition);
        let rendered = crate::lexer::render(&with_transition.transitions[0].expr);
        assert!(rendered.contains("__at_"), "transition `.at(...)` must be rewritten: {rendered}");
    }

    #[test]
    fn wide_spec_domain_detects_constant_domains_and_ignores_small_or_dynamic() {
        use super::wide_spec_domain;
        let parse = |src: &str| crate::parser::parse(lex(src).unwrap()).unwrap();
        let wide_u64 = parse("spec S { var x: u64 = 0; action go(k in 0..u64::MAX) { x = k; } }");
        let w = wide_spec_domain(&wide_u64, Some("S")).expect("0..u64::MAX is wide");
        assert_eq!((w.action.as_str(), w.param.as_str()), ("go", "k"));
        assert!(w.message().contains("action `go` ranges parameter `k` over `0 .. u64 :: MAX`") || w.message().contains("0..u64::MAX"), "{}", w.message());

        let wide_shift = parse("spec S { var x: u64 = 0; action go(k in 0..(1 << 21)) { x = k; } }");
        assert_eq!(wide_spec_domain(&wide_shift, Some("S")).unwrap().count, 1 << 21);

        let wide_inc = parse("spec S { var x: u64 = 0; action go(k in 0..=1_048_576) { x = k; } }");
        assert_eq!(wide_spec_domain(&wide_inc, Some("S")).unwrap().count, 1_048_577);

        let wide_param = parse("param N: u64 = 2_000_000;\nspec S { var x: u64 = 0; action go(k in 0..N) { x = k; } }");
        assert_eq!(wide_spec_domain(&wide_param, None).unwrap().count, 2_000_000);

        let wide_const = parse("const N: u64 = 1 << 20;\nconst M: u64 = N + 1;\nspec S { var x: u64 = 0; action go(k in 0..M) { x = k; } }");
        assert_eq!(wide_spec_domain(&wide_const, Some("S")).unwrap().count, 1_048_577);

        let exact = parse("spec S { var x: u64 = 0; action go(k in 0..1_048_576) { x = k; } }");
        assert!(wide_spec_domain(&exact, Some("S")).is_none());

        let dynamic = parse("spec S { var x: u64 = 0; action go(k in 0..x) { x = k; } }");
        assert!(wide_spec_domain(&dynamic, Some("S")).is_none());

        let unused = parse("shared a: u8 = 0;\nproc p { store a = 1; }\nspec S { var x: u64 = 0; action go(k in 0..u64::MAX) { x = k; } }");
        assert!(wide_spec_domain(&unused, None).is_none());
    }
}
