//! Renders a model's expression with its arithmetic checked: in a build that unwinds an overflow
//! panics; in the checker it faults the step instead, so the checker needs no unwinding and can be
//! compiled by Rattle. Anything the parser of `formal::control::syntax` does not take, or this
//! printer does not give back, is rendered as it always was.

use crate::formal::control::syntax::{number, quoted, Block, Expr, ExprKind, Item, LoopSpec, Pattern, MUTABLY};
use crate::lexer::{lex, render, Kind, Token};
use std::collections::BTreeMap;
use std::fmt::Write;

/// The expression `tokens` with checked arithmetic, or None where it is not understood, in which
/// case the caller renders `tokens` as they are.
pub fn checked(tokens: &[Token], line: u32) -> Option<String> {
    if tokens.is_empty() {
        return None;
    }
    let expr = crate::formal::control::syntax::expression(tokens, line).ok()?;
    let mut out = String::new();
    (scoped(|| emit(&expr, &mut out)) && keeps(tokens, &out)).then_some(out)
}

/// The same for several statements, with checked arithmetic, bare where a block of them would
/// hide what a statement defines from the liveness that reads it.
pub fn checked_block(tokens: &[Token], line: u32) -> Option<String> {
    if tokens.is_empty() {
        return None;
    }
    let block = crate::formal::control::syntax::statements(tokens, line).ok()?;
    let mut out = String::new();
    if !scoped(|| emit_block(&block, &mut out, true)) || !keeps(tokens, &out) {
        return None;
    }
    Some(out.strip_prefix("{ ").and_then(|s| s.strip_suffix('}')).map(str::to_owned).unwrap_or(out))
}

/// Whether `out` has every name, literal, reference and range of `tokens`. The parser reads for a proof, which needs no
/// `&` or `mut` in a pattern and leaves out a statement that is for another target; the checker needs them all.
fn keeps(tokens: &[Token], out: &str) -> bool {
    fn count(tokens: &[Token]) -> Option<BTreeMap<String, usize>> {
        let mut all = BTreeMap::new();
        for t in tokens {
            let name = match t.kind {
                // What stands for these says the same.
                Kind::Ident if matches!(t.text.as_str(), "assert" | "panic" | "unreachable") => continue,
                Kind::Literal if t.text.starts_with('"') => format!("{:?}", quoted(&t.text)?),
                Kind::Literal => match number(&t.text) {
                    Some((value, suffix)) => format!("{value}{}", suffix.unwrap_or_default()),
                    None => t.text.clone(),
                },
                Kind::Punct if !matches!(t.text.as_str(), "&" | ".." | "..=" | "#" | "?") => continue,
                _ => t.text.clone(),
            };
            *all.entry(name).or_insert(0) += 1;
        }
        Some(all)
    }
    let Some((wanted, given)) = lex(out).ok().and_then(|out| Some((count(tokens)?, count(&out)?))) else { return false };
    wanted.iter().all(|(name, n)| given.get(name).is_some_and(|m| m >= n))
}

/// `tokens` with checked arithmetic where understood, else rendered as they are.
pub fn checked_or_raw(tokens: &[Token]) -> String {
    let line = tokens.first().map_or(0, |t| t.line);
    checked(tokens, line)
        .map(|checked| format!("{}{checked}", crate::lexer::line_mark(line)))
        .unwrap_or_else(|| render(tokens))
}

/// The statements `tokens` with checked arithmetic where understood, else rendered as they are.
pub fn checked_block_or_raw(tokens: &[Token]) -> String {
    let line = tokens.first().map_or(0, |t| t.line);
    checked_block(tokens, line)
        .map(|checked| format!("{}{checked}", crate::lexer::line_mark(line)))
        .unwrap_or_else(|| render(tokens))
}

thread_local! {
    /// The line the last [`mark`] wrote: a rustc error of the emission maps to the model's own
    /// line through these, as it does through `render`'s, so they change only where the line does.
    static EMIT_LINE: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

fn mark(line: u32, out: &mut String) {
    EMIT_LINE.with(|l| {
        if line > 0 && l.replace(line) != line {
            out.push_str(&crate::lexer::line_mark(line));
        }
    });
}

thread_local! {
    /// The names bound around what is being written, innermost last, and whether each is surely a number.
    static BOUND: std::cell::RefCell<Vec<(String, bool)>> = const { std::cell::RefCell::new(Vec::new()) };
}

fn bind(name: &str, number: bool) {
    BOUND.with_borrow_mut(|all| all.push((name.to_owned(), number)));
}

/// What `f` binds is forgotten after it.
fn scoped(f: impl FnOnce() -> bool) -> bool {
    let depth = BOUND.with_borrow(Vec::len);
    let ok = f();
    BOUND.with_borrow_mut(|all| all.truncate(depth));
    ok
}

/// Whether `e` is surely a number and no reference to one: a literal, a cast, what an operator gives, a name bound to
/// one, or a choice where one branch is, as they are all of one type.
fn is_number(e: &Expr) -> bool {
    /// `outside`: whether a name still means what it does around `e`.
    fn number(e: &Expr, outside: bool) -> bool {
        let block = |b: &Block| b.value.as_ref().is_some_and(|e| number(e, outside && b.stmts.is_empty()));
        match &*e.kind {
            ExprKind::Int(..) | ExprKind::Cast(..) | ExprKind::Unary('-', _) => true,
            ExprKind::Binary(op, ..) => matches!(op.as_str(), "+" | "-" | "*" | "/" | "%" | "<<" | ">>"),
            ExprKind::Name(name) => outside && BOUND.with_borrow(|all| all.iter().rev().find(|(n, _)| n == name).is_some_and(|(_, number)| *number)),
            ExprKind::If(_, then, otherwise) => block(then) || otherwise.as_ref().is_some_and(|e| number(e, outside)),
            ExprKind::Match(_, arms) => arms.iter().any(|(_, _, body)| number(body, false)),
            ExprKind::Block(b) => block(b),
            _ => false,
        }
    }
    number(e, true)
}

/// Whether going through `e` gives numbers: a range, or what keeps the items of one.
fn counts(e: &Expr) -> bool {
    match &*e.kind {
        ExprKind::Range(..) => true,
        ExprKind::Method(of, name, _) => matches!(name.as_str(), "rev" | "filter" | "skip" | "take" | "step_by" | "into_iter") && counts(of),
        _ => false,
    }
}

/// One side of an operator. What may be a reference is read through it.
fn operand(e: &Expr, out: &mut String) {
    if is_number(e) {
        emit(e, out);
        return;
    }
    out.push_str("::danger_rt::check::ops::val(");
    emit(e, out);
    out.push(')');
}

fn emit(e: &Expr, out: &mut String) -> bool {
    mark(e.line, out);
    match &*e.kind {
        ExprKind::Int(value, suffix) => {
            write!(out, "{value}").unwrap();
            if let Some(suffix) = suffix {
                out.push_str(suffix);
            }
        }
        ExprKind::Bool(b) => write!(out, "{b}").unwrap(),
        ExprKind::Text(s) => write!(out, "{s:?}").unwrap(),
        ExprKind::Name(name) => out.push_str(name),
        ExprKind::Unary('-', e) => match &*e.kind {
            // A negative literal is one literal to rustc: `-128` is no negation of `128`.
            ExprKind::Int(value, suffix) => {
                write!(out, "-{value}").unwrap();
                if let Some(suffix) = suffix {
                    out.push_str(suffix);
                }
            }
            _ => {
                out.push_str("::danger_rt::check::ops::neg(");
                operand(e, out);
                out.push(')');
            }
        },
        ExprKind::Unary('!', e) => {
            out.push_str("!(");
            emit(e, out);
            out.push(')');
        }
        ExprKind::Unary('*', e) => {
            out.push_str("*(");
            emit(e, out);
            out.push(')');
        }
        ExprKind::Unary('&', e) => {
            out.push_str("&(");
            emit(e, out);
            out.push(')');
        }
        ExprKind::Unary(c, e) if *c == MUTABLY => {
            out.push_str("&mut (");
            emit(e, out);
            out.push(')');
        }
        ExprKind::Unary(_, _) => return false,
        ExprKind::Binary(op, a, b) => match op.as_str() {
            // A shift's two sides type alone: a bare literal on the left keeps no type from the
            // right, and rustc will not pick one (`1 << m` would be ambiguous). Written out as it
            // is, the shift infers from where its value goes, as it always did.
            "<<" | ">>" if matches!(&*a.kind, ExprKind::Int(_, None)) => {
                out.push('(');
                emit(a, out);
                write!(out, " {op} ").unwrap();
                emit(b, out);
                out.push(')');
            }
            "+" | "-" | "*" | "/" | "%" | "<<" | ">>" => {
                let f = match op.as_str() {
                    "+" => "add",
                    "-" => "sub",
                    "*" => "mul",
                    "/" => "div",
                    "%" => "rem",
                    "<<" => "shl",
                    _ => "shr",
                };
                write!(out, "::danger_rt::check::ops::{f}(").unwrap();
                operand(a, out);
                out.push_str(", ");
                operand(b, out);
                out.push(')');
            }
            _ => {
                out.push('(');
                emit(a, out);
                write!(out, " {op} ").unwrap();
                emit(b, out);
                out.push(')');
            }
        },
        ExprKind::Assign(op, a, b) => {
            out.push('(');
            emit_assign(op, a, b, out);
            out.push(')');
        }
        ExprKind::Cast(e, ty) => {
            out.push('(');
            emit(e, out);
            write!(out, " as {ty}").unwrap();
            out.push(')');
        }
        ExprKind::Call(path, args) => {
            out.push_str(path);
            list('(', args, ')', out);
        }
        ExprKind::Method(recv, name, args) => {
            postfix(recv, out);
            if let Some((name, ty)) = name.split_once("::") {
                write!(out, ".{name}::<{ty}>").unwrap();
            } else {
                write!(out, ".{name}").unwrap();
            }
            // These give each item itself to their closure; the others that a range has give a reference to it.
            let each = matches!(name.as_str(), "all" | "any" | "map" | "flat_map" | "filter_map" | "find_map" | "position" | "for_each");
            match &args[..] {
                [Expr { kind, .. }] if each && counts(recv) && matches!(&**kind, ExprKind::Closure(..)) => {
                    let ExprKind::Closure(name, body) = &**kind else { return false };
                    write!(out, "(|{name}| ").unwrap();
                    scoped(|| {
                        bind(name, true);
                        emit(body, out)
                    });
                    out.push(')');
                }
                _ => list('(', args, ')', out),
            }
        }
        ExprKind::Field(recv, name) => {
            postfix(recv, out);
            write!(out, ".{name}").unwrap();
        }
        ExprKind::Index(recv, index) => {
            postfix(recv, out);
            out.push('[');
            subscript(index, out);
            out.push(']');
        }
        ExprKind::If(cond, then, otherwise) => {
            out.push('(');
            if !emit_if(cond, then, otherwise.as_ref(), out, false) {
                return false;
            }
            out.push(')');
        }
        ExprKind::Match(on, arms) => {
            out.push_str("(match ");
            emit(on, out);
            out.push_str(" { ");
            for (pat, guard, body) in arms {
                scoped(|| {
                    pattern(pat, out);
                    if let Some(guard) = guard {
                        out.push_str(" if ");
                        emit(guard, out);
                    }
                    out.push_str(" => ");
                    emit(body, out)
                });
                out.push_str(", ");
            }
            out.push_str("})");
        }
        ExprKind::Block(b) => return emit_block(b, out, false),
        ExprKind::Array(items) => list('[', items, ']', out),
        ExprKind::Repeat(value, count) => {
            out.push('[');
            emit(value, out);
            out.push_str("; ");
            emit(count, out);
            out.push(']');
        }
        ExprKind::Tuple(items) => {
            out.push('(');
            for (k, item) in items.iter().enumerate() {
                if k > 0 {
                    out.push_str(", ");
                }
                emit(item, out);
            }
            if items.len() == 1 {
                out.push(',');
            }
            out.push(')');
        }
        ExprKind::Struct(name, fields) => {
            write!(out, "{name} {{ ").unwrap();
            for (k, (field, value)) in fields.iter().enumerate() {
                if k > 0 {
                    out.push_str(", ");
                }
                write!(out, "{field}: ").unwrap();
                emit(value, out);
            }
            out.push('}');
        }
        ExprKind::Range(from, to, inclusive) => {
            out.push('(');
            // An end that is not written reads as `()`, which no range has.
            let is_open = |e: &Expr| matches!(&*e.kind, ExprKind::Tuple(items) if items.is_empty());
            if !is_open(from) {
                emit(from, out);
            }
            out.push_str(if *inclusive { "..=" } else { ".." });
            if !is_open(to) {
                emit(to, out);
            }
            out.push(')');
        }
        ExprKind::Closure(name, body) => {
            write!(out, "|{name}| ").unwrap();
            scoped(|| {
                bind(name, false);
                emit(body, out)
            });
        }
        ExprKind::Lambda(pat, body) => {
            out.push('|');
            scoped(|| {
                pattern(pat, out);
                out.push_str("| ");
                emit(body, out)
            });
        }
        ExprKind::For(var, range, body, spec) if plain(spec) => {
            write!(out, "for {var} in ").unwrap();
            emit(range, out);
            out.push(' ');
            return scoped(|| {
                bind(var, counts(range));
                emit_block(body, out, true)
            });
        }
        ExprKind::While(cond, body, spec) if plain(spec) => {
            out.push_str("while ");
            emit(cond, out);
            out.push(' ');
            return emit_block(body, out, true);
        }
        ExprKind::Loop(body, spec) if plain(spec) => {
            out.push_str("loop ");
            return emit_block(body, out, true);
        }
        ExprKind::For(..) | ExprKind::While(..) | ExprKind::Loop(..) => return false,
        ExprKind::Break => out.push_str("break"),
        ExprKind::Continue => out.push_str("continue"),
        ExprKind::Return(value) => {
            out.push_str("return");
            if let Some(value) = value {
                out.push(' ');
                emit(value, out);
            }
        }
        ExprKind::Macro(name, body) => {
            // An assert is checked with its condition: its arithmetic faults the step, and what
            // it says is the message a failed assert carries.
            if matches!(name.as_str(), "assert" | "assert_eq" | "assert_ne") && assert_macro(name, body, out) {
                return true;
            }
            write!(out, "{name}!({})", render(body)).unwrap();
        }
    }
    true
}

/// An `assert!` with its condition checked, or false where its body is not one condition, so the
/// caller emits it as it was. What it says is the message a failed assert carries.
fn assert_macro(name: &str, body: &[Token], out: &mut String) -> bool {
    if name != "assert" {
        return false;
    }
    let line = body.first().map_or(0, |t| t.line);
    let mut top = 0i32;
    let mut split = None;
    for (at, t) in body.iter().enumerate() {
        match t.text.as_str() {
            "(" | "[" | "{" => top += 1,
            ")" | "]" | "}" => top -= 1,
            "," if top == 0 && split.is_none() => split = Some(at),
            _ => {}
        }
    }
    let (cond_tokens, message) = match split {
        Some(at) => (&body[..at], Some(&body[at + 1..])),
        None => (body, None),
    };
    let Some(cond) = checked(cond_tokens, line) else { return false };
    let fault = match message {
        Some(message) if message.first().is_some_and(|t| t.kind == crate::lexer::Kind::Literal && t.text.starts_with('"')) => {
            format!("::danger_rt::check::fault(format_args!({}))", render(message))
        }
        _ => format!("::danger_rt::check::fault(format_args!(\"assertion failed: {{}}\", stringify!({})))", render(cond_tokens)),
    };
    write!(out, "if !({cond}) {{ {fault}; }}").unwrap();
    true
}

/// Whether evaluating `e` writes nothing, so that what it reads may be read in any order.
fn writes_nothing(e: &Expr) -> bool {
    match &*e.kind {
        ExprKind::Int(..) | ExprKind::Bool(_) | ExprKind::Name(_) => true,
        ExprKind::Unary(op, a) => matches!(op, '-' | '!' | '*') && writes_nothing(a),
        ExprKind::Cast(a, _) | ExprKind::Field(a, _) => writes_nothing(a),
        ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => writes_nothing(a) && writes_nothing(b),
        _ => false,
    }
}

/// An assignment. A compound one of numbers evaluates the value, then names its place once, then
/// stores, as Rust does. A plain name is read twice instead, which is the same unless the value
/// writes it.
fn emit_assign(op: &str, a: &Expr, b: &Expr, out: &mut String) {
    let checked = matches!(op, "+" | "-" | "*" | "/" | "%" | "<<" | ">>") && !(matches!(&*a.kind, ExprKind::Name(_)) && writes_nothing(b));
    if checked {
        let f = match op {
            "+" => "add",
            "-" => "sub",
            "*" => "mul",
            "/" => "div",
            "%" => "rem",
            "<<" => "shl",
            _ => "shr",
        };
        out.push_str("{ let __dg_value = ");
        emit(b, out);
        out.push_str("; let __dg_place = &mut (");
        emit(a, out);
        let value = if is_number(b) { "__dg_value" } else { "::danger_rt::check::ops::val(__dg_value)" };
        write!(out, "); *__dg_place = ::danger_rt::check::ops::{f}(::core::clone::Clone::clone(&*__dg_place), {value}); }}").unwrap();
        return;
    }
    emit(a, out);
    match op {
        "" => {
            out.push_str(" = ");
            emit(b, out);
        }
        "+" | "-" | "*" | "/" | "%" | "<<" | ">>" => {
            let f = match op {
                "+" => "add",
                "-" => "sub",
                "*" => "mul",
                "/" => "div",
                "%" => "rem",
                "<<" => "shl",
                _ => "shr",
            };
            write!(out, " = ::danger_rt::check::ops::{f}(").unwrap();
            operand(a, out);
            out.push_str(", ");
            operand(b, out);
            out.push(')');
        }
        bit => {
            write!(out, " {bit}= ").unwrap();
            emit(b, out);
        }
    }
}

/// An `if`, with an `else if` chain where the else is another if: `else (if ..)` is no Rust.
fn emit_if(cond: &Expr, then: &Block, otherwise: Option<&Expr>, out: &mut String, stmt: bool) -> bool {
    out.push_str("if ");
    emit(cond, out);
    out.push(' ');
    if !emit_block(then, out, stmt) {
        return false;
    }
    if let Some(otherwise) = otherwise {
        out.push_str(" else ");
        let ok = match &*otherwise.kind {
            ExprKind::If(cond, then, otherwise) => return emit_if(cond, then, otherwise.as_ref(), out, stmt),
            _ => emit(otherwise, out),
        };
        if !ok {
            return false;
        }
    }
    true
}

fn plain(spec: &LoopSpec) -> bool {
    !spec.inferred && spec.invariants.is_empty() && spec.decreases.is_empty()
}

fn emit_block(b: &Block, out: &mut String, stmt: bool) -> bool {
    scoped(|| emit_items(b, out, stmt))
}

fn emit_items(b: &Block, out: &mut String, stmt: bool) -> bool {
    out.push_str("{ ");
    for item in &b.stmts {
        match item {
            Item::Let { name, mutable, ty, value, .. } => {
                out.push_str("let ");
                if *mutable {
                    out.push_str("mut ");
                }
                out.push_str(name);
                if let Some(ty) = ty {
                    write!(out, ": {}", render(ty)).unwrap();
                }
                if let Some(value) = value {
                    out.push_str(" = ");
                    emit(value, out);
                }
                bind(name, value.as_ref().is_some_and(is_number));
                out.push_str("; ");
            }
            Item::Unpack { pattern: pat, ty, value, .. } => {
                out.push_str("let ");
                pattern(pat, out);
                if let Some(ty) = ty {
                    write!(out, ": {}", render(ty)).unwrap();
                }
                out.push_str(" = ");
                emit(value, out);
                out.push_str("; ");
            }
            Item::Expr(e) => {
                // A `panic!` or `unreachable!` statement faults the step, as the panic would be
                // reported, on every backend. In an expression it is left to panic for real.
                if let ExprKind::Macro(name, body) = &*e.kind {
                    if (name == "panic" || name == "unreachable") && statement_fault(name, body, out) {
                        out.push_str("; ");
                        continue;
                    }
                }
                // A statement that assigns keeps its name first, for the liveness that reads it.
                match &*e.kind {
                    ExprKind::Assign(op, a, b) => emit_assign(op, a, b, out),
                    _ => {
                        emit(e, out);
                    }
                }
                out.push_str("; ");
            }
        }
    }
    if let Some(value) = &b.value {
        emit(value, out);
        // A statement's body that ends in a bare `if`/`match`/loop reads it as a statement where
        // the caller puts the block's text, so it stands before what follows with a `;` of its
        // own. In an expression the value is the block's answer and takes no `;`.
        if stmt && matches!(&*value.kind, ExprKind::If(..) | ExprKind::Match(..) | ExprKind::Loop(..) | ExprKind::For(..) | ExprKind::While(..)) {
            out.push(';');
        }
        out.push(' ');
    }
    out.push('}');
    true
}

/// The statement form of a `panic!`/`unreachable!`: the fault it records, or false where its
/// arguments are no format the fault can carry, in which case it is emitted as it is.
fn statement_fault(name: &str, body: &[Token], out: &mut String) -> bool {
    match (name, body.first()) {
        ("unreachable", None) => out.push_str("::danger_rt::check::fault(format_args!(\"internal error: entered unreachable code\"))"),
        ("panic", None) => out.push_str("::danger_rt::check::fault(format_args!(\"explicit panic\"))"),
        (_, Some(t)) if t.kind == crate::lexer::Kind::Literal && t.text.starts_with('"') => {
            write!(out, "::danger_rt::check::fault(format_args!({}))", render(body)).unwrap();
        }
        _ => return false,
    }
    true
}

/// A receiver of `[]` or `.`, parenthesized only where the brackets would not bind to it.
fn postfix(e: &Expr, out: &mut String) {
    match &*e.kind {
        ExprKind::Name(_) | ExprKind::Field(..) | ExprKind::Index(..) | ExprKind::Call(..) | ExprKind::Method(..) => {
            emit(e, out);
        }
        _ => {
            out.push('(');
            emit(e, out);
            out.push(')');
        }
    }
}

/// A subscript of `[]`, bare where it needs no brackets of its own.
fn subscript(e: &Expr, out: &mut String) {
    match &*e.kind {
        ExprKind::Name(_) => {
            emit(e, out);
        }
        ExprKind::Cast(inner, ty) if matches!(&*inner.kind, ExprKind::Name(_)) => {
            emit(inner, out);
            write!(out, " as {ty}").unwrap();
        }
        _ => {
            emit(e, out);
        }
    }
}

fn list(open: char, items: &[Expr], close: char, out: &mut String) {
    out.push(open);
    for (k, item) in items.iter().enumerate() {
        if k > 0 {
            out.push_str(", ");
        }
        emit(item, out);
    }
    out.push(close);
}

fn pattern(p: &Pattern, out: &mut String) {
    match p {
        Pattern::Any => out.push('_'),
        Pattern::Bind(name) => {
            bind(name, false);
            out.push_str(name);
        }
        Pattern::Int(value) => write!(out, "{value}").unwrap(),
        Pattern::Bool(b) => write!(out, "{b}").unwrap(),
        Pattern::Variant(name, None) => out.push_str(name),
        Pattern::Variant(name, Some(p)) => {
            out.push_str(name);
            out.push('(');
            pattern(p, out);
            out.push(')');
        }
        Pattern::Path(name, fields) => {
            write!(out, "{name} {{ ").unwrap();
            for (k, (field, p)) in fields.iter().enumerate() {
                if k > 0 {
                    out.push_str(", ");
                }
                write!(out, "{field}: ").unwrap();
                pattern(p, out);
            }
            out.push('}');
        }
        Pattern::Tuple(ps) => {
            out.push('(');
            for (k, p) in ps.iter().enumerate() {
                if k > 0 {
                    out.push_str(", ");
                }
                pattern(p, out);
            }
            out.push(')');
        }
        Pattern::Or(ps) => {
            for (k, p) in ps.iter().enumerate() {
                if k > 0 {
                    out.push_str(" | ");
                }
                pattern(p, out);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn checked_rendering() {
        let run = |text: &str| {
            let tokens = crate::lexer::lex(text).unwrap();
            super::checked_or_raw(&tokens)
        };
        assert_eq!(run("n = n * 2 / (2 - n)"), "(n = ::danger_rt::check::ops::div(::danger_rt::check::ops::mul(::danger_rt::check::ops::val(n), 2), ::danger_rt::check::ops::sub(2, ::danger_rt::check::ops::val(n))))");
        assert_eq!(run("x + 29"), "::danger_rt::check::ops::add(::danger_rt::check::ops::val(x), 29)");
        assert_eq!(run("5 >> (x + 29)"), "(5 >> ::danger_rt::check::ops::add(::danger_rt::check::ops::val(x), 29))");
        assert_eq!(run("x == 0 || sent(M::A)"), "((x == 0) || sent(M::A))");
        assert_eq!(run("v"), "v");
        assert_eq!(run("q[(w0 * 3 + k) as usize]"), "q[(::danger_rt::check::ops::add(::danger_rt::check::ops::mul(::danger_rt::check::ops::val(w0), 3), ::danger_rt::check::ops::val(k)) as usize)]");
        // What the parser leaves out stays as it is written.
        for text in ["in_queue.iter().position(|&x| x + 1 == v)", "all.map(|(mut a, b)| a + b)", "match m { M::A { x, .. } => x + 1 }", "b\"ab\"[i + 1]", "{ #[cfg(none)] f(a + 1); b }"] {
            assert!(!run(text).contains("ops::"), "{text}: {}", run(text));
        }
        assert_eq!(run("&mut g[..]"), "&mut (g[(..)])");
        assert_eq!(run("&g[a + 1..]"), "&(g[(::danger_rt::check::ops::add(::danger_rt::check::ops::val(a), 1)..)])");
        assert_eq!(run("0xff - 1_0 * 2"), "::danger_rt::check::ops::sub(255, ::danger_rt::check::ops::mul(10, 2))");
        // A number is not read through a reference, for its type may come only from what it is compared with.
        for text in ["(0..3).all(|k| k + 1 <= x)", "{ let k = 1; k + 1 <= x }", "(if c { 1 } else { 0 }) + 1 <= x", "{ for k in 0..3 { f(k * 2) } }", "(match c { M::A => 1, _ => 0 }) + 1 <= x"] {
            assert!(run(text).contains("ops::") && !run(text).contains("val"), "{text}: {}", run(text));
        }
        for text in ["(0..3).filter(|k| k % 2 == 0).count()", "{ let k = 1; all.any(|k| k + 1 <= x) }", "{ let k = 1; (match o { Some(k) => k, None => p }) + 1 }"] {
            assert!(run(text).contains("val"), "{text}: {}", run(text));
        }
        let block = |text: &str| {
            let tokens = crate::lexer::lex(text).unwrap();
            super::checked_block_or_raw(&tokens)
        };
        assert_eq!(block("n = n + 1;"), "n = ::danger_rt::check::ops::add(::danger_rt::check::ops::val(n), 1); ");
        assert_eq!(block("panic!(\"stop\");"), "::danger_rt::check::fault(format_args!(\"stop\")); ");
    }
}
