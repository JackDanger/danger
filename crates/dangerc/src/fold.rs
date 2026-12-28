//! Partial evaluation for closed, scalar integer folds. No user code runs in
//! the compiler. An unknown operation, a trap or exhausted fuel means fallback.
use crate::ast::*;
use crate::flow;
use crate::lexer::{render, Token};

type Env = [u64; 3];
enum Expr {
    Var(usize),
    Constant(u64),
    Binary(Box<Expr>, fn(u64, u64) -> Option<u64>, Box<Expr>),
}

impl Expr {
    // Inline two levels of the tree. Simple arithmetic then needs no
    // recursive calls in the compiler's inner loop.
    fn eval(&self, env: Env) -> Option<u64> {
        self.eval_with(env, |child| {
            child.eval_with(env, |leaf| leaf.eval_with(env, |deep| deep.eval(env)))
        })
    }

    #[inline(always)]
    fn eval_with(&self, env: Env, sub: impl Fn(&Expr) -> Option<u64>) -> Option<u64> {
        match self {
            Self::Var(i) => Some(env[*i]),
            Self::Constant(n) => Some(*n),
            Self::Binary(l, op, r) => op(sub(l)?, sub(r)?),
        }
    }
}

fn number(t: &Token) -> Option<u64> {
    if !t.text.starts_with(|c: char| c.is_ascii_digit()) {
        return None;
    }
    t.text.replace('_', "").parse().ok()
}

fn parameter(program: &Program, t: &Token, ty: &str) -> Option<u64> {
    let p = program.params.iter().find(|p| t.is(&p.name))?;
    let [n] = p.value.as_slice() else { return None };
    (render(&p.ty) == ty).then(|| number(n))?
}

// One infix operator per nesting level avoids guessing Rust precedence.
// All variables are u64; literals inherit their type from the surrounding op.
fn parse(ts: &[Token], names: &[&str], program: &Program) -> Option<Expr> {
    let mut depth = 0i32;
    let mut split = None;
    for (i, t) in ts.iter().enumerate() {
        match t.text.as_str() {
            "(" => depth += 1,
            ")" => depth -= 1,
            "+" | "-" | "*" | "%" | "^" | "&" | "|" if depth == 0 && split.replace(i).is_some() => {
                return None;
            }
            _ => {}
        }
        if depth < 0 {
            return None;
        }
    }
    if depth != 0 {
        return None;
    }
    let sub = |xs: &[Token]| parse(xs, names, program).map(Box::new);
    if let Some(i) = split {
        let op: fn(u64, u64) -> Option<u64> = match ts[i].text.as_str() {
            "+" => u64::checked_add,
            "-" => u64::checked_sub,
            "*" => u64::checked_mul,
            "%" => u64::checked_rem,
            "^" => |a, b| Some(a ^ b),
            "&" => |a, b| Some(a & b),
            "|" => |a, b| Some(a | b),
            _ => return None,
        };
        return Some(Expr::Binary(sub(&ts[..i])?, op, sub(&ts[i + 1..])?));
    }
    match ts {
        [v] => {
            if let Some(i) = names.iter().position(|n| v.is(n)) {
                return Some(Expr::Var(i));
            }
            Some(Expr::Constant(
                number(v).or_else(|| parameter(program, v, "u64"))?,
            ))
        }
        [l, inside @ .., r] if l.is("(") && r.is(")") => parse(inside, names, program),
        [v, dot, method, l, arg @ .., r] if dot.is(".") && l.is("(") && r.is(")") => {
            let op: fn(u64, u64) -> Option<u64> = match method.text.as_str() {
                "wrapping_add" => |a, b| Some(a.wrapping_add(b)),
                "wrapping_mul" => |a, b| Some(a.wrapping_mul(b)),
                "wrapping_sub" => |a, b| Some(a.wrapping_sub(b)),
                _ => return None,
            };
            Some(Expr::Binary(sub(std::slice::from_ref(v))?, op, sub(arg)?))
        }
        _ => None,
    }
}

pub(crate) struct Kernel<'a> {
    pub source: &'a RustItem,
    pub name: &'a str,
    pub input: &'a str,
    pub acc: &'a str,
    pub index: &'a str,
    pub count: u64,
    pub initial: &'a [Token],
    pub update: &'a [Token],
    pub result: &'a [Token],
    init: Expr,
    step: Expr,
    finish: Expr,
}

/// The pure fold that `name` calls, whatever else the program declares.
pub(crate) fn kernel<'a>(program: &'a Program, name: &str) -> Option<Kernel<'a>> {
    let mut named = program
        .rust_items
        .iter()
        .filter(|i| i.keyword == "fn" && i.name.as_deref() == Some(name));
    let (Some(item), None) = (named.next(), named.next()) else {
        return None;
    };
    if !item.attrs.is_empty() || item.body.len() > 96 {
        return None;
    }
    let [kw, func, lp, x, colon, ty, rp, arrow, ret, open, bind, mutable, acc, eq, body @ ..] =
        item.body.as_slice()
    else {
        return None;
    };
    let at = body.iter().position(|t| t.is(";"))?;
    let initial = &body[..at];
    let [semi, for_kw, j, in_kw, start, range, bound, brace, dest, assign, rest @ ..] = &body[at..]
    else {
        return None;
    };
    if [
        kw, lp, colon, ty, rp, arrow, ret, open, bind, mutable, eq, semi, for_kw, in_kw, start,
        range, brace, assign,
    ]
    .map(|t| t.text.as_str())
        != [
            "fn", "(", ":", "u64", ")", "->", "u64", "{", "let", "mut", "=", ";", "for", "in", "0",
            "..", "{", "=",
        ]
        || !dest.is(&acc.text)
        || acc.text == x.text
        || j.text == x.text
        || j.text == acc.text
        || x.is("_")
    {
        return None;
    }
    let n = parameter(program, bound, "u64")?;
    let end = rest.iter().position(|t| t.is(";"))?;
    let [close, result @ .., last] = &rest[end + 1..] else {
        return None;
    };
    if !close.is("}") || !last.is("}") {
        return None;
    }
    if !initial.iter().any(|v| v.is(&x.text)) {
        return None;
    }
    let init = parse(initial, &[&x.text], program)?;
    let step = parse(&rest[..end], &[&x.text, &acc.text, &j.text], program)?;
    let finish = parse(result, &[&x.text, &acc.text], program)?;
    Some(Kernel {
        source: item,
        name: &func.text,
        input: &x.text,
        acc: &acc.text,
        index: &j.text,
        count: n,
        initial,
        update: &rest[..end],
        result,
        init,
        step,
        finish,
    })
}

/// What the compiler may still spend on evaluating folds for one program.
pub struct Budget(std::cell::Cell<u64>);

impl Default for Budget {
    fn default() -> Self {
        Budget(std::cell::Cell::new(800_000_000))
    }
}

/// A call to a closed fold whose argument depends only on constants and the
/// process index. The result is the same wherever the call appears.
pub fn specialize(
    program: &Program,
    proc: &Proc,
    call: &[Token],
    budget: &Budget,
) -> Option<String> {
    let [f, l, args @ .., r] = call else {
        return None;
    };
    if !l.is("(") || !r.is(")") || args.len() > 32 {
        return None;
    }
    let kernel = kernel(program, &f.text)?;
    if flow::binds(proc, kernel.name) {
        return None;
    }
    let indexed = proc
        .index
        .as_ref()
        .filter(|(index, _, _)| args.iter().any(|t| t.is(index)));
    let (index, lo, hi) = match indexed {
        None => ("", 0, 1),
        Some((index, lo, hi)) => {
            let ([lo], [hi]) = (lo.as_slice(), hi.as_slice()) else {
                return None;
            };
            let bound = |t| number(t).or_else(|| parameter(program, t, "usize"));
            flow::declared(proc, index)?;
            (index.as_str(), bound(lo)?, bound(hi)?)
        }
    };
    let workers = hi.checked_sub(lo)?;
    if !(1..=16).contains(&workers) {
        return None;
    }
    let n = kernel.count;
    let cost = n
        .checked_mul(kernel.update.len() as u64)?
        .checked_mul(workers)?;
    let left = budget.0.get().checked_sub(cost)?;
    // The argument is evaluated by Rust. Only use a precomputed value for
    // a matching argument, and retain the original call for type checking.
    let mut input = args.to_vec();
    if let [v, a, t, ..] = args {
        if v.is(index) && a.is("as") && t.is("u64") {
            input.drain(1..3);
        }
    }
    let input = parse(&input, &[index], program)?;
    budget.0.set(left);
    let mut arms = String::new();
    let mut inputs = std::collections::BTreeSet::new();
    for i in lo..hi {
        inputs.insert(input.eval([i, 0, 0])?);
    }
    let compute = |arg| {
        let mut value = kernel.init.eval([arg, 0, 0])?;
        for k in 0..n {
            value = kernel.step.eval([arg, value, k])?;
        }
        kernel.finish.eval([arg, value, 0])
    };
    // Bound parallelism. Small folds stay on the caller's stack.
    let results = if n >= 100_000 && inputs.len() == 2 {
        let (a, b) = (*inputs.first()?, *inputs.last()?);
        std::thread::scope(|scope| {
            let first = std::thread::Builder::new()
                .spawn_scoped(scope, || compute(a))
                .ok()?;
            let second = compute(b);
            Some(vec![(a, first.join().ok()??), (b, second?)])
        })?
    } else {
        inputs
            .into_iter()
            .map(|arg| Some((arg, compute(arg)?)))
            .collect::<Option<Vec<_>>>()?
    };
    for (arg, answer) in results {
        arms.push_str(&format!("{arg}u64 => {answer}u64, "));
    }
    Some(format!(
        "match {} {{ {arms}__dg_arg => {}(__dg_arg) }}",
        render(args),
        f.text
    ))
}
