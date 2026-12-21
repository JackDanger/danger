//! Interleave independent scalar folds from a dynamic work queue. Claims
//! remain individual SC operations. Only private, total arithmetic crosses
//! a later claim and the final partial group uses the original helper.
use crate::ast::*;
use crate::fold;
use crate::lexer::render;
use std::collections::BTreeSet;

const WIDTH: usize = 8;

struct Updates<'a> {
    program: &'a Program,
    locals: BTreeSet<&'a str>,
    function: &'a str,
    key: &'a str,
    calls: usize,
}

impl Updates<'_> {
    // Reuse a single result within the iteration. Preserve the order and
    // condition of every local update, including feature-gated variants.
    fn render(&mut self, body: &[Stmt]) -> Option<String> {
        let mut out = String::new();
        for stmt in body {
            match &stmt.kind {
                StmtKind::Rust(tokens) => {
                    let [local, op, rhs @ .., semi] = tokens.as_slice() else {
                        return None;
                    };
                    if !self.locals.contains(local.text.as_str())
                        || !semi.is(";")
                        || !matches!(op.text.as_str(), "+=" | "-=" | "^=" | "|=" | "&=" | "*=")
                    {
                        return None;
                    }
                    let value = match rhs {
                        [f, l, x, r]
                            if f.is(self.function) && l.is("(") && x.is(self.key) && r.is(")") =>
                        {
                            self.calls += 1;
                            "__dg_result".to_owned()
                        }
                        [v] if v.is(self.key) || v.text.parse::<u64>().is_ok() => v.text.clone(),
                        _ => return None,
                    };
                    out.push_str(&format!("{} {} {value};\n", local.text, op.text));
                }
                StmtKind::If {
                    cond,
                    then,
                    otherwise: None,
                } if cond.len() == 1
                    && self.program.variants.iter().any(|v| cond[0].is(&v.name)) =>
                {
                    let unconditional = self.calls;
                    out.push_str(&format!(
                        "if {} {{ {} }}\n",
                        render(cond),
                        self.render(then)?
                    ));
                    self.calls = unconditional;
                }
                _ => return None,
            }
        }
        Some(out)
    }
}

pub fn group(program: &Program, proc: &Proc, stmt: &Stmt, claim: &str) -> Option<String> {
    let kernel = fold::kernel(program)?;
    // Only literal, nonzero remainder divisors. The other admitted integer
    // operations are total with release overflow checks disabled.
    if kernel.count < 256
        || program.unwinds
        || program.rust_items[0]
            .body
            .windows(3)
            .any(|w| w[0].is("%") && (w[2].is(".") || !matches!(w[1].text.parse::<u64>(), Ok(1..))))
    {
        return None;
    }
    let StmtKind::Loop { body } = &stmt.kind else {
        return None;
    };
    let [first, stop, work @ ..] = body.as_slice() else {
        return None;
    };
    let StmtKind::Let {
        name: key,
        aux: false,
        mutable: false,
        rhs:
            Rhs::Op(Op::Fetch {
                place,
                kind: FetchOp::Add,
                order: Ordering::SeqCst,
                value,
            }),
        ..
    } = &first.kind
    else {
        return None;
    };
    if place.index.is_some()
        || render(value) != "1"
        || !program.shared.iter().any(|s| {
            s.name == place.name && matches!(&s.kind,SharedKind::Atomic{prim} if prim=="u64")
        })
    {
        return None;
    }
    let StmtKind::If {
        cond,
        then,
        otherwise: None,
    } = &stop.kind
    else {
        return None;
    };
    let [k, ge, bound] = cond.as_slice() else {
        return None;
    };
    if !k.is(key)
        || !ge.is(">=")
        || !matches!(
            then.as_slice(),
            [Stmt {
                kind: StmtKind::Break,
                ..
            }]
        )
        || !program
            .params
            .iter()
            .any(|p| bound.is(&p.name) && render(&p.ty) == "u64")
    {
        return None;
    }
    let at = proc.body.iter().position(|s| std::ptr::eq(s, stmt))?;
    let mut locals = BTreeSet::new();
    for binding in &proc.body[..at] {
        let StmtKind::Let {
            name,
            ty: Some(ty),
            aux: false,
            mutable: true,
            ..
        } = &binding.kind
        else {
            return None;
        };
        if render(ty) != "u64" || name == key || name.starts_with("__dg_") {
            return None;
        }
        locals.insert(name.as_str());
    }
    if key.starts_with("__dg_")
        || program.rust_items[0]
            .body
            .iter()
            .any(|t| t.text.starts_with("__dg_"))
        || program.params.iter().any(|p| p.name.starts_with("__dg_"))
        || program.variants.iter().any(|v| v.name.starts_with("__dg_"))
    {
        return None;
    }
    let mut updates = Updates {
        program,
        locals,
        function: kernel.name,
        key,
        calls: 0,
    };
    let work = updates.render(work)?;
    if updates.calls == 0 {
        return None;
    }
    let fold::Kernel {
        input,
        acc,
        index,
        count,
        name,
        ..
    } = kernel;
    let init = render(kernel.initial);
    let step = render(kernel.update);
    let finish = render(kernel.result);
    let limit = &bound.text;
    Some(format!(
        r#"
    loop {{
        let mut __dg_keys = [0u64; {WIDTH}];
        let mut __dg_used = 0usize;
        for __dg_lane in 0..{WIDTH} {{
            let {key} = {claim};
            if {key} >= {limit} {{ break; }}
            __dg_keys[__dg_lane] = {key};
            __dg_used += 1;
        }}
        if __dg_used < {WIDTH} {{
            for __dg_lane in 0..__dg_used {{
                let {key} = __dg_keys[__dg_lane];
                let __dg_result = {name}({key});
                {work}
            }}
            break;
        }}
        let mut __dg_states = [0u64; {WIDTH}];
        for __dg_lane in 0..{WIDTH} {{
            let {input} = __dg_keys[__dg_lane];
            __dg_states[__dg_lane] = {init};
        }}
        for {index} in 0u64..{count}u64 {{
            for __dg_lane in 0..{WIDTH} {{
                let {input} = __dg_keys[__dg_lane];
                let {acc} = __dg_states[__dg_lane];
                __dg_states[__dg_lane] = {step};
            }}
        }}
        for __dg_lane in 0..{WIDTH} {{
            let {key} = __dg_keys[__dg_lane];
            let __dg_result = {{
                let {input} = {key};
                let {acc} = __dg_states[__dg_lane];
                {finish}
            }};
            {work}
        }}
    }}"#
    ))
}
