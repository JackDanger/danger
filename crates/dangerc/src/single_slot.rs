//! Encode a single-producer, single-consumer readiness flag in a spare
//! payload value. See proofs/src/SingleSlot.antt for the SC simulation.
use crate::ast::*;
use crate::lexer::{render, Token};

#[derive(Clone, Copy)]
pub struct Channel<'a> {
    pub send: &'a Stmt,
    pub receive: &'a Stmt,
    pub payload: &'a Place,
    pub binding: &'a str,
    pub work: &'a [Stmt],
    pub disabled_by: Option<&'a str>,
}

fn load(s: &Stmt) -> Option<(&str, &Place)> {
    let StmtKind::Let {
        name,
        mutable: false,
        aux: false,
        rhs:
            Rhs::Op(Op::Load {
                place,
                order: Ordering::SeqCst,
                until: None,
            }),
        ..
    } = &s.kind
    else {
        return None;
    };
    place.index.is_none().then_some((name, place))
}

fn store<'a>(s: &'a Stmt, value: &str) -> Option<&'a Place> {
    let StmtKind::OpStmt(Op::Store {
        place,
        order: Ordering::SeqCst,
        value: expr,
    }) = &s.kind
    else {
        return None;
    };
    (place.index.is_none() && matches!(&expr[..], [v] if v.is(value))).then_some(place)
}

fn wait_for(s: &Stmt, full: bool) -> Option<&str> {
    let StmtKind::Loop { body } = &s.kind else {
        return None;
    };
    let [probe, test] = body.as_slice() else {
        return None;
    };
    let (name, place) = load(probe)?;
    let StmtKind::If {
        cond,
        then,
        otherwise: None,
    } = &test.kind
    else {
        return None;
    };
    let exits = if full {
        matches!(&cond[..], [id] if id.is(name))
    } else {
        matches!(&cond[..], [bang, id] if bang.is("!") && id.is(name))
    };
    (exits
        && matches!(
            &then[..],
            [Stmt {
                kind: StmtKind::Break,
                ..
            }]
        ))
    .then_some(&place.name)
}

fn guarded_publish<'a>(s: &'a Stmt, flag: &str, negated: bool) -> Option<&'a str> {
    let StmtKind::If {
        cond,
        then,
        otherwise: None,
    } = &s.kind
    else {
        return None;
    };
    let [set] = then.as_slice() else { return None };
    if store(set, "true")?.name != flag {
        return None;
    }
    match cond.as_slice() {
        [v] if !negated => Some(&v.text),
        [bang, v] if negated && bang.is("!") => Some(&v.text),
        _ => None,
    }
}

// Require a built-in unsigned range. A custom iterator need not leave room
// for the offset, even when its source text happens to contain "..".
fn range(tokens: &[Token], program: &Program, prim: &str) -> bool {
    let bound = |t: &Token| {
        t.text.parse::<u64>().is_ok()
            || program
                .params
                .iter()
                .any(|p| t.is(&p.name) && render(&p.ty) == prim)
    };
    match tokens {
        [lo, dots, hi] => dots.is("..") && bound(lo) && bound(hi),
        [lo, dots, hi, plus, one] => {
            dots.is("..") && bound(lo) && bound(hi) && plus.is("+") && one.text == "1"
        }
        _ => false,
    }
}

// The remaining statements can consume a local value, but cannot touch
// either atomic, transfer control to another block or hide an operation.
fn local(stmt: &Stmt) -> bool {
    match &stmt.kind {
        StmtKind::Aux(_) | StmtKind::Label(_) => true,
        StmtKind::Rust(tokens)
        | StmtKind::Let {
            rhs: Rhs::Expr(tokens),
            ..
        } => tokens
            .iter()
            .all(|t| !t.text.starts_with("__") && !t.is("unsafe")),
        _ => false,
    }
}

fn pair<'a>(program: &'a Program, sender: &'a Proc, reader: &'a Proc) -> Option<Channel<'a>> {
    let [send] = sender.body.as_slice() else {
        return None;
    };
    let StmtKind::For { var, iter, body } = &send.kind else {
        return None;
    };
    let (probe, write, disabled_by) = match body.as_slice() {
        [probe, write, publish] if store(publish, "true")?.name == wait_for(probe, false)? => {
            (probe, write, None)
        }
        // A deliberately broken configuration can publish before writing.
        // Only specialize the branch proven to publish afterwards.
        [probe, early, write, late] => {
            let flag = wait_for(probe, false)?;
            let v = guarded_publish(early, flag, false)?;
            if guarded_publish(late, flag, true)? != v
                || !program.variants.iter().any(|x| x.name == v)
            {
                return None;
            }
            (probe, write, Some(v))
        }
        _ => return None,
    };
    let flag = wait_for(probe, false)?;
    let payload = store(write, var)?;
    let scalar = |name: &str, init: &str| {
        let field = program.shared.iter().find(|s| s.name == name)?;
        let SharedKind::Atomic { prim } = &field.kind else {
            return None;
        };
        (!field.havoc && render(&field.init) == init).then_some(prim.as_str())
    };
    let prim = scalar(&payload.name, "0")?;
    if scalar(flag, "false")? != "bool"
        || !matches!(prim, "u8" | "u16" | "u32" | "u64" | "usize")
        || !range(iter, program, prim)
    {
        return None;
    }

    let mut blocks = reader.body.iter().filter(|s| !local(s));
    let receive = blocks.next()?;
    if blocks.next().is_some() {
        return None;
    }
    let StmtKind::For { body, .. } = &receive.kind else {
        return None;
    };
    let [poll, read, work @ .., ack] = body.as_slice() else {
        return None;
    };
    let (binding, source) = load(read)?;
    if wait_for(poll, true)? != flag
        || source.name != payload.name
        || !work.iter().all(local)
        || store(ack, "false")?.name != flag
    {
        return None;
    }
    Some(Channel {
        send,
        receive,
        payload,
        binding,
        work,
        disabled_by,
    })
}

pub fn find(program: &Program) -> Option<Channel<'_>> {
    let [a, b] = program.procs.as_slice() else {
        return None;
    };
    if program.unwinds
        || !program.rust_items.is_empty()
        || program.shared.len() != 2
        || [a, b].iter().any(|p| {
            p.index.is_some() || p.daemon || p.dormant || p.mailbox.is_some() || p.may_panic
        })
    {
        return None;
    }
    pair(program, a, b).or_else(|| pair(program, b, a))
}
