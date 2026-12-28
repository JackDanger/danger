//! Forward copied values out of a repeated integer vector in a direct
//! self-message. See PrivateInbox.direct and RepeatPayload.read_update.
use crate::ast::*;
use crate::lexer::{render, Kind, Token};

fn integer(t: &Token) -> bool {
    matches!(
        t.text.as_str(),
        "u8" | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "usize"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "i128"
            | "isize"
    )
}

fn constant(t: &Token) -> Option<usize> {
    (t.kind == Kind::Literal).then(|| t.text.replace('_', "").parse().ok())?
}

// The program must use the ordinary Vec and vec! from the prelude.
// A local import or item could hide the macro or change the payload type.
fn ordinary_scope(body: &[Stmt]) -> bool {
    body.iter().all(|s| {
        if let StmtKind::Rust(ts) = &s.kind {
            if ts.iter().any(|t| {
                matches!(
                    t.text.as_str(),
                    "use"
                        | "include"
                        | "macro_rules"
                        | "type"
                        | "struct"
                        | "enum"
                        | "mod"
                        | "extern"
                )
            }) {
                return false;
            }
        }
        s.children().iter().all(|b| ordinary_scope(b))
    })
}

/// An item that can neither give the message type a destructor nor change
/// what `Vec`, `vec!` or an integer type means.
fn unrelated(item: &RustItem, message: &str) -> bool {
    let named = item.name.as_deref().unwrap_or_default();
    matches!(
        item.keyword.as_str(),
        "fn" | "struct" | "enum" | "const" | "impl"
    ) && named != "Vec"
        && !crate::flow::integer(named)
        && !(item.keyword == "impl" && item.body.iter().any(|t| t.is(message)))
}

// Every use must be a by-value, statically in-bounds projection. Keep the
// same order and casts for the updates. References, mutation and arbitrary
// expressions need the original allocation, even with just one receiver.
fn update(tokens: &[Token], binding: &Token, len: usize) -> Option<String> {
    let [lhs, op, name, l, index, r, cast @ .., semi] = tokens else {
        return None;
    };
    if !lhs.is_ident()
        || lhs.is(&binding.text)
        || !name.is(&binding.text)
        || !matches!(
            op.text.as_str(),
            "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "^=" | "|=" | "&="
        )
        || !l.is("[")
        || !r.is("]")
        || !semi.is(";")
        || constant(index)? >= len
        || !(cast.is_empty() || matches!(cast, [a, ty] if a.is("as") && integer(ty)))
    {
        return None;
    }
    Some(format!(
        "{} {} __dg_repeated{};",
        lhs.text,
        op.text,
        if cast.is_empty() {
            String::new()
        } else {
            format!(" {}", render(cast))
        }
    ))
}

/// Called only for an adjacent send/receive already eligible for direct delivery.
pub fn forward(program: &Program, proc: &Proc, send: &Stmt, receive: &Stmt) -> Option<Vec<String>> {
    let StmtKind::Send { message, .. } = &send.kind else {
        return None;
    };
    let [ty, path, variant, open, mac, bang, l, value @ .., semi, count, r, close] =
        message.as_slice()
    else {
        return None;
    };
    if !path.is("::")
        || !open.is("(")
        || !mac.is("vec")
        || !bang.is("!")
        || !l.is("[")
        || !semi.is(";")
        || !r.is("]")
        || !close.is(")")
    {
        return None;
    }
    let len = constant(count)?;
    if len == 0 || len > isize::MAX as usize / 16 || program.unwinds || proc.may_panic {
        return None;
    }
    let item = program
        .rust_items
        .iter()
        .find(|i| i.name.as_deref() == Some(ty.text.as_str()))?;
    if !program
        .rust_items
        .iter()
        .all(|i| std::ptr::eq(i, item) || unrelated(i, &ty.text))
    {
        return None;
    }
    let [keyword, name, left, variants @ .., right] = item.body.as_slice() else {
        return None;
    };
    if !item.attrs.is_empty()
        || !keyword.is("enum")
        || !name.is(&ty.text)
        || !left.is("{")
        || !right.is("}")
        || !ordinary_scope(&proc.body)
        || !matches!(proc.mailbox.as_ref()?.message.as_slice(), [m] if m.is(&ty.text))
    {
        return None;
    }
    let variants = crate::sugar::split_top(variants, ",");
    let elem = variants.iter().find_map(|v| match v.as_slice() {
        [tag, o, vec, lt, t, gt, c]
            if tag.is(&variant.text)
                && o.is("(")
                && vec.is("Vec")
                && lt.is("<")
                && integer(t)
                && gt.is(">")
                && c.is(")") =>
        {
            Some(t)
        }
        _ => None,
    })?;
    match value {
        [x] if x.is_ident() || x.kind == Kind::Literal => {}
        [x, a, t] if (x.is_ident() || x.kind == Kind::Literal) && a.is("as") && integer(t) => {}
        _ => return None,
    }
    let StmtKind::Receive { arms, .. } = &receive.kind else {
        return None;
    };
    let [arm] = arms.as_slice() else { return None };
    let [m, sep, v, o, binding, c] = arm.pattern.as_slice() else {
        return None;
    };
    if arm.from.is_some()
        || arm.guard.is_some()
        || !m.is(&ty.text)
        || !sep.is("::")
        || !v.is(&variant.text)
        || !o.is("(")
        || !binding.is_ident()
        || !c.is(")")
    {
        return None;
    }
    let mut lines = vec![format!(
        "let __dg_repeated: {} = {};",
        elem.text,
        render(value)
    )];
    for s in &arm.body {
        match &s.kind {
            StmtKind::Aux(_) | StmtKind::Let { aux: true, .. } => {}
            StmtKind::Rust(ts) => lines.push(update(ts, binding, len)?),
            _ => return None,
        }
    }
    (lines.len() > 1).then_some(lines)
}
