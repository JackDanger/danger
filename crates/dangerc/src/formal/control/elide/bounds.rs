//! A small independent check on the exact function that will be compiled.
//! A proof of a precondition at call sites is deliberately insufficient
//! to introduce unsafe code. The accepted indices are safe for every input.

fn decimal(s: &str) -> Option<usize> {
    if s.bytes().all(|b| b.is_ascii_digit()) {
        s.parse().ok()
    } else {
        None
    }
}

/// SAFETY of the generated read: the only receiver is the actual immutable
/// array argument. No lets, calls, casts, other bindings or mutation intervene.
/// The primitive slice method is named directly, so no trait method on the
/// array can intercept it. See literal_index, guarded_index and remainder_index in
/// proofs/src/ContractElision.antt.
pub(super) fn expression(words: &[&str]) -> Option<String> {
    let words = words.strip_prefix(&["pub"]).unwrap_or(words);
    let ["fn", _, "(", array, ":", "&", "[", ty, ";", size, "]", tail @ ..] = words else {
        return None;
    };
    if !super::scalar(ty) {
        return None;
    }
    let len = decimal(size)?;
    let read = |index: &str| format!("unsafe {{ *<[_]>::get_unchecked({array}, {index}) }}");
    let expr = match tail {
        [")", "->", ret, "{", receiver, "[", k, "]", "}"]
            if ret == ty && receiver == array && decimal(k)? < len =>
        {
            read(&format!("{k}usize"))
        }
        [",", i, ":", "usize", ")", "->", ret, "{", receiver, "[", arg, "%", k, "]", "}"]
            if ret == ty
                && receiver == array
                && i == arg
                && i != array
                && (1..=len).contains(&decimal(k)?) =>
        {
            read(&format!("{i} % {k}usize"))
        }
        [",", i, ":", "usize", ")", "->", ret, "{", "if", tested, ">=", limit, "{", "return", "0", ";", "}", receiver, "[", arg, "]", "}"]
        | [",", i, ":", "usize", ")", "->", ret, "{", "if", tested, "<", limit, "{", "return", receiver, "[", arg, "]", ";", "}", "0", "}"]
        | [",", i, ":", "usize", ")", "->", ret, "{", "if", tested, "<", limit, "{", receiver, "[", arg, "]", "}", "else", "{", "0", "}", "}"]
            if ret == ty
                && *ty != "bool"
                && receiver == array
                && i == tested
                && i == arg
                && i != array
                && (1..=len).contains(&decimal(limit)?) =>
        {
            format!("if {i} < {limit}usize {{ {} }} else {{ 0 }}", read(i))
        }
        _ => return None,
    };
    Some(format!(" {expr} "))
}
