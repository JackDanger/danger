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
/// array or slice argument. No lets, calls, casts, other bindings or mutation intervene.
/// The primitive slice method is named directly, so no trait method on the
/// array can intercept it. See literal_index, guarded_index and remainder_index in
/// proofs/src/ContractElision.antt.
pub(super) fn expression(words: &[&str]) -> Option<String> {
    if let Some(write) = mutable_write(words) {
        return Some(write);
    }
    let words = words.strip_prefix(&["pub"]).unwrap_or(words);
    let ["fn", _, "(", array, ":", "&", "[", ty, shape @ ..] = words else {
        return None;
    };
    if !super::scalar(ty) {
        return None;
    }
    let read = |index: &str| format!("unsafe {{ *<[_]>::get_unchecked({array}, {index}) }}");
    // Reconstruct the guard from the exact receiver of get_unchecked.
    // The early_index theorem applies with limit = len, including len = 0.
    let (len, tail) = match shape {
        ["]", ",", i, ":", "usize", ")", "->", ret, "{", "if", tested, "<", measured, ".", "len", "(", ")", "{", receiver, "[", arg, "]", "}", "else", "{", "0", "}", "}"]
        | ["]", ",", i, ":", "usize", ")", "->", ret, "{", "if", tested, ">=", measured, ".", "len", "(", ")", "{", "return", "0", ";", "}", receiver, "[", arg, "]", "}"]
            if ret == ty && *ty != "bool" && measured == array && receiver == array
                && i == tested && i == arg && i != array =>
        {
            return Some(format!(" if {i} < <[_]>::len({array}) {{ {} }} else {{ 0 }} ", read(i)));
        }
        [";", size, "]", tail @ ..] => (decimal(size)?, tail),
        _ => return None,
    };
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

fn mutable_write(words: &[&str]) -> Option<String> {
    let words = words.strip_prefix(&["pub"]).unwrap_or(words);
    let ["fn", _, "(", array, ":", "&", "mut", "[", ty, "]", ",", i, ":", "usize", ",", val, ":", val_ty, ")", tail @ ..] = words else {
        return None;
    };
    if !super::scalar(ty) || val_ty != ty || array == i || array == val || i == val {
        return None;
    }
    let write = |rhs: &str| format!("unsafe {{ *<[_]>::get_unchecked_mut({array}, {i}) = {rhs}; }}");
    match tail {
        ["{", "if", tested, "<", measured, ".", "len", "(", ")", "{", receiver, "[", arg, "]", "=", rhs, ";", "}", "}"]
        | ["{", "if", tested, ">=", measured, ".", "len", "(", ")", "{", "return", ";", "}", receiver, "[", arg, "]", "=", rhs, ";", "}"]
            if measured == array && receiver == array && tested == i && arg == i && rhs == val =>
        {
            Some(format!(" if {i} < <[_]>::len({array}) {{ {} }} ", write(val)))
        }
        ["->", "bool", "{", "if", tested, "<", measured, ".", "len", "(", ")", "{", receiver, "[", arg, "]", "=", rhs, ";", "true", "}", "else", "{", "false", "}", "}"]
        | ["->", "bool", "{", "if", tested, ">=", measured, ".", "len", "(", ")", "{", "return", "false", ";", "}", receiver, "[", arg, "]", "=", rhs, ";", "true", "}"]
            if measured == array && receiver == array && tested == i && arg == i && rhs == val =>
        {
            Some(format!(" if {i} < <[_]>::len({array}) {{ {} true }} else {{ false }} ", write(val)))
        }
        _ => None,
    }
}
