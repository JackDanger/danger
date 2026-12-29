//! Elide the second discriminant check without any unchecked operation.
//! The whole function must be a projection with an already evaluated Copy
//! fallback. Even a pure-looking call here could panic if evaluated eagerly.

use super::scalar;

pub(super) fn expression(words: &[&str]) -> Option<String> {
    let words = words.strip_prefix(&["pub"]).unwrap_or(words);
    let ["fn", _, "(", value, ":", rest @ ..] = words else {
        return None;
    };
    let (payload, positive, negative, tail) = match rest {
        ["Option", "<", ty, ">", tail @ ..] => (ty, "is_some", "is_none", tail),
        ["Result", "<", ty, ",", err, ">", tail @ ..] if scalar(err) => {
            (ty, "is_ok", "is_err", tail)
        }
        _ => return None,
    };
    if !scalar(payload) {
        return None;
    }
    let (param, tail) = match tail {
        [",", arg, ":", ty, tail @ ..] if arg != value && ty == payload => (Some(arg), tail),
        _ => (None, tail),
    };
    let [")", "->", ret, "{", "if", tested, ".", guard, "(", ")", "{", branches @ ..] = tail else {
        return None;
    };
    if ret != payload || tested != value {
        return None;
    }
    let fallback = match branches {
        ["return", x, ".", "unwrap", "(", ")", ";", "}", d, "}"]
        | [x, ".", "unwrap", "(", ")", "}", "else", "{", d, "}", "}"]
            if x == value && *guard == positive => d,
        ["return", d, ";", "}", x, ".", "unwrap", "(", ")", "}"]
        | [d, "}", "else", "{", x, ".", "unwrap", "(", ")", "}", "}"]
            if x == value && *guard == negative => d,
        _ => return None,
    };
    let valid = match param {
        Some(arg) => fallback == arg,
        None if *payload == "bool" => matches!(*fallback, "true" | "false"),
        None => *fallback == "0",
    };
    valid.then(|| format!(" {value}.unwrap_or({fallback}) "))
}
