//! Exact scalar literals for analyses which cannot evaluate general Rust.
use crate::lexer::{Kind, Token};

pub fn maximum(ty: &str) -> Option<u64> {
    match ty {
        "bool" => Some(1),
        "u8" => Some(u8::MAX.into()),
        "u16" => Some(u16::MAX.into()),
        "u32" => Some(u32::MAX.into()),
        "u64" => Some(u64::MAX),
        _ => None,
    }
}

pub fn literal(ty: &str, tokens: &[Token]) -> Option<u64> {
    let [token] = tokens else { return None };
    if ty == "bool" {
        return match token.text.as_str() {
            "true" => Some(1),
            "false" => Some(0),
            _ => None,
        };
    }
    let n = magnitude(ty, token)?;
    (n <= maximum(ty)?).then_some(n)
}

/// Parse a magnitude without a sign. Each caller checks the range of its type.
pub(super) fn magnitude(ty: &str, token: &Token) -> Option<u64> {
    if token.kind != Kind::Literal {
        return None;
    }
    let digits = token.text.strip_suffix(ty).unwrap_or(&token.text);
    let (digits, radix) = if let Some(s) = digits.strip_prefix("0x") {
        (s, 16)
    } else if let Some(s) = digits.strip_prefix("0b") {
        (s, 2)
    } else if let Some(s) = digits.strip_prefix("0o") {
        (s, 8)
    } else {
        (digits, 10)
    };
    u64::from_str_radix(&digits.replace('_', ""), radix).ok()
}
