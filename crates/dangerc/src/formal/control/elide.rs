//! Sound `--release` overflow and bounds-check elision from proved contracts.
//!
//! Backed by the zero-axiom AnTT soundness proof in `proofs/src/ContractElision.antt`
//! (`elided_matches_checked`, `all_calls_match`, `unproved_overflow_diverges`):
//!
//! A contracted function `f` is eligible for `--release` checked-arithmetic elision **only if**:
//! 1. SMT proved `f`'s contract (`requires(x) => !overflow(body, x) && !oob(body, x)`) with
//!    non-vacuous preconditions; AND
//! 2. Either:
//!    - `f` has no `#[requires]` preconditions (overflow-free for all possible inputs), OR
//!    - `f` is module-private (not `pub`) AND every caller of `f` in the program is also in
//!      `report.proved` (so SMT verified `f`'s `#[requires]` at every call site).
//!
//! Whenever any contract or caller is unproved, `f` is **never** elided.

use std::collections::BTreeSet;

use super::contracts::{ContractProofMethod, ContractReport, ContractVerdict};
use crate::ast::{Program, RustItem};

/// Result of running release check elision on contract-stripped Rust source.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElisionResult {
    pub source: String,
    pub elided_fns: Vec<String>,
    pub elided_ops: usize,
}

/// Computes the exact set of contracted function names that may soundly elide runtime
/// arithmetic overflow checks in `--release` builds.
pub fn eligible_for_elision(program: &Program, report: &ContractReport) -> BTreeSet<String> {
    let smt_proved: BTreeSet<&str> = report
        .results
        .iter()
        .filter_map(|r| match &r.verdict {
            ContractVerdict::Proved {
                vacuous_requires: false,
                method: ContractProofMethod::Smt,
                ..
            } => Some(r.name.as_str()),
            _ => None,
        })
        .collect();
    if smt_proved.is_empty() {
        return BTreeSet::new();
    }

    // Collect every contracted function name referenced by an unproved `fn`, `proc`, or `spec`.
    let mut called_by_unproved: BTreeSet<&str> = BTreeSet::new();
    for item in &program.rust_items {
        if item.keyword != "fn" {
            continue;
        }
        let caller_name = item.name.as_deref().unwrap_or("");
        if report.proved.contains(caller_name) {
            continue;
        }
        for tok in &item.body {
            if tok.text != caller_name && smt_proved.contains(tok.text.as_str()) {
                called_by_unproved.insert(
                    smt_proved
                        .get(tok.text.as_str())
                        .copied()
                        .unwrap_or(""),
                );
            }
        }
    }
    // Any call from a `.dg` process or spec has not been discharged by `contracts::verify` alone,
    // so conservatively treat any `smt_proved` function mentioned in a `proc` or `spec` as having
    // an unverified call site (functions with empty `requires` are still unconditionally eligible).
    if !program.procs.is_empty() || !program.specs.is_empty() {
        for &callee in &smt_proved {
            called_by_unproved.insert(callee);
        }
    }

    let mut eligible = BTreeSet::new();
    for item in program.contracted_fns() {
        let Some(name) = item.name.as_deref() else {
            continue;
        };
        if !smt_proved.contains(name) {
            continue;
        }
        if item.contract.requires.is_empty() {
            // Unconditionally overflow-free for all inputs: safe for every caller.
            eligible.insert(name.to_owned());
        } else if !is_public_fn(item) && !called_by_unproved.contains(name) {
            // Private function whose every caller is also proved: every call site satisfies `requires`.
            eligible.insert(name.to_owned());
        }
    }
    eligible
}

fn is_public_fn(item: &RustItem) -> bool {
    item.body.first().is_some_and(|t| t.is("pub"))
}

/// Lowers checked integer arithmetic (`+`, `-`, `*`, `+=`, `-=`, `*=`) inside eligible
/// proved-no-overflow functions to wrapping operations (`wrapping_add`, `wrapping_sub`,
/// `wrapping_mul`) and annotates each rewritten function with `#[allow(arithmetic_overflow)]`.
///
/// Expects `source` to already have contract attributes stripped (or strips none itself).
pub fn elide_proved_checks(
    source: &str,
    program: &Program,
    report: &ContractReport,
) -> ElisionResult {
    let eligible = eligible_for_elision(program, report);
    if eligible.is_empty() {
        return ElisionResult {
            source: source.to_owned(),
            elided_fns: Vec::new(),
            elided_ops: 0,
        };
    }

    let spans = find_fn_body_spans(source, &eligible);
    if spans.is_empty() {
        return ElisionResult {
            source: source.to_owned(),
            elided_fns: Vec::new(),
            elided_ops: 0,
        };
    }

    let mut out = String::with_capacity(source.len() + spans.len() * 64);
    let mut cursor = 0usize;
    let mut elided_fns = Vec::new();
    let mut total_ops = 0usize;

    for span in spans {
        let body_src = &source[span.body_open + 1..span.body_close];
        let (rewritten_body, ops) = rewrite_body_arithmetic(body_src);
        if ops == 0 {
            continue;
        }
        out.push_str(&source[cursor..span.fn_start]);
        out.push_str("#[allow(arithmetic_overflow)] ");
        out.push_str(&source[span.fn_start..=span.body_open]);
        out.push_str(&rewritten_body);
        out.push('}');
        cursor = span.body_close + 1;
        elided_fns.push(span.name);
        total_ops += ops;
    }
    out.push_str(&source[cursor..]);

    ElisionResult {
        source: out,
        elided_fns,
        elided_ops: total_ops,
    }
}

struct FnSpan {
    name: String,
    fn_start: usize,
    body_open: usize,
    body_close: usize,
}

/// Scans `source` (skipping comments and string literals) to locate the byte ranges of
/// top-level `fn <name>(...) ... { ... }` items whose names are in `targets`.
fn find_fn_body_spans(source: &str, targets: &BTreeSet<String>) -> Vec<FnSpan> {
    let bytes = source.as_bytes();
    let mut spans = Vec::new();
    let mut i = 0usize;
    let mut brace_depth = 0usize;

    while i < bytes.len() {
        if let Some(next) = skip_comment_or_string(bytes, i) {
            i = next;
            continue;
        }
        let b = bytes[i];
        if b == b'{' {
            brace_depth += 1;
            i += 1;
            continue;
        }
        if b == b'}' {
            brace_depth = brace_depth.saturating_sub(1);
            i += 1;
            continue;
        }
        if brace_depth == 0 && is_ident_start(b) {
            let tok_start = i;
            let tok_end = scan_ident(bytes, i);
            let word = &source[tok_start..tok_end];
            if word == "fn" {
                // Find the function name right after `fn`.
                let mut j = skip_ws_and_comments(bytes, tok_end);
                if j < bytes.len() && is_ident_start(bytes[j]) {
                    let name_start = j;
                    let name_end = scan_ident(bytes, j);
                    let name = &source[name_start..name_end];
                    if targets.contains(name) {
                        // Scan forward to the opening `{` of the body (at paren depth 0).
                        j = name_end;
                        let mut pdepth = 0usize;
                        let mut body_open = None;
                        while j < bytes.len() {
                            if let Some(next) = skip_comment_or_string(bytes, j) {
                                j = next;
                                continue;
                            }
                            match bytes[j] {
                                b'(' | b'[' => pdepth += 1,
                                b')' | b']' => pdepth = pdepth.saturating_sub(1),
                                b'{' if pdepth == 0 => {
                                    body_open = Some(j);
                                    break;
                                }
                                b';' if pdepth == 0 => break,
                                _ => {}
                            }
                            j += 1;
                        }
                        if let Some(open) = body_open {
                            if let Some(close) = find_matching_brace(bytes, open) {
                                // Walk back to include `pub`, `const`, `unsafe` if immediately before `fn`.
                                let fn_start = backtrack_fn_modifiers(source, tok_start);
                                spans.push(FnSpan {
                                    name: name.to_owned(),
                                    fn_start,
                                    body_open: open,
                                    body_close: close,
                                });
                                i = close + 1;
                                continue;
                            }
                        }
                    }
                }
            }
            i = tok_end;
            continue;
        }
        i += 1;
    }
    spans
}

fn backtrack_fn_modifiers(source: &str, mut start: usize) -> usize {
    let bytes = source.as_bytes();
    loop {
        let mut j = start;
        while j > 0 && matches!(bytes[j - 1], b' ' | b'\t') {
            j -= 1;
        }
        if j == 0 || !is_ident_cont(bytes[j - 1]) {
            break;
        }
        let end = j;
        while j > 0 && is_ident_cont(bytes[j - 1]) {
            j -= 1;
        }
        let word = &source[j..end];
        if matches!(word, "pub" | "const" | "unsafe" | "async") {
            start = j;
        } else {
            break;
        }
    }
    start
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn is_ident_cont(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn scan_ident(bytes: &[u8], mut i: usize) -> usize {
    while i < bytes.len() && is_ident_cont(bytes[i]) {
        i += 1;
    }
    i
}

fn skip_ws_and_comments(bytes: &[u8], mut i: usize) -> usize {
    while i < bytes.len() {
        if bytes[i].is_ascii_whitespace() {
            i += 1;
        } else if let Some(next) = skip_comment_only(bytes, i) {
            i = next;
        } else {
            break;
        }
    }
    i
}

fn skip_comment_only(bytes: &[u8], i: usize) -> Option<usize> {
    if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
        let mut j = i + 2;
        while j < bytes.len() && bytes[j] != b'\n' {
            j += 1;
        }
        return Some(j);
    }
    if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
        let mut j = i + 2;
        let mut depth = 1usize;
        while j + 1 < bytes.len() && depth > 0 {
            if bytes[j] == b'/' && bytes[j + 1] == b'*' {
                depth += 1;
                j += 2;
            } else if bytes[j] == b'*' && bytes[j + 1] == b'/' {
                depth -= 1;
                j += 2;
            } else {
                j += 1;
            }
        }
        return Some(j);
    }
    None
}

fn skip_comment_or_string(bytes: &[u8], i: usize) -> Option<usize> {
    if let Some(next) = skip_comment_only(bytes, i) {
        return Some(next);
    }
    if bytes[i] == b'"' {
        let mut j = i + 1;
        while j < bytes.len() {
            if bytes[j] == b'\\' {
                j += 2;
                continue;
            }
            if bytes[j] == b'"' {
                return Some(j + 1);
            }
            j += 1;
        }
        return Some(bytes.len());
    }
    if bytes[i] == b'\'' {
        // Distinguish char literal `'a'` / `'\n'` from lifetime `'a`.
        if i + 2 < bytes.len() && bytes[i + 1] == b'\\' {
            let mut j = i + 3;
            while j < bytes.len() && bytes[j] != b'\'' && bytes[j] != b'\n' {
                j += 1;
            }
            if j < bytes.len() && bytes[j] == b'\'' {
                return Some(j + 1);
            }
        } else if i + 2 < bytes.len() && bytes[i + 2] == b'\'' {
            return Some(i + 3);
        }
    }
    None
}

fn find_matching_brace(bytes: &[u8], open: usize) -> Option<usize> {
    let mut i = open + 1;
    let mut depth = 1usize;
    while i < bytes.len() {
        if let Some(next) = skip_comment_or_string(bytes, i) {
            i = next;
            continue;
        }
        match bytes[i] {
            b'{' => depth += 1,
            b'}' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

// ---------------------------------------------------------------------------
// Token-level arithmetic rewriter for proved function bodies
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TokKind {
    Ident,
    Number,
    Op,
    Other,
}

#[derive(Debug, Clone)]
struct Piece {
    kind: TokKind,
    text: String,
    ws_before: String,
}

fn tokenize_body(src: &str) -> Vec<Piece> {
    let bytes = src.as_bytes();
    let mut out = Vec::new();
    let mut i = 0usize;
    let mut ws = String::new();

    while i < bytes.len() {
        if bytes[i].is_ascii_whitespace() {
            let start = i;
            while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                i += 1;
            }
            ws.push_str(&src[start..i]);
            continue;
        }
        if let Some(next) = skip_comment_only(bytes, i) {
            ws.push_str(&src[i..next]);
            i = next;
            continue;
        }
        if let Some(next) = skip_comment_or_string(bytes, i) {
            out.push(Piece {
                kind: TokKind::Other,
                text: src[i..next].to_owned(),
                ws_before: std::mem::take(&mut ws),
            });
            i = next;
            continue;
        }
        let b = bytes[i];
        if is_ident_start(b) {
            let end = scan_ident(bytes, i);
            out.push(Piece {
                kind: TokKind::Ident,
                text: src[i..end].to_owned(),
                ws_before: std::mem::take(&mut ws),
            });
            i = end;
        } else if b.is_ascii_digit() {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            out.push(Piece {
                kind: TokKind::Number,
                text: src[start..i].to_owned(),
                ws_before: std::mem::take(&mut ws),
            });
        } else {
            // Multi-char operators first.
            let two = src.get(i..i + 2);
            let len = match two {
                Some("+=" | "-=" | "*=" | "/=" | "%=" | "==" | "!=" | "<=" | ">=" | "&&"
                    | "||" | "<<" | ">>" | "->" | "=>" | "::" | "..") => 2,
                _ => 1,
            };
            let text = src[i..i + len].to_owned();
            let kind = if matches!(text.as_str(), "+" | "-" | "*" | "+=" | "-=" | "*=") {
                TokKind::Op
            } else {
                TokKind::Other
            };
            out.push(Piece {
                kind,
                text,
                ws_before: std::mem::take(&mut ws),
            });
            i += len;
        }
    }
    if !ws.is_empty() {
        out.push(Piece {
            kind: TokKind::Other,
            text: String::new(),
            ws_before: ws,
        });
    }
    out
}

/// Rewrites binary `+`, `-`, `*` and compound `+=`, `-=`, `*=` inside a proved function body
/// into `.wrapping_add(...)`, `.wrapping_sub(...)`, `.wrapping_mul(...)`, preserving comments
/// and operator precedence (`*` tighter than `+`/`-`).
fn rewrite_body_arithmetic(body: &str) -> (String, usize) {
    let pieces = tokenize_body(body);
    let mut ops = 0usize;
    let rewritten = rewrite_slice(&pieces, &mut ops);
    (rewritten, ops)
}

fn render_pieces(pieces: &[Piece]) -> String {
    let mut s = String::new();
    for p in pieces {
        s.push_str(&p.ws_before);
        s.push_str(&p.text);
    }
    s
}

/// Returns true if the token at `idx` can be the end of an operand expression (so a following
/// `+`, `-`, `*` is binary rather than unary `-` or deref `*`).
fn ends_operand(p: &Piece) -> bool {
    match p.kind {
        TokKind::Number => true,
        TokKind::Ident => !matches!(
            p.text.as_str(),
            "return" | "if" | "else" | "while" | "for" | "in" | "match" | "let" | "mut" | "as"
        ),
        TokKind::Other => {
            p.text.ends_with(')') || p.text.ends_with(']') || p.text.ends_with('}')
        }
        TokKind::Op => false,
    }
}

fn starts_operand(p: &Piece) -> bool {
    match p.kind {
        TokKind::Number => true,
        TokKind::Ident => !matches!(p.text.as_str(), "else" | "as"),
        TokKind::Other => p.text.starts_with('(') || p.text.starts_with('['),
        TokKind::Op => false,
    }
}

/// Scans a single atomic/postfix operand ending at `end` (exclusive), returning its start index.
fn scan_operand_backward(pieces: &[Piece], end: usize) -> Option<usize> {
    if end == 0 {
        return None;
    }
    let last = &pieces[end - 1];
    if !ends_operand(last) {
        return None;
    }
    let mut idx = end - 1;
    loop {
        // Collapsed call/index group `(...)` or `[...]`: include preceding callee/receiver if any.
        if pieces[idx].kind == TokKind::Other
            && (pieces[idx].text.starts_with('(') || pieces[idx].text.starts_with('['))
            && idx > 0
            && (pieces[idx - 1].kind == TokKind::Ident || ends_operand(&pieces[idx - 1]))
        {
            idx -= 1;
            continue;
        }
        // Handle `.field` or `::path` chains.
        if idx >= 2 && matches!(pieces[idx - 1].text.as_str(), "." | "::") {
            idx -= 2;
            continue;
        }
        break;
    }
    Some(idx)
}

/// Scans a single atomic/postfix operand starting at `start`, returning its end index (exclusive).
fn scan_operand_forward(pieces: &[Piece], start: usize) -> Option<usize> {
    if start >= pieces.len() || !starts_operand(&pieces[start]) {
        return None;
    }
    let mut idx = start + 1;
    loop {
        // Continue across postfix `(args)`, `[idx]`, `.method`, `::item`.
        if idx < pieces.len() {
            if pieces[idx].kind == TokKind::Other
                && (pieces[idx].text.starts_with('(') || pieces[idx].text.starts_with('['))
            {
                idx += 1;
                continue;
            }
            if matches!(pieces[idx].text.as_str(), "." | "::") && idx + 1 < pieces.len() {
                idx += 2;
                continue;
            }
        }
        break;
    }
    Some(idx)
}

/// Rewrites a token slice, recursively descending into `(...)`, `[...]`, `{...}` first,
/// then lowering `*`, then `+`/`-`, then compound `+=`/`-=`/`*=`.
fn rewrite_slice(pieces: &[Piece], ops: &mut usize) -> String {
    // 1. Recursively rewrite inside balanced `(...)`, `[...]`, `{...}` groups into collapsed pieces.
    let mut flat: Vec<Piece> = Vec::with_capacity(pieces.len());
    let mut i = 0usize;
    while i < pieces.len() {
        let t = pieces[i].text.as_str();
        if matches!(t, "(" | "[" | "{") {
            let close = match t {
                "(" => ")",
                "[" => "]",
                "{" => "}",
                _ => unreachable!(),
            };
            let start = i;
            let mut depth = 1usize;
            i += 1;
            while i < pieces.len() && depth > 0 {
                if pieces[i].text == t {
                    depth += 1;
                } else if pieces[i].text == close {
                    depth -= 1;
                }
                i += 1;
            }
            if depth == 0 {
                let inner = rewrite_slice(&pieces[start + 1..i - 1], ops);
                let mut combined = String::new();
                combined.push_str(t);
                combined.push_str(&inner);
                combined.push_str(&pieces[i - 1].ws_before);
                combined.push_str(close);
                flat.push(Piece {
                    kind: TokKind::Other,
                    text: combined,
                    ws_before: pieces[start].ws_before.clone(),
                });
                continue;
            } else {
                flat.push(pieces[start].clone());
                i = start + 1;
                continue;
            }
        }
        flat.push(pieces[i].clone());
        i += 1;
    }

    // 2. Rewrite multiplicative `*` left-to-right.
    let flat = fold_binary_ops(flat, &["*"], ops);
    // 3. Rewrite additive `+`, `-` left-to-right.
    let flat = fold_binary_ops(flat, &["+", "-"], ops);
    // 4. Rewrite compound `+=`, `-=`, `*=` statements (up to `;`).
    let flat = fold_compound_ops(flat, ops);

    render_pieces(&flat)
}

fn fold_binary_ops(mut pieces: Vec<Piece>, target_ops: &[&str], ops: &mut usize) -> Vec<Piece> {
    let mut i = 1usize;
    while i + 1 < pieces.len() {
        let op_str = pieces[i].text.as_str();
        if pieces[i].kind == TokKind::Op && target_ops.contains(&op_str) {
            if let (Some(lhs_start), Some(rhs_end)) = (
                scan_operand_backward(&pieces, i),
                scan_operand_forward(&pieces, i + 1),
            ) {
                let method = match op_str {
                    "+" => "wrapping_add",
                    "-" => "wrapping_sub",
                    "*" => "wrapping_mul",
                    _ => unreachable!(),
                };
                let ws_before = pieces[lhs_start].ws_before.clone();
                let mut lhs_pieces = pieces[lhs_start..i].to_vec();
                lhs_pieces[0].ws_before.clear();
                let mut rhs_pieces = pieces[i + 1..rhs_end].to_vec();
                rhs_pieces[0].ws_before.clear();
                let lhs_text = render_pieces(&lhs_pieces);
                let rhs_text = render_pieces(&rhs_pieces);
                let combined = format!("({lhs_text}).{method}({rhs_text})");
                pieces.splice(
                    lhs_start..rhs_end,
                    std::iter::once(Piece {
                        kind: TokKind::Other,
                        text: combined,
                        ws_before,
                    }),
                );
                *ops += 1;
                i = lhs_start + 1;
                continue;
            }
        }
        i += 1;
    }
    pieces
}

fn fold_compound_ops(mut pieces: Vec<Piece>, ops: &mut usize) -> Vec<Piece> {
    let mut i = 1usize;
    while i + 1 < pieces.len() {
        let op_str = pieces[i].text.as_str();
        if pieces[i].kind == TokKind::Op && matches!(op_str, "+=" | "-=" | "*=") {
            if let Some(lhs_start) = scan_operand_backward(&pieces, i) {
                // Scan RHS up to `;` or end of slice.
                let mut rhs_end = i + 1;
                while rhs_end < pieces.len() && pieces[rhs_end].text != ";" {
                    rhs_end += 1;
                }
                if rhs_end > i + 1 {
                    let method = match op_str {
                        "+=" => "wrapping_add",
                        "-=" => "wrapping_sub",
                        "*=" => "wrapping_mul",
                        _ => unreachable!(),
                    };
                    let ws_before = pieces[lhs_start].ws_before.clone();
                    let mut lhs_pieces = pieces[lhs_start..i].to_vec();
                    lhs_pieces[0].ws_before.clear();
                    let mut rhs_pieces = pieces[i + 1..rhs_end].to_vec();
                    rhs_pieces[0].ws_before.clear();
                    let lhs_text = render_pieces(&lhs_pieces);
                    let rhs_text = render_pieces(&rhs_pieces);
                    let combined = format!("{lhs_text} = ({lhs_text}).{method}({rhs_text})");
                    pieces.splice(
                        lhs_start..rhs_end,
                        std::iter::once(Piece {
                            kind: TokKind::Other,
                            text: combined,
                            ws_before,
                        }),
                    );
                    *ops += 1;
                    i = lhs_start + 1;
                    continue;
                }
            }
        }
        i += 1;
    }
    pieces
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::formal::control::contracts;

    fn parse_prog(src: &str) -> Program {
        crate::parser::parse(crate::lexer::lex(src).expect("lex")).expect("parse")
    }

    #[test]
    fn elides_unconditionally_proved_fn_and_private_verified_callee() {
        let src = r#"
#[requires(a <= 1000)]
#[requires(b <= 1000)]
#[ensures(|r| r == a + b)]
fn add_small(a: u64, b: u64) -> u64 {
    a + b
}

#[requires(x <= 500)]
#[ensures(|r| r == x * 2 + 1)]
fn verified_caller(x: u64) -> u64 {
    add_small(x * 2, 1)
}

#[ensures(|r| r == (x as u16) + 1)]
pub fn always_safe(x: u8) -> u16 {
    (x as u16) + 1
}
"#;
        let prog = parse_prog(src);
        let report = contracts::verify("elide_test", &prog, &[]);
        assert!(report.proved.contains("add_small"), "{:?}", report.results);
        assert!(report.proved.contains("verified_caller"), "{:?}", report.results);
        assert!(report.proved.contains("always_safe"), "{:?}", report.results);

        let stripped = contracts::strip_contract_attrs(src).expect("strip");
        let res = elide_proved_checks(&stripped, &prog, &report);

        assert!(res.elided_fns.contains(&"add_small".to_owned()), "{res:?}");
        assert!(res.elided_fns.contains(&"verified_caller".to_owned()), "{res:?}");
        assert!(res.elided_fns.contains(&"always_safe".to_owned()), "{res:?}");
        assert!(res.elided_ops >= 3, "expected >=3 elided ops, got {}", res.elided_ops);
        assert!(res.source.contains("wrapping_add"), "{}", res.source);
        assert!(res.source.contains("wrapping_mul"), "{}", res.source);
        assert!(res.source.contains("#[allow(arithmetic_overflow)]"), "{}", res.source);
    }

    #[test]
    fn refuses_elision_when_contract_is_broken_or_caller_is_unproved() {
        let src = r#"
#[requires(a <= 100)]
#[ensures(|r| r == a + 1)]
fn has_unproved_caller(a: u8) -> u8 {
    a + 1
}

#[requires(a <= 100)]
#[ensures(|r| r == a + 1)]
pub fn public_with_requires(a: u8) -> u8 {
    a + 1
}

#[ensures(|r| r >= x)]
fn broken_overflow(x: u8) -> u8 {
    x + 1
}

fn unverified_main(v: u8) -> u8 {
    has_unproved_caller(v)
}
"#;
        let prog = parse_prog(src);
        let report = contracts::verify("elide_unsound_test", &prog, &[]);
        assert!(report.proved.contains("has_unproved_caller"));
        assert!(report.proved.contains("public_with_requires"));
        assert!(!report.proved.contains("broken_overflow"));

        let stripped = contracts::strip_contract_attrs(src).expect("strip");
        let res = elide_proved_checks(&stripped, &prog, &report);

        // None of the three may be elided:
        // - `has_unproved_caller` is called by `unverified_main` (unproved caller!)
        // - `public_with_requires` is `pub` with `#[requires]` (external callers unverified!)
        // - `broken_overflow` failed contract verification!
        assert!(
            res.elided_fns.is_empty(),
            "must never elide when any caller or contract is unproved: {:?}",
            res.elided_fns
        );
        assert_eq!(res.elided_ops, 0);
        assert_eq!(res.source, stripped);
    }

    #[test]
    fn elided_rust_compiles_cleanly_with_rustc() {
        let src = r#"
#[requires(a <= 1000)]
#[requires(b >= 1 && b <= 1000)]
#[ensures(|r| r == a * 2 + b - 1)]
fn calc(a: u64, b: u64) -> u64 {
    let mut acc = a * 2 + b;
    acc -= 1;
    acc
}

#[ensures(|r| r == (x as u16) + 1)]
pub fn bump(x: u8) -> u16 {
    (x as u16) + 1
}
"#;
        let prog = parse_prog(src);
        let report = contracts::verify("compile_test", &prog, &[]);
        assert!(report.proved.contains("calc"), "{:?}", report.results);
        assert!(report.proved.contains("bump"), "{:?}", report.results);

        let stripped = contracts::strip_contract_attrs(src).expect("strip");
        let res = elide_proved_checks(&stripped, &prog, &report);
        assert!(res.elided_fns.contains(&"calc".to_owned()));
        assert!(res.elided_fns.contains(&"bump".to_owned()));

        let tmp = std::env::temp_dir().join(format!("danger-elide-test-{}.rs", std::process::id()));
        let rlib = tmp.with_extension("rlib");
        std::fs::write(&tmp, &res.source).expect("write temp rs");
        let status = std::process::Command::new("rustc")
            .args(["--edition=2021", "--crate-type=lib", "-O", "-o"])
            .arg(&rlib)
            .arg(&tmp)
            .status()
            .expect("run rustc");
        let _ = std::fs::remove_file(&tmp);
        let _ = std::fs::remove_file(&rlib);
        assert!(status.success(), "elided Rust must compile cleanly:\n{}", res.source);
    }
}
