//! Synthesizes Rattle `#[str_form]` / `#[slice_form]` / `#[sized_form]` type-alias forms for
//! user-defined `?Sized` reference-wrapper structs and enums (such as `serde`'s
//! `Borrowed<'de, T: ?Sized>(&'de T)` and `serde_json`'s `Reference<'b, 'c, T: ?Sized>`).
//!
//! Rattle's `Cow<R, O>` uses this exact pattern (`#[str_form(CowStr)]`, `#[slice_form(CowSlice)]`,
//! `#[sized_form(CowSized)]`) so that constructors, match patterns, and `.map(Enum::Variant)` keep
//! working without any MIR or backend changes while giving `str` and `[T]` instantiations native
//! wide-reference layouts.

use std::collections::HashSet;
use std::path::Path;

use super::tokens::{Kind, Tokens};

struct RefField {
    /// Byte span of `&'lt [mut] T` in the source.
    start: usize,
    end: usize,
    lifetime: String,
    is_mut: bool,
}

struct Wrapper {
    name: String,
    visibility: String,
    /// Declared lifetime parameter strings (including any inline bounds, e.g. `'de` or `'b`).
    lifetimes: Vec<String>,
    /// Type parameter name (`T`).
    type_param: String,
    /// Lifetime bounds on `T` (e.g. `['de]` or `['static]`).
    type_lifetime_bounds: Vec<String>,
    /// Where-clause lifetime predicates that do not mention `T` (e.g. `'a: 'b`).
    other_where: Vec<String>,
    /// Start byte of the item (beginning of `pub`/`struct`/`enum`).
    item_start: usize,
    /// End byte of the item (inclusive end of `;` or `}`).
    item_end: usize,
    /// Start byte of `<` generics.
    generics_start: usize,
    /// End byte of `>` generics (exclusive).
    generics_end: usize,
    /// Optional byte span of `where ...` clause before the body.
    where_span: Option<(usize, usize)>,
    /// Reference fields replacing `&'lt [mut] T` with `__DgP{i}`.
    fields: Vec<RefField>,
}

/// Rewrites eligible `?Sized` reference-wrapper `struct`/`enum` items (and any `impl Deref` for
/// them with `type Target = T`) in `text`.
/// Inline `#[path = "..."] mod name;` declarations that appear inside function bodies
/// (brace depth > 0), such as `getrandom`'s `fill_inner` loading `../utils/lazy_ptr.rs`.
/// Rattle does not yet support out-of-line `#[path]` modules inside a function block.
pub(super) fn inline_local_path_mods(text: &str, folder: &Path) -> Result<String, String> {
    if !text.contains("path") || !text.contains("mod ") {
        return Ok(text.to_string());
    }
    let tokens = Tokens::lex(text)?;
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let mut depth: usize = 0;
    let mut i = 0;
    while i < tokens.len() {
        match tokens.kind(i) {
            Some(Kind::Open(b'{')) => {
                depth += 1;
                i += 1;
                continue;
            }
            Some(Kind::Close(b'}')) => {
                depth = depth.saturating_sub(1);
                i += 1;
                continue;
            }
            _ => {}
        }
        if depth > 0
            && tokens.is_punct(i, b'#')
            && i + 6 < tokens.len()
            && tokens.kind(i + 1) == Some(Kind::Open(b'['))
        {
            let attr_close = tokens.partner[i + 1];
            if attr_close == i + 5
                && tokens.is_ident(i + 2, "path")
                && tokens.is_punct(i + 3, b'=')
                && tokens.kind(i + 4) == Some(Kind::Literal)
                && attr_close + 3 < tokens.len()
                && tokens.is_ident(attr_close + 1, "mod")
                && tokens.kind(attr_close + 2) == Some(Kind::Ident)
                && tokens.is_punct(attr_close + 3, b';')
            {
                let lit = tokens.spelling(i + 4);
                if let Some(rel) = lit.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
                    let target = folder.join(rel);
                    if let Ok(contents) = std::fs::read_to_string(&target) {
                        let name = tokens.spelling(attr_close + 2);
                        edits.push((
                            tokens.list[i].start,
                            tokens.list[attr_close + 3].end,
                            format!("mod {name} {{\n{contents}\n}}"),
                        ));
                        i = attr_close + 4;
                        continue;
                    }
                }
            }
        }
        i += 1;
    }
    if edits.is_empty() {
        return Ok(text.to_string());
    }
    let mut out = String::with_capacity(text.len() + 256);
    let mut cursor = 0;
    for (start, end, replacement) in edits {
        if start < cursor {
            continue;
        }
        out.push_str(&text[cursor..start]);
        out.push_str(&replacement);
        cursor = end;
    }
    out.push_str(&text[cursor..]);
    Ok(out)
}

pub(super) fn rewrite_unsized_ref_wrappers(text: &str) -> Result<String, String> {
    let tokens = Tokens::lex(text)?;
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let mut rewritten_names: HashSet<String> = HashSet::new();

    scan_range(&tokens, 0, tokens.len(), &mut edits, &mut rewritten_names);
    if !rewritten_names.is_empty() {
        scan_deref_impls(&tokens, 0, tokens.len(), &rewritten_names, &mut edits);
        scan_wrapper_helpers(&tokens, 0, tokens.len(), &rewritten_names, &mut edits);
    }
    scan_nonnull_dyn_wrappers(&tokens, 0, tokens.len(), &mut edits);
    scan_tail_dyn_arc_wrappers(&tokens, 0, tokens.len(), text, &mut edits);
    scan_borrow_queries(&tokens, 0, tokens.len(), &mut edits);
    scan_ellipsis_ranges(&tokens, &mut edits);
    scan_nonnull_slice_new_unchecked(&tokens, &mut edits);
    if edits.is_empty() {
        return Ok(text.to_string());
    }
    edits.sort_by_key(|(start, _, _)| *start);
    let mut out = String::with_capacity(text.len() + 256);
    let mut cursor = 0;
    for (start, end, replacement) in edits {
        if start < cursor {
            continue;
        }
        out.push_str(&text[cursor..start]);
        out.push_str(&replacement);
        cursor = end;
    }
    out.push_str(&text[cursor..]);
    Ok(out)
}

/// Rewrite `Arc<Wrapper<T, dyn Trait>>` (where `struct Wrapper<T, S: ?Sized>` is a user-defined
/// two-parameter DST wrapper such as `flume`'s `Hook<T, S: ?Sized>`) into `Arc<dyn __DgTail_Wrapper<T>>`.
///
/// Rattle represents `Arc<Mutex<dyn Trait>>` via `#[tail_ref_form]` when `dyn` is the first type
/// parameter of a library wrapper, but cannot yet represent an arbitrary user struct with a `?Sized`
/// `dyn` tail in a later type parameter. Lowering `Arc<Wrapper<T, dyn Trait>>` to
/// `Arc<dyn __DgTail_Wrapper<T>>` preserves shared ownership of the exact same allocation and
/// dispatches through Rattle's existing `ArcDyn` vtable machinery.
fn scan_tail_dyn_arc_wrappers(
    tokens: &Tokens,
    from: usize,
    to: usize,
    text: &str,
    edits: &mut Vec<(usize, usize, String)>,
) {
    // 1. Find `Arc<Wrapper<Arg, dyn TraitPath>>` occurrences (skipping macro_rules! bodies).
    let mut wrappers: HashSet<String> = HashSet::new();
    let mut i = from;
    while i < to {
        if tokens.is_ident(i, "macro_rules") && tokens.is_punct(i + 1, b'!') {
            let mut at = i + 2;
            if tokens.kind(at) == Some(Kind::Ident) {
                at += 1;
            }
            if matches!(tokens.kind(at), Some(Kind::Open(_))) {
                i = tokens.partner[at] + 1;
                continue;
            }
        }
        if tokens.is_ident(i, "Arc")
            && tokens.is_punct(i + 1, b'<')
            && tokens.kind(i + 2) == Some(Kind::Ident)
            && tokens.is_punct(i + 3, b'<')
        {
            let wrapper_name = tokens.spelling(i + 2);
            if wrapper_name != "Mutex" && wrapper_name != "RwLock" && wrapper_name != "RefCell" {
                if let Some((arg_text, after_inner)) =
                    parse_arc_tail_dyn_args(tokens, i + 4, to, text)
                {
                    if tokens.is_punct(after_inner, b'>') {
                        let start = tokens.list[i].start;
                        let end = tokens.list[after_inner].end;
                        wrappers.insert(wrapper_name.to_string());
                        edits.push((
                            start,
                            end,
                            format!("Arc<dyn __DgTail_{wrapper_name}<{arg_text}>>"),
                        ));
                        i = after_inner + 1;
                        continue;
                    }
                }
            }
        }
        i += 1;
    }
    if wrappers.is_empty() {
        return;
    }

    // 2. For any discovered wrapper defined in this file as `struct Name<T, S: ?Sized>`,
    //    drop `: ?Sized` on the struct and its `impl<T, S: ?Sized + Trait> Name<T, S>` blocks,
    //    and synthesize `pub(crate) trait __DgTail_Name<T>` + blanket impl.
    let mut emitted: HashSet<String> = HashSet::new();
    let mut idx = from;
    while idx < to {
        if tokens.is_ident(idx, "macro_rules") && tokens.is_punct(idx + 1, b'!') {
            let mut at = idx + 2;
            if tokens.kind(at) == Some(Kind::Ident) {
                at += 1;
            }
            if matches!(tokens.kind(at), Some(Kind::Open(_))) {
                idx = tokens.partner[at] + 1;
                continue;
            }
        }
        if tokens.is_ident(idx, "struct")
            && tokens.kind(idx + 1) == Some(Kind::Ident)
            && wrappers.contains(tokens.spelling(idx + 1))
            && tokens.is_punct(idx + 2, b'<')
        {
            if let Some(gt) = find_matching_angle(tokens, idx + 2, to) {
                strip_question_sized(tokens, idx + 3, gt, text, edits);
                idx = gt + 1;
                continue;
            }
        }
        if tokens.is_ident(idx, "impl") && tokens.is_punct(idx + 1, b'<') {
            if let Some(gt) = find_matching_angle(tokens, idx + 1, to) {
                let target_idx = gt + 1;
                if tokens.kind(target_idx) == Some(Kind::Ident)
                    && wrappers.contains(tokens.spelling(target_idx))
                    && tokens.is_punct(target_idx + 1, b'<')
                {
                    if let Some(target_gt) = find_matching_angle(tokens, target_idx + 1, to) {
                        let wrapper_name = tokens.spelling(target_idx).to_string();
                        let mut body_open = target_gt + 1;
                        while body_open < to && tokens.kind(body_open) != Some(Kind::Open(b'{')) {
                            body_open += 1;
                        }
                        if body_open < to && tokens.kind(body_open) == Some(Kind::Open(b'{')) {
                            let body_close = tokens.partner[body_open];
                            let had_q_sized = strip_question_sized(tokens, idx + 2, gt, text, edits);
                            if had_q_sized && !emitted.contains(&wrapper_name) {
                                if let Some((t_param, s_param, trait_bound)) =
                                    parse_tail_impl_generics(tokens, idx + 2, gt, text)
                                {
                                    let methods = collect_tail_dyn_methods(
                                        tokens,
                                        body_open + 1,
                                        body_close,
                                        text,
                                        &wrapper_name,
                                        &s_param,
                                        &trait_bound,
                                    );
                                    if !methods.is_empty() {
                                        emitted.insert(wrapper_name.clone());
                                        let mut generated = format!(
                                            "\npub(crate) trait __DgTail_{wrapper_name}<{t_param}> {{\n"
                                        );
                                        for m in &methods {
                                            generated.push_str(&format!("    {};\n", m.sig));
                                        }
                                        generated.push_str("}\n");
                                        generated.push_str(&format!(
                                            "impl<{t_param}, {s_param}: {trait_bound}> __DgTail_{wrapper_name}<{t_param}> for {wrapper_name}<{t_param}, {s_param}> {{\n"
                                        ));
                                        for m in &methods {
                                            generated.push_str(&format!("    {} {{ {} }}\n", m.sig, m.body));
                                        }
                                        generated.push_str("}\n");
                                        let insert_at = tokens.list[body_close].end;
                                        edits.push((insert_at, insert_at, generated));
                                    }
                                }
                            }
                            idx = body_close + 1;
                            continue;
                        }
                    }
                }
                idx = gt + 1;
                continue;
            }
        }
        idx += 1;
    }
}

struct TailDynMethod {
    sig: String,
    body: String,
}

fn find_matching_angle(tokens: &Tokens, open: usize, to: usize) -> Option<usize> {
    let mut depth = 0usize;
    let mut i = open;
    while i < to {
        if tokens.is_punct(i, b'<') {
            depth += 1;
        } else if tokens.is_punct(i, b'>') {
            depth -= 1;
            if depth == 0 {
                return Some(i);
            }
        }
        i += 1;
    }
    None
}

fn parse_arc_tail_dyn_args(
    tokens: &Tokens,
    start: usize,
    to: usize,
    text: &str,
) -> Option<(String, usize)> {
    let mut depth = 0usize;
    let mut comma: Option<usize> = None;
    let mut i = start;
    while i < to {
        if tokens.is_punct(i, b'<') {
            depth += 1;
        } else if tokens.is_punct(i, b'>') {
            if depth == 0 {
                let comma_pos = comma?;
                if !tokens.is_ident(comma_pos + 1, "dyn") {
                    return None;
                }
                // Only match plain `dyn path::Trait` (no `+` or extra bounds).
                let mut t = comma_pos + 2;
                let mut saw_ident = false;
                while t < i {
                    if tokens.kind(t) == Some(Kind::Ident) {
                        saw_ident = true;
                        t += 1;
                    } else if tokens.is_path_separator(t) {
                        t += 2;
                    } else {
                        return None;
                    }
                }
                if !saw_ident {
                    return None;
                }
                let arg_text = text[tokens.list[start].start..tokens.list[comma_pos].start]
                    .trim()
                    .to_string();
                if arg_text.is_empty() {
                    return None;
                }
                return Some((arg_text, i + 1));
            }
            depth -= 1;
        } else if tokens.is_punct(i, b',') && depth == 0 {
            if comma.is_some() {
                return None;
            }
            comma = Some(i);
        }
        i += 1;
    }
    None
}

/// Remove `?Sized` (and its adjacent `+` or `:`) inside a generics list; returns whether one was found.
fn strip_question_sized(
    tokens: &Tokens,
    from: usize,
    to: usize,
    _text: &str,
    edits: &mut Vec<(usize, usize, String)>,
) -> bool {
    let mut found = false;
    let mut i = from;
    while i + 1 < to {
        if tokens.is_punct(i, b'?') && tokens.is_ident(i + 1, "Sized") {
            found = true;
            let (mut start, mut end) = (tokens.list[i].start, tokens.list[i + 1].end);
            if i + 2 < to && tokens.is_punct(i + 2, b'+') {
                end = tokens.list[i + 2].end;
            } else if i > from && tokens.is_punct(i - 1, b'+') {
                start = tokens.list[i - 1].start;
            } else if i > from && tokens.is_punct(i - 1, b':') {
                start = tokens.list[i - 1].start;
            }
            edits.push((start, end, String::new()));
            i += 2;
            continue;
        }
        i += 1;
    }
    found
}

/// Parse `<T, S: ?Sized + Trait>` into `(T, S, Trait)`.
fn parse_tail_impl_generics(
    tokens: &Tokens,
    from: usize,
    to: usize,
    text: &str,
) -> Option<(String, String, String)> {
    let mut comma = None;
    let mut depth = 0usize;
    let mut i = from;
    while i < to {
        if tokens.is_punct(i, b'<') {
            depth += 1;
        } else if tokens.is_punct(i, b'>') {
            depth = depth.saturating_sub(1);
        } else if tokens.is_punct(i, b',') && depth == 0 {
            if comma.is_some() {
                return None;
            }
            comma = Some(i);
        }
        i += 1;
    }
    let comma = comma?;
    let t_param = text[tokens.list[from].start..tokens.list[comma].start]
        .trim()
        .to_string();
    let s_start = comma + 1;
    if tokens.kind(s_start) != Some(Kind::Ident) {
        return None;
    }
    let s_param = tokens.spelling(s_start).to_string();
    if !tokens.is_punct(s_start + 1, b':') {
        return None;
    }
    let mut bounds: Vec<String> = Vec::new();
    let mut b = s_start + 2;
    let mut seg_start = b;
    while b <= to {
        if b == to || tokens.is_punct(b, b'+') {
            if b > seg_start {
                let seg = text[tokens.list[seg_start].start..tokens.list[b - 1].end].trim();
                if seg != "?Sized" && !seg.is_empty() {
                    bounds.push(seg.to_string());
                }
            }
            seg_start = b + 1;
        }
        b += 1;
    }
    if bounds.is_empty() {
        return None;
    }
    Some((t_param, s_param, bounds.join(" + ")))
}

fn collect_tail_dyn_methods(
    tokens: &Tokens,
    from: usize,
    to: usize,
    text: &str,
    wrapper_name: &str,
    s_param: &str,
    trait_bound: &str,
) -> Vec<TailDynMethod> {
    let mut methods = Vec::new();
    let mut i = from;
    while i < to {
        if matches!(tokens.kind(i), Some(Kind::Open(_))) {
            i = tokens.partner[i] + 1;
            continue;
        }
        if !tokens.is_ident(i, "fn") || tokens.kind(i + 1) != Some(Kind::Ident) {
            i += 1;
            continue;
        }
        let name = tokens.spelling(i + 1);
        let lparen = i + 2;
        if tokens.kind(lparen) != Some(Kind::Open(b'(')) {
            i += 1;
            continue;
        }
        let rparen = tokens.partner[lparen];
        let mut body_open = rparen + 1;
        let mut has_sized_where = false;
        let mut ret_span: Option<(usize, usize)> = None;
        let mut ret_start: Option<usize> = None;
        while body_open < to && tokens.kind(body_open) != Some(Kind::Open(b'{')) {
            if tokens.is_punct(body_open, b'-') && tokens.is_punct(body_open + 1, b'>') {
                ret_start = Some(body_open + 2);
                body_open += 2;
                continue;
            }
            if tokens.is_ident(body_open, "where") {
                if let Some(rs) = ret_start.take() {
                    ret_span = Some((rs, body_open));
                }
                let mut w = body_open + 1;
                while w < to && tokens.kind(w) != Some(Kind::Open(b'{')) {
                    if tokens.is_ident(w, "Sized") {
                        has_sized_where = true;
                    }
                    w += 1;
                }
                body_open = w;
                break;
            }
            body_open += 1;
        }
        if let Some(rs) = ret_start.take() {
            ret_span = Some((rs, body_open));
        }
        let next = if body_open < to && tokens.kind(body_open) == Some(Kind::Open(b'{')) {
            tokens.partner[body_open] + 1
        } else {
            body_open + 1
        };
        if has_sized_where {
            i = next;
            continue;
        }
        // Only expose methods taking `&self`.
        let params_text = text[tokens.list[lparen + 1].start..tokens.list[rparen].start].trim();
        if !params_text.starts_with("&self") {
            i = next;
            continue;
        }
        // Collect parameter names after `&self`.
        let mut arg_names = Vec::new();
        let rest_params = params_text.strip_prefix("&self").unwrap_or("").trim();
        let rest_params = rest_params.strip_prefix(',').unwrap_or(rest_params).trim();
        if !rest_params.is_empty() {
            for part in rest_params.split(',') {
                if let Some((pname, _)) = part.split_once(':') {
                    let pname = pname.trim();
                    if !pname.is_empty() {
                        arg_names.push(pname.to_string());
                    }
                }
            }
        }
        let ret_text = ret_span
            .filter(|(s, e)| s < e)
            .map(|(s, e)| text[tokens.list[s].start..tokens.list[e - 1].end].trim().to_string());
        let call_args = if arg_names.is_empty() {
            "self".to_string()
        } else {
            format!("self, {}", arg_names.join(", "))
        };
        let call = format!("{wrapper_name}::{name}({call_args})");
        let sig_params = text[tokens.list[lparen].start..tokens.list[rparen].end].to_string();
        let s_ref = format!("&{s_param}");
        let dyn_ref = format!("&dyn {trait_bound}");
        let (sig, body) = match ret_text {
            None => (format!("fn {name}{sig_params}"), call),
            Some(rt) => {
                // Skip private methods returning lock guards referencing internal types.
                let is_tuple_with_s =
                    rt.starts_with('(') && rt.ends_with(')') && rt.contains(&s_ref);
                if rt == s_ref {
                    (
                        format!("fn {name}{sig_params} -> {dyn_ref}"),
                        call,
                    )
                } else if is_tuple_with_s {
                    let new_rt = rt.replace(&s_ref, &dyn_ref);
                    let inner = &rt[1..rt.len() - 1];
                    let elems: Vec<&str> = inner.split(',').collect();
                    let names: Vec<String> = (0..elems.len())
                        .map(|k| format!("__dg_{k}"))
                        .collect();
                    let pat = names.join(", ");
                    (
                        format!("fn {name}{sig_params} -> {new_rt}"),
                        format!("let ({pat}) = {call}; ({pat})"),
                    )
                } else {
                    (format!("fn {name}{sig_params} -> {rt}"), call)
                }
            }
        };
        // Skip private `fn lock(&self)`-style helpers.
        let is_pub = i > from && tokens.is_ident(i - 1, "pub");
        if is_pub {
            methods.push(TailDynMethod { sig, body });
        }
        i = next;
    }
    methods
}

/// Rewrite `NonNull::new_unchecked(core::ptr::slice_from_raw_parts_mut(...))`
/// to `core::ptr::NonNullSlice::new_unchecked(...)` because Rattle represents
/// `NonNull<[T]>` as `NonNullSlice<T>`.
fn scan_nonnull_slice_new_unchecked(tokens: &Tokens, edits: &mut Vec<(usize, usize, String)>) {
    let mut i = 0;
    while i + 5 < tokens.len() {
        if tokens.is_ident(i, "NonNull")
            && tokens.is_punct(i + 1, b':')
            && tokens.is_punct(i + 2, b':')
            && tokens.is_ident(i + 3, "new_unchecked")
            && tokens.kind(i + 4) == Some(Kind::Open(b'('))
        {
            let inner = i + 5;
            let close = tokens.partner[i + 4];
            let slice_call = tokens.text[tokens.list[inner].start..tokens.list[close].start].trim_start();
            if slice_call.starts_with("core::ptr::slice_from_raw_parts_mut")
                || slice_call.starts_with("std::ptr::slice_from_raw_parts_mut")
                || slice_call.starts_with("ptr::slice_from_raw_parts_mut")
                || slice_call.starts_with("slice_from_raw_parts_mut")
            {
                edits.push((
                    tokens.list[i].start,
                    tokens.list[i].end,
                    "core::ptr::NonNullSlice".to_string(),
                ));
                i = close + 1;
                continue;
            }
        }
        i += 1;
    }
}

/// Normalize Rust 2015 inclusive range pattern syntax (`1...2`, `'a'...'z'`)
/// to `..=` so crates like `interval-heap 0.0.5` parse under Rattle.
fn scan_ellipsis_ranges(tokens: &Tokens, edits: &mut Vec<(usize, usize, String)>) {
    if tokens.len() < 5 {
        return;
    }
    let mut i = 1;
    while i + 3 < tokens.len() {
        if tokens.kind(i - 1) == Some(Kind::Literal)
            && tokens.is_punct(i, b'.')
            && tokens.is_punct(i + 1, b'.')
            && tokens.is_punct(i + 2, b'.')
            && tokens.kind(i + 3) == Some(Kind::Literal)
            && tokens.list[i + 1].start == tokens.list[i].end
            && tokens.list[i + 2].start == tokens.list[i + 1].end
        {
            edits.push((tokens.list[i].start, tokens.list[i + 2].end, "..=".to_string()));
            i += 4;
            continue;
        }
        i += 1;
    }
}

fn scan_range(
    tokens: &Tokens,
    from: usize,
    to: usize,
    edits: &mut Vec<(usize, usize, String)>,
    rewritten: &mut HashSet<String>,
) {
    let mut index = from;
    while index < to {
        // Skip macro_rules! definitions completely.
        if tokens.is_ident(index, "macro_rules") && tokens.is_punct(index + 1, b'!') {
            let mut at = index + 2;
            if tokens.kind(at) == Some(Kind::Ident) {
                at += 1;
            }
            if matches!(tokens.kind(at), Some(Kind::Open(_))) {
                index = tokens.partner[at] + 1;
                continue;
            }
        }
        // Skip inner/outer attributes, while recognizing `#[repr(transparent)]` before a struct.
        if tokens.is_punct(index, b'#') {
            if tokens.is_punct(index + 1, b'!') && tokens.kind(index + 2) == Some(Kind::Open(b'[')) {
                index = tokens.partner[index + 2] + 1;
                continue;
            }
            if let Some((start_byte, end_byte, replacement, next)) =
                try_rewrite_transparent_str_dst(tokens, index, to)
            {
                edits.push((start_byte, end_byte, replacement));
                index = next;
                continue;
            }
            if tokens.kind(index + 1) == Some(Kind::Open(b'[')) {
                index = tokens.partner[index + 1] + 1;
                continue;
            }
        }
        // Recurse into inline `mod foo { ... }` blocks, skip fn/impl/trait bodies.
        if tokens.is_ident(index, "mod")
            && tokens.kind(index + 1) == Some(Kind::Ident)
            && tokens.kind(index + 2) == Some(Kind::Open(b'{'))
        {
            let close = tokens.partner[index + 2];
            scan_range(tokens, index + 3, close, edits, rewritten);
            index = close + 1;
            continue;
        }
        if matches!(tokens.kind(index), Some(Kind::Open(_))) {
            index = tokens.partner[index] + 1;
            continue;
        }
        if let Some((wrapper, next)) = parse_wrapper(tokens, index, to) {
            rewritten.insert(wrapper.name.clone());
            edits.push((wrapper.item_start, wrapper.item_end, render_wrapper(tokens.text, &wrapper)));
            index = next;
            continue;
        }
        index += 1;
    }
}

fn parse_visibility(tokens: &Tokens, index: usize) -> (String, usize) {
    if !tokens.is_ident(index, "pub") {
        return (String::new(), index);
    }
    if tokens.kind(index + 1) == Some(Kind::Open(b'(')) {
        let close = tokens.partner[index + 1];
        return (format!("{} ", tokens.slice(index, close)), close + 1);
    }
    ("pub ".to_string(), index + 1)
}

fn parse_wrapper(tokens: &Tokens, start: usize, limit: usize) -> Option<(Wrapper, usize)> {
    let (visibility, kw) = parse_visibility(tokens, start);
    let is_enum = if tokens.is_ident(kw, "struct") {
        false
    } else if tokens.is_ident(kw, "enum") {
        true
    } else {
        return None;
    };
    if tokens.kind(kw + 1) != Some(Kind::Ident) {
        return None;
    }
    let name = tokens.spelling(kw + 1).to_string();
    let gen_open = kw + 2;
    if gen_open >= limit || !tokens.is_punct(gen_open, b'<') {
        return None;
    }
    let gen_close = find_angle_close(tokens, gen_open, limit)?;

    // Parse generic parameters: lifetimes + exactly one type parameter.
    let mut parsed = parse_generics(tokens, gen_open + 1, gen_close)?;
    if parsed.lifetimes.is_empty() {
        return None;
    }

    // Locate body and optional where clause.
    let mut at = gen_close + 1;
    let mut where_span = None;
    let mut other_where = Vec::new();
    let body_open;
    let body_close;
    let item_end_tok;

    if !is_enum && tokens.kind(at) == Some(Kind::Open(b'(')) {
        // Tuple struct: `struct Name<'a, T>(...) where ...;`
        body_open = at;
        body_close = tokens.partner[at];
        at = body_close + 1;
        if tokens.is_ident(at, "where") {
            let semi = find_semicolon(tokens, at + 1, limit)?;
            where_span = Some((tokens.list[at].start, tokens.list[semi].start));
            parse_where_clause(
                tokens,
                at + 1,
                semi,
                &parsed.type_param,
                &mut parsed.type_lt_bounds,
                &mut parsed.has_maybe_sized,
                &mut other_where,
            )?;
            item_end_tok = semi;
        } else if tokens.is_punct(at, b';') {
            item_end_tok = at;
        } else {
            return None;
        }
    } else {
        // Braced struct or enum: `(where ...)? { ... }`
        if tokens.is_ident(at, "where") {
            let brace = find_brace_open(tokens, at + 1, limit)?;
            where_span = Some((tokens.list[at].start, tokens.list[brace].start));
            parse_where_clause(
                tokens,
                at + 1,
                brace,
                &parsed.type_param,
                &mut parsed.type_lt_bounds,
                &mut parsed.has_maybe_sized,
                &mut other_where,
            )?;
            at = brace;
        }
        if tokens.kind(at) != Some(Kind::Open(b'{')) {
            return None;
        }
        body_open = at;
        body_close = tokens.partner[at];
        item_end_tok = body_close;
    }

    if !parsed.has_maybe_sized {
        return None;
    }

    // Inspect all fields in the body: every occurrence of `T` or declared lifetimes must be a
    // direct `&'lt [mut] T` field type.
    let mut fields = Vec::new();
    let mut ok = true;
    collect_ref_fields(
        tokens,
        body_open + 1,
        body_close,
        is_enum,
        &parsed.type_param,
        &parsed.lifetime_names,
        &mut fields,
        &mut ok,
    );
    if !ok || fields.is_empty() {
        return None;
    }

    // Make sure no declared lifetime or `T` appears anywhere else in the body outside `fields`.
    for idx in (body_open + 1)..body_close {
        let tok_start = tokens.list[idx].start;
        let tok_end = tokens.list[idx].end;
        if fields.iter().any(|f| tok_start >= f.start && tok_end <= f.end) {
            continue;
        }
        if tokens.kind(idx) == Some(Kind::Ident) && tokens.spelling(idx) == parsed.type_param {
            return None;
        }
        if tokens.kind(idx) == Some(Kind::Lifetime)
            && parsed.lifetime_names.iter().any(|lt| lt == tokens.spelling(idx))
        {
            return None;
        }
    }

    Some((
        Wrapper {
            name,
            visibility,
            lifetimes: parsed.lifetimes,
            type_param: parsed.type_param,
            type_lifetime_bounds: parsed.type_lt_bounds,
            other_where,
            item_start: tokens.list[start].start,
            item_end: tokens.list[item_end_tok].end,
            generics_start: tokens.list[gen_open].start,
            generics_end: tokens.list[gen_close].end,
            where_span,
            fields,
        },
        item_end_tok + 1,
    ))
}

struct ParsedGenerics {
    lifetimes: Vec<String>,
    lifetime_names: Vec<String>,
    type_param: String,
    type_lt_bounds: Vec<String>,
    has_maybe_sized: bool,
}

fn parse_generics(tokens: &Tokens, from: usize, to: usize) -> Option<ParsedGenerics> {
    let mut lifetimes = Vec::new();
    let mut lifetime_names = Vec::new();
    let mut type_param: Option<String> = None;
    let mut type_lt_bounds = Vec::new();
    let mut has_maybe_sized = false;

    for (seg_start, seg_end) in split_top_level(tokens, from, to, b',') {
        if seg_start >= seg_end {
            continue;
        }
        if tokens.kind(seg_start) == Some(Kind::Lifetime) {
            lifetime_names.push(tokens.spelling(seg_start).to_string());
            lifetimes.push(tokens.slice(seg_start, seg_end - 1).trim().to_string());
        } else if tokens.kind(seg_start) == Some(Kind::Ident) && !tokens.is_ident(seg_start, "const") {
            if type_param.is_some() {
                return None;
            }
            type_param = Some(tokens.spelling(seg_start).to_string());
            if seg_start + 1 < seg_end {
                if !tokens.is_punct(seg_start + 1, b':') {
                    return None;
                }
                parse_bounds(
                    tokens,
                    seg_start + 2,
                    seg_end,
                    &mut type_lt_bounds,
                    &mut has_maybe_sized,
                )?;
            }
        } else {
            return None;
        }
    }
    Some(ParsedGenerics {
        lifetimes,
        lifetime_names,
        type_param: type_param?,
        type_lt_bounds,
        has_maybe_sized,
    })
}

fn parse_where_clause(
    tokens: &Tokens,
    from: usize,
    to: usize,
    type_param: &str,
    type_lt_bounds: &mut Vec<String>,
    has_maybe_sized: &mut bool,
    other_where: &mut Vec<String>,
) -> Option<()> {
    for (seg_start, seg_end) in split_top_level(tokens, from, to, b',') {
        if seg_start >= seg_end {
            continue;
        }
        if tokens.kind(seg_start) == Some(Kind::Ident)
            && tokens.spelling(seg_start) == type_param
            && tokens.is_punct(seg_start + 1, b':')
        {
            parse_bounds(tokens, seg_start + 2, seg_end, type_lt_bounds, has_maybe_sized)?;
        } else if tokens.kind(seg_start) == Some(Kind::Lifetime) {
            // Lifetime outlives predicate like `'de: 'a`.
            other_where.push(tokens.slice(seg_start, seg_end - 1).trim().to_string());
        } else {
            return None;
        }
    }
    Some(())
}

fn parse_bounds(
    tokens: &Tokens,
    from: usize,
    to: usize,
    lt_bounds: &mut Vec<String>,
    has_maybe_sized: &mut bool,
) -> Option<()> {
    for (b_start, b_end) in split_top_level(tokens, from, to, b'+') {
        if b_start >= b_end {
            continue;
        }
        if tokens.is_punct(b_start, b'?') && is_sized_path(tokens, b_start + 1, b_end) {
            *has_maybe_sized = true;
        } else if b_end == b_start + 1 && tokens.kind(b_start) == Some(Kind::Lifetime) {
            let lt = tokens.spelling(b_start).to_string();
            if !lt_bounds.contains(&lt) {
                lt_bounds.push(lt);
            }
        } else {
            // Any other trait bound on T disqualifies automatic str/slice specialization.
            return None;
        }
    }
    Some(())
}

fn is_sized_path(tokens: &Tokens, from: usize, to: usize) -> bool {
    let Some((segments, after)) = tokens.path(from) else {
        return false;
    };
    after == to
        && matches!(
            segments.as_slice(),
            ["Sized"] | ["core", "marker", "Sized"] | ["std", "marker", "Sized"]
        )
}

#[allow(clippy::too_many_arguments)]
fn collect_ref_fields(
    tokens: &Tokens,
    from: usize,
    to: usize,
    is_enum: bool,
    type_param: &str,
    lifetimes: &[String],
    out: &mut Vec<RefField>,
    ok: &mut bool,
) {
    if is_enum {
        for (v_start, v_end) in split_top_level(tokens, from, to, b',') {
            let mut at = skip_attrs(tokens, v_start, v_end);
            if at >= v_end {
                continue;
            }
            if tokens.kind(at) != Some(Kind::Ident) {
                *ok = false;
                return;
            }
            at += 1;
            if at < v_end && matches!(tokens.kind(at), Some(Kind::Open(b'(' | b'{'))) {
                let close = tokens.partner[at];
                let braced = tokens.kind(at) == Some(Kind::Open(b'{'));
                collect_field_list(tokens, at + 1, close, braced, type_param, lifetimes, out, ok);
            }
        }
    } else {
        let braced = tokens.kind(from.saturating_sub(1)) == Some(Kind::Open(b'{'));
        collect_field_list(tokens, from, to, braced, type_param, lifetimes, out, ok);
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_field_list(
    tokens: &Tokens,
    from: usize,
    to: usize,
    braced: bool,
    type_param: &str,
    lifetimes: &[String],
    out: &mut Vec<RefField>,
    ok: &mut bool,
) {
    for (f_start, f_end) in split_top_level(tokens, from, to, b',') {
        let mut at = skip_attrs(tokens, f_start, f_end);
        if at >= f_end {
            continue;
        }
        let (_, after_vis) = parse_visibility(tokens, at);
        at = after_vis;
        if braced {
            if tokens.kind(at) != Some(Kind::Ident) || !tokens.is_punct(at + 1, b':') {
                *ok = false;
                return;
            }
            at += 2;
        }
        if let Some(field) = parse_ref_to_t(tokens, at, f_end, type_param, lifetimes) {
            out.push(field);
        }
    }
}

fn parse_ref_to_t(
    tokens: &Tokens,
    from: usize,
    to: usize,
    type_param: &str,
    lifetimes: &[String],
) -> Option<RefField> {
    if !tokens.is_punct(from, b'&') {
        return None;
    }
    let mut at = from + 1;
    if tokens.kind(at) != Some(Kind::Lifetime) {
        return None;
    }
    let lifetime = tokens.spelling(at).to_string();
    if !lifetimes.contains(&lifetime) {
        return None;
    }
    at += 1;
    let is_mut = if tokens.is_ident(at, "mut") {
        at += 1;
        true
    } else {
        false
    };
    if at + 1 == to && tokens.kind(at) == Some(Kind::Ident) && tokens.spelling(at) == type_param {
        Some(RefField {
            start: tokens.list[from].start,
            end: tokens.list[at].end,
            lifetime,
            is_mut,
        })
    } else {
        None
    }
}

fn render_wrapper(text: &str, wrapper: &Wrapper) -> String {
    let str_alias = format!("__DgStr_{}", wrapper.name);
    let slice_alias = format!("__DgSlice_{}", wrapper.name);
    let sized_alias = format!("__DgSized_{}", wrapper.name);

    let type_params: Vec<String> = (0..wrapper.fields.len()).map(|i| format!("__DgP{i}")).collect();

    // Rewrite the item itself: replace `<...>` with `<__DgP0, ...>`, drop `where ...`,
    // and replace each `&'lt [mut] T` field with `__DgP{i}`.
    let mut inner_edits: Vec<(usize, usize, String)> = Vec::new();
    inner_edits.push((
        wrapper.generics_start,
        wrapper.generics_end,
        format!("<{}>", type_params.join(", ")),
    ));
    if let Some((w_start, w_end)) = wrapper.where_span {
        inner_edits.push((w_start, w_end, String::new()));
    }
    for (i, field) in wrapper.fields.iter().enumerate() {
        inner_edits.push((field.start, field.end, type_params[i].clone()));
    }
    inner_edits.sort_by_key(|(s, _, _)| *s);

    let mut rewritten_item = String::new();
    let mut cursor = wrapper.item_start;
    for (s, e, rep) in inner_edits {
        rewritten_item.push_str(&text[cursor..s]);
        rewritten_item.push_str(&rep);
        cursor = e;
    }
    rewritten_item.push_str(&text[cursor..wrapper.item_end]);

    let lt_list = wrapper.lifetimes.join(", ");
    let elem_bounds = if wrapper.type_lifetime_bounds.is_empty() {
        String::new()
    } else {
        format!(": {}", wrapper.type_lifetime_bounds.join(" + "))
    };
    let where_tail = if wrapper.other_where.is_empty() {
        String::new()
    } else {
        format!(" where {}", wrapper.other_where.join(", "))
    };

    let str_args: Vec<String> = wrapper
        .fields
        .iter()
        .map(|f| if f.is_mut { format!("&{} mut str", f.lifetime) } else { format!("&{} str", f.lifetime) })
        .collect();
    let slice_args: Vec<String> = wrapper
        .fields
        .iter()
        .map(|f| if f.is_mut { format!("&{} mut [__DgE]", f.lifetime) } else { format!("&{} [__DgE]", f.lifetime) })
        .collect();
    let sized_args: Vec<String> = wrapper
        .fields
        .iter()
        .map(|f| {
            if f.is_mut {
                format!("&{} mut {}", f.lifetime, wrapper.type_param)
            } else {
                format!("&{} {}", f.lifetime, wrapper.type_param)
            }
        })
        .collect();

    let vis = &wrapper.visibility;
    let name = &wrapper.name;
    let t = &wrapper.type_param;
    format!(
        "#[str_form({str_alias})]\n#[slice_form({slice_alias})]\n#[sized_form({sized_alias})]\n{rewritten_item}\n\
         #[allow(non_camel_case_types)]\n{vis}type {str_alias}<{lt_list}>{where_tail} = {name}<{}>;\n\
         #[allow(non_camel_case_types)]\n{vis}type {slice_alias}<{lt_list}, __DgE{elem_bounds}>{where_tail} = {name}<{}>;\n\
         #[allow(non_camel_case_types)]\n{vis}type {sized_alias}<{lt_list}, {t}{elem_bounds}>{where_tail} = {name}<{}>;",
        str_args.join(", "),
        slice_args.join(", "),
        sized_args.join(", "),
    )
}

/// Finds `impl<..., T> Deref for Wrapper<..., T> where ... { type Target = T; ... }` and appends
/// `str` and `[__DgE]` specializations so `DerefStr` / `DerefSlice` work for unsized forms too.
fn scan_deref_impls(
    tokens: &Tokens,
    from: usize,
    to: usize,
    wrappers: &HashSet<String>,
    edits: &mut Vec<(usize, usize, String)>,
) {
    let mut index = from;
    while index < to {
        if tokens.is_ident(index, "macro_rules") && tokens.is_punct(index + 1, b'!') {
            let mut at = index + 2;
            if tokens.kind(at) == Some(Kind::Ident) {
                at += 1;
            }
            if matches!(tokens.kind(at), Some(Kind::Open(_))) {
                index = tokens.partner[at] + 1;
                continue;
            }
        }
        if tokens.is_ident(index, "mod")
            && tokens.kind(index + 1) == Some(Kind::Ident)
            && tokens.kind(index + 2) == Some(Kind::Open(b'{'))
        {
            let close = tokens.partner[index + 2];
            scan_deref_impls(tokens, index + 3, close, wrappers, edits);
            index = close + 1;
            continue;
        }
        if matches!(tokens.kind(index), Some(Kind::Open(_))) {
            index = tokens.partner[index] + 1;
            continue;
        }
        if tokens.is_ident(index, "impl") {
            if let Some((insert_at, extra, next)) = try_specialize_deref_impl(tokens, index, to, wrappers) {
                edits.push((insert_at, insert_at, extra));
                index = next;
                continue;
            }
        }
        index += 1;
    }
}

fn try_specialize_deref_impl(
    tokens: &Tokens,
    impl_kw: usize,
    limit: usize,
    wrappers: &HashSet<String>,
) -> Option<(usize, String, usize)> {
    let gen_open = impl_kw + 1;
    if !tokens.is_punct(gen_open, b'<') {
        return None;
    }
    let gen_close = find_angle_close(tokens, gen_open, limit)?;
    let parsed = parse_generics(tokens, gen_open + 1, gen_close)?;
    if parsed.lifetimes.is_empty() {
        return None;
    }
    let (lifetimes, type_param, mut type_lt_bounds, mut has_maybe_sized) = (
        parsed.lifetimes,
        parsed.type_param,
        parsed.type_lt_bounds,
        parsed.has_maybe_sized,
    );
    let (trait_segs, after_trait) = tokens.path(gen_close + 1)?;
    if trait_segs.last().copied() != Some("Deref") {
        return None;
    }
    let trait_text = tokens.slice(gen_close + 1, after_trait - 1).to_string();
    if !tokens.is_ident(after_trait, "for") {
        return None;
    }
    let self_start = after_trait + 1;
    if tokens.kind(self_start) != Some(Kind::Ident) {
        return None;
    }
    let wrapper_name = tokens.spelling(self_start).to_string();
    if !wrappers.contains(&wrapper_name) || !tokens.is_punct(self_start + 1, b'<') {
        return None;
    }
    let self_close = find_angle_close(tokens, self_start + 1, limit)?;
    // Verify the last generic arg on `Wrapper<..., T>` is `type_param`.
    let self_args = split_top_level(tokens, self_start + 2, self_close, b',');
    let &(last_s, last_e) = self_args.last()?;
    if last_e != last_s + 1 || tokens.kind(last_s) != Some(Kind::Ident) || tokens.spelling(last_s) != type_param {
        return None;
    }
    let self_prefix = if self_args.len() > 1 {
        let prev_end = self_args[self_args.len() - 2].1;
        format!("{}, ", tokens.slice(self_start + 2, prev_end - 1))
    } else {
        String::new()
    };

    let mut at = self_close + 1;
    let mut other_where = Vec::new();
    if tokens.is_ident(at, "where") {
        let brace = find_brace_open(tokens, at + 1, limit)?;
        parse_where_clause(
            tokens,
            at + 1,
            brace,
            &type_param,
            &mut type_lt_bounds,
            &mut has_maybe_sized,
            &mut other_where,
        )?;
        at = brace;
    }
    if !has_maybe_sized || tokens.kind(at) != Some(Kind::Open(b'{')) {
        return None;
    }
    let body_close = tokens.partner[at];

    // Find `type Target = T;` inside the impl body.
    let mut target_tok = None;
    let mut scan = at + 1;
    while scan < body_close {
        if tokens.is_ident(scan, "type")
            && tokens.is_ident(scan + 1, "Target")
            && tokens.is_punct(scan + 2, b'=')
            && tokens.kind(scan + 3) == Some(Kind::Ident)
            && tokens.spelling(scan + 3) == type_param
            && tokens.is_punct(scan + 4, b';')
        {
            target_tok = Some(scan + 3);
            break;
        }
        if matches!(tokens.kind(scan), Some(Kind::Open(_))) {
            scan = tokens.partner[scan] + 1;
        } else {
            scan += 1;
        }
    }
    let target_tok = target_tok?;

    let body_start = tokens.list[at].start;
    let body_end = tokens.list[body_close].end;
    let t_start = tokens.list[target_tok].start - body_start;
    let t_end = tokens.list[target_tok].end - body_start;
    let body_text = &tokens.text[body_start..body_end];
    let str_body = format!("{}str{}", &body_text[..t_start], &body_text[t_end..]);
    let slice_body = format!("{}[__DgE]{}", &body_text[..t_start], &body_text[t_end..]);

    let lt_list = lifetimes.join(", ");
    let elem_bounds = if type_lt_bounds.is_empty() {
        String::new()
    } else {
        format!(": {}", type_lt_bounds.join(" + "))
    };
    let where_tail = if other_where.is_empty() {
        String::new()
    } else {
        format!(" where {}", other_where.join(", "))
    };

    let extra = format!(
        "\nimpl<{lt_list}> {trait_text} for {wrapper_name}<{self_prefix}str>{where_tail} {str_body}\n\
         impl<{lt_list}, __DgE{elem_bounds}> {trait_text} for {wrapper_name}<{self_prefix}[__DgE]>{where_tail} {slice_body}"
    );
    Some((body_end, extra, body_close + 1))
}

/// Recognizes a non-generic `#[repr(transparent)] struct Name { [vis] field: str }` or
/// `#[repr(transparent)] struct Name([vis] str);` (such as `serde_json::value::RawValue`) and
/// lowers it to Rattle's `#[ref_form]` + `#[form_in(Box, ...)]` unsized-name pattern.
fn try_rewrite_transparent_str_dst(
    tokens: &Tokens,
    first_attr: usize,
    limit: usize,
) -> Option<(usize, usize, String, usize)> {
    let mut at = first_attr;
    let mut is_transparent = false;
    let mut repr_span: Option<(usize, usize)> = None;
    while at < limit {
        if tokens.kind(at) == Some(Kind::OuterDoc) {
            at += 1;
        } else if tokens.is_punct(at, b'#') && tokens.kind(at + 1) == Some(Kind::Open(b'[')) {
            let close = tokens.partner[at + 1];
            if tokens.is_ident(at + 2, "repr")
                && tokens.kind(at + 3) == Some(Kind::Open(b'('))
                && tokens.is_ident(at + 4, "transparent")
                && tokens.partner[at + 3] == at + 5
            {
                is_transparent = true;
                repr_span = Some((tokens.list[at].start, tokens.list[close].end));
            }
            at = close + 1;
        } else {
            break;
        }
    }
    if !is_transparent {
        return None;
    }
    let repr_span = repr_span?;
    let (visibility, kw) = parse_visibility(tokens, at);
    if !tokens.is_ident(kw, "struct") || tokens.kind(kw + 1) != Some(Kind::Ident) {
        return None;
    }
    let name = tokens.spelling(kw + 1).to_string();
    let body_open = kw + 2;
    let (is_tuple, field_vis, field_name, item_end_tok) =
        if tokens.kind(body_open) == Some(Kind::Open(b'{')) {
            let close = tokens.partner[body_open];
            let fields = split_top_level(tokens, body_open + 1, close, b',');
            let mut real = Vec::new();
            for (fs, fe) in fields {
                let fa = skip_attrs(tokens, fs, fe);
                if fa < fe {
                    real.push((fa, fe));
                }
            }
            if real.len() != 1 {
                return None;
            }
            let (fa, fe) = real[0];
            let (fvis, fname_tok) = parse_visibility(tokens, fa);
            if tokens.kind(fname_tok) != Some(Kind::Ident)
                || !tokens.is_punct(fname_tok + 1, b':')
                || fname_tok + 3 != fe
                || !tokens.is_ident(fname_tok + 2, "str")
            {
                return None;
            }
            (false, fvis, Some(tokens.spelling(fname_tok).to_string()), close)
        } else if tokens.kind(body_open) == Some(Kind::Open(b'(')) {
            let close = tokens.partner[body_open];
            if !tokens.is_punct(close + 1, b';') {
                return None;
            }
            let fields = split_top_level(tokens, body_open + 1, close, b',');
            let mut real = Vec::new();
            for (fs, fe) in fields {
                let fa = skip_attrs(tokens, fs, fe);
                if fa < fe {
                    real.push((fa, fe));
                }
            }
            if real.len() != 1 {
                return None;
            }
            let (fa, fe) = real[0];
            let (fvis, ty_tok) = parse_visibility(tokens, fa);
            if ty_tok + 1 != fe || !tokens.is_ident(ty_tok, "str") {
                return None;
            }
            (true, fvis, None, close + 1)
        } else {
            return None;
        };

    let has_box = (0..tokens.len()).any(|i| tokens.is_ident(i, "Box"));
    let ref_name = format!("__DgRef_{name}");
    let box_name = format!("__DgBox_{name}");

    // Preserve all outer attributes except `#[repr(transparent)]` (which moves onto the ref/box structs).
    let attr_start = tokens.list[first_attr].start;
    let struct_start = tokens.list[at].start;
    let kept_attrs = format!(
        "{}{}",
        &tokens.text[attr_start..repr_span.0],
        &tokens.text[repr_span.1..struct_start]
    );

    let ref_def = if is_tuple {
        format!(
            "#[repr(transparent)]\n#[derive(Clone, Copy)]\n#[allow(non_camel_case_types)]\n\
             {visibility}struct {ref_name}<'__dg>({field_vis}&'__dg str);"
        )
    } else {
        let fname = field_name.as_deref().unwrap_or("inner");
        format!(
            "#[repr(transparent)]\n#[derive(Clone, Copy)]\n#[allow(non_camel_case_types)]\n\
             {visibility}struct {ref_name}<'__dg> {{ {field_vis}{fname}: &'__dg str }}"
        )
    };

    let (box_attr, box_defs) = if has_box {
        (
            format!("#[form_in(Box, {box_name})]\n"),
            format!(
                "\n#[repr(transparent)]\n#[allow(non_camel_case_types)]\n\
                 {visibility}struct {box_name}(Box<str>);\n\
                 impl core::ops::Deref for {box_name} {{\n\
                     type Target = {name};\n\
                     #[inline]\n\
                     fn deref(&self) -> &{name} {{\n\
                         unsafe {{ core::mem::transmute::<&str, &{name}>(&*self.0) }}\n\
                     }}\n\
                 }}"
            ),
        )
    } else {
        (String::new(), String::new())
    };

    let replacement = format!(
        "{kept_attrs}#[ref_form({ref_name})]\n{box_attr}#[allow(dead_code)]\n\
         {visibility}enum {name} {{}}\n{ref_def}{box_defs}"
    );
    Some((attr_start, tokens.list[item_end_tok].end, replacement, item_end_tok + 1))
}

/// Recognizes `#[repr(transparent)]` structs wrapping `NonNull<T>` + `PhantomData<&'a [mut] T>`
/// where `T: ?Sized` (such as `anyhow::ptr::Ref<'a, T>` and `Mut<'a, T>`) and generates a
/// companion `#[dyn_form(__DgDyn_<Name>)]` struct + cloned `Copy`/`Clone`/inherent impls so
/// `Ref<dyn StdError + Send + Sync + 'static>` works without altering sized instantiations.
fn scan_nonnull_dyn_wrappers(
    tokens: &Tokens,
    from: usize,
    to: usize,
    edits: &mut Vec<(usize, usize, String)>,
) {
    let mut found: HashSet<String> = HashSet::new();
    let mut index = from;
    while index < to {
        if tokens.is_ident(index, "macro_rules") && tokens.is_punct(index + 1, b'!') {
            let mut at = index + 2;
            if tokens.kind(at) == Some(Kind::Ident) {
                at += 1;
            }
            if matches!(tokens.kind(at), Some(Kind::Open(_))) {
                index = tokens.partner[at] + 1;
                continue;
            }
        }
        if tokens.is_ident(index, "mod")
            && tokens.kind(index + 1) == Some(Kind::Ident)
            && tokens.kind(index + 2) == Some(Kind::Open(b'{'))
        {
            let close = tokens.partner[index + 2];
            scan_nonnull_dyn_wrappers(tokens, index + 3, close, edits);
            index = close + 1;
            continue;
        }
        if tokens.is_punct(index, b'#') && tokens.kind(index + 1) == Some(Kind::Open(b'[')) {
            if let Some((name, insert_attr, insert_def, attr_text, def_text, next)) =
                try_parse_nonnull_wrapper(tokens, index, to)
            {
                found.insert(name);
                edits.push((insert_attr, insert_attr, attr_text));
                edits.push((insert_def, insert_def, def_text));
                index = next;
                continue;
            }
            index = tokens.partner[index + 1] + 1;
            continue;
        }
        if matches!(tokens.kind(index), Some(Kind::Open(_))) {
            index = tokens.partner[index] + 1;
            continue;
        }
        index += 1;
    }
    if found.is_empty() {
        return;
    }
    // Clone `impl<'a, T: ?Sized>` blocks for the discovered wrappers onto their `__DgDyn_*` forms.
    let mut idx = from;
    while idx < to {
        if matches!(tokens.kind(idx), Some(Kind::Open(_))) {
            idx = tokens.partner[idx] + 1;
            continue;
        }
        if tokens.is_ident(idx, "impl") {
            if let Some((insert_at, cloned, next)) =
                try_clone_nonnull_dyn_impl(tokens, idx, to, &found)
            {
                edits.push((insert_at, insert_at, cloned));
                idx = next;
                continue;
            }
        }
        idx += 1;
    }
}

fn try_parse_nonnull_wrapper(
    tokens: &Tokens,
    first_attr: usize,
    limit: usize,
) -> Option<(String, usize, usize, String, String, usize)> {
    let mut at = first_attr;
    let mut is_transparent = false;
    while at < limit {
        if tokens.kind(at) == Some(Kind::OuterDoc) {
            at += 1;
        } else if tokens.is_punct(at, b'#') && tokens.kind(at + 1) == Some(Kind::Open(b'[')) {
            let close = tokens.partner[at + 1];
            if tokens.is_ident(at + 2, "repr")
                && tokens.kind(at + 3) == Some(Kind::Open(b'('))
                && tokens.is_ident(at + 4, "transparent")
                && tokens.partner[at + 3] == at + 5
            {
                is_transparent = true;
            }
            at = close + 1;
        } else {
            break;
        }
    }
    if !is_transparent {
        return None;
    }
    let (visibility, kw) = parse_visibility(tokens, at);
    if !tokens.is_ident(kw, "struct") || tokens.kind(kw + 1) != Some(Kind::Ident) {
        return None;
    }
    let name = tokens.spelling(kw + 1).to_string();
    let gen_open = kw + 2;
    if gen_open >= limit || !tokens.is_punct(gen_open, b'<') {
        return None;
    }
    let gen_close = find_angle_close(tokens, gen_open, limit)?;
    let mut parsed = parse_generics(tokens, gen_open + 1, gen_close)?;
    if parsed.lifetimes.len() != 1 {
        return None;
    }
    let lt = &parsed.lifetime_names[0];
    let mut scan = gen_close + 1;
    let mut other_where = Vec::new();
    if tokens.is_ident(scan, "where") {
        let brace = find_brace_open(tokens, scan + 1, limit)?;
        parse_where_clause(
            tokens,
            scan + 1,
            brace,
            &parsed.type_param,
            &mut parsed.type_lt_bounds,
            &mut parsed.has_maybe_sized,
            &mut other_where,
        )?;
        scan = brace;
    }
    if !parsed.has_maybe_sized || tokens.kind(scan) != Some(Kind::Open(b'{')) {
        return None;
    }
    let body_close = tokens.partner[scan];
    let fields = split_top_level(tokens, scan + 1, body_close, b',');
    let mut ptr_field: Option<(String, String)> = None;
    let mut phantom_field: Option<(String, String)> = None;
    for (fs, fe) in fields {
        let fa = skip_attrs(tokens, fs, fe);
        if fa >= fe {
            continue;
        }
        let (fvis, fname_tok) = parse_visibility(tokens, fa);
        if tokens.kind(fname_tok) != Some(Kind::Ident) || !tokens.is_punct(fname_tok + 1, b':') {
            return None;
        }
        let fname = tokens.spelling(fname_tok).to_string();
        let ty_s = fname_tok + 2;
        let (segs, after_ty) = tokens.path(ty_s)?;
        match segs.last().copied() {
            Some("NonNull")
                if tokens.is_punct(after_ty, b'<')
                    && after_ty + 3 == fe
                    && tokens.kind(after_ty + 1) == Some(Kind::Ident)
                    && tokens.spelling(after_ty + 1) == parsed.type_param
                    && tokens.is_punct(after_ty + 2, b'>') =>
            {
                if ptr_field.is_some() {
                    return None;
                }
                ptr_field = Some((fvis, fname));
            }
            Some("PhantomData") if tokens.is_punct(after_ty, b'<') => {
                let close = find_angle_close(tokens, after_ty, fe)?;
                if close + 1 != fe {
                    return None;
                }
                if phantom_field.is_some() {
                    return None;
                }
                phantom_field = Some((fvis, fname));
            }
            _ => return None,
        }
    }
    let (ptr_vis, ptr_name) = ptr_field?;
    let (ph_vis, ph_name) = phantom_field?;
    let dyn_name = format!("__DgDyn_{name}");
    let attr_text = format!("#[dyn_form({dyn_name})]\n");
    let def_text = format!(
        "\n#[repr(transparent)]\n#[allow(non_camel_case_types)]\n\
         {visibility}struct {dyn_name}<{lt}, __DgD> {{\n\
             {ptr_vis}{ptr_name}: core::ptr::NonNullDyn<__DgD>,\n\
             {ph_vis}{ph_name}: core::marker::PhantomData<&{lt} ()>,\n\
         }}"
    );
    Some((
        name,
        tokens.list[first_attr].start,
        tokens.list[body_close].end,
        attr_text,
        def_text,
        body_close + 1,
    ))
}

fn try_clone_nonnull_dyn_impl(
    tokens: &Tokens,
    impl_kw: usize,
    limit: usize,
    wrappers: &HashSet<String>,
) -> Option<(usize, String, usize)> {
    let gen_open = impl_kw + 1;
    if !tokens.is_punct(gen_open, b'<') {
        return None;
    }
    let gen_close = find_angle_close(tokens, gen_open, limit)?;
    let mut parsed = parse_generics(tokens, gen_open + 1, gen_close)?;
    if parsed.lifetimes.len() != 1 {
        return None;
    }
    let lt = &parsed.lifetime_names[0];
    let t_name = &parsed.type_param;

    // Locate `for Wrapper<...>` (trait impl) or `Wrapper<...>` (inherent impl).
    let after_gen = gen_close + 1;
    let body_open = find_brace_open(tokens, after_gen, limit)?;
    let body_close = tokens.partner[body_open];
    let where_kw = find_where_before_brace(tokens, after_gen, body_open);
    let header_end = where_kw.unwrap_or(body_open);
    let mut other_where = Vec::new();
    if let Some(wk) = where_kw {
        parse_where_clause(
            tokens,
            wk + 1,
            body_open,
            t_name,
            &mut parsed.type_lt_bounds,
            &mut parsed.has_maybe_sized,
            &mut other_where,
        )?;
    }
    if !parsed.has_maybe_sized {
        return None;
    }

    // Check which wrapper this impl is for.
    let self_start = {
        let mut found_for = None;
        for idx in after_gen..header_end {
            if tokens.is_ident(idx, "for") {
                found_for = Some(idx + 1);
                break;
            }
        }
        found_for.unwrap_or(after_gen)
    };
    if tokens.kind(self_start) != Some(Kind::Ident)
        || !wrappers.contains(tokens.spelling(self_start))
        || !tokens.is_punct(self_start + 1, b'<')
    {
        return None;
    }

    // Build cloned impl for `__DgDyn_*`, rewriting wrapper names, `NonNull<T>`, `*const T`, `*mut T`,
    // `&'lt T`, `&'lt mut T`, and `T` -> `__DgD`.
    let impl_start = tokens.list[impl_kw].start;
    let impl_end = tokens.list[body_close].end;
    let mut sub_edits: Vec<(usize, usize, String)> = Vec::new();

    // Replace `<'a, T>` -> `<'a, __DgD>`.
    sub_edits.push((
        tokens.list[gen_open].start,
        tokens.list[gen_close].end,
        format!("<{lt}, __DgD>"),
    ));
    // Drop `where T: ?Sized` clause.
    if let Some(wk) = where_kw {
        sub_edits.push((tokens.list[wk].start, tokens.list[body_open].start, String::new()));
    }

    let mut idx = after_gen;
    while idx < body_close {
        if let Some(wk) = where_kw {
            if idx >= wk && idx < body_open {
                idx += 1;
                continue;
            }
        }
        // WrapperName<..., T> or WrapperName { ... }
        if tokens.kind(idx) == Some(Kind::Ident) && wrappers.contains(tokens.spelling(idx)) {
            let wname = tokens.spelling(idx);
            if tokens.is_punct(idx + 1, b'<') {
                if let Some(wc) = find_angle_close(tokens, idx + 1, body_close) {
                    let args = split_top_level(tokens, idx + 2, wc, b',');
                    if let Some(&(ls, le)) = args.last() {
                        if le == ls + 1 && tokens.kind(ls) == Some(Kind::Ident) && tokens.spelling(ls) == t_name {
                            let prefix = if args.len() > 1 {
                                format!("{}, ", tokens.slice(idx + 2, args[args.len() - 2].1 - 1))
                            } else {
                                String::new()
                            };
                            sub_edits.push((
                                tokens.list[idx].start,
                                tokens.list[wc].end,
                                format!("__DgDyn_{wname}<{prefix}__DgD>"),
                            ));
                            idx = wc + 1;
                            continue;
                        }
                    }
                }
            } else if tokens.kind(idx + 1) == Some(Kind::Open(b'{')) {
                // Struct literal `Ref { ptr: ..., lifetime: PhantomData }` — only rewrite if the
                // enclosing fn returns `Self` or `__DgDyn_*` (not `cast::<U>()` which returns sized `Ref<U::Target>`).
                let mut is_cast_fn = false;
                let mut back = idx;
                while back > body_open {
                    if tokens.is_ident(back, "fn") {
                        is_cast_fn = tokens.is_ident(back + 1, "cast");
                        break;
                    }
                    back -= 1;
                }
                if !is_cast_fn {
                    sub_edits.push((
                        tokens.list[idx].start,
                        tokens.list[idx].end,
                        format!("__DgDyn_{wname}"),
                    ));
                    idx += 1;
                    continue;
                }
            }
        }
        // `NonNull<T>` -> `core::ptr::NonNullDyn<__DgD>`
        if tokens.is_ident(idx, "NonNull")
            && tokens.is_punct(idx + 1, b'<')
            && tokens.kind(idx + 2) == Some(Kind::Ident)
            && tokens.spelling(idx + 2) == t_name
            && tokens.is_punct(idx + 3, b'>')
        {
            sub_edits.push((
                tokens.list[idx].start,
                tokens.list[idx + 3].end,
                "core::ptr::NonNullDyn<__DgD>".to_string(),
            ));
            idx += 4;
            continue;
        }
        // `*const T` -> `core::ptr::ConstDynPtr<__DgD>`, `*mut T` -> `core::ptr::MutDynPtr<__DgD>`
        if tokens.is_punct(idx, b'*')
            && tokens.is_ident(idx + 1, "const")
            && tokens.kind(idx + 2) == Some(Kind::Ident)
            && tokens.spelling(idx + 2) == t_name
        {
            sub_edits.push((
                tokens.list[idx].start,
                tokens.list[idx + 2].end,
                "core::ptr::ConstDynPtr<__DgD>".to_string(),
            ));
            idx += 3;
            continue;
        }
        if tokens.is_punct(idx, b'*')
            && tokens.is_ident(idx + 1, "mut")
            && tokens.kind(idx + 2) == Some(Kind::Ident)
            && tokens.spelling(idx + 2) == t_name
        {
            sub_edits.push((
                tokens.list[idx].start,
                tokens.list[idx + 2].end,
                "core::ptr::MutDynPtr<__DgD>".to_string(),
            ));
            idx += 3;
            continue;
        }
        // `&'a mut T` -> `core::object::MutDyn<'a, __DgD>`
        if tokens.is_punct(idx, b'&')
            && tokens.kind(idx + 1) == Some(Kind::Lifetime)
            && tokens.is_ident(idx + 2, "mut")
            && tokens.kind(idx + 3) == Some(Kind::Ident)
            && tokens.spelling(idx + 3) == t_name
        {
            let rlt = tokens.spelling(idx + 1);
            sub_edits.push((
                tokens.list[idx].start,
                tokens.list[idx + 3].end,
                format!("core::object::MutDyn<{rlt}, __DgD>"),
            ));
            idx += 4;
            continue;
        }
        // `&'a T` -> `core::object::RefDyn<'a, __DgD>`
        if tokens.is_punct(idx, b'&')
            && tokens.kind(idx + 1) == Some(Kind::Lifetime)
            && tokens.kind(idx + 2) == Some(Kind::Ident)
            && tokens.spelling(idx + 2) == t_name
        {
            let rlt = tokens.spelling(idx + 1);
            sub_edits.push((
                tokens.list[idx].start,
                tokens.list[idx + 2].end,
                format!("core::object::RefDyn<{rlt}, __DgD>"),
            ));
            idx += 3;
            continue;
        }
        // `NonNull::from(ptr)` inside `new` -> `core::ptr::NonNullDyn::from(ptr)`
        if tokens.is_ident(idx, "NonNull")
            && tokens.is_path_separator(idx + 1)
            && tokens.is_ident(idx + 3, "from")
        {
            sub_edits.push((
                tokens.list[idx].start,
                tokens.list[idx].end,
                "core::ptr::NonNullDyn".to_string(),
            ));
            idx += 1;
            continue;
        }
        idx += 1;
    }

    sub_edits.sort_by_key(|(s, _, _)| *s);
    let mut cloned = String::from("\n");
    let mut cur = impl_start;
    for (s, e, rep) in sub_edits {
        if s < cur {
            continue;
        }
        cloned.push_str(&tokens.text[cur..s]);
        cloned.push_str(&rep);
        cur = e;
    }
    cloned.push_str(&tokens.text[cur..impl_end]);
    Some((impl_end, cloned, body_close + 1))
}

/// Rewrites map-lookup forwarding methods and `Index`/`IndexMut` impls of the form
/// `fn get<Q>(&self, key: &Q) -> ... where Key: Borrow<Q>, Q: ?Sized + Ord ... { self.map.get(key) }`
/// to use Rattle's `std::lang::rust::collections::LooseComparable<Key>` query trait so callers can
/// pass `&str`, `&[T]`, or `&Key` directly (matching `std::collections::BTreeMap::get`).
fn scan_borrow_queries(tokens: &Tokens, from: usize, to: usize, edits: &mut Vec<(usize, usize, String)>) {
    let mut index = from;
    while index < to {
        if tokens.is_ident(index, "macro_rules") && tokens.is_punct(index + 1, b'!') {
            let mut at = index + 2;
            if tokens.kind(at) == Some(Kind::Ident) {
                at += 1;
            }
            if matches!(tokens.kind(at), Some(Kind::Open(_))) {
                index = tokens.partner[at] + 1;
                continue;
            }
        }
        if tokens.is_ident(index, "mod")
            && tokens.kind(index + 1) == Some(Kind::Ident)
            && tokens.kind(index + 2) == Some(Kind::Open(b'{'))
        {
            let close = tokens.partner[index + 2];
            scan_borrow_queries(tokens, index + 3, close, edits);
            index = close + 1;
            continue;
        }
        if tokens.is_ident(index, "impl") {
            if let Some((s, e, rep, next)) = try_rewrite_index_borrow_impl(tokens, index, to) {
                edits.push((s, e, rep));
                index = next;
                continue;
            }
            // Scan methods inside an `impl` body.
            if let Some(brace) = find_brace_open(tokens, index + 1, to) {
                let close = tokens.partner[brace];
                scan_impl_borrow_methods(tokens, brace + 1, close, edits);
                index = close + 1;
                continue;
            }
        }
        if matches!(tokens.kind(index), Some(Kind::Open(_))) {
            index = tokens.partner[index] + 1;
            continue;
        }
        index += 1;
    }
}

fn scan_impl_borrow_methods(
    tokens: &Tokens,
    from: usize,
    to: usize,
    edits: &mut Vec<(usize, usize, String)>,
) {
    let mut index = from;
    while index < to {
        if matches!(tokens.kind(index), Some(Kind::Open(_))) {
            index = tokens.partner[index] + 1;
            continue;
        }
        if tokens.is_ident(index, "fn") {
            if let Some((s, e, rep, next)) = try_rewrite_borrow_method(tokens, index, to) {
                edits.push((s, e, rep));
                index = next;
                continue;
            }
        }
        index += 1;
    }
}

fn try_rewrite_borrow_method(
    tokens: &Tokens,
    fn_kw: usize,
    limit: usize,
) -> Option<(usize, usize, String, usize)> {
    if tokens.kind(fn_kw + 1) != Some(Kind::Ident) || !tokens.is_punct(fn_kw + 2, b'<') {
        return None;
    }
    let gen_open = fn_kw + 2;
    let gen_close = find_angle_close(tokens, gen_open, limit)?;
    // Require a single type parameter `Q` with no lifetimes.
    if gen_close != gen_open + 2 || tokens.kind(gen_open + 1) != Some(Kind::Ident) {
        return None;
    }
    let q_name = tokens.spelling(gen_open + 1);
    let params_open = gen_close + 1;
    if tokens.kind(params_open) != Some(Kind::Open(b'(')) {
        return None;
    }
    let params_close = tokens.partner[params_open];
    let params = split_top_level(tokens, params_open + 1, params_close, b',');
    if params.len() != 2 {
        return None;
    }
    // Second parameter must be `<ident>: &Q`.
    let (p1_s, p1_e) = params[1];
    let p1_s = skip_attrs(tokens, p1_s, p1_e);
    if tokens.kind(p1_s) != Some(Kind::Ident)
        || !tokens.is_punct(p1_s + 1, b':')
        || !tokens.is_punct(p1_s + 2, b'&')
        || tokens.kind(p1_s + 3) != Some(Kind::Ident)
        || tokens.spelling(p1_s + 3) != q_name
        || p1_s + 4 != p1_e
    {
        return None;
    }
    let amp_span = (tokens.list[p1_s + 2].start, tokens.list[p1_s + 2].end);

    let where_kw = find_where_before_brace(tokens, params_close + 1, limit)?;
    // Ensure `Q` does not appear in the return type.
    for idx in (params_close + 1)..where_kw {
        if tokens.kind(idx) == Some(Kind::Ident) && tokens.spelling(idx) == q_name {
            return None;
        }
    }
    let body_open = find_brace_open(tokens, where_kw + 1, limit)?;
    let body_close = tokens.partner[body_open];
    let key_ty = parse_borrow_ord_where(tokens, where_kw + 1, body_open, q_name)?;

    // Ensure the body does not call `Borrow::borrow` directly (it forwards to a map method),
    // and skip wrappers delegating to `self.inner.*` whose callee takes extra args (e.g. `guard`).
    for idx in (body_open + 1)..body_close {
        if tokens.is_ident(idx, "borrow") || tokens.is_ident(idx, "inner") {
            return None;
        }
    }

    let start = tokens.list[fn_kw].start;
    let end = tokens.list[body_open].start;
    let where_start = tokens.list[where_kw].start;
    let rep = format!(
        "{}{}{}\nwhere\n    {q_name}: std::lang::rust::collections::LooseComparable<{key_ty}>,\n",
        &tokens.text[start..amp_span.0],
        &tokens.text[amp_span.1..where_start],
        "",
    );
    Some((start, end, rep, body_close + 1))
}

fn try_rewrite_index_borrow_impl(
    tokens: &Tokens,
    impl_kw: usize,
    limit: usize,
) -> Option<(usize, usize, String, usize)> {
    let gen_open = impl_kw + 1;
    if !tokens.is_punct(gen_open, b'<') {
        return None;
    }
    let gen_close = find_angle_close(tokens, gen_open, limit)?;
    if gen_close != gen_open + 2 || tokens.kind(gen_open + 1) != Some(Kind::Ident) {
        return None;
    }
    let q_name = tokens.spelling(gen_open + 1);
    let (trait_segs, after_trait) = tokens.path(gen_close + 1)?;
    let last_seg = trait_segs.last().copied()?;
    if !matches!(last_seg, "Index" | "IndexMut") || !tokens.is_punct(after_trait, b'<') {
        return None;
    }
    let t_close = find_angle_close(tokens, after_trait, limit)?;
    if t_close != after_trait + 3
        || !tokens.is_punct(after_trait + 1, b'&')
        || tokens.kind(after_trait + 2) != Some(Kind::Ident)
        || tokens.spelling(after_trait + 2) != q_name
    {
        return None;
    }
    let trait_amp = (tokens.list[after_trait + 1].start, tokens.list[after_trait + 1].end);
    let where_kw = find_where_before_brace(tokens, t_close + 1, limit)?;
    let body_open = find_brace_open(tokens, where_kw + 1, limit)?;
    let body_close = tokens.partner[body_open];
    let key_ty = parse_borrow_ord_where(tokens, where_kw + 1, body_open, q_name)?;

    // Also strip `&` from `fn index(&self, index: &Q)` / `fn index_mut(&mut self, index: &Q)`.
    let mut param_amp = None;
    for idx in (body_open + 1)..body_close {
        if tokens.is_punct(idx, b':')
            && tokens.is_punct(idx + 1, b'&')
            && tokens.kind(idx + 2) == Some(Kind::Ident)
            && tokens.spelling(idx + 2) == q_name
        {
            param_amp = Some((tokens.list[idx + 1].start, tokens.list[idx + 1].end));
            break;
        }
    }
    let param_amp = param_amp?;

    let start = tokens.list[impl_kw].start;
    let end = tokens.list[body_close].end;
    let where_start = tokens.list[where_kw].start;
    let body_start = tokens.list[body_open].start;
    let rep = format!(
        "{}{}\nwhere\n    {q_name}: std::lang::rust::collections::LooseComparable<{key_ty}>,\n{}{}",
        &tokens.text[start..trait_amp.0],
        &tokens.text[trait_amp.1..where_start],
        &tokens.text[body_start..param_amp.0],
        &tokens.text[param_amp.1..end],
    );
    Some((start, end, rep, body_close + 1))
}

fn parse_borrow_ord_where(tokens: &Tokens, from: usize, to: usize, q_name: &str) -> Option<String> {
    let mut key_ty: Option<String> = None;
    let mut has_ord = false;
    let mut has_maybe_sized = false;
    for (s, e) in split_top_level(tokens, from, to, b',') {
        if s >= e {
            continue;
        }
        // Find top-level `:`.
        let mut colon = None;
        let mut angle = 0usize;
        let mut at = s;
        while at < e {
            if tokens.is_punct(at, b'<') {
                angle += 1;
            } else if tokens.is_punct(at, b'>') && angle > 0 {
                angle -= 1;
            } else if matches!(tokens.kind(at), Some(Kind::Open(_))) {
                at = tokens.partner[at];
            } else if angle == 0 && tokens.is_punct(at, b':') && !tokens.is_path_separator(at) {
                colon = Some(at);
                break;
            }
            at += 1;
        }
        let colon = colon?;
        if colon == s + 1 && tokens.kind(s) == Some(Kind::Ident) && tokens.spelling(s) == q_name {
            for (bs, be) in split_top_level(tokens, colon + 1, e, b'+') {
                if bs >= be {
                    continue;
                }
                if tokens.is_punct(bs, b'?') && is_sized_path(tokens, bs + 1, be) {
                    has_maybe_sized = true;
                } else if let Some((segs, after)) = tokens.path(bs) {
                    if after != be {
                        return None;
                    }
                    match segs.last().copied() {
                        Some("Ord") => has_ord = true,
                        Some("Eq" | "Hash" | "PartialEq" | "PartialOrd") => {}
                        _ => return None,
                    }
                } else {
                    return None;
                }
            }
        } else {
            // Expect `<Key>: [core::borrow::|std::borrow::]Borrow<Q>`.
            let (segs, after) = tokens.path(colon + 1)?;
            if segs.last().copied() != Some("Borrow")
                || !tokens.is_punct(after, b'<')
                || after + 3 != e
                || tokens.kind(after + 1) != Some(Kind::Ident)
                || tokens.spelling(after + 1) != q_name
                || !tokens.is_punct(after + 2, b'>')
            {
                return None;
            }
            if key_ty.is_some() {
                return None;
            }
            key_ty = Some(tokens.slice(s, colon - 1).trim().to_string());
        }
    }
    if has_ord && has_maybe_sized {
        key_ty
    } else {
        None
    }
}

fn find_where_before_brace(tokens: &Tokens, from: usize, limit: usize) -> Option<usize> {
    let mut at = from;
    while at < limit {
        if tokens.is_ident(at, "where") {
            return Some(at);
        }
        if tokens.kind(at) == Some(Kind::Open(b'{')) || tokens.is_punct(at, b';') {
            return None;
        }
        if matches!(tokens.kind(at), Some(Kind::Open(_))) {
            at = tokens.partner[at] + 1;
        } else {
            at += 1;
        }
    }
    None
}

/// Specializes helper methods in the same file as a rewritten `?Sized` ref-wrapper (such as
/// `serde_json::read::SliceRead::parse_str_bytes<'s, T: ?Sized, F>`) into `__str` and `__slice`
/// variants and routes calls inside methods returning `Wrapper<..., str>` / `Wrapper<..., [u8]>`.
fn scan_wrapper_helpers(
    tokens: &Tokens,
    from: usize,
    to: usize,
    wrappers: &HashSet<String>,
    edits: &mut Vec<(usize, usize, String)>,
) {
    let mut specialized_names: HashSet<String> = HashSet::new();
    let mut index = from;
    while index < to {
        if tokens.is_ident(index, "fn") {
            if let Some((fn_name, insert_at, extra, next)) =
                try_specialize_wrapper_helper(tokens, index, to, wrappers)
            {
                specialized_names.insert(fn_name);
                edits.push((insert_at, insert_at, extra));
                index = next;
                continue;
            }
        }
        index += 1;
    }
    if specialized_names.is_empty() {
        return;
    }
    // Rewrite `.helper(` calls inside functions returning `Wrapper<..., str>` or `Wrapper<..., [...]>`.
    let mut idx = from;
    while idx < to {
        if tokens.is_ident(idx, "fn") {
            if let Some((suffix, body_open, body_close)) =
                fn_returning_unsized_wrapper(tokens, idx, to, wrappers)
            {
                let mut scan = body_open + 1;
                while scan < body_close {
                    if tokens.is_punct(scan, b'.')
                        && tokens.kind(scan + 1) == Some(Kind::Ident)
                        && tokens.kind(scan + 2) == Some(Kind::Open(b'('))
                    {
                        let callee = tokens.spelling(scan + 1);
                        let call_close = tokens.partner[scan + 2];
                        let is_chained = tokens.is_punct(call_close + 1, b'.');
                        if specialized_names.contains(callee) && !is_chained {
                            edits.push((
                                tokens.list[scan + 1].start,
                                tokens.list[scan + 1].end,
                                format!("{callee}{suffix}"),
                            ));
                        }
                    }
                    scan += 1;
                }
                idx = body_close + 1;
                continue;
            }
        }
        idx += 1;
    }
}

fn try_specialize_wrapper_helper(
    tokens: &Tokens,
    fn_kw: usize,
    limit: usize,
    wrappers: &HashSet<String>,
) -> Option<(String, usize, String, usize)> {
    if tokens.kind(fn_kw + 1) != Some(Kind::Ident) || !tokens.is_punct(fn_kw + 2, b'<') {
        return None;
    }
    let fn_name = tokens.spelling(fn_kw + 1).to_string();
    let gen_open = fn_kw + 2;
    let gen_close = find_angle_close(tokens, gen_open, limit)?;
    let params_open = gen_close + 1;
    if tokens.kind(params_open) != Some(Kind::Open(b'(')) {
        return None;
    }
    let params_close = tokens.partner[params_open];
    let where_kw = find_where_before_brace(tokens, params_close + 1, limit)?;
    let body_open = find_brace_open(tokens, where_kw + 1, limit)?;
    let body_close = tokens.partner[body_open];

    // Find a `?Sized` type parameter `T` in `where` clause whose name also appears in `Wrapper<..., T>` in return type.
    let mut t_param: Option<(String, Vec<String>, usize, usize)> = None;
    for (s, e) in split_top_level(tokens, where_kw + 1, body_open, b',') {
        if s >= e {
            continue;
        }
        if tokens.kind(s) == Some(Kind::Ident) && tokens.is_punct(s + 1, b':') {
            let mut lts = Vec::new();
            let mut has_q = false;
            if parse_bounds(tokens, s + 2, e, &mut lts, &mut has_q).is_some() && has_q {
                t_param = Some((tokens.spelling(s).to_string(), lts, s, e));
                break;
            }
        }
    }
    let (t_name, t_lts, where_pred_s, where_pred_e) = t_param?;

    // Verify return type mentions `Wrapper<..., T>`.
    let mut mentions_wrapper = false;
    for idx in (params_close + 1)..where_kw {
        if tokens.kind(idx) == Some(Kind::Ident)
            && wrappers.contains(tokens.spelling(idx))
            && tokens.is_punct(idx + 1, b'<')
        {
            if let Some(wc) = find_angle_close(tokens, idx + 1, where_kw) {
                let args = split_top_level(tokens, idx + 2, wc, b',');
                if let Some(&(ls, le)) = args.last() {
                    if le == ls + 1 && tokens.kind(ls) == Some(Kind::Ident) && tokens.spelling(ls) == t_name {
                        mentions_wrapper = true;
                        break;
                    }
                }
            }
        }
    }
    if !mentions_wrapper {
        return None;
    }

    // Find `T` in the generic parameter list `<..., T, ...>`.
    let gen_parts = split_top_level(tokens, gen_open + 1, gen_close, b',');
    let mut t_gen_idx = None;
    for (i, &(gs, ge)) in gen_parts.iter().enumerate() {
        if ge == gs + 1 && tokens.kind(gs) == Some(Kind::Ident) && tokens.spelling(gs) == t_name {
            t_gen_idx = Some(i);
            break;
        }
    }
    let t_gen_idx = t_gen_idx?;

    let fn_start = tokens.list[fn_kw].start;
    let fn_end = tokens.list[body_close].end;
    let render_variant = |suffix: &str, t_rep: &str, gen_rep: Option<&str>, where_rep: Option<String>| -> String {
        let mut sub_edits: Vec<(usize, usize, String)> = Vec::new();
        sub_edits.push((
            tokens.list[fn_kw + 1].start,
            tokens.list[fn_kw + 1].end,
            format!("{fn_name}{suffix}"),
        ));
        // Generic param list edit.
        let mut new_gens = Vec::new();
        for (i, &(gs, ge)) in gen_parts.iter().enumerate() {
            if i == t_gen_idx {
                if let Some(rep) = gen_rep {
                    new_gens.push(rep.to_string());
                }
            } else {
                new_gens.push(tokens.slice(gs, ge - 1).trim().to_string());
            }
        }
        sub_edits.push((
            tokens.list[gen_open].start,
            tokens.list[gen_close].end,
            format!("<{}>", new_gens.join(", ")),
        ));
        // Where predicate edit.
        let pred_end = if tokens.is_punct(where_pred_e, b',') {
            tokens.list[where_pred_e].end
        } else {
            tokens.list[where_pred_e - 1].end
        };
        sub_edits.push((
            tokens.list[where_pred_s].start,
            pred_end,
            where_rep.unwrap_or_default(),
        ));
        // Replace every remaining `T` ident in return type, rest of where clause, and body.
        for idx in (gen_close + 1)..body_close {
            if idx >= where_pred_s && idx < where_pred_e {
                continue;
            }
            if tokens.kind(idx) == Some(Kind::Ident) && tokens.spelling(idx) == t_name {
                sub_edits.push((tokens.list[idx].start, tokens.list[idx].end, t_rep.to_string()));
            }
        }
        sub_edits.sort_by_key(|(s, _, _)| *s);
        let mut out = String::new();
        let mut cur = fn_start;
        for (s, e, rep) in sub_edits {
            if s < cur {
                continue;
            }
            out.push_str(&tokens.text[cur..s]);
            out.push_str(&rep);
            cur = e;
        }
        out.push_str(&tokens.text[cur..fn_end]);
        out
    };

    let str_fn = render_variant("__str", "str", None, None);
    let slice_where = if t_lts.is_empty() {
        None
    } else {
        Some(format!("__DgE: {},", t_lts.join(" + ")))
    };
    let slice_fn = render_variant("__slice", "[__DgE]", Some("__DgE"), slice_where);

    Some((fn_name, fn_end, format!("\n{str_fn}\n{slice_fn}"), body_close + 1))
}

fn fn_returning_unsized_wrapper(
    tokens: &Tokens,
    fn_kw: usize,
    limit: usize,
    wrappers: &HashSet<String>,
) -> Option<(&'static str, usize, usize)> {
    let mut at = fn_kw + 1;
    if tokens.kind(at) != Some(Kind::Ident) {
        return None;
    }
    at += 1;
    if tokens.is_punct(at, b'<') {
        at = find_angle_close(tokens, at, limit)? + 1;
    }
    if tokens.kind(at) != Some(Kind::Open(b'(')) {
        return None;
    }
    let params_close = tokens.partner[at];
    let body_open = find_brace_open(tokens, params_close + 1, limit)?;
    let body_close = tokens.partner[body_open];

    for idx in (params_close + 1)..body_open {
        if tokens.kind(idx) == Some(Kind::Ident)
            && wrappers.contains(tokens.spelling(idx))
            && tokens.is_punct(idx + 1, b'<')
        {
            if let Some(wc) = find_angle_close(tokens, idx + 1, body_open) {
                let args = split_top_level(tokens, idx + 2, wc, b',');
                if let Some(&(ls, le)) = args.last() {
                    if le == ls + 1 && tokens.is_ident(ls, "str") {
                        return Some(("__str", body_open, body_close));
                    }
                    if tokens.kind(ls) == Some(Kind::Open(b'[')) && tokens.partner[ls] + 1 == le {
                        return Some(("__slice", body_open, body_close));
                    }
                }
            }
        }
    }
    None
}

fn find_angle_close(tokens: &Tokens, open: usize, limit: usize) -> Option<usize> {
    let mut depth = 0usize;
    let mut at = open;
    while at < limit {
        if tokens.is_punct(at, b'<') {
            depth += 1;
        } else if tokens.is_punct(at, b'>') {
            depth -= 1;
            if depth == 0 {
                return Some(at);
            }
        } else if matches!(tokens.kind(at), Some(Kind::Open(_))) {
            at = tokens.partner[at];
        } else if tokens.is_punct(at, b';') {
            return None;
        }
        at += 1;
    }
    None
}

fn find_semicolon(tokens: &Tokens, from: usize, limit: usize) -> Option<usize> {
    let mut at = from;
    while at < limit {
        if tokens.is_punct(at, b';') {
            return Some(at);
        }
        if matches!(tokens.kind(at), Some(Kind::Open(_))) {
            at = tokens.partner[at] + 1;
        } else {
            at += 1;
        }
    }
    None
}

fn find_brace_open(tokens: &Tokens, from: usize, limit: usize) -> Option<usize> {
    let mut at = from;
    while at < limit {
        if tokens.kind(at) == Some(Kind::Open(b'{')) {
            return Some(at);
        }
        if matches!(tokens.kind(at), Some(Kind::Open(_))) {
            at = tokens.partner[at] + 1;
        } else if tokens.is_punct(at, b';') {
            return None;
        } else {
            at += 1;
        }
    }
    None
}

fn split_top_level(tokens: &Tokens, from: usize, to: usize, sep: u8) -> Vec<(usize, usize)> {
    let mut parts = Vec::new();
    let mut start = from;
    let mut at = from;
    let mut angle = 0usize;
    while at < to {
        if tokens.is_punct(at, b'<') {
            angle += 1;
            at += 1;
        } else if tokens.is_punct(at, b'>') && angle > 0 {
            angle -= 1;
            at += 1;
        } else if matches!(tokens.kind(at), Some(Kind::Open(_))) {
            at = tokens.partner[at] + 1;
        } else if angle == 0 && tokens.is_punct(at, sep) {
            parts.push((start, at));
            at += 1;
            start = at;
        } else {
            at += 1;
        }
    }
    if start < to {
        parts.push((start, to));
    }
    parts
}

fn skip_attrs(tokens: &Tokens, mut at: usize, limit: usize) -> usize {
    while at < limit {
        if tokens.kind(at) == Some(Kind::OuterDoc) {
            at += 1;
        } else if tokens.is_punct(at, b'#') && tokens.kind(at + 1) == Some(Kind::Open(b'[')) {
            at = tokens.partner[at + 1] + 1;
        } else {
            break;
        }
    }
    at
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rewrites_serde_borrowed_and_serde_json_reference_wrappers() {
        let input = r#"
pub struct Borrowed<'de, T: 'de + ?Sized>(pub &'de T);

pub enum Reference<'b, 'c, T>
where
    T: ?Sized + 'static,
{
    Borrowed(&'b T),
    Copied(&'c T),
}

impl<'b, 'c, T> Deref for Reference<'b, 'c, T>
where
    T: ?Sized + 'static,
{
    type Target = T;

    fn deref(&self) -> &Self::Target {
        match *self {
            Reference::Borrowed(b) => b,
            Reference::Copied(c) => c,
        }
    }
}

pub struct Untouched<T: ?Sized + Display>(pub Box<T>);
"#;
        let out = rewrite_unsized_ref_wrappers(input).unwrap();
        assert!(out.contains("#[str_form(__DgStr_Borrowed)]"), "{out}");
        assert!(out.contains("pub struct Borrowed<__DgP0>(pub __DgP0);"), "{out}");
        assert!(out.contains("pub type __DgStr_Borrowed<'de> = Borrowed<&'de str>;"), "{out}");
        assert!(out.contains("pub type __DgSlice_Borrowed<'de, __DgE: 'de> = Borrowed<&'de [__DgE]>;"), "{out}");
        assert!(out.contains("pub type __DgSized_Borrowed<'de, T: 'de> = Borrowed<&'de T>;"), "{out}");

        assert!(out.contains("#[str_form(__DgStr_Reference)]"), "{out}");
        assert!(out.contains("pub enum Reference<__DgP0, __DgP1>"), "{out}");
        assert!(out.contains("Borrowed(__DgP0),"), "{out}");
        assert!(out.contains("Copied(__DgP1),"), "{out}");
        assert!(out.contains("pub type __DgStr_Reference<'b, 'c> = Reference<&'b str, &'c str>;"), "{out}");
        assert!(out.contains("impl<'b, 'c> Deref for Reference<'b, 'c, str>"), "{out}");
        assert!(out.contains("type Target = str;"), "{out}");
        assert!(out.contains("impl<'b, 'c, __DgE: 'static> Deref for Reference<'b, 'c, [__DgE]>"), "{out}");
        assert!(out.contains("type Target = [__DgE];"), "{out}");
        assert!(out.contains("pub struct Untouched<T: ?Sized + Display>(pub Box<T>);"), "{out}");
    }

    #[test]
    fn rewrites_transparent_str_dst_like_raw_value() {
        let input = r#"
use alloc::boxed::Box;

#[cfg_attr(docsrs, doc(cfg(feature = "raw_value")))]
#[repr(transparent)]
pub struct RawValue {
    json: str,
}
"#;
        let out = rewrite_unsized_ref_wrappers(input).unwrap();
        assert!(out.contains("#[ref_form(__DgRef_RawValue)]"), "{out}");
        assert!(out.contains("#[form_in(Box, __DgBox_RawValue)]"), "{out}");
        assert!(out.contains("pub enum RawValue {}"), "{out}");
        assert!(out.contains("pub struct __DgRef_RawValue<'__dg> { json: &'__dg str }"), "{out}");
        assert!(out.contains("pub struct __DgBox_RawValue(Box<str>);"), "{out}");
        assert!(out.contains("impl core::ops::Deref for __DgBox_RawValue"), "{out}");
    }

    #[test]
    fn rewrites_borrow_query_methods_and_wrapper_helpers() {
        let input = r#"
impl Map {
    #[inline]
    pub fn get<Q>(&self, key: &Q) -> Option<&Value>
    where
        String: Borrow<Q>,
        Q: ?Sized + Ord + Eq + Hash,
    {
        self.map.get(key)
    }
}

impl<Q> ops::Index<&Q> for Map
where
    String: Borrow<Q>,
    Q: ?Sized + Ord + Eq + Hash,
{
    type Output = Value;
    fn index(&self, index: &Q) -> &Value {
        self.map.index(index)
    }
}

pub enum Reference<'b, 'c, T>
where
    T: ?Sized + 'static,
{
    Borrowed(&'b T),
    Copied(&'c T),
}

impl<'a> SliceRead<'a> {
    fn parse_str_bytes<'s, T, F>(&'s mut self, scratch: &'s mut Vec<u8>, result: F) -> Result<Reference<'a, 's, T>>
    where
        T: ?Sized + 's,
        F: for<'f> FnOnce(&'s Self, &'f [u8]) -> Result<&'f T>,
    {
        result(self, scratch).map(Reference::Copied)
    }
    fn parse_str<'s>(&'s mut self, scratch: &'s mut Vec<u8>) -> Result<Reference<'a, 's, str>> {
        self.parse_str_bytes(scratch, as_str)
    }
    fn parse_str_raw<'s>(&'s mut self, scratch: &'s mut Vec<u8>) -> Result<Reference<'a, 's, [u8]>> {
        self.parse_str_bytes(scratch, |_, b| Ok(b))
    }
}
"#;
        let out = rewrite_unsized_ref_wrappers(input).unwrap();
        assert!(out.contains("pub fn get<Q>(&self, key: Q) -> Option<&Value>"), "{out}");
        assert!(out.contains("Q: std::lang::rust::collections::LooseComparable<String>"), "{out}");
        assert!(out.contains("impl<Q> ops::Index<Q> for Map"), "{out}");
        assert!(out.contains("fn index(&self, index: Q) -> &Value"), "{out}");
        assert!(out.contains("fn parse_str_bytes__str<'s, F>"), "{out}");
        assert!(out.contains("fn parse_str_bytes__slice<'s, __DgE, F>"), "{out}");
        assert!(out.contains("self.parse_str_bytes__str(scratch, as_str)"), "{out}");
        assert!(out.contains("self.parse_str_bytes__slice(scratch, |_, b| Ok(b))"), "{out}");
    }

    #[test]
    fn rewrites_nonnull_dyn_wrappers_like_anyhow_ref_and_mut() {
        let input = r#"
#[repr(transparent)]
pub struct Ref<'a, T>
where
    T: ?Sized,
{
    pub ptr: NonNull<T>,
    lifetime: PhantomData<&'a T>,
}

impl<'a, T> Copy for Ref<'a, T> where T: ?Sized {}

impl<'a, T> Ref<'a, T>
where
    T: ?Sized,
{
    pub fn from_raw(ptr: NonNull<T>) -> Self {
        Ref { ptr, lifetime: PhantomData }
    }
    pub unsafe fn deref(self) -> &'a T {
        unsafe { &*self.ptr.as_ptr() }
    }
}
"#;
        let out = rewrite_unsized_ref_wrappers(input).unwrap();
        assert!(out.contains("#[dyn_form(__DgDyn_Ref)]"), "{out}");
        assert!(out.contains("pub struct __DgDyn_Ref<'a, __DgD>"), "{out}");
        assert!(out.contains("pub ptr: core::ptr::NonNullDyn<__DgD>"), "{out}");
        assert!(out.contains("impl<'a, __DgD> Copy for __DgDyn_Ref<'a, __DgD>"), "{out}");
        assert!(out.contains("pub fn from_raw(ptr: core::ptr::NonNullDyn<__DgD>) -> Self"), "{out}");
        assert!(out.contains("pub unsafe fn deref(self) -> core::object::RefDyn<'a, __DgD>"), "{out}");
    }

    #[test]
    fn rewrites_arc_tail_dyn_wrapper_like_flume_hook() {
        let input = r#"
struct Hook<T, S: ?Sized>(Option<Mutex<Option<T>>>, S);

impl<T, S: ?Sized + Signal> Hook<T, S> {
    pub fn slot(msg: Option<T>, signal: S) -> Arc<Self>
    where
        S: Sized,
    {
        Arc::new(Self(Some(Mutex::new(msg)), signal))
    }
    fn lock(&self) -> Option<MutexGuard<'_, Option<T>>> { None }
    pub fn fire_recv(&self) -> (T, &S) { todo!() }
    pub fn fire_send(&self, msg: T) -> (Option<T>, &S) { todo!() }
    pub fn signal(&self) -> &S { &self.1 }
    pub fn fire_nothing(&self) -> bool { self.signal().fire() }
}

type SignalVec<T> = VecDeque<Arc<Hook<T, dyn signal::Signal>>>;
"#;
        let out = rewrite_unsized_ref_wrappers(input).unwrap();
        assert!(out.contains("struct Hook<T, S>"), "{out}");
        assert!(out.contains("Arc<dyn __DgTail_Hook<T>>"), "{out}");
        assert!(out.contains("pub(crate) trait __DgTail_Hook<T>"), "{out}");
        assert!(out.contains("fn fire_recv(&self) -> (T, &dyn Signal);"), "{out}");
        assert!(out.contains("fn signal(&self) -> &dyn Signal;"), "{out}");
        assert!(out.contains("let (__dg_0, __dg_1) = Hook::fire_recv(self); (__dg_0, __dg_1)"), "{out}");
        assert!(!out.contains("fn slot(") || out.contains("pub fn slot("), "{out}");
    }
}
