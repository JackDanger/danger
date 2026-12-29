//! Synthesizes Rattle `#[str_form]` / `#[slice_form]` / `#[sized_form]` type-alias forms for
//! user-defined `?Sized` reference-wrapper structs and enums (such as `serde`'s
//! `Borrowed<'de, T: ?Sized>(&'de T)` and `serde_json`'s `Reference<'b, 'c, T: ?Sized>`), plus
//! Cargo source rewrites for DST/trait-object patterns not yet lowered natively.
//!
//! Rattle's `Cow<R, O>` uses this exact pattern (`#[str_form(CowStr)]`, `#[slice_form(CowSlice)]`,
//! `#[sized_form(CowSized)]`) so that constructors, match patterns, and `.map(Enum::Variant)` keep
//! working without any MIR or backend changes while giving `str` and `[T]` instantiations native
//! wide-reference layouts.

mod borrow_queries;
mod box_dyn;
mod path_mods;
mod tail_dyn;
mod wrappers;
#[cfg(test)]
mod tests;

use std::collections::{HashMap, HashSet};

use super::tokens::{Kind, Tokens};

pub(super) use path_mods::inline_local_path_mods;

use borrow_queries::{scan_borrow_queries, scan_equivalent_queries};
use box_dyn::{
    scan_box_dyn_forwarding_impls, scan_box_dyn_subtrait_impls, scan_box_self_disjoint_borrows,
    scan_cow_unsized_from_impls, scan_cow_unsized_trait_impls, scan_fmt_arguments_impls,
    scan_pin_box_dyn_impls, scan_unsized_param_traits,
};
use tail_dyn::{
    scan_nonnull_dyn_wrappers, scan_nonnull_slice_new_unchecked, scan_tail_dyn_arc_wrappers,
};
use wrappers::{
    scan_deref_impls, scan_range, scan_wrapper_helpers, scan_wrapper_inherent_impls,
};

pub(super) fn rewrite_unsized_ref_wrappers(text: String) -> Result<String, String> {
    let has_sized = text.contains("Sized");
    let has_range = has_sized || text.contains("transparent");
    let has_nonnull = text.contains("NonNull");
    let has_arc_dyn = text.contains("Arc") && text.contains("dyn");
    let has_borrow = text.contains("Borrow");
    let has_equivalent = has_sized
        && text.contains("Equivalent<")
        && !text.contains("make_hash")
        && !text.contains("EntryRef");
    let has_ellipsis = text.contains("...");
    let has_box_self = text.contains("Box<Self>");
    let has_pin_box_dyn = text.contains("for Pin<") && text.contains("DerefMut");
    let has_box_dyn_trait = text.contains("Box<dyn ") && text.contains("trait ");
    let has_box_unsized_impl = has_sized && text.contains("for Box<");
    let has_cow_unsized_from = has_sized
        && text.contains("Cow<")
        && text.contains("ToOwned")
        && text.contains("From<");
    let has_cow_unsized_trait = has_sized
        && text.contains("for Cow<")
        && text.contains("ToOwned");
    let has_unsized_trait = has_sized && text.contains("trait ");
    let has_fmt_args = text.contains("Arguments<");
    if !(has_range
        || has_nonnull
        || has_arc_dyn
        || has_borrow
        || has_equivalent
        || has_ellipsis
        || has_box_self
        || has_pin_box_dyn
        || has_box_dyn_trait
        || has_box_unsized_impl
        || has_cow_unsized_from
        || has_cow_unsized_trait
        || has_unsized_trait
        || has_fmt_args)
    {
        return Ok(text);
    }
    let tokens = Tokens::lex(&text)?;
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let mut rewritten_names: HashSet<String> = HashSet::new();
    let mut single_ref_wrappers: HashMap<String, bool> = HashMap::new();

    if has_range {
        scan_range(&tokens, 0, tokens.len(), &mut edits, &mut rewritten_names, &mut single_ref_wrappers);
        if !rewritten_names.is_empty() {
            scan_deref_impls(&tokens, 0, tokens.len(), &rewritten_names, &mut edits);
            if !single_ref_wrappers.is_empty() {
                scan_wrapper_inherent_impls(&tokens, 0, tokens.len(), &single_ref_wrappers, &mut edits);
            }
            scan_wrapper_helpers(&tokens, 0, tokens.len(), &rewritten_names, &mut edits);
        }
    }
    if has_nonnull {
        scan_nonnull_dyn_wrappers(&tokens, 0, tokens.len(), &mut edits);
        if text.contains("new_unchecked") {
            scan_nonnull_slice_new_unchecked(&tokens, &mut edits);
        }
    }
    if has_arc_dyn {
        scan_tail_dyn_arc_wrappers(&tokens, 0, tokens.len(), &text, &mut edits);
    }
    if has_borrow {
        scan_borrow_queries(&tokens, 0, tokens.len(), &mut edits);
    }
    if has_equivalent {
        scan_equivalent_queries(&tokens, 0, tokens.len(), &mut edits);
    }
    if has_ellipsis {
        scan_ellipsis_ranges(&tokens, &mut edits);
    }
    if has_box_self {
        scan_box_self_disjoint_borrows(&tokens, &mut edits);
    }
    if has_pin_box_dyn {
        scan_pin_box_dyn_impls(&tokens, &text, &mut edits);
    }
    if has_box_dyn_trait {
        scan_box_dyn_subtrait_impls(&tokens, &text, &mut edits);
    }
    if has_box_unsized_impl {
        scan_box_dyn_forwarding_impls(&tokens, &text, &mut edits);
    }
    if has_cow_unsized_from {
        scan_cow_unsized_from_impls(&tokens, &text, &mut edits);
    }
    if has_cow_unsized_trait {
        scan_cow_unsized_trait_impls(&tokens, &text, &mut edits);
    }
    if has_unsized_trait {
        scan_unsized_param_traits(&tokens, &text, &mut edits);
    }
    if has_fmt_args {
        scan_fmt_arguments_impls(&tokens, &mut edits);
    }
    if edits.is_empty() {
        return Ok(text);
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

pub(super) struct ParsedGenerics {
    pub(super) lifetimes: Vec<String>,
    pub(super) lifetime_names: Vec<String>,
    pub(super) type_param: String,
    pub(super) extra_type_params: Vec<String>,
    pub(super) extra_type_params_stripped: Option<Vec<String>>,
    pub(super) extra_type_param_names: Vec<String>,
    pub(super) type_lt_bounds: Vec<String>,
    pub(super) has_maybe_sized: bool,
}

fn parse_generics(tokens: &Tokens, from: usize, to: usize) -> Option<ParsedGenerics> {
    let mut lifetimes = Vec::new();
    let mut lifetime_names = Vec::new();
    let mut type_param: Option<String> = None;
    let mut extra_type_params = Vec::new();
    let mut extra_type_params_stripped = Some(Vec::new());
    let mut extra_type_param_names = Vec::new();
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
            if type_param.is_none() {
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
                let raw = tokens.slice(seg_start, seg_end - 1).trim().to_string();
                if raw.contains("?Sized") || raw.contains('=') {
                    return None;
                }
                if let Some(stripped) = &mut extra_type_params_stripped {
                    match strip_lifetime_bounds(tokens, seg_start, seg_end, &lifetime_names) {
                        Some(clean) => stripped.push(clean),
                        None => extra_type_params_stripped = None,
                    }
                }
                extra_type_param_names.push(tokens.spelling(seg_start).to_string());
                extra_type_params.push(raw);
            }
        } else {
            return None;
        }
    }
    Some(ParsedGenerics {
        lifetimes,
        lifetime_names,
        type_param: type_param?,
        extra_type_params,
        extra_type_params_stripped,
        extra_type_param_names,
        type_lt_bounds,
        has_maybe_sized,
    })
}

fn strip_lifetime_bounds(
    tokens: &Tokens,
    seg_start: usize,
    seg_end: usize,
    dropped_lifetimes: &[String],
) -> Option<String> {
    let name = tokens.spelling(seg_start);
    if seg_start + 1 >= seg_end {
        return Some(name.to_string());
    }
    if !tokens.is_punct(seg_start + 1, b':') {
        return None;
    }
    let mut kept = Vec::new();
    for (b_start, b_end) in split_top_level(tokens, seg_start + 2, seg_end, b'+') {
        if b_start >= b_end {
            continue;
        }
        if b_end == b_start + 1
            && tokens.kind(b_start) == Some(Kind::Lifetime)
            && dropped_lifetimes.iter().any(|lt| lt == tokens.spelling(b_start))
        {
            continue;
        }
        for idx in b_start..b_end {
            if tokens.kind(idx) == Some(Kind::Lifetime)
                && dropped_lifetimes.iter().any(|lt| lt == tokens.spelling(idx))
            {
                return None;
            }
        }
        kept.push(tokens.slice(b_start, b_end - 1).trim().to_string());
    }
    if kept.is_empty() {
        Some(name.to_string())
    } else {
        Some(format!("{name}: {}", kept.join(" + ")))
    }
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

