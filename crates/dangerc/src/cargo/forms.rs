//! Synthesizes Rattle `#[str_form]` / `#[slice_form]` / `#[sized_form]` type-alias forms for
//! user-defined `?Sized` reference-wrapper structs and enums (such as `serde`'s
//! `Borrowed<'de, T: ?Sized>(&'de T)` and `serde_json`'s `Reference<'b, 'c, T: ?Sized>`).
//!
//! Rattle's `Cow<R, O>` uses this exact pattern (`#[str_form(CowStr)]`, `#[slice_form(CowSlice)]`,
//! `#[sized_form(CowSized)]`) so that constructors, match patterns, and `.map(Enum::Variant)` keep
//! working without any MIR or backend changes while giving `str` and `[T]` instantiations native
//! wide-reference layouts.

use std::collections::HashSet;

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
pub(super) fn rewrite_unsized_ref_wrappers(text: &str) -> Result<String, String> {
    let tokens = Tokens::lex(text)?;
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let mut rewritten_names: HashSet<String> = HashSet::new();

    scan_range(&tokens, 0, tokens.len(), &mut edits, &mut rewritten_names);
    if !rewritten_names.is_empty() {
        scan_deref_impls(&tokens, 0, tokens.len(), &rewritten_names, &mut edits);
    }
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
        // Skip inner/outer attributes.
        if tokens.is_punct(index, b'#') {
            let next = if tokens.is_punct(index + 1, b'!') { index + 2 } else { index + 1 };
            if tokens.kind(next) == Some(Kind::Open(b'[')) {
                index = tokens.partner[next] + 1;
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
}
