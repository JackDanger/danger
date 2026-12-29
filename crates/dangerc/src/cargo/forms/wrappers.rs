//! Rewriting `?Sized` reference-wrapper structs/enums, their `Deref` impls, inherent impls, and helpers.

use std::collections::{HashMap, HashSet};

use super::{
    find_angle_close, find_brace_open, find_semicolon, find_where_before_brace, parse_bounds,
    parse_generics, parse_visibility, parse_where_clause, skip_attrs, split_top_level, Kind,
    Tokens,
};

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
    extra_type_params: Vec<String>,
    extra_type_params_stripped: Vec<String>,
    extra_type_param_names: Vec<String>,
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

pub(super) fn scan_range(
    tokens: &Tokens,
    from: usize,
    to: usize,
    edits: &mut Vec<(usize, usize, String)>,
    rewritten: &mut HashSet<String>,
    single_ref_wrappers: &mut HashMap<String, bool>,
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
            if tokens.is_punct(index + 1, b'!') && tokens.kind(index + 2) == Some(Kind::Open(b'[')) {
                index = tokens.partner[index + 2] + 1;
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
            scan_range(tokens, index + 3, close, edits, rewritten, single_ref_wrappers);
            index = close + 1;
            continue;
        }
        if matches!(tokens.kind(index), Some(Kind::Open(_))) {
            index = tokens.partner[index] + 1;
            continue;
        }
        if let Some((wrapper, next)) = parse_wrapper(tokens, index, to) {
            rewritten.insert(wrapper.name.clone());
            if wrapper.fields.len() == 1 {
                single_ref_wrappers.insert(wrapper.name.clone(), wrapper.fields[0].is_mut);
            }
            edits.push((wrapper.item_start, wrapper.item_end, render_wrapper(tokens.text, &wrapper)));
            index = next;
            continue;
        }
        index += 1;
    }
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

    let extra_type_params_stripped = parsed.extra_type_params_stripped?;

    Some((
        Wrapper {
            name,
            visibility,
            lifetimes: parsed.lifetimes,
            type_param: parsed.type_param,
            extra_type_params: parsed.extra_type_params,
            extra_type_params_stripped,
            extra_type_param_names: parsed.extra_type_param_names,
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
    let mut item_params = type_params.clone();
    item_params.extend(wrapper.extra_type_params_stripped.iter().cloned());

    let mut inner_edits: Vec<(usize, usize, String)> = Vec::new();
    inner_edits.push((
        wrapper.generics_start,
        wrapper.generics_end,
        format!("<{}>", item_params.join(", ")),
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

    let dst_alias = format!("__DgDst_{}", wrapper.name);
    let dst_args: Vec<String> = wrapper
        .fields
        .iter()
        .map(|f| {
            if f.is_mut {
                format!("core::slice::CustomDstMut<{}, __DgDst, __DgE>", f.lifetime)
            } else {
                format!("core::slice::CustomDstRef<{}, __DgDst, __DgE>", f.lifetime)
            }
        })
        .collect();

    let vis = &wrapper.visibility;
    let name = &wrapper.name;
    let t = &wrapper.type_param;
    let extra_decl = if wrapper.extra_type_params.is_empty() {
        String::new()
    } else {
        format!(", {}", wrapper.extra_type_params.join(", "))
    };
    let extra_names = if wrapper.extra_type_param_names.is_empty() {
        String::new()
    } else {
        format!(", {}", wrapper.extra_type_param_names.join(", "))
    };
    format!(
        "#[str_form({str_alias})]\n#[slice_form({slice_alias})]\n#[dst_form({dst_alias})]\n#[sized_form({sized_alias})]\n{rewritten_item}\n\
         #[allow(non_camel_case_types)]\n{vis}type {str_alias}<{lt_list}{extra_decl}>{where_tail} = {name}<{}{extra_names}>;\n\
         #[allow(non_camel_case_types)]\n{vis}type {slice_alias}<{lt_list}, __DgE{elem_bounds}{extra_decl}>{where_tail} = {name}<{}{extra_names}>;\n\
         #[allow(non_camel_case_types)]\n{vis}type {dst_alias}<{lt_list}, __DgDst{elem_bounds}, __DgE{elem_bounds}{extra_decl}>{where_tail} = {name}<{}{extra_names}>;\n\
         #[allow(non_camel_case_types)]\n{vis}type {sized_alias}<{lt_list}, {t}{elem_bounds}{extra_decl}>{where_tail} = {name}<{}{extra_names}>;",
        str_args.join(", "),
        slice_args.join(", "),
        dst_args.join(", "),
        sized_args.join(", "),
    )
}

/// Finds `impl<..., T> Deref for Wrapper<..., T> where ... { type Target = T; ... }` and appends
/// `str` and `[__DgE]` specializations so `DerefStr` / `DerefSlice` work for unsized forms too.
pub(super) fn scan_deref_impls(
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
    if parsed.lifetimes.is_empty() || !parsed.extra_type_params.is_empty() {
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

/// Specializes helper methods in the same file as a rewritten `?Sized` ref-wrapper (such as
/// `serde_json::read::SliceRead::parse_str_bytes<'s, T: ?Sized, F>`) into `__str` and `__slice`
/// variants and routes calls inside methods returning `Wrapper<..., str>` / `Wrapper<..., [u8]>`.
pub(super) fn scan_wrapper_helpers(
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

pub(super) fn scan_wrapper_inherent_impls(
    tokens: &Tokens,
    from: usize,
    to: usize,
    wrappers: &HashMap<String, bool>,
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
            scan_wrapper_inherent_impls(tokens, index + 3, close, wrappers, edits);
            index = close + 1;
            continue;
        }
        if matches!(tokens.kind(index), Some(Kind::Open(_))) {
            index = tokens.partner[index] + 1;
            continue;
        }
        if tokens.is_ident(index, "impl") {
            if let Some((start, end, replacement, next)) =
                try_rewrite_wrapper_inherent_impl(tokens, index, to, wrappers)
            {
                edits.push((start, end, replacement));
                index = next;
                continue;
            }
        }
        index += 1;
    }
}

fn try_rewrite_wrapper_inherent_impl(
    tokens: &Tokens,
    impl_kw: usize,
    limit: usize,
    wrappers: &HashMap<String, bool>,
) -> Option<(usize, usize, String, usize)> {
    let gen_open = impl_kw + 1;
    if !tokens.is_punct(gen_open, b'<') {
        return None;
    }
    let gen_close = find_angle_close(tokens, gen_open, limit)?;
    let parsed = parse_generics(tokens, gen_open + 1, gen_close)?;
    if parsed.lifetimes.len() != 1 {
        return None;
    }
    let self_start = gen_close + 1;
    if tokens.kind(self_start) != Some(Kind::Ident) {
        return None;
    }
    let wrapper_name = tokens.spelling(self_start);
    let &is_mut = wrappers.get(wrapper_name)?;
    if !tokens.is_punct(self_start + 1, b'<') {
        return None;
    }
    let self_close = find_angle_close(tokens, self_start + 1, limit)?;
    let self_args = split_top_level(tokens, self_start + 2, self_close, b',');
    if self_args.len() != 2 + parsed.extra_type_param_names.len() {
        return None;
    }
    let lt = &parsed.lifetime_names[0];
    let t = &parsed.type_param;
    let (a0s, a0e) = self_args[0];
    let (a1s, a1e) = self_args[1];
    if a0e != a0s + 1 || tokens.kind(a0s) != Some(Kind::Lifetime) || tokens.spelling(a0s) != lt {
        return None;
    }
    if a1e != a1s + 1 || tokens.kind(a1s) != Some(Kind::Ident) || tokens.spelling(a1s) != t {
        return None;
    }
    for (idx, extra) in parsed.extra_type_param_names.iter().enumerate() {
        let (as_, ae) = self_args[2 + idx];
        if ae != as_ + 1 || tokens.kind(as_) != Some(Kind::Ident) || tokens.spelling(as_) != extra {
            return None;
        }
    }

    let mut at = self_close + 1;
    let mut has_maybe_sized = parsed.has_maybe_sized;
    let mut kept_where: Vec<String> = Vec::new();
    if tokens.is_ident(at, "where") {
        let brace = find_brace_open(tokens, at + 1, limit)?;
        for (seg_s, seg_e) in split_top_level(tokens, at + 1, brace, b',') {
            if seg_s >= seg_e {
                continue;
            }
            if tokens.kind(seg_s) == Some(Kind::Ident)
                && tokens.spelling(seg_s) == t
                && tokens.is_punct(seg_s + 1, b':')
            {
                let mut lts = Vec::new();
                parse_bounds(tokens, seg_s + 2, seg_e, &mut lts, &mut has_maybe_sized)?;
            } else {
                let pred = tokens.slice(seg_s, seg_e - 1).trim().to_string();
                if pred.contains(lt.as_str()) {
                    return None;
                }
                kept_where.push(pred);
            }
        }
        at = brace;
    }
    if !has_maybe_sized || tokens.kind(at) != Some(Kind::Open(b'{')) {
        return None;
    }
    let body_open = at;
    let body_close = tokens.partner[body_open];

    let mut body_edits: Vec<(usize, usize, String)> = Vec::new();
    let mut i = body_open + 1;
    while i < body_close {
        if tokens.is_punct(i, b'&')
            && tokens.kind(i + 1) == Some(Kind::Lifetime)
            && tokens.spelling(i + 1) == lt
        {
            let (after_mut, matched_mut) = if tokens.is_ident(i + 2, "mut") {
                (i + 3, true)
            } else {
                (i + 2, false)
            };
            if matched_mut == is_mut
                && tokens.kind(after_mut) == Some(Kind::Ident)
                && tokens.spelling(after_mut) == t
            {
                body_edits.push((
                    tokens.list[i].start,
                    tokens.list[after_mut].end,
                    "__DgP0".to_string(),
                ));
                i = after_mut + 1;
                continue;
            }
            return None;
        }
        if tokens.kind(i) == Some(Kind::Lifetime) && tokens.spelling(i) == lt {
            return None;
        }
        if tokens.kind(i) == Some(Kind::Ident) && tokens.spelling(i) == t {
            let prev_is_where_or_comma =
                i > body_open + 1 && (tokens.is_ident(i - 1, "where") || tokens.is_punct(i - 1, b','));
            let next_is_single_colon =
                tokens.is_punct(i + 1, b':') && !tokens.is_punct(i + 2, b':');
            if prev_is_where_or_comma && next_is_single_colon {
                body_edits.push((tokens.list[i].start, tokens.list[i].end, "__DgP0".to_string()));
                i += 1;
                continue;
            }
            return None;
        }
        i += 1;
    }

    let body_start = tokens.list[body_open].start;
    let body_end = tokens.list[body_close].end;
    let mut body_out = String::with_capacity(body_end - body_start);
    let mut cursor = body_start;
    for (s, e, rep) in body_edits {
        body_out.push_str(&tokens.text[cursor..s]);
        body_out.push_str(&rep);
        cursor = e;
    }
    body_out.push_str(&tokens.text[cursor..body_end]);

    let extra_type_params_stripped = parsed.extra_type_params_stripped?;
    let mut new_gens = vec!["__DgP0".to_string()];
    new_gens.extend(extra_type_params_stripped.iter().cloned());
    let mut new_args = vec!["__DgP0".to_string()];
    new_args.extend(parsed.extra_type_param_names.iter().cloned());
    let where_str = if kept_where.is_empty() {
        String::new()
    } else {
        format!("\nwhere\n    {},\n", kept_where.join(",\n    "))
    };
    let replacement = format!(
        "impl<{}> {wrapper_name}<{}>{where_str} {body_out}",
        new_gens.join(", "),
        new_args.join(", "),
    );
    Some((
        tokens.list[impl_kw].start,
        body_end,
        replacement,
        body_close + 1,
    ))
}

