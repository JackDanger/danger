//! Rewriting generic `Q: ?Sized + Borrow<K>` / `Equivalent<K>` lookup methods and `Index` impls.

use super::{
    find_angle_close, find_brace_open, find_where_before_brace, is_sized_path, skip_attrs,
    split_top_level, Kind, Tokens,
};

/// Rewrites map-lookup forwarding methods and `Index`/`IndexMut` impls of the form
/// `fn get<Q>(&self, key: &Q) -> ... where Key: Borrow<Q>, Q: ?Sized + Ord ... { self.map.get(key) }`
/// to use Rattle's `std::lang::rust::collections::LooseComparable<Key>` query trait so callers can
/// pass `&str`, `&[T]`, or `&Key` directly (matching `std::collections::BTreeMap::get`).
pub(super) fn scan_borrow_queries(tokens: &Tokens, from: usize, to: usize, edits: &mut Vec<(usize, usize, String)>) {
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
    // Require a single type parameter `Q` (optionally with inline bounds) and no lifetimes.
    if tokens.kind(gen_open + 1) != Some(Kind::Ident) {
        return None;
    }
    let q_name = tokens.spelling(gen_open + 1);
    let inline_bounds = if gen_close == gen_open + 2 {
        None
    } else if tokens.is_punct(gen_open + 2, b':') && !tokens.is_path_separator(gen_open + 2) {
        // Ensure there are no top-level commas (i.e. only one generic parameter).
        if split_top_level(tokens, gen_open + 1, gen_close, b',').len() != 1 {
            return None;
        }
        Some((gen_open + 3, gen_close))
    } else {
        return None;
    };
    let params_open = gen_close + 1;
    if tokens.kind(params_open) != Some(Kind::Open(b'(')) {
        return None;
    }
    let params_close = tokens.partner[params_open];
    let params = split_top_level(tokens, params_open + 1, params_close, b',');
    if !(2..=3).contains(&params.len()) {
        return None;
    }
    // Find the unique non-receiver parameter `<ident>: &Q`.
    let mut found_param = None;
    for &(ps, pe) in &params[1..] {
        let ps = skip_attrs(tokens, ps, pe);
        if tokens.kind(ps) == Some(Kind::Ident)
            && tokens.is_punct(ps + 1, b':')
            && tokens.is_punct(ps + 2, b'&')
            && tokens.kind(ps + 3) == Some(Kind::Ident)
            && tokens.spelling(ps + 3) == q_name
            && ps + 4 == pe
        {
            if found_param.is_some() {
                return None;
            }
            found_param = Some((
                tokens.spelling(ps),
                (tokens.list[ps + 2].start, tokens.list[ps + 2].end),
            ));
        }
    }
    let (param_name, amp_span) = found_param?;

    let where_kw = find_where_before_brace(tokens, params_close + 1, limit)?;
    // Ensure `Q` does not appear in the return type.
    for idx in (params_close + 1)..where_kw {
        if tokens.kind(idx) == Some(Kind::Ident) && tokens.spelling(idx) == q_name {
            return None;
        }
    }
    let body_open = find_brace_open(tokens, where_kw + 1, limit)?;
    let body_close = tokens.partner[body_open];
    let (key_ty, is_ord, has_hash, has_phf_hash) =
        parse_borrow_query_bounds(tokens, inline_bounds, where_kw + 1, body_open, q_name)?;

    // Check body: skip `self.inner.*`, and allow `borrow` only in `<ident>.borrow() == <param_name>`,
    // `<param_name>.eq(<ident>.borrow())`, or `let <b_ident>: &<Q> = <expr>.borrow(); if <b_ident> == <param_name>`.
    let mut borrow_eq_edits: Vec<(usize, usize, String)> = Vec::new();
    let mut idx = body_open + 1;
    while idx < body_close {
        if tokens.is_ident(idx, "inner") {
            return None;
        }
        if has_phf_hash
            && tokens.is_ident(idx, "hash")
            && idx >= body_open + 2
            && tokens.is_path_separator(idx - 2)
            && tokens.kind(idx + 1) == Some(Kind::Open(b'('))
        {
            let call_close = tokens.partner[idx + 1];
            let call_args = split_top_level(tokens, idx + 2, call_close, b',');
            if let Some(&(as_, ae)) = call_args.first() {
                if as_ + 1 == ae
                    && tokens.kind(as_) == Some(Kind::Ident)
                    && tokens.spelling(as_) == param_name
                {
                    borrow_eq_edits.push((
                        tokens.list[as_].start,
                        tokens.list[as_].end,
                        format!("&{param_name}"),
                    ));
                    idx = call_close + 1;
                    continue;
                }
            }
        }
        if has_phf_hash
            && tokens.is_ident(idx, "let")
            && idx + 12 < body_close
            && tokens.kind(idx + 1) == Some(Kind::Ident)
            && tokens.is_punct(idx + 2, b':')
            && tokens.is_punct(idx + 3, b'&')
            && tokens.kind(idx + 4) == Some(Kind::Ident)
            && tokens.spelling(idx + 4) == q_name
            && tokens.is_punct(idx + 5, b'=')
        {
            let bind_name = tokens.spelling(idx + 1);
            if let Some(semi) = (idx + 6..body_close).find(|&s| tokens.is_punct(s, b';')) {
                // Expect `<expr>.borrow();` followed by `if <bind_name> == <param_name>`
                if semi >= idx + 10
                    && tokens.is_punct(semi - 4, b'.')
                    && tokens.is_ident(semi - 3, "borrow")
                    && tokens.kind(semi - 2) == Some(Kind::Open(b'('))
                    && tokens.partner[semi - 2] == semi - 1
                    && semi + 5 < body_close
                    && tokens.is_ident(semi + 1, "if")
                    && tokens.kind(semi + 2) == Some(Kind::Ident)
                    && tokens.spelling(semi + 2) == bind_name
                    && tokens.is_punct(semi + 3, b'=')
                    && tokens.is_punct(semi + 4, b'=')
                    && tokens.kind(semi + 5) == Some(Kind::Ident)
                    && tokens.spelling(semi + 5) == param_name
                {
                    let recv_text = tokens.slice(idx + 6, semi - 5).trim();
                    let rep = format!(
                        "if std::lang::rust::collections::LooseEqKey::equivalent(&{param_name}, &{recv_text})"
                    );
                    borrow_eq_edits.push((tokens.list[idx].start, tokens.list[semi + 5].end, rep));
                    idx = semi + 6;
                    continue;
                }
            }
        }
        if has_hash
            && tokens.is_ident(idx, "hash_key")
            && tokens.kind(idx + 1) == Some(Kind::Open(b'('))
        {
            let call_close = tokens.partner[idx + 1];
            let call_args = split_top_level(tokens, idx + 2, call_close, b',');
            if let Some(&(as_, ae)) = call_args.last() {
                if as_ + 1 == ae
                    && tokens.kind(as_) == Some(Kind::Ident)
                    && tokens.spelling(as_) == param_name
                {
                    borrow_eq_edits.push((
                        tokens.list[as_].start,
                        tokens.list[as_].end,
                        format!("&{param_name}"),
                    ));
                    idx = call_close + 1;
                    continue;
                }
            }
        }
        if !is_ord
            && tokens.kind(idx) == Some(Kind::Ident)
            && tokens.spelling(idx) == param_name
            && idx + 8 < body_close
            && tokens.is_punct(idx + 1, b'.')
            && tokens.is_ident(idx + 2, "eq")
            && tokens.kind(idx + 3) == Some(Kind::Open(b'('))
            && tokens.kind(idx + 4) == Some(Kind::Ident)
            && tokens.is_punct(idx + 5, b'.')
            && tokens.is_ident(idx + 6, "borrow")
            && tokens.kind(idx + 7) == Some(Kind::Open(b'('))
            && tokens.partner[idx + 7] == idx + 8
            && tokens.partner[idx + 3] == idx + 9
        {
            let item_ident = tokens.spelling(idx + 4);
            let expr = format!(
                "std::lang::rust::collections::LooseEquivalent::equivalent(&{param_name}, {item_ident})"
            );
            borrow_eq_edits.push((tokens.list[idx].start, tokens.list[idx + 9].end, expr));
            idx += 10;
            continue;
        }
        if tokens.is_ident(idx, "borrow") {
            if idx >= body_open + 3
                && tokens.kind(idx - 2) == Some(Kind::Ident)
                && tokens.is_punct(idx - 1, b'.')
                && tokens.kind(idx + 1) == Some(Kind::Open(b'('))
                && tokens.partner[idx + 1] == idx + 2
                && idx + 5 < body_close
                && tokens.is_punct(idx + 3, b'=')
                && tokens.is_punct(idx + 4, b'=')
                && tokens.kind(idx + 5) == Some(Kind::Ident)
                && tokens.spelling(idx + 5) == param_name
            {
                let item_ident = tokens.spelling(idx - 2);
                let eq_trait = if is_ord {
                    "std::lang::rust::collections::LooseComparable"
                } else {
                    "std::lang::rust::collections::LooseEquivalent"
                };
                let expr = if is_ord {
                    format!("{eq_trait}::compare(&{param_name}, {item_ident}) == core::cmp::Ordering::Equal")
                } else {
                    format!("{eq_trait}::equivalent(&{param_name}, {item_ident})")
                };
                borrow_eq_edits.push((
                    tokens.list[idx - 2].start,
                    tokens.list[idx + 5].end,
                    expr,
                ));
                idx += 6;
                continue;
            }
            if is_ord
                && idx >= body_open + 3
                && tokens.kind(idx - 2) == Some(Kind::Ident)
                && tokens.is_punct(idx - 1, b'.')
                && tokens.kind(idx + 1) == Some(Kind::Open(b'('))
                && tokens.partner[idx + 1] == idx + 2
                && idx + 7 < body_close
                && tokens.is_punct(idx + 3, b'.')
                && tokens.is_ident(idx + 4, "cmp")
                && tokens.kind(idx + 5) == Some(Kind::Open(b'('))
                && tokens.partner[idx + 5] == idx + 7
                && tokens.kind(idx + 6) == Some(Kind::Ident)
                && tokens.spelling(idx + 6) == param_name
            {
                let item_ident = tokens.spelling(idx - 2);
                let expr = format!(
                    "std::lang::rust::collections::LooseComparable::compare(&{param_name}, {item_ident}).reverse()"
                );
                borrow_eq_edits.push((
                    tokens.list[idx - 2].start,
                    tokens.list[idx + 7].end,
                    expr,
                ));
                idx += 8;
                continue;
            }
            return None;
        }
        idx += 1;
    }

    let query_trait = if is_ord {
        "std::lang::rust::collections::LooseComparable"
    } else if has_phf_hash {
        "std::lang::rust::collections::LooseEqKey"
    } else {
        "std::lang::rust::collections::LooseEquivalent"
    };
    let start = tokens.list[fn_kw].start;
    let where_start = tokens.list[where_kw].start;
    let gen_part = if inline_bounds.is_some() {
        format!(
            "{}{}{}",
            &tokens.text[start..tokens.list[gen_open + 1].end],
            &tokens.text[tokens.list[gen_close].start..amp_span.0],
            &tokens.text[amp_span.1..where_start],
        )
    } else {
        format!(
            "{}{}",
            &tokens.text[start..amp_span.0],
            &tokens.text[amp_span.1..where_start],
        )
    };
    let hash_bound = if has_phf_hash && !is_ord {
        " + phf_shared::PhfHash"
    } else if has_hash && !is_ord {
        " + core::hash::Hash"
    } else {
        ""
    };
    if borrow_eq_edits.is_empty() {
        let end = tokens.list[body_open].start;
        let rep = format!(
            "{gen_part}\nwhere\n    {q_name}: {query_trait}<{key_ty}>{hash_bound},\n"
        );
        Some((start, end, rep, body_close + 1))
    } else {
        let end = tokens.list[body_close].end;
        let mut body = String::new();
        let mut cursor = tokens.list[body_open].start;
        for (es, ee, erep) in borrow_eq_edits {
            body.push_str(&tokens.text[cursor..es]);
            body.push_str(&erep);
            cursor = ee;
        }
        body.push_str(&tokens.text[cursor..end]);
        let rep = format!(
            "{gen_part}\nwhere\n    {q_name}: {query_trait}<{key_ty}>{hash_bound},\n{body}"
        );
        Some((start, end, rep, body_close + 1))
    }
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
    let (trait_segs, after_trait) = tokens.path(gen_close + 1)?;
    let last_seg = trait_segs.last().copied()?;
    if !matches!(last_seg, "Index" | "IndexMut") || !tokens.is_punct(after_trait, b'<') {
        return None;
    }
    let t_close = find_angle_close(tokens, after_trait, limit)?;
    if !tokens.is_punct(after_trait + 1, b'&') {
        return None;
    }
    let (ref_lt, q_idx) = if t_close == after_trait + 3
        && tokens.kind(after_trait + 2) == Some(Kind::Ident)
    {
        (None, after_trait + 2)
    } else if t_close == after_trait + 4
        && tokens.kind(after_trait + 2) == Some(Kind::Lifetime)
        && tokens.kind(after_trait + 3) == Some(Kind::Ident)
    {
        (Some(tokens.spelling(after_trait + 2)), after_trait + 3)
    } else {
        return None;
    };
    let q_name = tokens.spelling(q_idx);
    let trait_amp = (tokens.list[after_trait + 1].start, tokens.list[q_idx].start);

    // Find `q_name` in `<...>` and optionally its inline bounds (e.g. `T: ?Sized`).
    let mut inline_bounds = None;
    let mut kept_gens: Vec<String> = Vec::new();
    let mut found_q = false;
    for (gs, ge) in split_top_level(tokens, gen_open + 1, gen_close, b',') {
        if gs >= ge {
            continue;
        }
        if let Some(lt) = ref_lt {
            if gs + 1 == ge && tokens.kind(gs) == Some(Kind::Lifetime) && tokens.spelling(gs) == lt {
                continue;
            }
        }
        if tokens.kind(gs) == Some(Kind::Ident) && tokens.spelling(gs) == q_name {
            found_q = true;
            if gs + 1 < ge && tokens.is_punct(gs + 1, b':') && !tokens.is_path_separator(gs + 1) {
                inline_bounds = Some((gs + 2, ge));
            }
            kept_gens.push(q_name.to_string());
        } else {
            kept_gens.push(tokens.slice(gs, ge - 1).trim().to_string());
        }
    }
    if !found_q {
        return None;
    }

    let where_kw = find_where_before_brace(tokens, t_close + 1, limit)?;
    let body_open = find_brace_open(tokens, where_kw + 1, limit)?;
    let body_close = tokens.partner[body_open];
    let (key_ty, is_ord, _, has_phf_hash) =
        parse_borrow_query_bounds(tokens, inline_bounds, where_kw + 1, body_open, q_name)?;
    if !is_ord && !has_phf_hash {
        return None;
    }

    // Also strip `&` / `&'a` from `fn index(&self, index: &[ 'a ] Q)` / `fn index_mut(...)`.
    let mut param_amp = None;
    for idx in (body_open + 1)..body_close {
        if tokens.is_punct(idx, b':') && tokens.is_punct(idx + 1, b'&') {
            if ref_lt.is_none()
                && tokens.kind(idx + 2) == Some(Kind::Ident)
                && tokens.spelling(idx + 2) == q_name
            {
                param_amp = Some((tokens.list[idx + 1].start, tokens.list[idx + 2].start));
                break;
            }
            if let Some(lt) = ref_lt {
                if tokens.kind(idx + 2) == Some(Kind::Lifetime)
                    && tokens.spelling(idx + 2) == lt
                    && tokens.kind(idx + 3) == Some(Kind::Ident)
                    && tokens.spelling(idx + 3) == q_name
                {
                    param_amp = Some((tokens.list[idx + 1].start, tokens.list[idx + 3].start));
                    break;
                }
            }
        }
    }
    let param_amp = param_amp?;

    let start = tokens.list[impl_kw].start;
    let end = tokens.list[body_close].end;
    let where_start = tokens.list[where_kw].start;
    let body_start = tokens.list[body_open].start;
    let bound = if has_phf_hash {
        format!("std::lang::rust::collections::LooseEqKey<{key_ty}> + phf_shared::PhfHash")
    } else {
        format!("std::lang::rust::collections::LooseComparable<{key_ty}>")
    };
    let gen_str = kept_gens.join(", ");
    let rep = format!(
        "impl<{gen_str}>{}{}\nwhere\n    {q_name}: {bound},\n{}{}",
        &tokens.text[tokens.list[gen_close].end..trait_amp.0],
        &tokens.text[trait_amp.1..where_start],
        &tokens.text[body_start..param_amp.0],
        &tokens.text[param_amp.1..end],
    );
    Some((start, end, rep, body_close + 1))
}

fn parse_borrow_query_bounds(
    tokens: &Tokens,
    inline_bounds: Option<(usize, usize)>,
    from: usize,
    to: usize,
    q_name: &str,
) -> Option<(String, bool, bool, bool)> {
    let mut key_ty: Option<String> = None;
    let mut has_ord = false;
    let mut has_eq = false;
    let mut has_hash = false;
    let mut has_phf_hash = false;
    let mut has_maybe_sized = false;
    if let Some((is, ie)) = inline_bounds {
        for (bs, be) in split_top_level(tokens, is, ie, b'+') {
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
                    Some("Eq") => has_eq = true,
                    Some("Hash") => has_hash = true,
                    Some("PhfHash") => has_phf_hash = true,
                    Some("PartialEq" | "PartialOrd") => {}
                    _ => return None,
                }
            } else {
                return None;
            }
        }
    }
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
                        Some("Eq") => has_eq = true,
                        Some("Hash") => has_hash = true,
                        Some("PhfHash") => has_phf_hash = true,
                        Some("PartialEq" | "PartialOrd") => {}
                        _ => return None,
                    }
                } else {
                    return None;
                }
            }
        } else {
            // Expect `<Key>: [core::borrow::|std::borrow::]Borrow<Q>` or `PhfBorrow<Q>`.
            let (segs, after) = tokens.path(colon + 1)?;
            if !matches!(segs.last().copied(), Some("Borrow" | "PhfBorrow"))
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
    if has_maybe_sized && (has_ord || has_eq) {
        Some((key_ty?, has_ord, has_hash, has_phf_hash))
    } else {
        None
    }
}

pub(super) fn scan_equivalent_queries(
    tokens: &Tokens,
    from: usize,
    to: usize,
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
            scan_equivalent_queries(tokens, index + 3, close, edits);
            index = close + 1;
            continue;
        }
        if tokens.is_ident(index, "impl") {
            if let Some(next) = try_rewrite_index_equivalent_impl(tokens, index, to, edits) {
                index = next;
                continue;
            }
            if let Some(open) = find_brace_open(tokens, index + 1, to) {
                let close = tokens.partner[open];
                scan_equivalent_queries(tokens, open + 1, close, edits);
                index = close + 1;
                continue;
            }
        }
        if tokens.is_ident(index, "trait") {
            if let Some(open) = find_brace_open(tokens, index + 1, to) {
                let close = tokens.partner[open];
                scan_equivalent_queries(tokens, open + 1, close, edits);
                index = close + 1;
                continue;
            }
        }
        if tokens.is_ident(index, "fn") {
            if let Some(next) = try_rewrite_equivalent_fn(tokens, index, to, edits) {
                index = next;
                continue;
            }
        }
        index += 1;
    }
}

fn parse_equivalent_bound_list(
    tokens: &Tokens,
    from: usize,
    to: usize,
) -> Option<(String, bool, bool)> {
    let mut key_ty: Option<String> = None;
    let mut has_maybe_sized = false;
    let mut has_hash = false;
    for (bs, be) in split_top_level(tokens, from, to, b'+') {
        if bs >= be {
            continue;
        }
        if tokens.is_punct(bs, b'?') && is_sized_path(tokens, bs + 1, be) {
            has_maybe_sized = true;
            continue;
        }
        let (segs, after) = tokens.path(bs)?;
        match segs.last().copied() {
            Some("Hash") if after == be => has_hash = true,
            Some("Equivalent") if tokens.is_punct(after, b'<') => {
                let close = find_angle_close(tokens, after, be)?;
                if close + 1 != be || close <= after + 1 {
                    return None;
                }
                key_ty = Some(tokens.slice(after + 1, close - 1).trim().to_string());
            }
            _ => return None,
        }
    }
    Some((key_ty?, has_maybe_sized, has_hash))
}

fn find_where_clause_for_ident(
    tokens: &Tokens,
    from: usize,
    to: usize,
    ident: &str,
) -> Option<(usize, usize)> {
    for (s, e) in split_top_level(tokens, from, to, b',') {
        if s + 2 >= e {
            continue;
        }
        if tokens.kind(s) == Some(Kind::Ident)
            && tokens.spelling(s) == ident
            && tokens.is_punct(s + 1, b':')
            && !tokens.is_path_separator(s + 1)
        {
            return Some((s + 2, e));
        }
    }
    None
}

fn try_rewrite_index_equivalent_impl(
    tokens: &Tokens,
    impl_kw: usize,
    limit: usize,
    edits: &mut Vec<(usize, usize, String)>,
) -> Option<usize> {
    let gen_open = impl_kw + 1;
    if !tokens.is_punct(gen_open, b'<') {
        return None;
    }
    let gen_close = find_angle_close(tokens, gen_open, limit)?;
    let (trait_segs, after_trait) = tokens.path(gen_close + 1)?;
    let last_seg = trait_segs.last().copied()?;
    if !matches!(last_seg, "Index" | "IndexMut") || !tokens.is_punct(after_trait, b'<') {
        return None;
    }
    let t_close = find_angle_close(tokens, after_trait, limit)?;
    if !tokens.is_punct(after_trait + 1, b'&') {
        return None;
    }
    let q_idx = if t_close == after_trait + 3 && tokens.kind(after_trait + 2) == Some(Kind::Ident) {
        after_trait + 2
    } else {
        return None;
    };
    let q_name = tokens.spelling(q_idx);
    let mut inline_colon_span: Option<(usize, usize)> = None;
    let mut inline_maybe_sized = false;
    let mut found_q = false;
    for (gs, ge) in split_top_level(tokens, gen_open + 1, gen_close, b',') {
        if gs < ge && tokens.kind(gs) == Some(Kind::Ident) && tokens.spelling(gs) == q_name {
            found_q = true;
            if gs + 1 < ge && tokens.is_punct(gs + 1, b':') && !tokens.is_path_separator(gs + 1) {
                let mut ok = true;
                for (bs, be) in split_top_level(tokens, gs + 2, ge, b'+') {
                    if tokens.is_punct(bs, b'?') && is_sized_path(tokens, bs + 1, be) {
                        inline_maybe_sized = true;
                    } else {
                        ok = false;
                    }
                }
                if !ok {
                    return None;
                }
                inline_colon_span = Some((tokens.list[gs + 1].start, tokens.list[ge - 1].end));
            }
            break;
        }
    }
    if !found_q {
        return None;
    }

    let where_kw = find_where_before_brace(tokens, t_close + 1, limit)?;
    let body_open = find_brace_open(tokens, where_kw + 1, limit)?;
    let body_close = tokens.partner[body_open];
    let (wb_s, wb_e) = find_where_clause_for_ident(tokens, where_kw + 1, body_open, q_name)?;
    let (key_ty, where_maybe_sized, has_hash) = parse_equivalent_bound_list(tokens, wb_s, wb_e)?;
    if !(inline_maybe_sized || where_maybe_sized) || !has_hash {
        return None;
    }

    let mut param_amp = None;
    for idx in (body_open + 1)..body_close {
        if tokens.is_punct(idx, b':')
            && tokens.is_punct(idx + 1, b'&')
            && tokens.kind(idx + 2) == Some(Kind::Ident)
            && tokens.spelling(idx + 2) == q_name
        {
            param_amp = Some((tokens.list[idx + 1].start, tokens.list[idx + 2].end));
            break;
        }
    }
    let param_amp = param_amp?;

    // Find `for <SelfTy>` between `t_close + 1` and `where_kw`.
    let for_kw = (t_close + 1..where_kw).find(|&i| tokens.is_ident(i, "for"))?;
    let self_ty_str = tokens.slice(for_kw + 1, where_kw - 1).trim().to_string();
    let trait_path_str = tokens.slice(gen_close + 1, after_trait - 1).trim().to_string();

    // Collect generic params excluding `q_name`, and extra `where` clauses excluding `q_name`.
    let mut companion_gens = vec!["'__dg_str".to_string()];
    for (gs, ge) in split_top_level(tokens, gen_open + 1, gen_close, b',') {
        if gs >= ge {
            continue;
        }
        if tokens.kind(gs) == Some(Kind::Ident) && tokens.spelling(gs) == q_name {
            continue;
        }
        companion_gens.push(tokens.slice(gs, ge - 1).trim().to_string());
    }
    let mut extra_where = Vec::new();
    for (ws, we) in split_top_level(tokens, where_kw + 1, body_open, b',') {
        if ws >= we {
            continue;
        }
        if tokens.kind(ws) == Some(Kind::Ident) && tokens.spelling(ws) == q_name {
            continue;
        }
        extra_where.push(tokens.slice(ws, we - 1).trim().to_string());
    }
    let companion_where = if extra_where.is_empty() {
        format!("&'__dg_str str: std::lang::rust::collections::LooseEqKey<{key_ty}>")
    } else {
        format!(
            "&'__dg_str str: std::lang::rust::collections::LooseEqKey<{key_ty}>, {}",
            extra_where.join(", ")
        )
    };
    let companion_body = format!(
        "{}&'__dg_str str{}",
        &tokens.text[tokens.list[body_open].start..param_amp.0],
        &tokens.text[param_amp.1..tokens.list[body_close].end],
    );
    let companion = format!(
        "\nimpl<{}> {trait_path_str}<&'__dg_str str> for {self_ty_str}\nwhere\n    {companion_where},\n{companion_body}\n",
        companion_gens.join(", "),
    );

    if let Some((cs, ce)) = inline_colon_span {
        edits.push((cs, ce, String::new()));
    }
    edits.push((
        tokens.list[wb_s].start,
        tokens.list[wb_e - 1].end,
        format!("core::cmp::Eq + core::hash::Hash, {key_ty}: core::borrow::Borrow<{q_name}>"),
    ));
    let end_pos = tokens.list[body_close].end;
    edits.push((end_pos, end_pos, companion));
    Some(body_close + 1)
}

fn try_rewrite_equivalent_fn(
    tokens: &Tokens,
    fn_kw: usize,
    limit: usize,
    edits: &mut Vec<(usize, usize, String)>,
) -> Option<usize> {
    if tokens.kind(fn_kw + 1) != Some(Kind::Ident) || !tokens.is_punct(fn_kw + 2, b'<') {
        return None;
    }
    let gen_open = fn_kw + 2;
    let gen_close = find_angle_close(tokens, gen_open, limit)?;
    if tokens.kind(gen_close + 1) != Some(Kind::Open(b'(')) {
        return None;
    }
    let params_open = gen_close + 1;
    let params_close = tokens.partner[params_open];

    // Find the end of the signature (`{` or `;`).
    let mut sig_end = params_close + 1;
    let mut where_kw = None;
    while sig_end < limit {
        if tokens.is_ident(sig_end, "where") && where_kw.is_none() {
            where_kw = Some(sig_end);
            sig_end += 1;
            continue;
        }
        if tokens.kind(sig_end) == Some(Kind::Open(b'{')) || tokens.is_punct(sig_end, b';') {
            break;
        }
        if matches!(tokens.kind(sig_end), Some(Kind::Open(_))) {
            sig_end = tokens.partner[sig_end] + 1;
        } else {
            sig_end += 1;
        }
    }
    if sig_end >= limit {
        return None;
    }
    let has_body = tokens.kind(sig_end) == Some(Kind::Open(b'{'));

    struct EquivalentMatch<'a> {
        q_name: &'a str,
        key_ty: String,
        has_hash: bool,
        bound_span: (usize, usize),
        drop_inline_span: Option<(usize, usize)>,
    }

    // Find a generic param `Q` with `?Sized` and `Equivalent<KeyTy>` either inline or in `where`.
    let mut matched: Option<EquivalentMatch<'_>> = None;
    for (gs, ge) in split_top_level(tokens, gen_open + 1, gen_close, b',') {
        if gs >= ge || tokens.kind(gs) != Some(Kind::Ident) {
            continue;
        }
        let cand = tokens.spelling(gs);
        if gs + 2 < ge && tokens.is_punct(gs + 1, b':') && !tokens.is_path_separator(gs + 1) {
            if let Some((key_ty, has_maybe_sized, has_hash)) =
                parse_equivalent_bound_list(tokens, gs + 2, ge)
            {
                if has_maybe_sized {
                    matched = Some(EquivalentMatch {
                        q_name: cand,
                        key_ty,
                        has_hash,
                        bound_span: (tokens.list[gs + 2].start, tokens.list[ge - 1].end),
                        drop_inline_span: None,
                    });
                    break;
                }
            }
            // Check inline `?Sized` combined with `where Q: ... + Equivalent<K>`.
            if let Some(wk) = where_kw {
                if let Some((wb_s, wb_e)) =
                    find_where_clause_for_ident(tokens, wk + 1, sig_end, cand)
                {
                    let mut inline_only_sized = true;
                    let mut saw_sized = false;
                    for (bs, be) in split_top_level(tokens, gs + 2, ge, b'+') {
                        if tokens.is_punct(bs, b'?') && is_sized_path(tokens, bs + 1, be) {
                            saw_sized = true;
                        } else {
                            inline_only_sized = false;
                        }
                    }
                    if inline_only_sized && saw_sized {
                        if let Some((key_ty, _, has_hash)) =
                            parse_equivalent_bound_list(tokens, wb_s, wb_e)
                        {
                            matched = Some(EquivalentMatch {
                                q_name: cand,
                                key_ty,
                                has_hash,
                                bound_span: (tokens.list[wb_s].start, tokens.list[wb_e - 1].end),
                                drop_inline_span: Some((
                                    tokens.list[gs + 1].start,
                                    tokens.list[ge - 1].end,
                                )),
                            });
                            break;
                        }
                    }
                }
            }
        } else if let Some(wk) = where_kw {
            if let Some((wb_s, wb_e)) = find_where_clause_for_ident(tokens, wk + 1, sig_end, cand) {
                if let Some((key_ty, has_maybe_sized, has_hash)) =
                    parse_equivalent_bound_list(tokens, wb_s, wb_e)
                {
                    if has_maybe_sized {
                        matched = Some(EquivalentMatch {
                            q_name: cand,
                            key_ty,
                            has_hash,
                            bound_span: (tokens.list[wb_s].start, tokens.list[wb_e - 1].end),
                            drop_inline_span: None,
                        });
                        break;
                    }
                }
            }
        }
    }
    let EquivalentMatch {
        q_name,
        key_ty,
        has_hash,
        bound_span,
        drop_inline_span,
    } = matched?;

    // Find parameter `param: &[ 'lt ] Q` or `param: [&Q; N]`.
    let mut found_param = None;
    for (ps, pe) in split_top_level(tokens, params_open + 1, params_close, b',') {
        if ps + 3 >= pe {
            continue;
        }
        let name_idx = if tokens.is_ident(ps, "mut") { ps + 1 } else { ps };
        if name_idx + 3 <= pe
            && tokens.kind(name_idx) == Some(Kind::Ident)
            && tokens.is_punct(name_idx + 1, b':')
        {
            if tokens.is_punct(name_idx + 2, b'&') {
                let q_pos = if name_idx + 4 == pe
                    && tokens.kind(name_idx + 3) == Some(Kind::Ident)
                    && tokens.spelling(name_idx + 3) == q_name
                {
                    name_idx + 3
                } else if name_idx + 5 == pe
                    && tokens.kind(name_idx + 3) == Some(Kind::Lifetime)
                    && tokens.kind(name_idx + 4) == Some(Kind::Ident)
                    && tokens.spelling(name_idx + 4) == q_name
                {
                    name_idx + 4
                } else {
                    continue;
                };
                if found_param.is_some() {
                    return None;
                }
                found_param = Some((
                    tokens.spelling(name_idx),
                    (tokens.list[name_idx + 2].start, tokens.list[q_pos].start),
                ));
            } else if tokens.kind(name_idx + 2) == Some(Kind::Open(b'['))
                && tokens.partner[name_idx + 2] + 1 == pe
                && tokens.is_punct(name_idx + 3, b'&')
                && tokens.kind(name_idx + 4) == Some(Kind::Ident)
                && tokens.spelling(name_idx + 4) == q_name
                && tokens.is_punct(name_idx + 5, b';')
            {
                if found_param.is_some() {
                    return None;
                }
                found_param = Some((
                    tokens.spelling(name_idx),
                    (tokens.list[name_idx + 3].start, tokens.list[name_idx + 4].start),
                ));
            }
        }
    }
    let (param_name, amp_span) = found_param?;

    // If the return type uses `'_` and `param: &Q` was the only reference parameter,
    // stripping `&` would leave `'_` with no input lifetime to elide from.
    let ret_end = where_kw.unwrap_or(sig_end);
    let ret_has_elided_lt = (params_close + 1..ret_end)
        .any(|idx| tokens.kind(idx) == Some(Kind::Lifetime) && tokens.spelling(idx) == "'_");
    if ret_has_elided_lt {
        let mut other_refs = 0usize;
        for idx in (params_open + 1)..params_close {
            if tokens.is_punct(idx, b'&') {
                other_refs += 1;
            }
        }
        if other_refs <= 1 {
            return None;
        }
    }

    let mut local_edits: Vec<(usize, usize, String)> = Vec::new();
    let next_idx = if has_body {
        let body_close = tokens.partner[sig_end];
        let mut idx = sig_end + 1;
        while idx < body_close {
            // Skip functions that pass `Q` in turbofish like `make_hash::<Q, S>(...)` (e.g. hashbrown).
            if tokens.is_path_separator(idx)
                && idx + 3 < body_close
                && tokens.is_punct(idx + 2, b'<')
                && tokens.kind(idx + 3) == Some(Kind::Ident)
                && tokens.spelling(idx + 3) == q_name
            {
                return None;
            }
            // `Q::equivalent(param, ...)` -> `std::lang::rust::collections::LooseEqKey::equivalent(&param, ...)`
            if tokens.kind(idx) == Some(Kind::Ident)
                && tokens.spelling(idx) == q_name
                && idx + 6 < body_close
                && tokens.is_path_separator(idx + 1)
                && tokens.is_ident(idx + 3, "equivalent")
                && tokens.kind(idx + 4) == Some(Kind::Open(b'('))
                && tokens.kind(idx + 5) == Some(Kind::Ident)
                && tokens.spelling(idx + 5) == param_name
            {
                local_edits.push((
                    tokens.list[idx].start,
                    tokens.list[idx + 5].end,
                    format!("std::lang::rust::collections::LooseEqKey::equivalent(&{param_name}"),
                ));
                idx += 6;
                continue;
            }
            // `param.equivalent(arg)` -> `std::lang::rust::collections::LooseEqKey::equivalent(&param, arg)`
            if tokens.kind(idx) == Some(Kind::Ident)
                && tokens.spelling(idx) == param_name
                && idx + 4 < body_close
                && tokens.is_punct(idx + 1, b'.')
                && tokens.is_ident(idx + 2, "equivalent")
                && tokens.kind(idx + 3) == Some(Kind::Open(b'('))
            {
                local_edits.push((
                    tokens.list[idx].start,
                    tokens.list[idx + 3].end,
                    format!("std::lang::rust::collections::LooseEqKey::equivalent(&{param_name}, "),
                ));
                idx += 4;
                continue;
            }
            // `.hash(param)` or `.hash_one(param)` -> `.hash(&param)`
            if has_hash
                && tokens.is_punct(idx, b'.')
                && idx + 4 < body_close
                && (tokens.is_ident(idx + 1, "hash") || tokens.is_ident(idx + 1, "hash_one"))
                && tokens.kind(idx + 2) == Some(Kind::Open(b'('))
                && tokens.partner[idx + 2] == idx + 4
                && tokens.kind(idx + 3) == Some(Kind::Ident)
                && tokens.spelling(idx + 3) == param_name
            {
                local_edits.push((
                    tokens.list[idx + 3].start,
                    tokens.list[idx + 3].end,
                    format!("&{param_name}"),
                ));
                idx += 5;
                continue;
            }
            idx += 1;
        }
        body_close + 1
    } else {
        sig_end + 1
    };

    if let Some((ds, de)) = drop_inline_span {
        edits.push((ds, de, String::new()));
    }
    edits.push((amp_span.0, amp_span.1, String::new()));
    let bound_rep = if has_hash {
        format!("std::lang::rust::collections::LooseEqKey<{key_ty}> + core::hash::Hash")
    } else {
        format!("std::lang::rust::collections::LooseEqKey<{key_ty}>")
    };
    edits.push((bound_span.0, bound_span.1, bound_rep));
    edits.extend(local_edits);
    Some(next_idx)
}

