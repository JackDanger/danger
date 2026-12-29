//! Rewriting `Box<Self>`, `Box<dyn Trait>`, `Pin<Box<dyn ...>>`, `Cow`, `?Sized` trait params, and `fmt::Arguments`.

use std::collections::HashSet;

use super::{find_angle_close, find_brace_open, Kind, Tokens};

/// Rewrites calls inside `fn ...(mut self: Box<Self>, ...)` that simultaneously borrow
/// `&mut self.<f1>` and another field `self.<f2>` so Rattle's borrow checker sees disjoint
/// fields through `&mut *self` rather than overlapping `Deref`/`DerefMut` calls on `Box`.
pub(super) fn scan_box_self_disjoint_borrows(tokens: &Tokens, edits: &mut Vec<(usize, usize, String)>) {
    let mut i = 0;
    while i < tokens.len() {
        if !tokens.is_ident(i, "fn") {
            i += 1;
            continue;
        }
        let Some(params_open) = (i + 1..tokens.len()).find(|&k| {
            tokens.kind(k) == Some(Kind::Open(b'('))
                || tokens.kind(k) == Some(Kind::Open(b'{'))
                || tokens.is_punct(k, b';')
        }) else {
            break;
        };
        if tokens.kind(params_open) != Some(Kind::Open(b'(')) {
            i = params_open + 1;
            continue;
        }
        let params_close = tokens.partner[params_open];
        let has_mut_box_self = (params_open + 1..params_close).any(|k| {
            tokens.is_ident(k, "mut")
                && tokens.is_ident(k + 1, "self")
                && tokens.is_punct(k + 2, b':')
                && tokens.is_ident(k + 3, "Box")
                && tokens.is_punct(k + 4, b'<')
                && tokens.is_ident(k + 5, "Self")
                && tokens.is_punct(k + 6, b'>')
        });
        if !has_mut_box_self {
            i = params_close + 1;
            continue;
        }
        let Some(body_open) = find_brace_open(tokens, params_close + 1, tokens.len()) else {
            i = params_close + 1;
            continue;
        };
        let body_close = tokens.partner[body_open];
        // Scan top-level and nested function calls inside the body.
        let mut k = body_open + 1;
        while k < body_close {
            if tokens.kind(k) == Some(Kind::Ident)
                && k + 1 < body_close
                && tokens.kind(k + 1) == Some(Kind::Open(b'('))
                && (k == body_open + 1 || !tokens.is_punct(k - 1, b'.'))
            {
                let call_open = k + 1;
                let call_close = tokens.partner[call_open];
                let mut has_mut_field = false;
                let mut field_count = 0usize;
                let mut bare_self = false;
                let mut self_positions: Vec<usize> = Vec::new();
                let mut j = call_open + 1;
                while j < call_close {
                    if tokens.is_ident(j, "self") {
                        if j + 2 < call_close
                            && tokens.is_punct(j + 1, b'.')
                            && tokens.kind(j + 2) == Some(Kind::Ident)
                        {
                            field_count += 1;
                            if j >= call_open + 2
                                && tokens.is_punct(j - 2, b'&')
                                && tokens.is_ident(j - 1, "mut")
                            {
                                has_mut_field = true;
                            }
                            self_positions.push(j);
                        } else {
                            bare_self = true;
                        }
                    }
                    j += 1;
                }
                if has_mut_field && field_count >= 2 && !bare_self {
                    let call_start = tokens.list[k].start;
                    let call_end = tokens.list[call_close].end;
                    let mut rewritten_call = String::new();
                    let mut cursor = call_start;
                    for pos in self_positions {
                        rewritten_call.push_str(&tokens.text[cursor..tokens.list[pos].start]);
                        rewritten_call.push_str("__dg_self");
                        cursor = tokens.list[pos].end;
                    }
                    rewritten_call.push_str(&tokens.text[cursor..call_end]);
                    edits.push((
                        call_start,
                        call_end,
                        format!("{{ let __dg_self = &mut *self; {rewritten_call} }}"),
                    ));
                    k = call_close + 1;
                    continue;
                }
            }
            k += 1;
        }
        i = body_close + 1;
    }
}

/// When a crate writes `impl<T: ?Sized + Trait> Trait for Box<T> { ... }` (or `T: Trait + ?Sized`),
/// emit a companion `impl<'__dg> Trait for Box<dyn Trait + '__dg>` since Rattle represents
/// `Box<dyn Trait>` as `BoxDyn<D>` rather than `Box<T>`.
pub(super) fn scan_box_dyn_forwarding_impls(
    tokens: &Tokens,
    text: &str,
    edits: &mut Vec<(usize, usize, String)>,
) {
    let mut i = 0;
    while i + 14 < tokens.len() {
        if !tokens.is_ident(i, "impl") || !tokens.is_punct(i + 1, b'<') {
            i += 1;
            continue;
        }
        let Some(gen_close) = find_angle_close(tokens, i + 1, tokens.len()) else {
            i += 1;
            continue;
        };
        if tokens.kind(i + 2) != Some(Kind::Ident) || !tokens.is_punct(i + 3, b':') {
            i += 1;
            continue;
        }
        let param = tokens.slice(i + 2, i + 2);
        let trait_pos = gen_close + 1;
        if trait_pos + 6 >= tokens.len()
            || tokens.kind(trait_pos) != Some(Kind::Ident)
            || !tokens.is_ident(trait_pos + 1, "for")
            || !tokens.is_ident(trait_pos + 2, "Box")
            || !tokens.is_punct(trait_pos + 3, b'<')
            || !tokens.is_ident(trait_pos + 4, param)
            || !tokens.is_punct(trait_pos + 5, b'>')
            || tokens.kind(trait_pos + 6) != Some(Kind::Open(b'{'))
        {
            i += 1;
            continue;
        }
        let trait_name = tokens.slice(trait_pos, trait_pos);
        let bounds_text = tokens.text[tokens.list[i + 4].start..tokens.list[gen_close].start].trim();
        let matches_bounds = bounds_text == format!("?Sized + {trait_name}")
            || bounds_text == format!("{trait_name} + ?Sized");
        let body_open = trait_pos + 6;
        let body_close = tokens.partner[body_open];
        if !matches_bounds
            || text.contains(&format!("for Box<dyn {trait_name}"))
            || text.contains(&format!("trait {trait_name}:"))
        {
            i = body_close + 1;
            continue;
        }
        let mut assoc_names: Vec<String> = Vec::new();
        let mut k = body_open + 1;
        while k + 4 < body_close {
            if tokens.is_ident(k, "type")
                && tokens.kind(k + 1) == Some(Kind::Ident)
                && tokens.is_punct(k + 2, b'=')
            {
                let name = tokens.slice(k + 1, k + 1).to_string();
                if let Some(semi) = (k + 3..body_close).find(|&s| tokens.is_punct(s, b';')) {
                    let rhs = tokens.text[tokens.list[k + 3].start..tokens.list[semi].start].trim();
                    if rhs == format!("{param}::{name}") && !assoc_names.contains(&name) {
                        assoc_names.push(name);
                    }
                    k = semi + 1;
                    continue;
                }
            }
            k += 1;
        }
        let raw_body = &tokens.text[tokens.list[body_open].end..tokens.list[body_close].start];
        let rewritten_body = rewrite_box_dyn_forwarding_body(raw_body, param, &assoc_names);
        let param_remains = Tokens::lex(&rewritten_body)
            .map(|body_tokens| (0..body_tokens.len()).any(|k| body_tokens.is_ident(k, param)))
            .unwrap_or(true);
        if !param_remains {
            let impl_head = if i > 0 && tokens.is_ident(i - 1, "unsafe") {
                i - 1
            } else {
                i
            };
            let unsafe_kw = if impl_head < i { "unsafe " } else { "" };
            let mut attr_start = impl_head;
            while attr_start >= 2 && tokens.kind(attr_start - 1) == Some(Kind::Close(b'[')) {
                let open = tokens.partner[attr_start - 1];
                if open > 0 && tokens.is_punct(open - 1, b'#') {
                    attr_start = open - 1;
                } else {
                    break;
                }
            }
            let mut cfg_prefix = String::new();
            let mut a = attr_start;
            while a < impl_head {
                if tokens.is_punct(a, b'#') && tokens.kind(a + 1) == Some(Kind::Open(b'[')) {
                    let close = tokens.partner[a + 1];
                    if tokens.is_ident(a + 2, "cfg") {
                        cfg_prefix.push_str(&tokens.text[tokens.list[a].start..tokens.list[close].end]);
                        cfg_prefix.push('\n');
                    }
                    a = close + 1;
                } else {
                    break;
                }
            }
            let mut gen_params = String::from("'__dg");
            let mut dyn_args = String::new();
            if !assoc_names.is_empty() {
                dyn_args.push('<');
                for (idx, assoc) in assoc_names.iter().enumerate() {
                    if idx > 0 {
                        dyn_args.push_str(", ");
                    }
                    gen_params.push_str(&format!(", __Dg{assoc}"));
                    dyn_args.push_str(&format!("{assoc} = __Dg{assoc}"));
                }
                dyn_args.push('>');
            }
            let companion = format!(
                "\n\n{cfg_prefix}{unsafe_kw}impl<{gen_params}> {trait_name} for Box<dyn {trait_name}{dyn_args} + '__dg> {{{rewritten_body}}}\n\n{cfg_prefix}{unsafe_kw}impl<{gen_params}> {trait_name} for Box<dyn {trait_name}{dyn_args} + core::marker::Send + '__dg> {{{rewritten_body}}}\n\n{cfg_prefix}{unsafe_kw}impl<{gen_params}> {trait_name} for Box<dyn {trait_name}{dyn_args} + core::marker::Send + core::marker::Sync + '__dg> {{{rewritten_body}}}"
            );
            let insert_at = tokens.list[body_close].end;
            edits.push((insert_at, insert_at, companion));
        }
        i = body_close + 1;
    }
}

fn rewrite_box_dyn_forwarding_body(body: &str, param: &str, assoc_names: &[String]) -> String {
    let prefix = format!("{param}::");
    let mut out = String::with_capacity(body.len());
    let mut rest = body;
    while let Some(pos) = rest.find(&prefix) {
        out.push_str(&rest[..pos]);
        let after = &rest[pos + prefix.len()..];
        let name_len = after
            .bytes()
            .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
            .count();
        let member = &after[..name_len];
        let tail = &after[name_len..];
        if !member.is_empty() && assoc_names.iter().any(|a| a == member) {
            out.push_str(&format!("__Dg{member}"));
            rest = tail;
            continue;
        }
        if !member.is_empty() && tail.starts_with("(*self") {
            let after_recv = &tail["(*self".len()..];
            if let Some(after_comma) = after_recv.strip_prefix(',') {
                out.push_str(&format!("(*self).{member}("));
                rest = after_comma.trim_start();
                continue;
            } else if after_recv.starts_with(')') {
                out.push_str(&format!("(*self).{member}("));
                rest = after_recv;
                continue;
            }
        } else if !member.is_empty() && tail.starts_with("(self") {
            let after_recv = &tail["(self".len()..];
            if let Some(after_comma) = after_recv.strip_prefix(',') {
                out.push_str(&format!("self.{member}("));
                rest = after_comma.trim_start();
                continue;
            } else if after_recv.starts_with(')') {
                out.push_str(&format!("self.{member}("));
                rest = after_recv;
                continue;
            }
        }
        out.push_str(&prefix);
        rest = after;
    }
    out.push_str(rest);
    out
}

/// When a crate writes `impl<D, B> From<Cow<'lt, B>> for Target where ..., B: ToOwned + ?Sized`,
/// emit companion impls for `Cow<'lt, str>` and `Cow<'lt, [u8]>` since Rattle represents those as
/// `CowStr` / `CowSlice` rather than `Cow<&B, B::Owned>`.
pub(super) fn scan_cow_unsized_from_impls(
    tokens: &Tokens,
    text: &str,
    edits: &mut Vec<(usize, usize, String)>,
) {
    let mut i = 0;
    while i + 16 < tokens.len() {
        if !tokens.is_ident(i, "impl") || !tokens.is_punct(i + 1, b'<') {
            i += 1;
            continue;
        }
        let Some(gen_close) = find_angle_close(tokens, i + 1, tokens.len()) else {
            i += 1;
            continue;
        };
        if gen_close != i + 5
            || tokens.kind(i + 2) != Some(Kind::Ident)
            || !tokens.is_punct(i + 3, b',')
            || tokens.kind(i + 4) != Some(Kind::Ident)
        {
            i += 1;
            continue;
        }
        let d_param = tokens.slice(i + 2, i + 2);
        let b_param = tokens.slice(i + 4, i + 4);
        let p = gen_close + 1;
        if p + 10 >= tokens.len()
            || !tokens.is_ident(p, "From")
            || !tokens.is_punct(p + 1, b'<')
            || !tokens.is_ident(p + 2, "Cow")
            || !tokens.is_punct(p + 3, b'<')
            || tokens.kind(p + 4) != Some(Kind::Lifetime)
            || !tokens.is_punct(p + 5, b',')
            || !tokens.is_ident(p + 6, b_param)
            || !tokens.is_punct(p + 7, b'>')
            || !tokens.is_punct(p + 8, b'>')
            || !tokens.is_ident(p + 9, "for")
        {
            i += 1;
            continue;
        }
        let lt = tokens.slice(p + 4, p + 4);
        let target_start = p + 10;
        let Some(where_kw) = (target_start..tokens.len().min(target_start + 16))
            .find(|&k| tokens.is_ident(k, "where"))
        else {
            i += 1;
            continue;
        };
        let Some(body_open) = (where_kw + 1..tokens.len().min(where_kw + 48))
            .find(|&k| tokens.kind(k) == Some(Kind::Open(b'{')))
        else {
            i += 1;
            continue;
        };
        let body_close = tokens.partner[body_open];
        let target_ty = tokens.text[tokens.list[target_start].start..tokens.list[where_kw].start].trim();
        let where_text = tokens.text[tokens.list[where_kw + 1].start..tokens.list[body_open].start].trim();
        let b_clause_a = format!("{b_param}: ToOwned + ?Sized");
        let b_clause_b = format!("{b_param}: ?Sized + ToOwned");
        if (!where_text.contains(&b_clause_a) && !where_text.contains(&b_clause_b))
            || text.contains(&format!("From<Cow<{lt}, str>> for {target_ty}"))
            || text.contains(&format!("From<Cow<{lt}, [u8]>> for {target_ty}"))
        {
            i = body_close + 1;
            continue;
        }
        let cleaned_where = where_text
            .replace(&format!("{b_clause_a},"), "")
            .replace(&format!("{b_clause_b},"), "")
            .replace(&b_clause_a, "")
            .replace(&b_clause_b, "");
        let cleaned_where = cleaned_where.trim().trim_end_matches(',').trim();
        let raw_body = &tokens.text[tokens.list[body_open].end..tokens.list[body_close].start];
        let mut companion = String::new();
        for (unsized_ty, owned_ty) in [("str", "String"), ("[u8]", "Vec<u8>")] {
            let w = cleaned_where
                .replace(&format!("&{lt} {b_param}"), &format!("&{lt} {unsized_ty}"))
                .replace(&format!("{b_param}::Owned"), owned_ty);
            let b = raw_body.replace(
                &format!("Cow<{lt}, {b_param}>"),
                &format!("Cow<{lt}, {unsized_ty}>"),
            );
            companion.push_str(&format!(
                "\n\nimpl<{d_param}> From<Cow<{lt}, {unsized_ty}>> for {target_ty}\nwhere\n    {w},\n{{{b}}}"
            ));
        }
        let insert_at = tokens.list[body_close].end;
        edits.push((insert_at, insert_at, companion));
        i = body_close + 1;
    }
}

pub(super) fn scan_cow_unsized_trait_impls(
    tokens: &Tokens,
    text: &str,
    edits: &mut Vec<(usize, usize, String)>,
) {
    let mut i = 0;
    while i + 12 < tokens.len() {
        if !tokens.is_ident(i, "impl") || !tokens.is_punct(i + 1, b'<') {
            i += 1;
            continue;
        }
        let Some(gen_close) = find_angle_close(tokens, i + 1, tokens.len()) else {
            i += 1;
            continue;
        };
        let mut cursor = i + 2;
        let mut lt_param: Option<&str> = None;
        if tokens.kind(cursor) == Some(Kind::Lifetime) && tokens.is_punct(cursor + 1, b',') {
            lt_param = Some(tokens.slice(cursor, cursor));
            cursor += 2;
        }
        if tokens.kind(cursor) != Some(Kind::Ident) || !tokens.is_punct(cursor + 1, b':') {
            i += 1;
            continue;
        }
        let param = tokens.slice(cursor, cursor);
        let bounds_text = tokens.text[tokens.list[cursor + 2].start..tokens.list[gen_close].start].trim();
        let trait_pos = gen_close + 1;
        if trait_pos + 8 >= tokens.len()
            || tokens.kind(trait_pos) != Some(Kind::Ident)
            || !tokens.is_ident(trait_pos + 1, "for")
            || !tokens.is_ident(trait_pos + 2, "Cow")
            || !tokens.is_punct(trait_pos + 3, b'<')
            || tokens.kind(trait_pos + 4) != Some(Kind::Lifetime)
            || !tokens.is_punct(trait_pos + 5, b',')
            || !tokens.is_ident(trait_pos + 6, param)
            || !tokens.is_punct(trait_pos + 7, b'>')
            || tokens.kind(trait_pos + 8) != Some(Kind::Open(b'{'))
        {
            i += 1;
            continue;
        }
        let trait_name = tokens.slice(trait_pos, trait_pos);
        let cow_lt = tokens.slice(trait_pos + 4, trait_pos + 4);
        let body_open = trait_pos + 8;
        let body_close = tokens.partner[body_open];
        if !bounds_text.contains(trait_name)
            || !bounds_text.contains("ToOwned")
            || !bounds_text.contains("?Sized")
            || text.contains(&format!("{trait_name} for Cow<{cow_lt}, str>"))
        {
            i = body_close + 1;
            continue;
        }
        let raw_body = &tokens.text[tokens.list[body_open].end..tokens.list[body_close].start];
        let body = if let Some(pos) = raw_body.find("self.as_ref().") {
            let tail = &raw_body[pos + "self.as_ref().".len()..];
            let end = tail.find('\n').unwrap_or(tail.len());
            let call = tail[..end].trim();
            let prefix = &raw_body[..pos];
            let suffix = &tail[end..];
            format!(
                "{prefix}match self {{ Cow::Borrowed(v) => v.{call}, Cow::Owned(v) => v.{call} }}{suffix}"
            )
        } else {
            raw_body.to_string()
        };
        let impl_generics = lt_param.map(|lt| format!("<{lt}>")).unwrap_or_default();
        let mut companion = String::new();
        for unsized_ty in ["str", "[u8]"] {
            if text.contains(&format!("{trait_name} for {unsized_ty}")) {
                companion.push_str(&format!(
                    "\n\nimpl{impl_generics} {trait_name} for Cow<{cow_lt}, {unsized_ty}> {{{body}}}"
                ));
            }
        }
        if !companion.is_empty() {
            let insert_at = tokens.list[body_close].end;
            edits.push((insert_at, insert_at, companion));
        }
        i = body_close + 1;
    }
}

/// When a crate writes `impl<P> Trait for Pin<P> where P: DerefMut + Unpin, P::Target: Trait`
/// in a file that also defines `Pin<...Box<dyn Trait...>>`, emit companion impls for
/// `Pin<Box<dyn Trait + '__dg>>` and `Pin<Box<dyn Trait + Send + '__dg>>` since Rattle
/// represents `Pin<Box<dyn Trait>>` as `PinBoxDyn<D>` rather than `Pin<BoxDyn<D>>`.
pub(super) fn scan_pin_box_dyn_impls(tokens: &Tokens, text: &str, edits: &mut Vec<(usize, usize, String)>) {
    let box_path = if text.contains("alloc::boxed::Box<dyn ") {
        "alloc::boxed::Box"
    } else {
        "Box"
    };
    let alloc_cfg = if text.contains("#[cfg(feature = \"alloc\")]") && box_path.starts_with("alloc::") {
        "#[cfg(feature = \"alloc\")]\n"
    } else {
        ""
    };
    let mut i = 0;
    while i + 8 < tokens.len() {
        if !tokens.is_ident(i, "impl") || !tokens.is_punct(i + 1, b'<') {
            i += 1;
            continue;
        }
        let Some(gen_close) = find_angle_close(tokens, i + 1, tokens.len()) else {
            i += 1;
            continue;
        };
        if gen_close != i + 3 || tokens.kind(i + 2) != Some(Kind::Ident) {
            i += 1;
            continue;
        }
        let param = tokens.slice(i + 2, i + 2);
        let trait_start = gen_close + 1;
        let Some(for_kw) = (trait_start..tokens.len().min(trait_start + 12))
            .find(|&k| tokens.is_ident(k, "for"))
        else {
            i += 1;
            continue;
        };
        if for_kw != trait_start + 1 || tokens.kind(trait_start) != Some(Kind::Ident) {
            i += 1;
            continue;
        }
        let trait_name = tokens.slice(trait_start, trait_start);
        let has_box_dyn = text.contains(&format!("Box<dyn {trait_name}"));
        // Expect `for Pin<P>`
        let self_start = for_kw + 1;
        if !tokens.is_ident(self_start, "Pin")
            || !tokens.is_punct(self_start + 1, b'<')
            || !tokens.is_ident(self_start + 2, param)
            || !tokens.is_punct(self_start + 3, b'>')
        {
            i += 1;
            continue;
        }
        let cursor = self_start + 4;
        let Some(body_open) = (cursor..tokens.len().min(cursor + 64))
            .find(|&k| tokens.kind(k) == Some(Kind::Open(b'{')))
        else {
            i += 1;
            continue;
        };
        let body_close = tokens.partner[body_open];
        let where_text = if cursor < body_open {
            &tokens.text[tokens.list[cursor].start..tokens.list[body_open].start]
        } else {
            ""
        };
        if !where_text.contains("DerefMut") || !where_text.contains(&format!("{param}::Target")) {
            i = body_close + 1;
            continue;
        }
        let raw_body = &tokens.text[tokens.list[body_open].end..tokens.list[body_close].start];
        let mut assoc_names: Vec<String> = Vec::new();
        let mut k = body_open + 1;
        while k + 4 < body_close {
            if tokens.is_ident(k, "type")
                && tokens.kind(k + 1) == Some(Kind::Ident)
                && tokens.is_punct(k + 2, b'=')
            {
                let name = tokens.slice(k + 1, k + 1).to_string();
                if let Some(semi) = (k + 3..body_close).find(|&s| tokens.is_punct(s, b';')) {
                    let rhs = &tokens.text[tokens.list[k + 3].start..tokens.list[semi].start];
                    if rhs.contains(&format!("{param}::Target")) {
                        assoc_names.push(name);
                    }
                    k = semi + 1;
                    continue;
                }
            }
            k += 1;
        }
        let mut body = raw_body.replace("(**self).", "self.as_ref().");
        for assoc in &assoc_names {
            let from = format!("<{param}::Target as {trait_name}>::{assoc}");
            body = body.replace(&from, &format!("__Dg{assoc}"));
        }
        let param_remains = Tokens::lex(&body)
            .map(|body_tokens| (0..body_tokens.len()).any(|k| body_tokens.is_ident(k, param)))
            .unwrap_or(true);
        if param_remains || text.contains(&format!("trait {trait_name}:")) {
            i = body_close + 1;
            continue;
        }
        let mut gen_params = String::from("'__dg");
        let mut dyn_args = String::new();
        if !assoc_names.is_empty() {
            dyn_args.push('<');
            for (idx, assoc) in assoc_names.iter().enumerate() {
                if idx > 0 {
                    dyn_args.push_str(", ");
                }
                gen_params.push_str(&format!(", __Dg{assoc}"));
                dyn_args.push_str(&format!("{assoc} = __Dg{assoc}"));
            }
            dyn_args.push('>');
        }
        let mut companion = String::new();
        if has_box_dyn {
            companion.push_str(&format!(
                "\n\n{alloc_cfg}impl<{gen_params}> {trait_name} for Pin<{box_path}<dyn {trait_name}{dyn_args} + '__dg>> {{{body}}}\n\n{alloc_cfg}impl<{gen_params}> {trait_name} for Pin<{box_path}<dyn {trait_name}{dyn_args} + Send + '__dg>> {{{body}}}\n\n{alloc_cfg}impl<{gen_params}> {trait_name} for Pin<{box_path}<dyn {trait_name}{dyn_args} + Send + Sync + '__dg>> {{{body}}}"
            ));
        }
        if !raw_body.contains("(**self).") && !raw_body.contains("(self)") {
            let ref_gen_params = format!("'__dg_ref, {gen_params}");
            companion.push_str(&format!(
                "\n\nimpl<{ref_gen_params}> {trait_name} for Pin<&'__dg_ref mut (dyn {trait_name}{dyn_args} + '__dg)> {{{body}}}\n\nimpl<{ref_gen_params}> {trait_name} for Pin<&'__dg_ref mut (dyn {trait_name}{dyn_args} + Send + '__dg)> {{{body}}}\n\nimpl<{ref_gen_params}> {trait_name} for Pin<&'__dg_ref mut (dyn {trait_name}{dyn_args} + Send + Sync + '__dg)> {{{body}}}"
            ));
        }
        if companion.is_empty() {
            i = body_close + 1;
            continue;
        }
        let insert_at = tokens.list[body_close].end;
        edits.push((insert_at, insert_at, companion));
        i = body_close + 1;
    }
}

/// When a file defines `trait Name<'a, T: ?Sized> ... { ... }` and implements `Name<'a, str>`
/// or `Name<'a, [U]>` in the same file, emit `#[str_form(__DgStr_Name)]` / `#[slice_form(__DgSlice_Name)]`
/// and the corresponding companion traits so Rattle lowers unsized trait arguments cleanly.
pub(super) fn scan_unsized_param_traits(tokens: &Tokens, text: &str, edits: &mut Vec<(usize, usize, String)>) {
    let mut i = 0;
    while i + 8 < tokens.len() {
        if !tokens.is_ident(i, "trait") || tokens.kind(i + 1) != Some(Kind::Ident) {
            i += 1;
            continue;
        }
        let trait_name = tokens.slice(i + 1, i + 1);
        if !tokens.is_punct(i + 2, b'<') {
            i += 1;
            continue;
        }
        let Some(gen_close) = find_angle_close(tokens, i + 2, tokens.len()) else {
            i += 1;
            continue;
        };
        let gen_text = &tokens.text[tokens.list[i + 2].end..tokens.list[gen_close].start];
        if !gen_text.contains("?Sized") {
            i = gen_close + 1;
            continue;
        }
        let has_str_impl = text.contains(&format!("{trait_name}<str>"))
            || (text.contains(&format!("{trait_name}<")) && text.contains(", str>"));
        let has_slice_impl = text.contains(&format!("{trait_name}<["))
            || (text.contains(&format!("{trait_name}<")) && text.contains(", ["));
        if !has_str_impl && !has_slice_impl {
            i = gen_close + 1;
            continue;
        }
        // Parse `<'lt, Param: ?Sized>` or `<Param: ?Sized>` (skip multi-type-param traits).
        let mut lt_prefix = String::new();
        let mut param_name: Option<String> = None;
        let mut has_extra_param = false;
        let mut k = i + 3;
        while k < gen_close {
            if tokens.kind(k) == Some(Kind::Lifetime) {
                if !lt_prefix.is_empty() {
                    lt_prefix.push_str(", ");
                }
                lt_prefix.push_str(tokens.slice(k, k));
                k += 1;
                if k < gen_close && tokens.is_punct(k, b',') {
                    k += 1;
                }
                continue;
            }
            if tokens.kind(k) == Some(Kind::Ident) && k + 3 < gen_close && tokens.is_punct(k + 1, b':') {
                param_name = Some(tokens.slice(k, k).to_string());
                let mut m = k + 2;
                let mut depth = 0usize;
                while m < gen_close {
                    if tokens.is_punct(m, b'<') {
                        depth += 1;
                    } else if tokens.is_punct(m, b'>') {
                        depth = depth.saturating_sub(1);
                    } else if depth == 0 && tokens.is_punct(m, b',') {
                        if m + 1 < gen_close {
                            has_extra_param = true;
                        }
                        break;
                    }
                    m += 1;
                }
                break;
            }
            k += 1;
        }
        let Some(param) = param_name.filter(|_| !has_extra_param) else {
            i = gen_close + 1;
            continue;
        };
        let Some(body_open) = (gen_close + 1..tokens.len())
            .find(|&j| tokens.kind(j) == Some(Kind::Open(b'{')))
        else {
            i = gen_close + 1;
            continue;
        };
        let body_close = tokens.partner[body_open];

        // Find visibility and optional `unsafe` before `trait`.
        let mut vis_start = i;
        if vis_start > 0 && tokens.is_ident(vis_start - 1, "unsafe") {
            vis_start -= 1;
        }
        if vis_start > 0 && tokens.is_ident(vis_start - 1, "pub") {
            vis_start -= 1;
        } else if vis_start > 1
            && tokens.kind(vis_start - 1) == Some(Kind::Close(b')'))
            && tokens.partner[vis_start - 1] > 0
            && tokens.is_ident(tokens.partner[vis_start - 1] - 1, "pub")
        {
            vis_start = tokens.partner[vis_start - 1] - 1;
        }
        let vis = if vis_start < i {
            format!("{} ", tokens.text[tokens.list[vis_start].start..tokens.list[i].start].trim())
        } else {
            String::new()
        };
        let header_suffix = &tokens.text[tokens.list[gen_close].end..tokens.list[body_open].start];
        let body_text = &tokens.text[tokens.list[body_open].start..tokens.list[body_close].end];
        if header_suffix.contains(&param) || body_text.contains(&format!("{param}: Sized")) {
            i = body_close + 1;
            continue;
        }

        let mut attrs = String::new();
        let mut companions = String::new();
        if has_str_impl {
            let str_name = format!("__DgStr_{trait_name}");
            attrs.push_str(&format!("#[str_form({str_name})]\n"));
            let str_gens = if lt_prefix.is_empty() {
                String::new()
            } else {
                format!("<{lt_prefix}>")
            };
            let str_body = replace_ident_token(body_text, &param, "str");
            companions.push_str(&format!(
                "\n\n#[allow(non_camel_case_types)]\n{vis}trait {str_name}{str_gens}{header_suffix}{str_body}"
            ));
        }
        if has_slice_impl {
            let slice_name = format!("__DgSlice_{trait_name}");
            attrs.push_str(&format!("#[slice_form({slice_name})]\n"));
            let slice_gens = if lt_prefix.is_empty() {
                "<__DgElem>".to_string()
            } else {
                format!("<{lt_prefix}, __DgElem>")
            };
            let slice_body = replace_ident_token(body_text, &param, "[__DgElem]");
            companions.push_str(&format!(
                "\n\n#[allow(non_camel_case_types)]\n{vis}trait {slice_name}{slice_gens}{header_suffix}{slice_body}"
            ));
            let dst_name = format!("__DgDst_{trait_name}");
            attrs.push_str(&format!("#[dst_form({dst_name})]\n"));
            let dst_gens = if lt_prefix.is_empty() {
                "<__DgDst, __DgElem>".to_string()
            } else {
                format!("<{lt_prefix}, __DgDst, __DgElem>")
            };
            let dst_body = replace_param_for_dst(body_text, &param);
            companions.push_str(&format!(
                "\n\n#[allow(non_camel_case_types)]\n{vis}trait {dst_name}{dst_gens}{header_suffix}{dst_body}"
            ));
        }
        let attr_pos = tokens.list[vis_start].start;
        edits.push((attr_pos, attr_pos, attrs));
        let insert_at = tokens.list[body_close].end;
        edits.push((insert_at, insert_at, companions));
        i = body_close + 1;
    }
}

fn replace_param_for_dst(src: &str, ident: &str) -> String {
    let Ok(toks) = Tokens::lex(src) else {
        return src.to_string();
    };
    let mut out = String::with_capacity(src.len() + 64);
    let mut cursor = 0;
    let mut i = 0;
    while i < toks.len() {
        if toks.is_punct(i, b'&') {
            let mut j = i + 1;
            let lt = if j < toks.len() && toks.kind(j) == Some(Kind::Lifetime) {
                let s = toks.slice(j, j);
                j += 1;
                s
            } else {
                "'_"
            };
            let is_mut = if j < toks.len() && toks.is_ident(j, "mut") {
                j += 1;
                true
            } else {
                false
            };
            if j < toks.len() && toks.kind(j) == Some(Kind::Ident) && toks.slice(j, j) == ident {
                out.push_str(&src[cursor..toks.list[i].start]);
                let ty = if is_mut { "CustomDstMut" } else { "CustomDstRef" };
                out.push_str(&format!("core::slice::{ty}<{lt}, __DgDst, __DgElem>"));
                cursor = toks.list[j].end;
                i = j + 1;
                continue;
            }
        }
        if toks.kind(i) == Some(Kind::Ident) && toks.slice(i, i) == ident {
            out.push_str(&src[cursor..toks.list[i].start]);
            out.push_str("__DgDst");
            cursor = toks.list[i].end;
        }
        i += 1;
    }
    out.push_str(&src[cursor..]);
    out
}

fn replace_ident_token(src: &str, ident: &str, replacement: &str) -> String {
    let Ok(toks) = Tokens::lex(src) else {
        return src.to_string();
    };
    let mut out = String::with_capacity(src.len() + 32);
    let mut cursor = 0;
    for i in 0..toks.len() {
        if toks.kind(i) == Some(Kind::Ident) && toks.slice(i, i) == ident {
            out.push_str(&src[cursor..toks.list[i].start]);
            out.push_str(replacement);
            cursor = toks.list[i].end;
        }
    }
    out.push_str(&src[cursor..]);
    out
}

/// When a file defines `trait Sub: Super1 + Super2 + Unpin ...`, uses `Box<dyn Sub ...>`,
/// and implements `Super` for a wrapper type in the same file, emit a companion
/// `impl Super for Box<dyn Sub ...>` delegating through `BoxDyn::as_mut` / `as_ref` since
/// Rattle represents `Box<dyn Sub ...>` as `BoxDyn<D>` rather than `Box<T>`.
pub(super) fn scan_box_dyn_subtrait_impls(tokens: &Tokens, text: &str, edits: &mut Vec<(usize, usize, String)>) {
    let mut subtraits: Vec<(String, Vec<String>)> = Vec::new();
    let mut i = 0;
    while i + 4 < tokens.len() {
        if tokens.is_ident(i, "trait")
            && tokens.kind(i + 1) == Some(Kind::Ident)
            && tokens.is_punct(i + 2, b':')
        {
            let sub = tokens.slice(i + 1, i + 1).to_string();
            let mut has_unpin = false;
            let mut supers: Vec<String> = Vec::new();
            let mut k = i + 3;
            while k < tokens.len()
                && tokens.kind(k) != Some(Kind::Open(b'{'))
                && !tokens.is_ident(k, "where")
            {
                if tokens.kind(k) == Some(Kind::Ident)
                    && (k == i + 3 || tokens.is_punct(k - 1, b'+'))
                {
                    let name = tokens.slice(k, k);
                    if name == "Unpin" {
                        has_unpin = true;
                    } else if !matches!(name, "Send" | "Sync" | "Sized" | "Any") {
                        supers.push(name.to_string());
                    }
                }
                k += 1;
            }
            if has_unpin && !supers.is_empty() {
                subtraits.push((sub, supers));
            }
            i = k;
            continue;
        }
        i += 1;
    }
    if subtraits.is_empty() {
        return;
    }

    let mut box_dyns: Vec<(String, String)> = Vec::new();
    let mut i = 0;
    while i + 4 < tokens.len() {
        if tokens.is_ident(i, "Box")
            && tokens.is_punct(i + 1, b'<')
            && tokens.is_ident(i + 2, "dyn")
            && tokens.kind(i + 3) == Some(Kind::Ident)
        {
            let sub_name = tokens.slice(i + 3, i + 3);
            if subtraits.iter().any(|(s, _)| s == sub_name) {
                if let Some(close) = find_angle_close(tokens, i + 1, tokens.len()) {
                    let dyn_ty = tokens.text[tokens.list[i + 2].start..tokens.list[close].start]
                        .trim()
                        .to_string();
                    let key = (sub_name.to_string(), dyn_ty);
                    if !box_dyns.contains(&key) {
                        box_dyns.push(key);
                    }
                    i = close + 1;
                    continue;
                }
            }
        }
        i += 1;
    }
    if box_dyns.is_empty() {
        return;
    }

    let mut emitted: HashSet<(String, String)> = HashSet::new();
    let mut i = 0;
    while i + 5 < tokens.len() {
        if tokens.is_ident(i, "impl")
            && tokens.kind(i + 1) == Some(Kind::Ident)
            && tokens.is_ident(i + 2, "for")
            && tokens.kind(i + 3) == Some(Kind::Ident)
            && tokens.kind(i + 4) == Some(Kind::Open(b'{'))
        {
            let trait_name = tokens.slice(i + 1, i + 1).to_string();
            let body_open = i + 4;
            let body_close = tokens.partner[body_open];
            let matching_dyns: Vec<String> = box_dyns
                .iter()
                .filter(|(sub, dyn_ty)| {
                    subtraits
                        .iter()
                        .any(|(s, supers)| s == sub && supers.contains(&trait_name))
                        && !text.contains(&format!("impl {trait_name} for Box<{dyn_ty}>"))
                        && !emitted.contains(&(trait_name.clone(), dyn_ty.clone()))
                })
                .map(|(_, dyn_ty)| dyn_ty.clone())
                .collect();
            if !matching_dyns.is_empty() {
                if let Some(methods) = build_box_dyn_delegating_methods(tokens, body_open, body_close)
                {
                    let mut companion = String::new();
                    for dyn_ty in matching_dyns {
                        emitted.insert((trait_name.clone(), dyn_ty.clone()));
                        companion.push_str(&format!(
                            "\n\nimpl {trait_name} for Box<{dyn_ty}> {{\n{methods}}}\n"
                        ));
                    }
                    let insert_at = tokens.list[body_close].end;
                    edits.push((insert_at, insert_at, companion));
                }
            }
            i = body_close + 1;
            continue;
        }
        i += 1;
    }
}

fn build_box_dyn_delegating_methods(
    tokens: &Tokens,
    body_open: usize,
    body_close: usize,
) -> Option<String> {
    let mut out = String::new();
    let mut k = body_open + 1;
    let mut count = 0usize;
    while k < body_close {
        if !tokens.is_ident(k, "fn") || tokens.kind(k + 1) != Some(Kind::Ident) {
            return None;
        }
        let fn_name = tokens.slice(k + 1, k + 1);
        let paren_open = k + 2;
        if tokens.kind(paren_open) != Some(Kind::Open(b'(')) {
            return None;
        }
        let paren_close = tokens.partner[paren_open];
        let fn_body_open = (paren_close + 1..body_close)
            .find(|&j| tokens.kind(j) == Some(Kind::Open(b'{')))?;
        let fn_body_close = tokens.partner[fn_body_open];
        let sig = tokens.text[tokens.list[k].start..tokens.list[fn_body_open].start].trim();

        let params_text = &tokens.text[tokens.list[paren_open].end..tokens.list[paren_close].start];
        let mut parts: Vec<(usize, usize)> = Vec::new();
        let mut p = paren_open + 1;
        let mut start = p;
        let mut angle = 0usize;
        while p < paren_close {
            match tokens.kind(p) {
                Some(Kind::Open(_)) => {
                    p = tokens.partner[p] + 1;
                    continue;
                }
                Some(Kind::Punct(b'<')) => angle += 1,
                Some(Kind::Punct(b'>')) if angle > 0 => angle -= 1,
                Some(Kind::Punct(b',')) if angle == 0 => {
                    if start < p {
                        parts.push((start, p));
                    }
                    start = p + 1;
                }
                _ => {}
            }
            p += 1;
        }
        if start < paren_close {
            parts.push((start, paren_close));
        }
        if parts.is_empty() {
            return None;
        }
        let (r_start, r_end) = parts[0];
        let recv_text = tokens.text[tokens.list[r_start].start..tokens.list[r_end - 1].end].trim();
        let receiver_expr = if recv_text.contains("Pin") && recv_text.contains("Self") {
            "Pin::new((&mut *self).as_mut())"
        } else if recv_text == "&self" {
            "self.as_ref()"
        } else if recv_text == "&mut self" {
            "self.as_mut()"
        } else {
            return None;
        };
        let mut arg_names: Vec<&str> = Vec::new();
        for &(a_start, a_end) in &parts[1..] {
            let colon = (a_start..a_end).find(|&j| tokens.is_punct(j, b':'))?;
            if colon == a_start || tokens.kind(colon - 1) != Some(Kind::Ident) {
                return None;
            }
            arg_names.push(tokens.slice(colon - 1, colon - 1));
        }
        let _ = params_text;
        out.push_str(&format!(
            "    {sig} {{\n        {receiver_expr}.{fn_name}({})\n    }}\n",
            arg_names.join(", ")
        ));
        count += 1;
        k = fn_body_close + 1;
    }
    (count > 0).then_some(out)
}

/// Rattle's `format_args!` expands to `&std::fmt::pieces::Arguments<P, ()>` while written
/// `fmt::Arguments<'_>` resolves to `std::fmt::eager::Arguments<'_>`. When a crate writes
/// `impl Trait for fmt::Arguments<'_> { ... }`, emit a companion impl for
/// `std::fmt::pieces::Arguments<__DgP>` so `&format_args!(...) as &dyn Trait` works.
pub(super) fn scan_fmt_arguments_impls(tokens: &Tokens, edits: &mut Vec<(usize, usize, String)>) {
    let mut i = 0;
    while i + 6 < tokens.len() {
        if !tokens.is_ident(i, "impl") || tokens.is_punct(i + 1, b'<') {
            i += 1;
            continue;
        }
        let trait_start = i + 1;
        let Some(for_kw) = (trait_start..tokens.len().min(trait_start + 16))
            .find(|&k| tokens.is_ident(k, "for"))
        else {
            i += 1;
            continue;
        };
        let self_start = for_kw + 1;
        let Some((segments, after_path)) = tokens.path(self_start) else {
            i += 1;
            continue;
        };
        let is_fmt_args = matches!(
            segments.as_slice(),
            ["fmt", "Arguments"]
                | ["core", "fmt", "Arguments"]
                | ["std", "fmt", "Arguments"]
        );
        if !is_fmt_args || !tokens.is_punct(after_path, b'<') {
            i += 1;
            continue;
        }
        let Some(arg_close) = find_angle_close(tokens, after_path, tokens.len()) else {
            i += 1;
            continue;
        };
        if tokens.kind(arg_close + 1) != Some(Kind::Open(b'{')) {
            i += 1;
            continue;
        }
        let body_open = arg_close + 1;
        let body_close = tokens.partner[body_open];
        let trait_path = &tokens.text[tokens.list[trait_start].start..tokens.list[for_kw - 1].end];
        let body = &tokens.text[tokens.list[body_open].start..tokens.list[body_close].end];
        let companion = format!(
            "\n\nimpl<__DgP> {trait_path} for ::std::fmt::pieces::Arguments<__DgP>\nwhere\n    ::std::string::String: ::std::fmt::pieces::Takes<__DgP>,\n{body}"
        );
        let insert_at = tokens.list[body_close].end;
        edits.push((insert_at, insert_at, companion));
        i = body_close + 1;
    }
}

