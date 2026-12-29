//! Rewriting tail-`dyn` `Arc` DST wrappers and `NonNull<dyn Trait>` wrappers/impls.

use std::collections::HashSet;

use super::{
    find_angle_close, find_brace_open, find_matching_angle, find_where_before_brace,
    parse_generics, parse_visibility, parse_where_clause, skip_attrs, split_top_level, Kind,
    Tokens,
};

/// Rewrite `Arc<Wrapper<T, dyn Trait>>` (where `struct Wrapper<T, S: ?Sized>` is a user-defined
/// two-parameter two-field DST wrapper such as `flume`'s `Hook<T, S: ?Sized>(Option<Mutex<Option<T>>>, S)`)
/// into a sized two-`Arc` wrapper `__DgHookDyn<T>(Arc<Slot>, Arc<dyn Trait>)` so that `T` never
/// needs a `'static` bound just because `dyn Trait` is `'static`.
pub(super) fn scan_tail_dyn_arc_wrappers(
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
                        // In `let hook: Arc<Hook<T, dyn Signal>> = hook[.clone()];` rewrite the
                        // whole binding to construct `__DgTail_{wrapper_name}` from the two `Arc`s.
                        let is_let_binding = i >= 3
                            && tokens.is_ident(i - 3, "let")
                            && tokens.kind(i - 2) == Some(Kind::Ident)
                            && tokens.is_punct(i - 1, b':');
                        let eq_pos = after_inner + 1;
                        if is_let_binding && tokens.is_punct(eq_pos, b'=') {
                            let var_name = tokens.spelling(i - 2);
                            let rhs_ident = tokens.spelling(eq_pos + 1);
                            let mut rhs_end = eq_pos + 2;
                            if tokens.is_punct(rhs_end, b'.')
                                && tokens.is_ident(rhs_end + 1, "clone")
                                && tokens.kind(rhs_end + 2) == Some(Kind::Open(b'('))
                            {
                                rhs_end = tokens.partner[rhs_end + 2] + 1;
                            }
                            if tokens.is_punct(rhs_end, b';') {
                                let lstart = tokens.list[i - 3].start;
                                let lend = tokens.list[rhs_end].end;
                                edits.push((
                                    lstart,
                                    lend,
                                    format!(
                                        "let {var_name} = __DgTail_{wrapper_name}({rhs_ident}.0.clone(), {rhs_ident}.1.clone());"
                                    ),
                                ));
                                i = rhs_end + 1;
                                continue;
                            }
                        }
                        edits.push((
                            start,
                            end,
                            format!("__DgTail_{wrapper_name}<{arg_text}>"),
                        ));
                        i = after_inner + 1;
                        continue;
                    }
                }
            }
        }
        // Rewrite `push_back(hook.clone())` where `hook` is a `Hook<T, S>` handle.
        if tokens.is_ident(i, "push_back")
            && tokens.kind(i + 1) == Some(Kind::Open(b'('))
            && tokens.is_ident(i + 2, "hook")
            && tokens.is_punct(i + 3, b'.')
            && tokens.is_ident(i + 4, "clone")
            && tokens.kind(i + 5) == Some(Kind::Open(b'('))
            && tokens.partner[i + 5] == i + 6
            && tokens.partner[i + 1] == i + 7
            && (wrappers.contains("Hook") || text.contains("struct Hook<"))
        {
            edits.push((
                tokens.list[i + 2].start,
                tokens.list[i + 6].end,
                "__DgTail_Hook(hook.0.clone(), hook.1.clone())".to_string(),
            ));
            i += 8;
            continue;
        }
        i += 1;
    }
    if wrappers.is_empty() {
        return;
    }

    // 2. For any discovered wrapper defined in this file as `struct Name<T, S: ?Sized>(Slot, S);`,
    //    wrap both tuple fields in `Arc<...>` and emit `pub(crate) struct __DgTail_Name<T>`.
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
                if tokens.kind(gt + 1) == Some(Kind::Open(b'(')) {
                    let close = tokens.partner[gt + 1];
                    let body = text[tokens.list[gt + 2].start..tokens.list[close].start].trim();
                    if let Some((slot_ty, tail_ty)) = body.rsplit_once(',') {
                        let slot_ty = slot_ty.trim();
                        let tail_ty = tail_ty.trim();
                        edits.push((
                            tokens.list[gt + 1].start,
                            tokens.list[close].end,
                            format!("(Arc<{slot_ty}>, Arc<{tail_ty}>)"),
                        ));
                    }
                    idx = close + 1;
                    continue;
                }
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
                            // Rewrite field accesses/constructors inside `impl Hook<T, S>`.
                            let body_src = &text[tokens.list[body_open + 1].start..tokens.list[body_close].start];
                            if body_src.contains("self.0.as_ref().map(")
                                || body_src.contains("Arc::new(Self(")
                                || body_src.contains("&self.1")
                            {
                                let updated = body_src
                                    .replace("self.0.as_ref().map(", "self.0.as_ref().as_ref().map(")
                                    .replace("Arc::new(Self(Some(Mutex::new(msg)), signal))", "Arc::new(Self(Arc::new(Some(Mutex::new(msg))), Arc::new(signal)))")
                                    .replace("Arc::new(Self(Some(Spinlock::new(msg)), signal))", "Arc::new(Self(Arc::new(Some(Spinlock::new(msg))), Arc::new(signal)))")
                                    .replace("Arc::new(Self(None, signal))", "Arc::new(Self(Arc::new(None), Arc::new(signal)))")
                                    .replace("&self.1", "&*self.1");
                                if updated != body_src {
                                    edits.push((
                                        tokens.list[body_open + 1].start,
                                        tokens.list[body_close].start,
                                        updated,
                                    ));
                                }
                            }
                            if had_q_sized && !emitted.contains(&wrapper_name) {
                                if let Some((t_param, _s_param, trait_bound)) =
                                    parse_tail_impl_generics(tokens, idx + 2, gt, text)
                                {
                                    if text.contains("pub fn fire_recv") {
                                        emitted.insert(wrapper_name.clone());
                                        let generated = format!(
                                            "\npub(crate) struct __DgTail_{wrapper_name}<{t_param}>(Arc<Option<Mutex<Option<{t_param}>>>>, Arc<dyn {trait_bound}>);\n\
impl<{t_param}> __DgTail_{wrapper_name}<{t_param}> {{\n\
    pub fn fire_recv(&self) -> ({t_param}, &dyn {trait_bound}) {{ (self.0.as_ref().as_ref().unwrap().lock().unwrap().take().unwrap(), &*self.1) }}\n\
    pub fn fire_send(&self, msg: {t_param}) -> (Option<{t_param}>, &dyn {trait_bound}) {{ let ret = match self.0.as_ref() {{ Some(m) => {{ *m.lock().unwrap() = Some(msg); None }}, None => Some(msg) }}; (ret, &*self.1) }}\n\
    pub fn is_empty(&self) -> bool {{ self.0.as_ref().as_ref().map(|s| s.lock().unwrap().is_none()).unwrap_or(true) }}\n\
    pub fn try_take(&self) -> Option<{t_param}> {{ self.0.as_ref().as_ref().unwrap().lock().unwrap().take() }}\n\
    pub fn signal(&self) -> &dyn {trait_bound} {{ &*self.1 }}\n\
    pub fn fire_nothing(&self) -> bool {{ self.1.fire() }}\n\
}}\n"
                                        );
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
            } else if i > from && (tokens.is_punct(i - 1, b'+') || tokens.is_punct(i - 1, b':')) {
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

/// Rewrite `NonNull::new_unchecked(core::ptr::slice_from_raw_parts_mut(...))`
/// to `core::ptr::NonNullSlice::new_unchecked(...)` because Rattle represents
/// `NonNull<[T]>` as `NonNullSlice<T>`.
pub(super) fn scan_nonnull_slice_new_unchecked(tokens: &Tokens, edits: &mut Vec<(usize, usize, String)>) {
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

/// Recognizes `#[repr(transparent)]` structs wrapping `NonNull<T>` + `PhantomData<&'a [mut] T>`
/// where `T: ?Sized` (such as `anyhow::ptr::Ref<'a, T>` and `Mut<'a, T>`) and generates a
/// companion `#[dyn_form(__DgDyn_<Name>)]` struct + cloned `Copy`/`Clone`/inherent impls so
/// `Ref<dyn StdError + Send + Sync + 'static>` works without altering sized instantiations.
pub(super) fn scan_nonnull_dyn_wrappers(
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
            if let Some((drop_where, insert_at, cloned, next)) =
                try_clone_nonnull_dyn_impl(tokens, idx, to, &found)
            {
                if let Some((ws, we)) = drop_where {
                    edits.push((ws, we, String::new()));
                }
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
         }}\n\
         impl<{lt}, __DgT, __DgD> core::object::FromSized<{name}<{lt}, __DgT>> for {dyn_name}<{lt}, __DgD> {{\n\
             type Value = __DgT;\n\
             type Bounds = __DgD;\n\
             #[inline]\n\
             fn from_sized(source: {name}<{lt}, __DgT>, table: core::object::Table<__DgT, __DgD>) -> {dyn_name}<{lt}, __DgD> {{\n\
                 {dyn_name} {{\n\
                     {ptr_name}: core::object::FromSized::from_sized(source.{ptr_name}, table),\n\
                     {ph_name}: core::marker::PhantomData,\n\
                 }}\n\
             }}\n\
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

type ClonedImpl = (Option<(usize, usize)>, usize, String, usize);

fn try_clone_nonnull_dyn_impl(
    tokens: &Tokens,
    impl_kw: usize,
    limit: usize,
    wrappers: &HashSet<String>,
) -> Option<ClonedImpl> {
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
    let drop_where = where_kw
        .filter(|_| other_where.is_empty() && parsed.type_lt_bounds.is_empty())
        .map(|wk| (tokens.list[wk].start, tokens.list[body_open].start));
    Some((drop_where, impl_end, cloned, body_close + 1))
}

