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
/// Inline `#[path = "..."] [pub] mod name;` declarations that appear inside function bodies
/// (brace depth > 0) or inside nested `#[path = "dir"] mod ... { ... }` blocks (such as
/// `opentelemetry_proto`'s `#[path = "proto/tonic"] pub mod tonic { #[path = ""] pub mod ... }`).
fn has_path_attr(text: &str) -> bool {
    let bytes = text.as_bytes();
    let mut i = 0;
    while i + 6 < bytes.len() {
        if bytes[i] == b'#' && bytes[i + 1] == b'[' {
            let mut j = i + 2;
            while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            if bytes[j..].starts_with(b"path") {
                return true;
            }
        }
        i += 1;
    }
    false
}

pub(super) fn inline_local_path_mods(text: String, folder: &Path) -> Result<String, String> {
    if !text.contains("mod ") || !has_path_attr(&text) {
        return Ok(text);
    }
    let tokens = Tokens::lex(&text)?;
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let mut dir_stack: Vec<std::path::PathBuf> = vec![folder.to_path_buf()];
    let mut pending_dir: Option<std::path::PathBuf> = None;
    let mut in_path_mod_depth: usize = 0;
    let mut i = 0;
    while i < tokens.len() {
        match tokens.kind(i) {
            Some(Kind::Open(b'{')) => {
                let next_dir = pending_dir.take().unwrap_or_else(|| {
                    dir_stack.last().cloned().unwrap_or_else(|| folder.to_path_buf())
                });
                dir_stack.push(next_dir);
                i += 1;
                continue;
            }
            Some(Kind::Close(b'}')) => {
                if dir_stack.len() > 1 {
                    dir_stack.pop();
                }
                if in_path_mod_depth > 0 && dir_stack.len() <= in_path_mod_depth {
                    in_path_mod_depth = 0;
                }
                i += 1;
                continue;
            }
            _ => {}
        }
        let depth = dir_stack.len().saturating_sub(1);
        if tokens.is_punct(i, b'#')
            && i + 5 < tokens.len()
            && tokens.kind(i + 1) == Some(Kind::Open(b'['))
        {
            let attr_close = tokens.partner[i + 1];
            if attr_close == i + 5
                && tokens.is_ident(i + 2, "path")
                && tokens.is_punct(i + 3, b'=')
                && tokens.kind(i + 4) == Some(Kind::Literal)
            {
                let lit = tokens.spelling(i + 4);
                if let Some(rel) = lit.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
                    // Skip any subsequent outer attributes (`#[doc = ...]`, `#[cfg(...)]`) and visibility.
                    let mut j = attr_close + 1;
                    while j < tokens.len() {
                        if j + 1 < tokens.len()
                            && tokens.is_punct(j, b'#')
                            && tokens.kind(j + 1) == Some(Kind::Open(b'['))
                        {
                            j = tokens.partner[j + 1] + 1;
                        } else if tokens.kind(j) == Some(Kind::OuterDoc) {
                            j += 1;
                        } else {
                            break;
                        }
                    }
                    let vis_start = j;
                    if j < tokens.len() && tokens.is_ident(j, "pub") {
                        j += 1;
                        if j < tokens.len() && tokens.kind(j) == Some(Kind::Open(b'(')) {
                            j = tokens.partner[j] + 1;
                        }
                    }
                    if j + 2 < tokens.len()
                        && tokens.is_ident(j, "mod")
                        && tokens.kind(j + 1) == Some(Kind::Ident)
                    {
                        let cur_dir = dir_stack.last().map(|p| p.as_path()).unwrap_or(folder);
                        if tokens.kind(j + 2) == Some(Kind::Open(b'{')) {
                            // Inline module with `#[path = "..."]`: strip attribute and push directory.
                            let next = if rel.is_empty() {
                                cur_dir.to_path_buf()
                            } else {
                                cur_dir.join(rel)
                            };
                            if next.is_dir() {
                                edits.push((tokens.list[i].start, tokens.list[attr_close].end, String::new()));
                                pending_dir = Some(next);
                                if in_path_mod_depth == 0 {
                                    in_path_mod_depth = dir_stack.len();
                                }
                                i = attr_close + 1;
                                continue;
                            }
                        } else if tokens.is_punct(j + 2, b';') && (depth > 0 || in_path_mod_depth > 0) {
                            let target = cur_dir.join(rel);
                            if let Ok(mut contents) = std::fs::read_to_string(&target) {
                                if let Some(target_dir) = target.parent() {
                                    contents = inline_sibling_mods(&contents, target_dir);
                                }
                                let name = tokens.spelling(j + 1);
                                let between = &text[tokens.list[attr_close].end..tokens.list[vis_start].start];
                                let vis = &text[tokens.list[vis_start].start..tokens.list[j].start];
                                edits.push((
                                    tokens.list[i].start,
                                    tokens.list[j + 2].end,
                                    format!("{between}{vis}mod {name} {{\n{contents}\n}}"),
                                ));
                                i = j + 3;
                                continue;
                            }
                        }
                    }
                }
            }
        }
        i += 1;
    }
    if edits.is_empty() {
        return Ok(text);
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

fn inline_sibling_mods(contents: &str, dir: &Path) -> String {
    let mut out = String::with_capacity(contents.len());
    for line in contents.lines() {
        let trimmed = line.trim();
        let rest = trimmed
            .strip_prefix("pub(crate) ")
            .or_else(|| trimmed.strip_prefix("pub(super) "))
            .or_else(|| trimmed.strip_prefix("pub "))
            .unwrap_or(trimmed);
        if let Some(name) = rest.strip_prefix("mod ").and_then(|s| s.strip_suffix(';')) {
            let name = name.trim();
            if !name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
                let candidate = dir.join(format!("{name}.rs"));
                if let Ok(sub) = std::fs::read_to_string(&candidate) {
                    let vis = &trimmed[..trimmed.len() - rest.len()];
                    out.push_str(vis);
                    out.push_str("mod ");
                    out.push_str(name);
                    out.push_str(" {\n");
                    out.push_str(&sub);
                    out.push_str("\n}\n");
                    continue;
                }
            }
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

pub(super) fn rewrite_unsized_ref_wrappers(text: String) -> Result<String, String> {
    let has_sized = text.contains("Sized");
    let has_range = has_sized || text.contains("transparent");
    let has_nonnull = text.contains("NonNull");
    let has_arc_dyn = text.contains("Arc") && text.contains("dyn");
    let has_borrow = text.contains("Borrow");
    let has_equivalent = has_sized
        && text.contains("Equivalent<")
        && !text.contains("make_hash::<")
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
        || has_unsized_trait
        || has_fmt_args)
    {
        return Ok(text);
    }
    let tokens = Tokens::lex(&text)?;
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let mut rewritten_names: HashSet<String> = HashSet::new();

    if has_range {
        scan_range(&tokens, 0, tokens.len(), &mut edits, &mut rewritten_names);
        if !rewritten_names.is_empty() {
            scan_deref_impls(&tokens, 0, tokens.len(), &rewritten_names, &mut edits);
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

/// Rewrite `Arc<Wrapper<T, dyn Trait>>` (where `struct Wrapper<T, S: ?Sized>` is a user-defined
/// two-parameter two-field DST wrapper such as `flume`'s `Hook<T, S: ?Sized>(Option<Mutex<Option<T>>>, S)`)
/// into a sized two-`Arc` wrapper `__DgHookDyn<T>(Arc<Slot>, Arc<dyn Trait>)` so that `T` never
/// needs a `'static` bound just because `dyn Trait` is `'static`.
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
    format!(
        "#[str_form({str_alias})]\n#[slice_form({slice_alias})]\n#[dst_form({dst_alias})]\n#[sized_form({sized_alias})]\n{rewritten_item}\n\
         #[allow(non_camel_case_types)]\n{vis}type {str_alias}<{lt_list}>{where_tail} = {name}<{}>;\n\
         #[allow(non_camel_case_types)]\n{vis}type {slice_alias}<{lt_list}, __DgE{elem_bounds}>{where_tail} = {name}<{}>;\n\
         #[allow(non_camel_case_types)]\n{vis}type {dst_alias}<{lt_list}, __DgDst{elem_bounds}, __DgE{elem_bounds}>{where_tail} = {name}<{}>;\n\
         #[allow(non_camel_case_types)]\n{vis}type {sized_alias}<{lt_list}, {t}{elem_bounds}>{where_tail} = {name}<{}>;",
        str_args.join(", "),
        slice_args.join(", "),
        dst_args.join(", "),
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
    let has_arc = (0..tokens.len()).any(|i| tokens.is_ident(i, "Arc"));
    let has_rc = (0..tokens.len()).any(|i| tokens.is_ident(i, "Rc"));
    let has_cow = (0..tokens.len()).any(|i| tokens.is_ident(i, "Cow"));
    let alloc_cfg = if tokens.text.contains("#[cfg(feature = \"alloc\")]") {
        "#[cfg(feature = \"alloc\")]\n"
    } else {
        ""
    };
    let ref_name = format!("__DgRef_{name}");
    let box_name = format!("__DgBox_{name}");
    let arc_name = format!("__DgArc_{name}");
    let rc_name = format!("__DgRc_{name}");
    let cow_name = format!("__DgCow_{name}");

    // Preserve all outer attributes except `#[repr(transparent)]` (which moves onto the ref/box structs).
    let attr_start = tokens.list[first_attr].start;
    let struct_start = tokens.list[at].start;
    let kept_attrs = format!(
        "{}{}",
        &tokens.text[attr_start..repr_span.0],
        &tokens.text[repr_span.1..struct_start]
    );

    let has_derive_word = |word: &str| {
        kept_attrs.match_indices(word).any(|(pos, _)| {
            let before = kept_attrs[..pos].chars().next_back();
            let after = kept_attrs[pos + word.len()..].chars().next();
            !before.is_some_and(|c| c.is_alphanumeric() || c == '_')
                && !after.is_some_and(|c| c.is_alphanumeric() || c == '_')
        })
    };
    let mut ref_derives = vec!["Clone", "Copy"];
    for d in ["PartialEq", "Eq", "PartialOrd", "Ord", "Hash"] {
        if has_derive_word(d) {
            ref_derives.push(d);
        }
    }
    let ref_derive_attr = format!("#[derive({})]", ref_derives.join(", "));
    let ref_def = if is_tuple {
        format!(
            "#[repr(transparent)]\n{ref_derive_attr}\n#[allow(non_camel_case_types)]\n\
             {visibility}struct {ref_name}<'__dg>({field_vis}&'__dg str);"
        )
    } else {
        let fname = field_name.as_deref().unwrap_or("inner");
        format!(
            "#[repr(transparent)]\n{ref_derive_attr}\n#[allow(non_camel_case_types)]\n\
             {visibility}struct {ref_name}<'__dg> {{ {field_vis}{fname}: &'__dg str }}"
        )
    };

    let form_attr = |holder: &str, target: &str| -> String {
        if alloc_cfg.is_empty() {
            format!("#[form_in({holder}, {target})]\n")
        } else {
            format!("#[cfg_attr(feature = \"alloc\", form_in({holder}, {target}))]\n")
        }
    };
    let mut extra_attrs = String::new();
    let mut extra_defs = String::new();
    if has_box {
        extra_attrs.push_str(&form_attr("Box", &box_name));
        extra_defs.push_str(&format!(
            "\n{alloc_cfg}#[repr(transparent)]\n#[allow(non_camel_case_types)]\n\
             {visibility}struct {box_name}(Box<str>);\n\
             {alloc_cfg}impl core::ops::Deref for {box_name} {{\n\
                 type Target = {name};\n\
                 #[inline]\n\
                 fn deref(&self) -> &{name} {{\n\
                     unsafe {{ core::mem::transmute::<&str, &{name}>(&*self.0) }}\n\
                 }}\n\
             }}"
        ));
    }
    if has_arc {
        extra_attrs.push_str(&form_attr("Arc", &arc_name));
        extra_defs.push_str(&format!(
            "\n{alloc_cfg}#[repr(transparent)]\n#[allow(non_camel_case_types)]\n\
             {visibility}struct {arc_name}(Arc<str>);\n\
             {alloc_cfg}impl core::ops::Deref for {arc_name} {{\n\
                 type Target = {name};\n\
                 #[inline]\n\
                 fn deref(&self) -> &{name} {{\n\
                     unsafe {{ core::mem::transmute::<&str, &{name}>(&*self.0) }}\n\
                 }}\n\
             }}"
        ));
    }
    if has_rc {
        extra_attrs.push_str(&form_attr("Rc", &rc_name));
        extra_defs.push_str(&format!(
            "\n{alloc_cfg}#[repr(transparent)]\n#[allow(non_camel_case_types)]\n\
             {visibility}struct {rc_name}(Rc<str>);\n\
             {alloc_cfg}impl core::ops::Deref for {rc_name} {{\n\
                 type Target = {name};\n\
                 #[inline]\n\
                 fn deref(&self) -> &{name} {{\n\
                     unsafe {{ core::mem::transmute::<&str, &{name}>(&*self.0) }}\n\
                 }}\n\
             }}"
        ));
    }
    if has_cow {
        let mut owned_ty: Option<String> = None;
        for k in 0..tokens.len().saturating_sub(4) {
            if tokens.is_ident(k, "type")
                && tokens.is_ident(k + 1, "Owned")
                && tokens.is_punct(k + 2, b'=')
                && tokens.kind(k + 3) == Some(Kind::Ident)
            {
                owned_ty = Some(tokens.slice(k + 3, k + 3).to_string());
                break;
            }
        }
        if owned_ty.is_none() {
            if let Some(stem) = name.strip_suffix("Str") {
                let candidate = format!("{stem}String");
                if (0..tokens.len()).any(|k| tokens.is_ident(k, &candidate)) {
                    owned_ty = Some(candidate);
                }
            }
        }
        if let Some(owned) = owned_ty {
            extra_attrs.push_str(&form_attr("Cow", &cow_name));
            extra_defs.push_str(&format!(
                "\n{alloc_cfg}#[allow(non_camel_case_types)]\n\
                 {visibility}type {cow_name}<'__dg> = Cow<{ref_name}<'__dg>, {owned}>;"
            ));
        }
    }
    if tokens.text.contains(&format!("AsRef<{name}>")) {
        let as_ref_name = format!("__DgAsRef_{name}");
        extra_attrs.push_str(&format!("#[form_in(core::convert::AsRef, {as_ref_name})]\n"));
        extra_defs.push_str(&format!(
            "\n#[allow(non_camel_case_types)]\n\
             {visibility}trait {as_ref_name} {{\n\
                 fn as_ref(&self) -> &{name};\n\
             }}"
        ));
    }
    if tokens.text.contains("Borrow<") || tokens.text.contains("owned;") {
        let borrow_name = format!("__DgBorrow_{name}");
        extra_attrs.push_str(&format!("#[form_in(core::borrow::Borrow, {borrow_name})]\n"));
        extra_defs.push_str(&format!(
            "\n#[allow(non_camel_case_types)]\n\
             {visibility}trait {borrow_name} {{\n\
                 fn borrow(&self) -> &{name};\n\
             }}"
        ));
    }
    if tokens.text.contains(&format!("PartialEq<{name}>")) || tokens.text.contains("impl_cmp!") {
        let peq_name = format!("__DgPartialEq_{name}");
        let pord_name = format!("__DgPartialOrd_{name}");
        extra_attrs.push_str(&format!(
            "#[form_in(core::cmp::PartialEq, {peq_name})]\n\
             #[form_in(core::cmp::PartialOrd, {pord_name})]\n"
        ));
        extra_defs.push_str(&format!(
            "\n#[allow(non_camel_case_types)]\n\
             {visibility}trait {peq_name} {{\n\
                 fn eq(&self, other: &{name}) -> bool;\n\
                 fn ne(&self, other: &{name}) -> bool {{ !self.eq(other) }}\n\
             }}\n\
             #[allow(non_camel_case_types)]\n\
             {visibility}trait {pord_name}: {peq_name} {{\n\
                 fn partial_cmp(&self, other: &{name}) -> Option<core::cmp::Ordering>;\n\
                 fn lt(&self, other: &{name}) -> bool {{ matches!(self.partial_cmp(other), Some(core::cmp::Ordering::Less)) }}\n\
                 fn le(&self, other: &{name}) -> bool {{ matches!(self.partial_cmp(other), Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal)) }}\n\
                 fn gt(&self, other: &{name}) -> bool {{ matches!(self.partial_cmp(other), Some(core::cmp::Ordering::Greater)) }}\n\
                 fn ge(&self, other: &{name}) -> bool {{ matches!(self.partial_cmp(other), Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal)) }}\n\
             }}"
        ));
    }

    let replacement = format!(
        "{kept_attrs}#[ref_form({ref_name})]\n{extra_attrs}#[allow(dead_code)]\n\
         {visibility}enum {name} {{}}\n{ref_def}{extra_defs}"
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

fn scan_equivalent_queries(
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

/// Rewrites calls inside `fn ...(mut self: Box<Self>, ...)` that simultaneously borrow
/// `&mut self.<f1>` and another field `self.<f2>` so Rattle's borrow checker sees disjoint
/// fields through `&mut *self` rather than overlapping `Deref`/`DerefMut` calls on `Box`.
fn scan_box_self_disjoint_borrows(tokens: &Tokens, edits: &mut Vec<(usize, usize, String)>) {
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
fn scan_box_dyn_forwarding_impls(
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
        if !matches_bounds || text.contains(&format!("for Box<dyn {trait_name}")) {
            i = body_close + 1;
            continue;
        }
        let raw_body = &tokens.text[tokens.list[body_open].end..tokens.list[body_close].start];
        let rewritten_body = rewrite_box_dyn_forwarding_body(raw_body, param, trait_name);
        let param_remains = Tokens::lex(&rewritten_body)
            .map(|body_tokens| (0..body_tokens.len()).any(|k| body_tokens.is_ident(k, param)))
            .unwrap_or(true);
        if !param_remains {
            let unsafe_kw = if i > 0 && tokens.is_ident(i - 1, "unsafe") {
                "unsafe "
            } else {
                ""
            };
            let companion = format!(
                "\n\n{unsafe_kw}impl<'__dg> {trait_name} for Box<dyn {trait_name} + '__dg> {{{rewritten_body}}}"
            );
            let insert_at = tokens.list[body_close].end;
            edits.push((insert_at, insert_at, companion));
        }
        i = body_close + 1;
    }
}

/// Rewrite `T::method(self, args)` -> `self.method(args)`, `T::method(*self, args)` ->
/// `(*self).method(args)`, and remaining `T::` -> `Trait::` for `Box<dyn Trait>` forwarding.
fn rewrite_box_dyn_forwarding_body(body: &str, param: &str, trait_name: &str) -> String {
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
        let method = &after[..name_len];
        let tail = &after[name_len..];
        if !method.is_empty() && tail.starts_with("(*self") {
            let after_recv = &tail["(*self".len()..];
            if let Some(after_comma) = after_recv.strip_prefix(',') {
                out.push_str(&format!("(*self).{method}("));
                rest = after_comma.trim_start();
                continue;
            } else if after_recv.starts_with(')') {
                out.push_str(&format!("(*self).{method}("));
                rest = after_recv;
                continue;
            }
        } else if !method.is_empty() && tail.starts_with("(self") {
            let after_recv = &tail["(self".len()..];
            if let Some(after_comma) = after_recv.strip_prefix(',') {
                out.push_str(&format!("self.{method}("));
                rest = after_comma.trim_start();
                continue;
            } else if after_recv.starts_with(')') {
                out.push_str(&format!("self.{method}("));
                rest = after_recv;
                continue;
            }
        }
        out.push_str(&format!("{trait_name}::"));
        rest = after;
    }
    out.push_str(rest);
    out
}

/// When a crate writes `impl<D, B> From<Cow<'lt, B>> for Target where ..., B: ToOwned + ?Sized`,
/// emit companion impls for `Cow<'lt, str>` and `Cow<'lt, [u8]>` since Rattle represents those as
/// `CowStr` / `CowSlice` rather than `Cow<&B, B::Owned>`.
fn scan_cow_unsized_from_impls(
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

/// When a crate writes `impl<P> Trait for Pin<P> where P: DerefMut + Unpin, P::Target: Trait`
/// in a file that also defines `Pin<...Box<dyn Trait...>>`, emit companion impls for
/// `Pin<Box<dyn Trait + '__dg>>` and `Pin<Box<dyn Trait + Send + '__dg>>` since Rattle
/// represents `Pin<Box<dyn Trait>>` as `PinBoxDyn<D>` rather than `Pin<BoxDyn<D>>`.
fn scan_pin_box_dyn_impls(tokens: &Tokens, text: &str, edits: &mut Vec<(usize, usize, String)>) {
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
        if !raw_body.contains("(**self).") {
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
fn scan_unsized_param_traits(tokens: &Tokens, text: &str, edits: &mut Vec<(usize, usize, String)>) {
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
fn scan_box_dyn_subtrait_impls(tokens: &Tokens, text: &str, edits: &mut Vec<(usize, usize, String)>) {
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
fn scan_fmt_arguments_impls(tokens: &Tokens, edits: &mut Vec<(usize, usize, String)>) {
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
        let out = rewrite_unsized_ref_wrappers(input.to_string()).unwrap();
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
        let out = rewrite_unsized_ref_wrappers(input.to_string()).unwrap();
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
        let out = rewrite_unsized_ref_wrappers(input.to_string()).unwrap();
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
        let out = rewrite_unsized_ref_wrappers(input.to_string()).unwrap();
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
        let out = rewrite_unsized_ref_wrappers(input.to_string()).unwrap();
        assert!(out.contains("struct Hook<T, S>(Arc<Option<Mutex<Option<T>>>>, Arc<S>);"), "{out}");
        assert!(out.contains("__DgTail_Hook<T>"), "{out}");
        assert!(out.contains("pub(crate) struct __DgTail_Hook<T>"), "{out}");
        assert!(out.contains("pub fn fire_recv(&self) -> (T, &dyn Signal)"), "{out}");
        assert!(out.contains("pub fn signal(&self) -> &dyn Signal"), "{out}");
        assert!(out.contains("self.0.as_ref().as_ref().map("), "{out}");
    }

    #[test]
    fn rewrites_hash_eq_borrow_query_and_box_self_disjoint_borrows() {
        let input = r#"
impl<K, V> LimitedCache<K, V> {
    pub(crate) fn get<Q: Hash + Eq + ?Sized>(&self, k: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
    {
        self.map.get(k)
    }

    pub(crate) fn remove<Q: Hash + Eq + ?Sized>(&mut self, k: &Q) -> Option<V>
    where
        K: Borrow<Q>,
    {
        let value = self.map.remove(k)?;
        if let Some(index) = self.oldest.iter().position(|item| item.borrow() == k) {
            self.oldest.remove(index);
        }
        Some(value)
    }
}

impl State for ExpectFinished {
    fn handle<'m>(mut self: Box<Self>, cx: &mut Ctx) {
        emit_finished(&self.secrets, &mut self.transcript, cx.common);
    }
}
"#;
        let out = rewrite_unsized_ref_wrappers(input.to_string()).unwrap();
        assert!(out.contains("pub(crate) fn get<Q>(&self, k: Q) -> Option<&V>"), "{out}");
        assert!(out.contains("Q: std::lang::rust::collections::LooseEquivalent<K>"), "{out}");
        assert!(out.contains("std::lang::rust::collections::LooseEquivalent::equivalent(&k, item)"), "{out}");
        assert!(out.contains("{ let __dg_self = &mut *self; emit_finished(&__dg_self.secrets, &mut __dg_self.transcript, cx.common) }"), "{out}");
    }

    #[test]
    fn emits_box_dyn_subtrait_companion_impls() {
        let input = r#"
pub struct Upgraded {
    io: Rewind<Box<dyn Io + Send>>,
}

impl Read for Upgraded {
    fn poll_read(mut self: Pin<&mut Self>, cx: &mut Context<'_>, buf: ReadBufCursor<'_>) -> Poll<io::Result<()>> {
        Pin::new(&mut self.io).poll_read(cx, buf)
    }
}

impl Write for Upgraded {
    fn is_write_vectored(&self) -> bool {
        self.io.is_write_vectored()
    }
}

pub(super) trait Io: Read + Write + Unpin + 'static {}
"#;
        let out = rewrite_unsized_ref_wrappers(input.to_string()).unwrap();
        assert!(out.contains("impl Read for Box<dyn Io + Send>"), "{out}");
        assert!(out.contains("Pin::new((&mut *self).as_mut()).poll_read(cx, buf)"), "{out}");
        assert!(out.contains("impl Write for Box<dyn Io + Send>"), "{out}");
        assert!(out.contains("self.as_ref().is_write_vectored()"), "{out}");
    }

    #[test]
    fn skips_multi_type_param_traits_in_unsized_param_scan() {
        let input = r#"
pub unsafe trait Cast<Src: ?Sized, Dst: ?Sized>: Project<Src, Dst> {}
unsafe impl<T: ?Sized> Cast<T, [u8]> for AsBytesCast {}
"#;
        let out = rewrite_unsized_ref_wrappers(input.to_string()).unwrap();
        assert!(!out.contains("__DgSlice_Cast"), "multi-type-param trait should be skipped:\n{out}");
    }

    #[test]
    fn emits_box_dyn_forwarding_and_cow_unsized_from_companions() {
        let box_input = r#"
impl<T: ?Sized + ImageDecoder> ImageDecoder for Box<T> {
    fn dimensions(&self) -> (u32, u32) {
        (**self).dimensions()
    }
    fn read_image(self, buf: &mut [u8]) -> Result<(), ()> where Self: Sized {
        T::read_image_boxed(self, buf)
    }
}
"#;
        let box_out = rewrite_unsized_ref_wrappers(box_input.to_string()).unwrap();
        assert!(box_out.contains("impl<'__dg> ImageDecoder for Box<dyn ImageDecoder + '__dg>"), "{box_out}");
        assert!(box_out.contains("self.read_image_boxed(buf)"), "{box_out}");

        let cow_input = r#"
impl<D, B> From<Cow<'static, B>> for Full<D>
where
    D: Buf + From<&'static B> + From<B::Owned>,
    B: ToOwned + ?Sized,
{
    fn from(cow: Cow<'static, B>) -> Self {
        match cow {
            Cow::Borrowed(b) => Full::new(D::from(b)),
            Cow::Owned(o) => Full::new(D::from(o)),
        }
    }
}
"#;
        let cow_out = rewrite_unsized_ref_wrappers(cow_input.to_string()).unwrap();
        assert!(cow_out.contains("impl<D> From<Cow<'static, str>> for Full<D>"), "{cow_out}");
        assert!(cow_out.contains("D: Buf + From<&'static str> + From<String>"), "{cow_out}");
        assert!(cow_out.contains("impl<D> From<Cow<'static, [u8]>> for Full<D>"), "{cow_out}");
        assert!(cow_out.contains("D: Buf + From<&'static [u8]> + From<Vec<u8>>"), "{cow_out}");

        let pin_input = r#"
impl<P> AsyncRead for Pin<P>
where
    P: DerefMut + Unpin,
    P::Target: AsyncRead,
{
    fn poll_read(self: Pin<&mut Self>, cx: &mut Context<'_>, buf: &mut [u8]) -> Poll<Result<usize>> {
        self.get_mut().as_mut().poll_read(cx, buf)
    }
}
"#;
        let pin_out = rewrite_unsized_ref_wrappers(pin_input.to_string()).unwrap();
        assert!(
            pin_out.contains("impl<'__dg_ref, '__dg> AsyncRead for Pin<&'__dg_ref mut (dyn AsyncRead + '__dg)>"),
            "{pin_out}"
        );
        assert!(
            pin_out.contains("impl<'__dg_ref, '__dg> AsyncRead for Pin<&'__dg_ref mut (dyn AsyncRead + Send + '__dg)>"),
            "{pin_out}"
        );

        let hashlink_input = r#"
impl<'a, K, V, S> RawEntryBuilder<'a, K, V, S> {
    pub fn from_key<Q>(self, k: &Q) -> Option<(&'a K, &'a V)>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        let hash = hash_key(&self.map.hash_builder, k);
        self.from_key_hashed_nocheck(hash, k)
    }

    pub fn from_key_hashed_nocheck<Q>(self, hash: u64, k: &Q) -> Option<(&'a K, &'a V)>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        self.from_hash(hash, move |o| k.eq(o.borrow()))
    }
}
"#;
        let hl_out = rewrite_unsized_ref_wrappers(hashlink_input.to_string()).unwrap();
        assert!(hl_out.contains("pub fn from_key<Q>(self, k: Q)"), "{hl_out}");
        assert!(hl_out.contains("Q: std::lang::rust::collections::LooseEquivalent<K> + core::hash::Hash"), "{hl_out}");
        assert!(hl_out.contains("hash_key(&self.map.hash_builder, &k)"), "{hl_out}");
        assert!(hl_out.contains("pub fn from_key_hashed_nocheck<Q>(self, hash: u64, k: Q)"), "{hl_out}");
        assert!(hl_out.contains("std::lang::rust::collections::LooseEquivalent::equivalent(&k, o)"), "{hl_out}");

        let phf_input = r#"
impl<'a, K, V, T: ?Sized> Index<&'a T> for Map<K, V>
where
    T: Eq + PhfHash,
    K: PhfBorrow<T>,
{
    type Output = V;
    fn index(&self, k: &'a T) -> &V {
        self.get(k).expect("invalid key")
    }
}

impl<K, V> Map<K, V> {
    pub fn get<T: ?Sized>(&self, key: &T) -> Option<&V>
    where
        T: Eq + PhfHash,
        K: PhfBorrow<T>,
    {
        self.get_entry(key).map(|e| e.1)
    }

    pub fn get_entry<T: ?Sized>(&self, key: &T) -> Option<(&K, &V)>
    where
        T: Eq + PhfHash,
        K: PhfBorrow<T>,
    {
        let hashes = phf_shared::hash(key, &self.key);
        let entry = &self.entries[0];
        let b: &T = entry.0.borrow();
        if b == key { Some((&entry.0, &entry.1)) } else { None }
    }
}
"#;
        let phf_out = rewrite_unsized_ref_wrappers(phf_input.to_string()).unwrap();
        assert!(phf_out.contains("impl<K, V, T> Index<T> for Map<K, V>"), "{phf_out}");
        assert!(phf_out.contains("T: std::lang::rust::collections::LooseEqKey<K> + phf_shared::PhfHash"), "{phf_out}");
        assert!(phf_out.contains("pub fn get<T>(&self, key: T)"), "{phf_out}");
        assert!(phf_out.contains("phf_shared::hash(&key, &self.key)"), "{phf_out}");
        assert!(phf_out.contains("if std::lang::rust::collections::LooseEqKey::equivalent(&key, &entry.0)"), "{phf_out}");

        let indexmap_input = r#"
fn equivalent<'a, K, V, Q: ?Sized + Equivalent<K>>(
    key: &'a Q,
    entries: &'a [Bucket<K, V>],
) -> impl Fn(&usize) -> bool + use<'a, K, V, Q> {
    move |&i| Q::equivalent(key, &entries[i].key)
}

pub trait MutableKeys {
    type Key;
    fn get_full_mut2<Q>(&mut self, key: &Q) -> Option<usize>
    where
        Q: ?Sized + Hash + Equivalent<Self::Key>;
}

impl<K, V, S> IndexMap<K, V, S>
where
    S: BuildHasher,
{
    pub fn get_index_of<Q>(&self, key: &Q) -> Option<usize>
    where
        Q: ?Sized + Hash + Equivalent<K>,
    {
        let hash = self.hash(key);
        self.core.get_index_of(hash, key)
    }
}

impl<K, V, Q: ?Sized, S> Index<&Q> for IndexMap<K, V, S>
where
    Q: Hash + Equivalent<K>,
    S: BuildHasher,
{
    type Output = V;
    fn index(&self, key: &Q) -> &V {
        self.get(key).expect("no entry found for key")
    }
}
"#;
        let im_out = rewrite_unsized_ref_wrappers(indexmap_input.to_string()).unwrap();
        assert!(im_out.contains("fn equivalent<'a, K, V, Q: std::lang::rust::collections::LooseEqKey<K>>(\n    key: Q,"), "{im_out}");
        assert!(im_out.contains("std::lang::rust::collections::LooseEqKey::equivalent(&key, &entries[i].key)"), "{im_out}");
        assert!(im_out.contains("fn get_full_mut2<Q>(&mut self, key: Q) -> Option<usize>"), "{im_out}");
        assert!(im_out.contains("Q: std::lang::rust::collections::LooseEqKey<Self::Key> + core::hash::Hash;"), "{im_out}");
        assert!(im_out.contains("let hash = self.hash(&key);"), "{im_out}");
        assert!(im_out.contains("impl<K, V, Q, S> Index<&Q> for IndexMap<K, V, S>"), "{im_out}");
        assert!(im_out.contains("Q: core::cmp::Eq + core::hash::Hash, K: core::borrow::Borrow<Q>,"), "{im_out}");
        assert!(im_out.contains("impl<'__dg_str, K, V, S> Index<&'__dg_str str> for IndexMap<K, V, S>"), "{im_out}");
        assert!(im_out.contains("fn index(&self, key: &'__dg_str str) -> &V"), "{im_out}");
    }
}
