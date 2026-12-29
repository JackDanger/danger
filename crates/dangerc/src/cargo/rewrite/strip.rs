use super::super::cfg::Cfg;
use super::super::tokens::{Kind, Tokens};

/// Rewrites the files of one crate.
/// Evaluate `#[cfg(...)]` attributes immediately preceding a `match` arm (`Pattern => expr`),
/// because Rattle's parser does not accept `#[cfg]` on match arms in `.dg` files.
pub(super) fn eval_match_arm_cfgs(text: String, cfg: &Cfg) -> String {
    if !text.contains("cfg") || !text.contains("match") {
        return text;
    }
    let Ok(tokens) = Tokens::lex(&text) else {
        return text;
    };
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    scan_match_cfgs(&tokens, 0, tokens.len(), cfg, &mut edits);
    if edits.is_empty() {
        return text;
    }
    edits.sort_by_key(|&(start, _, _)| start);
    let mut out = String::with_capacity(text.len());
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
    out
}

fn scan_match_cfgs(
    tokens: &Tokens<'_>,
    start: usize,
    end: usize,
    cfg: &Cfg,
    edits: &mut Vec<(usize, usize, String)>,
) {
    let mut i = start;
    while i < end {
        if tokens.is_ident(i, "match") {
            let mut k = i + 1;
            let mut body_open = None;
            while k < end {
                match tokens.kind(k) {
                    Some(Kind::Open(b'{')) => {
                        body_open = Some(k);
                        break;
                    }
                    Some(Kind::Open(_)) => {
                        k = tokens.partner[k] + 1;
                        continue;
                    }
                    _ if tokens.is_punct(k, b';') => break,
                    _ => k += 1,
                }
            }
            if let Some(open) = body_open {
                let close = tokens.partner[open].min(end);
                scan_match_cfgs(tokens, i + 1, open, cfg, edits);
                scan_match_body(tokens, open + 1, close, cfg, edits);
                i = close + 1;
                continue;
            }
        }
        i += 1;
    }
}

fn scan_match_body(
    tokens: &Tokens<'_>,
    start: usize,
    end: usize,
    cfg: &Cfg,
    edits: &mut Vec<(usize, usize, String)>,
) {
    let mut i = start;
    while i < end {
        let arm_start = i;
        let mut cfg_attrs: Vec<(usize, usize, usize, usize)> = Vec::new();
        while i + 1 < end && tokens.is_punct(i, b'#') && tokens.kind(i + 1) == Some(Kind::Open(b'[')) {
            let attr_close = tokens.partner[i + 1];
            if i + 3 < attr_close
                && tokens.is_ident(i + 2, "cfg")
                && tokens.kind(i + 3) == Some(Kind::Open(b'('))
                && tokens.partner[i + 3] + 1 == attr_close
            {
                cfg_attrs.push((i, attr_close, i + 3, tokens.partner[i + 3]));
            }
            i = attr_close + 1;
        }
        // Find `=>` at top level of this match body.
        let mut j = i;
        let mut arrow = None;
        while j + 1 < end {
            if tokens.is_punct(j, b'=') && tokens.is_punct(j + 1, b'>') {
                arrow = Some(j);
                break;
            }
            if matches!(tokens.kind(j), Some(Kind::Open(_))) {
                j = tokens.partner[j] + 1;
                continue;
            }
            if tokens.is_punct(j, b',') || tokens.is_punct(j, b';') {
                break;
            }
            j += 1;
        }
        let Some(arrow_pos) = arrow else {
            break;
        };
        let body_start = arrow_pos + 2;
        let mut arm_end = body_start;
        if arm_end < end && tokens.kind(arm_end) == Some(Kind::Open(b'{')) {
            arm_end = tokens.partner[arm_end] + 1;
            if arm_end < end && tokens.is_punct(arm_end, b',') {
                arm_end += 1;
            }
        } else {
            while arm_end < end {
                if matches!(tokens.kind(arm_end), Some(Kind::Open(_))) {
                    arm_end = tokens.partner[arm_end] + 1;
                    continue;
                }
                if tokens.is_punct(arm_end, b',') {
                    arm_end += 1;
                    break;
                }
                arm_end += 1;
            }
        }
        let mut drop_arm = false;
        let mut eval_ok = true;
        for &(_, _, open_cfg, close_cfg) in &cfg_attrs {
            match cfg.holds(tokens, open_cfg + 1, close_cfg) {
                Ok(true) => {}
                Ok(false) => {
                    drop_arm = true;
                    break;
                }
                Err(_) => {
                    eval_ok = false;
                    break;
                }
            }
        }
        if eval_ok && !cfg_attrs.is_empty() {
            if drop_arm {
                edits.push((
                    tokens.list[arm_start].start,
                    tokens.list[arm_end.saturating_sub(1)].end,
                    String::new(),
                ));
                i = arm_end;
                continue;
            }
            for &(attr_start, attr_close, _, _) in &cfg_attrs {
                edits.push((tokens.list[attr_start].start, tokens.list[attr_close].end, String::new()));
            }
        }
        // Rewrite deprecated Rust 2015 inclusive range patterns (`a ... b`) to `a ..= b`.
        let mut p = i;
        while p + 2 < arrow_pos {
            if tokens.is_ident(p, "if") {
                break;
            }
            if tokens.is_punct(p, b'.')
                && tokens.is_punct(p + 1, b'.')
                && tokens.is_punct(p + 2, b'.')
                && tokens.list[p].end == tokens.list[p + 1].start
                && tokens.list[p + 1].end == tokens.list[p + 2].start
            {
                edits.push((tokens.list[p].start, tokens.list[p + 2].end, "..=".to_string()));
                p += 3;
                continue;
            }
            p += 1;
        }
        scan_match_cfgs(tokens, body_start, arm_end, cfg, edits);
        i = arm_end;
    }
}

/// Strips `#[cfg(test)] mod <name> { ... }` (and `#[cfg(test)] mod <name>;`) when `test`
/// is not enabled, so legacy Rust 2015/2018 syntax inside test modules doesn't fail Rattle's parser.
pub(super) fn strip_cfg_test_mods(text: String, cfg: &Cfg) -> String {
    if !text.contains("cfg") || !text.contains("test") || !text.contains("mod ") {
        return text;
    }
    let Ok(tokens) = Tokens::lex(&text) else {
        return text;
    };
    let mut edits: Vec<(usize, usize)> = Vec::new();
    let mut i = 0;
    while i + 6 < tokens.len() {
        if tokens.is_punct(i, b'#') && tokens.kind(i + 1) == Some(Kind::Open(b'[')) {
            let mut j = i;
            let mut has_disabled_test = false;
            while j + 1 < tokens.len()
                && tokens.is_punct(j, b'#')
                && tokens.kind(j + 1) == Some(Kind::Open(b'['))
            {
                let close = tokens.partner[j + 1];
                if j + 3 < close
                    && tokens.is_ident(j + 2, "cfg")
                    && tokens.kind(j + 3) == Some(Kind::Open(b'('))
                    && tokens.partner[j + 3] + 1 == close
                {
                    let inner_open = j + 3;
                    let inner_close = tokens.partner[inner_open];
                    if inner_open + 2 == inner_close
                        && tokens.is_ident(inner_open + 1, "test")
                        && matches!(cfg.holds(&tokens, inner_open + 1, inner_close), Ok(false))
                    {
                        has_disabled_test = true;
                    }
                }
                j = close + 1;
            }
            if has_disabled_test
                && j + 2 < tokens.len()
                && tokens.is_ident(j, "mod")
                && tokens.kind(j + 1) == Some(Kind::Ident)
            {
                if tokens.kind(j + 2) == Some(Kind::Open(b'{')) {
                    let mod_close = tokens.partner[j + 2];
                    edits.push((tokens.list[i].start, tokens.list[mod_close].end));
                    i = mod_close + 1;
                    continue;
                } else if tokens.is_punct(j + 2, b';') {
                    edits.push((tokens.list[i].start, tokens.list[j + 2].end));
                    i = j + 3;
                    continue;
                }
            }
            i = j;
            continue;
        }
        i += 1;
    }
    if edits.is_empty() {
        return text.to_string();
    }
    let mut out = String::with_capacity(text.len());
    let mut cursor = 0;
    for (start, end) in edits {
        if start < cursor {
            continue;
        }
        out.push_str(&text[cursor..start]);
        cursor = end;
    }
    out.push_str(&text[cursor..]);
    out
}

pub(super) fn exported_use_pair(tokens: &Tokens, start: usize, end: usize) -> Option<(String, String)> {
    if start >= end {
        return None;
    }
    let last = end - 1;
    if tokens.kind(last) != Some(Kind::Ident) {
        return None;
    }
    let exported = tokens.spelling(last).trim_start_matches("r#").to_string();
    if end >= start + 3
        && tokens.is_ident(end - 2, "as")
        && tokens.kind(end - 3) == Some(Kind::Ident)
    {
        let original = tokens.spelling(end - 3).trim_start_matches("r#").to_string();
        return Some((exported, original));
    }
    Some((exported.clone(), exported))
}

