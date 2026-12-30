use crate::fx::{FxHashMap, FxHashSet};
use crate::sha256::Hasher;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::Instant;

pub struct ShardCache<'a> {
    pub dir: &'a Path,
    pub salt: &'a str,
}

fn fnv64(bytes: &[u8]) -> u64 {
    let mut h = 0xcbf29ce484222325u64;
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

fn strip_private_linkage(s: &str) -> &str {
    s.strip_prefix("internal ")
        .or_else(|| s.strip_prefix("private "))
        .unwrap_or(s)
}

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'$' | b'-')
}

fn extract_at_symbol(s: &str) -> Option<&str> {
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'@' {
            let start = i;
            i += 1;
            if i < bytes.len() && bytes[i] == b'"' {
                i += 1;
                while i < bytes.len() && bytes[i] != b'"' {
                    i += 1;
                }
                if i < bytes.len() {
                    i += 1;
                    return Some(&s[start..i]);
                }
            } else {
                let id_start = i;
                while i < bytes.len() && is_ident_byte(bytes[i]) {
                    i += 1;
                }
                if i > id_start {
                    return Some(&s[start..i]);
                }
            }
        } else {
            i += 1;
        }
    }
    None
}

fn extract_func_name(line: &str) -> Option<&str> {
    let bytes = line.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'@' {
            let start = i;
            i += 1;
            if i < bytes.len() && bytes[i] == b'"' {
                i += 1;
                while i < bytes.len() && bytes[i] != b'"' {
                    i += 1;
                }
                if i < bytes.len() {
                    i += 1;
                    let end = i;
                    let mut j = end;
                    while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                        j += 1;
                    }
                    if j < bytes.len() && bytes[j] == b'(' {
                        return Some(&line[start..end]);
                    }
                }
            } else {
                let id_start = i;
                while i < bytes.len() && is_ident_byte(bytes[i]) {
                    i += 1;
                }
                if i > id_start {
                    let end = i;
                    let mut j = end;
                    while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                        j += 1;
                    }
                    if j < bytes.len() && bytes[j] == b'(' {
                        return Some(&line[start..end]);
                    }
                }
            }
        } else {
            i += 1;
        }
    }
    None
}

fn make_global_decl(line: &str, visibility: &str) -> Option<(String, String)> {
    let trimmed = line.trim_end_matches(['\r', '\n']);
    let name = extract_at_symbol(trimmed)?;
    if !trimmed.starts_with(name) {
        return None;
    }
    let after_name = trimmed[name.len()..].trim_start();
    let mut rest = after_name.strip_prefix('=')?.trim_start();
    if name == "@llvm.used" || rest.starts_with("appending ") {
        return None;
    }
    rest = strip_private_linkage(rest);
    if let Some(r) = rest.strip_prefix("external ") {
        rest = r;
    }
    let tl = if let Some(after_tl) = rest.strip_prefix("thread_local") {
        let after_tl = if let Some(paren) = after_tl.strip_prefix('(') {
            if let Some(close) = paren.find(')') {
                &paren[close + 1..]
            } else {
                after_tl
            }
        } else {
            after_tl
        };
        if let Some(r) = after_tl.strip_prefix(' ') {
            rest = r.trim_start();
            "thread_local "
        } else {
            ""
        }
    } else {
        ""
    };
    if let Some(r) = rest.strip_prefix("unnamed_addr ") {
        rest = r;
    } else if let Some(r) = rest.strip_prefix("local_unnamed_addr ") {
        rest = r;
    }
    for kind in ["constant ", "global "] {
        if let Some(body) = rest.strip_prefix(kind) {
            let bytes = body.as_bytes();
            let mut depth = 0usize;
            let mut in_str = false;
            let mut i = 0;
            while i < bytes.len() {
                let ch = bytes[i];
                if ch == b'"' && (i == 0 || bytes[i - 1] != b'\\') {
                    in_str = !in_str;
                } else if !in_str {
                    match ch {
                        b'{' | b'[' | b'(' | b'<' => depth += 1,
                        b'}' | b']' | b')' | b'>' => depth = depth.saturating_sub(1),
                        b' ' if depth == 0 => break,
                        _ => {}
                    }
                }
                i += 1;
            }
            let ty = &body[..i];
            return Some((name.to_string(), format!("{name} = external {visibility}{tl}{kind}{ty}\n")));
        }
    }
    Some((name.to_string(), format!("{name} = external {visibility}{rest}\n")))
}

fn rewrite_declare_line(line: &str) -> String {
    if let Some(rest) = line.strip_prefix("declare ") {
        let rest = strip_private_linkage(rest);
        format!("declare {rest}")
    } else {
        line.to_string()
    }
}

fn rewrite_global_line(line: &str) -> String {
    let Some(eq) = line.find('=') else {
        return line.to_string();
    };
    let lhs = &line[..=eq];
    let rhs = &line[eq + 1..];
    let trimmed = rhs.trim_start_matches(' ');
    let stripped = strip_private_linkage(trimmed);
    if stripped.len() == trimmed.len() {
        line.to_string()
    } else {
        format!("{lhs} hidden {stripped}")
    }
}

fn scan_refs<'a>(
    text: &'a str,
    sym_refs: &mut FxHashSet<&'a str>,
    meta_refs: &mut FxHashSet<usize>,
) {
    let bytes = text.as_bytes();
    let len = bytes.len();
    let mut i = 0;
    while i < len {
        match bytes[i] {
            b'@' => {
                let start = i;
                i += 1;
                if i < len && bytes[i] == b'"' {
                    i += 1;
                    while i < len && bytes[i] != b'"' {
                        i += 1;
                    }
                    if i < len {
                        i += 1;
                        sym_refs.insert(&text[start..i]);
                    }
                } else {
                    let id_start = i;
                    while i < len && is_ident_byte(bytes[i]) {
                        i += 1;
                    }
                    if i > id_start {
                        sym_refs.insert(&text[start..i]);
                    }
                }
            }
            b'!' => {
                i += 1;
                let num_start = i;
                while i < len && bytes[i].is_ascii_digit() {
                    i += 1;
                }
                if i > num_start
                    && (i == len || !(bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_'))
                    && let Ok(id) = text[num_start..i].parse::<usize>()
                {
                    meta_refs.insert(id);
                }
            }
            _ => i += 1,
        }
    }
}

fn parse_meta_def(line: &str) -> Option<usize> {
    let rest = line.strip_prefix('!')?;
    let bytes = rest.as_bytes();
    let mut i = 0;
    while i < bytes.len() && bytes[i].is_ascii_digit() {
        i += 1;
    }
    if i == 0 {
        return None;
    }
    let after = rest[i..].trim_start();
    if after.starts_with('=') {
        rest[..i].parse::<usize>().ok()
    } else {
        None
    }
}

const COPIED_CONSTANT_BYTES: usize = 4096;
const COPIED_LINES: usize = 120;
const COPIED_INLINE_LINES: usize = 600;

fn module_prefix(name: &str) -> &str {
    let s = name.strip_prefix("@\"").unwrap_or_else(|| name.strip_prefix('@').unwrap_or(name));
    let s = s.strip_suffix('"').unwrap_or(s);
    let end = s.find(['<', '#']).unwrap_or(s.len());
    let path = &s[..end];
    let Some(last_sep) = path.rfind("::") else {
        return path;
    };
    let parent = &path[..last_sep];
    let mut seps = 0usize;
    let mut idx = 0usize;
    let bytes = parent.as_bytes();
    while idx + 1 < bytes.len() {
        if bytes[idx] == b':' && bytes[idx + 1] == b':' {
            seps += 1;
            if seps == 3 {
                return &parent[..idx];
            }
            idx += 2;
        } else {
            idx += 1;
        }
    }
    parent
}

/// A shard may take this much text for one group of functions, however small the program is.
const SMALLEST_GROUP_LIMIT: usize = 1 << 16;

struct Func {
    name: String,
    text: String,
    signature: usize,
    decl_end: usize,
    private: bool,
    copied: bool,
}

impl Func {
    fn new(name: String, text: String) -> Self {
        let start = "define ".len();
        let private_linkage = text.get(start..).map_or(0, |rest| rest.len() - strip_private_linkage(rest).len());
        let first_nl = text.find('\n').unwrap_or(text.len());
        let header = &text[..first_nl];
        let sig_trimmed = header.trim_end();
        let sig_trimmed = sig_trimmed.strip_suffix('{').unwrap_or(sig_trimmed).trim_end();
        let sig_trimmed = sig_trimmed.strip_suffix(PERSONALITY).unwrap_or(sig_trimmed);
        let decl_end = sig_trimmed.len().max(start + private_linkage);
        let attributes = header.rfind(") ").map_or("", |at| &header[at..]);
        let has = |word: &str| attributes.split(' ').any(|found| found == word);
        let limit = if has("inlinehint") || has("alwaysinline") { COPIED_INLINE_LINES } else { COPIED_LINES };
        let copied = private_linkage > 0
            && !has("cold")
            && !has("noinline")
            && !attributes.contains(" section ")
            && text.bytes().filter(|&byte| byte == b'\n').take(limit + 1).count() <= limit;
        Func { name, text, signature: start + private_linkage, decl_end, private: private_linkage > 0, copied }
    }

    fn definition(&self, linkage: Linkage) -> [&str; 2] {
        let head = match linkage {
            Linkage::Shared if self.private => "define hidden ",
            Linkage::Shared => "define ",
            Linkage::Internal => "define internal ",
            Linkage::Copy => "define available_externally hidden ",
        };
        [head, &self.text[self.signature..]]
    }

    fn declaration(&self) -> [&str; 3] {
        let head = if self.private { "declare hidden " } else { "declare " };
        [head, &self.text[self.signature..self.decl_end], "\n"]
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Linkage {
    /// Other shards refer to it.
    Shared,
    /// Only its own shard does, so LLVM may specialize it, or drop it once inlined.
    Internal,
    /// Another shard has the definition. This one is for inlining.
    Copy,
}

/// Which functions each shard holds.
struct Partition {
    shards: Vec<Vec<(usize, Linkage)>>,
}

impl Partition {
    /// A function that only one other function refers to goes to that function's shard, so LLVM
    /// inlines it as it would in one module. The rest go by their names' hashes, which keeps a
    /// shard the same, and its object cached, when functions elsewhere change.
    fn new(funcs: &[Func], refs: &[&[usize]], from_globals: &HashSet<usize>, count: usize, copies: bool) -> Self {
        let mut referrers: Vec<Option<usize>> = vec![None; funcs.len()];
        let mut is_root = vec![false; funcs.len()];
        for (from, targets) in refs.iter().enumerate() {
            for &to in *targets {
                if referrers[to].is_some() {
                    is_root[to] = true;
                }
                referrers[to] = Some(from);
            }
        }
        for (index, referrer) in referrers.iter().enumerate() {
            is_root[index] |= referrer.is_none() || from_globals.contains(&index);
        }
        let total: usize = funcs.iter().map(|func| func.text.len()).sum();
        let largest_group = ((total / count).next_power_of_two() / 2).max(SMALLEST_GROUP_LIMIT);
        let max_module_bytes = largest_group;
        let mut module_bytes: FxHashMap<&str, usize> = FxHashMap::default();
        for (index, func) in funcs.iter().enumerate() {
            if is_root[index] {
                *module_bytes.entry(module_prefix(&func.name)).or_insert(0) += func.text.len();
            }
        }
        let mut home = vec![usize::MAX; funcs.len()];
        let mut roots: Vec<usize> = (0..funcs.len()).filter(|&index| is_root[index]).collect();
        roots.extend((0..funcs.len()).filter(|&index| !is_root[index]));
        let mut queue = std::collections::VecDeque::from(roots);
        while let Some(root) = queue.pop_front() {
            if home[root] != usize::MAX {
                continue;
            }
            let prefix = module_prefix(&funcs[root].name);
            let mbytes = module_bytes.get(prefix).copied().unwrap_or(0);
            let bucket = if mbytes <= max_module_bytes && !prefix.is_empty() {
                (fnv64(prefix.as_bytes()) as usize) % count
            } else {
                let splits = mbytes.div_ceil(max_module_bytes).max(1);
                let sub = (fnv64(funcs[root].name.as_bytes()) as usize) % splits;
                ((fnv64(prefix.as_bytes()) as usize).wrapping_add(sub.wrapping_mul(0x9e3779b9))) % count
            };
            let mut group = vec![root];
            let mut size = 0;
            while let Some(index) = group.pop() {
                if home[index] != usize::MAX {
                    continue;
                }
                size += funcs[index].text.len();
                if size > largest_group && index != root {
                    queue.push_front(index);
                    continue;
                }
                home[index] = bucket;
                group.extend(refs[index].iter().copied().filter(|&to| !is_root[to]));
            }
        }

        let mut shards: Vec<Vec<usize>> = vec![Vec::new(); count];
        for (index, &bucket) in home.iter().enumerate() {
            shards[bucket].push(index);
        }
        let shared: Vec<AtomicBool> = (0..funcs.len())
            .map(|index| AtomicBool::new(!funcs[index].private || from_globals.contains(&index)))
            .collect();
        let workers = std::thread::available_parallelism().map_or(8, |p| p.get()).min(count).max(1);
        let chunk = count.div_ceil(workers).max(1);
        let copied: Vec<Vec<usize>> = std::thread::scope(|scope| {
            let shared = &shared;
            let home = &home;
            let handles: Vec<_> = shards
                .chunks(chunk)
                .enumerate()
                .map(|(ci, slice)| {
                    let base = ci * chunk;
                    scope.spawn(move || {
                        slice
                            .iter()
                            .enumerate()
                            .map(|(offset, shard)| {
                                let bucket = base + offset;
                                let mut seen: FxHashSet<usize> = FxHashSet::default();
                                let mut queue: Vec<usize> = shard.clone();
                                while let Some(index) = queue.pop() {
                                    for &to in refs[index] {
                                        if home[to] == bucket {
                                            continue;
                                        }
                                        shared[to].store(true, Ordering::Relaxed);
                                        if copies && funcs[to].copied && seen.insert(to) {
                                            queue.push(to);
                                        }
                                    }
                                }
                                seen.into_iter().collect::<Vec<usize>>()
                            })
                            .collect::<Vec<_>>()
                    })
                })
                .collect();
            handles.into_iter().flat_map(|h| h.join().unwrap()).collect()
        });
        let pairs: Vec<(Vec<usize>, Vec<usize>)> = shards.into_iter().zip(copied).collect();
        let shards = std::thread::scope(|scope| {
            let shared = &shared;
            let handles: Vec<_> = pairs
                .chunks(chunk)
                .map(|slice| {
                    scope.spawn(move || {
                        slice
                            .iter()
                            .map(|(own, copied)| {
                                let own_iter = own.iter().map(|&index| {
                                    let linkage = if shared[index].load(Ordering::Relaxed) {
                                        Linkage::Shared
                                    } else {
                                        Linkage::Internal
                                    };
                                    (index, linkage)
                                });
                                let mut all: Vec<(usize, Linkage)> = own_iter
                                    .chain(copied.iter().map(|&index| (index, Linkage::Copy)))
                                    .collect();
                                all.sort_unstable_by(|a, b| funcs[a.0].name.cmp(&funcs[b.0].name));
                                all
                            })
                            .collect::<Vec<_>>()
                    })
                })
                .collect();
            handles.into_iter().flat_map(|h| h.join().unwrap()).collect()
        });
        Partition { shards }
    }
}

struct FuncScan<'a> {
    func_refs: Vec<usize>,
    other_syms: Vec<&'a str>,
    meta_refs: Vec<usize>,
}

fn scan_functions<'a>(funcs: &'a [Func], by_name: &FxHashMap<&'a str, usize>) -> Vec<FuncScan<'a>> {
    let workers = std::thread::available_parallelism().map_or(8, |p| p.get());
    let chunk = funcs.len().div_ceil(workers).max(1);
    std::thread::scope(|scope| {
        let parts: Vec<_> = funcs
            .chunks(chunk)
            .map(|chunk| {
                scope.spawn(move || {
                    chunk
                        .iter()
                        .map(|func| {
                            let (mut syms, mut metas) = (FxHashSet::default(), FxHashSet::default());
                            scan_refs(&func.text, &mut syms, &mut metas);
                            syms.remove(func.name.as_str());
                            let mut func_refs = Vec::new();
                            let mut other_syms = Vec::new();
                            for sym in syms {
                                if let Some(&idx) = by_name.get(sym) {
                                    func_refs.push(idx);
                                } else {
                                    other_syms.push(sym);
                                }
                            }
                            func_refs.sort_unstable();
                            FuncScan {
                                func_refs,
                                other_syms,
                                meta_refs: metas.into_iter().collect(),
                            }
                        })
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        parts.into_iter().flat_map(|part| part.join().unwrap()).collect()
    })
}

/// What ends the header of a function in a build that unwinds. A declaration takes none.
const PERSONALITY: &str = " personality ptr @rattle_personality";

pub struct Sharder {
    header: String,
    /// `module asm`, which defines its symbols in whichever one shard has it.
    module_asm: String,
    globals_defs: String,
    global_decl_map: FxHashMap<String, String>,
    constant_copies: FxHashMap<String, String>,
    func_decl_map: FxHashMap<String, String>,
    raw_funcs: Vec<String>,
    funcs: Vec<Func>,
    seen_funcs: FxHashSet<String>,
    dup_funcs: usize,
    attr_lines: String,
    meta_defs: BTreeMap<usize, String>,
    seen_body: bool,
    in_func: bool,
    cur_func_name: String,
    cur_func_body: String,
}

impl Sharder {
    pub fn new() -> Self {
        Self {
            header: String::new(),
            module_asm: String::new(),
            globals_defs: String::new(),
            global_decl_map: FxHashMap::default(),
            constant_copies: FxHashMap::default(),
            func_decl_map: FxHashMap::default(),
            raw_funcs: Vec::new(),
            funcs: Vec::new(),
            seen_funcs: FxHashSet::default(),
            dup_funcs: 0,
            attr_lines: String::new(),
            meta_defs: BTreeMap::new(),
            seen_body: false,
            in_func: false,
            cur_func_name: String::new(),
            cur_func_body: String::new(),
        }
    }

    pub fn push_defined_function(&mut self, mut text: String) {
        if text.is_empty() {
            return;
        }
        if text.starts_with("define ") && text.trim_end().ends_with('}') && text.contains('\n') {
            self.seen_body = true;
            if !text.ends_with('\n') {
                text.push('\n');
            }
            self.raw_funcs.push(text);
        } else {
            self.push_chunk(&text);
        }
    }

    fn finish_raw_funcs(&mut self) {
        let raw = std::mem::take(&mut self.raw_funcs);
        if raw.is_empty() {
            return;
        }
        let workers = std::thread::available_parallelism().map_or(8, |p| p.get());
        let chunk = raw.len().div_ceil(workers).max(1);
        let parsed: Vec<Func> = std::thread::scope(|scope| {
            let mut it = raw.into_iter();
            let mut handles = Vec::new();
            let mut base = self.funcs.len();
            loop {
                let batch: Vec<String> = it.by_ref().take(chunk).collect();
                if batch.is_empty() {
                    break;
                }
                let start_idx = base;
                base += batch.len();
                handles.push(scope.spawn(move || {
                    batch
                        .into_iter()
                        .enumerate()
                        .map(|(i, text)| {
                            let first_nl = text.find('\n').unwrap_or(text.len());
                            let name = extract_func_name(&text[..first_nl])
                                .map(str::to_string)
                                .unwrap_or_else(|| format!("__anon_{}", start_idx + i));
                            Func::new(name, text)
                        })
                        .collect::<Vec<_>>()
                }));
            }
            handles.into_iter().flat_map(|h| h.join().unwrap()).collect()
        });
        self.seen_funcs.reserve(parsed.len());
        self.funcs.reserve(parsed.len());
        for func in parsed {
            if self.seen_funcs.insert(func.name.clone()) {
                self.funcs.push(func);
            } else {
                self.dup_funcs += 1;
            }
        }
    }

    /// Records the declaration that other shards see of the function `header` defines.
    fn declare_defined(&mut self, header: &str) -> String {
        let name = extract_func_name(header)
            .map(str::to_string)
            .unwrap_or_else(|| format!("__anon_{}", self.funcs.len()));
        let sig = header.trim_end();
        let sig = sig.strip_suffix('{').unwrap_or(sig).trim_end();
        let sig = sig.strip_suffix(PERSONALITY).unwrap_or(sig);
        if let Some(rest) = sig.strip_prefix("define ") {
            let shown = strip_private_linkage(rest);
            let visibility = if shown.len() < rest.len() { "hidden " } else { "" };
            self.func_decl_map.insert(name.clone(), format!("declare {visibility}{shown}\n"));
        }
        name
    }

    fn push_func(&mut self, name: String, text: String) {
        if self.seen_funcs.insert(name.clone()) {
            self.funcs.push(Func::new(name, text));
        } else {
            self.dup_funcs += 1;
        }
    }

    pub fn push_chunk(&mut self, chunk: &str) {
        if chunk.is_empty() {
            return;
        }
        for raw_line in chunk.split_inclusive('\n') {
            self.push_line(raw_line);
        }
    }

    pub fn push_line(&mut self, line: &str) {
        let with_nl;
        let line = if line.ends_with('\n') {
            line
        } else {
            with_nl = format!("{line}\n");
            with_nl.as_str()
        };

        if self.in_func {
            self.cur_func_body.push_str(line);
            if line.trim_end() == "}" {
                self.in_func = false;
                let name = std::mem::take(&mut self.cur_func_name);
                let body = std::mem::take(&mut self.cur_func_body);
                self.push_func(name, body);
            }
            return;
        }

        if line.starts_with("define ") {
            self.seen_body = true;
            self.cur_func_name = self.declare_defined(line);
            self.cur_func_body.clear();
            self.cur_func_body.push_str(line);
            self.in_func = true;
            return;
        }

        if line.starts_with("declare ") {
            self.seen_body = true;
            let rewritten = rewrite_declare_line(line);
            if let Some(name) = extract_func_name(&rewritten) {
                self.func_decl_map.insert(name.to_string(), rewritten);
            }
            return;
        }

        if line.starts_with('@') {
            self.seen_body = true;
            let rewritten = rewrite_global_line(line);
            let private = rewritten.len() != line.len();
            if let Some((name, decl)) = make_global_decl(&rewritten.replacen("= hidden ", "= ", 1), if private { "hidden " } else { "" }) {
                if private && line.len() <= COPIED_CONSTANT_BYTES && rewritten.contains("= hidden constant ") && !rewritten.contains(", section ") {
                    let copy = rewritten.replacen("= hidden constant ", "= available_externally hidden constant ", 1);
                    self.constant_copies.insert(name.clone(), copy);
                }
                self.global_decl_map.insert(name, decl);
            }
            self.globals_defs.push_str(&rewritten);
            return;
        }

        if line.starts_with("attributes #") {
            self.attr_lines.push_str(line);
            return;
        }

        if line.starts_with('!') {
            if let Some(id) = parse_meta_def(line) {
                self.meta_defs.insert(id, line.to_string());
            } else {
                self.attr_lines.push_str(line);
            }
            return;
        }

        if line.starts_with("module asm ") {
            self.module_asm.push_str(line);
            return;
        }

        if !self.seen_body || line.trim_start().starts_with('%') {
            self.header.push_str(line);
        }
    }

    pub fn write_to(mut self, out_dir: &Path, num_shards: usize, copies: bool, cache: Option<&ShardCache<'_>>) -> Result<(), String> {
        let t0 = Instant::now();
        self.finish_raw_funcs();
        self.seen_funcs = FxHashSet::default();
        fs::create_dir_all(out_dir).map_err(|e| format!("{}: {e}", out_dir.display()))?;
        if let Some(c) = cache {
            fs::create_dir_all(c.dir).map_err(|e| format!("{}: {e}", c.dir.display()))?;
        }
        let n = num_shards.min(self.funcs.len().max(1)).max(1);
        let total_funcs = self.funcs.len();
        let funcs = &self.funcs;
        let by_name: FxHashMap<&str, usize> = funcs
            .iter()
            .enumerate()
            .map(|(index, func)| (func.name.as_str(), index))
            .collect();
        let scans = scan_functions(funcs, &by_name);
        let refs: Vec<&[usize]> = scans.iter().map(|s| s.func_refs.as_slice()).collect();
        let from_globals = {
            let (mut syms, mut metas) = (FxHashSet::default(), FxHashSet::default());
            scan_refs(&self.globals_defs, &mut syms, &mut metas);
            syms.iter().filter_map(|sym| by_name.get(sym).copied()).collect::<HashSet<usize>>()
        };
        let partition = Partition::new(funcs, &refs, &from_globals, n, copies);
        let copied_funcs: usize = partition.shards.iter().flatten().filter(|(_, linkage)| *linkage == Linkage::Copy).count();

        let header = &self.header;
        let module_asm = &self.module_asm;
        let globals_defs = &self.globals_defs;
        let global_decl_map = &self.global_decl_map;
        let constant_copies = &self.constant_copies;
        let func_decl_map = &self.func_decl_map;
        let attr_lines = &self.attr_lines;
        let meta_defs = &self.meta_defs;

        let collect_meta = |initial_meta: &FxHashSet<usize>| -> Vec<usize> {
            if initial_meta.is_empty() || meta_defs.is_empty() {
                return Vec::new();
            }
            let mut seen: BTreeSet<usize> = initial_meta.iter().copied().collect();
            let mut queue: Vec<usize> = initial_meta.iter().copied().collect();
            let mut dummy_syms = FxHashSet::default();
            while let Some(mid) = queue.pop() {
                if let Some(line) = meta_defs.get(&mid) {
                    let mut sub = FxHashSet::default();
                    scan_refs(line, &mut dummy_syms, &mut sub);
                    for s in sub {
                        if seen.insert(s) {
                            queue.push(s);
                        }
                    }
                }
            }
            seen.into_iter().collect()
        };

        let hits = AtomicUsize::new(0);
        let misses = AtomicUsize::new(0);

        enum ShardOutcome {
            Hit(PathBuf),
            Miss(PathBuf, PathBuf),
            NoCache,
        }

        type EmitFn<'a> = dyn Fn(&mut dyn FnMut(&[u8])) + 'a;
        let emit_or_hit = |shard_path: &Path, emit_parts: &EmitFn<'_>| -> Result<ShardOutcome, String> {
            if let Some(c) = cache {
                let mut hasher = Hasher::new();
                hasher.update(c.salt.as_bytes());
                hasher.update(b"\n");
                emit_parts(&mut |bytes| hasher.update(bytes));
                let key = hasher.finish_hex();
                let cached = c.dir.join(format!("{key}.o"));
                if cached.is_file() {
                    hits.fetch_add(1, Ordering::Relaxed);
                    return Ok(ShardOutcome::Hit(cached));
                }
                let file = File::create(shard_path).map_err(|e| format!("{}: {e}", shard_path.display()))?;
                let mut out = BufWriter::with_capacity(256 * 1024, file);
                let mut write_err: Option<std::io::Error> = None;
                emit_parts(&mut |bytes| {
                    if write_err.is_none()
                        && let Err(e) = out.write_all(bytes)
                    {
                        write_err = Some(e);
                    }
                });
                if let Some(e) = write_err {
                    return Err(format!("{}: {e}", shard_path.display()));
                }
                out.flush().map_err(|e| format!("{}: {e}", shard_path.display()))?;
                misses.fetch_add(1, Ordering::Relaxed);
                Ok(ShardOutcome::Miss(shard_path.to_path_buf(), cached))
            } else {
                let file = File::create(shard_path).map_err(|e| format!("{}: {e}", shard_path.display()))?;
                let mut out = BufWriter::with_capacity(256 * 1024, file);
                let mut write_err: Option<std::io::Error> = None;
                emit_parts(&mut |bytes| {
                    if write_err.is_none()
                        && let Err(e) = out.write_all(bytes)
                    {
                        write_err = Some(e);
                    }
                });
                if let Some(e) = write_err {
                    return Err(format!("{}: {e}", shard_path.display()));
                }
                out.flush().map_err(|e| format!("{}: {e}", shard_path.display()))?;
                Ok(ShardOutcome::NoCache)
            }
        };

        let mut outcomes: Vec<ShardOutcome> = Vec::with_capacity(n + 1);

        {
            let globals_path = out_dir.join("shard_globals.ll");
            let mut sym_refs = FxHashSet::default();
            let mut meta_refs = FxHashSet::default();
            scan_refs(globals_defs, &mut sym_refs, &mut meta_refs);
            let mut sorted_syms: Vec<&str> = sym_refs
                .into_iter()
                .filter(|s| !global_decl_map.contains_key(*s))
                .collect();
            sorted_syms.sort_unstable();
            let meta_ids = collect_meta(&meta_refs);
            let outcome = emit_or_hit(&globals_path, &|sink| {
                sink(header.as_bytes());
                sink(module_asm.as_bytes());
                sink(globals_defs.as_bytes());
                for &sym in &sorted_syms {
                    if let Some(&idx) = by_name.get(sym) {
                        for part in funcs[idx].declaration() {
                            sink(part.as_bytes());
                        }
                    } else if let Some(decl) = func_decl_map.get(sym) {
                        sink(decl.as_bytes());
                    }
                }
                sink(attr_lines.as_bytes());
                for &mid in &meta_ids {
                    if let Some(line) = meta_defs.get(&mid) {
                        sink(line.as_bytes());
                    }
                }
            })?;
            outcomes.push(outcome);
        }

        // Function shards in parallel.
        let workers = std::thread::available_parallelism()
            .map(|p| p.get())
            .unwrap_or(8)
            .min(n)
            .max(1);
        let indexed: Vec<(usize, Vec<(usize, Linkage)>)> = partition
            .shards
            .into_iter()
            .enumerate()
            .filter(|(_, b)| !b.is_empty())
            .collect();
        let chunk_size = indexed.len().div_ceil(workers).max(1);
        let first_err: std::sync::Mutex<Option<String>> = std::sync::Mutex::new(None);
        let parallel_outcomes: std::sync::Mutex<Vec<(usize, ShardOutcome)>> = std::sync::Mutex::new(Vec::new());

        let scans = &scans;
        let by_name = &by_name;
        std::thread::scope(|scope| {
            for slice in indexed.chunks(chunk_size) {
                let first_err = &first_err;
                let parallel_outcomes = &parallel_outcomes;
                let emit_or_hit = &emit_or_hit;
                let collect_meta = &collect_meta;
                scope.spawn(move || {
                    let mut local = Vec::with_capacity(slice.len());
                    for (s, bucket) in slice {
                        let shard_path = out_dir.join(format!("shard_{s:02}.ll"));
                        let defined: FxHashSet<usize> = bucket.iter().map(|&(index, _)| index).collect();
                        let mut sym_refs: FxHashSet<&str> = FxHashSet::default();
                        let mut meta_refs: FxHashSet<usize> = FxHashSet::default();
                        for &(index, _) in bucket {
                            let scan = &scans[index];
                            for &r in &scan.func_refs {
                                if !defined.contains(&r) {
                                    sym_refs.insert(funcs[r].name.as_str());
                                }
                            }
                            for &sym in &scan.other_syms {
                                sym_refs.insert(sym);
                            }
                            for &m in &scan.meta_refs {
                                meta_refs.insert(m);
                            }
                        }
                        let mut copied_constants: FxHashSet<&str> = FxHashSet::default();
                        let mut queue: Vec<&str> = if copies { sym_refs.iter().copied().collect() } else { Vec::new() };
                        while let Some(sym) = queue.pop() {
                            if let Some((name, constant)) = constant_copies.get_key_value(sym)
                                && copied_constants.insert(name)
                            {
                                let mut found = FxHashSet::default();
                                scan_refs(constant, &mut found, &mut meta_refs);
                                queue.extend(&found);
                                sym_refs.extend(found);
                            }
                        }
                        let mut sorted_syms: Vec<&str> = sym_refs
                            .into_iter()
                            .filter(|sym| !by_name.get(sym).is_some_and(|idx| defined.contains(idx)))
                            .collect();
                        sorted_syms.sort_unstable();
                        let meta_ids = collect_meta(&meta_refs);
                        match emit_or_hit(&shard_path, &|sink| {
                            sink(header.as_bytes());
                            for &sym in &sorted_syms {
                                if copied_constants.contains(sym) {
                                    sink(constant_copies[sym].as_bytes());
                                } else if let Some(gdecl) = global_decl_map.get(sym) {
                                    sink(gdecl.as_bytes());
                                }
                            }
                            for &(index, linkage) in bucket {
                                for part in funcs[index].definition(linkage) {
                                    sink(part.as_bytes());
                                }
                            }
                            for &sym in &sorted_syms {
                                if let Some(&idx) = by_name.get(sym) {
                                    for part in funcs[idx].declaration() {
                                        sink(part.as_bytes());
                                    }
                                } else if let Some(fdecl) = func_decl_map.get(sym) {
                                    sink(fdecl.as_bytes());
                                }
                            }
                            sink(attr_lines.as_bytes());
                            for &mid in &meta_ids {
                                if let Some(line) = meta_defs.get(&mid) {
                                    sink(line.as_bytes());
                                }
                            }
                        }) {
                            Ok(o) => local.push((*s, o)),
                            Err(err) => {
                                let mut guard = first_err.lock().unwrap();
                                if guard.is_none() {
                                    *guard = Some(err);
                                }
                                return;
                            }
                        }
                    }
                    parallel_outcomes.lock().unwrap().extend(local);
                });
            }
        });

        if let Some(err) = first_err.into_inner().unwrap() {
            return Err(err);
        }
        let mut par = parallel_outcomes.into_inner().unwrap();
        par.sort_unstable_by_key(|(s, _)| *s);
        for (_, o) in par {
            outcomes.push(o);
        }

        if cache.is_some() {
            let mut objects_txt = String::new();
            let mut compile_txt = String::new();
            for o in outcomes {
                match o {
                    ShardOutcome::Hit(obj) => {
                        objects_txt.push_str(&obj.to_string_lossy());
                        objects_txt.push('\n');
                    }
                    ShardOutcome::Miss(ll, obj) => {
                        objects_txt.push_str(&obj.to_string_lossy());
                        objects_txt.push('\n');
                        compile_txt.push_str(&ll.to_string_lossy());
                        compile_txt.push('\t');
                        compile_txt.push_str(&obj.to_string_lossy());
                        compile_txt.push('\n');
                    }
                    ShardOutcome::NoCache => {}
                }
            }
            fs::write(out_dir.join("objects.txt"), objects_txt)
                .map_err(|e| format!("objects.txt: {e}"))?;
            fs::write(out_dir.join("compile.txt"), compile_txt)
                .map_err(|e| format!("compile.txt: {e}"))?;
            let h = hits.load(Ordering::Relaxed);
            let m = misses.load(Ordering::Relaxed);
            eprintln!(
                "shard-ll: globals={} funcs={} dup={} copies={} shards={}+globals hits={} misses={} ({:.1}s)",
                self.global_decl_map.len(),
                total_funcs,
                self.dup_funcs,
                copied_funcs,
                n,
                h,
                m,
                t0.elapsed().as_secs_f64()
            );
        } else {
            eprintln!(
                "shard-ll: globals={} funcs={} dup={} copies={} shards={}+globals ({:.1}s)",
                self.global_decl_map.len(),
                total_funcs,
                self.dup_funcs,
                copied_funcs,
                n,
                t0.elapsed().as_secs_f64()
            );
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shards_promote_internal_and_filter_decls() {
        let ir = "\
target datalayout = \"e\"
target triple = \"x86_64-unknown-linux-gnu\"
@g1 = internal constant i64 42, align 8
@g2 = private global { i64, ptr } { i64 1, ptr @f1 }, align 8
!0 = distinct !{!0, !{!\"llvm.loop.unroll.full\"}}
attributes #0 = { nounwind }
define internal void @f1() #0 {
entry:
  %v = load i64, ptr @g1
  call void @f2(), !llvm.loop !0
  ret void
}
define internal void @f2() #0 {
entry:
  call void @ext()
  ret void
}
declare void @ext()
";
        let mut sharder = Sharder::new();
        sharder.push_chunk(ir);
        let dir = std::env::temp_dir().join(format!("mir-llvm-shard-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        sharder.write_to(&dir, 2, false, None).unwrap();

        let globals = fs::read_to_string(dir.join("shard_globals.ll")).unwrap();
        assert!(globals.contains("@g1 = hidden constant i64 42"));
        assert!(globals.contains("@g2 = hidden global { i64, ptr }"));
        assert!(globals.contains("declare hidden void @f1() #0"));
        assert!(!globals.contains("declare void @f2()"));
        assert!(!globals.contains("!0 ="));

        let mut all_shards = String::new();
        for i in 0..2 {
            let p = dir.join(format!("shard_{i:02}.ll"));
            if p.exists() {
                all_shards.push_str(&fs::read_to_string(p).unwrap());
            }
        }
        assert!(all_shards.contains("define hidden void @f1() #0"));
        assert!(all_shards.contains("define internal void @f2() #0"));
        assert!(all_shards.contains("@g1 = external hidden constant i64"));
        assert!(all_shards.contains("declare void @ext()"));
        assert!(all_shards.contains("!0 = distinct"));
        let _ = fs::remove_dir_all(&dir);
    }

    /// Writes `ir` as two shards and returns the file that defines `@caller`, and all of them.
    fn shard_of_caller(ir: &str, copies: bool, label: &str) -> (String, String) {
        let mut sharder = Sharder::new();
        sharder.push_chunk(ir);
        let dir = std::env::temp_dir().join(format!("mir-llvm-{label}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        sharder.write_to(&dir, 2, copies, None).unwrap();
        let files: Vec<String> = fs::read_dir(&dir).unwrap().map(|entry| fs::read_to_string(entry.unwrap().path()).unwrap()).collect();
        let _ = fs::remove_dir_all(&dir);
        let caller = files.iter().find(|text| text.contains("void @caller() #0 {")).unwrap().clone();
        (caller, files.concat())
    }

    const SMALL_CALLS: &str = "\
target triple = \"x86_64-unknown-linux-gnu\"
@limit = internal constant i64 42, align 8
@rattle_main_function = constant ptr @caller
@table = internal constant { ptr, ptr } { ptr @other, ptr @caller }, align 8
attributes #0 = { nounwind }
define internal void @caller() #0 {
  %v = load i64, ptr @limit
  call void @only_called_here()
  call void @small()
  call void @frozen()
  ret void
}
define internal void @other() #0 {
  call void @small()
  call void @frozen()
  ret void
}
define internal void @only_called_here() #0 {
  ret void
}
define internal void @small() inlinehint #0 {
  call void @smaller()
  ret void
}
define internal void @smaller() #0 {
  ret void
}
define internal void @frozen() cold #0 {
  ret void
}
";

    #[test]
    fn a_declaration_has_no_personality() {
        let ir = "\
define void @caller() #0 {
  call void @callee()
  ret void
}
define void @callee() #0 personality ptr @rattle_personality {
  call void asm \"nop\", \"\"()
  ret void
}
declare i32 @rattle_personality(...)
@table = constant ptr @callee
";
        let (_, all) = shard_of_caller(ir, false, "personality");
        assert!(all.contains("define void @callee() #0 personality ptr @rattle_personality {"), "{all}");
        assert!(all.contains("declare void @callee() #0\n"), "{all}");
    }

    #[test]
    fn module_assembly_is_in_one_shard() {
        let ir = SMALL_CALLS.replacen('@', "module asm \"from_asm: ret\"\n@", 1);
        let (_, all) = shard_of_caller(&ir, true, "asm");
        assert_eq!(all.matches("module asm").count(), 1, "{all}");
    }

    #[test]
    fn a_function_with_one_caller_is_internal_to_its_callers_shard() {
        let (caller, _) = shard_of_caller(SMALL_CALLS, false, "group");
        assert!(caller.contains("define internal void @only_called_here()"), "{caller}");
        assert!(caller.contains("define hidden void @caller()"), "{caller}");
    }

    #[test]
    fn small_callees_and_constants_are_copied_into_each_shard_for_inlining() {
        // The names decide the shards, so try names until the callee's is not the caller's.
        let (caller, small) = (0..64)
            .find_map(|n| {
                let small = format!("@small{n}(");
                let ir = SMALL_CALLS.replace("@small(", &small);
                let (caller, _) = shard_of_caller(&ir, false, "find");
                caller.contains(&format!("declare hidden void {small})")).then(|| (shard_of_caller(&ir, true, "copies").0, small))
            })
            .unwrap();
        assert!(caller.contains(&format!("define available_externally hidden void {small})")), "{caller}");
        assert!(caller.contains("void @smaller() #0 {"), "{caller}");
        assert!(!caller.contains("define available_externally hidden void @frozen()"), "{caller}");
        assert!(caller.contains("@limit = available_externally hidden constant i64 42"), "{caller}");
    }
}
