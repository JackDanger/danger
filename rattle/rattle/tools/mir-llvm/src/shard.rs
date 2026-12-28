use crate::sha256::Hasher;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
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

fn make_global_decl(line: &str) -> Option<(String, String)> {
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
            return Some((name.to_string(), format!("{name} = external {tl}{kind}{ty}\n")));
        }
    }
    Some((name.to_string(), format!("{name} = external {rest}\n")))
}

fn rewrite_define_header(line: &str) -> String {
    if let Some(rest) = line.strip_prefix("define ") {
        let rest = strip_private_linkage(rest);
        format!("define {rest}")
    } else {
        line.to_string()
    }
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
        format!("{lhs} {stripped}")
    }
}

fn scan_refs<'a>(
    text: &'a str,
    sym_refs: &mut HashSet<&'a str>,
    meta_refs: &mut HashSet<usize>,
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

pub struct Sharder {
    header: String,
    globals_defs: String,
    global_decl_map: HashMap<String, String>,
    func_decl_map: HashMap<String, String>,
    funcs: Vec<(String, String)>,
    seen_funcs: HashSet<String>,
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
            globals_defs: String::new(),
            global_decl_map: HashMap::new(),
            func_decl_map: HashMap::new(),
            funcs: Vec::new(),
            seen_funcs: HashSet::new(),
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
        if let Some(nl) = text.find('\n')
            && text.starts_with("define ")
            && text.trim_end().ends_with('}')
        {
            self.seen_body = true;
            // Rewrite leading `define internal ` / `define private ` in place without copying the body.
            if text.starts_with("define internal ") {
                text.replace_range(7..16, "");
            } else if text.starts_with("define private ") {
                text.replace_range(7..15, "");
            }
            let first_nl = text.find('\n').unwrap_or(nl);
            let header_line = &text[..first_nl];
            let name = extract_func_name(header_line)
                .map(str::to_string)
                .unwrap_or_else(|| format!("__anon_{}", self.funcs.len()));
            let sig = header_line.trim_end();
            let sig = sig.strip_suffix('{').unwrap_or(sig).trim_end();
            if let Some(rest) = sig.strip_prefix("define ") {
                self.func_decl_map.insert(name.clone(), format!("declare {rest}\n"));
            }
            if !text.ends_with('\n') {
                text.push('\n');
            }
            if self.seen_funcs.insert(name.clone()) {
                self.funcs.push((name, text));
            } else {
                self.dup_funcs += 1;
            }
        } else {
            self.push_chunk(&text);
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
                if self.seen_funcs.insert(name.clone()) {
                    self.funcs.push((name, body));
                } else {
                    self.dup_funcs += 1;
                }
            }
            return;
        }

        if line.starts_with("define ") {
            self.seen_body = true;
            let rewritten = rewrite_define_header(line);
            let name = extract_func_name(&rewritten)
                .map(str::to_string)
                .unwrap_or_else(|| format!("__anon_{}", self.funcs.len()));
            let sig = rewritten.trim_end();
            let sig = sig.strip_suffix('{').unwrap_or(sig).trim_end();
            if let Some(rest) = sig.strip_prefix("define ") {
                self.func_decl_map.insert(name.clone(), format!("declare {rest}\n"));
            }
            self.cur_func_name = name;
            self.cur_func_body.clear();
            self.cur_func_body.push_str(&rewritten);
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
            if let Some((name, decl)) = make_global_decl(&rewritten) {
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

        if !self.seen_body || line.trim_start().starts_with('%') {
            self.header.push_str(line);
        }
    }

    pub fn write_to(self, out_dir: &Path, num_shards: usize, cache: Option<&ShardCache<'_>>) -> Result<(), String> {
        let t0 = Instant::now();
        fs::create_dir_all(out_dir).map_err(|e| format!("{}: {e}", out_dir.display()))?;
        if let Some(c) = cache {
            fs::create_dir_all(c.dir).map_err(|e| format!("{}: {e}", c.dir.display()))?;
        }
        let n = num_shards.min(self.funcs.len().max(1)).max(1);
        let mut buckets: Vec<Vec<(String, String)>> = (0..n).map(|_| Vec::new()).collect();
        let total_funcs = self.funcs.len();
        for (name, body) in self.funcs {
            let bucket = (fnv64(name.as_bytes()) as usize) % n;
            buckets[bucket].push((name, body));
        }
        for bucket in &mut buckets {
            bucket.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        }

        let header = &self.header;
        let globals_defs = &self.globals_defs;
        let global_decl_map = &self.global_decl_map;
        let func_decl_map = &self.func_decl_map;
        let attr_lines = &self.attr_lines;
        let meta_defs = &self.meta_defs;

        let collect_meta = |initial_meta: &HashSet<usize>| -> Vec<usize> {
            if initial_meta.is_empty() || meta_defs.is_empty() {
                return Vec::new();
            }
            let mut seen: BTreeSet<usize> = initial_meta.iter().copied().collect();
            let mut queue: Vec<usize> = initial_meta.iter().copied().collect();
            let mut dummy_syms = HashSet::new();
            while let Some(mid) = queue.pop() {
                if let Some(line) = meta_defs.get(&mid) {
                    let mut sub = HashSet::new();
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

        // Globals shard.
        {
            let globals_path = out_dir.join("shard_globals.ll");
            let mut sym_refs = HashSet::new();
            let mut meta_refs = HashSet::new();
            scan_refs(globals_defs, &mut sym_refs, &mut meta_refs);
            let mut sorted_syms: Vec<&str> = sym_refs
                .into_iter()
                .filter(|s| !global_decl_map.contains_key(*s))
                .collect();
            sorted_syms.sort_unstable();
            let meta_ids = collect_meta(&meta_refs);
            let outcome = emit_or_hit(&globals_path, &|sink| {
                sink(header.as_bytes());
                sink(globals_defs.as_bytes());
                for &sym in &sorted_syms {
                    if let Some(decl) = func_decl_map.get(sym) {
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
        let indexed: Vec<(usize, Vec<(String, String)>)> = buckets
            .into_iter()
            .enumerate()
            .filter(|(_, b)| !b.is_empty())
            .collect();
        let chunk_size = indexed.len().div_ceil(workers).max(1);
        let first_err: std::sync::Mutex<Option<String>> = std::sync::Mutex::new(None);
        let parallel_outcomes: std::sync::Mutex<Vec<(usize, ShardOutcome)>> = std::sync::Mutex::new(Vec::new());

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
                        let defined: HashSet<&str> = bucket.iter().map(|(name, _)| name.as_str()).collect();
                        let mut sym_refs = HashSet::new();
                        let mut meta_refs = HashSet::new();
                        for (_, body) in bucket {
                            scan_refs(body, &mut sym_refs, &mut meta_refs);
                        }
                        let mut sorted_syms: Vec<&str> = sym_refs
                            .into_iter()
                            .filter(|sym| !defined.contains(sym))
                            .collect();
                        sorted_syms.sort_unstable();
                        let meta_ids = collect_meta(&meta_refs);
                        match emit_or_hit(&shard_path, &|sink| {
                            sink(header.as_bytes());
                            for &sym in &sorted_syms {
                                if let Some(gdecl) = global_decl_map.get(sym) {
                                    sink(gdecl.as_bytes());
                                }
                            }
                            for (_, body) in bucket {
                                sink(body.as_bytes());
                            }
                            for &sym in &sorted_syms {
                                if let Some(fdecl) = func_decl_map.get(sym) {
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
                "shard-ll: globals={} funcs={} dup={} shards={}+globals hits={} misses={} ({:.1}s)",
                self.global_decl_map.len(),
                total_funcs,
                self.dup_funcs,
                n,
                h,
                m,
                t0.elapsed().as_secs_f64()
            );
        } else {
            eprintln!(
                "shard-ll: globals={} funcs={} dup={} shards={}+globals ({:.1}s)",
                self.global_decl_map.len(),
                total_funcs,
                self.dup_funcs,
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
        sharder.write_to(&dir, 2, None).unwrap();

        let globals = fs::read_to_string(dir.join("shard_globals.ll")).unwrap();
        assert!(globals.contains("@g1 = constant i64 42"));
        assert!(globals.contains("@g2 = global { i64, ptr }"));
        assert!(globals.contains("declare void @f1() #0"));
        assert!(!globals.contains("declare void @f2()"));
        assert!(!globals.contains("!0 ="));

        let mut all_shards = String::new();
        for i in 0..2 {
            let p = dir.join(format!("shard_{i:02}.ll"));
            if p.exists() {
                all_shards.push_str(&fs::read_to_string(p).unwrap());
            }
        }
        assert!(all_shards.contains("define void @f1() #0"));
        assert!(all_shards.contains("define void @f2() #0"));
        assert!(all_shards.contains("@g1 = external constant i64"));
        assert!(all_shards.contains("declare void @ext()"));
        assert!(all_shards.contains("!0 = distinct"));
        let _ = fs::remove_dir_all(&dir);
    }
}
