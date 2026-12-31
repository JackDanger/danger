//! Content-addressed per-function proof replay cache for translation validation.
//!
//! Each cache key hashes every semantic input to a function's translation
//! validation: the function's canonical MIR digest, its transitive MIR callee
//! closure (signatures, digests, contracts, types, statics), its own contract
//! and proof facts, target/ABI/CPU/feature flags, canonicalized transitive
//! slices of raw and optimized LLVM IR, exact emitted machine instruction bytes
//! and relocations for the function, and the AnTT theorem + checker identity.
//!
//! Any mutation to a callee, contract, ABI/flag, instruction byte, relocation,
//! or cached entry forces a cache miss (or replay mismatch) and full re-check.
use super::asm_tv;
use super::contract::{Contracts, Spec};
use super::native_cert::Source;
use super::smt::Checker;
use super::sym::Param;
use crate::emit::Machine;
use crate::mir::{Function, FunctionRef, ItemId, Rvalue, Statement, Term};
use crate::program::Program;
use crate::proofs::{FnProofFacts, IntRange, ParamFact, ProvedAtomicOrder};
use crate::sha256::{Hasher, hex_digest};
use crate::target::Target;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

pub(super) const CACHE_FORMAT_VERSION: &str = "danger-tv-cache/v1";
const ENTRY_MAGIC: &[u8; 4] = b"DTV1";
const ENTRY_VERSION: u32 = 1;

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) enum CacheMode {
    /// Default cache directory beside the output (`<parent>/.danger-tv-cache`),
    /// or `DANGER_TV_CACHE_DIR` when set and non-empty.
    #[default]
    Default,
    /// Explicit `--cache-dir <DIR>`.
    Dir(PathBuf),
    /// Explicit `--no-cache`.
    Disabled,
}

impl CacheMode {
    pub(super) fn resolve(&self, output: &Path) -> Option<PathBuf> {
        match self {
            Self::Disabled => None,
            Self::Dir(dir) => Some(dir.clone()),
            Self::Default => {
                if let Some(dir) = std::env::var_os("DANGER_TV_CACHE_DIR").filter(|v| !v.is_empty())
                {
                    return Some(PathBuf::from(dir));
                }
                let parent = output
                    .parent()
                    .filter(|p| !p.as_os_str().is_empty())
                    .unwrap_or(Path::new("."));
                Some(parent.join(".danger-tv-cache"))
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct BuildFlags {
    pub target: Target,
    pub darwin: bool,
    pub triple: String,
    pub layout: String,
    pub machine: Machine,
    pub target_cpu: Option<String>,
    pub target_features: Vec<String>,
    pub alias_attributes: bool,
    pub inline_hints: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct CachedObligation {
    pub label: String,
    pub expected: String,
    pub smt: String,
    pub native_main: String,
    pub native_control: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct CachedFunctionProof {
    pub cache_key: String,
    pub sample: Vec<u128>,
    pub obligations: Vec<CachedObligation>,
    pub links: [Vec<usize>; 3],
}

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub(super) struct CacheStats {
    pub enabled: bool,
    pub hits: usize,
    pub misses: usize,
    pub rechecked_queries: usize,
    pub cached_queries: usize,
}

pub(super) enum CacheLookup {
    Hit(CachedFunctionProof),
    Miss,
    Corrupt(String),
}

impl CachedFunctionProof {
    pub(super) fn from_checker(cache_key: String, checker: &Checker) -> Result<Self, String> {
        let links = checker.links()?;
        let mut obligations = Vec::with_capacity(checker.obligations().len());
        for q in checker.obligations() {
            if let Some(reason) = &q.unsupported {
                return Err(format!(
                    "cannot cache obligation {} without direct AnTT proof: {reason}",
                    q.label
                ));
            }
            let Some(source) = &q.native else {
                return Err(format!("missing AnTT proof for obligation {}", q.label));
            };
            obligations.push(CachedObligation {
                label: q.label.clone(),
                expected: q.expected.to_owned(),
                smt: q.smt.clone(),
                native_main: source.main.clone(),
                native_control: source.control.clone(),
            });
        }
        let entry = Self {
            cache_key,
            sample: checker.sample().to_vec(),
            obligations,
            links,
        };
        entry.validate(&entry.cache_key)?;
        Ok(entry)
    }

    pub(super) fn validate(&self, expected_key: &str) -> Result<(), String> {
        if self.cache_key != expected_key {
            return Err("cache key mismatch".into());
        }
        if self.obligations.len() < 2 {
            return Err("cache entry missing domain or translation obligations".into());
        }
        if self.obligations[0].expected != "sat" || self.obligations[0].label != "domain" {
            return Err("cache entry missing domain obligation".into());
        }
        for q in &self.obligations[1..] {
            if q.expected != "unsat" {
                return Err("cache entry has non-unsat translation obligation".into());
            }
        }
        for q in &self.obligations {
            if let Some(control) = &q.native_control {
                let module = Source::control_name(control);
                if !q
                    .native_main
                    .starts_with(&format!("from tv.{module} use query, control\n"))
                {
                    return Err("cache entry has mismatched control dependency".into());
                }
            }
        }
        for link in &self.links {
            if link.is_empty() {
                return Err("cache entry has empty link coverage".into());
            }
            for &idx in link {
                if idx == 0 || idx >= self.obligations.len() {
                    return Err("cache entry has out-of-range link index".into());
                }
            }
        }
        Ok(())
    }
}

fn hash_bytes(h: &mut Hasher, tag: &[u8], data: &[u8]) {
    h.update(&(tag.len() as u64).to_le_bytes());
    h.update(tag);
    h.update(&(data.len() as u64).to_le_bytes());
    h.update(data);
}

fn hash_str(h: &mut Hasher, tag: &[u8], data: &str) {
    hash_bytes(h, tag, data.as_bytes());
}

fn hash_u64(h: &mut Hasher, tag: &[u8], v: u64) {
    hash_bytes(h, tag, &v.to_le_bytes());
}

fn hash_bool(h: &mut Hasher, tag: &[u8], v: bool) {
    hash_bytes(h, tag, &[u8::from(v)]);
}

fn hash_range(h: &mut Hasher, tag: &[u8], r: IntRange) {
    let mut buf = [0u8; 33];
    buf[..16].copy_from_slice(&r.lo.to_le_bytes());
    buf[16..32].copy_from_slice(&r.hi_incl.to_le_bytes());
    buf[32] = u8::from(r.signed);
    hash_bytes(h, tag, &buf);
}

fn hash_facts(h: &mut Hasher, facts: &FnProofFacts) {
    match &facts.mir_sha256 {
        Some(s) => hash_str(h, b"fact.mir_sha256", s),
        None => hash_bytes(h, b"fact.mir_sha256", b""),
    }
    hash_bool(h, b"fact.no_overflow", facts.no_overflow);
    hash_bool(h, b"fact.unreachable_trap", facts.unreachable_trap);
    match facts.ret_range {
        Some(r) => hash_range(h, b"fact.ret_range", r),
        None => hash_bytes(h, b"fact.ret_range", b""),
    }
    hash_u64(h, b"fact.param_facts.len", facts.param_facts.len() as u64);
    for &(idx, pf) in &facts.param_facts {
        hash_u64(h, b"fact.param.idx", idx as u64);
        match pf {
            ParamFact::Range(r) => {
                hash_str(h, b"fact.param.kind", "range");
                hash_range(h, b"fact.param.range", r);
            }
            ParamFact::Pow2 => hash_str(h, b"fact.param.kind", "pow2"),
            ParamFact::NonZero => hash_str(h, b"fact.param.kind", "nonzero"),
        }
    }
    let order = match facts.atomic_order {
        None => "none",
        Some(ProvedAtomicOrder::Monotonic) => "monotonic",
        Some(ProvedAtomicOrder::Acquire) => "acquire",
        Some(ProvedAtomicOrder::Release) => "release",
        Some(ProvedAtomicOrder::AcqRel) => "acq_rel",
    };
    hash_str(h, b"fact.atomic_order", order);
    match facts.loop_bound {
        Some(n) => hash_u64(h, b"fact.loop_bound", u64::from(n)),
        None => hash_bytes(h, b"fact.loop_bound", b""),
    }
}

fn hash_spec(h: &mut Hasher, tag_prefix: &str, spec: &Spec) {
    hash_u64(h, format!("{tag_prefix}.id").as_bytes(), spec.id);
    hash_str(h, format!("{tag_prefix}.path").as_bytes(), &spec.path);
    hash_str(
        h,
        format!("{tag_prefix}.sig.name").as_bytes(),
        &spec.sig.name,
    );
    hash_u64(
        h,
        format!("{tag_prefix}.sig.ret").as_bytes(),
        u64::from(spec.sig.ret),
    );
    hash_bool(
        h,
        format!("{tag_prefix}.sig.signed").as_bytes(),
        spec.sig.signed,
    );
    hash_u64(
        h,
        format!("{tag_prefix}.sig.params.len").as_bytes(),
        spec.sig.params.len() as u64,
    );
    for p in &spec.sig.params {
        match *p {
            Param::Int { bits, signed } => {
                hash_str(h, b"param.kind", "int");
                hash_u64(h, b"param.bits", u64::from(bits));
                hash_bool(h, b"param.signed", signed);
            }
            Param::Ptr { len, writable } => {
                hash_str(h, b"param.kind", "ptr");
                hash_u64(h, b"param.len", len as u64);
                hash_bool(h, b"param.writable", writable);
            }
        }
    }
    hash_facts(h, &spec.facts);
    hash_u64(
        h,
        format!("{tag_prefix}.comparisons.len").as_bytes(),
        spec.comparisons.len() as u64,
    );
    for clause in &spec.comparisons {
        hash_u64(h, b"clause.len", clause.len() as u64);
        for [left, op, right] in clause {
            hash_str(h, b"cmp.l", left);
            hash_str(h, b"cmp.o", op);
            hash_str(h, b"cmp.r", right);
        }
    }
}

fn collect_body_refs(
    stmts: &[Statement],
    callees: &mut BTreeSet<ItemId>,
    statics: &mut BTreeSet<ItemId>,
) {
    for stmt in stmts {
        match stmt {
            Statement::Call(_, FunctionRef::Function(id, _), _) => {
                callees.insert(*id);
            }
            Statement::Assign(_, rv) => match rv {
                Rvalue::FunctionPointer(FunctionRef::Function(id, _)) => {
                    callees.insert(*id);
                }
                Rvalue::StaticPointer(id) | Rvalue::ThreadLocalPointer(id) => {
                    statics.insert(*id);
                }
                _ => {}
            },
            Statement::WithStorage(_, _, body)
            | Statement::WithWitness(_, _, _, _, body)
            | Statement::Block(body)
            | Statement::Loop(body) => collect_body_refs(body, callees, statics),
            Statement::Cond(_, a, b) => {
                collect_body_refs(a, callees, statics);
                collect_body_refs(b, callees, statics);
            }
            Statement::Switch(_, arms, default) => {
                for arm in arms {
                    collect_body_refs(&arm.body, callees, statics);
                }
                collect_body_refs(default, callees, statics);
            }
            _ => {}
        }
    }
}

fn collect_function_types(f: &Function, types: &mut BTreeSet<ItemId>) {
    for term in &f.generics.terms {
        if let Term::Named(id, _) = term {
            types.insert(*id);
        }
    }
}

fn hash_mir_closure(h: &mut Hasher, program: &Program, contracts: &Contracts, root_id: ItemId) {
    let mut visited_fns = BTreeSet::new();
    let mut queue = VecDeque::new();
    let mut statics = BTreeSet::new();
    let mut types = BTreeSet::new();
    queue.push_back(root_id);
    while let Some(id) = queue.pop_front() {
        if !visited_fns.insert(id) {
            continue;
        }
        if let Some((_, f)) = program.functions.get(&id) {
            collect_function_types(f, &mut types);
            let mut next_callees = BTreeSet::new();
            collect_body_refs(&f.body, &mut next_callees, &mut statics);
            for callee in next_callees {
                if !visited_fns.contains(&callee) {
                    queue.push_back(callee);
                }
            }
        }
    }

    hash_u64(h, b"mir.fns.len", visited_fns.len() as u64);
    for id in visited_fns {
        hash_u64(h, b"mir.fn.id", id);
        if let Some((path, f)) = program.functions.get(&id) {
            hash_str(h, b"mir.fn.path", path);
            let mir_digest = hex_digest(&crate::encode::packed_function(f));
            hash_str(h, b"mir.fn.sha256", &mir_digest);
        } else {
            hash_str(h, b"mir.fn.missing", "1");
        }
        if let Some(callee_spec) = contracts.specs.get(&id) {
            hash_spec(h, "mir.fn.contract", callee_spec);
        } else {
            hash_str(h, b"mir.fn.contract", "none");
        }
    }

    hash_u64(h, b"mir.types.len", types.len() as u64);
    for id in types {
        hash_u64(h, b"mir.type.id", id);
        if let Some((path, def)) = program.types.get(&id) {
            hash_str(h, b"mir.type.path", path);
            hash_str(h, b"mir.type.def", &format!("{def:?}"));
        }
    }

    hash_u64(h, b"mir.statics.len", statics.len() as u64);
    for id in statics {
        hash_u64(h, b"mir.static.id", id);
        if let Some((path, st)) = program.statics.get(&id) {
            hash_str(h, b"mir.static.path", path);
            hash_str(h, b"mir.static.def", &format!("{st:?}"));
        }
    }
}

/// Tokenize an LLVM IR line into identifiers/symbols (`@name`, `#N`, `!N`, etc.)
/// for dependency extraction and canonical attribute/metadata renumbering.
fn ir_scan_tokens(line: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let bytes = line.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let c = bytes[i];
        if c == b';' {
            break;
        }
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if matches!(c, b'@' | b'%' | b'!' | b'#') {
            let start = i;
            i += 1;
            if i < bytes.len() && bytes[i] == b'"' {
                i += 1;
                while i < bytes.len() && bytes[i] != b'"' {
                    i += 1;
                }
                if i < bytes.len() {
                    i += 1;
                }
            } else {
                while i < bytes.len()
                    && !bytes[i].is_ascii_whitespace()
                    && !b"()[]{},:=<>;\"".contains(&bytes[i])
                {
                    i += 1;
                }
            }
            out.push(&line[start..i]);
        } else if c == b'"' {
            let start = i;
            i += 1;
            while i < bytes.len() && bytes[i] != b'"' {
                i += 1;
            }
            if i < bytes.len() {
                i += 1;
            }
            out.push(&line[start..i]);
        } else if b"()[]{},:=<>".contains(&c) {
            out.push(&line[i..i + 1]);
            i += 1;
        } else {
            let start = i;
            while i < bytes.len()
                && !bytes[i].is_ascii_whitespace()
                && !b"()[]{},:=<>;\"".contains(&bytes[i])
            {
                i += 1;
            }
            out.push(&line[start..i]);
        }
    }
    out
}

fn is_numbered_ref(tok: &str, prefix: char) -> bool {
    tok.strip_prefix(prefix)
        .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
}

/// Hash the canonicalized transitive LLVM IR closure of `@<root_name>`:
/// its `define` body, all transitively called `@callee` definitions, referenced
/// `@llvm.*` declarations, `@global` definitions, `#N` attribute groups, and
/// `!N` metadata nodes. `#N` and `!N` IDs are canonically renumbered in
/// discovery order so edits to unrelated functions do not shift hashes.
fn hash_ir_closure(h: &mut Hasher, tag: &[u8], text: &str, root_name: &str) {
    let mut defs: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut decls: BTreeMap<&str, &str> = BTreeMap::new();
    let mut globals: BTreeMap<&str, &str> = BTreeMap::new();
    let mut attrs: BTreeMap<&str, &str> = BTreeMap::new();
    let mut metadata: BTreeMap<&str, &str> = BTreeMap::new();

    let mut lines = text.lines().map(str::trim);
    while let Some(line) = lines.next() {
        if line.starts_with("define ") {
            let toks = ir_scan_tokens(line);
            if let Some(name) = toks.into_iter().find(|t| t.starts_with('@')) {
                let mut body = vec![line];
                for l in lines.by_ref() {
                    if l == "}" {
                        break;
                    }
                    body.push(l);
                }
                defs.insert(name, body);
            }
        } else if line.starts_with("declare ") {
            let toks = ir_scan_tokens(line);
            if let Some(name) = toks.into_iter().find(|t| t.starts_with('@')) {
                decls.insert(name, line);
            }
        } else if line.starts_with("attributes ") {
            if let Some(id) = line.split_whitespace().nth(1) {
                attrs.insert(id, line);
            }
        } else if line.starts_with('@') {
            if let Some(name) = ir_scan_tokens(line).into_iter().next() {
                globals.insert(name, line);
            }
        } else if let Some(id) = line.split_whitespace().next()
            && is_numbered_ref(id, '!')
        {
            metadata.insert(id, line);
        }
    }

    let root_sym = format!("@{root_name}");
    let mut visited_defs: BTreeSet<String> = BTreeSet::new();
    let mut visited_decls: BTreeSet<String> = BTreeSet::new();
    let mut visited_globals: BTreeSet<String> = BTreeSet::new();
    let mut attr_map: BTreeMap<String, usize> = BTreeMap::new();
    let mut attr_order: Vec<String> = Vec::new();
    let mut md_map: BTreeMap<String, usize> = BTreeMap::new();
    let mut md_order: Vec<String> = Vec::new();

    let mut fn_queue: VecDeque<String> = VecDeque::new();
    fn_queue.push_back(root_sym);

    let mut canon_lines: Vec<String> = Vec::new();

    let canonicalize_line = |line: &str,
                                 fn_queue: &mut VecDeque<String>,
                                 visited_defs: &BTreeSet<String>,
                                 visited_decls: &mut BTreeSet<String>,
                                 visited_globals: &mut BTreeSet<String>,
                                 attr_map: &mut BTreeMap<String, usize>,
                                 attr_order: &mut Vec<String>,
                                 md_map: &mut BTreeMap<String, usize>,
                                 md_order: &mut Vec<String>|
     -> String {
        let toks = ir_scan_tokens(line);
        let mut out = String::with_capacity(line.len());
        for (idx, tok) in toks.into_iter().enumerate() {
            if idx > 0 {
                out.push(' ');
            }
            if tok.starts_with('@') {
                if defs.contains_key(tok) && !visited_defs.contains(tok) {
                    fn_queue.push_back(tok.to_owned());
                } else if decls.contains_key(tok) {
                    visited_decls.insert(tok.to_owned());
                } else if globals.contains_key(tok) {
                    visited_globals.insert(tok.to_owned());
                }
                out.push_str(tok);
            } else if is_numbered_ref(tok, '#') {
                let next_id = attr_order.len();
                let id = *attr_map.entry(tok.to_owned()).or_insert_with(|| {
                    attr_order.push(tok.to_owned());
                    next_id
                });
                out.push_str(&format!("#_{id}"));
            } else if is_numbered_ref(tok, '!') {
                let next_id = md_order.len();
                let id = *md_map.entry(tok.to_owned()).or_insert_with(|| {
                    md_order.push(tok.to_owned());
                    next_id
                });
                out.push_str(&format!("!_{id}"));
            } else {
                out.push_str(tok);
            }
        }
        out
    };

    while let Some(sym) = fn_queue.pop_front() {
        if !visited_defs.insert(sym.clone()) {
            continue;
        }
        if let Some(body) = defs.get(sym.as_str()) {
            for line in body {
                let c = canonicalize_line(
                    line,
                    &mut fn_queue,
                    &visited_defs,
                    &mut visited_decls,
                    &mut visited_globals,
                    &mut attr_map,
                    &mut attr_order,
                    &mut md_map,
                    &mut md_order,
                );
                canon_lines.push(c);
            }
        } else {
            canon_lines.push(format!("MISSING_DEF {sym}"));
        }
    }

    // Visit declarations and globals in deterministic sorted order.
    let decl_list: Vec<String> = visited_decls.iter().cloned().collect();
    for sym in decl_list {
        if let Some(&line) = decls.get(sym.as_str()) {
            let c = canonicalize_line(
                line,
                &mut fn_queue,
                &visited_defs,
                &mut visited_decls,
                &mut visited_globals,
                &mut attr_map,
                &mut attr_order,
                &mut md_map,
                &mut md_order,
            );
            canon_lines.push(c);
        }
    }
    let global_list: Vec<String> = visited_globals.iter().cloned().collect();
    for sym in global_list {
        if let Some(&line) = globals.get(sym.as_str()) {
            let c = canonicalize_line(
                line,
                &mut fn_queue,
                &visited_defs,
                &mut visited_decls,
                &mut visited_globals,
                &mut attr_map,
                &mut attr_order,
                &mut md_map,
                &mut md_order,
            );
            canon_lines.push(c);
        }
    }

    // Emit canonicalized attribute groups in discovery order.
    let mut ai = 0;
    while ai < attr_order.len() {
        let orig = attr_order[ai].clone();
        if let Some(&line) = attrs.get(orig.as_str()) {
            let c = canonicalize_line(
                line,
                &mut fn_queue,
                &visited_defs,
                &mut visited_decls,
                &mut visited_globals,
                &mut attr_map,
                &mut attr_order,
                &mut md_map,
                &mut md_order,
            );
            canon_lines.push(c);
        }
        ai += 1;
    }

    // Emit canonicalized metadata nodes transitively in discovery order.
    let mut mi = 0;
    while mi < md_order.len() {
        let orig = md_order[mi].clone();
        if let Some(&line) = metadata.get(orig.as_str()) {
            let c = canonicalize_line(
                line,
                &mut fn_queue,
                &visited_defs,
                &mut visited_decls,
                &mut visited_globals,
                &mut attr_map,
                &mut attr_order,
                &mut md_map,
                &mut md_order,
            );
            canon_lines.push(c);
        }
        mi += 1;
    }

    hash_u64(h, tag, canon_lines.len() as u64);
    for line in &canon_lines {
        hash_str(h, b"ir.line", line);
    }
}

/// Compute the strict, canonical SHA-256 cache key for a single function's
/// translation validation.
#[allow(clippy::too_many_arguments)]
pub(super) fn function_key(
    program: &Program,
    contracts: &Contracts,
    spec: &Spec,
    flags: &BuildFlags,
    raw_ir: &str,
    opt_ir: &str,
    assembly: &str,
    antt_identity: &str,
) -> Result<String, String> {
    let asm_fp = asm_tv::function_fingerprint(assembly, &spec.sig.name, flags.target, flags.darwin)?;
    let mut h = Hasher::new();
    hash_str(&mut h, b"schema", CACHE_FORMAT_VERSION);
    hash_str(&mut h, b"antt_identity", antt_identity);

    // Target / ABI / CPU / feature / lowering flags.
    hash_str(&mut h, b"target", &format!("{:?}", flags.target));
    hash_bool(&mut h, b"darwin", flags.darwin);
    hash_str(&mut h, b"triple", &flags.triple);
    hash_str(&mut h, b"layout", &flags.layout);
    hash_str(&mut h, b"machine", &format!("{:?}", flags.machine));
    match &flags.target_cpu {
        Some(cpu) => hash_str(&mut h, b"target_cpu", cpu),
        None => hash_bytes(&mut h, b"target_cpu", b""),
    }
    hash_u64(
        &mut h,
        b"target_features.len",
        flags.target_features.len() as u64,
    );
    for feat in &flags.target_features {
        hash_str(&mut h, b"target_feature", feat);
    }
    hash_bool(&mut h, b"alias_attributes", flags.alias_attributes);
    hash_bool(&mut h, b"inline_hints", flags.inline_hints);

    // Function spec, contract, proof facts, and transitive MIR closure.
    hash_spec(&mut h, "spec", spec);
    hash_mir_closure(&mut h, program, contracts, spec.id);

    // Canonicalized transitive raw and optimized LLVM IR closures.
    hash_ir_closure(&mut h, b"raw_ir", raw_ir, &spec.sig.name);
    hash_ir_closure(&mut h, b"opt_ir", opt_ir, &spec.sig.name);

    // Emitted machine instructions (.text bytes) and relocations.
    hash_bytes(&mut h, b"asm_fp", &asm_fp);

    Ok(h.finish_hex())
}

fn push_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn push_u64(out: &mut Vec<u8>, v: u64) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn push_str(out: &mut Vec<u8>, s: &str) {
    push_u64(out, s.len() as u64);
    out.extend_from_slice(s.as_bytes());
}

fn encode_payload(entry: &CachedFunctionProof) -> Vec<u8> {
    let mut payload = Vec::new();
    push_str(&mut payload, &entry.cache_key);
    push_u64(&mut payload, entry.sample.len() as u64);
    for &w in &entry.sample {
        payload.extend_from_slice(&w.to_le_bytes());
    }
    push_u64(&mut payload, entry.obligations.len() as u64);
    for q in &entry.obligations {
        push_str(&mut payload, &q.label);
        push_str(&mut payload, &q.expected);
        push_str(&mut payload, &q.smt);
        push_str(&mut payload, &q.native_main);
        match &q.native_control {
            Some(c) => {
                payload.push(1);
                push_str(&mut payload, c);
            }
            None => payload.push(0),
        }
    }
    for link in &entry.links {
        push_u64(&mut payload, link.len() as u64);
        for &idx in link {
            push_u64(&mut payload, idx as u64);
        }
    }
    payload
}

pub(super) fn encode_entry(entry: &CachedFunctionProof) -> Vec<u8> {
    let payload = encode_payload(entry);
    let digest = hex_digest(&payload);
    let mut out = Vec::with_capacity(4 + 4 + 64 + payload.len());
    out.extend_from_slice(ENTRY_MAGIC);
    push_u32(&mut out, ENTRY_VERSION);
    out.extend_from_slice(digest.as_bytes());
    out.extend_from_slice(&payload);
    out
}

struct Reader<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let end = self
            .pos
            .checked_add(n)
            .ok_or_else(|| "cache entry offset overflow".to_string())?;
        let slice = self
            .data
            .get(self.pos..end)
            .ok_or_else(|| "truncated cache entry".to_string())?;
        self.pos = end;
        Ok(slice)
    }

    fn u8(&mut self) -> Result<u8, String> {
        Ok(self.take(1)?[0])
    }

    fn u32(&mut self) -> Result<u32, String> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }

    fn u64(&mut self) -> Result<u64, String> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }

    fn u128(&mut self) -> Result<u128, String> {
        Ok(u128::from_le_bytes(self.take(16)?.try_into().unwrap()))
    }

    fn str(&mut self) -> Result<String, String> {
        let len = usize::try_from(self.u64()?).map_err(|_| "invalid cache string length")?;
        let bytes = self.take(len)?;
        String::from_utf8(bytes.to_vec()).map_err(|_| "invalid UTF-8 in cache entry".into())
    }
}

pub(super) fn decode_entry(bytes: &[u8], expected_key: &str) -> Result<CachedFunctionProof, String> {
    let mut r = Reader {
        data: bytes,
        pos: 0,
    };
    if r.take(4)? != ENTRY_MAGIC {
        return Err("invalid cache entry magic".into());
    }
    if r.u32()? != ENTRY_VERSION {
        return Err("unsupported cache entry version".into());
    }
    let stored_digest = std::str::from_utf8(r.take(64)?)
        .map_err(|_| "invalid cache integrity digest")?
        .to_owned();
    let payload = &bytes[r.pos..];
    if hex_digest(payload) != stored_digest {
        return Err("cache entry integrity SHA-256 mismatch".into());
    }

    let cache_key = r.str()?;
    let sample_len = usize::try_from(r.u64()?).map_err(|_| "invalid sample length")?;
    if sample_len > 1024 {
        return Err("excessive sample length in cache entry".into());
    }
    let mut sample = Vec::with_capacity(sample_len);
    for _ in 0..sample_len {
        sample.push(r.u128()?);
    }

    let ob_len = usize::try_from(r.u64()?).map_err(|_| "invalid obligation count")?;
    if ob_len > 16384 {
        return Err("excessive obligation count in cache entry".into());
    }
    let mut obligations = Vec::with_capacity(ob_len);
    for _ in 0..ob_len {
        let label = r.str()?;
        let expected = r.str()?;
        let smt = r.str()?;
        let native_main = r.str()?;
        let native_control = match r.u8()? {
            0 => None,
            1 => Some(r.str()?),
            _ => return Err("invalid control flag in cache entry".into()),
        };
        obligations.push(CachedObligation {
            label,
            expected,
            smt,
            native_main,
            native_control,
        });
    }

    let mut links: [Vec<usize>; 3] = Default::default();
    for slot in &mut links {
        let len = usize::try_from(r.u64()?).map_err(|_| "invalid link count")?;
        if len > 16384 {
            return Err("excessive link count in cache entry".into());
        }
        let mut indices = Vec::with_capacity(len);
        for _ in 0..len {
            let idx = usize::try_from(r.u64()?).map_err(|_| "invalid link index")?;
            indices.push(idx);
        }
        *slot = indices;
    }

    if r.pos != bytes.len() {
        return Err("trailing bytes in cache entry".into());
    }

    let entry = CachedFunctionProof {
        cache_key,
        sample,
        obligations,
        links,
    };
    entry.validate(expected_key)?;
    Ok(entry)
}

pub(super) fn entry_path(cache_dir: &Path, cache_key: &str) -> PathBuf {
    cache_dir.join(format!("{cache_key}.tvcache"))
}

pub(super) fn load(cache_dir: &Path, expected_key: &str) -> CacheLookup {
    let path = entry_path(cache_dir, expected_key);
    let metadata = match fs::symlink_metadata(&path) {
        Ok(m) => m,
        Err(e) if e.kind() == ErrorKind::NotFound => return CacheLookup::Miss,
        Err(e) => return CacheLookup::Corrupt(format!("{}: {e}", path.display())),
    };
    if !metadata.is_file() {
        return CacheLookup::Corrupt(format!("cache entry is not a regular file: {}", path.display()));
    }
    let bytes = match fs::read(&path) {
        Ok(b) => b,
        Err(e) => return CacheLookup::Corrupt(format!("{}: {e}", path.display())),
    };
    match decode_entry(&bytes, expected_key) {
        Ok(entry) => CacheLookup::Hit(entry),
        Err(reason) => CacheLookup::Corrupt(reason),
    }
}

/// Atomically write a verified cache entry into `cache_dir`.
pub(super) fn store(cache_dir: &Path, entry: &CachedFunctionProof) -> Result<(), String> {
    entry.validate(&entry.cache_key)?;
    let mut builder = fs::DirBuilder::new();
    builder.recursive(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(0o700);
    }
    builder
        .create(cache_dir)
        .map_err(|e| format!("creating TV cache {}: {e}", cache_dir.display()))?;
    let bytes = encode_entry(entry);
    let dest = entry_path(cache_dir, &entry.cache_key);
    let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp = cache_dir.join(format!(".tmp-{}-{seq}", std::process::id()));
    fs::write(&tmp, &bytes).map_err(|e| format!("writing TV cache {}: {e}", tmp.display()))?;
    if let Err(e) = fs::rename(&tmp, &dest) {
        let _ = fs::remove_file(&tmp);
        return Err(format!("publishing TV cache {}: {e}", dest.display()));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{BinaryOp, Entry, Function, IntTy, Mode, Operand, Rvalue, Statement, Ty};
    use crate::program::{Program, item_id};
    use crate::proofs::{FnProofFacts, IntRange, ParamFact, ProofFacts};
    use crate::tv::sym::{Param, Sig};

    fn make_add_fn(delta: u128) -> Function {
        let u32_ty = Ty::Int(IntTy::U32);
        Function {
            generics: Default::default(),
            parameters: vec![u32_ty],
            result: u32_ty,
            variables: vec![u32_ty],
            entry: Entry::Start,
            body: vec![
                Statement::Assign(
                    1,
                    Rvalue::Binary(
                        BinaryOp::Add(Mode::Wrapping),
                        u32_ty,
                        Operand::Copy(0),
                        Operand::Constant(u32_ty, delta),
                    ),
                ),
                Statement::Return(Operand::Copy(1)),
            ],
        }
    }

    fn make_caller_fn(callee: ItemId) -> Function {
        let u32_ty = Ty::Int(IntTy::U32);
        Function {
            generics: Default::default(),
            parameters: vec![u32_ty],
            result: u32_ty,
            variables: vec![u32_ty, u32_ty],
            entry: Entry::Start,
            body: vec![
                Statement::Call(
                    1,
                    FunctionRef::Function(callee, vec![]),
                    vec![Operand::Copy(0)],
                ),
                Statement::Assign(
                    2,
                    Rvalue::Binary(
                        BinaryOp::Add(Mode::Wrapping),
                        u32_ty,
                        Operand::Copy(1),
                        Operand::Constant(u32_ty, 2),
                    ),
                ),
                Statement::Return(Operand::Copy(2)),
            ],
        }
    }

    fn make_spec(id: ItemId, path: &str, name: &str) -> Spec {
        Spec {
            id,
            path: path.into(),
            sig: Sig {
                name: name.into(),
                params: vec![Param::Int {
                    bits: 32,
                    signed: false,
                }],
                ret: 32,
                signed: false,
            },
            facts: FnProofFacts {
                param_facts: vec![(
                    0,
                    ParamFact::Range(IntRange {
                        lo: 0,
                        hi_incl: 1000,
                        signed: false,
                    }),
                )],
                ..FnProofFacts::default()
            },
            comparisons: vec![],
        }
    }

    fn base_flags() -> BuildFlags {
        BuildFlags {
            target: Target::Aarch64,
            darwin: true,
            triple: "arm64-apple-macosx14.0.0".into(),
            layout: super::super::abi::DARWIN_LAYOUT.into(),
            machine: Machine::AcquireRelease,
            target_cpu: None,
            target_features: vec![],
            alias_attributes: true,
            inline_hints: true,
        }
    }

    fn bound_arm64_asm(
        helper_pc: u64,
        caller_pc: u64,
        other_pc: u64,
        caller_insn: &str,
        extra_reloc: Option<&str>,
    ) -> String {
        let mut frame = String::from("\0");
        frame.push_str(&format!("E {helper_pc:x} 8 _helper\n"));
        frame.push_str(&format!("E {caller_pc:x} 8 _caller\n"));
        frame.push_str(&format!("E {other_pc:x} 8 _other\n"));
        frame.push('\0');
        let mut body = String::from(
            "code.o:\tfile format mach-o arm64\n\nDisassembly of section __TEXT,__text:\n\n",
        );
        body.push_str(&format!(
            "{helper_pc:016x} <_helper>:\n\
             {helper_pc:8x}: 11000400 \tadd\tw0, w0, #1\n\
             {:8x}: d65f03c0 \tret\n\n",
            helper_pc + 4
        ));
        body.push_str(&format!(
            "{caller_pc:016x} <_caller>:\n\
             {caller_pc:8x}: {caller_insn}\n"
        ));
        if let Some(reloc) = extra_reloc {
            body.push_str(&format!("{caller_pc:8x}: {reloc}\n"));
        }
        body.push_str(&format!("{:8x}: d65f03c0 \tret\n\n", caller_pc + 4));
        body.push_str(&format!(
            "{other_pc:016x} <_other>:\n\
             {other_pc:8x}: 11001000 \tadd\tw0, w0, #4\n\
             {:8x}: d65f03c0 \tret\n",
            other_pc + 4
        ));
        format!("{frame}{body}")
    }

    fn sample_ir(helper_delta: u32, attr_num: u32, md_num: u32) -> String {
        format!(
            "target datalayout = \"{}\"\n\
             target triple = \"arm64-apple-macosx14.0.0\"\n\
             define i32 @helper(i32 %x) #{attr_num} {{\n\
             entry:\n\
               %r = add i32 %x, {helper_delta}, !range !{md_num}\n\
               ret i32 %r\n\
             }}\n\
             define i32 @caller(i32 %x) #{attr_num} {{\n\
             entry:\n\
               %h = call i32 @helper(i32 %x)\n\
               %r = add i32 %h, 2\n\
               ret i32 %r\n\
             }}\n\
             define i32 @other(i32 %x) #{attr_num} {{\n\
             entry:\n\
               %r = add i32 %x, 4\n\
               ret i32 %r\n\
             }}\n\
             attributes #{attr_num} = {{ nounwind willreturn }}\n\
             !{md_num} = !{{i32 0, i32 2000}}\n",
            super::super::abi::DARWIN_LAYOUT
        )
    }

    #[test]
    fn cache_key_invalidation_covers_callee_contract_abi_insn_reloc_and_antt_identity() {
        let helper_id = item_id(&["demo", "helper"]);
        let caller_id = item_id(&["demo", "caller"]);
        let other_id = item_id(&["demo", "other"]);

        let build_program = |helper_delta: u128| {
            let mut program = Program {
                functions: Default::default(),
                types: Default::default(),
                impls: Default::default(),
                impl_names: Default::default(),
                statics: Default::default(),
                thread_locals: Default::default(),
                foreign_symbols: Default::default(),
                references: Default::default(),
                steps: Default::default(),
            };
            program
                .functions
                .insert(helper_id, ("demo::helper".into(), make_add_fn(helper_delta)));
            program
                .functions
                .insert(caller_id, ("demo::caller".into(), make_caller_fn(helper_id)));
            program
                .functions
                .insert(other_id, ("demo::other".into(), make_add_fn(4)));
            program
        };
        let build_contracts = || {
            let mut specs = BTreeMap::new();
            specs.insert(helper_id, make_spec(helper_id, "demo::helper", "helper"));
            specs.insert(caller_id, make_spec(caller_id, "demo::caller", "caller"));
            specs.insert(other_id, make_spec(other_id, "demo::other", "other"));
            Contracts {
                specs,
                lowering: ProofFacts::default(),
            }
        };

        let program = build_program(1);
        let contracts = build_contracts();
        let flags = base_flags();
        let ir = sample_ir(1, 0, 0);
        let asm = bound_arm64_asm(0x0, 0x8, 0x10, "11000c00 \tadd\tw0, w0, #3", None);
        let antt_id = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";

        let caller_key = function_key(
            &program,
            &contracts,
            &contracts.specs[&caller_id],
            &flags,
            &ir,
            &ir,
            &asm,
            antt_id,
        )
        .unwrap();
        let other_key = function_key(
            &program,
            &contracts,
            &contracts.specs[&other_id],
            &flags,
            &ir,
            &ir,
            &asm,
            antt_id,
        )
        .unwrap();

        // Position independence + metadata/attribute renumbering invariance:
        // shifting `other` in `.text` and renumbering `#0`/`!0` -> `#7`/`!9`
        // keeps `other`'s cache key identical.
        let shifted_ir = sample_ir(1, 7, 9);
        let shifted_asm = bound_arm64_asm(0x0, 0x8, 0x10, "11000c00 \tadd\tw0, w0, #3", None);
        let other_key_renumbered = function_key(
            &program,
            &contracts,
            &contracts.specs[&other_id],
            &flags,
            &shifted_ir,
            &shifted_ir,
            &shifted_asm,
            antt_id,
        )
        .unwrap();
        assert_eq!(other_key, other_key_renumbered);

        // (a) Changed callee MIR body invalidates caller, NOT independent `other`.
        let program_callee_edited = build_program(9);
        let caller_key_callee_mir = function_key(
            &program_callee_edited,
            &contracts,
            &contracts.specs[&caller_id],
            &flags,
            &ir,
            &ir,
            &asm,
            antt_id,
        )
        .unwrap();
        let other_key_callee_mir = function_key(
            &program_callee_edited,
            &contracts,
            &contracts.specs[&other_id],
            &flags,
            &ir,
            &ir,
            &asm,
            antt_id,
        )
        .unwrap();
        assert_ne!(caller_key, caller_key_callee_mir);
        assert_eq!(other_key, other_key_callee_mir);

        // (a') Changed callee contract invalidates caller, NOT `other`.
        let mut contracts_callee_changed = build_contracts();
        contracts_callee_changed
            .specs
            .get_mut(&helper_id)
            .unwrap()
            .facts
            .no_overflow = true;
        assert_ne!(
            caller_key,
            function_key(
                &program,
                &contracts_callee_changed,
                &contracts_callee_changed.specs[&caller_id],
                &flags,
                &ir,
                &ir,
                &asm,
                antt_id,
            )
            .unwrap()
        );
        assert_eq!(
            other_key,
            function_key(
                &program,
                &contracts_callee_changed,
                &contracts_callee_changed.specs[&other_id],
                &flags,
                &ir,
                &ir,
                &asm,
                antt_id,
            )
            .unwrap()
        );

        // (a'') Changed callee IR body invalidates caller, NOT `other`.
        let ir_callee_changed = sample_ir(9, 0, 0);
        assert_ne!(
            caller_key,
            function_key(
                &program,
                &contracts,
                &contracts.specs[&caller_id],
                &flags,
                &ir_callee_changed,
                &ir_callee_changed,
                &asm,
                antt_id,
            )
            .unwrap()
        );
        assert_eq!(
            other_key,
            function_key(
                &program,
                &contracts,
                &contracts.specs[&other_id],
                &flags,
                &ir_callee_changed,
                &ir_callee_changed,
                &asm,
                antt_id,
            )
            .unwrap()
        );

        // (b) Changed contract on caller invalidates caller.
        let mut contracts_self_changed = build_contracts();
        contracts_self_changed
            .specs
            .get_mut(&caller_id)
            .unwrap()
            .comparisons
            .push(vec![["arg0".into(), "<".into(), "const500".into()]]);
        assert_ne!(
            caller_key,
            function_key(
                &program,
                &contracts_self_changed,
                &contracts_self_changed.specs[&caller_id],
                &flags,
                &ir,
                &ir,
                &asm,
                antt_id,
            )
            .unwrap()
        );

        // (c) Changed ABI / target / CPU / feature flags invalidate caller.
        let mut flags_triple = flags.clone();
        flags_triple.triple = "arm64-apple-macosx15.0.0".into();
        assert_ne!(
            caller_key,
            function_key(
                &program,
                &contracts,
                &contracts.specs[&caller_id],
                &flags_triple,
                &ir,
                &ir,
                &asm,
                antt_id,
            )
            .unwrap()
        );
        let mut flags_cpu = flags.clone();
        flags_cpu.target_cpu = Some("apple-m3".into());
        assert_ne!(
            caller_key,
            function_key(
                &program,
                &contracts,
                &contracts.specs[&caller_id],
                &flags_cpu,
                &ir,
                &ir,
                &asm,
                antt_id,
            )
            .unwrap()
        );
        let mut flags_feat = flags.clone();
        flags_feat.target_features.push("+neon".into());
        assert_ne!(
            caller_key,
            function_key(
                &program,
                &contracts,
                &contracts.specs[&caller_id],
                &flags_feat,
                &ir,
                &ir,
                &asm,
                antt_id,
            )
            .unwrap()
        );

        // (d) Changed emitted machine instruction byte invalidates caller, NOT `other`.
        let asm_mutated_insn =
            bound_arm64_asm(0x0, 0x8, 0x10, "11001000 \tadd\tw0, w0, #4", None);
        assert_ne!(
            caller_key,
            function_key(
                &program,
                &contracts,
                &contracts.specs[&caller_id],
                &flags,
                &ir,
                &ir,
                &asm_mutated_insn,
                antt_id,
            )
            .unwrap()
        );
        assert_eq!(
            other_key,
            function_key(
                &program,
                &contracts,
                &contracts.specs[&other_id],
                &flags,
                &ir,
                &ir,
                &asm_mutated_insn,
                antt_id,
            )
            .unwrap()
        );

        // (e) Added / changed relocation inside caller invalidates caller, NOT `other`.
        let asm_with_reloc = bound_arm64_asm(
            0x0,
            0x8,
            0x10,
            "11000c00 \tadd\tw0, w0, #3",
            Some("ARM64_RELOC_BRANCH26 _helper"),
        );
        let caller_key_reloc = function_key(
            &program,
            &contracts,
            &contracts.specs[&caller_id],
            &flags,
            &ir,
            &ir,
            &asm_with_reloc,
            antt_id,
        )
        .unwrap();
        assert_ne!(caller_key, caller_key_reloc);
        let asm_diff_reloc_target = bound_arm64_asm(
            0x0,
            0x8,
            0x10,
            "11000c00 \tadd\tw0, w0, #3",
            Some("ARM64_RELOC_BRANCH26 _other"),
        );
        assert_ne!(
            caller_key_reloc,
            function_key(
                &program,
                &contracts,
                &contracts.specs[&caller_id],
                &flags,
                &ir,
                &ir,
                &asm_diff_reloc_target,
                antt_id,
            )
            .unwrap()
        );
        assert_eq!(
            other_key,
            function_key(
                &program,
                &contracts,
                &contracts.specs[&other_id],
                &flags,
                &ir,
                &ir,
                &asm_with_reloc,
                antt_id,
            )
            .unwrap()
        );

        // AnTT identity change invalidates caller.
        let other_antt_id = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
        assert_ne!(
            caller_key,
            function_key(
                &program,
                &contracts,
                &contracts.specs[&caller_id],
                &flags,
                &ir,
                &ir,
                &asm,
                other_antt_id,
            )
            .unwrap()
        );
    }

    #[test]
    fn cache_entry_roundtrip_and_tamper_rejection() {
        let dir = std::env::temp_dir().join(format!(
            "danger-tv-cache-unit-{}-{}",
            std::process::id(),
            TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir);
        let key = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
        let entry = CachedFunctionProof {
            cache_key: key.into(),
            sample: vec![42],
            obligations: vec![
                CachedObligation {
                    label: "domain".into(),
                    expected: "sat".into(),
                    smt: "(set-logic QF_AUFBV)\n(check-sat)\n".into(),
                    native_main: "pub Inhabited : Type 0\n".into(),
                    native_control: None,
                },
                CachedObligation {
                    label: "mir-ir".into(),
                    expected: "unsat".into(),
                    smt: "(set-logic QF_AUFBV)\n(assert false)\n(check-sat)\n".into(),
                    native_main: "pub Refutation : Type 0\n".into(),
                    native_control: None,
                },
            ],
            links: [vec![1], vec![1], vec![1]],
        };

        // Missing entry -> Miss
        assert!(matches!(load(&dir, key), CacheLookup::Miss));

        // Store + load roundtrip -> Hit
        store(&dir, &entry).unwrap();
        match load(&dir, key) {
            CacheLookup::Hit(loaded) => assert_eq!(loaded, entry),
            CacheLookup::Miss => panic!("expected cache hit"),
            CacheLookup::Corrupt(e) => panic!("unexpected corruption: {e}"),
        }

        // Swapped key filename -> Corrupt (entry.cache_key != expected_key)
        let other_key = "fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210";
        let valid_bytes = fs::read(entry_path(&dir, key)).unwrap();
        fs::write(entry_path(&dir, other_key), &valid_bytes).unwrap();
        assert!(matches!(load(&dir, other_key), CacheLookup::Corrupt(_)));

        // Flip any byte in header, digest, or payload -> Corrupt
        for offset in [0, 4, 10, 80, valid_bytes.len() - 1] {
            let mut mutated = valid_bytes.clone();
            mutated[offset] ^= 0x01;
            fs::write(entry_path(&dir, key), &mutated).unwrap();
            assert!(
                matches!(load(&dir, key), CacheLookup::Corrupt(_)),
                "byte flip at offset {offset} must be rejected"
            );
        }

        // Truncated or trailing bytes -> Corrupt
        fs::write(entry_path(&dir, key), &valid_bytes[..valid_bytes.len() - 2]).unwrap();
        assert!(matches!(load(&dir, key), CacheLookup::Corrupt(_)));
        let mut extended = valid_bytes.clone();
        extended.push(0);
        fs::write(entry_path(&dir, key), &extended).unwrap();
        assert!(matches!(load(&dir, key), CacheLookup::Corrupt(_)));

        // Re-signed entry with invalid structural invariant (sat on translation obligation) -> Corrupt
        let mut bad_entry = entry.clone();
        bad_entry.obligations[1].expected = "sat".into();
        let bad_bytes = encode_entry(&bad_entry);
        fs::write(entry_path(&dir, key), &bad_bytes).unwrap();
        assert!(matches!(load(&dir, key), CacheLookup::Corrupt(_)));

        let _ = fs::remove_dir_all(&dir);
    }
}
