//! Hash-partitioned distributed BFS across processes or machines using a shared directory.
//!
//! Each state is canonicalized (when symmetry reduction is active), encoded as a row of `u64`
//! words, and owned by shard `tree::prints(&words).0 % total`. Rounds synchronize at two
//! atomic file barriers so every state is expanded at its minimum BFS depth without partial-order
//! reopening across shards. When a safety claim breaks or a race is found, shard 0 gathers the
//! compact parent tables and reconstructs a shortest counterexample trace.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fs::{self, File};
use std::io::{self, BufWriter, ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::Duration;

use super::options::Options;
use super::{
    ask, checkpoint, evidence, first_broken, is_overflow, line_of, replay_choice, tell, tree,
    words, Asked, Explorer, Kind, Model, Status, Verdict, What,
};

const MAGIC: &[u8; 8] = b"DGSHRD01";
const VERSION: u32 = 1;
const ROOT_SHARD: u16 = u16::MAX;
const DEDUP_CAP: usize = 65_536;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Clone, Copy, Debug)]
struct ShardParent {
    shard: u16,
    id: u32,
    pid: u16,
    choice: u32,
}

#[derive(Clone, Debug)]
struct PanicInfo {
    pid: usize,
    at: String,
    message: String,
    choices: Vec<usize>,
}

#[derive(Clone, Debug)]
struct BrokenRecord {
    kind: u8,
    id: String,
    line: Option<u32>,
    reason: String,
    origin_shard: usize,
    origin_id: usize,
    last_step: Option<(usize, usize)>,
    panic_info: Option<PanicInfo>,
    deadlock: Vec<(String, String)>,
    leak: Option<String>,
    at_init: bool,
    step_from: Option<(String, String)>,
    refinement_kind: Option<String>,
}

struct AbortGuard {
    dir: PathBuf,
    shard: usize,
    completed: bool,
}

impl Drop for AbortGuard {
    fn drop(&mut self) {
        if !self.completed {
            let _ = write_atomic(&self.dir.join("abort.txt"), self.shard, b"shard aborted\n");
        }
    }
}

fn write_atomic(path: &Path, shard: usize, bytes: &[u8]) -> io::Result<()> {
    let base = path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("shard");
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp = path.with_file_name(format!("{base}.tmp.{}.{shard}.{seq}", std::process::id()));
    let res = (|| -> io::Result<()> {
        let mut f = BufWriter::new(File::create(&tmp)?);
        f.write_all(bytes)?;
        f.flush()?;
        drop(f);
        fs::rename(&tmp, path)
    })();
    if res.is_err() {
        let _ = fs::remove_file(&tmp);
    }
    res
}

fn wait_file(dir: &Path, path: &Path) -> io::Result<Vec<u8>> {
    let abort = dir.join("abort.txt");
    let mut backoff_ms = 1u64;
    loop {
        match fs::read(path) {
            Ok(bytes) => return Ok(bytes),
            Err(e) if e.kind() == ErrorKind::NotFound => {}
            Err(e) => return Err(e),
        }
        if abort.exists() {
            let detail = fs::read_to_string(&abort).unwrap_or_else(|_| "peer shard failed".into());
            return Err(io::Error::other(format!(
                "sharded run aborted: {}",
                detail.trim()
            )));
        }
        thread::sleep(Duration::from_millis(backoff_ms));
        backoff_ms = match backoff_ms {
            1 => 2,
            2 => 5,
            _ => 10,
        };
    }
}

fn kind_tag(kind: Kind) -> u8 {
    match kind {
        Kind::Invariant => 0,
        Kind::Transition => 1,
        Kind::LeadsTo => 2,
        Kind::Refinement => 3,
        Kind::Contract => 4,
        Kind::Panic => 5,
        Kind::Overflow => 6,
        Kind::Deadlock => 7,
        Kind::Leak => 8,
    }
}

fn tag_kind(tag: u8) -> io::Result<Kind> {
    match tag {
        0 => Ok(Kind::Invariant),
        1 => Ok(Kind::Transition),
        2 => Ok(Kind::LeadsTo),
        3 => Ok(Kind::Refinement),
        4 => Ok(Kind::Contract),
        5 => Ok(Kind::Panic),
        6 => Ok(Kind::Overflow),
        7 => Ok(Kind::Deadlock),
        8 => Ok(Kind::Leak),
        _ => Err(io::Error::other("invalid shard claim kind tag")),
    }
}

fn put_u8(out: &mut Vec<u8>, v: u8) {
    out.push(v);
}

fn put_u16(out: &mut Vec<u8>, v: u16) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn put_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn put_u64(out: &mut Vec<u8>, v: u64) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn put_str(out: &mut Vec<u8>, s: &str) {
    put_u64(out, s.len() as u64);
    out.extend_from_slice(s.as_bytes());
}

fn put_opt_u32(out: &mut Vec<u8>, v: Option<u32>) {
    match v {
        None => put_u8(out, 0),
        Some(n) => {
            put_u8(out, 1);
            put_u32(out, n);
        }
    }
}

fn put_opt_str(out: &mut Vec<u8>, v: Option<&str>) {
    match v {
        None => put_u8(out, 0),
        Some(s) => {
            put_u8(out, 1);
            put_str(out, s);
        }
    }
}

fn put_bools(out: &mut Vec<u8>, bits: &[bool]) {
    put_u64(out, bits.len() as u64);
    let mut byte = 0u8;
    for (i, &b) in bits.iter().enumerate() {
        if b {
            byte |= 1 << (i % 8);
        }
        if i % 8 == 7 || i + 1 == bits.len() {
            put_u8(out, byte);
            byte = 0;
        }
    }
}

struct Cursor<'a> {
    data: &'a [u8],
    at: usize,
}

impl<'a> Cursor<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self { data, at: 0 }
    }

    fn take(&mut self, n: usize) -> io::Result<&'a [u8]> {
        let end = self
            .at
            .checked_add(n)
            .ok_or_else(|| io::Error::other("truncated shard message"))?;
        let slice = self
            .data
            .get(self.at..end)
            .ok_or_else(|| io::Error::other("truncated shard message"))?;
        self.at = end;
        Ok(slice)
    }

    fn u8(&mut self) -> io::Result<u8> {
        Ok(self.take(1)?[0])
    }

    fn u16(&mut self) -> io::Result<u16> {
        Ok(u16::from_le_bytes(self.take(2)?.try_into().unwrap()))
    }

    fn u32(&mut self) -> io::Result<u32> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }

    fn u64(&mut self) -> io::Result<u64> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }

    fn bool(&mut self) -> io::Result<bool> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(io::Error::other("invalid bool byte in shard message")),
        }
    }

    fn string(&mut self) -> io::Result<String> {
        let len = self.u64()? as usize;
        let bytes = self.take(len)?;
        String::from_utf8(bytes.to_vec())
            .map_err(|_| io::Error::other("invalid UTF-8 in shard message"))
    }

    fn opt_u32(&mut self) -> io::Result<Option<u32>> {
        match self.u8()? {
            0 => Ok(None),
            1 => Ok(Some(self.u32()?)),
            _ => Err(io::Error::other("invalid option tag in shard message")),
        }
    }

    fn opt_str(&mut self) -> io::Result<Option<String>> {
        match self.u8()? {
            0 => Ok(None),
            1 => Ok(Some(self.string()?)),
            _ => Err(io::Error::other("invalid option tag in shard message")),
        }
    }

    fn bools(&mut self) -> io::Result<Vec<bool>> {
        let len = self.u64()? as usize;
        let bytes = self.take(len.div_ceil(8))?;
        Ok((0..len)
            .map(|i| (bytes[i / 8] & (1 << (i % 8))) != 0)
            .collect())
    }
}

fn check_header(c: &mut Cursor<'_>, expected_fp: u64, expected_total: usize) -> io::Result<usize> {
    let magic = c.take(8)?;
    if magic != MAGIC {
        return Err(io::Error::other("bad shard file header"));
    }
    if c.u32()? != VERSION {
        return Err(io::Error::other("unsupported shard protocol version"));
    }
    let fp = c.u64()?;
    if fp != expected_fp {
        return Err(io::Error::other(
            "shard model or checking options do not match peer shard",
        ));
    }
    let sender = c.u64()? as usize;
    let total = c.u64()? as usize;
    if total != expected_total || sender >= total {
        return Err(io::Error::other("shard count mismatch across peers"));
    }
    Ok(sender)
}

fn write_header(out: &mut Vec<u8>, fp: u64, sender: usize, total: usize) {
    out.extend_from_slice(MAGIC);
    put_u32(out, VERSION);
    put_u64(out, fp);
    put_u64(out, sender as u64);
    put_u64(out, total as u64);
}

fn encode_p1(fp: u64, shard: usize, total: usize, counts: &[u64]) -> Vec<u8> {
    let mut out = Vec::with_capacity(48 + counts.len() * 8);
    write_header(&mut out, fp, shard, total);
    for &n in counts {
        put_u64(&mut out, n);
    }
    out
}

fn decode_p1(bytes: &[u8], fp: u64, total: usize) -> io::Result<Vec<u64>> {
    let mut c = Cursor::new(bytes);
    let _ = check_header(&mut c, fp, total)?;
    let mut counts = Vec::with_capacity(total);
    for _ in 0..total {
        counts.push(c.u64()?);
    }
    Ok(counts)
}

struct P2Summary {
    local_states: usize,
    next_frontier_len: usize,
    local_transitions: u64,
    local_cut: u64,
    hit_limit: bool,
    step_limit: Option<(String, String)>,
    race: Option<(String, usize, usize, usize)>,
    witnessed: Vec<bool>,
    broken: Vec<BrokenRecord>,
    crashed: Vec<u8>,
    crashers: Vec<usize>,
    silent: Vec<(String, u8)>,
}

fn encode_p2(fp: u64, shard: usize, total: usize, s: &P2Summary) -> Vec<u8> {
    let mut out = Vec::with_capacity(128);
    write_header(&mut out, fp, shard, total);
    put_u64(&mut out, s.local_states as u64);
    put_u64(&mut out, s.next_frontier_len as u64);
    put_u64(&mut out, s.local_transitions);
    put_u64(&mut out, s.local_cut);
    put_u8(&mut out, u8::from(s.hit_limit));
    match &s.step_limit {
        None => put_u8(&mut out, 0),
        Some((who, at)) => {
            put_u8(&mut out, 1);
            put_str(&mut out, who);
            put_str(&mut out, at);
        }
    }
    match &s.race {
        None => put_u8(&mut out, 0),
        Some((msg, rshard, rid, pid)) => {
            put_u8(&mut out, 1);
            put_str(&mut out, msg);
            put_u64(&mut out, *rshard as u64);
            put_u64(&mut out, *rid as u64);
            put_u64(&mut out, *pid as u64);
        }
    }
    put_bools(&mut out, &s.witnessed);
    put_u64(&mut out, s.broken.len() as u64);
    for b in &s.broken {
        put_u8(&mut out, b.kind);
        put_str(&mut out, &b.id);
        put_opt_u32(&mut out, b.line);
        put_str(&mut out, &b.reason);
        put_u64(&mut out, b.origin_shard as u64);
        put_u64(&mut out, b.origin_id as u64);
        match b.last_step {
            None => put_u8(&mut out, 0),
            Some((pid, choice)) => {
                put_u8(&mut out, 1);
                put_u64(&mut out, pid as u64);
                put_u64(&mut out, choice as u64);
            }
        }
        match &b.panic_info {
            None => put_u8(&mut out, 0),
            Some(p) => {
                put_u8(&mut out, 1);
                put_u64(&mut out, p.pid as u64);
                put_str(&mut out, &p.at);
                put_str(&mut out, &p.message);
                put_u64(&mut out, p.choices.len() as u64);
                for &ch in &p.choices {
                    put_u64(&mut out, ch as u64);
                }
            }
        }
        put_u64(&mut out, b.deadlock.len() as u64);
        for (who, at) in &b.deadlock {
            put_str(&mut out, who);
            put_str(&mut out, at);
        }
        put_opt_str(&mut out, b.leak.as_deref());
        put_u8(&mut out, u8::from(b.at_init));
        match &b.step_from {
            None => put_u8(&mut out, 0),
            Some((who, from)) => {
                put_u8(&mut out, 1);
                put_str(&mut out, who);
                put_str(&mut out, from);
            }
        }
        put_opt_str(&mut out, b.refinement_kind.as_deref());
    }
    put_u64(&mut out, s.crashed.len() as u64);
    out.extend_from_slice(&s.crashed);
    put_u64(&mut out, s.crashers.len() as u64);
    for &pid in &s.crashers {
        put_u64(&mut out, pid as u64);
    }
    put_u64(&mut out, s.silent.len() as u64);
    for (name, tag) in &s.silent {
        put_str(&mut out, name);
        put_u8(&mut out, *tag);
    }
    out
}

fn decode_p2(bytes: &[u8], fp: u64, total: usize) -> io::Result<P2Summary> {
    let mut c = Cursor::new(bytes);
    let _ = check_header(&mut c, fp, total)?;
    let local_states = c.u64()? as usize;
    let next_frontier_len = c.u64()? as usize;
    let local_transitions = c.u64()?;
    let local_cut = c.u64()?;
    let hit_limit = c.bool()?;
    let step_limit = match c.u8()? {
        0 => None,
        1 => Some((c.string()?, c.string()?)),
        _ => return Err(io::Error::other("invalid step_limit tag")),
    };
    let race = match c.u8()? {
        0 => None,
        1 => Some((
            c.string()?,
            c.u64()? as usize,
            c.u64()? as usize,
            c.u64()? as usize,
        )),
        _ => return Err(io::Error::other("invalid race tag")),
    };
    let witnessed = c.bools()?;
    let broken_len = c.u64()? as usize;
    let mut broken = Vec::with_capacity(broken_len);
    for _ in 0..broken_len {
        let kind = c.u8()?;
        let id = c.string()?;
        let line = c.opt_u32()?;
        let reason = c.string()?;
        let origin_shard = c.u64()? as usize;
        let origin_id = c.u64()? as usize;
        let last_step = match c.u8()? {
            0 => None,
            1 => Some((c.u64()? as usize, c.u64()? as usize)),
            _ => return Err(io::Error::other("invalid last_step tag")),
        };
        let panic_info = match c.u8()? {
            0 => None,
            1 => {
                let pid = c.u64()? as usize;
                let at = c.string()?;
                let message = c.string()?;
                let clen = c.u64()? as usize;
                let mut choices = Vec::with_capacity(clen);
                for _ in 0..clen {
                    choices.push(c.u64()? as usize);
                }
                Some(PanicInfo {
                    pid,
                    at,
                    message,
                    choices,
                })
            }
            _ => return Err(io::Error::other("invalid panic_info tag")),
        };
        let dlen = c.u64()? as usize;
        let mut deadlock = Vec::with_capacity(dlen);
        for _ in 0..dlen {
            deadlock.push((c.string()?, c.string()?));
        }
        let leak = c.opt_str()?;
        let at_init = c.bool()?;
        let step_from = match c.u8()? {
            0 => None,
            1 => Some((c.string()?, c.string()?)),
            _ => return Err(io::Error::other("invalid step_from tag")),
        };
        let refinement_kind = c.opt_str()?;
        broken.push(BrokenRecord {
            kind,
            id,
            line,
            reason,
            origin_shard,
            origin_id,
            last_step,
            panic_info,
            deadlock,
            leak,
            at_init,
            step_from,
            refinement_kind,
        });
    }
    let crashed_len = c.u64()? as usize;
    let crashed = c.take(crashed_len)?.to_vec();
    let crashers_len = c.u64()? as usize;
    let mut crashers = Vec::with_capacity(crashers_len);
    for _ in 0..crashers_len {
        crashers.push(c.u64()? as usize);
    }
    let silent_len = c.u64()? as usize;
    let mut silent = Vec::with_capacity(silent_len);
    for _ in 0..silent_len {
        silent.push((c.string()?, c.u8()?));
    }
    Ok(P2Summary {
        local_states,
        next_frontier_len,
        local_transitions,
        local_cut,
        hit_limit,
        step_limit,
        race,
        witnessed,
        broken,
        crashed,
        crashers,
        silent,
    })
}

type OutgoingState = (u32, u16, u32, Vec<u64>);

fn encode_messages(fp: u64, shard: usize, total: usize, items: &[OutgoingState]) -> Vec<u8> {
    let mut out = Vec::with_capacity(48 + items.len() * 32);
    write_header(&mut out, fp, shard, total);
    put_u64(&mut out, items.len() as u64);
    for (parent_id, pid, choice, words) in items {
        put_u32(&mut out, *parent_id);
        put_u16(&mut out, *pid);
        put_u32(&mut out, *choice);
        put_u64(&mut out, words.len() as u64);
        for &w in words {
            put_u64(&mut out, w);
        }
    }
    out
}

fn decode_messages(bytes: &[u8], fp: u64, total: usize) -> io::Result<Vec<OutgoingState>> {
    let mut c = Cursor::new(bytes);
    let _ = check_header(&mut c, fp, total)?;
    let count = c.u64()? as usize;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let parent_id = c.u32()?;
        let pid = c.u16()?;
        let choice = c.u32()?;
        let wlen = c.u64()? as usize;
        let mut words = Vec::with_capacity(wlen);
        for _ in 0..wlen {
            words.push(c.u64()?);
        }
        out.push((parent_id, pid, choice, words));
    }
    Ok(out)
}

fn encode_parents(fp: u64, shard: usize, total: usize, parents: &[ShardParent]) -> Vec<u8> {
    let mut out = Vec::with_capacity(48 + parents.len() * 12);
    write_header(&mut out, fp, shard, total);
    put_u64(&mut out, parents.len() as u64);
    for p in parents {
        put_u16(&mut out, p.shard);
        put_u32(&mut out, p.id);
        put_u16(&mut out, p.pid);
        put_u32(&mut out, p.choice);
    }
    out
}

fn decode_parents(bytes: &[u8], fp: u64, total: usize) -> io::Result<Vec<ShardParent>> {
    let mut c = Cursor::new(bytes);
    let _ = check_header(&mut c, fp, total)?;
    let len = c.u64()? as usize;
    let mut out = Vec::with_capacity(len);
    for _ in 0..len {
        out.push(ShardParent {
            shard: c.u16()?,
            id: c.u32()?,
            pid: c.u16()?,
            choice: c.u32()?,
        });
    }
    Ok(out)
}

fn reconstruct_path(
    all_parents: &[Vec<ShardParent>],
    mut shard: usize,
    mut id: usize,
    last_step: Option<(usize, usize)>,
) -> io::Result<Vec<(usize, usize)>> {
    let mut path = Vec::new();
    let max_steps = all_parents.iter().map(Vec::len).sum::<usize>() + 1;
    loop {
        let p = all_parents
            .get(shard)
            .and_then(|v| v.get(id))
            .copied()
            .ok_or_else(|| io::Error::other("corrupt shard parent table"))?;
        if p.shard == ROOT_SHARD {
            break;
        }
        path.push((p.pid as usize, p.choice as usize));
        if path.len() > max_steps {
            return Err(io::Error::other("cycle in shard parent table"));
        }
        shard = p.shard as usize;
        id = p.id as usize;
    }
    path.reverse();
    if let Some(step) = last_step {
        path.push(step);
    }
    Ok(path)
}

fn record_broken(broken: &mut Vec<BrokenRecord>, rec: BrokenRecord) {
    if !broken.iter().any(|b| b.id == rec.id) {
        broken.push(rec);
    }
}

fn check_state_invariants<M: Model>(
    ex: &mut Explorer<M>,
    state: &M::State,
    shard: usize,
    id: usize,
    at_init: bool,
    broken: &mut Vec<BrokenRecord>,
    silent: &mut Vec<(String, u8)>,
) {
    let mut saw = Vec::new();
    ex.witnessed.ask_sym::<M>(&ex.antecedents, state, &ex.symmetry, &mut saw);
    ex.witnessed.note(&saw);
    for i in 0..ex.invariants.len() {
        while ex.asked_invariants[i] != Asked::Nothing {
            match ex.breaks(i, state) {
                Ok(false) => break,
                Ok(true) => {
                    ex.asked_invariants[i] = Asked::Panics;
                    let name = ex.invariants[i].name.clone();
                    let reason = if at_init {
                        "it is false before any process moves"
                    } else {
                        "a run reaches a state in which it is false"
                    };
                    record_broken(
                        broken,
                        BrokenRecord {
                            kind: kind_tag(Kind::Invariant),
                            id: name,
                            line: None,
                            reason: reason.into(),
                            origin_shard: shard,
                            origin_id: id,
                            last_step: None,
                            panic_info: None,
                            deadlock: Vec::new(),
                            leak: None,
                            at_init,
                            step_from: None,
                            refinement_kind: None,
                        },
                    );
                }
                Err(why) => {
                    ex.asked_invariants[i] = Asked::Nothing;
                    let kind = if is_overflow(&why.message) {
                        Kind::Overflow
                    } else {
                        Kind::Panic
                    };
                    silent.push((why.name.clone(), kind_tag(kind)));
                    record_broken(
                        broken,
                        BrokenRecord {
                            kind: kind_tag(kind),
                            id: kind.slug().to_owned(),
                            line: None,
                            reason: format!(
                                "{} `{}` panicked instead of being true or false: {}",
                                why.kind, why.name, why.message
                            ),
                            origin_shard: shard,
                            origin_id: id,
                            last_step: None,
                            panic_info: None,
                            deadlock: Vec::new(),
                            leak: None,
                            at_init,
                            step_from: None,
                            refinement_kind: None,
                        },
                    );
                }
            }
        }
    }
}

fn should_stop_for_failure(options: &Options, all_broken: &[BrokenRecord]) -> bool {
    if all_broken.is_empty() {
        return false;
    }
    if let Some(sought) = &options.until {
        let has = |id: &str| all_broken.iter().any(|b| b.id == id);
        if options.every_failure {
            !sought.is_empty() && sought.iter().all(|id| has(id))
        } else {
            all_broken
                .first()
                .is_some_and(|first| !sought.contains(&first.id) || sought.iter().all(|id| has(id)))
        }
    } else {
        !options.every_failure
    }
}

fn owner_of(words: &[u64], total: usize) -> usize {
    (tree::prints(words).0 as usize) % total
}

/// Why the shard's tree had no room for a state: the spill cap it reached, or else `otherwise`.
fn no_room<M: Model>(ex: &Explorer<M>, otherwise: &str) -> io::Error {
    let spilled = ex.rows.as_ref().and_then(|kept| kept.tree.read().spill_error());
    io::Error::other(spilled.unwrap_or_else(|| otherwise.to_owned()))
}

pub(super) fn run<M: Model>(ex: &mut Explorer<M>, options: &Options) -> io::Result<Verdict> {
    let cfg = options
        .shard
        .clone()
        .ok_or_else(|| io::Error::other("missing shard config"))?;
    let (k, total, dir) = (cfg.index, cfg.total, cfg.dir);
    fs::create_dir_all(&dir)?;
    let mut guard = AbortGuard {
        dir: dir.clone(),
        shard: k,
        completed: false,
    };

    let model_fp = checkpoint::model_fingerprint(ex);
    ex.asked_invariants = vec![Asked::All; ex.invariants.len()];
    ex.asked_refinements = vec![Asked::All; ex.refinements.len()];
    if k == 0 {
        let counts = [
            ex.processes,
            ex.invariants.len(),
            ex.properties.len() + ex.persistence.len(),
            ex.refinements.iter().filter(|r| r.claim() == crate::claims::Kind::Refinement).count(),
        ];
        let groups: Vec<_> = ex
            .symmetry
            .groups
            .iter()
            .map(|g| (M::process_name(g.start), M::process_name(g.end - 1), g.len()))
            .collect();
        words::opening(&ex.name, counts, None, &groups);
    }

    let mut parents: Vec<ShardParent> = Vec::new();
    let mut room = tree::Room::default();
    let mut words_buf = Vec::new();
    let mut local_transitions = 0u64;
    let mut local_cut = 0u64;
    let mut local_broken: Vec<BrokenRecord> = Vec::new();
    let mut local_crashed: BTreeSet<u8> = BTreeSet::new();
    let mut local_crashers: BTreeSet<usize> = BTreeSet::new();
    let mut local_silent: Vec<(String, u8)> = Vec::new();
    let mut local_race: Option<(String, usize, usize, usize)> = None;
    let mut local_step_limit: Option<(String, String)> = None;
    let mut hit_limit = false;

    let init = ex.canonical(M::init()).0;
    let init_owner = {
        let kept = ex
            .rows
            .as_ref()
            .ok_or_else(|| io::Error::other("sharded checking requires row-serializable state"))?;
        words_buf.clear();
        kept.rows.encode(&init, &mut words_buf);
        owner_of(&words_buf, total)
    };
    if k == init_owner {
        let admitted = {
            let kept = ex.rows.as_ref().expect("rows checked");
            let added = kept.tree.reading(&mut room).add(&words_buf, None);
            match added {
                Some(added) => kept.tree.admit_root(0, added.root),
                None => false,
            }
        };
        if !admitted {
            return Err(no_room(ex, "out of memory admitting initial state in shard tree"));
        }
        parents.push(ShardParent {
            shard: ROOT_SHARD,
            id: 0,
            pid: 0,
            choice: 0,
        });
        check_state_invariants(
            ex,
            &init,
            k,
            0,
            true,
            &mut local_broken,
            &mut local_silent,
        );
        for i in 0..ex.refinements.len() {
            let (name, kind, noun, claim) = {
                let r = &ex.refinements[i];
                (r.name().to_owned(), r.kind().to_owned(), r.noun(), r.claim())
            };
            match ask(noun, &name, || ex.refinements[i].check_init(&init)) {
                Ok(Ok(())) => {}
                Ok(Err(why)) => {
                    ex.asked_refinements[i] = Asked::Panics;
                    record_broken(
                        &mut local_broken,
                        BrokenRecord {
                            kind: kind_tag(claim),
                            id: name,
                            line: None,
                            reason: why,
                            origin_shard: k,
                            origin_id: 0,
                            last_step: None,
                            panic_info: None,
                            deadlock: Vec::new(),
                            leak: None,
                            at_init: true,
                            step_from: None,
                            refinement_kind: Some(kind),
                        },
                    );
                }
                Err(why) => {
                    ex.asked_refinements[i] = Asked::Nothing;
                    let kind_e = if is_overflow(&why.message) {
                        Kind::Overflow
                    } else {
                        Kind::Panic
                    };
                    local_silent.push((why.name.clone(), kind_tag(kind_e)));
                    record_broken(
                        &mut local_broken,
                        BrokenRecord {
                            kind: kind_tag(kind_e),
                            id: kind_e.slug().to_owned(),
                            line: None,
                            reason: format!(
                                "{} `{}` panicked instead of being true or false: {}",
                                why.kind, why.name, why.message
                            ),
                            origin_shard: k,
                            origin_id: 0,
                            last_step: None,
                            panic_info: None,
                            deadlock: Vec::new(),
                            leak: None,
                            at_init: true,
                            step_from: None,
                            refinement_kind: None,
                        },
                    );
                }
            }
        }
    }

    let mut round = 0usize;
    let mut round_start = 0usize;
    let mut round_end = parents.len();
    let mut global_states_so_far = 1usize;
    let mut stop_after_init = should_stop_for_failure(options, &local_broken);
    let final_verdict: Verdict;
    let mut total_states: usize;
    let mut total_transitions: u64;
    let mut total_cut: u64;
    let mut all_broken: Vec<BrokenRecord>;
    let mut all_crashed: BTreeSet<u8>;
    let mut all_crashers: BTreeSet<usize>;
    let mut all_silent: Vec<(String, u8)>;
    let mut first_race: Option<(String, usize, usize, usize)>;
    let mut merged_witnessed: Vec<bool>;

    loop {
        let mut outbox: Vec<Vec<OutgoingState>> = (0..total).map(|_| Vec::new()).collect();
        let mut sent_dedup: Vec<HashSet<Vec<u64>>> = (0..total).map(|_| HashSet::new()).collect();
        let mut local_new = 0usize;
        let mut steps = super::Steps::default();

        if !stop_after_init {
            for current in round_start..round_end {
                let here = {
                    let kept = ex.rows.as_ref().expect("rows checked");
                    let read = kept
                        .tree
                        .read()
                        .read_state(current as u32)
                        .ok_or_else(|| io::Error::other("missing state in shard tree"))?;
                    kept.rows
                        .decode(read.words())
                        .ok_or_else(|| io::Error::other("failed to decode state from shard tree"))?
                };
                let is_root = k == init_owner && current == 0;
                if !is_root && !ex.constraints.is_empty() {
                    match first_broken("constraint", &ex.constraints, &here) {
                        Ok(None) => {}
                        Ok(Some(_)) => {
                            local_cut += 1;
                            continue;
                        }
                        Err(why) => {
                            let kind_e = if is_overflow(&why.message) {
                                Kind::Overflow
                            } else {
                                Kind::Panic
                            };
                            local_silent.push((why.name.clone(), kind_tag(kind_e)));
                            record_broken(
                                &mut local_broken,
                                BrokenRecord {
                                    kind: kind_tag(kind_e),
                                    id: kind_e.slug().to_owned(),
                                    line: None,
                                    reason: format!(
                                        "{} `{}` panicked instead of being true or false: {}",
                                        why.kind, why.name, why.message
                                    ),
                                    origin_shard: k,
                                    origin_id: current,
                                    last_step: None,
                                    panic_info: None,
                                    deadlock: Vec::new(),
                                    leak: None,
                                    at_init: false,
                                    step_from: None,
                                    refinement_kind: None,
                                },
                            );
                            continue;
                        }
                    }
                }
                let mut rest = None;
                let mut enabled = 0u64;
                let mut waiting_on_lock = Vec::new();
                let mut crashed = false;
                loop {
                    steps.events.clear();
                    steps.saw.clear();
                    // A shard asks every claim of the states it admits itself.
                    rest = ex.expand_here(&here, rest.take(), &mut steps, None).0;
                    for event in steps.events.drain(..).flatten() {
                        let super::Event {
                            pid,
                            choice,
                            race,
                            what,
                        } = event;
                        if let Some(msg) = race {
                            local_race.get_or_insert((msg, k, current, pid));
                        }
                        let ran = match what {
                            What::Ran(ran) => ran,
                            What::Stopped(status) => {
                                if status == Status::BlockedOnLock
                                    && waiting_on_lock.last() != Some(&pid)
                                {
                                    waiting_on_lock.push(pid);
                                }
                                continue;
                            }
                            What::StepLimit => {
                                local_step_limit.get_or_insert((
                                    M::process_name(pid),
                                    M::location(&here, pid),
                                ));
                                rest = None;
                                break;
                            }
                            What::Panic { message, choices } => {
                                crashed = true;
                                let overflow = is_overflow(&message);
                                let claim = if overflow {
                                    Kind::Overflow
                                } else {
                                    Kind::Panic
                                };
                                local_crashed.insert(kind_tag(claim));
                                local_crashers.insert(pid);
                                let at = M::location(&here, pid);
                                record_broken(
                                    &mut local_broken,
                                    BrokenRecord {
                                        kind: kind_tag(claim),
                                        id: claim.slug().to_owned(),
                                        line: line_of(&at),
                                        reason: format!("{}: {message}", M::process_name(pid)),
                                        origin_shard: k,
                                        origin_id: current,
                                        last_step: None,
                                        panic_info: Some(PanicInfo {
                                            pid,
                                            at,
                                            message,
                                            choices,
                                        }),
                                        deadlock: Vec::new(),
                                        leak: None,
                                        at_init: false,
                                        step_from: None,
                                        refinement_kind: None,
                                    },
                                );
                                continue;
                            }
                        };
                        enabled |= 1 << pid;
                        local_transitions += 1;
                        let next_state = match ran.next {
                            Some(next) => next,
                            None => {
                                let Some(next) = replay_choice::<M>(&here, pid, choice) else {
                                    ex.diverged.store(true, std::sync::atomic::Ordering::Relaxed);
                                    continue;
                                };
                                Box::new(ex.canonical(next).0)
                            }
                        };
                        if !ex.refinements.is_empty() {
                            let target_state = ran.raw.as_deref().unwrap_or(&next_state);
                            let mut saw = Vec::new();
                            ex.witnessed.ask_transition(
                                ex.antecedents.len(),
                                &ex.transition_antecedents,
                                &here,
                                target_state,
                                &mut saw,
                            );
                            ex.witnessed.note(&saw);
                            for i in 0..ex.refinements.len() {
                                while ex.asked_refinements[i] != Asked::Nothing {
                                    match ex.refined(i, &here, target_state) {
                                        Ok(Ok(())) => break,
                                        Ok(Err(why)) => {
                                            ex.asked_refinements[i] = Asked::Panics;
                                            let (name, kind, claim) = {
                                                let r = &ex.refinements[i];
                                                (
                                                    r.name().to_owned(),
                                                    r.kind().to_owned(),
                                                    r.claim(),
                                                )
                                            };
                                            let from = M::location(&here, pid);
                                            record_broken(
                                                &mut local_broken,
                                                BrokenRecord {
                                                    kind: kind_tag(claim),
                                                    id: name,
                                                    line: line_of(&from),
                                                    reason: why,
                                                    origin_shard: k,
                                                    origin_id: current,
                                                    last_step: Some((pid, choice)),
                                                    panic_info: None,
                                                    deadlock: Vec::new(),
                                                    leak: None,
                                                    at_init: false,
                                                    step_from: Some((M::process_name(pid), from)),
                                                    refinement_kind: Some(kind),
                                                },
                                            );
                                        }
                                        Err(why) => {
                                            ex.asked_refinements[i] = Asked::Nothing;
                                            let kind_e = if is_overflow(&why.message) {
                                                Kind::Overflow
                                            } else {
                                                Kind::Panic
                                            };
                                            local_silent.push((why.name.clone(), kind_tag(kind_e)));
                                            record_broken(
                                                &mut local_broken,
                                                BrokenRecord {
                                                    kind: kind_tag(kind_e),
                                                    id: kind_e.slug().to_owned(),
                                                    line: None,
                                                    reason: format!(
                                                        "{} `{}` panicked instead of being true or false: {}",
                                                        why.kind, why.name, why.message
                                                    ),
                                                    origin_shard: k,
                                                    origin_id: current,
                                                    last_step: Some((pid, choice)),
                                                    panic_info: None,
                                                    deadlock: Vec::new(),
                                                    leak: None,
                                                    at_init: false,
                                                    step_from: None,
                                                    refinement_kind: None,
                                                },
                                            );
                                        }
                                    }
                                }
                            }
                        }

                        words_buf.clear();
                        ex.rows
                            .as_ref()
                            .expect("rows checked")
                            .rows
                            .encode(&next_state, &mut words_buf);
                        let dest = owner_of(&words_buf, total);
                        if dest == k {
                            let added = {
                                let kept = ex.rows.as_ref().expect("rows checked");
                                kept.tree.reading(&mut room).add(&words_buf, None)
                            };
                            let Some(added) = added else {
                                return Err(no_room(ex, "out of memory adding state to shard tree"));
                            };
                            if let tree::Root::Pair(_) = added.root {
                                if global_states_so_far + local_new >= options.max_states {
                                    hit_limit = true;
                                } else {
                                    let new_id = parents.len();
                                    let ok = {
                                        let kept = ex.rows.as_ref().expect("rows checked");
                                        kept.tree.admit_root(new_id as u32, added.root)
                                    };
                                    if !ok {
                                        if let Some(err) = ex
                                            .rows
                                            .as_ref()
                                            .and_then(|kept| kept.tree.read().spill_error())
                                        {
                                            return Err(io::Error::other(err));
                                        }
                                        return Err(io::Error::other(
                                            "out of memory admitting state in shard tree",
                                        ));
                                    }
                                    parents.push(ShardParent {
                                        shard: k as u16,
                                        id: current as u32,
                                        pid: pid as u16,
                                        choice: choice as u32,
                                    });
                                    local_new += 1;
                                    check_state_invariants(
                                        ex,
                                        &next_state,
                                        k,
                                        new_id,
                                        false,
                                        &mut local_broken,
                                        &mut local_silent,
                                    );
                                }
                            }
                        } else {
                            let allow = if sent_dedup[dest].len() < DEDUP_CAP {
                                sent_dedup[dest].insert(words_buf.clone())
                            } else {
                                true
                            };
                            if allow {
                                outbox[dest].push((
                                    current as u32,
                                    pid as u16,
                                    choice as u32,
                                    words_buf.clone(),
                                ));
                            }
                        }
                    }
                    if rest.is_none() {
                        break;
                    }
                }
                if local_step_limit.is_some() {
                    break;
                }
                if enabled == 0 && !crashed {
                    let unfinished: Vec<usize> = (0..ex.processes)
                        .filter(|&pid| !M::is_daemon(pid) && !M::is_done(&here, pid))
                        .collect();
                    if (!waiting_on_lock.is_empty() || !unfinished.is_empty()) && !super::promised::<M>(&here) {
                        let mut named = Vec::new();
                        for &pid in waiting_on_lock
                            .iter()
                            .chain(unfinished.iter().filter(|p| !waiting_on_lock.contains(p)))
                        {
                            named.push((M::process_name(pid), M::location(&here, pid)));
                        }
                        let stuck = waiting_on_lock
                            .iter()
                            .chain(&unfinished)
                            .next()
                            .and_then(|&pid| line_of(&M::location(&here, pid)));
                        record_broken(
                            &mut local_broken,
                            BrokenRecord {
                                kind: kind_tag(Kind::Deadlock),
                                id: Kind::Deadlock.slug().to_owned(),
                                line: stuck,
                                reason: "a run reaches a state in which no process can move".into(),
                                origin_shard: k,
                                origin_id: current,
                                last_step: None,
                                panic_info: None,
                                deadlock: named,
                                leak: None,
                                at_init: false,
                                step_from: None,
                                refinement_kind: None,
                            },
                        );
                    }
                    if let Some(why) = M::leaked(&here) {
                        record_broken(
                            &mut local_broken,
                            BrokenRecord {
                                kind: kind_tag(Kind::Leak),
                                id: Kind::Leak.slug().to_owned(),
                                line: None,
                                reason: why.clone(),
                                origin_shard: k,
                                origin_id: current,
                                last_step: None,
                                panic_info: None,
                                deadlock: Vec::new(),
                                leak: Some(why),
                                at_init: false,
                                step_from: None,
                                refinement_kind: None,
                            },
                        );
                    }
                }
            }
        }
        stop_after_init = false;

        let mut counts = vec![0u64; total];
        for (dest, items) in outbox.iter().enumerate() {
            if dest != k && !items.is_empty() {
                counts[dest] = items.len() as u64;
                let msg_path = dir.join(format!("r{round}_msg_{k}_{dest}.bin"));
                let bytes = encode_messages(model_fp, k, total, items);
                write_atomic(&msg_path, k, &bytes)?;
            }
        }
        drop(outbox);
        drop(sent_dedup);

        let p1_path = dir.join(format!("r{round}_p1_{k}.bin"));
        write_atomic(&p1_path, k, &encode_p1(model_fp, k, total, &counts))?;
        let mut p1_all = Vec::with_capacity(total);
        for j in 0..total {
            if j == k {
                p1_all.push(counts.clone());
            } else {
                let bytes = wait_file(&dir, &dir.join(format!("r{round}_p1_{j}.bin")))?;
                p1_all.push(decode_p1(&bytes, model_fp, total)?);
            }
        }

        for (src, src_counts) in p1_all.iter().enumerate() {
            if src == k || src_counts[k] == 0 {
                continue;
            }
            let msg_path = dir.join(format!("r{round}_msg_{src}_{k}.bin"));
            let bytes = wait_file(&dir, &msg_path)?;
            let _ = fs::remove_file(&msg_path);
            let incoming = decode_messages(&bytes, model_fp, total)?;
            for (parent_id, pid, choice, words) in incoming {
                let added = {
                    let kept = ex.rows.as_ref().expect("rows checked");
                    kept.tree.reading(&mut room).add(&words, None)
                };
                let Some(added) = added else {
                    return Err(no_room(ex, "out of memory adding incoming state to shard tree"));
                };
                if let tree::Root::Pair(_) = added.root {
                    if global_states_so_far + local_new >= options.max_states {
                        hit_limit = true;
                        continue;
                    }
                    let new_id = parents.len();
                    let ok = {
                        let kept = ex.rows.as_ref().expect("rows checked");
                        kept.tree.admit_root(new_id as u32, added.root)
                    };
                    if !ok {
                        if let Some(err) = ex
                            .rows
                            .as_ref()
                            .and_then(|kept| kept.tree.read().spill_error())
                        {
                            return Err(io::Error::other(err));
                        }
                        return Err(io::Error::other(
                            "out of memory admitting incoming state in shard tree",
                        ));
                    }
                    parents.push(ShardParent {
                        shard: src as u16,
                        id: parent_id,
                        pid,
                        choice,
                    });
                    local_new += 1;
                    let next_state = ex
                        .rows
                        .as_ref()
                        .expect("rows checked")
                        .rows
                        .decode(&words)
                        .ok_or_else(|| io::Error::other("failed to decode incoming state"))?;
                    check_state_invariants(
                        ex,
                        &next_state,
                        k,
                        new_id,
                        false,
                        &mut local_broken,
                        &mut local_silent,
                    );
                }
            }
        }

        let summary = P2Summary {
            local_states: parents.len(),
            next_frontier_len: parents.len() - round_end,
            local_transitions,
            local_cut,
            hit_limit,
            step_limit: local_step_limit.clone(),
            race: local_race.clone(),
            witnessed: ex.witnessed.snapshot(),
            broken: local_broken.clone(),
            crashed: local_crashed.iter().copied().collect(),
            crashers: local_crashers.iter().copied().collect(),
            silent: local_silent.clone(),
        };
        let p2_path = dir.join(format!("r{round}_p2_{k}.bin"));
        write_atomic(&p2_path, k, &encode_p2(model_fp, k, total, &summary))?;

        let mut p2_all = Vec::with_capacity(total);
        for j in 0..total {
            if j == k {
                p2_all.push(P2Summary {
                    local_states: summary.local_states,
                    next_frontier_len: summary.next_frontier_len,
                    local_transitions: summary.local_transitions,
                    local_cut: summary.local_cut,
                    hit_limit: summary.hit_limit,
                    step_limit: summary.step_limit.clone(),
                    race: summary.race.clone(),
                    witnessed: summary.witnessed.clone(),
                    broken: summary.broken.clone(),
                    crashed: summary.crashed.clone(),
                    crashers: summary.crashers.clone(),
                    silent: summary.silent.clone(),
                });
            } else {
                let bytes = wait_file(&dir, &dir.join(format!("r{round}_p2_{j}.bin")))?;
                p2_all.push(decode_p2(&bytes, model_fp, total)?);
            }
        }
        let _ = fs::remove_file(&p1_path);
        if round > 0 {
            let _ = fs::remove_file(dir.join(format!("r{}_p2_{k}.bin", round - 1)));
        }

        total_states = p2_all.iter().map(|s| s.local_states).sum();
        let total_frontier: usize = p2_all.iter().map(|s| s.next_frontier_len).sum();
        total_transitions = p2_all.iter().map(|s| s.local_transitions).sum();
        total_cut = p2_all.iter().map(|s| s.local_cut).sum();
        let any_hit_limit =
            p2_all.iter().any(|s| s.hit_limit) || total_states >= options.max_states;

        merged_witnessed = vec![false; ex.witnessed.len()];
        all_crashed = BTreeSet::new();
        all_crashers = BTreeSet::new();
        all_silent = Vec::new();
        let mut first_step_limit = None;
        first_race = None;
        let mut by_id: BTreeMap<String, BrokenRecord> = BTreeMap::new();
        for s in &p2_all {
            for (slot, &b) in merged_witnessed.iter_mut().zip(&s.witnessed) {
                *slot |= b;
            }
            if first_step_limit.is_none() {
                first_step_limit = s.step_limit.clone();
            }
            if first_race.is_none() {
                first_race = s.race.clone();
            }
            all_crashed.extend(&s.crashed);
            all_crashers.extend(&s.crashers);
            for item in &s.silent {
                if !all_silent.contains(item) {
                    all_silent.push(item.clone());
                }
            }
            for rec in &s.broken {
                let replace = by_id
                    .get(&rec.id)
                    .is_none_or(|old| (rec.origin_shard, rec.origin_id) < (old.origin_shard, old.origin_id));
                if replace {
                    by_id.insert(rec.id.clone(), rec.clone());
                }
            }
        }
        all_broken = by_id.into_values().collect();
        all_broken.sort_by(|a, b| (a.kind, &a.id, a.origin_shard, a.origin_id).cmp(&(b.kind, &b.id, b.origin_shard, b.origin_id)));
        ex.witnessed.restore(&merged_witnessed);

        if let Some((who, at)) = first_step_limit {
            if k == 0 {
                words::step_limit(total_states, &who, &at);
            }
            final_verdict = Verdict::StepLimit;
            break;
        }
        if should_stop_for_failure(options, &all_broken) {
            final_verdict = Verdict::Fail;
            break;
        }
        if any_hit_limit && total_frontier > 0 {
            final_verdict = Verdict::Incomplete;
            break;
        }
        if total_frontier == 0 {
            final_verdict = if !all_broken.is_empty() {
                Verdict::Fail
            } else if first_race.is_some() {
                Verdict::NotRobust
            } else if ex.processes == 0 {
                Verdict::Vacuous
            } else if total_cut > 0 {
                Verdict::PassWithin
            } else {
                Verdict::Pass
            };
            break;
        }

        for rec in &all_broken {
            if let Some(idx) = ex.invariants.iter().position(|i| i.name == rec.id) {
                if ex.asked_invariants[idx] == Asked::All {
                    ex.asked_invariants[idx] = Asked::Panics;
                }
            }
            if let Some(idx) = ex.refinements.iter().position(|r| r.name() == rec.id) {
                if ex.asked_refinements[idx] == Asked::All {
                    ex.asked_refinements[idx] = Asked::Panics;
                }
            }
        }
        for (name, _) in &all_silent {
            if let Some(idx) = ex.invariants.iter().position(|i| &i.name == name) {
                ex.asked_invariants[idx] = Asked::Nothing;
            }
            if let Some(idx) = ex.refinements.iter().position(|r| r.name() == name) {
                ex.asked_refinements[idx] = Asked::Nothing;
            }
        }

        round_start = round_end;
        round_end = parents.len();
        global_states_so_far = total_states;
        round += 1;
    }

    let need_traces = !all_broken.is_empty() || first_race.is_some();
    if need_traces {
        let parents_path = dir.join(format!("parents_{k}.bin"));
        write_atomic(
            &parents_path,
            k,
            &encode_parents(model_fp, k, total, &parents),
        )?;
    }

    if k == 0 {
        let mut all_parents = Vec::new();
        if need_traces {
            for j in 0..total {
                if j == 0 {
                    all_parents.push(parents.clone());
                } else {
                    let bytes = wait_file(&dir, &dir.join(format!("parents_{j}.bin")))?;
                    all_parents.push(decode_parents(&bytes, model_fp, total)?);
                }
            }
            for j in 0..total {
                let _ = fs::remove_file(dir.join(format!("parents_{j}.bin")));
            }
        }

        for rec in &all_broken {
            let kind = tag_kind(rec.kind)?;
            let path = reconstruct_path(&all_parents, rec.origin_shard, rec.origin_id, rec.last_step)?;
            evidence();
            match kind {
                Kind::Invariant => {
                    if rec.at_init {
                        words::false_at_first(&rec.id);
                    } else {
                        words::invariant(&rec.id, total_states, total_transitions);
                    }
                    let inv_idx = ex.invariants.iter().position(|i| i.name == rec.id);
                    let shows = |_: &M::State, after: &M::State| match inv_idx {
                        Some(idx) => !matches!(ask("", "", || (ex.invariants[idx].holds)(after)), Ok(true)),
                        None => true,
                    };
                    if !path.is_empty() {
                        ex.print_path(&path, &shows)?;
                    }
                    if !rec.at_init {
                        words::invariant_end(&rec.id);
                    }
                }
                Kind::Refinement | Kind::Transition => {
                    let rk = rec.refinement_kind.as_deref().unwrap_or("REFINEMENT");
                    if rec.at_init {
                        words::unmapped_at_first(rk, &rec.id, &rec.reason);
                    } else {
                        let (who, from) = rec
                            .step_from
                            .clone()
                            .unwrap_or_else(|| ("unknown".into(), "unknown".into()));
                        words::step(rk, &rec.id, &rec.reason, &who, &from);
                        let ref_idx = ex.refinements.iter().position(|r| r.name() == rec.id);
                        let shows = |before: &M::State, after: &M::State| match ref_idx {
                            Some(idx) => !matches!(ask("", "", || ex.refinements[idx].check_step(before, after)), Ok(Ok(()))),
                            None => true,
                        };
                        ex.print_path(&path, &shows)?;
                        words::step_end(&rec.id);
                    }
                }
                Kind::Panic | Kind::Overflow => {
                    if let Some(p) = &rec.panic_info {
                        let overflow = kind == Kind::Overflow;
                        words::panic(overflow, &M::process_name(p.pid), &p.at, &p.message, &p.choices);
                        ex.print_path(&path, &|_, _| true)?;
                        words::panic_end(&M::process_name(p.pid), &p.at);
                    } else {
                        tell(format_args!("\n{}: {}", kind.slug().to_uppercase(), rec.reason));
                        if !path.is_empty() {
                            ex.print_path(&path, &|_, _| true)?;
                        }
                    }
                }
                Kind::Deadlock => {
                    words::deadlock(&rec.deadlock);
                    ex.print_path(&path, &|_, _| true)?;
                }
                Kind::Leak => {
                    if let Some(why) = &rec.leak {
                        words::leak(why);
                    }
                    ex.print_path(&path, &|_, _| true)?;
                }
                _ => {
                    tell(format_args!("\n{}: {}", rec.id, rec.reason));
                }
            }
            ex.found
                .get_mut()
                .broke(kind, &rec.id, rec.line, rec.reason.clone());
        }

        if let Some((msg, rshard, rid, pid)) = &first_race {
            if matches!(final_verdict, Verdict::NotRobust) {
                let path = reconstruct_path(&all_parents, *rshard, *rid, None)?;
                words::not_robust(msg, M::mir_decides());
                ex.print_path(&path, &|_, _| true)?;
                tell(format_args!(
                    "  then {} makes the racing access in its next step",
                    M::process_name(*pid)
                ));
            }
        }

        let finished = matches!(
            final_verdict,
            Verdict::Pass | Verdict::PassWithin | Verdict::Vacuous | Verdict::NotRobust
        ) || (matches!(final_verdict, Verdict::Fail)
            && !should_stop_for_failure(options, &all_broken));
        if matches!(final_verdict, Verdict::Incomplete) {
            words::bound(total_states, !all_broken.is_empty());
        } else if !matches!(final_verdict, Verdict::StepLimit) {
            words::covered(total_states, total_transitions, !all_broken.is_empty(), total_cut);
        }

        {
            let found = ex.found.get_mut();
            found.finished = finished && ex.processes > 0;
            found.cut = total_cut;
            found.race = first_race.as_ref().map(|(msg, _, _, _)| msg.clone());
            for tag in &all_crashed {
                found.crashed.insert(tag_kind(*tag)?.slug());
            }
            found.crashers.extend(&all_crashers);
            for (name, tag) in &all_silent {
                found.silent.push((name.clone(), tag_kind(*tag)?.slug()));
            }
            if total_cut == 0 && !M::weak_orderings() {
                let apart = |name: &&String| found.crashers.iter().all(|&pid| M::stands_apart(name, pid));
                found.apart = ex
                    .invariants
                    .iter()
                    .map(|i| &i.name)
                    .filter(apart)
                    .cloned()
                    .collect();
            }
        }

        ex.witnessed.restore(&merged_witnessed);
        ex.sharded_states = Some(total_states);
        write_atomic(&dir.join("final_done.bin"), k, b"ok\n")?;
    } else {
        let _ = wait_file(&dir, &dir.join("final_done.bin"))?;
        ex.sharded_states = Some(total_states);
    }

    guard.completed = true;
    // As Explorer::run answers a search whose steps do not replay: the model kept state the
    // checker cannot see, with the same reason.
    if ex.diverged.load(std::sync::atomic::Ordering::Relaxed) {
        let why = "the same steps from the same states do not always end the same, so it depends on something that is neither `shared` nor `aux` nor a local, such as a file, the environment, a clock or a global of a dependency".to_owned();
        *ex.found.get_mut() = crate::check::Found { hidden: Some(why), ..Default::default() };
        return Ok(crate::check::Verdict::Hidden);
    }
    Ok(final_verdict)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::history::History;
    use crate::check::options::ShardConfig;
    use crate::check::rows::Rows;
    use crate::check::{Invariant, LeadsTo, Refinement};
    use crate::oracle::Oracle;

    #[derive(Clone, Eq, PartialEq, Hash, Debug)]
    struct CounterState {
        a: u8,
        b: u8,
        turn: u8,
    }

    struct SafeCounter;
    struct BrokenCounter;

    fn counter_rows() -> Option<Rows<CounterState>> {
        fn enc(s: &CounterState, out: &mut Vec<u64>) {
            out.push(u64::from(s.a));
            out.push(u64::from(s.b));
            out.push(u64::from(s.turn));
        }
        fn dec(words: &[u64]) -> Option<CounterState> {
            let [a, b, turn] = words else { return None };
            Some(CounterState {
                a: *a as u8,
                b: *b as u8,
                turn: *turn as u8,
            })
        }
        Some(Rows::through(enc, dec))
    }

    fn step_counter(s: &mut CounterState, pid: usize, oracle: &mut Oracle, limit: u8) -> Status {
        if pid == 0 {
            if s.a >= limit {
                return Status::Done;
            }
            let inc = if oracle.choose(2) == 0 { 1 } else { 2 };
            s.a = (s.a + inc).min(limit);
            s.turn = 1;
            Status::Ran
        } else {
            if s.b >= limit {
                return Status::Done;
            }
            s.b += 1;
            s.turn = 0;
            Status::Ran
        }
    }

    impl Model for SafeCounter {
        type State = CounterState;
        fn init() -> Self::State {
            CounterState { a: 0, b: 0, turn: 0 }
        }
        fn processes(_: &Self::State) -> usize { 2 }
        fn process_name(pid: usize) -> String { format!("p[{pid}]") }
        fn is_daemon(_: usize) -> bool { false }
        fn is_fair(_: usize) -> bool { true }
        fn is_strong(_: usize) -> bool { false }
        fn is_done(s: &Self::State, pid: usize) -> bool {
            if pid == 0 { s.a >= 5 } else { s.b >= 5 }
        }
        fn location(s: &Self::State, pid: usize) -> String {
            format!("step {}", if pid == 0 { s.a } else { s.b })
        }
        fn describe(s: &Self::State) -> Vec<(String, String)> {
            vec![("a".into(), s.a.to_string()), ("b".into(), s.b.to_string())]
        }
        fn rows() -> Option<Rows<Self::State>> { counter_rows() }
        fn step(s: &mut Self::State, pid: usize, oracle: &mut Oracle) -> Status {
            step_counter(s, pid, oracle, 5)
        }
        fn invariants() -> Vec<Invariant<Self::State>> {
            vec![Invariant {
                name: "in_range".into(),
                holds: Box::new(|s| s.a <= 5 && s.b <= 5),
            }]
        }
        fn antecedents() -> Vec<Invariant<Self::State>> {
            vec![Invariant {
                name: "in_range\u{1f}both_reached_5".into(),
                holds: Box::new(|s| s.a == 5 && s.b == 5),
            }]
        }
        fn properties() -> Vec<LeadsTo<Self::State>> { Vec::new() }
        fn refinements() -> Vec<Box<dyn Refinement<Self::State>>> { Vec::new() }
    }

    impl Model for BrokenCounter {
        type State = CounterState;
        fn init() -> Self::State {
            CounterState { a: 0, b: 0, turn: 0 }
        }
        fn processes(_: &Self::State) -> usize { 2 }
        fn process_name(pid: usize) -> String { format!("p[{pid}]") }
        fn is_daemon(_: usize) -> bool { false }
        fn is_fair(_: usize) -> bool { true }
        fn is_strong(_: usize) -> bool { false }
        fn is_done(s: &Self::State, pid: usize) -> bool {
            if pid == 0 { s.a >= 5 } else { s.b >= 5 }
        }
        fn location(s: &Self::State, pid: usize) -> String {
            format!("step {}", if pid == 0 { s.a } else { s.b })
        }
        fn describe(s: &Self::State) -> Vec<(String, String)> {
            vec![("a".into(), s.a.to_string()), ("b".into(), s.b.to_string())]
        }
        fn rows() -> Option<Rows<Self::State>> { counter_rows() }
        fn step(s: &mut Self::State, pid: usize, oracle: &mut Oracle) -> Status {
            step_counter(s, pid, oracle, 5)
        }
        fn invariants() -> Vec<Invariant<Self::State>> {
            vec![Invariant {
                name: "sum_small".into(),
                holds: Box::new(|s| s.a + s.b < 6),
            }]
        }
        fn properties() -> Vec<LeadsTo<Self::State>> { Vec::new() }
        fn refinements() -> Vec<Box<dyn Refinement<Self::State>>> { Vec::new() }
    }

    fn temp_shard_dir(tag: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "danger-shard-{tag}-{}-{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn sharded_bfs_matches_unsharded_counts_and_covers_across_3_shards() {
        let opts = Options {
            por: false,
            ..Options::default()
        };
        let mut ref_ex = Explorer::<SafeCounter>::new("safe", &opts, History::new().unwrap());
        let ref_verdict = ref_ex.run(&opts).unwrap();
        assert!(matches!(ref_verdict, Verdict::Pass));
        let ref_states = ref_ex.history.len();
        let ref_witnessed = ref_ex.witnessed.snapshot();

        let dir = temp_shard_dir("pass");
        let handles: Vec<_> = (0..3)
            .map(|k| {
                let d = dir.clone();
                thread::spawn(move || {
                    let s_opts = Options {
                        por: false,
                        shard: Some(ShardConfig {
                            index: k,
                            total: 3,
                            dir: d,
                        }),
                        ..Options::default()
                    };
                    let mut ex = Explorer::<SafeCounter>::new("safe", &s_opts, History::new().unwrap());
                    let v = run(&mut ex, &s_opts).unwrap();
                    (v, ex.total_states(), ex.witnessed.snapshot())
                })
            })
            .collect();
        let results: Vec<_> = handles.into_iter().map(|h| h.join().unwrap()).collect();
        for (idx, (v, states, _)) in results.iter().enumerate() {
            assert!(matches!(v, Verdict::Pass), "shard {idx}: {v:?}");
            assert_eq!(*states, ref_states, "shard {idx} state count");
        }
        assert_eq!(results[0].2, ref_witnessed);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn sharded_bfs_reconstructs_cross_shard_counterexample_trace() {
        let dir = temp_shard_dir("fail");
        let handles: Vec<_> = (0..3)
            .map(|k| {
                let d = dir.clone();
                thread::spawn(move || {
                    let s_opts = Options {
                        por: false,
                        shard: Some(ShardConfig {
                            index: k,
                            total: 3,
                            dir: d,
                        }),
                        ..Options::default()
                    };
                    let mut ex = Explorer::<BrokenCounter>::new("broken", &s_opts, History::new().unwrap());
                    let v = run(&mut ex, &s_opts).unwrap();
                    let found = ex.found.take();
                    (v, found.broken)
                })
            })
            .collect();
        let results: Vec<_> = handles.into_iter().map(|h| h.join().unwrap()).collect();
        for (v, _) in &results {
            assert!(matches!(v, Verdict::Fail), "got {v:?}");
        }
        assert_eq!(results[0].1.len(), 1);
        assert_eq!(results[0].1[0].id, "sum_small");
        let trace = match &results[0].1[0].status {
            crate::claims::Status::Broken { trace } => trace.clone().unwrap_or_default(),
            _ => panic!("expected broken status"),
        };
        assert!(trace.contains("INVARIANT VIOLATED: `sum_small`"), "{trace}");
        assert!(trace.contains("    1. p["), "{trace}");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn sharded_bfs_enforces_max_states_and_rejects_mismatched_model_fingerprint() {
        let dir = temp_shard_dir("limit");
        let handles: Vec<_> = (0..2)
            .map(|k| {
                let d = dir.clone();
                thread::spawn(move || {
                    let s_opts = Options {
                        por: false,
                        max_states: 5,
                        shard: Some(ShardConfig {
                            index: k,
                            total: 2,
                            dir: d,
                        }),
                        ..Options::default()
                    };
                    let mut ex = Explorer::<SafeCounter>::new("safe", &s_opts, History::new().unwrap());
                    run(&mut ex, &s_opts).unwrap()
                })
            })
            .collect();
        for h in handles {
            assert!(matches!(h.join().unwrap(), Verdict::Incomplete));
        }
        let _ = fs::remove_dir_all(&dir);

        let dir_bad = temp_shard_dir("mismatch");
        let h0 = {
            let d = dir_bad.clone();
            thread::spawn(move || {
                let s_opts = Options {
                    por: false,
                    shard: Some(ShardConfig {
                        index: 0,
                        total: 2,
                        dir: d,
                    }),
                    ..Options::default()
                };
                let mut ex = Explorer::<SafeCounter>::new("safe", &s_opts, History::new().unwrap());
                run(&mut ex, &s_opts)
            })
        };
        let h1 = {
            let d = dir_bad.clone();
            thread::spawn(move || {
                let s_opts = Options {
                    por: false,
                    shard: Some(ShardConfig {
                        index: 1,
                        total: 2,
                        dir: d,
                    }),
                    ..Options::default()
                };
                let mut ex = Explorer::<BrokenCounter>::new("broken", &s_opts, History::new().unwrap());
                run(&mut ex, &s_opts)
            })
        };
        assert!(h0.join().unwrap().is_err());
        assert!(h1.join().unwrap().is_err());
        let _ = fs::remove_dir_all(&dir_bad);
    }
}
