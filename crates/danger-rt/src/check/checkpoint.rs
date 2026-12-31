//! Self-verifying binary checkpoints for resumable model checking.

use std::fs::{self, File};
use std::hash::Hasher;
use std::io::{self, BufReader, BufWriter, Read, Write};
use std::path::Path;

use super::graph::{Flags, GoalCuts, Graph};
use super::options::{self, StateHash};
use super::tree;
use super::{Asked, Claim, Explorer, Kind, Model, Answer, Widths, ROOT};

const MAGIC: &[u8; 8] = b"DGCKPT01";
const VERSION: u32 = 1;
const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0100_0000_01b3;

struct HashWriter<W> {
    inner: W,
    hash: u64,
}

impl<W: Write> HashWriter<W> {
    fn new(inner: W) -> Self {
        Self { inner, hash: FNV_OFFSET }
    }

    fn feed(&mut self, buf: &[u8]) {
        for &b in buf {
            self.hash ^= u64::from(b);
            self.hash = self.hash.wrapping_mul(FNV_PRIME);
        }
    }
}

impl<W: Write> Write for HashWriter<W> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        let n = self.inner.write(buf)?;
        self.feed(&buf[..n]);
        Ok(n)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.inner.flush()
    }
}

struct HashReader<R> {
    inner: R,
    hash: u64,
}

impl<R: Read> HashReader<R> {
    fn new(inner: R) -> Self {
        Self { inner, hash: FNV_OFFSET }
    }

    fn feed(&mut self, buf: &[u8]) {
        for &b in buf {
            self.hash ^= u64::from(b);
            self.hash = self.hash.wrapping_mul(FNV_PRIME);
        }
    }
}

impl<R: Read> Read for HashReader<R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let n = self.inner.read(buf)?;
        self.feed(&buf[..n]);
        Ok(n)
    }
}

fn write_u8(w: &mut impl Write, v: u8) -> io::Result<()> {
    w.write_all(&[v])
}

fn write_u32(w: &mut impl Write, v: u32) -> io::Result<()> {
    w.write_all(&v.to_le_bytes())
}

fn write_u64(w: &mut impl Write, v: u64) -> io::Result<()> {
    w.write_all(&v.to_le_bytes())
}

fn write_str(w: &mut impl Write, s: &str) -> io::Result<()> {
    write_u64(w, s.len() as u64)?;
    w.write_all(s.as_bytes())
}

fn write_opt_u32(w: &mut impl Write, v: Option<u32>) -> io::Result<()> {
    match v {
        None => write_u8(w, 0),
        Some(n) => {
            write_u8(w, 1)?;
            write_u32(w, n)
        }
    }
}

fn write_opt_str(w: &mut impl Write, v: Option<&str>) -> io::Result<()> {
    match v {
        None => write_u8(w, 0),
        Some(s) => {
            write_u8(w, 1)?;
            write_str(w, s)
        }
    }
}

fn read_u8(r: &mut impl Read) -> io::Result<u8> {
    let mut b = [0u8; 1];
    r.read_exact(&mut b)?;
    Ok(b[0])
}

fn read_u32(r: &mut impl Read) -> io::Result<u32> {
    let mut b = [0u8; 4];
    r.read_exact(&mut b)?;
    Ok(u32::from_le_bytes(b))
}

fn read_u64(r: &mut impl Read) -> io::Result<u64> {
    let mut b = [0u8; 8];
    r.read_exact(&mut b)?;
    Ok(u64::from_le_bytes(b))
}

fn read_bool(r: &mut impl Read) -> io::Result<bool> {
    match read_u8(r)? {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err(invalid("invalid boolean byte")),
    }
}

fn read_str(r: &mut impl Read) -> io::Result<String> {
    let len = read_u64(r)? as usize;
    let mut buf = Vec::new();
    buf.try_reserve_exact(len).map_err(io::Error::other)?;
    buf.resize(len, 0);
    r.read_exact(&mut buf)?;
    String::from_utf8(buf).map_err(|_| invalid("invalid UTF-8 string"))
}

fn read_opt_u32(r: &mut impl Read) -> io::Result<Option<u32>> {
    match read_u8(r)? {
        0 => Ok(None),
        1 => Ok(Some(read_u32(r)?)),
        _ => Err(invalid("invalid optional u32 tag")),
    }
}

fn read_opt_str(r: &mut impl Read) -> io::Result<Option<String>> {
    match read_u8(r)? {
        0 => Ok(None),
        1 => Ok(Some(read_str(r)?)),
        _ => Err(invalid("invalid optional string tag")),
    }
}

fn invalid(msg: &str) -> io::Error {
    io::Error::other(format!("checkpoint does not match this model or its checking options: {msg}"))
}

fn kind_to_tag(kind: Kind) -> u8 {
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

fn tag_to_kind(tag: u8) -> io::Result<Kind> {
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
        _ => Err(invalid("invalid claim kind tag")),
    }
}

fn asked_to_tag(asked: Asked) -> u8 {
    match asked {
        Asked::All => 0,
        Asked::Panics => 1,
        Asked::Nothing => 2,
    }
}

fn tag_to_asked(tag: u8) -> io::Result<Asked> {
    match tag {
        0 => Ok(Asked::All),
        1 => Ok(Asked::Panics),
        2 => Ok(Asked::Nothing),
        _ => Err(invalid("invalid asked tag")),
    }
}

fn slug_to_tag(slug: &str) -> io::Result<u8> {
    match slug {
        "invariant" => Ok(0),
        "transition" => Ok(1),
        "leads_to" => Ok(2),
        "refinement" => Ok(3),
        "contract" => Ok(4),
        "panic" => Ok(5),
        "overflow" => Ok(6),
        "deadlock" => Ok(7),
        "leak" => Ok(8),
        _ => Err(invalid("unknown crashed claim slug")),
    }
}

fn hash_str(h: &mut StateHash, s: &str) {
    h.write_u64(s.len() as u64);
    h.write(s.as_bytes());
}

pub(super) fn model_fingerprint<M: Model>(ex: &Explorer<M>) -> u64 {
    let mut h = StateHash::default();
    hash_str(&mut h, &ex.name);
    h.write_u64(ex.processes as u64);
    h.write_u64(ex.symmetry.groups.len() as u64);
    for g in &ex.symmetry.groups {
        h.write_u64(g.start as u64);
        h.write_u64(g.end as u64);
    }
    h.write_u64(u64::from(ex.por.is_some()));
    h.write_u64(u64::from(ex.liveness.is_some()));
    h.write_u64(u64::from(options::fine()));
    h.write_u64(u64::from(ex.rows.is_some()));
    for (label, names) in [
        ("inv", ex.invariants.iter().map(|i| i.name.as_str()).collect::<Vec<_>>()),
        ("ant", ex.antecedents.iter().map(|i| i.name.as_str()).collect()),
        ("tant", ex.transition_antecedents.iter().map(|t| t.name.as_str()).collect()),
        ("prop", ex.properties.iter().map(|p| p.name.as_str()).collect()),
        ("pers", ex.persistence.iter().map(|p| p.name.as_str()).collect()),
        ("ref", ex.refinements.iter().map(|r| r.name()).collect()),
        ("con", ex.constraints.iter().map(|c| c.name.as_str()).collect()),
    ] {
        hash_str(&mut h, label);
        h.write_u64(names.len() as u64);
        for name in names {
            hash_str(&mut h, name);
        }
    }
    let init = ex.canonical(M::init()).0;
    let (init_fp, init_fp2) = ex.fingerprints(&init);
    h.write_u64(init_fp);
    h.write_u64(init_fp2);
    h.finish()
}

fn write_bool_slice(w: &mut impl Write, values: &[bool]) -> io::Result<()> {
    write_u64(w, values.len() as u64)?;
    let mut byte = 0u8;
    for (i, &bit) in values.iter().enumerate() {
        if bit {
            byte |= 1 << (i % 8);
        }
        if i % 8 == 7 || i + 1 == values.len() {
            write_u8(w, byte)?;
            byte = 0;
        }
    }
    Ok(())
}

fn read_bool_slice(r: &mut impl Read) -> io::Result<Vec<bool>> {
    let len = read_u64(r)? as usize;
    let bytes_len = len.div_ceil(8);
    let mut buf = Vec::new();
    buf.try_reserve_exact(bytes_len).map_err(io::Error::other)?;
    buf.resize(bytes_len, 0);
    r.read_exact(&mut buf)?;
    let mut out = Vec::new();
    out.try_reserve_exact(len).map_err(io::Error::other)?;
    for i in 0..len {
        out.push((buf[i / 8] & (1 << (i % 8))) != 0);
    }
    Ok(out)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn save<M: Model>(
    ex: &mut Explorer<M>,
    path: &Path,
    state_count: usize,
    cursor: usize,
    transitions: u64,
    cut: usize,
) -> io::Result<()> {
    let tmp = path.with_file_name(format!(
        "{}.tmp.{}",
        path.file_name().and_then(|s| s.to_str()).unwrap_or("checkpoint"),
        std::process::id()
    ));
    let res = (|| -> io::Result<()> {
        let file = File::create(&tmp)?;
        let mut w = HashWriter::new(BufWriter::with_capacity(64 * 1024, file));
        w.write_all(MAGIC)?;
        write_u32(&mut w, VERSION)?;
        write_u64(&mut w, model_fingerprint(ex))?;

        let has_hashes = !ex.history.is_lean();
        let row_count = ex
            .rows
            .as_ref()
            .map_or(0, |kept| kept.tree.read().root_count().min(state_count));
        let has_rows = u8::from(row_count > 0 && ex.rows.is_some());

        write_u64(&mut w, state_count as u64)?;
        write_u64(&mut w, cursor as u64)?;
        write_u64(&mut w, transitions)?;
        write_u64(&mut w, cut as u64)?;
        write_u64(&mut w, ex.widths.level_end as u64)?;
        write_u64(&mut w, ex.widths.widest as u64)?;
        write_u64(&mut w, ex.widths.widened_at as u64)?;
        write_u8(&mut w, u8::from(has_hashes))?;
        write_u64(&mut w, row_count as u64)?;
        write_u8(&mut w, has_rows)?;

        let witnessed = ex.witnessed.snapshot();
        write_bool_slice(&mut w, &witnessed)?;

        write_u64(&mut w, ex.asked_invariants.len() as u64)?;
        for &a in &ex.asked_invariants {
            write_u8(&mut w, asked_to_tag(a))?;
        }
        write_u64(&mut w, ex.asked_refinements.len() as u64)?;
        for &a in &ex.asked_refinements {
            write_u8(&mut w, asked_to_tag(a))?;
        }

        let mut outside: Vec<u64> = ex.outside.iter().map(|&id| id as u64).collect();
        outside.sort_unstable();
        write_u64(&mut w, outside.len() as u64)?;
        for id in outside {
            write_u64(&mut w, id)?;
        }

        match &ex.race {
            None => write_u8(&mut w, 0)?,
            Some((msg, at, pid)) => {
                write_u8(&mut w, 1)?;
                write_str(&mut w, msg)?;
                write_u64(&mut w, *at as u64)?;
                write_u64(&mut w, *pid as u64)?;
            }
        }

        {
            let found = ex.found.borrow();
            write_u64(&mut w, found.broken.len() as u64)?;
            for claim in &found.broken {
                write_u8(&mut w, kind_to_tag(claim.kind))?;
                write_str(&mut w, &claim.id)?;
                write_opt_u32(&mut w, claim.line)?;
                let trace = match &claim.status {
                    Answer::Broken { trace } => trace.as_deref(),
                    _ => None,
                };
                write_opt_str(&mut w, trace)?;
                write_str(&mut w, &claim.reason)?;
                write_str(&mut w, &claim.next)?;
            }
            write_u64(&mut w, found.crashed.len() as u64)?;
            for slug in &found.crashed {
                write_u8(&mut w, slug_to_tag(slug)?)?;
            }
            write_u64(&mut w, found.crashers.len() as u64)?;
            for &pid in &found.crashers {
                write_u64(&mut w, pid as u64)?;
            }
            write_u64(&mut w, found.silent.len() as u64)?;
            for (name, slug) in &found.silent {
                write_str(&mut w, name)?;
                write_u8(&mut w, slug_to_tag(slug)?)?;
            }
        }

        for id in 0..state_count {
            let rec = ex.history.record(id)?;
            let parent = if rec.parent == ROOT { u64::MAX } else { rec.parent as u64 };
            write_u64(&mut w, parent)?;
            write_u64(&mut w, rec.choice as u64)?;
            write_u8(&mut w, rec.pid)?;
            if has_hashes {
                write_u64(&mut w, rec.hash)?;
                write_u64(&mut w, rec.hash2)?;
            }
        }

        if has_rows != 0 {
            let kept = ex.rows.as_ref().expect("has_rows");
            let tree = kept.tree.read();
            for id in 0..row_count {
                let read = tree
                    .read_state(id as u32)
                    .ok_or_else(|| io::Error::other("missing state row while writing checkpoint"))?;
                let words = read.words();
                write_u64(&mut w, words.len() as u64)?;
                for &word in words {
                    write_u64(&mut w, word)?;
                }
            }
        }

        if let Some(live) = &mut ex.liveness {
            for flags in live
                .p
                .iter_mut()
                .chain(live.q.iter_mut())
                .chain(live.persistent.iter_mut())
            {
                flags.truncate(state_count);
                flags.write_checkpoint(&mut w)?;
            }
            write_bool_slice(&mut w, &live.goals_at_rest)?;
            write_bool_slice(&mut w, &live.persistent_at_rest)?;
            write_bool_slice(&mut w, &live.kept)?;
            live.cuts.write_checkpoint(&mut w)?;
            live.edges.write_checkpoint(&mut w)?;
        }

        let checksum = w.hash;
        w.inner.write_all(&checksum.to_le_bytes())?;
        w.inner.flush()?;
        w.inner.get_ref().sync_all()?;
        Ok(())
    })();
    if let Err(err) = res {
        let _ = fs::remove_file(&tmp);
        return Err(err);
    }
    if let Err(err) = fs::rename(&tmp, path) {
        let _ = fs::remove_file(&tmp);
        return Err(err);
    }
    Ok(())
}

pub(super) fn load<M: Model>(ex: &mut Explorer<M>, path: &Path) -> io::Result<(usize, u64, usize)> {
    let file = File::open(path)?;
    let mut r = HashReader::new(BufReader::with_capacity(64 * 1024, file));
    let mut magic = [0u8; 8];
    r.read_exact(&mut magic).map_err(|_| invalid("truncated header"))?;
    if &magic != MAGIC {
        return Err(invalid("bad magic header"));
    }
    let version = read_u32(&mut r)?;
    if version != VERSION {
        return Err(invalid("unsupported checkpoint version"));
    }
    let saved_fp = read_u64(&mut r)?;
    let expected_fp = model_fingerprint(ex);
    if saved_fp != expected_fp {
        return Err(invalid("model or checking options differ from checkpoint"));
    }

    let state_count = read_u64(&mut r)? as usize;
    let cursor = read_u64(&mut r)? as usize;
    let transitions = read_u64(&mut r)?;
    let cut = read_u64(&mut r)? as usize;
    let level_end = read_u64(&mut r)? as usize;
    let widest = read_u64(&mut r)? as usize;
    let widened_at = read_u64(&mut r)? as usize;
    let has_hashes = read_bool(&mut r)?;
    let row_count = read_u64(&mut r)? as usize;
    let has_rows = read_bool(&mut r)?;
    if cursor > state_count || row_count > state_count || (state_count == 0) {
        return Err(invalid("invalid state or row counts"));
    }

    let witnessed = read_bool_slice(&mut r)?;
    if witnessed.len() != ex.witnessed.len() {
        return Err(invalid("antecedent count mismatch"));
    }
    ex.witnessed.restore(&witnessed);

    let inv_len = read_u64(&mut r)? as usize;
    if inv_len != ex.invariants.len() {
        return Err(invalid("invariant count mismatch"));
    }
    ex.asked_invariants = Vec::with_capacity(inv_len);
    for _ in 0..inv_len {
        ex.asked_invariants.push(tag_to_asked(read_u8(&mut r)?)?);
    }
    let ref_len = read_u64(&mut r)? as usize;
    if ref_len != ex.refinements.len() {
        return Err(invalid("refinement count mismatch"));
    }
    ex.asked_refinements = Vec::with_capacity(ref_len);
    for _ in 0..ref_len {
        ex.asked_refinements.push(tag_to_asked(read_u8(&mut r)?)?);
    }

    let outside_len = read_u64(&mut r)? as usize;
    ex.outside.clear();
    for _ in 0..outside_len {
        let id = read_u64(&mut r)? as usize;
        if id >= state_count {
            return Err(invalid("invalid outside state ID"));
        }
        ex.outside.insert(id);
    }

    ex.race = match read_u8(&mut r)? {
        0 => None,
        1 => {
            let msg = read_str(&mut r)?;
            let at = read_u64(&mut r)? as usize;
            let pid = read_u64(&mut r)? as usize;
            Some((msg, at, pid))
        }
        _ => return Err(invalid("invalid race tag")),
    };

    {
        let mut found = ex.found.borrow_mut();
        found.broken.clear();
        found.crashed.clear();
        found.crashers.clear();
        found.silent.clear();
        let broken_len = read_u64(&mut r)? as usize;
        for _ in 0..broken_len {
            let kind = tag_to_kind(read_u8(&mut r)?)?;
            let id = read_str(&mut r)?;
            let line = read_opt_u32(&mut r)?;
            let trace = read_opt_str(&mut r)?;
            let reason = read_str(&mut r)?;
            let next = read_str(&mut r)?;
            found.broken.push(Claim {
                kind,
                id,
                line,
                status: Answer::Broken { trace },
                reason,
                cause: None,
                next,
                accepted: None,
            });
        }
        let crashed_len = read_u64(&mut r)? as usize;
        for _ in 0..crashed_len {
            found.crashed.insert(tag_to_kind(read_u8(&mut r)?)?.slug());
        }
        let crashers_len = read_u64(&mut r)? as usize;
        for _ in 0..crashers_len {
            found.crashers.insert(read_u64(&mut r)? as usize);
        }
        let silent_len = read_u64(&mut r)? as usize;
        for _ in 0..silent_len {
            let name = read_str(&mut r)?;
            let kind = tag_to_kind(read_u8(&mut r)?)?.slug();
            found.silent.push((name, kind));
        }
    }

    let lean_load = ex.rows.is_some() && has_rows && row_count == state_count;
    if lean_load {
        ex.history.lean();
        let mut room = tree::Room::default();
        let mut words = Vec::new();
        for id in 0..state_count {
            let raw_parent = read_u64(&mut r)?;
            let parent = if raw_parent == u64::MAX { ROOT } else { raw_parent as usize };
            let choice = read_u64(&mut r)? as usize;
            let pid = read_u8(&mut r)? as usize;
            if has_hashes {
                let _ = read_u64(&mut r)?;
                let _ = read_u64(&mut r)?;
            }
            if (id == 0 && parent != ROOT) || (id > 0 && parent >= id) || pid >= 64 {
                return Err(invalid("invalid discovery record"));
            }
            ex.history.push(0, 0, parent, pid, choice)?;
        }
        for id in 0..row_count {
            let len = read_u64(&mut r)? as usize;
            words.clear();
            words.try_reserve_exact(len).map_err(io::Error::other)?;
            for _ in 0..len {
                words.push(read_u64(&mut r)?);
            }
            let added = ex
                .rows
                .as_ref()
                .expect("lean_load")
                .tree
                .reading(&mut room)
                .add(&words, None);
            let admitted = match added {
                Some(added) => {
                    let kept = ex.rows.as_ref().expect("lean_load");
                    u32::try_from(id).ok().is_some_and(|id| kept.tree.admit_root(id, added.root))
                }
                None => false,
            };
            if !admitted {
                if let Some(err) = ex.rows.as_ref().and_then(|kept| kept.tree.read().spill_error()) {
                    return Err(io::Error::other(err));
                }
                let mut remaining = Vec::with_capacity(row_count - id - 1);
                for _ in id + 1..row_count {
                    let len = read_u64(&mut r)? as usize;
                    let mut w = Vec::new();
                    w.try_reserve_exact(len).map_err(io::Error::other)?;
                    for _ in 0..len {
                        w.push(read_u64(&mut r)?);
                    }
                    remaining.push(w);
                }
                let kept = ex.rows.as_ref().expect("lean_load");
                let cur_prints = tree::prints(&words);
                ex.history.fatten(|k| {
                    if k < id {
                        kept.tree.read().read_state(k as u32).expect("loaded").prints()
                    } else if k == id {
                        cur_prints
                    } else {
                        tree::prints(&remaining[k - id - 1])
                    }
                })?;
                break;
            }
        }
    } else {
        for id in 0..state_count {
            let raw_parent = read_u64(&mut r)?;
            let parent = if raw_parent == u64::MAX { ROOT } else { raw_parent as usize };
            let choice = read_u64(&mut r)? as usize;
            let pid = read_u8(&mut r)? as usize;
            let (hash, hash2) = if has_hashes {
                (read_u64(&mut r)?, read_u64(&mut r)?)
            } else {
                (0, 0)
            };
            if (id == 0 && parent != ROOT) || (id > 0 && parent >= id) || pid >= 64 {
                return Err(invalid("invalid discovery record"));
            }
            if has_hashes {
                ex.history.push(hash, hash2, parent, pid, choice)?;
            } else {
                let state = ex.replay(&ex.history.moves(parent)?.into_iter().chain(std::iter::once((pid, choice))).collect::<Vec<_>>(), &mut |_, _| {});
                let (fp, fp2) = ex.fingerprints(&state);
                ex.history.push(fp, fp2, parent, pid, choice)?;
            }
        }
        if has_rows {
            let mut room = tree::Room::default();
            let mut words = Vec::new();
            let mut tree_ok = ex.rows.is_some();
            for id in 0..row_count {
                let len = read_u64(&mut r)? as usize;
                words.clear();
                words.try_reserve_exact(len).map_err(io::Error::other)?;
                for _ in 0..len {
                    words.push(read_u64(&mut r)?);
                }
                if tree_ok {
                    let added = ex
                        .rows
                        .as_ref()
                        .expect("tree_ok")
                        .tree
                        .reading(&mut room)
                        .add(&words, None);
                    tree_ok = match added {
                        Some(added) => {
                            let kept = ex.rows.as_ref().expect("tree_ok");
                            u32::try_from(id).ok().is_some_and(|id| kept.tree.admit_root(id, added.root))
                        }
                        None => false,
                    };
                }
            }
        }
    }

    if let Some(live) = &mut ex.liveness {
        let props = ex.properties.len();
        let pers = ex.persistence.len();
        live.p.clear();
        for _ in 0..props {
            live.p.push(Flags::read_checkpoint(&mut r)?);
        }
        live.q.clear();
        for _ in 0..props {
            live.q.push(Flags::read_checkpoint(&mut r)?);
        }
        live.persistent.clear();
        for _ in 0..pers {
            live.persistent.push(Flags::read_checkpoint(&mut r)?);
        }
        live.goals_at_rest = read_bool_slice(&mut r)?;
        live.persistent_at_rest = read_bool_slice(&mut r)?;
        live.kept = read_bool_slice(&mut r)?;
        if live.goals_at_rest.len() != props
            || live.persistent_at_rest.len() != pers
            || live.kept.len() != props
        {
            return Err(invalid("liveness metadata count mismatch"));
        }
        live.cuts = GoalCuts::read_checkpoint(&mut r, props)?;
        live.edges = Graph::read_checkpoint(&mut r, state_count, &mut ex.history)?;
    }

    let computed = r.hash;
    let mut trailer = [0u8; 8];
    r.inner.read_exact(&mut trailer).map_err(|_| invalid("truncated checksum trailer"))?;
    if u64::from_le_bytes(trailer) != computed {
        return Err(invalid("checksum mismatch"));
    }
    let mut extra = [0u8; 1];
    if r.inner.read(&mut extra)? != 0 {
        return Err(invalid("unexpected trailing bytes"));
    }

    ex.widths = Widths { level_end, widest, widened_at };
    Ok((cursor, transitions, cut))
}
