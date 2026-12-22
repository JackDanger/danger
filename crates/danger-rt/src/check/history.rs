//! A breadth-first discovery log. State numbers double as queue positions.
//! The hash table stores the head of each bucket. Each record links only
//! to older records, so spilled blocks never need to be rewritten.
//! Matching a hash *always* requires an equality check by the caller.

use super::ROOT;
use std::fs::{File, OpenOptions};
use std::io::{self, BufWriter, Seek, SeekFrom, Write};
use std::mem::size_of;
use std::path::{Path, PathBuf};

const MIB: usize = 1 << 20;
const RECORD_BYTES: usize = 33;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Record {
    pub hash: u64,
    link: usize,
    pub parent: usize,
    pub choice: usize,
    pub pid: u8,
}

impl Record {
    fn encode(self) -> [u8; RECORD_BYTES] {
        let mut bytes = [0u8; RECORD_BYTES];
        for (slot, word) in bytes.as_chunks_mut::<8>().0.iter_mut().zip([
            self.hash, self.link as u64, self.parent as u64, self.choice as u64,
        ]) {
            slot.copy_from_slice(&word.to_le_bytes());
        }
        bytes[32] = self.pid;
        bytes
    }

    fn decode(bytes: &[u8; RECORD_BYTES]) -> Self {
        let word = |at| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
        Self {
            hash: word(0), link: word(8) as usize, parent: word(16) as usize,
            choice: word(24) as usize, pid: bytes[32],
        }
    }
}

// The three bits for every fingerprint in this bucket stay set until
// rehashing. A missing bit rules out the entire chain without touching
// a single cold page. A positive test is only a hint to follow the links.
#[derive(Clone, Copy)]
struct Bucket {
    head: usize,
    bits: u64,
}

impl Bucket {
    const EMPTY: Self = Self { head: ROOT, bits: 0 };

    #[inline]
    fn mask(hash: u64) -> u64 {
        (1 << (hash >> 58)) | (1 << ((hash >> 52) & 63)) | (1 << ((hash >> 46) & 63))
    }

    #[inline]
    fn prepend(&mut self, hash: u64, id: usize) -> usize {
        self.bits |= Self::mask(hash);
        std::mem::replace(&mut self.head, id)
    }
}

pub(super) struct History {
    heads: Vec<Bucket>,
    // [0, spilled) on disk, then two adjacent blocks. Only the last
    // block is growing. Read paths into the previous block stay hot.
    spilled: usize,
    previous: Vec<Record>,
    current: Vec<Record>,
    block: usize,
    buckets: usize,
    snapshot_bytes: usize,
    disk: Option<File>,
    directory: PathBuf,
    limit: u64,
    reserve: u64,
}

fn mib(name: &str, default: u64) -> io::Result<u64> {
    match std::env::var_os(name) {
        None => Ok(default),
        Some(s) => s.to_str().and_then(|s| s.parse::<u64>().ok())
            .and_then(|n| n.checked_mul(MIB as u64))
            .ok_or_else(|| io::Error::other(format!("{name} needs a whole number of MiB"))),
    }
}

impl History {
    pub fn new() -> io::Result<Self> {
        let bytes = mib("DANGER_STATE_MEMORY_MB", 256 * MIB as u64)?;
        let bytes = usize::try_from(bytes).ok().filter(|n| *n >= MIB)
            .ok_or_else(|| io::Error::other("DANGER_STATE_MEMORY_MB must fit in memory and be at least 1"))?;
        // Half the budget goes to buckets. Small budgets need a larger
        // share of snapshots to keep an entire breadth-first layer hot.
        // Once the cache has 32 MiB, prefer longer in-memory log blocks.
        let buckets = 1usize << (bytes / 32).ilog2();
        let cache = (bytes / 3).min(32 * MIB);
        let room = bytes - cache - buckets * size_of::<Bucket>();
        let block = (1usize << (room / (2 * size_of::<Record>())).ilog2()).min(buckets / 2);
        let directory = std::env::var_os("DANGER_STATE_DIR").map(PathBuf::from)
            .unwrap_or_else(std::env::temp_dir);
        let limit = mib("DANGER_STATE_DISK_MB", u64::MAX)?;
        let mut history = Self::with_settings(block, directory, limit);
        history.buckets = buckets;
        history.snapshot_bytes = (bytes - buckets * size_of::<Bucket>() - block * (2 * size_of::<Record>())).min(32 * MIB);
        Ok(history)
    }

    pub(super) fn with_settings(block: usize, directory: PathBuf, limit: u64) -> Self {
        Self {
            heads: vec![Bucket::EMPTY; block.min(1024)],
            previous: Vec::new(), current: Vec::new(), spilled: 0, block, buckets: block * 8, snapshot_bytes: block * 32,
            disk: None, directory, limit, reserve: 4096 * MIB as u64,
        }
    }

    pub fn snapshot_bytes(&self) -> usize {
        self.snapshot_bytes
    }

    pub fn len(&self) -> usize {
        self.spilled + self.previous.len() + self.current.len()
    }

    #[inline]
    pub fn record(&self, id: usize) -> io::Result<Record> {
        if id >= self.spilled {
            let offset = id - self.spilled;
            if offset < self.previous.len() {
                return Ok(self.previous[offset]);
            }
            return Ok(self.current[offset - self.previous.len()]);
        }
        self.read_cold(id)
    }

    #[inline(never)]
    fn read_cold(&self, id: usize) -> io::Result<Record> {
        let file = self.disk.as_ref().expect("spilled states have a backing file");
        let mut bytes = [0u8; RECORD_BYTES];
        let offset = id as u64 * RECORD_BYTES as u64;
        #[cfg(unix)]
        std::os::unix::fs::FileExt::read_exact_at(file, &mut bytes, offset)?;
        #[cfg(not(unix))]
        {
            let mut reader = file;
            reader.seek(SeekFrom::Start(offset))?;
            std::io::Read::read_exact(&mut reader, &mut bytes)?;
        }
        let record = Record::decode(&bytes);
        if (record.link != ROOT && record.link >= id)
            || (id == 0 && record.parent != ROOT)
            || (id > 0 && record.parent >= id)
            || record.pid >= 64
        {
            return Err(io::Error::other("invalid record in the state file"));
        }
        Ok(record)
    }

    #[inline]
    pub fn find(&self, hash: u64, mut equal: impl FnMut(usize) -> io::Result<bool>) -> io::Result<Option<usize>> {
        let bucket = self.heads[hash as usize & (self.heads.len() - 1)];
        let required = Bucket::mask(hash);
        if bucket.bits & required != required {
            return Ok(None);
        }
        let mut id = bucket.head;
        while id != ROOT {
            let record = self.record(id)?;
            if record.hash == hash && equal(id)? {
                return Ok(Some(id));
            }
            id = record.link;
        }
        Ok(None)
    }

    fn rehash(&mut self, n: usize) -> io::Result<()> {
        debug_assert_eq!(self.spilled, 0);
        self.heads.try_reserve_exact(n - self.heads.len()).map_err(io::Error::other)?;
        self.heads.fill(Bucket::EMPTY);
        self.heads.resize(n, Bucket::EMPTY);
        for (id, record) in self.previous.iter_mut().chain(&mut self.current).enumerate() {
            let head = &mut self.heads[record.hash as usize & (n - 1)];
            record.link = head.prepend(record.hash, id);
        }
        Ok(())
    }

    pub fn push(&mut self, hash: u64, parent: usize, pid: usize, choice: usize) -> io::Result<usize> {
        let id = self.len();
        if id == ROOT {
            return Err(io::Error::other("state IDs no longer fit the host address width"));
        }
        if self.current.len() == self.block {
            if !self.previous.is_empty() {
                self.spill()?;
            }
            std::mem::swap(&mut self.current, &mut self.previous);
        }
        if self.spilled == 0 && id >= self.heads.len() {
            self.rehash(self.heads.len() * 2)?;
        }
        self.current.try_reserve(1).map_err(io::Error::other)?;
        let bucket = hash as usize & (self.heads.len() - 1);
        let link = self.heads[bucket].prepend(hash, id);
        self.current.push(Record { hash, link, parent, pid: pid as u8, choice });
        Ok(id)
    }

    fn spill(&mut self) -> io::Result<()> {
        let bytes = (self.previous.len() as u64).checked_mul(RECORD_BYTES as u64)
            .ok_or_else(|| io::Error::other("state file block too large"))?;
        let through = ((self.spilled + self.previous.len()) as u64).checked_mul(RECORD_BYTES as u64);
        if through.is_none_or(|n| n > self.limit) {
            return Err(io::Error::other("the state index reached DANGER_STATE_DISK_MB"));
        }
        check_space(&self.directory, bytes, self.reserve)?;
        if self.disk.is_none() {
            // One last rehash before the links in old records become immutable.
            self.rehash(self.buckets)?;
            self.disk = Some(scratch(&self.directory)?);
            eprintln!("danger: storing older states in a temporary file in {}", self.directory.display());
        }
        let file = self.disk.as_mut().unwrap();
        file.seek(SeekFrom::End(0))?;
        let mut writer = BufWriter::with_capacity(64 * 1024, file);
        for record in &self.previous {
            writer.write_all(&record.encode())?;
        }
        writer.flush()?;
        self.spilled += self.previous.len();
        self.previous.clear();
        Ok(())
    }
}

// Keep the file private and anonymous for the whole search, including
// Ctrl-C and child-process exit. Do not reuse data from an earlier run.
fn scratch(dir: &Path) -> io::Result<File> {
    let mut open = OpenOptions::new();
    open.read(true).write(true).create_new(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut open, 0o600);
    #[cfg(windows)]
    std::os::windows::fs::OpenOptionsExt::custom_flags(&mut open, 0x04000000); // FILE_FLAG_DELETE_ON_CLOSE
    for i in 0..128 {
        let path = dir.join(format!("danger-states-{}-{i}", std::process::id()));
        match open.open(&path) {
            Ok(file) => {
                #[cfg(not(windows))]
                std::fs::remove_file(&path)?;
                return Ok(file);
            }
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e),
        }
    }
    Err(io::Error::other("cannot create a unique temporary state file"))
}

fn check_space(dir: &Path, next: u64, reserve: u64) -> io::Result<()> {
    let free = available(dir).map_err(|e| io::Error::other(format!(
        "cannot check free space in {} ({e})", dir.display()
    )))?;
    if free.saturating_sub(reserve) < next {
        return Err(io::Error::other(format!(
            "insufficient free space in {} to keep 4 GiB in reserve", dir.display()
        )));
    }
    Ok(())
}

#[cfg(not(windows))]
fn available(dir: &Path) -> io::Result<u64> {
    // POSIX format puts available 1K blocks immediately before capacity.
    // Either the filesystem name or the mount point can contain spaces.
    let out = std::process::Command::new("df").env("LC_ALL", "C")
        .args(["-Pk"]).arg(dir.canonicalize()?).output()?;
    if out.status.success() {
        let text = String::from_utf8_lossy(&out.stdout);
        if let Some(row) = text.lines().nth(1) {
            let mut fields = row.split_whitespace();
            let mut previous = "";
            for field in fields.by_ref() {
                if field.ends_with('%') && field.trim_end_matches('%').parse::<u64>().is_ok() {
                    if let Some(bytes) = previous.parse::<u64>().ok().and_then(|k| k.checked_mul(1024)) {
                        return Ok(bytes);
                    }
                    break;
                }
                previous = field;
            }
        }
    }
    Err(io::Error::other("df did not report available space"))
}

#[cfg(windows)]
fn available(dir: &Path) -> io::Result<u64> {
    use std::os::windows::ffi::OsStrExt;
    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn GetDiskFreeSpaceExW(path: *const u16, available: *mut u64, total: *mut u64, free: *mut u64) -> i32;
    }
    let path: Vec<_> = dir.canonicalize()?.as_os_str().encode_wide().chain([0]).collect();
    let mut bytes = 0;
    // SAFETY: path is NUL-terminated, bytes is writable and the two
    // unused optional output pointers may be null.
    if unsafe { GetDiskFreeSpaceExW(path.as_ptr(), &mut bytes, std::ptr::null_mut(), std::ptr::null_mut()) } == 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn full_width_records_round_trip() {
        let r = Record {
            hash: u64::MAX, link: usize::MAX - 2, parent: usize::MAX - 3,
            choice: usize::MAX - 4, pid: 63,
        };
        assert_eq!(Record::decode(&r.encode()), r);
    }

    #[test]
    fn filter_cannot_hide_a_match_across_rehashes() -> io::Result<()> {
        let mut log = History::with_settings(8192, PathBuf::new(), 0);
        for i in 0usize..15_000 {
            let hash = (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
            log.push(hash, i.wrapping_sub(1), 0, 0)?;
        }
        for id in 0usize..15_000 {
            let hash = (id as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
            assert_eq!(log.find(hash, |_| Ok(true))?, Some(id));
        }
        Ok(())
    }

    #[test]
    fn same_hash_is_never_itself_a_match() -> io::Result<()> {
        let mut log = History::with_settings(8, PathBuf::new(), 0);
        for i in 0usize..16 {
            log.push(1, i.wrapping_sub(1), 1, 0)?;
        }
        assert_eq!(log.find(1, |id| Ok(id == 0))?, Some(0));
        assert_eq!(log.find(1, |_| Ok(false))?, None);
        assert!(log.push(1, 15, 1, 0).is_err());
        assert_eq!(log.len(), 16);
        Ok(())
    }

    #[test]
    fn links_reach_every_state_across_spills() -> io::Result<()> {
        let mut log = History::with_settings(16, std::env::temp_dir(), u64::MAX);
        log.reserve = MIB as u64;
        for id in 0usize..135 {
            let key = (id % 9) as u64;
            log.push(key, id.wrapping_sub(1), id % 64, id)?;
        }
        assert!(log.spilled >= 96);
        for id in 0usize..135 {
            assert_eq!(log.find((id % 9) as u64, |found| Ok(found == id))?, Some(id));
            let node = log.record(id)?;
            assert_eq!((node.parent, node.choice, node.pid as usize), (id.wrapping_sub(1), id, id % 64));
        }
        log.disk.as_mut().unwrap().set_len(0)?;
        assert!(log.find(0, |id| Ok(id == 0)).is_err());
        Ok(())
    }
}
