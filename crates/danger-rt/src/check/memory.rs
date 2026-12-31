//! How much memory a search may still take without hurting the machine it runs on.

use std::sync::atomic::{AtomicU64, Ordering};

const GIB: u64 = 1 << 30;
/// How much of the memory that is free past 1 GiB is little: one part in this many.
const LITTLE: u64 = 16;

/// Whether `more` bytes fit twice over while a quarter of the machine, or 1 GiB, stays free, or are little
/// next to what is free past 1 GiB. Searches that run side by side each ask again before they grow. `false` where the system does not say.
pub(super) fn has_room_for(more: u64) -> bool {
    free().is_some_and(|free| fits(more, free))
}

/// Whether less than an eighth of the memory is free. `false` where the system does not say.
pub fn is_short() -> bool {
    free().is_some_and(is_little)
}

fn is_little(free: Free) -> bool {
    free.bytes < free.of / 8
}

/// Whether at least half of the memory is free. `false` where the system does not say.
pub fn is_plentiful() -> bool {
    free().is_some_and(is_plenty)
}

fn is_plenty(free: Free) -> bool {
    free.bytes >= free.of.div_ceil(2)
}

/// Has the allocator give blocks larger than this back as soon as they are freed. The tables of the tree are made
/// anew as they grow, by any thread, and glibc would keep the old ones for the thread that made them.
#[cfg_attr(not(all(target_os = "linux", target_env = "gnu")), allow(unused_variables))]
pub fn give_back_blocks_over(bytes: std::ffi::c_int) {
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    {
        extern "C" {
            fn mallopt(param: std::ffi::c_int, value: std::ffi::c_int) -> std::ffi::c_int;
        }
        const M_MMAP_THRESHOLD: std::ffi::c_int = -3;
        // SAFETY: it sets a parameter of the allocator, which takes its own lock.
        unsafe { mallopt(M_MMAP_THRESHOLD, bytes) };
    }
}

/// Has the allocator give back what was freed so far, which it keeps for the threads that freed it.
pub(super) fn give_back_freed() {
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    {
        extern "C" {
            fn malloc_trim(pad: usize) -> std::ffi::c_int;
        }
        // SAFETY: it returns free pages to the system and takes the allocator's own locks.
        unsafe { malloc_trim(0) };
    }
}

/// What `DANGER_STATE_MEMORY_MB` leaves the tree of rows, and what the tree has taken of it.
static TREE_BUDGET: AtomicU64 = AtomicU64::new(0);
static TREE_TAKEN: AtomicU64 = AtomicU64::new(0);

/// Gives the tree of the search that starts now `bytes` in all.
pub(super) fn budget_tree(bytes: u64) {
    TREE_BUDGET.store(bytes, Ordering::Relaxed);
    TREE_TAKEN.store(0, Ordering::Relaxed);
}

/// Whether the tree may take `more` bytes: they fit in what `budget_tree` gave it, and the machine
/// has room for them as `has_room_for` says. A part of a table that grows asks for what it adds, as
/// the slots it had are given back. One thread at a time grows the tree.
pub(super) fn tree_may_take(more: u64) -> bool {
    let taken = TREE_TAKEN.load(Ordering::Relaxed);
    if taken.saturating_add(more) > TREE_BUDGET.load(Ordering::Relaxed) || !has_room_for(more) {
        return false;
    }
    TREE_TAKEN.store(taken + more, Ordering::Relaxed);
    true
}

/// Counts what a tree that goes had taken as free again.
pub(super) fn tree_gave_back(bytes: u64) {
    TREE_TAKEN.store(TREE_TAKEN.load(Ordering::Relaxed).saturating_sub(bytes), Ordering::Relaxed);
}

/// Counts as taken again what a tree that stays had given back: a rebuild that failed keeps the old tree.
pub(super) fn tree_took(bytes: u64) {
    TREE_TAKEN.store(TREE_TAKEN.load(Ordering::Relaxed).saturating_add(bytes), Ordering::Relaxed);
}

/// Whether the tree takes from a budget `budget_tree` gave, so that a tree that goes has something to give back.
pub(super) fn tree_budgeted() -> bool {
    TREE_BUDGET.load(Ordering::Relaxed) != 0
}

/// What is free now, and out of how much.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Free {
    bytes: u64,
    of: u64,
}

/// A search that may not grow reads its states back from disk, which takes twenty times as long and more
/// memory than a small table that grows. What it may take so gets less each time that it does.
fn fits(more: u64, free: Free) -> bool {
    more.saturating_mul(2).saturating_add((free.of / 4).max(GIB)) <= free.bytes || more.saturating_mul(LITTLE) <= free.bytes.saturating_sub(GIB)
}

#[cfg(target_os = "linux")]
fn free() -> Option<Free> {
    use std::path::Path;
    let machine = of_meminfo(&std::fs::read_to_string("/proc/meminfo").ok()?)?;
    let groups = std::fs::read_to_string("/proc/self/cgroup").unwrap_or_default();
    let path = groups.lines().find_map(|l| l.strip_prefix("0::/")).unwrap_or_default();
    let root = Path::new("/sys/fs/cgroup");
    let limits = Path::new(path).ancestors().filter_map(|group| of_group(&root.join(group)));
    limits.chain([machine]).min_by_key(|free| free.bytes)
}

#[cfg(target_os = "macos")]
fn free() -> Option<Free> {
    let said = |command: &str, args: &[&str]| {
        let out = std::process::Command::new(command).args(args).output().ok()?;
        out.status.success().then(|| String::from_utf8_lossy(&out.stdout).into_owned())
    };
    let of = said("/usr/sbin/sysctl", &["-n", "hw.memsize"])?.trim().parse().ok()?;
    of_vm_stat(&said("/usr/bin/vm_stat", &[])?, of)
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
fn free() -> Option<Free> {
    None
}

#[cfg(any(target_os = "linux", test))]
fn of_meminfo(text: &str) -> Option<Free> {
    let kib = |name: &str| text.lines().find_map(|l| l.strip_prefix(name)?.strip_suffix("kB")?.trim().parse::<u64>().ok());
    Some(Free { bytes: kib("MemAvailable:")? * 1024, of: kib("MemTotal:")? * 1024 })
}

/// What a control group leaves below its limit. File cache that nothing has used lately is free.
#[cfg(any(target_os = "linux", test))]
fn of_group(dir: &std::path::Path) -> Option<Free> {
    let read = |name: &str| std::fs::read_to_string(dir.join(name)).ok();
    let of: u64 = read("memory.max")?.trim().parse().ok()?;
    let used: u64 = read("memory.current")?.trim().parse().ok()?;
    let cache = read("memory.stat")
        .and_then(|stat| stat.lines().find_map(|l| l.strip_prefix("inactive_file ")?.parse::<u64>().ok()))
        .unwrap_or(0);
    Some(Free { bytes: of.saturating_sub(used.saturating_sub(cache)), of })
}

#[cfg(any(target_os = "macos", test))]
fn of_vm_stat(text: &str, of: u64) -> Option<Free> {
    let size: u64 = text.split_once("page size of ")?.1.split(' ').next()?.parse().ok()?;
    let pages = |name: &str| text.lines().find_map(|l| l.strip_prefix(name)?.trim().trim_end_matches('.').parse::<u64>().ok());
    let free = pages("Pages free:")? + pages("Pages inactive:")? + pages("Pages speculative:").unwrap_or(0);
    Some(Free { bytes: free * size, of })
}

#[cfg(test)]
mod tests {
    use super::*;

    const MIB: u64 = 1 << 20;

    #[test]
    fn a_quarter_of_the_machine_stays_free() {
        let free = |bytes, of| Free { bytes: bytes * GIB, of: of * GIB };
        assert!(fits(GIB, free(6, 16)));
        assert!(!fits(GIB + 1, free(6, 16)));
        assert!(!fits(1, free(1, 2)), "1 GiB stays free on a small machine");
        assert!(!fits(u64::MAX, free(6, 16)));
    }

    #[test]
    fn less_than_an_eighth_is_short() {
        assert!(is_little(Free { bytes: 2 * GIB - 1, of: 16 * GIB }));
        assert!(!is_little(Free { bytes: 2 * GIB, of: 16 * GIB }));
    }

    #[test]
    fn half_is_plenty() {
        assert!(is_plenty(Free { bytes: 8 * GIB, of: 16 * GIB }));
        assert!(!is_plenty(Free { bytes: 8 * GIB - 1, of: 16 * GIB }));
    }

    #[test]
    fn a_small_table_grows_on_a_busy_machine() {
        let free = |bytes| Free { bytes: bytes * GIB, of: 16 * GIB };
        assert!(fits(128 * MIB, free(3)));
        assert!(!fits(129 * MIB, free(3)));
        assert!(!fits(1, free(1)), "1 GiB stays free");
        assert!(!fits(1, free(0)));
        // However often it asks, 1 GiB is left.
        let (mut left, mut size) = (Free { bytes: 3 * GIB, of: 16 * GIB }, 4 * MIB);
        while fits(size, left) {
            left.bytes -= size;
            size += size / 2;
        }
        assert!(left.bytes > 2 * GIB, "{}", left.bytes / MIB);
    }

    #[test]
    fn a_budgeted_tree_takes_no_more_than_its_budget() {
        budget_tree(0);
        assert!(!tree_may_take(1), "no budget, no tree");
        budget_tree(3 * MIB);
        // The machine running the tests may say it has no room; the budget never gives more.
        let taken = (0..8).filter(|_| tree_may_take(MIB)).count();
        assert!(taken <= 3, "{taken} MiB of 3");
        budget_tree(0);
    }

    #[test]
    fn each_system_is_read_in_its_own_words() {
        let linux = "MemTotal:       16384 kB\nMemFree:          100 kB\nMemAvailable:    4096 kB\n";
        assert_eq!(of_meminfo(linux), Some(Free { bytes: 4096 << 10, of: 16384 << 10 }));
        assert_eq!(of_meminfo("MemTotal: 5 kB\n"), None);
        let mac = "Mach Virtual Memory Statistics: (page size of 16384 bytes)\nPages free:      10.\nPages active:    99.\nPages inactive:  20.\nPages speculative:  3.\n";
        assert_eq!(of_vm_stat(mac, 7), Some(Free { bytes: 33 * 16384, of: 7 }));
        assert_eq!(of_vm_stat("no such thing", 7), None);
    }

    #[test]
    fn a_control_group_counts_its_idle_file_cache_as_free() {
        let dir = std::env::temp_dir().join(format!("danger-memory-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        let write = |name: &str, text: &str| std::fs::write(dir.join(name), text).unwrap();
        write("memory.max", "max\n");
        write("memory.current", "700\n");
        assert_eq!(of_group(&dir), None, "no limit");
        write("memory.max", "1000\n");
        assert_eq!(of_group(&dir), Some(Free { bytes: 300, of: 1000 }));
        write("memory.stat", "anon 5\ninactive_file 200\n");
        assert_eq!(of_group(&dir), Some(Free { bytes: 500, of: 1000 }));
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
