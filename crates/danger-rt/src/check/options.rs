//! Checker CLI options, domain bounds, and state fingerprinting.

use std::hash::{Hash, Hasher};
use std::path::PathBuf;
use std::time::{Duration, Instant};

use super::{audit, sim, tell};
use crate::claims::ANSWERS;

/// Partition parameters for hash-sharded distributed BFS (`--shard K/M --shard-dir DIR`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShardConfig {
    pub index: usize,
    pub total: usize,
    pub dir: PathBuf,
}

pub struct Options {
    pub max_states: usize,
    pub check_liveness: bool,
    /// `--no-symmetry`: explore every relabeling of interchangeable processes.
    pub symmetry: bool,
    /// `--no-por`: disable stubborn-set partial order reduction on specs.
    pub por: bool,
    /// `--trace PATH`: replay one observed schedule instead of exploring.
    pub trace: Option<PathBuf>,
    pub simulation: Option<sim::Config>,
    /// `--allow-slow-storage`: keep exploring once older states are gone from memory.
    pub allow_slow_storage: bool,
    /// Whether to stop, from the time spent on reading states back and when the search began.
    pub slow_storage: fn(Duration, Instant) -> bool,
    /// `--until A,B`: end the search once a run has broken each of these claims, or once the first
    /// claim to break is another one. With no names, as in `--first-failure`, any claim ends it.
    pub until: Option<Vec<String>>,
    /// `--every-failure`: go on past the first broken claim to the bound or the end, and with `--until`
    /// end only once each of its claims is broken.
    pub every_failure: bool,
    /// Sets the constraint of a `spec` that does not end, and says how many states it allows and
    /// whether they are all of the program's. See [`within`].
    pub within: Option<fn() -> (usize, bool)>,
    /// `--strict-vacuity`: a claim whose guard held in no explored state is undecided, not checked.
    pub strict_vacuity: bool,
    /// `--checkpoint PATH`: save a resumable checkpoint if exploration stops early.
    pub checkpoint: Option<PathBuf>,
    /// `--resume PATH`: resume exploration from a saved checkpoint file.
    pub resume: Option<PathBuf>,
    /// `--shard K/M --shard-dir DIR`: run one shard of hash-partitioned distributed BFS.
    pub shard: Option<ShardConfig>,
}

/// Whether reading older states back from disk has taken over a minute and most of the time since
/// `begun`. One read costs far more on some machines than on others, so it is measured.
pub(super) fn reads_dominate(reading: Duration, begun: Instant) -> bool {
    reading > Duration::from_secs(60) && reading * 2 > begun.elapsed()
}

impl Default for Options {
    fn default() -> Self {
        Self {
            max_states: usize::MAX,
            check_liveness: true,
            symmetry: true,
            por: true,
            trace: None,
            simulation: None,
            allow_slow_storage: false,
            slow_storage: reads_dominate,
            until: None,
            every_failure: false,
            within: None,
            strict_vacuity: false,
            checkpoint: None,
            resume: None,
            shard: None,
        }
    }
}

static FINE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// `--fine` atomicity: every send and unlock is its own transition instead of joining the step
/// before it.
pub fn fine() -> bool {
    audit::fine().unwrap_or_else(|| FINE.load(std::sync::atomic::Ordering::Relaxed))
}

/// Makes the steps those of `--fine`, whose number no other claim changes, for a program with a
/// bound on steps.
pub fn count_steps() {
    FINE.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// The most values one parameter of a spec action may range over: the explicit checker lists the
/// whole domain in every state it steps from, so a wider one is refused rather than allocated.
pub const MOST_DOMAIN_VALUES: usize = 1 << 20;

/// The values of parameter `param` of spec action `action`, written `written`, or a refusal that
/// names them when there are more than [`MOST_DOMAIN_VALUES`]: a domain such as `0..u64::MAX`
/// is one `danger prove` takes symbolically but no explicit search can list.
pub fn spec_domain<T>(values: impl Iterator<Item = T>, action: &str, param: &str, written: &str) -> Vec<T> {
    let (low, high) = values.size_hint();
    let size = match high {
        Some(high) if high == low => high.to_string(),
        _ if low == usize::MAX => format!("more than {low}"),
        _ => format!("at least {low}"),
    };
    if low > MOST_DOMAIN_VALUES {
        refuse_domain(action, param, written, &size);
    }
    let listed: Vec<T> = values.take(MOST_DOMAIN_VALUES + 1).collect();
    if listed.len() > MOST_DOMAIN_VALUES {
        refuse_domain(action, param, written, &format!("more than {MOST_DOMAIN_VALUES}"));
    }
    listed
}

fn refuse_domain(action: &str, param: &str, written: &str, size: &str) -> ! {
    let message = format!(
        "error: action `{action}` ranges parameter `{param}` over `{written}`, {size} values; the explicit checker \
         lists at most {MOST_DOMAIN_VALUES} values per parameter, so it cannot enumerate this domain. \
         Prove the spec with `danger prove`, or narrow the domain for `danger check`."
    );
    say!("\n{message}");
    std::process::exit(3)
}

pub(super) static SPLITS_LOCKS: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Whether an unlock in the step that took its lock is its own transition, as it must be when a
/// liveness property is checked (`proofs/src/Lassos.antt`). So is each unlock and send of an
/// `unfair` process, which may stop before it.
pub fn splits_locks() -> bool {
    SPLITS_LOCKS.load(std::sync::atomic::Ordering::Relaxed)
}

const CHECKER_OPTIONS: &str =
    "the checker takes --max-states N, --no-liveness, --no-symmetry, --no-por, --fine, --first-failure, --until NAMES, --every-failure, --strict-vacuity, --trace PATH, --checkpoint PATH, --resume PATH, --shard K/M, --shard-dir DIR and --allow-slow-storage";

fn refuse_option(message: String) -> ! {
    eprintln!("error: {message}; {CHECKER_OPTIONS}");
    std::process::exit(64)
}

impl Options {
    pub fn from_args() -> Self {
        Self::of(std::env::args().skip(1))
    }

    /// What a checker that is given these arguments is asked to do.
    pub fn of(mut args: impl Iterator<Item = String>) -> Self {
        crate::answers::keep();
        crate::lifeline::follow();
        let mut options = Options::default();
        let mut shard_spec: Option<(usize, usize)> = None;
        let mut shard_dir: Option<PathBuf> = None;
        while let Some(arg) = args.next() {
            match arg.as_str() {
                "--max-states" => {
                    let value = args.next().unwrap_or_default();
                    options.max_states = value
                        .replace('_', "")
                        .parse().ok().filter(|&n| n > 0)
                        .unwrap_or_else(|| refuse_option(format!("--max-states needs a positive integer, got `{value}`")))
                }
                "--no-liveness" => options.check_liveness = false,
                "--no-symmetry" => options.symmetry = false,
                "--no-por" => options.por = false,
                "--allow-slow-storage" => options.allow_slow_storage = true,
                "--first-failure" => options.until = Some(Vec::new()),
                "--every-failure" => options.every_failure = true,
                "--strict-vacuity" => options.strict_vacuity = true,
                "--until" => {
                    let names = args.next().unwrap_or_else(|| refuse_option("--until needs the names of claims".to_owned()));
                    options.until = Some(names.split(',').map(str::to_owned).collect());
                }
                "--fine" => FINE.store(true, std::sync::atomic::Ordering::Relaxed),
                "--simulate" if std::env::var_os(ANSWERS).is_none() => {
                    options.simulation = Some(sim::Config::parse(args).unwrap_or_else(|e| refuse_option(e)));
                    break;
                }
                "--trace" => {
                    let value = args.next().unwrap_or_default();
                    let path = PathBuf::from(&value);
                    if value.is_empty() || !path.is_file() {
                        refuse_option(format!("--trace needs the path of an observed trace file, got `{value}`"));
                    }
                    options.trace = Some(path);
                }
                "--checkpoint" => {
                    let value = args.next().unwrap_or_default();
                    if value.is_empty() {
                        refuse_option("--checkpoint needs a file path".to_owned());
                    }
                    options.checkpoint = Some(PathBuf::from(value));
                }
                "--resume" => {
                    let value = args.next().unwrap_or_default();
                    let path = PathBuf::from(&value);
                    if value.is_empty() || !path.is_file() {
                        refuse_option(format!("--resume needs the path of an existing checkpoint file, got `{value}`"));
                    }
                    options.resume = Some(path);
                }
                "--shard" => {
                    let value = args.next().unwrap_or_default();
                    let parsed = value.split_once('/').and_then(|(k, m)| {
                        let k = k.parse::<usize>().ok()?;
                        let m = m.parse::<usize>().ok()?;
                        (m >= 2 && k < m).then_some((k, m))
                    });
                    let Some(pair) = parsed else {
                        refuse_option(format!("--shard needs K/M with M >= 2 and K < M, got `{value}`"));
                    };
                    shard_spec = Some(pair);
                }
                "--shard-dir" => {
                    let value = args.next().unwrap_or_default();
                    if value.is_empty() {
                        refuse_option("--shard-dir needs a directory path".to_owned());
                    }
                    shard_dir = Some(PathBuf::from(value));
                }
                other => refuse_option(format!("unknown checker option `{other}`")),
            }
        }
        match (shard_spec, shard_dir) {
            (Some((index, total)), Some(dir)) => {
                if options.trace.is_some()
                    || options.simulation.is_some()
                    || options.checkpoint.is_some()
                    || options.resume.is_some()
                {
                    refuse_option("--shard cannot be combined with --trace, --simulate, --checkpoint, or --resume".to_owned());
                }
                options.shard = Some(ShardConfig { index, total, dir });
            }
            (None, None) => {}
            _ => refuse_option("--shard and --shard-dir must be provided together".to_owned()),
        }
        options
    }
}

/// A word-at-a-time bucket selector for generated, integer-heavy model
/// states. Even a deliberately constant Hash implementation is safe here
/// because every candidate must also pass model equality.
pub(super) struct StateHash(pub(super) u64);

impl Default for StateHash {
    fn default() -> Self { Self(1) }
}

impl Hasher for StateHash {
    #[inline]
    fn write_u64(&mut self, value: u64) {
        self.0 = (self.0.rotate_left(5) ^ value).wrapping_mul(0x517c_c1b7_2722_0a95);
    }

    #[inline]
    fn write_usize(&mut self, value: usize) {
        self.write_u64(value as u64);
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let (words, tail) = bytes.as_chunks::<8>();
        for word in words {
            self.write_u64(u64::from_ne_bytes(*word));
        }
        if !tail.is_empty() {
            let mut word = [0u8; 8];
            word[..tail.len()].copy_from_slice(tail);
            self.write_u64(u64::from_ne_bytes(word));
        }
    }

    #[inline]
    fn finish(&self) -> u64 {
        // Spread the last field into both the bucket and the skip mask.
        let mixed = (self.0 ^ (self.0 >> 32)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        mixed ^ (mixed >> 32)
    }
}

/// The hasher behind `Model::process_key`.
pub fn key_hasher() -> impl Hasher {
    StateHash(1)
}

#[inline]
pub(super) fn fingerprint<S: Hash>(s: &S) -> u64 {
    let mut hasher = StateHash(1);
    s.hash(&mut hasher);
    hasher.finish()
}

/// A second, differently seeded fingerprint of the same state. Stored beside the first in
/// every discovery record, it lets `find` rule out almost every visited-state candidate
/// before exact equality materializes one of them. Anything whose first fingerprint already
/// collides keeps today's behavior: both fingerprints collide too, so the chain falls back
/// to materialization, and the equality contract never changes.
#[inline]
pub(super) fn fingerprint2<S: Hash>(s: &S) -> u64 {
    let mut hasher = StateHash(0x9e37_79b9_7f4a_7c15);
    s.hash(&mut hasher);
    hasher.finish()
}

/// Both fingerprints in one traversal of the state.
#[inline]
pub(super) fn fingerprint_pair<S: Hash>(s: &S) -> (u64, u64) {
    (fingerprint(s), fingerprint2(s))
}
