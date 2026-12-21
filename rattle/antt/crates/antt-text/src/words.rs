// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! English sentences for what the kernel hands out as data. The kernel's own tests compile this
//! file by its path, so it names nothing of this crate.

use antt_terms::globals::TrustReport;
use antt_terms::native::NativeSelectError;
use antt_terms::store::{Limits, Resource, ResourceLimitExceeded, TOIL_PER_STEP};
use antt_terms::syntax::{ArenaFull, ArenaTable};
use std::sync::Arc;

/// `data` in words: the result's `Display` writes them. `data` is a [`ResourceLimitExceeded`], a [`TrustReport`] or a
/// [`NativeSelectError`].
pub fn in_words<'a, T>(data: &'a T) -> InWords<'a, T>
where
    InWords<'a, T>: std::fmt::Display,
{
    InWords(data)
}

/// What [`in_words`] returns.
pub struct InWords<'a, T>(&'a T);

/// The flag of the `antt` command that sets the limit on `resource`, if one does, in a clause with no capital and no full stop. The
/// sentences of [`in_words`] call the step limit and the memory limit by their names and name no flag: another program that runs
/// the checker sets them its own way, or not at all. The command says this after them.
pub fn the_commands_flag(resource: Resource) -> Option<&'static str> {
    match resource {
        // (toil is allowed by the step: `TOIL_PER_STEP`)
        Resource::Steps | Resource::Toil => Some("`--step-limit N` sets the step limit"),
        Resource::StoreBytes => Some("`--memory-limit SIZE` sets the memory limit"),
        _ => None,
    }
}

/// [`in_words`] of `limit`, and after it [`the_commands_flag`] if there is one: what the `antt` command, `antt-export` and the editor
/// service say.
pub fn for_the_command(limit: &ResourceLimitExceeded) -> String {
    match the_commands_flag(limit.resource) {
        Some(flag) => format!("{}; {flag}", in_words(limit)),
        None => in_words(limit).to_string(),
    }
}

/// `most` is 0 where the size is not known.
fn full(most: u64, of: &str) -> String {
    match most {
        0 => "is full".into(),
        _ => format!("would pass {most} {of}"),
    }
}

/// What to add where `antt-judge` met the step limit while it held so many bytes that memory counted as steps (`docs/kernel/judge.md`, "Rent").
pub fn of_rent(held: u64) -> Option<String> {
    let gib = held as f64 / (1u64 << 30) as f64;
    (gib > 0.5).then(|| {
        format!(
            ": it held {gib:.1} GiB, and past 512 MiB new values count as steps, so a higher step limit also gives more room"
        )
    })
}

/// As the figure of [`Resource::Rows`]: the elaborator's limit on what it makes once for all tasks.
pub const FOR_ALL_TASKS: u64 = u64::MAX;

/// Which limit was met, with its figures, and what to do about it.
impl std::fmt::Display for InWords<'_, ResourceLimitExceeded> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.0.resource {
            Resource::StoreBytes => {
                // (a size as `--memory-limit` spells it, rounded down to a whole MiB)
                let size = |bytes: u64| match bytes >> 20 {
                    0 => String::from("under 1MiB"),
                    mib if bytes.is_multiple_of(1 << 30) => format!("{}GiB", mib >> 10),
                    mib => format!("{mib}MiB"),
                };
                write!(
                    f,
                    "the task's values outgrew the memory limit ({} per task{}): if the \
                     computation is genuinely this large, raise the limit; usually it unfolds \
                     much further than was meant",
                    size(self.0.limit),
                    if self.0.limit == Limits::DEFAULT_MAX_BYTES {
                        String::from(", the default")
                    } else {
                        format!("; the default is {}", size(Limits::DEFAULT_MAX_BYTES))
                    }
                )
            }
            // no byte figure for the values: how deep the recursion got before the probe fired is
            // a property of the build and the thread, and the message must not vary with either
            Resource::Stack => write!(
                f,
                "deep recursion: checking this needs more than the {} MiB of stack the checker \
                 runs with — the terms or values involved are nested deeper than it can follow \
                 (a limit of this build of the checker, not a judgment about the input; inputs \
                 close to it may pass on one build and not another)",
                self.0.limit >> 20
            ),
            Resource::Rows if self.0.limit == FOR_ALL_TASKS => f.write_str(
                "a data type that this uses is too large: working out the types of its \
                 constructors and eliminators passes a fixed limit, which no option raises. \
                 Declare fewer fields or constructors in one type",
            ),
            Resource::Rows => write!(
                f,
                "checking this built more values than the checker can address (one of its value \
                 tables {} — {} MiB of values, after {} steps): no memory budget admits a \
                 computation this large; it has to compute less{}",
                full(self.0.limit, "rows"),
                self.0.bytes >> 20,
                self.0.steps,
                match self.0.limit {
                    0 => ". A literal of 16 MiB or more also stops here: split it into a list",
                    _ => "",
                }
            ),
            Resource::Ids => write!(
                f,
                "checking this made more things than the checker can tell apart (one of its lists \
                 {}): no memory budget admits a computation this large; it has to compute less{}",
                full(self.0.limit, "entries"),
                match self.0.limit {
                    0 =>
                        ". A run also stops here once its kernel holds 67 million items or 8 GiB of terms, so check less in one run",
                    _ => "",
                }
            ),
            Resource::TermArena(ArenaFull::Commit) => write!(
                f,
                "the operating system would not commit more memory to the session's term arena \
                 (the system's commit limit under strict overcommit accounting, or a memory limit \
                 on the process), so what was being elaborated or checked is refused — free \
                 memory on the machine or raise the limit, then re-run"
            ),
            Resource::TermArena(ArenaFull::IdSpace) => write!(
                f,
                "this session has built as many terms as the checker can address ({} entries in \
                 one of its term tables), so what was being elaborated or checked is refused — \
                 split the library (its dependencies load into the same session) rather than retry",
                self.0.limit
            ),
            Resource::TermArena(ArenaFull::ScratchIds) => write!(
                f,
                "this run has built and dropped as many temporary terms as the checker can number ({} \
                 in one session; a number is never used twice, and threads that work at once lose \
                 some), so this is refused, and so is whatever it elaborates or checks next — split \
                 the library (its dependencies load into the same session); a session that is kept \
                 for long (by a Rust caller) has to be started again",
                self.0.limit
            ),
            // (for the command line one remedy whichever table filled: `--arena-nodes N` goes
            // through `ArenaCapacity::with_nodes`, which sizes every table and index from N; "well
            // above", since below 2²⁰ nodes it gives the interned tables a fixed minimum size, so
            // raising N a little does not enlarge them. A library caller may have set the
            // capacity's fields apart, so it is sent to the field as well)
            Resource::TermArena(ArenaFull::Table { table, entries }) => write!(
                f,
                "the session's term arena is full: its {} has no room for more in the {} \
                 entries reserved for it, so what was being elaborated or checked is refused \
                 — re-run with the `antt` command's `--arena-nodes N` set well above \
                 this session's N, {}: the command sizes every table of the arena from N (N \
                 reserves address space, not memory). A library \
                 caller: a larger `ArenaCapacity` in `Limits::arena`, by `with_nodes(N)` or by \
                 the field that sizes this table",
                plain(table),
                entries,
                self.0.limit
            ),
            Resource::Memory => write!(
                f,
                "the process could not allocate more memory (one of the checker's tables had \
                 grown to {} MiB when its growth was refused): the process's address-space or \
                 memory limit is reached — raise that limit (ulimit -v, the container's memory \
                 cap); if none is set, the computation is too large for this machine",
                match self.0.bytes >> 20 {
                    0 => String::from("under 1"),
                    mib => mib.to_string(),
                }
            ),
            Resource::Body => write!(
                f,
                "stopped at a definition that it had to unfold, whose body this check was not handed: hand it the library that has the definition, or run the lower steps of the build again"
            ),
            // (what toil is: `Tables::toil`)
            Resource::Toil => write!(
                f,
                "stopped after copying or re-reading {} parts of very large terms (the arguments \
                 and projections on one head, the dimensions or faces of one extension type, the \
                 definitions of one chain in which each unfolds to the next, the fields or \
                 parameters of one record or data type, the levels of one reference), \
                 work that steps do not count (an evaluation that never ends also stops here, and \
                 a larger limit will not help it). {} are allowed for each step of the step limit \
                 ({} steps a task, {})",
                self.0.limit,
                TOIL_PER_STEP,
                self.0.limit / TOIL_PER_STEP,
                if self.0.limit / TOIL_PER_STEP == Limits::DEFAULT_MAX_STEPS {
                    String::from("the default")
                } else {
                    format!("where the default is {}", Limits::DEFAULT_MAX_STEPS)
                }
            ),
            // (short, guessing at a cause only in the case below: whoever reports it knows more. What a
            // step and a task are: `Limits::max_steps`)
            Resource::Steps => {
                write!(
                    f,
                    "stopped at the step limit ({} steps a task, {})",
                    self.0.limit,
                    if self.0.limit == Limits::DEFAULT_MAX_STEPS {
                        String::from("the default")
                    } else {
                        format!("where the default is {}", Limits::DEFAULT_MAX_STEPS)
                    }
                )?;
                // (over half the steps were left, and one charge, `Core::step_by`, asked for more)
                let left = self.0.limit.saturating_sub(self.0.steps);
                if self.0.steps < left {
                    write!(
                        f,
                        ": it had taken only {} steps, and one operation alone was charged more \
                         than the {} left. A higher limit helps only if it covers that charge; some \
                         charges pass every limit (antt's docs/slow-checks.md, \"One charge too large\")",
                        self.0.steps, left
                    )?;
                }
                Ok(())
            }
        }
    }
}

/// The table in plain English, as the refusal's message names it after "its".
pub(crate) fn plain(table: ArenaTable) -> &'static str {
    match table {
        ArenaTable::Nodes => "table of term nodes",
        ArenaTable::Levels => "table of universe levels",
        ArenaTable::LevelAtoms => "table of universe-level data",
        ArenaTable::Literals => "table of literals",
        ArenaTable::LiteralBytes => "table of literal bytes",
        ArenaTable::Names => "table of binder and field names",
        ArenaTable::NameBytes => "table of name bytes",
        ArenaTable::Fields => "table of record fields",
        ArenaTable::LevelArgs => "table of level arguments",
        ArenaTable::Args => {
            "table of arguments (constructors' arguments and the operands of cubical \
             operations)"
        }
    }
}

/// What a session admitted other than by its own kernel's check, by door.
impl std::fmt::Display for InWords<'_, TrustReport> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let list = |v: &[Arc<str>]| {
            if v.is_empty() {
                String::from("none")
            } else {
                v.iter().map(|s| &**s).collect::<Vec<_>>().join(", ")
            }
        };
        if self.0.is_clean() {
            return write!(f, "nothing was admitted but what is built in");
        }
        if let Some((_, it)) = self.0.decided_by {
            write!(f, "checked by {it}; ")?;
        }
        write!(
            f,
            "assumed (a type with no body): {}; installed on trust (not checked in this session): \
             {}; native extensions: {}; definitions computed natively on literals: {}; items in \
             whose check an extension answered (for which definitions; literals of which types): {}",
            list(&self.0.assumed),
            list(&self.0.on_trust),
            if self.0.native_extensions.is_empty() {
                String::from("none")
            } else {
                self.0.native_extensions.join(", ")
            },
            list(&self.0.native_operations),
            if self.0.native_answers.is_empty() {
                String::from("none")
            } else {
                (self.0.native_answers.iter())
                    .map(|a| {
                        format!(
                            "{} ({}; {})",
                            a.item,
                            list(&a.operations),
                            list(&a.literals)
                        )
                    })
                    .collect::<Vec<_>>()
                    .join(", ")
            }
        )
    }
}

/// Why a `--allow-native-ext` argument was refused: the message that the command line prints.
impl std::fmt::Display for InWords<'_, NativeSelectError> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.0 {
            NativeSelectError::EmptyName { spec } => write!(
                f,
                "--allow-native-ext takes a comma-separated list of extension names; {spec:?} has an empty one"
            ),
            NativeSelectError::Unknown { name, known } if known.is_empty() => write!(
                f,
                "--allow-native-ext: no native extension is named {name:?} (this build has none)"
            ),
            NativeSelectError::Unknown { name, known } => write!(
                f,
                "--allow-native-ext: no native extension is named {name:?}; the available ones are {}",
                known.join(", ")
            ),
            NativeSelectError::NamedTwice { name } => {
                write!(f, "--allow-native-ext: {name:?} is named twice")
            }
            NativeSelectError::MissingRequirement { name, requires } => write!(
                f,
                "--allow-native-ext: {name:?} requires {requires:?}; name it too ({requires},{name})"
            ),
        }
    }
}
