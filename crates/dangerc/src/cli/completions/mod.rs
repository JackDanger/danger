//! Generate static completions. Tab never runs Cargo, reads project sources,
//! or contacts a build host. Keep the option and value lists shared by shells.
use std::ffi::OsString;
use std::fmt::Write;

const COMMANDS: &[&str] = &[
    "build",
    "run",
    "test",
    "check",
    "plan",
    "audit",
    "prove",
    "lint",
    "locks",
    "host",
    "trace",
    "downstream",
    "opt-report",
    "coverage",
    "digest",
    "lock",
    "certificate",
    "z3",
    "verify-receipt",
    "bisect",
    "validate-arm64",
    "validate-win64",
    "sim",
    "replay",
    "demo",
    "emit",
    "doctor",
    "toolchain",
    "example",
    "help",
    "version",
    "completions",
    "new",
    "init",
    "cargo",
];

pub(super) fn commands() -> impl Iterator<Item = &'static str> {
    COMMANDS
        .iter()
        .chain(super::projects::CARGO_COMMANDS)
        .copied()
}

// Offer full names at the prompt. Once an alias has been entered it
// takes exactly the flags of its long form, even after +toolchain.
fn spellings() -> impl Iterator<Item = &'static str> {
    commands().chain(super::projects::ALIASES.iter().map(|(short, _)| *short))
}

fn names() -> String {
    commands().collect::<Vec<_>>().join(" ")
}

const SHELLS: &str = "bash zsh fish powershell";
const EXAMPLES: &str = "counter bank alternating_bit byzantine_multicast crash_epochs epoch_reclamation even fairness_probe fault_queue gst_link gzippy_ring host_locks lemma_decomposition linear_counter linear_queue linear_repeated mpmc_queue network_rounds paxos peterson postgres_deadlock postgres_fastpath postgres_group postgres_lmgr postgres_releaseprocess quorum_ack redo_log s3_cleanup schedule server_slice stale_generation termination three_counters two_phase_commit unwind_linear unwind_worker";
const CARGO: &str = "--cargo --go --manifest-path --package --bin --features --no-default-features --all-features --locked --offline --frozen --target-dir --quiet --verbose --release";
const BUILD: &str = "--fast --native --codegen --backend --target --target-cpu --edition --output --variant --verdict --trust-deps --unproved --prove";
const CHECK: &str = "--explorer --module --fine --max-states --no-liveness --no-symmetry --allow-slow-storage --json --brief --lib --edition --workspace --all-targets";
const VALUES: &[(&str, &str)] = &[
    ("--backend", "native native-o3 llvm rustc go rattle rattle-o3"),
    ("--codegen", "native native-o3 llvm rustc go rattle rattle-o3"),
    ("--explorer", "local mir"),
    ("--edition", "2015 2018 2021 2024"),
    ("--records", "rust cpp"),
    ("--abi", "rust cpp"),
];

fn flags(cmd: &str) -> String {
    let opts = match super::projects::alias(cmd) {
        "build" => format!(
            "{CARGO} {BUILD} --rattle-deps --lib --workspace --all-targets --jobs --profile"
        ),
        "run" => format!("{CARGO} {BUILD} --rattle-deps --on-host"),
        "check" => format!("{CARGO} {CHECK} --rattle-deps --model --variant --spec --gates --verdict --strict-vacuity --sarif --shards --shard --shard-dir"),
        "test" => format!("{CARGO} {CHECK} --quick --list --no-run --no-fail-fast --verdict --sarif"),
        "prove" => "--try --variant --model --spec --gates --verdict --check --certificate --fresh --compare --receipt --json --brief --sarif".into(),
        "lint" => "--prod --json --brief".into(),
        "opt-report" => "--pfacts --strict --json --brief".into(),
        "coverage" => "--coverage --jobs --results --spec --variant --fresh --json --brief".into(),
        "digest" => "--json --brief".into(),
        "lock" => "--check --embed --output --json".into(),
        "certificate" => "--export --receipt".into(),
        "z3" => "-in -model".into(),
        "bisect" => "--prove --check --bad --variant --model --spec --json".into(),
        "validate-arm64" => "--relink --mir-expectations --strict-symbol --expect-text-sha256 --require-dmb-ish --require-svc --weak --allow-rattle-runtime --allow-traps --allow-indirect-br --receipt --json".into(),
        "validate-win64" => "--allow-traps --require-mfence-or-lock --expect-text-sha256 --json".into(),
        "sim" => "--seed --seeds --steps --fine --model --spec --variant --fault --write-trace".into(),
        "replay" => "--trace --spec --project --variant --json --brief".into(),
        "locks" => "--plan --trace --header --json --brief".into(),
        "host" => "--header --locks-include".into(),
        "trace" => "check --json --brief".into(),
        "downstream" => "--gates --pinned --local --json --brief".into(),
        "new" | "init" => "--rattle --model --go --lib --bin --edition --name --vcs --offline".into(),
        "audit" => "--variant --model --max-states --memory-mb --json --brief --verbose".into(),
        "demo" => "--source --trace".into(),
        "emit" => "--go --model --variant --output --functions --tests --prefix --records --abi --namespace --prod --enum --check".into(),
        "plan" => "--prove --bind --trace --json".into(),
        "doctor" => "--backend --probe --json".into(),
        "toolchain" => "--version --url --archive --sha256 --target --prefix --force".into(),
        "example" => "--path --output".into(),
        _ => return "--help".into(),
    };
    format!("--help {opts}")
}

fn positional(cmd: &str) -> String {
    match cmd {
        "help" => format!("{} backends", names()),
        "cargo" => {
            "build check test run fmt clippy doc bench clean tree new init add remove metadata"
                .into()
        }
        "example" => EXAMPLES.into(),
        "toolchain" => "install status path".into(),
        "completions" => SHELLS.into(),
        _ => String::new(),
    }
}

fn render(template: &str, powershell: bool) -> String {
    let mut options = String::new();
    let mut values = String::new();
    let mut args = String::new();
    let item = |key: &str, words: &str| {
        if powershell {
            format!("      '{key}' {{ '{words}' }}\n")
        } else {
            format!("      {key}) choices='{words}' ;;\n")
        }
    };
    for command in spellings() {
        options.push_str(&item(command, &flags(command)));
        let words = positional(command);
        if !words.is_empty() {
            args.push_str(&item(command, &words));
        }
    }
    for (flag, words) in VALUES {
        values.push_str(&item(flag, words));
    }
    template
        .replace("@COMMANDS@", &names())
        .replace("@FLAGS@", options.trim_end())
        .replace("@ARGS@", args.trim_end())
        .replace("@VALUES@", values.trim_end())
}

fn fish() -> String {
    let mut out = String::from(include_str!("danger.fish"));
    writeln!(
        out,
        "complete -c danger -n __danger_command -f -a '{}'",
        names()
    )
    .unwrap();
    for cmd in spellings() {
        let condition = format!("__danger_command {cmd}");
        let args = positional(cmd);
        if !args.is_empty() {
            writeln!(out, "complete -c danger -n '{condition}' -f -a '{args}'").unwrap();
        }
        for flag in flags(cmd).split_whitespace() {
            write!(out, "complete -c danger -n '{condition}' -l {}", &flag[2..]).unwrap();
            if let Some((_, words)) = VALUES.iter().find(|(f, _)| *f == flag) {
                write!(out, " -x -a '{words}'").unwrap();
            } else if matches!(flag, "--output" | "--manifest-path" | "--target-dir") {
                out.push_str(" -r -F");
            }
            out.push('\n');
        }
    }
    out
}

pub(super) fn run(args: &[OsString]) -> Result<(), String> {
    let shell = match args {
        [arg] => arg.to_str(),
        _ => None,
    };
    let script = match shell {
        Some("bash") => render(include_str!("danger.bash"), false),
        Some("zsh") => render(include_str!("_danger"), false),
        Some("fish") => fish(),
        Some("powershell" | "pwsh") => render(include_str!("danger.ps1"), true),
        _ => {
            return Err(format!(
                "choose a shell with `danger completions <SHELL>`. Supported shells: {SHELLS}."
            ))
        }
    };
    print!("{script}");
    Ok(())
}
