// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What elaboration holds at once is in proportion to a chain of waiting comparisons, not to its
//! square. In a chain each comparison waits for a blank (`_`, a metavariable), and its
//! re-run solves the next one's blank, so the re-runs nest as deep as the chain is long, under as
//! many `let`s. A list as long as the context, kept in each postponed comparison or held by whatever
//! wakes what waited, then costs the square of the chain's length in memory.
//! (No cap on level metavariables bounds that nest, and no chain through
//! the level solver has been written: that one is not measured.) Each chain is checked in a process of its own, whose
//! high-water mark of resident memory is then the chain's. The mark is read from `/proc`, so this is
//! a test on Linux alone.
#![cfg(target_os = "linux")]

/// A chain, as templates in which `#` stands for a link's number k and `@` for k + 1.
struct Chain {
    /// where the re-runs are woken
    name: &'static str,
    /// the shorter of the two lengths at which it is measured
    length: usize,
    /// the declarations after [`HEAD`], `test`'s signature, and its left-hand side
    head: &'static str,
    /// the `let`s: one of the first for each k up to n + 1, then one of the second for each k up to n
    lets: [&'static str; 2],
    /// what stands round the items
    round: [&'static str; 2],
    /// the items: the links, for each k up to n; what sets the chain off; what settles the blanks
    /// that are left, for each k up to n, and for n + 1
    items: [&'static [&'static str]; 4],
}

const HEAD: &str = "data B : Type 0 where\n  tt ff : B\n\ndata N : Type 0 where\n  ze : N\n\n\
    data Eq (A : Type 0) (x : A) : A → Type 0 where\n  rfl : Eq A x x\n\n\
    data Q (b : B) : Type 0 where\n  mk : Q b\n\n";

/// For the chains whose link k has two comparisons. `selW a# … ≡ …` is stuck on blank `a#`, and its
/// re-run does something to blank `h#`. That wakes `a@ ≡ w (h# (g y))`, which waited for `h#` and now
/// solves `a@`.
const W: &str = "data W : Type 0 where\n  w : B → W\n\nabbrev selW : W → B → B\nselW (w b) x = x\n\n\
    abbrev test : (needW : (a : W) (c d : B) → Eq B (selW a c) d → N) (eqW : (a b : W) → Eq W a b → N)\n  \
    (eqB : (c d : B) → Eq B c d → N) (g : B → B) (forget : (b : B) → Q b → B)\n  \
    (lam : (B → N) → N) (two : N → N → N) → N\ntest needW eqW eqB g forget lam two = ";

const CHAINS: [Chain; 5] = [
    // `sel c# c@ ≡ tt` is stuck on blank `c#`, and its re-run solves `c@`
    Chain {
        name: "at the end of a solve",
        length: 4096,
        head: "abbrev sel : B → B → B\nsel tt x = x\nsel ff x = x\n\n\
            abbrev test : (need : (a c : B) → Eq B (sel a c) tt → N)\n  \
            (isQ : (b : B) → Q b → N) (q : Q tt) (two : N → N → N) → N\ntest need isQ q two = ",
        lets: ["let c# : B = _ in ", ""],
        round: ["", ""],
        items: [&["need c# c@ rfl"], &["isQ c1 q"], &[], &[]],
    },
    // the re-run is `g (h# y) ≡ m#`, and y is not in `m#`'s scope: `h#` is pruned
    Chain {
        name: "after a round of prunings",
        length: 2048,
        head: W,
        lets: [
            "let a# : W = _ in let m# : B = _ in ",
            "let h# : B → B = λ z. _ in ",
        ],
        round: ["lam (λ y. ", ")"],
        items: [
            &["needW a# (g (h# y)) m# rfl", "eqW a@ (w (h# (g y))) rfl"],
            &["eqW a1 (w tt) rfl"],
            &["eqB m# (g tt) rfl"],
            &["eqB m# tt rfl"],
        ],
    },
    // as the last, but a second pruning, of `r#`, is refused: its type would name what is dropped
    Chain {
        name: "after a pruning that is refused",
        length: 2048,
        head: W,
        lets: [
            "let a# : W = _ in let m# : B = _ in ",
            "let h# : B → B = λ z. _ in let r# : (z : B) → Q (h# z) = λ z. _ in ",
        ],
        round: ["lam (λ y. ", ")"],
        items: [
            &[
                "needW a# (forget (h# y) (r# y)) m# rfl",
                "eqW a@ (w (h# (g y))) rfl",
            ],
            &["eqW a1 (w tt) rfl"],
            &["eqB m# (forget tt mk) rfl"],
            &["eqB m# tt rfl"],
        ],
    },
    // the re-run is `h# y ≡ h# v`: one blank at two spines, pruned where they differ
    Chain {
        name: "after two spines are intersected",
        length: 2048,
        head: W,
        lets: ["let a# : W = _ in ", "let h# : B → B = λ z. _ in "],
        round: ["lam (λ y. lam (λ v. ", "))"],
        items: [
            &["needW a# (h# y) (h# v) rfl", "eqW a@ (w (h# (g y))) rfl"],
            &["eqW a1 (w tt) rfl"],
            &["eqB (h# tt) tt rfl"],
            &[],
        ],
    },
    // as [`W`], with U, a record type that has no fields, in B's place. The re-run is `h# y ≡ e` at U:
    // `h#` is split into its fields
    Chain {
        name: "after a blank is split into its fields",
        length: 2048,
        head: "record U : Type 0 where\n\ndata W : Type 0 where\n  wu : U → W\n\n\
            abbrev selW : W → W → W\nselW (wu b) x = x\n\n\
            abbrev test : (needW : (a c d : W) → Eq W (selW a c) d → N) (eqW : (a b : W) → Eq W a b → N)\n  \
            (g : B → B) (e : U) (lam : (B → N) → N) (two : N → N → N) → N\n\
            test needW eqW g e lam two = ",
        lets: ["let a# : W = _ in ", "let h# : B → U = λ z. _ in "],
        round: ["lam (λ y. ", ")"],
        items: [
            &[
                "needW a# (wu (h# y)) (wu e) rfl",
                "eqW a@ (wu (h# (g y))) rfl",
            ],
            &["eqW a1 (wu e) rfl"],
            &[],
            &[],
        ],
    },
];

impl Chain {
    fn text(&self, n: usize) -> String {
        let at = |t: &str, k: usize| {
            t.replace('#', &k.to_string())
                .replace('@', &(k + 1).to_string())
        };
        let each = |t: &[&str], ks: std::ops::RangeInclusive<usize>| -> Vec<String> {
            ks.flat_map(|k| t.iter().map(move |t| at(t, k))).collect()
        };
        let [first, second] = self.lets;
        let lets = [each(&[first], 1..=n + 1), each(&[second], 1..=n)].concat();
        let [links, sets_off, rest, last] = self.items;
        let items = [
            each(links, 1..=n),
            each(sets_off, 1..=1),
            each(rest, 1..=n),
            each(last, n + 1..=n + 1),
        ]
        .concat();
        // `two (i₁) (two (i₂) (… iₙ))`
        let (last, before) = items.split_last().expect("an item");
        let open: String = before.iter().map(|i| format!("(two ({i}) ")).collect();
        let [left, right] = self.round;
        let close = ")".repeat(before.len());
        format!(
            "{HEAD}{}{}{left}{open}({last}){close}{right}\n",
            self.head,
            lets.concat()
        )
    }
}

/// Not a test by itself: the process that [`high_water`] starts. It checks the chain that the
/// environment names, as NUMBER:LENGTH, and prints its own peak resident set. Run otherwise, it
/// does nothing.
#[test]
#[ignore = "the test below runs it, in a process of its own"]
fn one_chain() {
    let Ok(which) = std::env::var("ANTT_CHAIN") else {
        return;
    };
    let (chain, n) = which.split_once(':').expect("ANTT_CHAIN is NUMBER:LENGTH");
    let chain = &CHAINS[chain.parse::<usize>().expect("ANTT_CHAIN is NUMBER:LENGTH")];
    let text = chain.text(n.parse().expect("ANTT_CHAIN is NUMBER:LENGTH"));
    // (each link's `rfl` waits for its type, and what stands for it costs a step for each entry of the context, spec §5.3: the square of
    // the chain in steps, past the default limit at these lengths. This test is of memory)
    let ok = antt_terms::with_large_stack(move |stack| {
        let limits = antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED)
            .with_max_steps(1_000_000_000)
            .with_stack(stack);
        let opts = antt_elab::session::CheckOptions::under(limits);
        antt_elab::session::check_file_with(&text, opts).accepted()
    });
    assert!(
        ok,
        "antt refused the chain woken {} at length {n}",
        chain.name
    );
    let status = std::fs::read_to_string("/proc/self/status").expect("/proc/self/status is read");
    let peak = status.lines().find(|l| l.starts_with("VmHWM:"));
    println!("\n{}", peak.expect("/proc/self/status has a line VmHWM"));
}

/// The peak resident set, in kB, of a process that checks `CHAINS[chain]` at length `n`.
fn high_water(chain: usize, n: usize) -> f64 {
    let out = std::process::Command::new(std::env::current_exe().expect("this binary"))
        .args(["--exact", "one_chain", "--ignored", "--nocapture"])
        .env("ANTT_CHAIN", format!("{chain}:{n}"))
        // (under it glibc writes over every block that it hands out, so room that a growing list has
        // reserved and never used counts as resident)
        .env_remove("MALLOC_PERTURB_")
        .output()
        .expect("the process starts");
    let said = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "the process that checks chain {chain} at length {n} ended with {}:\n{said}\n{}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    let peak = said.lines().find_map(|l| l.strip_prefix("VmHWM:"));
    let kb = peak.and_then(|p| p.split_whitespace().next());
    kb.and_then(|kb| kb.parse().ok())
        .expect("the process prints VmHWM: and a number of kB")
}

#[test]
fn twice_the_chain_holds_about_twice_the_memory() {
    let mut over = Vec::new();
    for (
        i,
        Chain {
            name, length: n, ..
        },
    ) in CHAINS.iter().enumerate()
    {
        let (one, two) = (high_water(i, *n), high_water(i, 2 * n));
        let found = format!("woken {name}: {one} kB at {n}, {two} kB at {}", 2 * n);
        println!("{found}: x{:.2}", two / one);
        // (in proportion, twice the chain is under twice the memory: a process holds more than its chain)
        if two >= 2.1 * one {
            over.push(found);
        }
    }
    assert!(
        over.is_empty(),
        "Peak memory grew 2.1 times or more when a chain of waiting comparisons doubled. Something as \
         long as the context is kept in each postponed comparison, or held while what waited is \
         woken: {over:#?}"
    );
}
