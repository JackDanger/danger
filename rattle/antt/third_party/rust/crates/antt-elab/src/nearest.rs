// Copyright (c) 2024-2025 Lean FRO, LLC. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: David Thrane Christiansen
// Modified by Anthropic, 2026-12-15

//! "Did you mean …?": the one name among those at hand that is nearest to a name that is not in scope. And, where none is near, the names that begin alike.
//!
//! Nearness is an edit distance ([`Near`]), bounded by the length of the name ([`most_edits`]). A candidate is given only if it is STRICTLY nearer than every
//! other. In a library the names of different things often differ by one character, `foldr` and `foldl`, `Ico` and `Icc`, so a name that is not at hand
//! may draw its sibling: the record has the figures, and a test here holds the measure to them.

use antt_text::atoms;

/// How near a name at hand is to the name that was wanted. The less the nearer: fewer edits first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) struct Near {
    /// how many [`edits`] lie between the two, however each is joined and cased ([`Read::folded`])
    pub(crate) edits: usize,
    /// the two are joined or cased differently as well: more edits lie between them as they are written
    pub(crate) rejoined: bool,
}

impl Near {
    /// The two differ only in that one has a hole where the other has a `_`: `pick◌k` and `pick_k`.
    pub(crate) const SAME_CHARACTERS: Near = Near {
        edits: 0,
        rejoined: false,
    };
}

/// How many edits away the name that was written, of `length` characters once folded, may be from what was meant by it: a third of them, but none under
/// four characters (such a name is what an author calls a variable: `not` is not `no`), and two at most. It goes by that name's length alone: `abcd`
/// draws `abc`, and `abc` does not draw `abcd`.
fn most_edits(length: usize) -> usize {
    match length {
        0..=3 => 0,
        4..=5 => 1,
        _ => 2,
    }
}

/// What joins the parts of a name.
const JOINTS: [char; 3] = ['-', '_', '·'];

/// A name as the measure reads it.
struct Read<'n> {
    name: &'n str,
    /// its characters, with a `_` for each hole
    characters: Vec<char>,
    /// its characters in lower case, without the joints between them: `addcomm` of `add-comm`, `add_comm`, `addComm` and `Add·Comm`. A joint at
    /// either end of a name says something, and stays: `-pos`. A `′` is read as `'`
    folded: Vec<char>,
}

impl Read<'_> {
    fn of(name: &str) -> Read<'_> {
        let characters: Vec<char> = name.replace(atoms::HOLE, "_").chars().collect();
        let folded = folding(name).collect();
        Read {
            name,
            characters,
            folded,
        }
    }
}

/// [`Read::folded`], one character at a time.
fn folding(name: &str) -> impl Iterator<Item = char> {
    let at_an_end = move |at: usize, c: char| at == 0 || at + c.len_utf8() == name.len();
    (name.char_indices())
        .map(move |(at, c)| (at_an_end(at, c), if c == atoms::HOLE { '_' } else { c }))
        .filter(|(at_an_end, c)| *at_an_end || !JOINTS.contains(c))
        .flat_map(|(_, c)| c.to_lowercase())
        .map(|c| if c == '′' { '\'' } else { c })
}

/// How many edits turn `a` into `b`, if at most `most` do. An edit puts a character in, leaves one out, changes one, or swaps two neighbors, and
/// nothing is edited twice: the restricted Damerau–Levenshtein distance. It fills the usual table row by row, but only as far from the diagonal as
/// `most` edits can lead, and stops at a row that is past `most` everywhere. No later row comes back under it, not even by a swap, which reads the row
/// before the last: to leave one character out takes the cell that the swap reads into the row between at the same cost.
fn edits(a: &[char], b: &[char], most: usize) -> Option<usize> {
    if a.len().abs_diff(b.len()) > most {
        return None;
    }
    // (every number past `most` is kept as this one)
    let past = most + 1;
    // The rows for one character of `a` fewer and for two fewer. `last[j]`: the edits from that much of `a` to the first `j` characters of `b`.
    let mut last: Vec<usize> = (0..=b.len()).map(|j| j.min(past)).collect();
    let (mut before, mut row) = (vec![past; b.len() + 1], vec![past; b.len() + 1]);
    for i in 1..=a.len() {
        row.fill(past);
        row[0] = i.min(past);
        for j in i.saturating_sub(most).max(1)..=(i + most).min(b.len()) {
            let mut least = (last[j - 1] + usize::from(a[i - 1] != b[j - 1]))
                .min(last[j] + 1)
                .min(row[j - 1] + 1);
            if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                least = least.min(before[j - 2] + 1);
            }
            row[j] = least.min(past);
        }
        if row.iter().all(|&n| n == past) {
            return None;
        }
        // (each row moves up by one; the oldest is written over next)
        std::mem::swap(&mut before, &mut last);
        std::mem::swap(&mut last, &mut row);
    }
    Some(last[b.len()]).filter(|&n| n <= most)
}

/// How near `candidate` is to `wanted`; `None`: more than `most` edits away, or not to be offered. A name is not near itself. An operator is offered
/// only for a `_` in place of a hole: its name is not what a use of it writes, and where a name is one symbol between holes, each is one edit from
/// every other.
fn how_near(wanted: &Read<'_>, candidate: &str, most: usize) -> Option<Near> {
    if wanted.name == candidate {
        return None;
    }
    if folding(candidate).count().abs_diff(wanted.folded.len()) > most {
        return None;
    }
    let candidate = Read::of(candidate);
    if atoms::has_a_hole(candidate.name) && candidate.characters != wanted.characters {
        return None;
    }
    let edits = edits(&wanted.folded, &candidate.folded, most)?;
    let rejoined = self::edits(&wanted.characters, &candidate.characters, edits).is_none();
    Some(Near { edits, rejoined })
}

/// `name` in lower case, without the joints inside it ([`Read::folded`]).
pub(crate) fn folded(name: &str) -> String {
    folding(name).collect()
}

/// Whether `a` and `b` are at most one edit apart as written. Unlike [`nearest`], this counts a change of case or of a `-`, `_` or `·`.
pub(crate) fn one_edit(a: &str, b: &str) -> bool {
    let [a, b] = [a, b].map(|it| it.chars().collect::<Vec<_>>());
    edits(&a, &b, 1).is_some()
}

/// The one of `candidates` that is nearest to `wanted`, with how near it is and what came with it, if one is strictly nearest. The same spelling met twice
/// counts once: the first. One pass, in which a candidate that is found lowers the bound for those after it.
pub(crate) fn nearest<'a, T>(
    wanted: &str,
    candidates: impl Iterator<Item = (&'a str, T)>,
) -> Option<(Near, &'a str, T)> {
    let wanted = Read::of(wanted);
    let mut most = most_edits(wanted.folded.len());
    let (mut best, mut tied): (Option<(Near, &'a str, T)>, bool) = (None, false);
    for (candidate, with) in candidates {
        let Some(near) = how_near(&wanted, candidate, most) else {
            continue;
        };
        match &best {
            Some((_, same, _)) if *same == candidate => {}
            Some((least, ..)) if near > *least => {}
            Some((least, ..)) if near == *least => tied = true,
            _ => {
                (best, tied) = (Some((near, candidate, with)), false);
                most = near.edits;
            }
        }
    }
    best.filter(|_| !tied)
}

/// Those of `candidates` that begin with the same four characters as `wanted`, or more, however each is joined and cased: the most alike first, eight at most, each spelling once.
pub(crate) fn beginning_alike<'a>(
    wanted: &str,
    candidates: impl Iterator<Item = &'a str>,
) -> Vec<&'a str> {
    let wanted = Read::of(wanted).folded;
    let shared = |name| {
        (folding(name).zip(&wanted))
            .take_while(|(a, b)| a == *b)
            .count()
    };
    let mut alike: Vec<_> = (candidates.map(|name| (std::cmp::Reverse(shared(name)), name)))
        .filter(|(shared, _)| shared.0 >= 4)
        .collect();
    alike.sort();
    alike.dedup();
    alike.into_iter().take(8).map(|(_, name)| name).collect()
}

#[cfg(test)]
mod tests {
    use super::Near;

    fn nearest<'a>(wanted: &str, candidates: &[&'a str]) -> Option<&'a str> {
        super::nearest(wanted, candidates.iter().map(|c| (*c, ()))).map(|(_, name, ())| name)
    }

    /// How near the one candidate is: its edits, and whether it is otherwise joined or cased as well.
    fn near(wanted: &str, candidate: &str) -> Option<(usize, bool)> {
        super::nearest(wanted, [(candidate, ())].into_iter())
            .map(|(near, ..)| (near.edits, near.rejoined))
    }

    /// The parts of a name, in lower case: cut at a joint, and before a capital of the Latin alphabet that follows a small letter.
    fn parts(name: &str) -> Vec<String> {
        let (mut all, mut part, mut small) = (Vec::new(), String::new(), false);
        for c in name.chars() {
            let joint = super::JOINTS.contains(&c);
            if (joint || (small && c.is_ascii_uppercase())) && !part.is_empty() {
                all.push(std::mem::take(&mut part));
            }
            if !joint {
                part.extend(c.to_lowercase());
            }
            small = c.is_lowercase();
        }
        if !part.is_empty() {
            all.push(part);
        }
        all
    }

    /// A hole for a `_`, or a `_` for a hole, is nearest of all: however short the name is, and whichever of
    /// the two has the hole. It is the one way in which an operator is offered.
    #[test]
    fn the_same_characters_otherwise_cut_are_nearest_of_all() {
        let same = Some((Near::SAME_CHARACTERS.edits, Near::SAME_CHARACTERS.rejoined));
        for (wanted, at_hand) in [
            ("pick◌k", "pick_k"),
            ("a◌b", "a_b"),
            ("max_len", "max◌len"),
            ("_+_", "◌+◌"),
        ] {
            assert_eq!(near(wanted, at_hand), same, "{wanted}");
        }
        let at_hand = ["pickK", "pick-k", "pick◌j", "pick_k"];
        assert_eq!(nearest("pick◌k", &at_hand), Some("pick_k"));
        // (an atom that holds a `_` is a name like any other: it is offered for another joining, and for a slip)
        assert_eq!(near("pickK", "pick_k"), Some((0, true)));
        assert_eq!(near("pick◌j", "pick_k"), Some((1, false)));
        assert_eq!(near("pick_j", "pick_k"), Some((1, false)));
        // (an operator is not)
        for (wanted, operator) in [
            ("ifThen", "if◌then"),
            ("if-then", "if◌then"),
            ("pick◌j", "pick◌k"),
            ("◌++◌", "◌+◌"),
            ("_++_", "◌+◌"),
        ] {
            assert_eq!(near(wanted, operator), None, "{wanted}");
        }
    }

    #[test]
    fn another_way_of_joining_the_same_letters_is_nearest_of_all() {
        for wanted in [
            "add_comm",
            "addComm",
            "Add-Comm",
            "add·comm",
            "addcomm",
            "ADD-COMM",
        ] {
            let at_hand = ["add-comm", "add-com", "mul-comm", "add-cmom"];
            assert_eq!(nearest(wanted, &at_hand), Some("add-comm"), "{wanted}");
        }
        assert_eq!(nearest("IsSet", &["is-set", "is-prop"]), Some("is-set"));
        assert_eq!(nearest("Path", &["path"]), Some("path"));
        // (however short the name is: this takes no edit)
        assert_eq!(near("Suc", "suc"), Some((0, true)));
        assert_eq!(nearest("J′", &["J", "J'"]), Some("J'"));
    }

    #[test]
    fn a_name_is_near_by_its_edits() {
        // (changed, left out, put in, swapped)
        assert_eq!(
            nearest("le-trens", &["le-trans", "le-refl"]),
            Some("le-trans")
        );
        assert_eq!(nearest("le-trns", &["le-trans"]), Some("le-trans"));
        assert_eq!(nearest("le-traans", &["le-trans"]), Some("le-trans"));
        // (a doubled letter at either end leaves the ends as they are)
        assert_eq!(nearest("le-transs", &["le-trans"]), Some("le-trans"));
        assert_eq!(nearest("le-ttrans", &["le-trans"]), Some("le-trans"));
        assert_eq!(nearest("le-tarns", &["le-trans"]), Some("le-trans"));
        // (a swap may touch an end)
        assert_eq!(nearest("countre", &["counter"]), Some("counter"));
        assert_eq!(nearest("zreo", &["zero"]), Some("zero"));
        // (otherwise joined as well: that costs no edit, but the name that is joined as written is nearer)
        assert_eq!(near("leTrens", "le-trans"), Some((1, true)));
        assert_eq!(nearest("isGruop", &["IsGroup", "isGroup"]), Some("isGroup"));
        // (fewer edits are nearer, however the name is joined)
        assert_eq!(
            nearest("leTrens", &["leTrxnz", "le-trans"]),
            Some("le-trans")
        );
    }

    /// How many edits a name may be away goes by its length, joints aside: none under four characters, one at four and five, two from six on.
    #[test]
    fn the_bound_grows_with_the_name() {
        for (wanted, at_hand, edits) in [
            ("not", "no", None),
            ("rec", "Dec", None),
            ("a-b", "a-c", None),
            ("zreo", "zero", Some(1)),
            ("zroe", "zero", None),
            ("foldr", "foldl", Some(1)),
            ("fodlr", "foldl", None),
            ("a-b-c-d", "a-b-c-e", Some(1)),
            ("append", "apennd", Some(2)),
            ("append", "apenne", None),
            ("exists-less-less", "exists-lass-lass", Some(2)),
            ("exists-less-less-less", "exists-lass-lass-lass", None),
        ] {
            assert_eq!(near(wanted, at_hand).map(|n| n.0), edits, "{wanted}");
        }
    }

    /// `edits` against the whole table, filled with no band and no early end: over every pair of words of up to four letters out of three, and of up
    /// to seven out of two, under each bound from none to three.
    #[test]
    fn the_banded_table_agrees_with_the_whole_one() {
        fn whole(a: &[char], b: &[char]) -> usize {
            let mut d = vec![vec![0; b.len() + 1]; a.len() + 1];
            for i in 0..=a.len() {
                for j in 0..=b.len() {
                    d[i][j] = match (i, j) {
                        (0, _) => j,
                        (_, 0) => i,
                        _ => {
                            let changed = d[i - 1][j - 1] + usize::from(a[i - 1] != b[j - 1]);
                            let swapped =
                                (i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1])
                                    .then(|| d[i - 2][j - 2] + 1);
                            let least = changed.min(d[i - 1][j] + 1).min(d[i][j - 1] + 1);
                            least.min(swapped.unwrap_or(least))
                        }
                    };
                }
            }
            d[a.len()][b.len()]
        }
        fn words(letters: &[char], longest: usize) -> Vec<Vec<char>> {
            let (mut all, mut from) = (vec![Vec::new()], 0);
            for _ in 0..longest {
                let so_far = all.len();
                for k in from..so_far {
                    for &c in letters {
                        let mut longer = all[k].clone();
                        longer.push(c);
                        all.push(longer);
                    }
                }
                from = so_far;
            }
            all
        }
        assert_eq!(whole(&['a', 'b'], &['b', 'a']), 1);
        // (nothing is edited twice: to swap and then put a letter between the two is not two edits)
        assert_eq!(whole(&['c', 'a'], &['a', 'b', 'c']), 3);
        for words in [words(&['a', 'b', 'c'], 4), words(&['a', 'b'], 7)] {
            for a in &words {
                for b in &words {
                    let truly = whole(a, b);
                    for most in 0..=3 {
                        let expected = Some(truly).filter(|&n| n <= most);
                        assert_eq!(super::edits(a, b, most), expected, "{a:?} {b:?} {most}");
                    }
                }
            }
        }
    }

    /// Each pair is of two different things in antt's libraries or ports, or is like such a pair. An edit distance cannot tell a sibling from a slip: whoever
    /// writes the one where only the other is at hand is asked whether the other was meant.
    #[test]
    fn a_sibling_is_near() {
        for (wanted, at_hand, edits) in [
            // (a short part)
            ("inf-lt-right", "inf-le-right", 1),
            ("Set·Iio-bot", "Set·Ico-bot", 1),
            ("Finset·Iio-nonempty", "Finset·Ioi-nonempty", 1),
            // (the letter at either end of a part)
            ("foldr", "foldl", 1),
            ("Learns", "Learnt", 1),
            ("Equiv·plift", "Equiv·ulift", 1),
            ("zpow-two", "pow-two", 1),
            ("smul-ite", "smul-dite", 1),
            ("Path", "PathP", 1),
            ("Fin·prod-cons", "Fin·prod-const", 1),
            // (a digit, a prime, a raised letter, a symbol)
            ("lemma3", "lemma2", 1),
            ("line2'", "line1'", 1),
            ("max-def'", "max-def", 1),
            ("IsNilpotent", "IsNilpotentᵐ", 1),
            ("ΣPathP≃PathPΣ", "ΣPathP≡PathPΣ", 1),
            // (a joint at an end is a character)
            ("-pos", "pos", 1),
            ("·sucℤ", "sucℤ", 1),
            // (two edits)
            ("le-lt-trans", "lt-le-trans", 2),
            ("le-ttranss", "le-trans", 2),
            ("minimal-iff", "maximal-iff", 2),
        ] {
            assert_eq!(near(wanted, at_hand), Some((edits, false)), "{wanted}");
        }
        // (the same parts in another order; nothing alike)
        assert_eq!(near("zero-add", "add-zero"), None);
        assert_eq!(near("le-trans", "lt-irrefl"), None);
    }

    #[test]
    fn what_is_short_or_tied_gets_nothing() {
        // (too short to bear an edit: these are what an author calls a variable)
        for (wanted, at_hand) in [("x", "y"), ("n'", "n"), ("not", "no"), ("rec", "Dec")] {
            assert_eq!(nearest(wanted, &[at_hand]), None, "{wanted}");
        }
        // (two as near as each other)
        assert_eq!(nearest("le-trens", &["le-trans", "le-trins"]), None);
        assert_eq!(nearest("addComm", &["add-comm", "add·comm"]), None);
        // (a nearer one breaks a tie of farther ones; the same spelling twice is no tie)
        assert_eq!(
            nearest("leTrans", &["le-trens", "le-trins", "le-trans"]),
            Some("le-trans")
        );
        assert_eq!(
            nearest("le-trens", &["le-trans", "le-trans"]),
            Some("le-trans")
        );
        // (nothing at hand; and a name is not near itself)
        assert_eq!(nearest("le-trans", &[]), None);
        assert_eq!(nearest("le-trans", &["le-trans"]), None);
    }

    /// The names that each text of antt's libraries and ports declares, at whatever depth, and the modules that its `use` lines name. Read off the lines, roughly:
    /// a signature, a constructor or a field is a line that begins with a name, after its marks, and has a `:` next, or after a group of levels.
    fn modules() -> Vec<(String, Vec<String>, Vec<String>)> {
        fn texts(dir: &std::path::Path, all: &mut Vec<std::path::PathBuf>) {
            let mut entries: Vec<_> = (std::fs::read_dir(dir).expect("a folder"))
                .map(|e| e.expect("an entry").path())
                .collect();
            entries.sort();
            for path in entries {
                if path.is_dir() {
                    texts(&path, all);
                } else if path.extension().is_some_and(|e| e == "antt") {
                    all.push(path);
                }
            }
        }
        let antt = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let mut all = Vec::new();
        for (library, root) in [
            ("std", "lib/src"),
            ("native", "lib/native/src"),
            ("collections", "port/collections/src"),
            ("cubical", "port/cubical/src"),
            ("seplogic", "port/seplogic/src"),
        ] {
            let (root, mut files) = (antt.join(root), Vec::new());
            texts(&root, &mut files);
            for file in files {
                let inside = file
                    .strip_prefix(&root)
                    .expect("under the root")
                    .with_extension("");
                let module = format!("{library}.{}", inside.to_string_lossy().replace('/', "."));
                let (mut names, mut uses) = (Vec::new(), Vec::new());
                // (with its long lines unbroken, so that a line begins with a name only where a declaration does)
                let text = std::fs::read_to_string(&file).expect("a text");
                let text = antt_terms::with_large_stack(move |stack| {
                    let (plugins, width) = (Default::default(), usize::MAX / 2);
                    crate::fmt::format_among(&text, stack, &plugins, &[], width)
                });
                for line in text.expect("it parses").lines() {
                    let mut words = line.split_whitespace().peekable();
                    while words
                        .next_if(|w| matches!(*w, "abbrev" | "pub" | "unfoldable"))
                        .is_some()
                    {}
                    match (words.next(), words.next()) {
                        (Some("use" | "from"), Some(path)) => {
                            uses.push(path.split(".{").next().expect("a first piece").to_string());
                        }
                        (Some("data" | "record"), Some(name)) => names.push(name.to_string()),
                        (Some(name), Some(next)) if next == ":" || next.starts_with('{') => {
                            names.push(name.to_string());
                        }
                        _ => {}
                    }
                }
                names.retain(|n| {
                    !n.contains([antt_text::atoms::HOLE, '(', ')', '{', '}'])
                        && !n.starts_with("--")
                });
                all.push((module, names, uses));
            }
        }
        all
    }

    /// THE MEASURE, HELD TO REAL NAMES. Whoever changes the measure sees here what the change does. A scope is a text's own names and those of the modules
    /// that its `use` lines name. About one name in fifteen is tried, in five ways:
    /// - *otherwise joined:* its parts joined by `-`. The right name should be given.
    /// - *one slip:* one letter put in, left out or changed, or two neighbors swapped, anywhere in it. The right name should be given.
    /// - *two slips:* the same, and then once more.
    /// - *absent:* the name itself, taken out of its scope, its siblings left there. Whatever is given is then the name of ANOTHER thing. This is the price of
    ///   an edit distance: such a name draws a sibling about one time in three. No name has a denser neighborhood than that, and the record has figures for
    ///   thinner ones.
    /// - *fresh:* a word that an author might call a variable and forget to bind. Nothing should be given. Only a word of four letters or more can draw
    ///   more than another casing of itself, so the figure goes by how many of the list are so long: eight of the twenty-four.
    ///
    /// Which names are tried, and how
    /// each is spoiled, goes by a hash of the name alone, so that a name added to a library moves the figures by its own weight and no more.
    #[test]
    fn the_measure_held_to_the_names_of_the_libraries() {
        let modules = modules();
        assert!(modules.len() > 400, "{} modules", modules.len());
        let by_name: std::collections::BTreeMap<&str, usize> = (modules.iter().enumerate())
            .map(|(k, m)| (m.0.as_str(), k))
            .collect();
        let found = |path: &str| by_name.get(path).copied();
        let scope = |k: usize| -> Vec<&str> {
            let used = modules[k].2.iter().filter_map(|u| found(u));
            let mut all: Vec<&str> = (std::iter::once(k).chain(used))
                .flat_map(|m| modules[m].1.iter().map(String::as_str))
                .collect();
            all.sort_unstable();
            all.dedup();
            all
        };
        // (FNV-1a)
        let hash = |name: &str| {
            (name.bytes()).fold(0xcbf2_9ce4_8422_2325_u64, |h, b| {
                (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3)
            })
        };
        const FRESH: [&str; 24] = [
            "acc", "rest", "tail", "hyp", "eq1", "lemma3", "aux", "helper", "step", "res", "rec",
            "val", "key", "lhs", "proof", "base", "idx", "len", "not", "sub", "sum", "map", "cons",
            "two",
        ];
        // (of each kind: how many were tried, how many got the right name, how many a wrong one)
        let (mut joined, mut slipped, mut twice) = ([0; 3], [0; 3], [0; 3]);
        let (mut absent, mut fresh) = ([0; 3], [0; 3]);
        // (one slip, chosen by `h`)
        let spoil = |word: &mut Vec<char>, h: u64| {
            let (kind, at) = (h % 4, (h / 4) as usize % word.len());
            let letter = (b'a' + (h / 400 % 26) as u8) as char;
            match kind {
                0 => word.insert(at, letter),
                1 => drop(word.remove(at)),
                2 => word[at] = letter,
                _ => {
                    let left = at.min(word.len() - 2);
                    word.swap(left, left + 1);
                }
            }
        };
        let count = |tally: &mut [usize; 3], scope: &[&str], wanted: &str, right: Option<&str>| {
            if scope.binary_search(&wanted).is_ok() {
                return;
            }
            tally[0] += 1;
            match nearest(wanted, scope) {
                Some(given) if Some(given) == right => tally[1] += 1,
                Some(_) => tally[2] += 1,
                None => {}
            }
        };
        for (k, module) in modules.iter().enumerate() {
            let tried: Vec<(&str, u64)> = (module.1.iter())
                .map(|name| (name.as_str(), hash(name)))
                .filter(|(name, h)| name.chars().count() >= 3 && h % 15 == 0)
                .collect();
            if tried.is_empty() {
                continue;
            }
            let scope = scope(k);
            for (name, h) in tried {
                let parts = parts(name);
                if parts.len() > 1 {
                    count(&mut joined, &scope, &parts.join("-"), Some(name));
                }
                let mut slip: Vec<char> = name.chars().collect();
                spoil(&mut slip, h / 15);
                count(
                    &mut slipped,
                    &scope,
                    &slip.iter().collect::<String>(),
                    Some(name),
                );
                spoil(&mut slip, h >> 32);
                count(
                    &mut twice,
                    &scope,
                    &slip.iter().collect::<String>(),
                    Some(name),
                );
                let without: Vec<&str> = scope.iter().copied().filter(|n| *n != name).collect();
                count(&mut absent, &without, name, None);
                count(
                    &mut fresh,
                    &scope,
                    FRESH[(h / 7) as usize % FRESH.len()],
                    None,
                );
            }
        }
        let percent = |n: usize, of: usize| 100.0 * n as f64 / of as f64;
        let figures = format!(
            "otherwise joined ({}): {:.1} right, {:.1} wrong; one slip ({}): {:.1} right, {:.1} wrong; two slips ({}): {:.1} right, {:.1} wrong; absent ({}): {:.1} draw a guess; fresh ({}): {:.1}",
            joined[0],
            percent(joined[1], joined[0]),
            percent(joined[2], joined[0]),
            slipped[0],
            percent(slipped[1], slipped[0]),
            percent(slipped[2], slipped[0]),
            twice[0],
            percent(twice[1], twice[0]),
            percent(twice[2], twice[0]),
            absent[0],
            percent(absent[2], absent[0]),
            fresh[0],
            percent(fresh[2], fresh[0]),
        );
        // (`cargo test … -- --nocapture` shows them)
        println!("{figures}");
        assert!(
            joined[0] > 550 && slipped[0] > 800 && twice[0] > 800,
            "{figures}"
        );
        assert!(absent[0] > 800 && fresh[0] > 650, "{figures}");
        assert!(
            percent(joined[1], joined[0]) >= 95.0 && percent(joined[2], joined[0]) <= 0.5,
            "{figures}"
        );
        assert!(
            percent(slipped[1], slipped[0]) >= 89.0 && percent(slipped[2], slipped[0]) <= 0.5,
            "{figures}"
        );

        assert!(
            percent(twice[1], twice[0]) >= 78.0 && percent(twice[2], twice[0]) <= 1.5,
            "{figures}"
        );
        assert!(percent(absent[2], absent[0]) <= 37.0, "{figures}");

        assert!(percent(fresh[2], fresh[0]) <= 8.0, "{figures}");
    }
}
