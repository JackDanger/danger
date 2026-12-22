// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! PRECISION of the per-declaration reuse rule (crate::incr::reuse): which
//! declaration groups a second check elaborates again — the cached-versus-fresh oracle
//! (incremental_oracle.rs) proves reuse SOUND but cannot see a group that re-elaborates
//! needlessly. Each case checks a file into a private cache, changes the text (or not), checks
//! again, and pins exactly which declarations the second check reports as NOT reused; the
//! cross-module cases copy the `incr` fixture library to a scratch directory, edit an IMPORTED
//! module there and check an importer twice. fixtures/surface/libraries/incr's README is the
//! table these cases pin. One case is of soundness, on an edit that the oracle's random ones do not
//! make: a name that moves between a `mod _` block and a clause's generated text.

mod common;

use antt_elab::session::{CheckOptions, Checked, check_path};
use std::path::{Path, PathBuf};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("antt root")
}

/// A cache directory of this test's own, removed when dropped.
struct Cache(PathBuf);
impl Cache {
    fn new(tag: &str) -> Cache {
        let dir =
            std::env::temp_dir().join(format!("antt-incr-precision-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        Cache(dir)
    }
    fn opts(&self) -> CheckOptions {
        CheckOptions {
            record_info: false,
            implicits_shown: false,
            no_advice: false,
            for_a_report: false,
            folds: None,
            heads: None,
            parts_of_the_goal: Vec::new(),
            whole_types: None,
            types_within: None,
            computed_types: false,
            normal_form_of: None,
            limits: antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED),
            allow_holes: false,
            natives: antt_terms::native::NativeSet::default(),
            cache: Some(antt_elab::session::Cache {
                dir: self.0.clone(),
                threads: 0,
            }),
            cache_below: Vec::new(),
            passes: Vec::new(),
            carry: None,
            item_encoder: Default::default(),
            axioms: Default::default(),
            session_wanted: true,
            by_statement: true,
            keeps_records: |_, _| true,
            keeps_files: |_| true,
            shows_goals: |_, _| true,
            lists_tactics: |_| false,
            interfaces: Default::default(),
            progress: None,
            places: None,
            kernel: None,
        }
    }
}
impl Drop for Cache {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The declarations of a check that were ELABORATED (not installed from a record), by name.
fn elaborated(c: &Checked) -> Vec<String> {
    c.decls
        .iter()
        .filter(|d| !d.reused)
        .map(|d| d.name.clone())
        .collect()
}

/// Check `file` with `text`, then with `text2`; what the second check elaborated.
fn second_check(tag: &str, file: &Path, text: &str, text2: &str) -> Vec<String> {
    let cache = Cache::new(tag);
    let a = check_path(file, text, cache.opts());
    assert!(
        a.stopped.is_none(),
        "{tag}: first check stopped: {:?}",
        a.stopped
    );
    assert!(
        a.decls.iter().all(|d| !d.reused),
        "{tag}: a cold check reused something"
    );
    let b = check_path(file, text2, cache.opts());
    assert!(
        b.stopped.is_none(),
        "{tag}: second check stopped: {:?}",
        b.stopped
    );
    elaborated(&b)
}

/// Every module of the `incr` fixture library and every sixth of antt's own lib/, checked twice unchanged:
/// the second check elaborates NOTHING — every kind of group (data, record, mutual,
/// where-bound, open, operator sections, module blocks) installs.
#[test]
fn an_unchanged_file_elaborates_nothing_the_second_time() {
    for (dir, every) in [("fixtures/surface/libraries/incr/src", 1), ("lib/src", 6)] {
        let mut files: Vec<PathBuf> = Vec::new();
        let mut stack = vec![root().join(dir)];
        while let Some(d) = stack.pop() {
            for e in std::fs::read_dir(&d).expect("dir") {
                let p = e.expect("entry").path();
                if p.is_dir() {
                    stack.push(p);
                } else if p.extension().is_some_and(|x| x == "antt") {
                    files.push(p);
                }
            }
        }
        files.sort();
        assert!(!files.is_empty(), "{dir} has modules");
        for f in files.into_iter().step_by(every) {
            let text = std::fs::read_to_string(&f).expect("module text");
            let tag = f.file_stem().unwrap().to_string_lossy().replace('.', "_");
            let again = second_check(&tag, &f, &text, &text);
            assert!(
                again.is_empty(),
                "{}: elaborated again on an unchanged text: {again:?}",
                f.display()
            );
        }
    }
}

/// Inside a `mod _` block, editing one member's BODY re-elaborates that member and the groups
/// that read its body — not its later siblings that only apply it (Blocks.antt: `alsoInBlock`
/// mentions `inBlock` but does not unfold it; `below` applies `alsoInBlock`).
#[test]
fn a_body_edit_inside_a_module_block_spares_the_siblings() {
    let f = root().join("fixtures/surface/libraries/incr/src/Blocks.antt");
    let text = std::fs::read_to_string(&f).expect("Blocks.antt");
    let text2 = text.replace("  inBlock = k + one", "  inBlock = one + k");
    assert_ne!(text, text2);
    assert_eq!(second_check("blocks", &f, &text, &text2), vec!["inBlock"]);
}

/// One import more spares every group that names nothing of it.
#[test]
fn an_import_more_spares_what_does_not_name_it() {
    let f = root().join("fixtures/surface/libraries/incr/src/Blocks.antt");
    let text = std::fs::read_to_string(&f).expect("Blocks.antt");
    let text = format!("use incr.Defs as one_more\n{text}");
    let text2 = format!("use incr.Does as more\n{text}\nabbrev new : Type 1\nnew = Type 0\n");
    assert_eq!(second_check("import", &f, &text, &text2), vec!["new"]);
}

/// What each report says of its group's record, for a file checked over a cache directory
/// (`DeclReport::record`; more cases are in antt-elab's src/tests/entry.rs).
#[test]
fn a_report_says_that_its_record_came_from_the_cache_directory() {
    use antt_elab::session::{RecordFrom, RecordUse};
    let f = root().join("fixtures/surface/libraries/incr/src/Blocks.antt");
    let text = std::fs::read_to_string(&f).expect("Blocks.antt");
    let text2 = text.replace("  inBlock = k + one", "  inBlock = one + k");
    let cache = Cache::new("record-use");
    let said = |c: &Checked| -> Vec<(String, RecordUse)> {
        assert!(c.stopped.is_none() && !c.decls.is_empty());
        (c.decls.iter())
            .map(|d| (d.name.clone(), d.record.clone()))
            .collect()
    };
    for (name, record) in said(&check_path(&f, &text, cache.opts())) {
        assert_eq!(record, RecordUse::NotFound { given: 0 }, "cold: {name}");
    }
    let from = RecordFrom::CacheDirectory;
    for (name, record) in said(&check_path(&f, &text2, cache.opts())) {
        match name.as_str() {
            // (the file has four groups)
            "inBlock" => assert_eq!(record, RecordUse::NotFound { given: 4 }),
            _ => assert_eq!(record, RecordUse::Installed { from }, "warm: {name}"),
        }
    }
    let no_cache = CheckOptions {
        cache: None,
        ..cache.opts()
    };
    for (name, record) in said(&check_path(&f, &text, no_cache)) {
        assert_eq!(record, RecordUse::NotAsked, "no cache: {name}");
    }
}

/// A comment added BETWEEN groups — here between two operators whose fixity lines stand
/// at the top of the file (lib/src/Path.antt's `◌∙◌` and `◌∙⁻¹◌`) — re-elaborates nothing:
/// a fixity line is hashed into each operator's key but is not part of its text.
#[test]
fn a_comment_between_groups_under_a_distant_fixity_line_spares_everything() {
    let f = root().join("lib/src/Path.antt");
    let text = std::fs::read_to_string(&f).expect("Path.antt");
    let anchor = "\nunfoldable pub ◌∙⁻¹◌ {ℓ} :";
    assert!(text.contains(anchor));
    let text2 = text.replace(
        anchor,
        "\n-- (a comment the precision test inserts)\nunfoldable pub ◌∙⁻¹◌ {ℓ} :",
    );
    assert_eq!(
        second_check("path", &f, &text, &text2),
        Vec::<String>::new()
    );
}

/// A comment INSIDE a declaration re-elaborates that declaration alone (its text is in its key).
#[test]
fn a_comment_inside_a_declaration_re_elaborates_only_it() {
    let f = root().join("lib/src/Path.antt");
    let text = std::fs::read_to_string(&f).expect("Path.antt");
    let anchor = "sym' {a = a} p = coe 0 1 (i. p i ≡ a) refl";
    assert!(text.contains(anchor));
    let text2 = text.replace(
        anchor,
        "sym' {a = a} p = -- inside\n  coe 0 1 (i. p i ≡ a) refl",
    );
    assert_eq!(second_check("inside", &f, &text, &text2), vec!["sym'"]);
}

/// A scratch copy of the `incr` fixture library, removed when dropped: for the cases that edit
/// an IMPORTED module between two checks of an importer.
struct Library(PathBuf);
impl Library {
    fn copy(tag: &str) -> Library {
        let dir = std::env::temp_dir().join(format!(
            "antt-incr-precision-lib-{tag}-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        fn cp(from: &Path, to: &Path) {
            std::fs::create_dir_all(to).expect("mkdir");
            for e in std::fs::read_dir(from).expect("dir") {
                let e = e.expect("entry");
                let (s, d) = (e.path(), to.join(e.file_name()));
                if s.is_dir() {
                    cp(&s, &d);
                } else {
                    std::fs::copy(&s, &d).expect("copy");
                }
            }
        }
        cp(&root().join("fixtures/surface/libraries/incr"), &dir);
        Library(dir)
    }
    fn module(&self, name: &str) -> PathBuf {
        self.0.join("src").join(format!("{name}.antt"))
    }
    fn text(&self, name: &str) -> String {
        std::fs::read_to_string(self.module(name)).expect("module text")
    }
}
impl Drop for Library {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Check module `importer` of a scratch copy of the library, then rewrite module `edited`'s file
/// with `edit` and check `importer` again (its own text unchanged): what the second check of
/// `importer` elaborated.
fn after_editing_an_import(
    tag: &str,
    importer: &str,
    edited: &str,
    edit: impl Fn(&str) -> String,
) -> Vec<String> {
    elaborated(&checked_after_editing_an_import(
        tag, importer, edited, edit,
    ))
}

/// [`after_editing_an_import`]'s second check itself.
fn checked_after_editing_an_import(
    tag: &str,
    importer: &str,
    edited: &str,
    edit: impl Fn(&str) -> String,
) -> Checked {
    let lib = Library::copy(tag);
    let cache = Cache::new(tag);
    let file = lib.module(importer);
    let text = lib.text(importer);
    let a = check_path(&file, &text, cache.opts());
    assert!(
        a.stopped.is_none(),
        "{tag}: first check stopped: {:?}",
        a.stopped
    );
    let before = lib.text(edited);
    let after = edit(&before);
    assert_ne!(before, after, "{tag}: the edit changed nothing");
    common::write(lib.module(edited), after).expect("write the edited import");
    let b = check_path(&file, &text, cache.opts());
    assert!(
        b.stopped.is_none(),
        "{tag}: second check stopped: {:?}",
        b.stopped
    );
    // the second check SAW the edit: the edited import was elaborated from its new source, not
    // loaded from the artifact the first check wrote
    let origin = &b
        .modules
        .iter()
        .find(|m| m.name == format!("incr.{edited}"))
        .unwrap_or_else(|| panic!("{tag}: {edited} is not among {importer}'s modules"))
        .origin;
    assert!(
        origin.taken_from_its_file().is_none(),
        "{tag}: the second check loaded {edited} from its artifact instead of its edited source"
    );
    b
}

/// A plain definition INSERTED above a `mod _` block re-elaborates nothing but itself: not
/// the block's members, not what applies them (Blocks.antt; README "a plain definition
/// inserted").
#[test]
fn a_definition_inserted_above_a_block_re_elaborates_only_itself() {
    let f = root().join("fixtures/surface/libraries/incr/src/Blocks.antt");
    let text = std::fs::read_to_string(&f).expect("Blocks.antt");
    let anchor = "\nmod _ (k : ℕ) where\n";
    assert!(text.contains(anchor));
    let text2 = text.replace(
        anchor,
        "\nabbrev extra : ℕ\nextra = suc one\n\nmod _ (k : ℕ) where\n",
    );
    assert_eq!(
        second_check("insert-blocks", &f, &text, &text2),
        vec!["extra"]
    );
}

/// The same above Recs.antt's block, whose members use `open`ed names: the `open`, `taxi`
/// and `originTaxi` are reused although `taxi`'s scoped form carries the `open` line's
/// token (the key's text extent does not reach back to it).
#[test]
fn a_definition_inserted_above_an_open_re_elaborates_only_itself() {
    let f = root().join("fixtures/surface/libraries/incr/src/Recs.antt");
    let text = std::fs::read_to_string(&f).expect("Recs.antt");
    let anchor = "\nmod _ (pt : Point) where\n";
    assert!(text.contains(anchor));
    let text2 = text.replace(
        anchor,
        "\nabbrev extra : ℕ\nextra = one + two\n\nmod _ (pt : Point) where\n",
    );
    assert_eq!(
        second_check("insert-recs", &f, &text, &text2),
        vec!["extra"]
    );
}

/// A `do` block stands for applications of `◌>>=◌` and `◌>>◌`, which no token of it spells
/// (Does.antt). An edit to the body of either re-elaborates the declaration that holds the block,
/// and the warm check refuses it as a fresh one does.
#[test]
fn a_do_block_depends_on_the_two_names_that_it_stands_for() {
    let f = root().join("fixtures/surface/libraries/incr/src/Does.antt");
    let text = std::fs::read_to_string(&f).expect("Does.antt");
    for (name, old, new) in [
        ("◌>>=◌", "◌>>=◌ m f = f m", "◌>>=◌ m f = f (suc m)"),
        ("◌>>◌", "◌>>◌ m n = n", "◌>>◌ m n = suc n"),
    ] {
        assert!(text.contains(old));
        let text2 = text.replace(old, new);
        let (warm_cache, fresh_cache) = (
            Cache::new(&format!("do-warm-{}", name.len())),
            Cache::new(&format!("do-fresh-{}", name.len())),
        );
        assert!(
            check_path(&f, &text, warm_cache.opts()).accepted(),
            "{name}"
        );
        let warm = check_path(&f, &text2, warm_cache.opts());
        let fresh = check_path(&f, &text2, fresh_cache.opts());
        let verdicts = |c: &Checked| -> Vec<(String, String)> {
            (c.decls.iter())
                .map(|d| (d.name.clone(), format!("{:?}", d.status)))
                .collect()
        };
        assert_eq!(verdicts(&warm), verdicts(&fresh), "{name}");
        assert!(
            !fresh.accepted(),
            "{name}: the edit was to make `ran` false"
        );
        assert_eq!(elaborated(&warm), vec![name, "ran"], "{name}");
    }
}

/// An item added to the list of a `from M use …` line that no declaration uses re-elaborates
/// nothing (Named.antt brings in `one` for nothing).
#[test]
fn an_item_added_to_a_use_line_re_elaborates_nothing() {
    let f = root().join("fixtures/surface/libraries/incr/src/Named.antt");
    let text = std::fs::read_to_string(&f).expect("Named.antt");
    let anchor = "from incr.Base use ℕ, two";
    assert!(text.contains(anchor));
    let text2 = text.replace(anchor, "from incr.Base use ℕ, one, two");
    assert_eq!(
        second_check("using-added", &f, &text, &text2),
        Vec::<String>::new()
    );
}

/// A refusal's SENTENCE states an item as the header lets it be written. The text writes
/// `Base.suc`. When a leaf comes that brings `suc`, a warm run says `suc`, as a fresh one would, and a declaration that states nothing of it is kept.
#[test]
fn a_leaf_that_comes_moves_the_name_that_a_sentence_states() {
    let f = root().join("fixtures/surface/libraries/incr/src/Prints.antt");
    let text = |leaves: &str| {
        format!(
            "from incr.Base use {leaves}\nuse incr.Base\n\nabbrev bad : ℕ\nbad = Base.suc\n\nabbrev fine : ℕ\nfine = Base.one\n"
        )
    };
    let said = |c: &Checked| {
        let bad = (c.decls.iter().find(|d| d.name == "bad")).expect("bad's report");
        bad.errors[0].message.finding().to_string()
    };
    let (before, after) = (text("ℕ"), text("ℕ, suc"));
    let cache = Cache::new("stated-in-a-sentence");
    let cold = check_path(&f, &before, cache.opts());
    assert!(
        said(&cold).starts_with("`Base.suc` is given 0 argument(s)"),
        "{}",
        said(&cold)
    );
    // (A refused declaration is elaborated anew in every run, also where nothing has changed. So a refusal's sentence is never a saved text, and
    // this test does not show that the sentence's read of the header is needed: a note of an admitted declaration would.)
    let unchanged = check_path(&f, &before, cache.opts());
    let bad = (unchanged.decls.iter().find(|d| d.name == "bad")).expect("bad's report");
    assert!(
        !bad.reused && said(&unchanged) == said(&cold),
        "{}",
        said(&unchanged)
    );
    let warm = check_path(&f, &after, cache.opts());
    assert!(
        said(&warm).starts_with("`suc` is given 0 argument(s)"),
        "{}",
        said(&warm)
    );
    let fine = (warm.decls.iter().find(|d| d.name == "fine")).expect("fine's report");
    assert!(fine.reused, "nothing of `fine` rests on that leaf");
}

/// A declaration whose REPORT prints an item of another module that it never writes, by the item's own name alone because the
/// header brings it: the note on `viaWhere`'s `search` shows the term found, `λ i. two`. When the header
/// no longer brings `two` under that name, that declaration is elaborated again, and its note writes it behind the qualifier, or by its new name. No
/// other declaration is. The same the other way: a leaf that is added re-elaborates what printed that item otherwise.
#[test]
fn a_use_line_that_no_longer_brings_a_name_re_elaborates_what_printed_it() {
    // (the text stands in for Prints.antt's: only the module's name is taken from the file)
    let f = root().join("fixtures/surface/libraries/incr/src/Prints.antt");
    let text = |leaves: &str, below: &str| {
        format!(
            "from incr.Base use {leaves}\nuse incr.Base\n\n\
             abbrev pt : Type 0\npt = Path ℕ Base.two Base.two\n\n\
             abbrev viaWhere : pt\nviaWhere = go\n  where\n    go : pt\n    go = search\n\n\
             abbrev other : ℕ\nother = aid\n  where\n    aid : ℕ\n    aid = search (Base.one)\n{below}"
        )
    };
    let line = |text: &str, tag: &str| {
        let cache = Cache::new(tag);
        let c = check_path(&f, text, cache.opts());
        let via = (c.decls.iter().find(|d| d.name == "viaWhere")).expect("viaWhere's report");
        let said = via.noted[0].words();
        let (_, found) = said.split_once("`λ i. ").expect("the term found");
        found.split_once('`').expect("its end").0.to_string()
    };
    let brings = text("ℕ, Path, Point, two", "");
    assert_eq!(line(&brings, "brought-premise"), "two");
    // (An `as` name is written too. `wo` is an end of the item's own name: the read's short answer, "by its own name alone", must not
    // take it for that.)
    for (tag, leaves, written) in [
        ("brought-removed", "ℕ, Path, Point", "Base.two"),
        ("brought-renamed", "ℕ, Path, Point, two as deux", "deux"),
        (
            "brought-renamed-to-its-end",
            "ℕ, Path, Point, two as wo",
            "wo",
        ),
    ] {
        let without = text(leaves, "");
        assert_eq!(
            second_check(tag, &f, &brings, &without),
            vec!["viaWhere"],
            "{tag}"
        );
        assert_eq!(line(&without, &format!("{tag}-fresh")), written, "{tag}");
    }
    // (The header brings the same two spellings, and they change places: `wo`, an end of `two`, comes to stand for it.)
    let before = text("ℕ, Path, Point, two, one as wo", "");
    let swapped = text("ℕ, Path, Point, two as wo, one as two", "");
    let again = second_check("brought-swapped", &f, &before, &swapped);
    assert!(again.contains(&"viaWhere".to_string()), "{again:?}");
    assert_eq!(line(&swapped, "brought-swapped-fresh"), "wo");
    // (an `open` below that brings the spelling hides the other in its block, so the item is whole throughout the file)
    let opened = text(
        "ℕ, Path, Point, two",
        "\nmod _ (p : Point) where\n  open p use px as two\n\n  abbrev last : ℕ\n  last = two\n",
    );
    let again = second_check("brought-opened", &f, &brings, &opened);
    assert!(again.contains(&"viaWhere".to_string()), "{again:?}");
    assert!(
        !again.contains(&"other".to_string()) && !again.contains(&"pt".to_string()),
        "{again:?}"
    );
    // (A leaf that is ADDED re-elaborates what printed that item otherwise, so that a warm run says what a fresh one says:
    // `other`'s note shows `Base.one`. It re-elaborates nothing else.)
    let more = text("ℕ, Path, Point, one, two", "");
    assert_eq!(
        second_check("brought-added", &f, &brings, &more),
        vec!["other"]
    );
    let fewer = text("ℕ, Path, Point", "");
    assert_eq!(
        second_check("brought-later", &f, &fewer, &brings),
        vec!["viaWhere"]
    );
    // (A qualifier that is renamed: `viaWhere`, whose own text names neither, printed the item behind the old one.)
    let renamed = (fewer.replace("use incr.Base\n", "use incr.Base as B\n"))
        .replace("Base.two", "B.two")
        .replace("Base.one", "B.one");
    let again = second_check("qualifier-renamed", &f, &fewer, &renamed);
    assert!(again.contains(&"viaWhere".to_string()), "{again:?}");
    assert_eq!(line(&renamed, "qualifier-renamed-fresh"), "B.two");
}

/// Two items of the list of a `from M use …` line that bring in different spellings, swapped,
/// re-elaborate nothing.
#[test]
fn two_items_of_a_use_line_swapped_re_elaborate_nothing() {
    let f = root().join("fixtures/surface/libraries/incr/src/Named.antt");
    let text = std::fs::read_to_string(&f).expect("Named.antt");
    let anchor = "from incr.Base use ℕ, two";
    assert!(text.contains(anchor));
    let text2 = text.replace(anchor, "from incr.Base use two, ℕ");
    assert_eq!(
        second_check("using-swapped", &f, &text, &text2),
        Vec::<String>::new()
    );
}

/// Two items of the list of a `from M use …` line that bring two constructors in under ONE spelling,
/// swapped, re-elaborate nothing: the constructors have one order, whatever the line says (Spelled.antt).
#[test]
fn two_same_spelled_items_of_a_use_line_swapped_re_elaborate_nothing() {
    let f = root().join("fixtures/surface/libraries/incr/src/Spelled.antt");
    let text = std::fs::read_to_string(&f).expect("Spelled.antt");
    let anchor = "ls as s, rs as s";
    assert!(text.contains(anchor));
    let text2 = text.replace(anchor, "rs as s, ls as s");
    assert_eq!(
        second_check("same-spelled-items", &f, &text, &text2),
        Vec::<String>::new()
    );
}

/// The same through two `use` lines of one module (Lines.antt).
#[test]
fn two_same_spelled_use_lines_swapped_re_elaborate_nothing() {
    let f = root().join("fixtures/surface/libraries/incr/src/Lines.antt");
    let text = std::fs::read_to_string(&f).expect("Lines.antt");
    let (first, second) = (
        "from incr.Twins use L, l0, ls as s",
        "from incr.Twins use rs as s",
    );
    let anchor = format!("{first}\n{second}");
    assert!(text.contains(&anchor));
    let text2 = text.replace(&anchor, &format!("{second}\n{first}"));
    assert_eq!(
        second_check("same-spelled-lines", &f, &text, &text2),
        Vec::<String>::new()
    );
}

/// Two definitions swapped whose order of admission decides how many steps a third takes (Order.antt):
/// the third is elaborated again, and its steps are those of a check without the cache. (`keep`
/// compares nothing.)
#[test]
fn two_definitions_swapped_whose_order_shows_re_elaborate_what_compared_them() {
    let f = root().join("fixtures/surface/libraries/incr/src/Order.antt");
    // (many times over, so that it shows in the steps)
    let often = "let k : ℕ → ℕ = λ m. keep _ refl in ".repeat(32);
    let text = (std::fs::read_to_string(&f).expect("Order.antt"))
        .replace("picked = ", &format!("picked = {often}"));
    let (idf, idg) = (
        "abbrev idf : ℕ → ℕ\nidf n = n\n",
        "abbrev idg : ℕ → ℕ\nidg n = n\n",
    );
    let anchor = format!("{idf}\n{idg}");
    assert!(text.contains(&anchor));
    let text2 = text.replace(&anchor, &format!("{idg}\n{idf}"));
    let steps_of_picked = |c: &Checked| {
        let d = (c.decls.iter().find(|d| d.name == "picked")).expect("declared");
        (d.steps.elaboration, d.steps.kernel)
    };
    let cache = Cache::new("order-shows");
    let no_cache = || CheckOptions {
        cache: None,
        ..cache.opts()
    };
    let (cold, cold2) = (
        steps_of_picked(&check_path(&f, &text, no_cache())),
        steps_of_picked(&check_path(&f, &text2, no_cache())),
    );
    assert_ne!(cold, cold2, "the order is to show");
    assert_eq!(steps_of_picked(&check_path(&f, &text, cache.opts())), cold);
    let warm2 = check_path(&f, &text2, cache.opts());
    assert_eq!(elaborated(&warm2), vec!["picked"]);
    assert_eq!(steps_of_picked(&warm2), cold2);
}

/// Two imports' aliases exchanged re-elaborate what names something through them (Aliased.antt).
#[test]
fn two_import_aliases_swapped_re_elaborate_their_users() {
    let f = root().join("fixtures/surface/libraries/incr/src/Aliased.antt");
    let text = std::fs::read_to_string(&f).expect("Aliased.antt");
    let anchor = "use incr.Base as P\nuse incr.Prints as Q";
    assert!(text.contains(anchor));
    let text2 = text.replace(anchor, "use incr.Base as Q\nuse incr.Prints as P");
    assert_eq!(
        second_check("aliases-swapped", &f, &text, &text2),
        vec!["first", "second", "n"]
    );
}

/// Two independent declarations SWAPPED re-elaborate nothing that did not compare them
/// (Defs.antt with a third definition appended).
#[test]
fn two_declarations_swapped_re_elaborate_nothing_that_did_not_compare_them() {
    let f = root().join("fixtures/surface/libraries/incr/src/Defs.antt");
    let base = std::fs::read_to_string(&f).expect("Defs.antt");
    let double = "abbrev pub double : ℕ → ℕ\ndouble n = n + n\n";
    let id_at = "abbrev pub idAt : {x : ℕ} → Path ℕ x x → ℕ\nidAt {x = x} p = x\n";
    assert!(base.contains(double) && base.contains(id_at));
    let later = "\nabbrev later : ℕ\nlater = double (suc zero)\n";
    let text = format!("{base}{later}");
    let text2 = text
        .replace(double, "\u{1}")
        .replace(id_at, double)
        .replace('\u{1}', id_at);
    assert_ne!(text, text2);
    assert_eq!(second_check("swapped", &f, &text, &text2), [""; 0]);
}

/// A declaration MOVED UP across one that cannot mention it re-elaborates nothing: `later`
/// below `idAt` moved between `double` and `idAt` (it reads only `double`).
#[test]
fn a_declaration_moved_up_re_elaborates_nothing() {
    let f = root().join("fixtures/surface/libraries/incr/src/Defs.antt");
    let base = std::fs::read_to_string(&f).expect("Defs.antt");
    let id_at = "abbrev pub idAt : {x : ℕ} → Path ℕ x x → ℕ\nidAt {x = x} p = x\n";
    assert!(base.contains(id_at));
    let later = "abbrev later : ℕ\nlater = double (suc zero)\n";
    let text = format!("{base}\n{later}");
    let text2 = base.replace(id_at, &format!("{later}\n{id_at}"));
    assert_ne!(text, text2);
    assert!(text2.find("later :") < text2.find("idAt :"));
    assert_eq!(
        second_check("moved-up", &f, &text, &text2),
        Vec::<String>::new()
    );
}

/// A data type whose constructor is SPELLED like one a later declaration's report prints,
/// inserted above it, re-elaborates that declaration (its note now writes the
/// constructor by its sort where it wrote `c`); one with a constructor spelled
/// otherwise does not (Prints.antt).
#[test]
fn a_same_spelled_constructor_inserted_above_re_elaborates_what_prints_it() {
    let f = root().join("fixtures/surface/libraries/incr/src/Prints.antt");
    let text = std::fs::read_to_string(&f).expect("Prints.antt");
    // the premise: viaWhere's report has a note that prints `c`
    let cache = Cache::new("prints-premise");
    let first = check_path(&f, &text, cache.opts());
    let via = first
        .decls
        .iter()
        .find(|d| d.name == "viaWhere")
        .expect("viaWhere's report");
    assert!(
        via.notes.iter().any(|(_, n)| n.contains("`λ i. c`")),
        "viaWhere's note prints the constructor by its name alone, c: {:?}",
        via.notes
    );
    drop(cache);
    let anchor = "\nabbrev viaWhere : D\n";
    assert!(text.contains(anchor));
    let shared = text.replace(
        anchor,
        "\ndata E : Type 0 where\n  c : E\n\nabbrev viaWhere : D\n",
    );
    assert_eq!(
        second_check("prints-shared", &f, &text, &shared),
        vec!["E", "viaWhere"]
    );
    let other = text.replace(
        anchor,
        "\ndata E : Type 0 where\n  e : E\n\nabbrev viaWhere : D\n",
    );
    assert_eq!(second_check("prints-other", &f, &text, &other), vec!["E"]);
}

/// A FIXITY change in an imported module re-elaborates only the importers' declarations whose
/// parse it changes: `infixr 7 ◌⊕◌` → `infixr 6` changes none (ParsesWith's `a ⊕ b ⊕ c`
/// still associates right; NeverUses only names the operator); → `infixl 7` re-associates
/// ParsesWith's statement and leaves NeverUses alone.
#[test]
fn an_imported_fixity_change_re_elaborates_only_what_parses_differently() {
    let level = |t: &str| t.replace("infixr 7 ◌⊕◌", "infixr 6 ◌⊕◌");
    assert_eq!(
        after_editing_an_import("fix-level-pw", "ParsesWith", "Ops", level),
        Vec::<String>::new()
    );
    assert_eq!(
        after_editing_an_import("fix-level-nu", "NeverUses", "Ops", level),
        Vec::<String>::new()
    );
    let assoc = |t: &str| t.replace("infixr 7 ◌⊕◌", "infixl 7 ◌⊕◌");
    assert_eq!(
        after_editing_an_import("fix-assoc-pw", "ParsesWith", "Ops", assoc),
        vec!["assocR"]
    );
    assert_eq!(
        after_editing_an_import("fix-assoc-nu", "NeverUses", "Ops", assoc),
        Vec::<String>::new()
    );
}

/// What an imported module lets others name growing re-elaborates only the importers' declarations that
/// resolve differently: a constructor `one'` added to Base.Bit re-elaborates Cands' two
/// definitions (they read Bit, or a candidate constructor of it) and nothing of Defs; a new
/// `pub data Trit` with a constructor spelled `zero` likewise (the spelling's candidate set grew).
/// The same `Trit` without `pub` is nothing that Cands can name, and re-elaborates nothing of it.
#[test]
fn an_imported_export_added_re_elaborates_only_what_resolves_differently() {
    let bit = |t: &str| t.replace("  flip : Bit → Bit\n", "  flip : Bit → Bit\n  one' : Bit\n");
    assert_eq!(
        after_editing_an_import("bit-cands", "Cands", "Base", bit),
        vec!["n₀", "b₁"]
    );
    assert_eq!(
        after_editing_an_import("bit-defs", "Defs", "Base", bit),
        Vec::<String>::new()
    );
    let trit = |t: &str| format!("{t}\npub data Trit : Type 0 where\n  zero : Trit\n");
    assert_eq!(
        after_editing_an_import("trit-cands", "Cands", "Base", trit),
        vec!["n₀", "b₁"]
    );
    assert_eq!(
        after_editing_an_import("trit-defs", "Defs", "Base", trit),
        Vec::<String>::new()
    );
    let private = |t: &str| format!("{t}\ndata Trit : Type 0 where\n  zero : Trit\n");
    assert_eq!(
        after_editing_an_import("private-trit-cands", "Cands", "Base", private),
        Vec::<String>::new()
    );
}

/// A `ruleset`'s row covers its members' directions, names and SIGNATURES, a nested set's members too, and never a
/// proof (Sets.antt, UsesSets.antt, SetsAbove.antt; README's three rows on Sets). UsesSets names Sets's sets and
/// imports none of the lemmas; SetsAbove reaches them through two sets and two modules.
#[test]
fn an_imported_set_re_elaborates_its_users_when_its_list_or_a_signature_changes_and_not_for_a_proof()
 {
    // a member's proof: another term of the same type
    let proof = |t: &str| t.replace("+-zero zero = λ i. zero", "+-zero zero = λ i. zero + zero");
    assert_eq!(
        after_editing_an_import("set-proof-uses", "UsesSets", "Sets", proof),
        Vec::<String>::new()
    );
    assert_eq!(
        after_editing_an_import("set-proof-above", "SetsAbove", "Sets", proof),
        Vec::<String>::new()
    );
    // the list: a member dropped from `Right`, which `Nested` lists, which UsesSets.`Mine` lists
    let dropped = |t: &str| t.replace("ruleset Right = (+-zero, +-suc)", "ruleset Right = (+-suc)");
    assert_eq!(
        after_editing_an_import("set-dropped-uses", "UsesSets", "Sets", dropped),
        vec!["Mine", "byRight", "byNested"]
    );
    assert_eq!(
        after_editing_an_import("set-dropped-above", "SetsAbove", "Sets", dropped),
        vec!["byMine"]
    );
    // a member added to it
    let added = |t: &str| {
        t.replace(
            "ruleset Right = (+-zero, +-suc)",
            "ruleset Right = (+-zero, +-suc, ← suc-+)",
        )
    };
    for (tag, importer, again) in [
        (
            "set-added-uses",
            "UsesSets",
            &["Mine", "byRight", "byNested"][..],
        ),
        ("set-added-above", "SetsAbove", &["byMine"][..]),
    ] {
        let checked = checked_after_editing_an_import(tag, importer, "Sets", added);
        assert_eq!(elaborated(&checked), again, "{tag}");
        // (the longer set is a good one: its users were elaborated again with it, not skipped for want of it)
        assert!(checked.accepted(), "{tag}");
    }
    // the order, and a mark
    let swapped = |t: &str| {
        t.replace(
            "ruleset Right = (+-zero, +-suc)",
            "ruleset Right = (+-suc, +-zero)",
        )
    };
    assert_eq!(
        after_editing_an_import("set-swapped-uses", "UsesSets", "Sets", swapped),
        vec!["Mine", "byRight", "byNested"]
    );
    let turned = |t: &str| {
        t.replace(
            "ruleset Turned = (+-zero, ← suc-+)",
            "ruleset Turned = (+-zero, suc-+)",
        )
    };
    assert_eq!(
        after_editing_an_import("set-turned-uses", "UsesSets", "Sets", turned),
        vec!["Mine", "byTurned"]
    );
    assert_eq!(
        after_editing_an_import("set-turned-above", "SetsAbove", "Sets", turned),
        vec!["byMine"]
    );
    // a member's signature: an argument's name is part of it for nobody here, its type is
    let retyped = |t: &str| {
        t.replace(
            "abbrev pub suc-+ : (n k : ℕ) → Path ℕ (suc (n + k)) (n + suc k)\nsuc-+ zero k = λ i. suc k\nsuc-+ (suc n) k = ap-suc (suc (n + k)) (n + suc k) (suc-+ n k)",
            "abbrev pub suc-+ : (k n : ℕ) → Path ℕ (suc (n + k)) (n + suc k)\nsuc-+ k zero = λ i. suc k\nsuc-+ k (suc n) = ap-suc (suc (n + k)) (n + suc k) (suc-+ k n)",
        )
    };
    assert_eq!(
        after_editing_an_import("set-retyped-uses", "UsesSets", "Sets", retyped),
        vec!["Mine", "byTurned"]
    );
    assert_eq!(
        after_editing_an_import("set-retyped-above", "SetsAbove", "Sets", retyped),
        vec!["byMine"]
    );
}

/// Whether the second check of [`checked_after_editing_an_import`] took module `module` from its checked file.
fn taken_from_its_file(b: &Checked, module: &str) -> bool {
    let found = (b.modules.iter()).find(|m| m.name == format!("incr.{module}"));
    found
        .unwrap_or_else(|| panic!("{module} is not among the modules"))
        .origin
        .taken_from_its_file()
        .is_some()
}

/// A module's checked file is held to what it ASKED of the tables of the modules that it imports, name by name. NamesMidway brings six of
/// Names's rows in. A row that comes, goes or changes and that it did not ask for leaves its file valid (README, "Names: a `pub`
/// definition ... inserted"). NamesFar is the file that is checked: it reads NamesMidway's table alone.
#[test]
fn a_row_that_nobody_asked_for_leaves_a_readers_checked_file_valid() {
    type Edit = fn(&str) -> String;
    let edits: [(&str, Edit); 4] = [
        ("gained", |t| {
            format!("{t}\nabbrev pub extra : ℕ\nextra = one\n")
        }),
        ("gained-an-operator", |t| {
            format!("{t}\ninfixl 6 ◌⊞◌\nabbrev pub ◌⊞◌ : ℕ → ℕ → ℕ\nn ⊞ m = n\n")
        }),
        ("lost", |t| {
            t.replace("abbrev pub spare : ℕ\nspare = one\n\n", "")
        }),
        ("no-longer-pub", |t| {
            t.replace("abbrev pub spare", "abbrev spare")
        }),
    ];
    for (tag, edit) in edits {
        let b = checked_after_editing_an_import(&format!("row-{tag}"), "NamesFar", "Names", edit);
        assert!(taken_from_its_file(&b, "NamesMidway"), "{tag}");
        assert_eq!(elaborated(&b), Vec::<String>::new(), "{tag}");
    }
}

/// And a row that it did ask for does not. With `abbrev` taken from `kept` the definition is abstract, so its row no longer gives other modules
/// the right to unfold it. Every reader still checks, and NamesMidway, which brings the row in, is read again. (The control of the
/// test above: the file is not simply always taken.)
#[test]
fn a_row_that_was_asked_for_has_the_reader_read_again() {
    let b = checked_after_editing_an_import("row-asked-for", "NamesFar", "Names", |t| {
        t.replace("abbrev pub kept : ℕ", "pub kept : ℕ")
    });
    assert!(!taken_from_its_file(&b, "NamesMidway"));
}
