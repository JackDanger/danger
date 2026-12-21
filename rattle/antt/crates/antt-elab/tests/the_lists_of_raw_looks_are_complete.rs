// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The cache is right only if every look at another declaration is recorded. `crates/antt-elab/clippy.toml` lists the functions and fields
//! that look and record nothing, so that each use has to say why it may. This test holds the lists complete
//! for five types: each reader of theirs is on a list, or here with the reason why it need not be.
//!
//! A READER is: a function of the type that takes `&self` and is marked `pub` in some form, or stands in a trait's `impl` for the type; a field
//! that is marked `pub` in some form. Of a type of another crate, plain `pub` alone counts. NOT SEEN: what is private (`Table`'s private fields
//! and functions are open to the files under `elab/`); a function that takes `&mut self` or `self`; an `impl` outside the folders named
//! below, or one that writes the type by a path or behind a `&`.
//!
//! A NEW READER fails this test. If what it hands out can reach a verdict, an elaborated term or the bytes of a saved file, put it on
//! `clippy.toml`'s list. Put it in [`HARMLESS`] only if you can say why nothing that is saved can go by it.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

/// The types whose readers are listed: the name, the path that `clippy.toml` writes before a reader's name, the folders or files, under the folder
/// of crates, in which the type's declaration and its `impl` blocks stand, and a number of functions that read below which the type must have
/// moved.
const TYPES: &[(&str, &str, &[&str], usize)] = &[
    (
        "Globals",
        "antt_terms::globals::Globals",
        &["antt-terms/src", "antt-text/src"],
        11,
    ),
    (
        "Table",
        "antt_elab::elab::Table",
        &["antt-elab/src/elab"],
        11,
    ),
    (
        "Shared",
        "antt_elab::elab::Shared",
        &["antt-elab/src/elab/mod.rs", "antt-elab/src/elab/hand.rs"],
        0,
    ),
    (
        "GlobalTable",
        "antt_elab::scope::tables::GlobalTable",
        &["antt-elab/src"],
        3,
    ),
    (
        "ModuleExports",
        "antt_elab::scope::exports::ModuleExports",
        &["antt-elab/src"],
        4,
    ),
];

/// The readers that are on no list: the type, the function or field, and why nothing that is saved can go by it.
const HARMLESS: &[(&str, &str, &str)] = &[
    ("Globals", "seconded", "it counts checks"),
    ("Globals", "shown", "it reads no item"),
    (
        "Globals",
        "fault_of_data",
        "its reads travel in the refusal",
    ),
    (
        "Globals",
        "fault_of_record",
        "its reads travel in the refusal",
    ),
    ("Table", "this_load_is_whole", "it counts a load"),
    (
        "Table",
        "file_of",
        "a row's stable name says its module, so whoever holds the id by a recorded look holds this too",
    ),
    ("Table", "a_shelf_is_damaged", "a yes gives the check up"),
    ("Table", "came_whole", "a no gives the check up"),
    (
        "Table",
        "in_a_trial",
        "it bounds the prints of a trial run, of which the words of a refused declaration's help alone are kept",
    ),
    (
        "Table",
        "this_load",
        "which load is under way, and whether a name comes with it: such a name is not found, which is a miss, and the check starts over",
    ),
    (
        "Table",
        "is_coming",
        "which load is under way, and whether a name comes with it: such a name is not found, which is a miss, and the check starts over",
    ),
    (
        "Table",
        "came_since",
        "which kernel items have come through this table, and for which module: numbers of this run, by which a group's or a module's own items are told from the rest",
    ),
    (
        "Table",
        "anything_came_since",
        "which kernel items have come through this table, and for which module: numbers of this run, by which a group's or a module's own items are told from the rest",
    ),
    (
        "Table",
        "whose",
        "which kernel items have come through this table, and for which module: numbers of this run, by which a group's or a module's own items are told from the rest",
    ),
    ("Table", "has_listed_all_since", "it answers nothing"),
    ("Table", "the_build_has", "it answers nothing"),
    ("Table", "is_anothers", "as `whose`"),
    ("Table", "by_need_if_any", "as `by_need`"),
    ("Table", "refused_bodies_mut", "as `refused_bodies`"),
    (
        "Table",
        "a_row_was_missed",
        "a yes makes the check start over",
    ),
    (
        "Table",
        "a_load_is_unpublished",
        "whether a load on another thread has ended: whoever asks waits for it, and learns nothing of any row",
    ),
    (
        "Table",
        "all_is_published",
        "whether a load on another thread has ended: whoever asks waits for it, and learns nothing of any row",
    ),
    ("Table", "at", "where rows lie, and nothing of any row"),
    (
        "Table",
        "is_in_parts",
        "where rows lie, and nothing of any row",
    ),
    (
        "Table",
        "reading_is_over",
        "where rows lie, and nothing of any row",
    ),
    (
        "Table",
        "names_below_are_indexed",
        "where rows lie, and nothing of any row",
    ),
    (
        "Table",
        "items_so_far",
        "a count of what has come through this table, by which a group's or a module's own items are told from the rest",
    ),
    (
        "Table",
        "definitions_since",
        "a count of what has come through this table, by which a group's or a module's own items are told from the rest",
    ),
    (
        "Table",
        "version",
        "a count of what has come through this table, by which a group's or a module's own items are told from the rest",
    ),
    (
        "Table",
        "tells",
        "it hands the index of functions by cases the numbers of what has settled: whoever asks the index is listed",
    ),
    (
        "Table",
        "common",
        "what the threads share: its fields are private, and read through the table's functions",
    ),
    (
        "Table",
        "holes_of_the_group",
        "the places and names of the holes in the text of the top-level group that is being admitted: the group's own text, which is in its key; it says nothing of another declaration",
    ),
    (
        "Table",
        "refused_bodies",
        "names for the reports' depends_on_refused, which is settled anew in every run, and for the words of refusals, which are kept under all that their module reaches",
    ),
    (
        "Shared",
        "reaches_a_hole",
        "it only spares a refusal the search for a definition with holes where there is none to find. Whoever names one lists that read; a refused group leaves no record, and refusals are kept under all that their module reaches",
    ),
    (
        "GlobalTable",
        "file_of",
        "a row's stable name says its module, so whoever holds the id by a recorded look holds this too",
    ),
    (
        "GlobalTable",
        "len",
        "how many rows there are: only `rewind` goes by it, which takes out again what a scope check that elaborates nothing has entered",
    ),
    (
        "ModuleExports",
        "module",
        "the module's name: a checked file has a line, by name, for each module that its check looked at",
    ),
    (
        "ModuleExports",
        "whole",
        "which of the two views it is: that goes by the two modules' names (seen_whole_from)",
    ),
    (
        "ModuleExports",
        "file",
        "which file of this run the table was read as. What goes by it (whose file a row is of, which files a filled module may cite) is settled by which modules are imported, and those a checked file states",
    ),
    (
        "ModuleExports",
        "outside",
        "it makes the other view of the table: a table again, whose fields are listed",
    ),
    (
        "ModuleExports",
        "at",
        "it makes a view of the table at levels that the caller gives: a table again",
    ),
    ("ModuleExports", "kept_at", "the same, kept"),
    (
        "ModuleExports",
        "wants_its_terms",
        "it says where this view was taken, which the asker's own walk has made",
    ),
    ("ModuleExports", "block_in", "a part of the table's name"),
    ("ModuleExports", "home", "the same"),
    ("ModuleExports", "block_path", "the same"),
    (
        "ModuleExports",
        "block",
        "the other view of a block whose row the asker holds: a table again",
    ),
    ("ModuleExports", "block_or_its_lack", "the same"),
    ("ModuleExports", "block_for_a_row", "the same"),
    (
        "ModuleExports",
        "behind_rows",
        "tables again, for the loop that opens modules",
    ),
    (
        "ModuleExports",
        "waits",
        "what has been loaded, which no answer goes by",
    ),
    ("ModuleExports", "has_late_rows", "the same"),
    (
        "ModuleExports",
        "waits_for",
        "asked where the spelling is written down, or for a refusal's words alone",
    ),
    (
        "ModuleExports",
        "blocks",
        "tables again, for whoever writes the module's file, its part, or what it answers for",
    ),
    ("ModuleExports", "and_its_blocks", "the same"),
    (
        "ModuleExports",
        "passed_on_once",
        "for Scoper::passed_on alone: a file whose report asks of an entry is held to what these tables say of the name",
    ),
    (
        "ModuleExports",
        "taken_at",
        "what a line of the reader's own says, or a row that the reader holds: what is written down of that row's spelling has it",
    ),
    (
        "ModuleExports",
        "takes_the_module_at",
        "it is asked with a row in hand: what is written down of the row's spelling has the levels at which it takes its module, and how many the table's module takes",
    ),
    (
        "ModuleExports",
        "takes_in_all",
        "it is asked for a row in hand, or for a hash: what is written down of each spelling has both answers",
    ),
    (
        "ModuleExports",
        "passes",
        "it is asked with a row in hand: what is written down of the row's spelling has the levels that it passes, and how many the table's module takes",
    ),
    (
        "Globals",
        "prelude",
        "the handles of the kernel's own prelude, which is the build's: a saved file states the build",
    ),
    (
        "Globals",
        "duplicate_held_by",
        "it words a refusal from what the caller tells it, and reads nothing",
    ),
    (
        "Globals",
        "terms",
        "the arena of terms: to read an admitted term out of it takes the term's id, which only a listed reader hands out",
    ),
    (
        "Globals",
        "next_is",
        "it hands nothing out: it sets the id of the next item",
    ),
    (
        "Globals",
        "publishes_at_once",
        "whether a group is open or a promise taken up: it says only who gives a load's clusters to the kernel",
    ),
    (
        "Globals",
        "load_in_flight",
        "whether a load is being checked just now: nothing is elaborated by it",
    ),
    (
        "Globals",
        "limits",
        "the session's limits. Steps, bytes and nodes are in every key of the cache. The stack's budget is in none: it is asked only in order to refuse, or beside a call of `limit_felt` (`Seen::stack`), and neither what is refused nor a group that felt a limit is saved",
    ),
    (
        "Globals",
        "iface_hash",
        "an item's content hash, by its id: of such hashes reads are made, and nothing is elaborated by one",
    ),
    (
        "Globals",
        "body_hash",
        "an item's content hash, by its id: of such hashes reads are made, and nothing is elaborated by one",
    ),
    (
        "Globals",
        "data_hash",
        "an item's content hash, by its id: of such hashes reads are made, and nothing is elaborated by one",
    ),
    (
        "Globals",
        "record_hash",
        "an item's content hash, by its id: of such hashes reads are made, and nothing is elaborated by one",
    ),
    (
        "Globals",
        "def_name",
        "an item's name, by its id: it goes with which item it is, and the id comes of a listed reader or a recorded read",
    ),
    (
        "Globals",
        "sort_name",
        "an item's name, by its id: it goes with which item it is, and the id comes of a listed reader or a recorded read",
    ),
    (
        "Globals",
        "con_key",
        "an item's name, by its id: it goes with which item it is, and the id comes of a listed reader or a recorded read",
    ),
    (
        "Globals",
        "record_name",
        "an item's name, by its id: it goes with which item it is, and the id comes of a listed reader or a recorded read",
    ),
    (
        "Globals",
        "ext_name",
        "an item's name, by its id: it goes with which item it is, and the id comes of a listed reader or a recorded read",
    ),
    (
        "Globals",
        "home",
        "where an item's name ends its module's, by its id: it goes with which item it is",
    ),
    ("Table", "get", "the watch notes what it hands out"),
    (
        "Table",
        "whether_it_waits_or_not",
        "the watch notes what it hands out",
    ),
    (
        "Table",
        "waiting",
        "the rest of a row that waits for its kernel item: the number comes of the row, which the watch noted when it was handed out",
    ),
    (
        "Table",
        "waiting_from",
        "the rows that wait, from a count on: the loader asks it when it has opened a file, for the rows that the opening added",
    ),
    (
        "Table",
        "waiting_so_far",
        "how many rows have waited: a count, for `waiting_from`",
    ),
    (
        "Table",
        "its_hash_is",
        "it hands nothing out: it sets the hash of a row that waits to what the row's file shows",
    ),
    (
        "Table",
        "some_sets_wait",
        "it says whether there may be something to load",
    ),
    (
        "Table",
        "sets_that_wait",
        "it says what is to be loaded: whoever goes on to read a set's members records that",
    ),
    (
        "Table",
        "looks_up_the_members",
        "it completes a row as its file has it; a refusal makes the check start over",
    ),
    (
        "Table",
        "begin_a_run",
        "it hands nothing out: from then on a look at a row that waits is noted",
    ),
    (
        "Table",
        "asked_around",
        "names of which the module in hand has asked: the checked file's `written` lines are made of them, and it is held to those",
    ),
    (
        "Table",
        "asked_of_the_unopened",
        "a module that is still shut and in which a name was looked up. If there is one the check starts over, and nothing of the module in hand is saved",
    ),
    (
        "Table",
        "end_the_run",
        "the items that a group's run came upon before they had entered. If there is one the check starts over, and nothing of the run is saved",
    ),
    (
        "Table",
        "was_not_found",
        "it hands nothing out: it notes that an item was looked up by name before it had entered, after which the check starts over",
    ),
    (
        "Table",
        "others_came",
        "it hands nothing out: it sets from where the module's own definitions are counted",
    ),
    (
        "Table",
        "by_need",
        "the directories of the cached modules that were opened by need, and which of their items have entered. It is asked between groups, for what is to enter; by `Table::name_taken`, which is listed; and for whose a name is, which goes by the name",
    ),
    (
        "Table",
        "native_warnings",
        "what the session warned of when it bound its native extensions: made from the built-in modules alone, before any module is checked, and read only by whoever shows it",
    ),
    (
        "Shared",
        "built_in_from_cache",
        "which built-in modules came from the cache: read only by whoever reports what the run rests on",
    ),
    (
        "Shared",
        "native_children",
        "names that the enabled native extensions list: they go by the build, and only an item of such a child is asked about, whose extension the file or one that it imports states",
    ),
    (
        "Table",
        "bound_in_the_group",
        "which variables the group in hand binds: that follows from the group's own text and the telescopes of the blocks around it, which are in its record's key",
    ),
    ("Table", "the_group_binds", "as bound_in_the_group"),
    (
        "Table",
        "is_a_block",
        "it decides which ways the header gives, and whoever writes a name by them records that with its answer (Recorder::written)",
    ),
    (
        "Table",
        "as_asked",
        "it says under which name the way to an item is asked and kept: whether the item is a member of a type goes with which item it is, the read that keeps the answer has that name, and it holds only if the name would be the same now",
    ),
    (
        "Table",
        "keeps_from_here",
        "it goes by a row that its caller has looked at, by the group's place, which is in its key, and by the ways to write the name, which whoever prints it records (Recorder::written)",
    ),
    (
        "Table",
        "hidden_by_a_variable",
        "which of the header's spellings a variable's name hides: it is handed to `group_binds`, and whoever then asks what the header brings records the question with the answer that this makes (as whoever asks how an item is written records what `Ways::less` has left: a `Brought` read)",
    ),
    (
        "Table",
        "telescopes",
        "the caller records each look through the `note` that it hands in",
    ),
    (
        "Table",
        "own_name_begins",
        "the caller records the look through the `note` that it hands in",
    ),
    (
        "Table",
        "gave_way",
        "the caller records the read through the `note` that it hands in",
    ),
    (
        "Table",
        "named_by_a_row_that_is_private_elsewhere",
        "the caller records the look through the `note` that it hands in",
    ),
    (
        "Table",
        "tell_what_is_derived",
        "it copies which definitions are derived for a data type into the scope checker's table, where they are read through `scope::Looks`, which marks the type's row; it hands out only what that table held before",
    ),
    (
        "Table",
        "mark",
        "how far the table goes: a place in it, and nothing of any row",
    ),
    (
        "Table",
        "len",
        "how far the table goes, and nothing of any row",
    ),
    (
        "Table",
        "number_definitions",
        "it notes how far the kernel's table of definitions goes, and tells the kernel a number: it hands out nothing",
    ),
    (
        "Table",
        "number_the_next",
        "how many definitions the module in hand has brought so far, as a number for the next: that follows from the module's own text above the group, and the order of two definitions that conversion went by is a read of its own",
    ),
    (
        "Table",
        "what_came_stays",
        "it keeps a count of the module's own definitions, and hands out nothing",
    ),
    (
        "Table",
        "rows_walked_by_place",
        "a count that only a build for tests has, of how many rows two walks have visited: nothing of any row",
    ),
    (
        "Table",
        "rests",
        "a memo of hashes that are made of the cache's own hashes, for the writer and the loader of parts: the cache's own",
    ),
    (
        "Shared",
        "keeps_loaded_signatures",
        "a switch of the run, set from its options before any module comes in: it says nothing of any declaration",
    ),
    (
        "Table",
        "digests",
        "where the hashes are kept of which reads are made: the cache's own",
    ),
    (
        "Table",
        "hashes",
        "the hashes of which reads are made: the cache's own",
    ),
    (
        "Table",
        "hashes_ahead",
        "it gives any thread the cache's hashes, which decide no elaboration; its view of the items, `Ahead::items`, is on clippy.toml's list",
    ),
    (
        "Shared",
        "prim",
        "the handles of the prelude's names, which is the build's: a saved file states the build",
    ),
    (
        "Table",
        "tactic",
        "a tactic's code, by a number that only the tactic's row holds: the row's hash holds what stands for the code",
    ),
    (
        "Table",
        "tactic_identity",
        "what stands for a tactic's code in its row's hash: the cache's own",
    ),
    (
        "Table",
        "watch_rows",
        "it starts the watch, and reads no row",
    ),
    (
        "Table",
        "watch_over_others",
        "it tells the watch's number, and reads no row",
    ),
    (
        "Table",
        "stays",
        "it decides whether an answer is kept, not what it is",
    ),
    (
        "Table",
        "rows_watched",
        "which rows the watch noted, for the check that each of them has a read: the cache's own",
    ),
    (
        "Table",
        "rows_watched_aside",
        "which rows the watch noted apart, to make reads of them: the cache's own",
    ),
    (
        "Table",
        "home",
        "how the module in hand writes names: its own header's. Each question that the display puts to it leaves a read, but for Seen::prefix and Seen::short, whose docs say why they list none",
    ),
    (
        "Table",
        "implicits_shown",
        "an option of the session: whether it is on is in a record's key",
    ),
    (
        "Shared",
        "folds",
        "an option of the session, which goes by an item's name alone: whether it is on is in a record's key",
    ),
    (
        "Shared",
        "types_within",
        "an option of the session, and a group of which types are recorded leaves no record",
    ),
    (
        "Shared",
        "computed_types",
        "an option of the session, and a group of which types are recorded leaves no record",
    ),
    (
        "Shared",
        "normal_form_of",
        "an option of the session, and a group of which types are recorded leaves no record",
    ),
    (
        "Shared",
        "heads",
        "an option of the session, which goes by a definition's name: whether it is on is in a record's key",
    ),
    (
        "Shared",
        "parts_of_the_goal",
        "an option of the session, a list of items' names with places: it is in a record's key",
    ),
    (
        "Table",
        "fixity_of",
        "its one caller outside the table, Seen::with_a_use_line, lists the answer as a question to header_says",
    ),
    (
        "Table",
        "supposed",
        "what the group's own prints have taken so far: each went by questions that are listed",
    ),
    ("Table", "printing_a_goal", "it hands out nothing"),
    (
        "Shared",
        "no_call_shown",
        "a switch of the crate's own tests, which is there in a test build alone: it says nothing of any declaration",
    ),
    (
        "Table",
        "deref",
        "what the threads share of the table: its fields are listed, as `Shared`'s",
    ),
    (
        "Table",
        "promised_looks",
        "which promised rows were looked at: by it a run is kept, or made again when the rows are settled",
    ),
    (
        "Table",
        "promised_looks_are",
        "it hands nothing out: it puts that list back",
    ),
    (
        "Table",
        "looks_at",
        "it hands nothing out: it adds to that list",
    ),
    (
        "Table",
        "its_item_is_in_view",
        "an assertion, which hands nothing out",
    ),
    (
        "Table",
        "stamp",
        "how far the walk through the module has come: a count, and nothing of any row",
    ),
    (
        "Table",
        "has_by_now",
        "it is asked of a list that is private to the table, by the table's listed readers",
    ),
    (
        "Table",
        "names_by_now",
        "it is asked of a list that is private to the table, by the table's listed readers",
    ),
    (
        "Table",
        "as_it_stood",
        "the row that the caller holds, or its form before it was settled: the caller is a listed reader, or the watch notes the look",
    ),
    (
        "Table",
        "listed_by_now",
        "whether an id that a listed reader has found was there at the group's place: it makes that reader's answer the one that a single thread gets",
    ),
    (
        "Table",
        "out_of_turn",
        "a definition's place in its text, by which files and prints list what came into the kernel out of turn",
    ),
    (
        "Table",
        "had_come",
        "whether an id that a listed reader has found was there at the group's place: it makes that reader's answer the one that a single thread gets",
    ),
    (
        "Table",
        "has_missed",
        "whether the run came upon something that had not entered. If so the check starts over, and nothing of the run is saved",
    ),
    (
        "Table",
        "numbers_by_place",
        "whether a module is in hand: nothing of any declaration",
    ),
    (
        "Table",
        "place",
        "how many groups of the module stand above the one in hand: a number for its definitions, of which only the order counts, and that is a read",
    ),
    (
        "Table",
        "next_place",
        "it hands nothing out: it counts the group",
    ),
    (
        "Table",
        "go_to_place",
        "it hands nothing out: it sets from where a group's definitions are numbered",
    ),
    (
        "Table",
        "number_the_promised",
        "it tells the kernel a number, and hands nothing out",
    ),
    (
        "Table",
        "number_on_a_hand",
        "it tells the kernel a number, and hands nothing out",
    ),
];

fn sources(under: &Path, into: &mut Vec<PathBuf>) {
    if under.is_file() {
        return into.push(under.to_path_buf());
    }
    let mut entries: Vec<PathBuf> = (std::fs::read_dir(under)
        .unwrap_or_else(|e| panic!("{}: {e}", under.display())))
    .map(|e| e.expect("an entry").path())
    .collect();
    entries.sort();
    for at in entries {
        if at.is_dir() {
            sources(&at, into);
        } else if at.extension().is_some_and(|x| x == "rs") {
            into.push(at);
        }
    }
}

/// The text between the brace that `text[open..]` begins with and its partner. (It counts braces, those in strings and comments too: a lone
/// one there would end the block early or late. Then readers are missed, and the test says that listed ones are gone.)
fn block(text: &str, open: usize) -> &str {
    let mut depth = 0usize;
    for (i, c) in text[open..].char_indices() {
        match c {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    return &text[open..open + i];
                }
            }
            _ => {}
        }
    }
    &text[open..]
}

/// What stands after a visibility at the start of `line`, if it has one: `pub`, `pub(crate)`, `pub(super)`, `pub(in …)`.
fn visible(line: &str) -> Option<&str> {
    let rest = line.strip_prefix("    pub")?;
    match rest.strip_prefix('(') {
        Some(more) => more.split_once(") ").map(|(_, rest)| rest),
        None => rest.strip_prefix(' '),
    }
}

fn name_at_the_start(of: &str) -> String {
    of.chars()
        .take_while(|c| c.is_alphanumeric() || *c == '_')
        .collect()
}

/// `rest` without the `<…>` that it begins with, if it begins with one.
fn past_parameters(rest: &str) -> &str {
    let mut depth = 0usize;
    for (i, c) in rest.char_indices() {
        match c {
            '<' => depth += 1,
            '>' if !rest[..i].ends_with('-') => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            return if c == '>' { &rest[i + 1..] } else { rest };
        }
    }
    ""
}

#[derive(Clone, Copy, PartialEq)]
enum Opens {
    /// `impl Ty {`
    Inherent,
    /// `impl Trait for Ty {`
    OfATrait,
    /// `struct Ty {`
    TheType,
}

/// Which block of `ty`'s the line opens, if any.
fn opens(line: &str, ty: &str) -> Option<Opens> {
    let is_ty = |r: &str| {
        (r.strip_prefix(ty))
            .is_some_and(|r| r.starts_with(" {") || r.starts_with('<') || r.starts_with(" where"))
    };
    if let Some(rest) = line.strip_prefix("impl") {
        let rest = past_parameters(rest).trim_start();
        return match rest.split_once(" for ") {
            _ if is_ty(rest) => Some(Opens::Inherent),
            Some((_, of)) if is_ty(of) => Some(Opens::OfATrait),
            _ => None,
        };
    }
    let declared = visible(&format!("    {line}")).map_or(line.to_string(), str::to_string);
    (declared.strip_prefix("struct "))
        .is_some_and(|r| name_at_the_start(r) == ty && line.ends_with('{'))
        .then_some(Opens::TheType)
}

/// The readers of `ty` (this file's head says what counts as one): the functions, and the fields. `ours`: the type is this crate's.
fn readers(ty: &str, folders: &[PathBuf], ours: bool) -> [BTreeSet<String>; 2] {
    let mut files = Vec::new();
    for folder in folders {
        sources(folder, &mut files);
    }
    let (mut functions, mut fields) = (BTreeSet::new(), BTreeSet::new());
    for file in files {
        let text = format!(
            "\n{}",
            std::fs::read_to_string(&file).expect("a source file")
        );
        for (at, line) in text
            .match_indices('\n')
            .map(|(i, _)| (i + 1, text[i + 1..].lines().next().unwrap_or("")))
        {
            let Some(kind) = opens(line, ty) else {
                continue;
            };
            let open = line.find('{').unwrap_or_else(|| {
                panic!(
                    "{}: `{line}`: this test wants the block's brace on this line",
                    file.display()
                )
            });
            let lines: Vec<&str> = block(&text, at + open).lines().collect();
            for (i, l) in lines.iter().enumerate() {
                let rest = match kind {
                    Opens::OfATrait => l.strip_prefix("    ").filter(|r| r.starts_with("fn ")),
                    _ => visible(l).filter(|_| ours || l.starts_with("    pub ")),
                };
                let Some(rest) = rest else { continue };
                let rest = rest
                    .trim_start_matches("const ")
                    .trim_start_matches("unsafe ");
                match rest.strip_prefix("fn ") {
                    // (the receiver stands on the line of the name or on the next)
                    Some(f) if kind != Opens::TheType => {
                        let head = format!("{f} {}", lines.get(i + 1).unwrap_or(&""));
                        // (past the function's own parameters, whose bounds may hold a parenthesis)
                        let args = past_parameters(&head[name_at_the_start(f).len()..]);
                        let args = args.split_once('(').map_or("", |(_, a)| a).trim_start();
                        let by_ref = match args.strip_prefix('&') {
                            Some(a) => (a.strip_prefix('\''))
                                .map_or(a, |l| l.split_once(' ').map_or("", |(_, a)| a))
                                .starts_with("self"),
                            None => args.starts_with("self: &") && !args.starts_with("self: &mut"),
                        };
                        if by_ref {
                            functions.insert(name_at_the_start(f));
                        }
                    }
                    None if kind == Opens::TheType => drop(fields.insert(name_at_the_start(rest))),
                    _ => {}
                }
            }
        }
    }
    [functions, fields]
}

/// The names that the list `list` of `clippy.toml` (`disallowed-methods`, say) has under `path`. A line that is commented out does not count.
fn listed(lists: &str, list: &str, path: &str) -> BTreeSet<String> {
    let before = format!("\"{path}::");
    (lists.lines())
        .skip_while(|l| !l.starts_with(&format!("{list} = [")))
        .take_while(|l| *l != "]")
        .filter(|l| !l.trim_start().starts_with('#'))
        .filter_map(|l| Some(name_at_the_start(l.split_once(&before)?.1)))
        .collect()
}

#[test]
fn every_reader_is_on_a_list_or_has_its_reason() {
    let crates = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("the folder of crates");
    let lists = std::fs::read_to_string(crates.join("antt-elab/clippy.toml")).expect("clippy.toml");
    let (mut unlisted, mut gone, mut twice) = (Vec::new(), Vec::new(), Vec::new());
    for (ty, path, folders, at_least) in TYPES {
        let ours = folders.iter().all(|f| f.starts_with("antt-elab/"));
        let folders: Vec<PathBuf> = folders.iter().map(|f| crates.join(f)).collect();
        let there = readers(ty, &folders, ours);
        assert!(
            there[0].len() >= *at_least,
            "{ty}: only {} functions that read were found: has the type moved?",
            there[0].len()
        );
        let harmless: BTreeSet<String> = (HARMLESS.iter().filter(|h| h.0 == *ty))
            .map(|h| h.1.to_string())
            .collect();
        let lists = ["disallowed-methods", "disallowed-fields"].map(|l| listed(&lists, l, path));
        let named = |r: &String| format!("{ty}::{r}");
        for (there, listed) in there.iter().zip(&lists) {
            unlisted.extend(
                (there.iter())
                    .filter(|r| !listed.contains(*r) && !harmless.contains(*r))
                    .map(named),
            );
            gone.extend(listed.difference(there).map(named));
            twice.extend(listed.intersection(&harmless).map(named));
        }
        let all: BTreeSet<String> = there[0].union(&there[1]).cloned().collect();
        gone.extend(harmless.difference(&all).map(named));
    }
    assert!(
        unlisted.is_empty(),
        "these can read another declaration and record nothing for the cache, and they are on no list. Add each to the list of functions or of fields in crates/antt-elab/clippy.toml; or, if nothing that is saved can go by it, to HARMLESS in this test, with the reason:\n{unlisted:#?}"
    );
    assert!(
        gone.is_empty(),
        "these are listed in crates/antt-elab/clippy.toml or in this test's HARMLESS, and this test finds no such reader. If the function or field is gone, or is no longer `pub`, take it off. If it is still there, this test has misread the source (a lone brace in a string or a comment ends a block early): mend the test, and leave the lists alone:\n{gone:#?}"
    );
    assert!(
        twice.is_empty(),
        "these are both on a list of crates/antt-elab/clippy.toml and in this test's HARMLESS: take each out of one:\n{twice:#?}"
    );
}
