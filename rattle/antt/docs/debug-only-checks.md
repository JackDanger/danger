# Debug-only checks

Every line in the sources of AnTT's crates (what is read is below) that mentions `debug_assert!`, `debug_assert_eq!`, `debug_assert_ne!` or `debug_assertions`, and why it may stay as it is.
Each such line is a place.
`devloop.sh` compares this table with the code (`tools/debug-only-places/places.py --check`).
The gate fails when the number of such lines in a function, or other item, differs from its row: a line added, removed, or moved to another item.

## The rule

A check that needs to be there should be an assert, not a debug assert.
Debug asserts are fine in some cases: where a condition is not expected ever to happen, and the potential bad behavior is sealed away behind an API.

So ask of each place: if the condition were false here, what is the worst that a build without debug assertions goes on to do?
If that is a silent wrong answer, the check should run in every build.
Two letters are for such a check that does not: D, where a decision or the row says why it does not, and O, for a cheap check that has not yet been turned into an `assert!`.
No row has O today. Four rows have D: two by the exception below, and two for their cost, which their rows state.

**Two rows that the question above would not let through.**
The code that the kernel generates, such as the eliminators' types that it derives from a `data` declaration, is assumed correct: making sure of it is what attacks on it are for. Code should not defensively guard against itself too much. Some tasteful `debug_assert`s are always an option.
The check of that kind in `antt-terms`, at every `data` declaration, is debug-only; that in `antt-judge` runs in every build.

By this page's question it does not fit the cases where a debug assert is fine: the worst outcome there IS a silent wrong answer, and no API seals it away.

So its rows (`data.rs` `(file)` and `globals.rs` `PreparedItem::check_into`) are an exception to this page's question. They have the letter D. The exception is not a new answer to the question for any other place.

The rule's second sentence asks for more than the question above: the harm must be sealed away behind an API.
A correct text refused, or an equality missed, is not: it goes out through the API as a wrong no.
So a check with that worst outcome runs in every build too, unless it costs too much or only answers a caller's mistake, and then its row says so.
That has been applied to every crate. Wasted steps alone are not counted: they can reach the step limit, but what AnTT then says is that it could not tell, which is true. What is left under R is a wrong message, statistic or displayed text, wasted steps, a cache that holds an earlier run's bytes for this run's, a caller's mistake answered by a limit (`StackBudget::at_thread_entry`), or a check whose row says that it should run in every build and does not.

A second rule follows.
Code that runs only with debug assertions may read, panic and keep debug-only state of its own, but it must not change a verdict, a report or a cache record.
A row that differs between builds on purpose says why.
No program checks this rule: a reviewer does.
The check of what the kernel derives for a data declaration keeps it for a report and a cache record, by running in a task of its own: it adds to no cost and no reads of the task that checks the declaration.
It differs from the rule on purpose in one thing. Where it FAILS, it does not panic: a build with debug assertions refuses the declaration as `Internal`, and a build without them admits it. So there the verdict differs between the builds, and only a fault in AnTT gets there.

## What watches the places that stay debug-only

The gate's tests run with debug assertions on.
A nightly run builds trunk twice, plain and with debug assertions, and is red wherever the two programs do not say the same of a text. It runs over `lib`, the ports, consumers' proofs and standing sets of texts.
A host, a program that links AnTT's crates, may build them without debug assertions. It then doesn't run the debug-only checks over its own texts. So about once a day Rattle's driver is built from trunk with debug assertions on, and run over Rattle's texts.

The rows with the letter D lean on such runs more than any other row, because nothing in a build without debug assertions stands behind them.
A `data` declaration is checked again only where a build with debug assertions checks it, not from a cache, and within the limits: a check that meets a limit in its own task says nothing, so a declaration that costs it that much goes unchecked with the gate green.
In the gate, and so in the nightly run of it, that covers the `data` declarations of `lib`, `lib/native`, the ports, the repository's other projects and the fixtures (`library_gate`, `native_library_gate`, `port_gate` and `project_gate` under `crates/antt/tests`; the first three fail at once if the kernel that they link has debug assertions off).
It does not cover what only a host's driver or plug-in checks: a `data` declaration that a host generates is checked again only where that host is built with debug assertions on.
A text that a generator or an attacker runs on a release build does not meet that check. Such a run has to use a build with debug assertions, or compare with another kernel. Trunk's program built with debug assertions is kept beside the shared release build for that, and the nightly's watch on the cache is set to run such a build.

## How to read a row

A row is one item with the number of places in it.
The item is the innermost function around the place, with the type or trait whose `impl` or `trait` block it stands in (`Type::f`); outside any function it is the innermost type, trait, module or macro, or `(file)`.
Where an item's places have different letters, the row carries each letter.

| letter | if the condition were false in a build without debug assertions |
|---|---|
| K | a wrong term results, and the kernel's check of the finished term refuses it |
| P | a panic follows later, in every build |
| R | a correct file is refused, steps are wasted (they can reach the step limit, where AnTT says that it could not tell), an answer does not come, or a message, statistic or displayed text is wrong |
| N | nothing happens |
| S | something that runs in every build prevents the harm; the row names it |
| D | a silent wrong answer is possible, and the row says why the check is debug-only all the same. Either it costs too much to run in every build, and the row states the cost: the rows of `antt-refiner` and `antt-values`, which hold what the elaborator writes to what it found. Or it is there to guard what the kernel itself derives ("The rule", above). Or it guards an invariant of the kernel's own code |
| O | a silent wrong answer is possible: the check is cheap and should become an `assert!`; it has not been changed yet. No row has this letter now |
| L | no check: a lint, an attribute, a compile-time bound or a value chosen at compile time |
| T | test code inside a file of other code, compiled only under `#[cfg(test)]`, so in no build that a user runs |

The rows marked K rely on the kernel's second pass, which type-checks every finished term from scratch.
If the second pass is removed, each K row must be given a letter again.

AnTT's own release build keeps debug assertions on for the one package `antt-appendvec` (`Cargo.toml`), so that crate's rows do run in every build that Cargo makes here.
A build that does not use this workspace's Cargo profiles, such as a Bazel build, must turn debug assertions on for that crate itself.
A step of `devloop.sh` ("the crates that Rattle links compile as Rattle builds them") has Clippy read the libraries of `antt-terms`, `antt-elab`, `antt-text`, `antt-ide` and `antt-appendvec` with the release profile's debug assertions and overflow checks, as Rattle's build compiles them.
It denies every warning (`-D warnings`), which Rattle's build does not do in AnTT's crates.
No other step denies warnings with debug assertions off.
The step shows that the code compiles without a warning where the debug-only places of the four crates other than `antt-appendvec` are left out. It runs no test, and it takes neither Rattle's compiler nor Rattle's other flags, its optimization level among them.

## What the tool reads, and what it cannot see

It reads `src` and `build.rs` of each crate under `crates/` and of each published kernel under `kernels/`, except the files of a module that is declared under `#[cfg(test)]`.
It does not read `crates/*/tests`, `examples` or `benches`, or `tools/`, which is not part of the checker.
It cannot see the following, so a reviewer must check them:

- a call of a function whose body is debug-only, such as `Whnf::assert`: the row is the function's, and a new call needs no row;
- `debug_assert!` under another name (`use std::debug_assert as …`), and the uses of a macro that wraps it;
- a check that runs only under a `--cfg` name of `tools/cfg/`, without mentioning `debug_assertions`;
- a place removed and another added in the same item: the count does not change;
- two items of one name in one file, such as `f` in two trait impls for one type, or `g` in two modules: they share a row, so a place moved between them passes;
- whether a row marked T is really test code;
- a module that `#[path]` loads from a file outside `crates/*/src`.

## To change the table

Run `python3 tools/debug-only-places/places.py --check` from AnTT's directory: it names each item whose count differs from its row.
`--list` prints every item and count that it finds.

- A place removed or moved: change the row's count or item, or delete the row if nothing is left.
- A new place: answer the question above.
  If the answer is a silent wrong answer, make it `assert!`. (Three of the rows with the letter D are an exception, for those checks alone: "The rule".)
  Otherwise give its item a row: the count, the letter, and about 30 words, with no line numbers, that say what the worst outcome is and what catches it.

## The table

| file | item | places | letter | why it may stay debug-only |
|---|---|---|---|---|
| `crates/antt-appendvec/src/lib.rs` | `Reader::refresh` | 1 | S | If the published length ever fell, other readers' snapshots would cover rewritten slots; but it is stored only in `Writer::publish_to`, whose assert in every build forbids it falling. |
| `crates/antt-appendvec/src/reserve.rs` | `Region::drop` | 1 | N | If `munmap` failed, the reservation's address space would leak, and nothing in use is touched. Where this crate keeps debug assertions, as in AnTT's own builds, it panics instead, in a `Drop`. |
| `crates/antt-elab/src/artifact.rs` | `enter_tables` | 1 | P | If the tables were out of step, the first appended row would panic on the every-build assert in `declare_aligned` before anything is entered; with no appended rows, `first` is unused. |
| `crates/antt-elab/src/build.rs` | `Group::raw_node` | 1 | P | A reference past the depth vector is recorded as misuse, and the scope checker panics. |
| `crates/antt-elab/src/directory.rs` | `DataDir::catch_up` | 1 | K | A duplicate row for a kernel constructor only loses its clauses, since the compiler of matches finds rows through `by_conref`, not by list position; coverage then refuses. |
| `crates/antt-elab/src/elab/derived.rs` | `mentions_any_seen` | 1 | K R | A wrong answer makes the compiler of matches, or a clause's check, unfold more, give up or keep a wrong value: a correct text is refused, or the kernel refuses the term. |
| `crates/antt-elab/src/elab/error.rs` | `Legend::new` | 1 | R | At worst, a legend holding places but no text makes a refusal's message name places without words; only the message's wording suffers. |
| `crates/antt-elab/src/elab/mod.rs` | `Pens::copy` | 1 | R | The copies serve only what is shown (messages, goals, obligations), so at worst a shown term differs from the plain printer's text; no checking result is affected. It compares only where no module is set and the place lies in no `mod _` block. |
| `crates/antt-elab/src/elab/mod.rs` | `Pens::text_and_names` | 1 | R | At worst the hover text shown for a term differs from the plain printer's rendering; only displayed text can be wrong, and only where hover types are recorded. It compares only where no module is set and the place lies in no `mod _` block. |
| `crates/antt-elab/src/elab/mod.rs` | `Table::has_the_hash_that_was_stated` | 1 | R | It holds the hash that a module's checked file shows for the row of a definition, a record or a field, by which the row goes while its kernel item has not been loaded, to the hash that is made of the row once the item has come. If they differed, a read of the row would be recorded under the file's hash. Files are judged apart from the session by that same list, so none would be kept wrongly; a file or a record that is judged in the session would be found stale, and its module or group made again for nothing. |
| `crates/antt-elab/src/elab/parts.rs` | `Table::off_the_shelf` | 1 | R | As `Table::has_the_hash_that_was_stated`, of the hashes that a part states for the rows of a record and its fields. |
| `crates/antt-elab/src/elab/shows/matches_sem/owned.rs` | `Told::error` | 1 | R | A refusal of the compiler of matches is noted by its code and kind before anything of it is read back, and its finding is made afterward: the two are held to one another. Were they to differ, the declaration would still be refused; a run that is cut off while the refusal is being worded would tell another code or kind than the finished message has. |
| `crates/antt-elab/src/elab/shows/matches_sem/owned.rs` | `owned` | 1 | R | Some refusals of the crate `antt-matches` hold a place of their own beside the span at which they stand (the pattern; the split), and every maker gives the two alike; so their findings have no field for it: the span at which the crate tells the refusal says it once. (An equation's refusal is then moved from there to the pattern of the case's own constructor.) Were a maker to give another place, the declaration would be refused as before, and in the same words; the report's data would lack that other place. |
| `crates/antt-elab/src/elab/shows/matches_sem/owned/reads.rs` | `Reads::con` | 1 | R | A constructor of which a match's refusal speaks belongs to a data type that the match has read. Were the declaration not to be had, the refusal would stand as before, and would show `…` for the constructor's name. |
| `crates/antt-elab/src/elab/shows/matches_sem/owned/reads.rs` | `Reads::equation` | 1 | R | The crate tells an index equation's index twice, by itself and in the place at which its one side stands in the constructor's declared type; the finding tells it once. Were the two to differ, the refusal would stand as before, and its data would have the equation's own number with the other's way down. |
| `crates/antt-elab/src/elab/shows/matches_sem/owned/reads.rs` | `Reads::sort` | 1 | R | As `Reads::con`, of a data type's name. |
| `crates/antt-elab/src/elab/shows/meta.rs` | `MetaCxt::block_levels_newest` | 2 | N | At worst a level's waiting list holds the same constraint twice, so the constraint is woken twice, and the second wake does nothing. |
| `crates/antt-elab/src/elab/shows/meta.rs` | `MetaCxt::block_newest` | 2 | N | At worst a waiting list holds the constraint twice and wakes it twice; retry skips a retired or re-blocked copy, so the second wake does nothing and nothing changes. |
| `crates/antt-elab/src/elab/shows/meta.rs` | `MetaCxt::define_closed` | 1 | R | At worst a lifted function or a compiled case is admitted under a number and misdescribed in messages, yet still kernel-checked, or a dropped constraint waits to be re-run later. |
| `crates/antt-elab/src/elab/shows/meta.rs` | `MetaCxt::holds_any_metavariable` | 1 | S | A kept answer that no longer held would let a scan pass over a domain that holds a metavariable, and a candidate could be recorded unchecked. In every build a node never changes under its id, `MetaCxt::levels` only grows, and a lemma's own levels are numbered past `LEVEL_METAS_MOST`. |
| `crates/antt-elab/src/elab/shows/meta.rs` | `MetaCxt::level_names_as_solved` | 1 | R | The result of `level_names_as_solved` is used for messages only, so a mismatch would at worst misname levels in a printed text. |
| `crates/antt-elab/src/elab/shows/meta.rs` | `MetaCxt::node_set` | 1 | S | A set lent out non-empty would make a walk skip nodes; in every build `recycle`, the only way into the pool, clears each set before it is kept. |
| `crates/antt-elab/src/elab/shows/mod.rs` | `Cx::by_live_names` | 1 | R | It holds the names that prints keep from one context to the next to a fresh replay, down to depth 300. If they differed, a message or a goal could show a variable by another name: displayed text only. |
| `crates/antt-elab/src/elab/shows/mod.rs` | `Elab::fill_in_hover_types` | 2 | R | Each compares a hover entry's second printing with its first: a sampled closed entry's text and names, and the text of an open entry whose second term is the first (only where the type could not be read back anew). A difference means only wrong displayed hover text or links, and only where hover types are recorded. |
| `crates/antt-elab/src/elab/shows/mod.rs` | `Elab::goals_changed_from` | 1 | R | It holds the copy of the goals that outlives the task against the elaborator's own list. If they differed, a goal shown beside a refusal at a limit could be stale, missing or one too many: displayed text only. No verdict, step, kernel item or cache record reads the copy. |
| `crates/antt-elab/src/elab/shows/mod.rs` | `Elab::note_node_at` | 2 | R | Only a hover's displayed type text can be wrong (e.g. drifted binder names); a group that is elaborated with its types gets no record in the cache, and no verdict, step or kernel item depends on it. |
| `crates/antt-elab/src/elab/shows/mod.rs` | `Elab::note_the_arrows` | 1 | R | It holds the levels and entries of the live table of `let`s to the context, down to depth 300. If they differed, a hover's type could name the wrong `let` or miss one; only displayed text can be wrong, and only where hover types are recorded. |
| `crates/antt-elab/src/elab/shows/mod.rs` | `LiveNames::apply` | 3 | N | Nothing happens: the same condition is also tested in every build, which skips the step or sets `restart`, so the names are taken from the facts instead. |
| `crates/antt-elab/src/elab/shows/mod.rs` | `LiveNames::facts` | 1 | P | Out of range, the lookup's `expect` panics in every build when no kernel name is given; a stale slot left by a given name is cleared by `sync`'s restart. |
| `crates/antt-elab/src/elab/shows/mod.rs` | `LiveNames::sync` | 1 | N | Nothing goes wrong: the branch containing it already handles the case in every build by starting the display names over, costing at worst a little extra work. |
| `crates/antt-elab/src/elab/surface.rs` | `Surface::cons` | 1 | N | If an id were already bound, the new binding replaces the old in every build, so uses answer the binder now being entered; the assertion only reports the leak. |
| `crates/antt-elab/src/elab/surface.rs` | `tests` | 1 | T | Test code: compiled only under `#[cfg(test)]`. |
| `crates/antt-elab/src/evacuate.rs` | `(file)` | 1 | S | A faulty copy from the scratch region could silently change which term is checked. In every build `copy_out` holds each copy to its original by a second reading: the same form, its children the copies of the original's children. The audit's hashes add a reference, a field's name and levels, which the copy moves as it finds them. (No hash holds a binder's name: a wrong one would change shown text alone.) |
| `crates/antt-elab/src/fixity.rs` | `Resolver::assemble_chains` | 1 | N | If a node were reached twice, it would be rewritten with the same component list from the same links, leaving the tree unchanged and merely repeating work. |
| `crates/antt-elab/src/fixity.rs` | `Resolver::into_uses` | 1 | N | If a use were emitted twice, the second copy would come back with no parts, so its hidden-name check merely repeats harmlessly and it records no rows. |
| `crates/antt-elab/src/fmt.rs` | `Printer::real` | 1 | R | An unregistered group would be printed by the enclosing group's rules, giving over-indented, non-canonical layout; the output still parses the same, though the round-trip is only tested. |
| `crates/antt-elab/src/fmt/plan.rs` | `Plan::begins` | 1 | R | If a run began at a token that is not written, no later run would begin, so long lines would stay unbroken; the output still parses the same. |
| `crates/antt-elab/src/incr/key.rs` | `Binders::distance` | 1 | N | A wrong distance only changes the cache key, so the worst outcome is a cache miss; two texts still cannot share one key, because names and text are hashed too. |
| `crates/antt-elab/src/incr/key.rs` | `GroupKey::scoped` | 1 | N | A non-empty enclosing stack would be dropped, leaving uses of its binders unbound, so the group gets no key and merely goes uncached; nothing wrong is keyed. |
| `crates/antt-elab/src/message.rs` | `(file)` | 1 | R | The audit of messages against the typed values that they were made of. If a message's words had been changed with no word of it, a caller that reads the typed value would be told less, or other, than the words say; no verdict hangs on it. It is a check of AnTT's own conversion, and words each converted message a second time. |
| `crates/antt-elab/src/parse.rs` | `Parser::bump` | 1 | P | Past Eof, the next peek indexes beyond the token list and panics in every build; a parse stopping there keeps an Eof token later read as empty text. |
| `crates/antt-elab/src/report.rs` | `Shown::set_glued` | 1 | R | If `set_glued` ran after `set_normal`, a shown goal could pair texts of two different terms or hide a cut, which is only a wrong message and affects no verdict. |
| `crates/antt-elab/src/report.rs` | `Shown::set_normal` | 1 | R | If a second normal form arrived that reads as the glued text, the first would stay, so the report shows a stale normal form; only the message is wrong. |
| `crates/antt-elab/src/scope.rs` | `(file)` | 1 | L | No check: `OPS_CHECK_SHARE` is 16 with debug assertions and 1 without, so the walk that compares the operator index with the whole scope, which runs in every build, runs more often in AnTT's tests. |
| `crates/antt-elab/src/scope/binding.rs` | `Scoper::bind_unchecked` | 2 | P | If `bind_unchecked` and `var_of` made different variables (a `_` binder included), a pattern use would name no binder; the builder refuses it and the scope checker panics in every build. |
| `crates/antt-elab/src/scope/decls.rs` | `Scoper::module` | 1 | N | A mismatch would change nothing: only the builder's block number reaches groups and keys, and the scoper's own count of blocks is read by nothing but this check. |
| `crates/antt-elab/src/session/admit.rs` | `Elaborating::unscoped` | 1 | P | If the scope checker's table were left longer than the elaborator's, the next aligned push fails its hard assert, or a read of the missing row panics, in every build. |
| `crates/antt-elab/src/session/checking.rs` | `Checking::ends` | 1 | S | It calls `Tree::holds_its_rows_to`: the row of `session/tree.rs`. |
| `crates/antt-elab/src/session/entry.rs` | `admit_checked` | 1 | P | The path is handled: a release build reports the group refused with the error, and had admission already entered rows, refuse re-enters them and a hard assert panics. |
| `crates/antt-elab/src/session/functions.rs` | `(file)` | 1 | R | The constant that turns on the audit of shown calls (`audit_shown_calls`, called in `TaskCx::normal_forms`). A wrong call would be DISPLAYED: a text that misleads its reader, and no verdict, step, hash or record (terms are what they were). The audit evaluates the function at the arguments found and reads two values back for each call that it comes to, which is too much for a build that people run; AnTT's own tests pay it, and so does whatever a debug build is run on. It runs as the small task's last work, after the task's trace has been taken, by a reader of its own that records nothing and with the table's watch over rows set aside, so the reads, and with them the calls that are shown, are those of a build without it; a small task's steps are reported nowhere. It reads, counts and panics. |
| `crates/antt-elab/src/session/graph.rs` | `DepGraph::comes_after_what_it_reaches` | 1 | R | In another order a cached file could be passed over, or a module begun before its import and refused. The check sorts the whole graph, which this function is there to spare. |
| `crates/antt-elab/src/session/groups.rs` | `Elaborating::admit_group_here` | 1 | S | If group members sat in different blocks, all would take the first member's module prefix, but the builder's closer, which runs in every build, already refuses differing block ids. |
| `crates/antt-elab/src/session/prelude.rs` | `prelude` | 1 | S | Were the prelude to export `Axiom`, `Prim.Axiom.x` would change meaning with a `use` line; the prelude is compiled into AnTT, so one debug-build test run settles this for every build. |
| `crates/antt-elab/src/session/recorded.rs` | `Elaborating::admit_recorded` | 1 | S | An unrecorded read is already caught by the row watch, which runs in every build, writes no record or artifact and says so; this assertion merely adds a panic. |
| `crates/antt-elab/src/session/recorded.rs` | `Elaborating::admit_unkeyed` | 1 | N | Every build handles this path: the declaration is checked as usual, left uncached, and a note asks for a report, so nothing is reused or misreported. |
| `crates/antt-elab/src/session/rests.rs` | `audit_what_came_on_trust` | 1 | P | If a load on trust had noted no module for an item, nothing in AnTT would go by that. Whoever asks `session::on_trust_of` meets its own assertion, which runs in every build and gives no answer. The audit only asks early, at each run's end. |
| `crates/antt-elab/src/session/tree.rs` | `Tree` | 1 | S | The rows that denote modules are read twice: off the headers by the loader, and into the tables by the scope checker. In every build the scope checker takes a module that the loader fetched behind a row only if the tables lead to it (`Scoper::leads_to_a_module`, `Scoper::child_at`). So where the two differ a path is refused, or a module is loaded that no name leads to. |
| `crates/antt-elab/src/session/walks.rs` | `make` | 1 | N | A differential, and no guard. Every text module that is elaborated is first scope-checked with nothing elaborated, in every build, with an admitter that only declares names (`scope::NamesOnly`): the module's edges for paths go by that reading. The last such reading has the very tables that the real check has. With debug assertions the two must agree on the modules that the text's names lead into and ask for, where neither refused anything. (A check that runs in every build holds the real scope check to the names that the reading took for paths.) So in a build without this nothing happens, and it costs a comparison of two short lists. |
| `crates/antt-bytes/src/span.rs` | `LineMap::line_col` | 1 | R | A bad offset is clamped to the text's end or a character start, so at worst a message shows a wrong line or column; a panic would hide the error. |
| `crates/antt-bytes/src/span.rs` | `line_col_counts_and_a_test_build_refuses_what_is_no_position` | 1 | T | Test code: compiled only under `#[cfg(test)]`. |
| `crates/antt-terms/src/data.rs` | `(file)` | 1 | D | The line that mounts `data/as_stated.rs`, which compares what is derived from a `data` declaration with its signature. No verdict rests on what is derived here; without the check a fault in `derive` can print, hash or export another declaration than the one that the kernel was given. `crates/antt/tests/what_is_derived_is_the_kernels.rs` has the kernel type it for each core fixture. |
| `crates/antt-terms/src/globals.rs` | `Globals::debug_check_mentions` | 1 | S | A task that reads an unpublished item panics in every build, and the elaborator checks what the report says; the walk is quadratic in the items mentioning one much-used item. |
| `crates/antt-terms/src/globals.rs` | `PreparedItem::check_into` | 1 | D | The call of that check, in a task of its own, before the kernel is asked: as the row for `data.rs` `(file)`. |
| `crates/antt-terms/src/lib.rs` | `(file)` | 1 | L | The constant `DEBUG_ASSERTIONS`: whether the kernel crate was compiled with debug assertions, which only tests read; nothing runs. |
| `crates/antt-terms/src/stack.rs` | `StackBudget::at_thread_entry` | 1 | R | A caller's mistake, not AnTT's: a stack under one margin makes every probe refuse at once, and one under two leaves little room before they do. Both are honest resource refusals that the caller can handle, where an `assert!` would take its thread down. |
| `crates/antt-lsp/src/server.rs` | `Server::semantic_tokens` | 1 | N | It is only a tripwire on a path every build already handles: an overlapping token is dropped from the editor's coloring, and nothing else happens. |
| `crates/antt-matches/src/deriv.rs` | `Solution::new` | 1 | K | Two yeses about two different variables would make one solution step of mixed data. The J that is emitted from it is ill typed, and the kernel's check of the finished term refuses it. |
| `crates/antt-matches/src/judge.rs` | `handed_over` | 1 | K | What a wrapper of a judgment is about to ask of (the type and both sides of a conversion; the subject of "lives before") is handed to `Sem::debug_check` first, which has it typed. An ill-typed value there is a fault of the compiler of matches: an answer about it can send the derivation a wrong way, the term that comes of that is ill typed, and the kernel's check of the finished term refuses it. |
| `crates/antt-matches/src/judge.rs` | `witness` | 1 | K | The witness's second property: it converts with the value that it stands for. It costs steps, so it is asked only of an implementation that says so (`Sem::checks_what_computes`): the crate's own model does, and `antt-refiner` under `tools/cfg/audit-read-back.toml`. One that does not puts another value into the state, the emitted term no longer fits its equation's type, and the kernel refuses it. |
| `crates/antt-matches/src/state.rs` | `State::bind_again` | 1 | N | No check: it keeps the list of what has left the state, which the debug-only check of the state's invariants alone reads. Other builds keep no such list. |
| `crates/antt-matches/src/state.rs` | `State::columns_now` | 1 | K R | Every step brings the columns' own slots up to date (`State::through`), so a node's record takes their values as they are held. Were one owed a substitution, a recursion node's record would hold a column as it stood some steps before, and a call served there would be compared with that: it is refused though it is right, or the served term is ill typed and the kernel's check of the finished term refuses it. |
| `crates/antt-matches/src/state.rs` | `State::take_out` | 1 | N | As `State::bind_again`: it adds to the list that the debug-only check of the state's invariants alone reads. |
| `crates/antt-matches/src/statement.rs` | `body` | 1 | S | The test of the matches specification, 20.7, made only for an implementation that asks for it (`Sem::tests_leaves`; the crate's own model does): at each clause's leaf the body is read once more with the function as an opaque variable, and the kernel is asked, once the function is admitted, that the function at the leaf's left-hand side is that body. Were the equation false, the function would compute otherwise than one of its clauses says. The check of the written clauses that runs in every build (`crates/antt-refiner/src/matches/clauses.rs`) refuses such a function, but at a clause whose text it cannot read again. |
| `crates/antt-matches/src/unify.rs` | `check_the_state` | 1 | K | The state's invariants (a well-typed telescope; nothing names what has left it; every slot's value has its slot's type), checked after every step on a case's equations, and on the state that a split has just made for a case or a recursion node for what stands beneath it. The state is AnTT's own making, not the user's: a breach is a fault of the compiler of matches, the term that comes of it is ill typed, and the kernel's check of the finished term refuses it. It moves no verdict in a build that is right, and costs a typing of the whole state at each step. |
| `crates/antt-matches/src/unify.rs` | `put_the_witnesses` | 1 | K | Two lists that one walk of the telescope makes side by side are as long as one another. Only a change to the two functions that make them could break it, and they are sealed in this module. Lists of unequal length would pair an entry with another's witness; the emitted term is then ill typed, and the kernel's check of the finished term refuses it. |
| `crates/antt-process-sys/src/lib.rs` | `set_signal` | 1 | N | signal(2) fails only for an invalid signal, and the one call here passes a standard one; if refused, the old handling of that signal stays, touching no verdict or report. |
| `crates/antt-refiner/src/items.rs` | `El::put_def_with` | 1 | D | What the session keeps of an item is held to the terms that were sent to the kernel. Every build does so for types, declarations and all bodies but those of sealed definitions whose type ends in a path; these are held with debug assertions alone, which saves up to 0.6 % of a check. Were such a body kept otherwise than it was judged, the statement would stand as proved, and a text that unfolds the proof, or a cached file, would have a term that no kernel has checked. `antt-core` checks it again. |
| `crates/antt-text/src/binary.rs` | `Encoder::con_ref` | 1 | S | A wrong index kept for a constructor would write another one; the read-back, run in every build, compares what it reads with the item's own and refuses the bytes, so nothing is cached. |
| `crates/antt-text/src/binary.rs` | `Encoder::def_ref` | 1 | S | A wrong index kept for a definition would write another one; the read-back, run in every build, compares what it reads with the item's own and refuses the bytes, so nothing is cached. |
| `crates/antt-text/src/binary.rs` | `Encoder::encode_node` | 1 | N | A child written after its parent would encode a wrapped or zero distance, which every reader refuses, so the file is unreadable and the work is redone; nothing is misread. |
| `crates/antt-text/src/binary.rs` | `Encoder::level` | 1 | S | A wrong index kept for a level would write another one; the read-back, run in every build, compares what it reads with the item's own and refuses the bytes, so nothing is cached. |
| `crates/antt-text/src/binary.rs` | `Encoder::name` | 1 | S | A wrong index kept for a name would write another one; the read-back, run in every build, compares what it reads with the item's own and refuses the bytes, so nothing is cached. |
| `crates/antt-text/src/binary.rs` | `Encoder::record_ref` | 1 | S | A wrong index kept for a record would write another one; the read-back, run in every build, compares what it reads with the item's own and refuses the bytes, so nothing is cached. |
| `crates/antt-text/src/binary.rs` | `Encoder::sort_ref` | 1 | S | A wrong index kept for a sort would write another one; the read-back, run in every build, compares what it reads with the item's own and refuses the bytes, so nothing is cached. |
| `crates/antt-text/src/data.rs` | `build_sig` | 1 | S | A repeated sort name could make a constructor type name the wrong sort while the signature is built, but such a text is wrong: `Session::prepare_all` refuses it before the call, and the kernel refuses the duplicate name (`names_free`) before that item is admitted. |
| `crates/antt-text/src/pool.rs` | `Ticket::work` | 1 | P | Working another session's load would hand back its Checking and fates, but `finish_checking` refuses a foreign Checking with a hard assert, panicking in every build before any outcome is built. |
| `crates/antt-text/src/print.rs` | `Printer::capped` | 1 | R | With text already in the buffer the cap would cut the print early: a shorter message, no verdict; both callers pass an empty string. |
| `crates/antt-text/src/scope.rs` | `Declared::insert` | 2 | S | A name that takes a constructor's name or is registered twice would misdirect later lookups, but such a text is wrong: `Session::prepare_all` refuses it before the call, and the kernel refuses the taken name (`names_free`) when that item is checked. |
| `crates/antt-text/src/scope.rs` | `Declared::insert_con` | 1 | S | A constructor that shares its name with a definition, sort or record of this load makes the text wrong: `Session::prepare_all` refuses it before the call, and so does the kernel's rule for constructor names. |
| `crates/antt-text/src/scope.rs` | `ProvisionalCons::insert` | 1 | S | A second constructor of the same name would overwrite the first, so a later boundary might apply the wrong one, but such a text is wrong: `Session::prepare_all` refuses it before the call, and the kernel refuses the declaration for the repeated name. |
| `crates/antt-text/src/session.rs` | `Session::admit_prepared` | 1 | N | Nothing happens: release reports the first error as the sequential checker does; debug additionally surfaces a kernel panic past it, which if unconditional would let scheduling decide a verdict. |
| `crates/antt-values/src/hold.rs` | `(file)` | 1 | D | The switch of the whole hold: a term is held to the value that it was made from, so that no variable stands where another was found. Every build holds what typing does not force: what a look-up has found, what is passed for a block's parameters, lifted and closed terms, and a call that is put for a written body. With the switch all finished terms, readings and solved pairs are held too, which costs 8 to 9 % of elaboration. Without it such a term goes to the kernel, which refuses it if it is ill typed; a well-typed one is admitted, and may state or compute something else than the text says. In every build two values that were built at a type that is stuck or sealed are passed over, since no rule tells them apart there. No step, read or byte turns on it. The same switch has four accessors of values ask for their argument's kind (`place_of`, `held_at`, `count`, `scope_of`; the others ask in every build); in every build that would cost about 1 %. Without it a value of another kind is read as a wrong number: a panic, a refusal, or a well-typed term that says something else than the text. The builds differ on purpose where AnTT is at fault: with the switch such a term is refused as AnTT's fault, also if the kernel has refused it first; without it the kernel's refusal is told as the text's. |
