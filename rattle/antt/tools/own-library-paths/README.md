# own-library-paths

`own_library_paths.py` writes the paths of the `use` and `from` lines of AnTT's texts whole, so that each begins with a library's name.
In a file below its library's root, `from Top use T` becomes `from c.Top use T`, where `c` is the file's own library.
Its docstring lists its options.
It needs Python 3.8 or later, and no antt.

## Why

The rule is Rust's.
Under that rule a path's first name is looked up in the scope of the module that writes it: its `mod` children, what its `use` lines bring, its declarations.
After those come the libraries: the file's own, by its name, and the declared dependencies.

Until that rule was built (stage C of the decision), a first name that was no library's meant a module at the top of the file's own library, from whatever file.
Under the rule such a path is refused below the root, or means something nearer.
A whole path, `from c.Top use T`, is read alike before and after.
So the texts were rewritten first, in ordinary changes, and the change of rule broke nothing that was in the tree.
The tool stays for a project that still has texts of the old form. It changes `use` and `from` lines alone: a path in a TERM whose first name is both a library's and a `mod` child of the file, `store.X.s` beside `mod store`, meant the library before the rule and means the child under it, and the tool says nothing of it.

## How to run it

```
python3 tools/own-library-paths/own_library_paths.py --beside port/cubical cubical port/cubical/overrides .
python3 tools/own-library-paths/own_library_paths.py --check --beside port/cubical cubical port/cubical/overrides .
```

The first rewrites every text of every library under AnTT's folder.
The second changes nothing, prints each line that the first would change, and exits 1 if there is one; `devloop.sh` runs it.
A line that it prints is mended by the first command, or by hand as the line says.
For another project, name its folder in place of `.`: the tool goes by the `antt-project.json` files that it finds there.
Name the folder that holds the project file, not a library's own folder of texts.
A run that finds no folder of texts to look at exits 2, and so does one that is sent to a folder of texts that is not there.

A project file may mount a library of another tree, by `..` or through a link, as `port/seplogic` mounts `port/collections`.
The tool touches only what lies in the folders that it was given, links resolved.
Such a library's name counts as a library in reach, and its texts are not looked at.

`--beside` is for texts that lie in no library's folder and are read as modules of one.
`tools/agda2antt` splices the hand-written texts under `port/cubical/overrides` into modules of `cubical`, with their `use` lines.

`--project FILE` is for libraries that a program makes up, so that no `antt-project.json` lists them.
FILE has that file's form.
Its own folder counts as given, so the texts lie there or in a folder that is named as well.

## What it writes

For each `use` or `from` line the tool works out what the former rule answers, from the project file and the `mod` lines of the library's root:

| the path's first name | means | the tool |
| --- | --- | --- |
| the file's own library's name, or a declared dependency's | that library | leaves it |
| `Prim` | the prelude | leaves it |
| anything else, in the root, `src/Lib.antt` | a child of the root, which is in the root's scope | leaves it |
| a module at the top of the file's own library, below the root | that module | puts the library's name in front |
| anything else, below the root | nothing: AnTT refuses the line today | leaves it, and says so |

Behind `use package.` the next name is judged in the same way, in a root too: there it will be read among the libraries alone.

The last row is for texts that are meant to be refused, such as `from other.K use x` where `other` is a library that the file's own does not declare.
Under the new rule such a first name may come to mean a child of the file, or a name that another leaf brings, so a fixture for today's refusal may then be admitted.
A reserved word that stands alone and unescaped, `from in use T` or `from package.in use T`, is in that row too, whatever the root declares.
A module at a library's top that no `mod` line declares, because a plug-in states it, is named in the library's entry of a `--project` file: `"top-modules": ["proofs"]`.

The tool reads a text's header by the grammar of `docs/packaging.md` §1.1: marks, groups and lists over several lines, arguments, `as`, `syntax` leaves, escapes `«…»`, both kinds of comment.
Beyond the first name it does not ask whether the path leads anywhere.
It passes over core texts (`.core.antt`), where `use` is a name like any other.
If a header does not follow the grammar, the tool names the line, leaves it and what stands below it, and exits 1.
So it does for a text that is not UTF-8, and for one that is a link out of the folders that it was given.
It reads every text before it writes the first, and writes each under another name, which it then moves into place.

One file can be a text of two libraries, through a link.
If both want the same of it, the tool writes it once.
If they want different paths in it, as with `from Top use T` where each has a `Top` of its own, no one text serves both: the tool leaves the file, names it, and exits 1.

## Lines that want `package.`

A whole path's first name is a library's, and under the new rule something nearer may cover it.
The tool writes `package.` in front of a path whose first name is spelled like

- a `mod` child of the file;
- a name that another leaf of the header brings, on another line or in the same group (a leaf's own name is no candidate for its own path: `use store` reads the library);
- a declaration of the file: a definition, a data type or one of its constructors, a record, a ruleset, or what an `open` line brings.
  A record's field and a `where` function are no names of the module, and do not count.
  The tool finds blocks by AnTT's layout rule and reads no terms.

It cannot see a child that a plug-in states for a module, since no text holds it.

`from store.X use S` beside `mod store` becomes `from package.store.X use S`.
Until AnTT counts the word behind `use`, the lexer drops it and `antt fmt` strips it.
For that time `--leave-covered` leaves those lines as they are, lists them, and exits 1 if there is one.

## What it does not reach

- Texts in the strings of Rust tests, and code in documents.
  `rewritten`, the function that rewrites one text, can be called on them from Python.
- What a program writes.
  `tools/agda2antt`, `tools/carry-nat` and `tools/carry-text` write whole paths themselves.
- A text that keeps a short path on purpose, such as a fixture for the refusal: name it in a list for `--keep`.

## What stays short on purpose

These tests keep a short first name below a root.
The change that builds the rule is to rewrite each. Most of them show the short form, so a rewrite now would leave them green with nothing to show.
How the list was drawn: a scratch line in `Tree::find` (`crates/antt-elab/src/session/tree.rs`) wrote down each first name that resolves to a child of the library's root where the module that writes it is not that root, with the name of the running test. Under it ran every test program that `devloop.sh --landing` runs, with all their tests, and the made-up projects of `copies_oracle` and `one_session_oracle`. No other test wrote such a name then. The line sees what comes through that function, which the `use` lines of texts do; a short name that a host hands over as data may take another road, and was not looked for. The eleven other programs that `--landing` leaves out were searched for such lines by a pattern, which found none.

In `crates/antt-elab/src/tests/`:

| test | why it stays short |
| --- | --- |
| `modules::a_name_behind_a_qualifier_leads_into_a_module_below_only_if_it_goes_there` | it is about `use A as Q`, a module written from the top of its own library |
| `modules::a_path_in_a_dependency_is_read_as_the_dependency_reads_it` | a short path means the writing library's module, though the session's own library has one of that path |
| `modules::in_one_session_each_library_is_reported_as_its_own_check_reports_it` | `Util` is `one.Util` in `one` and `two.Util` in `two` (the helper `three_libraries`) |
| `modules::a_resolver_used_for_two_checks_reads_each_text_anew` | shows nothing of the short form, and shares `three_libraries` |
| `modules::a_run_over_a_cache_says_what_a_run_without_one_says_after_edits_to_the_tree` | the same |
| `modules::libraries_with_declared_dependencies` | a short import and a whole one meet at one module: `use Main` beside `use app.Main as M` |
| `plugin_tree::a_plug_ins_root_is_a_library_with_dependencies` | a plug-in's texts find their own library's modules by plain names: `from Own use t` |
| `plugin_tree::a_stated_import_is_held_to_the_tree_of_another_root` | the same text |
| `plugin_tree::a_checked_file_does_not_outlive_the_tree_or_the_dependencies` | the same text |
| `attack_priv::plain_names_over_a_project_reach_nothing_private` | it attacks by both spellings, in text and as data |
| `a_hosts_handle::why_a_use_line_names_no_module_is_told_as_data` | it pins what a host is told of `from A use w` in `Shelf.B`: written `A`, module `Shelf.A`. It landed after the list was drawn, and is here by its author's word and a reading |

In `crates/antt/tests/`:

| test | why it stays short |
| --- | --- |
| `cli_imports::an_advised_import_names_the_module_whole` | the advised line writes the path as the file's own line does, here `from A.B use b1` |
| `cli_dir_cache::a_dependency_declared_in_the_project_file_changes_what_a_cached_module_imports` | `use b.X` means the file's own module until `b` is declared, then the library's |
| `cli_how_a_path_begins::behind_the_word_a_use_path_begins_at_the_libraries` | `from Top use T` beside `from package.Top use t`: the refusal of the second must not turn on the first. Under a scratch form of the new rule this test goes red: where the short line stands first it stops the file, and the refusal of the `package.` line is never printed. It is to be rewritten with the rule |
