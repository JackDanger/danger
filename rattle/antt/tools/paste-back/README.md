# paste-back

`paste_back.py` pastes what AnTT prints back into the text, at the place where AnTT printed it, and counts what AnTT then refuses.
Its docstring lists its commands and options.
It needs Python 3.10 or later.

## Why

AnTT's user is an agent, which pastes what a goal or a refusal shows back into its text.
A print that can't be read back is bad.
Thirteen known faults had that harm ("a print that can't be read back"), eight of them about names.
This tool is the measure for their cures: run it before a change and after it, and `compare` the two runs.

## How to run it

```
python3 tools/paste-back/paste_back.py --antt PROGRAM --tree . --out OUT --jobs 12 signatures goals refusals commands advice lines sentences
python3 tools/paste-back/paste_back.py compare before/rows.jsonl after/rows.jsonl
```

PROGRAM is a release build of AnTT.
OUT must lie outside the tree, and on the same file system if the copies are to be hard links.
The run prints a summary, and leaves it in `OUT/summary.txt` beside `OUT/rows.jsonl`.
Its exit status is 3, and the summary says "THE RUN IS NOT WHOLE", if somewhere AnTT gave no report (it crashed, or did not end within `--seconds`) or the tool failed on a file.
For a consumer's texts, `--tree` is a folder that holds the consumer's project and every library that its project file names, and `--project` is the project's folder below it. `refusals` and `sentences` also want a folder of refused texts, `--rejects`, inside a project: for a consumer that has none, name a folder of its project that does not exist, `--rejects PROJECT/none`.
`refused ROWS.jsonl` prints the rows that AnTT refused, the harness's own faults among them, and `rows ROWS.jsonl` prints all.
With `--no-texts` the rows have no print, no message, no variable's name, no `beside`, no `asks`, no `written` and no `stood`, for a consumer whose texts may not leave the machine.
Files' and definitions' names stay, and so does `kind`, which holds this tool's words and the names of AnTT's kinds alone.

At 12 jobs, all three makers over `lib`, the three ports and the reject fixtures (552 and 565 files) took 9 to 15 minutes, as the machine was loaded.
Of that, signatures took 42 seconds and refusals half a minute.
Signatures and goals over Rattle's logic took 18 minutes.
That was before the tool made a hole again by itself (below).
With that step, goals alone took 45 minutes over `lib` and the ports and 64 minutes over Rattle's logic, side by side at 12 jobs each, on a machine of 76 processors whose load was 100 to 220.
`--most 6` or `--only Data/Finset` makes a quicker run for a first look.
`--as-written` leaves each clause's left-hand side as it is ("What a check is", the last paragraph on `goals`): that is the text that an author has, and more of its prints mention a variable "(not in scope)".
`--alone` makes each hole of the maker `goals` as its file's only hole ("A hole alone in its file", below). It is slow: one file of the cubical port with 112 holes took a minute at 8 jobs, of which one job worked; a script that made the same holes one by one took 41 minutes at 4 jobs for the 25,232 goal holes of `lib` and the cubical port. It is meant for a night's run, or with `--only` for the files at hand.
`--places LIST` makes only the holes of LIST, each as with `--alone`; `--most` has no effect. LIST holds rows of an earlier run over the same texts: a hole is known by its `file`, `span` and `declaration`, and the rows' other fields are not read. So a run over everything can be made once, and the holes that matter (those with a long goal, say) made again under each new build. A file's listed holes go in lots of eight, each a job of its own. If a listed hole stands at no place of the text, or in another definition, the list was made for another text: its lot has one row that says so, and the run is not whole (exit status 3). A list that names a file which the projects do not have is refused at once. LIST is read before anything is deleted, so it may be `OUT/rows.jsonl` itself, which the run then replaces.
With `--places`, `--beside OTHER` gives each hole to a second program too. A worker asks both programs for their report of the text with the one hole in it, one right after the other, and they go first by turns; only then does it paste what each showed. OTHER has its own copies and cache, and its rows and summary are left in `OUT/beside`. `compare OUT/rows.jsonl OUT/beside/rows.jsonl` then also tells lengths, steps and seconds ("How a comparison is read").
Once it has found files to work on, a run deletes `OUT/work`, `OUT/rows.jsonl`, `OUT/summary.txt` and `OUT/beside`.
AnTT needs some 4 GB of address space to start, so a `ulimit -v` under that stops every call.

## What a check is

Each maker makes prints, pastes each back where it was printed, and writes one row for each print.

**signatures.**
After each definition of a file or of a `mod _` block the tool puts a copy of its signature, as the source writes it, with a hole for its body.
The hole's goal is the print, with the signature's leading implicit binders in front of it, each as the goal's context shows it.
Then the copy gets the print for its type and the definition's name for its body, with the levels and the leading implicit arguments written out.
It is admitted only if the print reads back as a type that the definition has.

**goals.**
The tool makes holes in real clauses: a clause's whole right-hand side, the body of a `λ`, the body of a `let`, a case of an `elim`, a parenthesized argument, and the last argument of an application.
It makes them in `where`-bound functions and in `mod _` blocks too.
Each hole's goal is a print, and so is the type in each line of its context whose variable is in scope.
Then the hole becomes a probe:

```
{! let c·0 : LINE 0 = x0 in let c·1 : LINE 1 = x1 in let hh : GOAL = ?q in hh !}
```

So AnTT reads each print at the very place, under the binders that are in force there.
It compares each line's type with its variable's, and the goal with the type that is expected there.
AnTT judges each probe of a declaration alone (`docs/elaborator/s4-bidirectional-rules.md` §4.7), so one refusal hides no other hole's verdict.
A refusal has a span, which says which print of the probe it is about; that print is taken out, and the rest is asked again.
Two holes of a definition that show the same context have its lines asked once.

*A goal laid out by shape.*
A long goal is printed over several lines, its computed form first, or its stated type where nothing computes (`by_shape` in the report).
That display is a print of its own, `shape`, beside the goal as stated.
It is pasted as `antt check` prints it, lines and all, in a probe of its own: `{! let hh : LINES = ?q in hh !}`.
Each line after the first is set further in by the column of the place, as an author would set it who pastes there.
A display that leaves something out holds `…`, and is marked so.
At the second hearing too it is asked by itself, apart from the goal as stated.
A hole that shows a display only when it is made by itself gets the row then.

*A text filled over lines.*
Where one line would be too wide, `antt check` prints two texts over several: a goal's type as stated, after `(computed from:` under its computed form (`stated_lines` in the report), and the type of a line of the context, behind `name : ` (`type_lines` in the line's entry).
Each is the one-line text with line breaks in it. The one line has its row, `goal` or `context`, but an author no longer sees it there.
So the lines are a print of their own, `stated-lines` or `context-lines`. They are pasted as `antt check` prints them, the later lines six columns in, or four, and then further in by the column of the place.
They stand where the one line stands, `let hh : LINES = ?q in hh` and `let c·0 : LINES = x0 in …`, and are held as it is. Their probes are their own, and are asked when every other print of the turn's holes has its verdict: so what is asked before them is what version 20 asked.
The row's `on_one_line` says how the same text stands on one line, in the words of `compare`: "read back", "not read back" or "not judged".
A refusal where the one line has read back is the line breaks' fault: the summary counts those in a line of its own.
Since version 23 a goal's normal form has such a row too, `unfolded-lines` (`unfolded_lines` in the report), beside the row `unfolded`. A value and a face's value that `antt check` prints over lines (`value_lines`, a face's `lines`) have no second row: the row `value` or `boundary` is pasted in those lines.
A list of one line is the one-line text, and has no row.
A hole that shows such lines only when it is made by itself gets the row then. If it shows them only beside other holes, the row is "not tried", in the words "nothing is printed".
A goal has its stated type in lines only under a computed form. So what holds of a second form holds of those lines ("What it cannot reach", "A second form as a hole shows it alone"): beside holes in other definitions a goal can lack the computed form, and with it the lines, that an author sees who makes one hole.
Over Rattle's logic (906 files, with debug assertions, 85 minutes at 10 jobs; `--most 6`, so a sample: at most six holes of a definition): all 996 stated types that were pasted in lines read back, and 1,353 of 1,359 context lines' types.
The other six hold blanks, and are refused on one line too, in the same words. So no refusal was the line breaks' fault.
Over `lib` and the three ports, with the same build and `--most 6`: all 306 stated types and all 550 context lines' types read back.
(Those runs asked a hole's lines after that hole's other prints, and not yet after the whole turn's. Over the 227 files of the control both forms give the same rows, byte for byte.)
*A control,* over 227 of the files of Rattle's logic: a wrapper dropped the middle word of the middle line from every such list in AnTT's reports, before the tool read them.
None of the 298 stated types and none of the 253 context lines' types then read back. Unspoiled, 298 and 247 do.

*A goal's second forms.*
The report gives up to two more forms of a goal's type: `computed`, the type computed only where something fires, and `goal.normal`, its normal form.
`antt check` prints one of them after the goal, on the same line if the two fit it: `(computed: …)` if there is one, and else `(unfolded: …)`. Under a display by shape it prints neither on that line.
Each is a print of its own here, `computed` or `unfolded`, and is pasted in a probe of its own, as a display by shape is. So an `unfolded` row of a goal that also has a computed form is a print of the report's, and none of `antt check`'s, unless the computed form is not shown whole.
Either is left out where it would read as the goal does. The computed form is also left out where it could not be made within the display's steps; why there is no normal form, the report says in `normal_note`.
A hole that shows a second form only when it is made by itself gets the row then.

*The rest of a goal's record.*
A goal shows more than types, and three more things are prints of their own here. Each has a probe of its own, which writes a type beside the print: the row's `beside`.

| `what` | the print | the probe | what a refusal says |
|---|---|---|---|
| `value` | what a defined entry of the context stands for, the `v` of `n ≔ v : T` | `let v·0 : (i· : 𝕀) → (T) [ i· = 0 ↦ n \| i· = 1 ↦ v ] = λ _. n in …` | The constant path at `n` ends in `v` only if the two convert. `BoundaryMismatch` at the `λ`: the value was read, as something else |
| `boundary` | what the filling has to be on each face, `i = 0 ↦ a \| i = 1 ↦ b` | `let hh : (GOAL) [ i = 0 ↦ a \| i = 1 ↦ b ] = ?q in hh` | What has that type is on each face what the print says, and AnTT holds that to what the place requires. `BoundaryMismatch`, wherever it stands: read as something else |
| `given` | what is assumed at the hole: the symbols of the definitions that unfold there, then a cofibration, `Υ f ∧ Υ {g, h} ∧ i = 0` | `unfold f g h in let gg : [ i = 0 ] → (GOAL) = [ i = 0 ↦ ?q ] in gg` | A partial element can be used only where its face holds. `TypeMismatch` at `in gg`: the face was read, and does not hold there. A symbol's NAME is what is pasted, after `unfold`: that it is read as a definition which may be unfolded there is all that is asked of it |

So a value is held to what it stands for, up to conversion, and not only to a type. A boundary is held so ON THE FACES THAT THE PRINT NAMES.
Every value and every boundary gets the second hearing too, whatever the first said: beside `?q` a face that the place does not require is held to nothing, and with the term put back it is held to the term.

*What these three do not see* (the prints of 13 files were corrupted before they were pasted):
- **A face that a boundary leaves out**: 685 of 685 prints with a face dropped still read back. Of faces that were added, 53 of 158 did, and 2 of 7 that were flipped. A wrong TERM on a named face is refused, unless it converts.
- **A symbol of a `given` line** is only read as the name of a definition that may be unfolded there: another such name passed 4,095 times of 4,836, and a conjunct that was dropped always. Nearly all `given` lines of `lib` and the ports are symbols alone (36,889 of 36,983), so the summary counts those with a cofibration apart. A cofibration is held: flipped 0 of 21, a face added 0 of 2,152.
- **A value in a pretype** (`plainly`) is held to its type alone: another value of that type passed 39 times of 39. The summary counts them apart.
If the type beside a print is itself marked, or mentions a variable that the text does not name, the row is "not tried": nothing would be learned of the print. So it is if the probe is refused and that type's own row, the goal's or the line's, is refused too: "the type beside it does not read back".
A boundary one of whose faces shows words in the place of a term ("the function's value where …") is "not tried", in the words "nothing is printed".
A `given` line with a symbol inside its cofibration, and not before it, is "not tried".
No path runs in a pretype. So a value whose type is one is asked again as `let v·0 : (T) = v in …`, held to its type alone, and its row has `plainly`.
A value is asked once for the holes of a definition that show the same context with the same values.
A hole that has to be made again by itself for one of these rows alone ("A hole by itself", below) is made in a later turn than the others, and gets no row of another kind for what it shows then: so the rows of the other kinds are what version 7 made.

*A hole by itself.*
As many holes are made at a time as do not stand inside one another, up to 24 in a definition (`--most`).
A hole takes away what the term there decided, so beside it another hole of its definition can show a blank.
With `dep : (n : ℕ) → Vec ℕ n → T` and a variable `k` in scope, the goal of `?b` in `dep ?a ?b` is `Vec ℕ (?0 k)`, where `?0` is the other hole; in `dep (suc k) ?b` it is `Vec ℕ (suc k)`.
Such a blank is this tool's doing, and a print that holds one says less than the hole would show alone.
So each hole with a print that holds `?N` is made once more, with no other hole in its definition.
(Until then the row is marked `?N`, or by another mark that the print holds: see "The verdicts".)
What the hole shows then replaces those prints, and is marked, pasted and judged like any other.
If AnTT refuses the hole by itself, the rows of those prints are "not tried".
The hole's other rows stay as they were.
Lines that holes show by themselves are not compared with one another, so one line can be asked for several holes.

*The second hearing.*
Many definitions of a file have holes at a time.
A definition with a hole does not compute, what the term at the hole decided stays open, and nothing with a hole is given to the kernel.
So the refused prints of each place, and every print that holds a blank, be it `?N` or the printer's own `_` (both below), are asked once more in a text without a hole: round brackets for the probe's, the term that stood there for `?q`, and no other change to the file.
The definition is then admitted, by the kernel too, or it is not, and the row's verdict is taken from that run.

*A blank that stays.*
Even by itself a hole takes away what the term there decided, so its goal can still hold `?N`.
AnTT reads `?0 k v` and, as a level, `?ℓ3` as it reads `_`, so such a print is pasted as it stands.
Beside the probe's own hole a blank may stay open without harm, so each such print gets the second hearing whatever the first said: there the definition is admitted only if every blank is decided.
"Read back" says less of such a print than of one with no blank: its words parse, their names are in scope, and some filling of the blanks fits.
A print that is one blank and nothing else says almost nothing: 149 of the 9,944 below are such.

*The printer's own blank.*
AnTT shows a stuck eliminator as the call of the function that it was compiled from, and writes `_` for an argument that the function never uses: `len ℕ _ xs`.
AnTT reads that `_` as a blank.
Nothing uses it, and often no type mentions it, so pasted back it can stay undetermined for ever.
Beside the probe's own hole that does no harm, so a print that holds one gets the second hearing too, whatever the first said.
So does a print whose probe writes a type beside it that holds one.
Where something decides the `_`, as the type of `v : Vec A n` does in `g _ v`, the print reads back; where nothing does, it is refused as `Unsolved`.
The other holes do not cause it, so no hole is made again for it.
The row's `underscores` counts them: each bare `_` that stands as a term, be it an argument, a field's value or the whole print.
Not counted are a binder (`λ _ x.`, `λ (_ : A).`, `(_ : A) → B`, `let _ : A = …`, a line's `(_. A)`, a tube's `φ ↦ _. t`), what stands before the `↦` of a case (`elim … [ con _ x ↦ … ]`), a name that holds the character (`◌∷◌`, `a_b`) and the variable `_@0`.
Nor is a `_` right before `…`: AnTT cuts a long print at a byte, so that `_` is most likely what is left of a name such as `◌∷◌`.
It cannot be told from an argument, but such a print is marked and never pasted.
They are told apart by this tool's own tokens and brackets, not by AnTT's parser.
56 of the 306,185 prints of a run over Rattle's logic held such a `_`, in 24 files.
24 of them are marked, for a `‹` that they also hold.
The other 32 (22 computed forms, 7 goals as stated, 3 unfolded forms) are refused as `Unsolved`.
In a run over `lib` and the ports none of 789,223 prints held one, so no verdict moves there.
In 11 more prints of the first run and 6 of the second a `_` stands right before a cut, and is not counted.
*A control:* a wrapper wrote `_` for the first argument of two made-up functions in AnTT's reports, before the tool read them.
The four prints of `walk _ v h k`, where `v : Tag n` decides the `_`, read back; the four of `depth _ k`, where nothing does, were refused as `Unsolved`.
AnTT itself printed no `_` that a later argument decides in the five made-up functions that were tried: it showed the argument, or left the eliminator as it is.

*A hole alone in its file* (`--alone`).
A definition with a hole does not compute. So beside holes in other definitions a goal, and above all its second forms, can be less computed than what an author sees who makes one hole ("What it cannot reach" has figures).
With `--alone` each hole is its file's only hole from the first, and none is made again. A print of it that still holds `?N` is pasted at once, and gets the second hearing.
Its rows have `only_hole`, and the summary has a line that says so.

Before any hole is made, each clause is made to bind the implicit arguments that it passes over, `f {a = a} x = …`, since nobody can paste a goal that mentions a variable "(not in scope)".
So the prints are those of that text, not quite the tree's.
A definition that AnTT refuses with those binders keeps its clauses; if the file stops with them, all its clauses stay.
With `--as-written` that step is left out, and the rows have `as_written`. Over `lib` and the ports, 8,118 of 180,360 goals as stated then mentioned such a variable, and 24,358 of 734,599 prints; with the step, 838 and 2,865.

**refusals.**
For each text under `fixtures/surface/reject` and each error in its report that has `expected` or `actual`, the text at the error's span gives way to a probe that holds the term.
Three things are held: the term parses, its names are in scope, and (since version 13) its labels name something.
"Read back" means that the file parsed and the probe's refusal, if it had one, was neither of the kind `Scope` nor one of AnTT's sentences on a label that names nothing (below, "sentences").
The term is most often a type that stands where a term of that type stood, so nothing more can be asked.
That holds of a term with a blank too: whether some filling fits is not asked here (22 of the 29 such terms read back).

**commands.**
`antt type FILE NAME` prints for a reader who writes after the file's last line, so there the print is pasted. It is asked of each definition of the file, those of its `mod _` blocks too, whose types it gives closed over the block's parameters; not of `where`-bound functions.

```
pb·t0 : {A : T} → {x : A 0} → B
pb·t0 {A = a·0} {x = a·1} = the name {A = a·0} {x = a·1}
```

The print's leading implicit arguments are handed on by name. Left to AnTT, one that stands only under a call, as `A` does in `{x : A 0}`, stays undetermined: that was so for 54 types of the ports.

`pb·t0` is admitted only if the print reads back as a type that the definition has, up to conversion, and up to the order of its implicit arguments.
A refusal inside the print is the print's, and so is a `TypeMismatch` at the name: the print was read, as another type. Any other is the harness's own, unless the control is taken: the same two lines with the signature as the source writes it (the row's `control`). A block's definition has no control, since its signature leaves the block's parameters out.
The prints of `lib` were falsified before they were pasted. Still read back: a changed level 0 of 344, a leading implicit binder dropped 0 of 286, added 0 of 562 or made explicit 0 of 286, the whole type made a function's 0 of 562.
Over `lib` and the ports, in eleven minutes at 12 jobs: all 22,404 types read back.
`crates/antt/tests/printed_types_read_back.rs` holds the same in the gate, over `lib`, the accept fixtures and part of the ports.

*`antt nf` has no row.* A first try pasted the normal form under the definition's signature and asked `antt nf` for it again. It was withdrawn: that compares the print with itself, so 34 of 182 falsified normal forms still read back. And a normal form sees through seals, which the signature does not, so 33 right ones of `lib` were refused; AnTT's report tells the `unfolding` line that helps (`unfolding_help`) for 24 of them.

**advice.**
Of an implicit argument that nothing determines AnTT says what to write: `to decide it, write: map {B = ▢} with ▢ : Type 0`. The report gives that as data (`obligations[].decided_by`): the edit, the place that it is to stand at, the slot's type.
Admitted text has no such argument, so the tool makes some. After the file's last line it writes a function that forgets its argument's type, and hands it each name that the file's clauses write, as the file writes it:

```
pb·k {ℓ} : {C : Type ℓ} → C → pb·U        pb·d0 : pb·U
pb·k c = pb·u                             pb·d0 = pb·k (NAME)
```

Where NAME has implicit arguments or levels, nothing determines them, and AnTT advises an edit for each. The edit is the print (`what` is `decide`).
It is made as told, in a declaration of its own, with `_` for `▢`, or `0` where the slot is a level's. (Not a hole: beside a hole AnTT lists what hangs on it under the hole, and no longer as undetermined.)
It has read back if three things hold:
- its head is the name as the file writes it at the edit's place, else the row is refused with this tool's kind `AnotherHead`;
- AnTT refuses nothing in the declaration;
- the report no longer lists that argument as undetermined, else `StillUndetermined`.

So what is held is the edit's head, the binder's name, the braces and the place.
An edit that holds `…` (arguments that it passes over) is marked, and not made. `pb·k`'s own arguments are undetermined too: those edits are left out.
A name that draws no edit has a row too, "not tried", which says why: it is not in scope after the file's last line (a variable, a `where`-bound function), it is a keyword, AnTT refuses it bare, nothing of it is undetermined, or AnTT advises no edit.

Over `lib` and the ports, in under two minutes: 33,334 edits, 10,539 of them distinct, 18,081 for a level: all read back. 21,860 names drew none, 18,688 of them for their scope.
With an antt from before a known fault was cured, an earlier form of this maker met 48 heads that were another name than the file writes; 14 of those edits AnTT refused, ten for a name out of scope and four because the name meant another item there.
The edits were falsified before they were made. On the form that stands, over the same texts, none still read back: the braces and the binder dropped 0 of 15,253, a binder that the head lacks 0 of 15,253, another binder of the same head 0 of 9,396, the group written twice 0 of 15,253.

*What it does not reach.*
- **The place.** It is always after the file's last line, and the head always stands bare. No local hides a name there, and no `open` line or block is in force. Where more than a name stands at the place, `at` spans the whole call, and "the bytes give way" is no longer all that an author has to do.
- **The forms with `…`**, a projection's `… .f {B = ▢}`, a constructor's field. `pb·k (NAME ?x)` draws the first kind: 3,262, all read back with the group put after what stands.
- **The slot's type**, `with ▢ : Type 0`, is not pasted. As `{A = let s· : SLOT = _ in s·}` it was taken 9,840 times of 9,908; 9,455 slots hold `?N`.
- **The advice of real refusals.** Of the 48 obligations in the reject fixtures 31 advise a term for a written `_`, which this maker never draws.

**lines.**
A definition that is refused because something does not unfold is told the `unfolding` line that helps. AnTT has run it again with that line, and its report gives the line as data (`unfolding_help`: `outcome`, `line`).
Each definition of the file that has an `unfolding` line loses it, one at a time, with the rest of the file as it is. Where AnTT then refuses the definition and advises a line whose outcome was `admitted`, that line is the print (`what` is `unfolding`). It is written where the old one stood.
It has read back if the definition is admitted again.

*What that measures.* That AnTT admits the definition with those definitions unfolded is AnTT's own run over again. What this maker adds is the text: whether the names as AnTT spells them are read there, and as something that the definition may unfold. A real name that is the wrong one passes where the right one is not needed.
A line that is the one that stood, letter for letter, gives the file as it was: it is not run, and the row has `as_it_stood`.
The verdict is on the one definition. Unfolding goes on through a definition's line, so a line that names less than the old one can leave another declaration refused, which unfolds this one: the row's `others_refused` counts those, and the summary has a line for them.
The row's `stood` is the line that the source has.
A definition that draws no such line has a row too, "not tried", which says why: it is admitted without its line; AnTT tries no line (the refusal names nothing that it waited on); the line that AnTT tried did not help, with its `outcome` (AnTT's own words on why, if any, are the row's `message`); or AnTT knows no way to write the line.
Not reached: the line of a `mutual` block, which gets no row; the `use` lines that AnTT proposes where it knows no name (`with_use_lines`: none arose in `lib` and the ports).
Over `lib` and the ports, in four minutes: 4,802 definitions have such a line.
- 3,732 lines were advised, and all read back. 2,569 are the line that stood, letter for letter; the other 1,163 were run. By their names 2,955 say what stood, 614 more, 97 fewer, 66 otherwise.
- 46 of them leave 164 other declarations refused.
- Of the 4,046 definitions that are refused without their line, 314 got no line that helps: for 204 AnTT tried none (`BoundaryMismatch` 117, `TypeMismatch` 63, four other kinds 24), 99 were still refused, of 10 the outcome is not known (a limit stopped the trial), 1 may not unfold.
- 756 are admitted without their line. 273 of those lines serve other declarations, and 483 are idle.

With a name that nothing declares put on them, 0 of 3,440 advised lines were taken.

**sentences.**
A refusal's sentences quote terms, and whoever reads them pastes those too. The report lists the terms that a message holds as terms (an error's `terms`). Each is a print: `what` is the part of the message that it stands in (`finding`, `advice`), `entry` its number in the list.
It is pasted as the maker `refusals` pastes: the text at the error's span gives way to a probe that holds it.
A text under `--rejects` is taken as it is, every error of every declaration. A project's file is admitted, so refusals are made of it as `lines` makes them: each definition that has an `unfolding` line loses it, one at a time, and that definition's first error is taken. Its terms are pasted into the file as it was, with the line. There nothing else is refused, and the line changes neither what parses nor what is in scope. (Pasted into the text without the line, about one row in three was not judged, since AnTT judges no probe in a declaration that has another error.)

*What a row that has read back says.* The term parses there; its variables and the names of definitions in it are in scope; and AnTT's first refusal of it, if any, is not of a label that names nothing, an implicit argument's `{A = …}` or a field's `.f`. It does not say that the term has the type, or is the term, that the sentence says.
*Whether it fits* (since version 16). Beside "read back" a term's row has `fits`: AnTT's own answer to the probe, whether the term has the place's type and meets its boundary with nothing left undetermined. Where it is false, `misfit` has the kind of the probe's refusal. `BoundaryMismatch` most often says that the term has the place's type and misses a face (it can also come from a boundary inside the term); `unchecked`, that something stays undetermined. The summary counts those that fit, those with `BoundaryMismatch`, and the rest by kind, for `refusals` too. A probe that meets a limit counts as not fitting. To fit is not the bar for every quoted term: one that a refusal says was found is not meant to fit, and one that it says is required on a face answers for that face alone. A formula's, a point's and a line's row has neither field.
*Whether it converts with what was shown* this tool does not ask: a report holds no kernel term to hold the pasted one against.
*Whether it fits on a face* (since version 19). A term that does not fit is tried again on each face that its refusal names (the listed terms whose `sort` is `formula`), until it fits on one: as the tube of a composition that goes nowhere, `{! hcom 0 0 ?q [ i = 0 ↦ _. TERM ] !}` (since version 20). AnTT checks the tube against the place's type on that face. The composition computes to its cap, the hole, so the place's other faces ask nothing of the term. Where the place's type mentions the dimension, `P (spoke base f i)`, a term quoted for `i = 0` has the type at that face, and cannot have the place's. (`hcom 0 1 ?q [ … ]` does not compute, and is itself held to those faces: that was tried first. Version 19 asked a partial element at the type that a bare hole shows, `let gg : [ i = 0 ] → (GOAL) = [ i = 0 ↦ TERM ] in ?q`, and could not where that type's text does not read back. Over the run below the two agree on all 531 terms that version 19 could try, and version 20 tries 35 of its other 49.) What AnTT prints beneath binders (`beneath`, below) is asked beneath them, `{! λ (i' : 𝕀). hcom 0 0 ?q [ i' = 0 ↦ _. TERM ] !}`.
"this tube starts with `a` (at `1`)" quotes terms that stand at the start of the tube's binder, which the place leaves free. So where the place stands right after a tube's binder that has a name, `a = 1 ↦ i. `, and the refusal lists a point, the term is also tried on `(a = 1) ∧ (i = 1)` and on `i = 1`. (AnTT says "(at `i = 1`)" itself, and lists that formula. The step is for an older antt.)
The row has `on_a_face`: true, with `face`, the number in the list of the formula, or of the point; false; or null, if it could not be tried. A face serves only if a hole in the term's place, `[ i = 0 ↦ _. ?zz ]`, fits and shows a goal. If not, the face does not read back at the place (a dimension that nothing binds there), or `λ BINDERS` does not fit the place, or the face cannot hold there: on such a face a tube may be anything, and a hole shows no goal. A term with a blank does not count as fitting: beside `?q` AnTT does not call the probe `unchecked`, and lists the blank at that hole, as what its filling `decides`. The row has no such field where the refusal names no face. True says that the term has the place's type on that face, and not that it is what the place requires there. At a cubical subtype, `ℕ [ i = 0 ↦ 0 ]`, the composition goes to the base, so there true means the base type.
Over `lib`, the ports and the reject fixtures (one run, version 20): of 1,158 terms of boundary refusals that were asked, 580 fit. Of the 531 that miss a face, 522 have the place's type on one, 8 could not be tried, and one refusal names no face. Of the 47 that do not fit otherwise, 37 have the place's type on a face, and 10 have not. The control: with `Type 99` in every term's place, 0 of the 569 that were tried fit. On version 19's form the control also put `λ (zz : 𝕀). TERM` and `(TERM , TERM)` there, which fit 0 times of 500 each, and a side of another refusal of the file, which fit 36 times of 1,218, and each time had that type.
AnTT tells such a label as a `TypeMismatch`, `ExpectedRecord` or `CannotInfer`, with no data, so the tool knows it by AnTT's words (`NO_SUCH_LABEL`), and books it under a kind of its own, `NoSuchLabel`. Words can change, and another refusal can come first and hide it.
On rows that had read back: a variable or name replaced by one that nothing binds, 0 of 7,198 and 0 of 919 (the last part of a qualified name); a bracket dropped, 0 of 5,842, three ways. What is NOT held: another file's term in its place still read back 220 times of 7,331, and a prime put on a name 56 times of 7,198, where such a name exists.
A term that holds a blank `?N` says less, as everywhere: 518 do, and 477 of those read back.

*Beneath binders.* Where the report says that a term is printed beneath binders which the place does not bind (`beneath`), it is pasted beneath them, `λ (n : ℕ). suc n`, and the row has them in `beneath` (since version 14). They are looked at too: a mark in them marks the row, and a variable that the text does not name leaves it "not tried". (A label there, `{α = M}`, is no variable. In the print itself every token still counts, a label too, as in every version: that errs toward "not tried", and to mend it would move rows of `goals`, `refusals` and `sentences`.) With `beneath` dropped, and the binder that the term shows renamed, all 57 such rows were then refused.
*Formulas.* Where the report says that a listed term is a formula (`"sort": "formula"`), it is pasted as the face of a partial type, `{! [ i = 0 ] → Type 0 !}`, as `goals` pastes a cofibration, and is held to the same three things (since version 15). The row has the `sort`. One that is printed beneath binders is pasted beneath them, `{! λ (i' : 𝕀). [ i' = 0 ] → Type 0 !}` (since version 20).
*Points.* An end of the interval (`"sort": "point"`), as in "this tube starts with `n` (at `0`)", is pasted as one side of such a face, `{! [ 0 = 0 ] → Type 0 !}` (since version 16): as `{! 0 !}` it would be read as a numeral. A dimension that is a variable has no mark, and is pasted as a term.
*Lines.* A line (`"sort": "line"`), as in `simp`'s "The line of types that the kernel refused: `(i. P (+-zero n i) v)`", is pasted as `coe`'s, `{! coe 0 1 (i. A) _ !}` (since version 18): `{! (i. A) !}` does not parse.
*Not pasted.* A term with a variable of which the error says itself that the text does not name it there (`related`, `not-in-scope`) is "not tried". Pasted, 468 of the 474 such terms were refused as `Scope`, none read back, and 6 stand where a hole shows no goal. A term that AnTT cut, or that holds a mark such as `‹private …›`, is marked.
*The span.* An application's span ends with its last argument's own text, `f (g x` (`docs/elaborator/s7-report-and-formatter.md`), and a projection's begins with what is projected from, `d x).f`, as AnTT's reports have it. Brackets cut off in this way are taken in, if only white space stands between. Without that a hole at one place in four left the file's brackets unpaired. `refusals` does the same since version 13.
A definition whose text without its line gets no report has a row, the harness's own. An error that has no place in the file has a row too, "not tried".

Over `lib`, the ports and the reject fixtures, in six minutes: 8,372 terms in 4,191 refusals.
- AnTT judged 7,600, in 3,784 refusals: 7,436 read back, and 164 are refused, each for a variable that the place does not bind, in 87 refusals (sampled, not proved row by row): 104 in a `BoundaryMismatch`, 58 in a `TypeMismatch` (all but one are the pair of "… differ … where one has … and the other has …"), 2 in a `RewriteMotiveIllTyped`.
- For 474, AnTT itself says that they hold a variable that the text does not name. With those, 632 terms of some 8,070 do not read back.
- 10 are marked: they hold `‹private …›`. None was cut.
- 207 stand where a hole shows no goal, and 81 probes AnTT did not judge.

The 164 went to 60 (a boundary refusal at a λ points at the λ's body) and to 3 of 7,604 (with version 14): two terms in a `RewriteMotiveIllTyped`, and one name of a definition that AnTT lifted out.

*What it does not reach.* What a sentence quotes and the report does not list: about nine spans in ten. The error that stops a file. Any error of a definition but the first, in a project's file.

## The verdicts

| verdict | what it says |
|---|---|
| `read back` | AnTT took the print, as above |
| `refused` | AnTT did not; `kind` is the error's kind, `message` its first 300 characters, and `whose` says whose fault it is |
| `marked` | the print holds something that cannot mean the same when it is pasted, named in `kind`. It was not pasted: it cannot read back, whatever its names do |
| `not tried` | there was no print, or no way to paste it; `kind` says why |

The marks, in the order in which they are looked for, the first that is found being the row's `kind`: `x@N` (a variable that a nearer binder of its spelling hides), `‹` (`‹hidden›`, a binder that has no name to show; `‹private lib.M.f›`, an item that only its own module and the modules below it can name), `…` (something was left out or cut) and `(not shown` (words that stand in for a term, `(not shown: …)`, or for a whole goal, `(this goal is not shown: …)`, that was not written out).
`?N` (a metavariable, or another hole) is a mark only while a hole stands beside others: no finished run of version 4 has a row with it.

Five kinds are this tool's words and not AnTT's: `AnotherHead` (an edit that AnTT advises writes another name than the file does), `StillUndetermined` (the edit was made, and AnTT still lists that argument as undetermined), `Unsolved` (the declaration is not admitted because something in it stays open), `NotJudged` (AnTT gave the probe no verdict, or its report does not list the definition) and `NoReport` (AnTT crashed, or did not end within `--seconds`).

In the summary a **check** is a print that was pasted and whose verdict is its own: read back, or refused with `whose` = "the print's".
"For a name" counts the refusals of the kind `Scope`.
That is AnTT's kind for all that its scope checker refuses, so it can also hold an error of fixity or of a pattern; the base has none.
"It mentions a variable that the text does not name" is also said of a variable that the text names and a nearer binder hides: in both cases the goal shows it as "(not in scope)".

### The harness's own faults, and how they are told

A refusal can be the fault of what the tool wrote around the print, and AnTT may give no answer at all (`NoReport`, `NotJudged`).
Those rows are counted apart, and are no checks.

- *signatures:* each refused check is run again with the signature as the source writes it in the print's place.
  If that control is refused too, the fault lies in the two lines or in where they stand.
- *goals:* a refusal has a span, and the row's `at` says where it stands.
  In the `print` it is the print's.
  At what is `held` against the print (the variable; for the goal, what fills it, and `hh`) it is the print's if it is a `TypeMismatch` (the print was read, as another type) or a `Scope` (the context shows the variable under a name that cannot be written there).
  Any other kind there is the harness's: `ScrutineeInCase`, for one, says that the variable may not be written in that case of the `elim`.
  In the `frame` it is the harness's.
- *goals:* a refusal `outside` the probe is counted as the harness's, and that can be wrong: what the contents decide can make other text wrong (§4.7), and nothing tells that from an effect of the `let` itself.
  The summary lists such rows apart, "outside the probe": read them.
  The base has none.
- *goals:* an error that stops the file is the print's wherever in the probe it stands.
  The file parsed with a bare hole there, and the words around the prints are always the same, so a print ended too soon or too late.
  If the file stops after every probe, the first print that leaves a bracket open is taken for the cause.
  If there is none, each place is heard by itself, and then each print.
  The same is done after a crash, so a call that hangs costs `--seconds` for each print of its place.
- *refusals:* first a bare hole is put at the error's span.
  If that shows no goal, no term stands there or the declaration is refused for something else too, and the print is "not tried".

## The rows

One JSON object a line.
`maker`, `project`, `file`, `declaration`, `line`, `column`, `what` and `entry` name the check, and `compare` joins two runs by them.
`line` and `column` count from 1 in the tree's own text: they are those of the definition's name, of the place where the hole was made, or of the error.
`what` is `signature`; `goal`, `shape` (a goal's display by shape), `stated-lines` (its stated type over lines), `computed` or `unfolded` (its second forms), `unfolded-lines` (its normal form over lines), `boundary`, `given`, or `context`, `context-lines` (a line's type over lines), `value` or `note` (then `entry` is the line's number in the context, from 0, and `name` its variable); `expected` or `actual` (then `refused_as` is the kind of the error that showed the term); `type` (what `antt type` prints); `unfolding` (an `unfolding` line that AnTT advises); `decide` (an edit that AnTT advises; then `written` is the name as the file writes it, `declaration` the definition in which it is first written, `asks` AnTT's words for the argument, and `entry` the edit's number among that name's); or `file`, for a file of which nothing was learned.
A `note` is what a context's line says whose type or value takes too many steps to write out: "its type begins …", "its type is not shown …". It is kept so that such lines can be counted and measured, and is never pasted; a `?N` in what it quotes counts as no blank.
`text` is the print, `sum` a hash of it and `bytes` its length in bytes of UTF-8, which stays with `--no-texts`; a row without a print has none.
`tool` is this tool's version ("How a comparison is read"), `blanks` how many `?N` the print holds, and `underscores` how many `_` of the printer's ("The printer's own blank").
A `shape` row has `whole`, the report's word on whether the display leaves nothing out.
A `stated-lines`, `context-lines` or `unfolded-lines` row has `on_one_line`, how the same text stands on one line ("A text filled over lines").
A `value`, `boundary` or `given` row has `beside`, the entry's type or the goal's, which its probe writes beside the print (beside a `given` line of symbols alone it writes none); a `value` row that was held to its type alone has `plainly`.
A goal's rows also have `span` (where the hole stands in the tree's own text, in characters: its first, and the one after its last), `place` (the kind of hole), `under` (what binds around it, outermost first: `module where λ let elim`), `faces` (whether the goal has a cofibration or a boundary) and `alone` (whether the hole was made again by itself for this row).
In a run with `--alone` or `--places` they also have `only_hole`, which is true; `alone` is false there, since no hole is made again. There they also have `seconds`, how long AnTT took for its report of the text with that one hole, by the wall clock, and `steps`, the steps of elaborating the hole's definition (the report's `steps.elaboration`); both are null if AnTT gave no report.
A refused one has `at`, where in the probe the refusal stands: `print`, `held`, `frame` (the words `let c·0 :`, `in` and the brackets, which the tool writes around the prints), `outside`, or nothing if the refusal has no place.

## How a comparison is read

`compare` wants the whole `rows.jsonl` of both runs, over the same texts, with the same `--most`, and both with `--alone` or both without it (it says so in a line of its own if they differ in that).
The refused rows alone will not do: a print that stopped reading back would have no row to be set against.
Both runs are to be made by one version of this tool, which each row has in its field `tool`.
Version 1 made no hole again by itself (its rows have neither `tool` nor `alone`; the rows of the base below are such).
Version 2 did so only where `?N` was the first mark that a print held (its rows have `alone` and no `tool`).
Version 3 does so wherever a print holds `?N`.
Version 4 also pastes a print that holds `?N`, which the versions before marked: what a hole shows by itself, a signature, a refusal's term.
Version 5 also pastes a goal's display by shape, which the versions before did not look at: its rows are new, and no other row moves. An earlier AnTT shows none.
Version 6 marks `(this goal is not shown: …)`, which the versions before pasted as if it were a term, so that it was refused as `Parse`. It also finds a definition in the report whose name the text writes escaped: `«use»` is reported as `use`. Until then a row that needed such a definition's own verdict was the harness's own, `NotJudged`, "the report does not list the definition", and a hole whose definition had to wait for its turn was not tried, "the hole shows no goal". A print that fitted at the first hearing was judged as any other.
Version 7 also pastes a goal's two second forms, `computed` and `unfolded`, which the versions before did not look at: their rows are new, and no other row moves.
Version 8 also pastes a defined entry's `value`, a goal's `boundary` and its `given` line, which the versions before did not look at: their rows are new, and no other row moves.
Version 9 has the maker `commands` and the option `--as-written`: without either, its rows are version 8's.
Version 10 has the maker `advice`, and a line in the summary for the context's lines that are refused as `ScrutineeInCase`: no row of another maker moves.
Version 11 has the maker `lines`: no row of another maker moves.
Version 12 also gives the second hearing to a print that holds the printer's own `_`, which the versions before heard only beside a hole, and counts those in a new field, `underscores`; `blanks` means what it meant.
With AnTT the same: over 31 files of Rattle's logic, all 24 that hold such a print among them, 32 of 39,013 rows go from "read back" to refused as `Unsolved`, and no other row moves; over 3 files of the ports, none of 7,231 moves.
Version 13 has the maker `sentences`. Three things that it brings hold for `refusals` too: an error's span takes in the brackets that it cuts off; a term with a variable of which the error itself says that the text does not name it is "not tried"; a label that names nothing is refused. Of that maker's 155 rows over the reject fixtures 12 moved: 4 from "a hole there shows no goal" to read back, 4 from that to "it mentions a variable …", and 4 from refused (`Scope`) to "it mentions a variable …", which `compare` puts under "out of sight". No row of any other maker moves.
Version 14 pastes a sentence's term beneath the binders that the report gives for it. With an earlier AnTT, which gives none, its rows are version 13's.
Version 15 reads the `sort` that the report gives for a listed formula, and keeps it in the row. A formula is pasted as the face of a partial type, `{! [ i = 0 ] → Type 0 !}`, since `{! i = 0 !}` does not parse. Only rows of `sentences` that have a `sort` move against version 14. With an antt that lists no formula there are none, and its rows are version 14's. `compare` across the change that first listed formulas prints a false "LOST": a row's key holds the term's number in the list, and a formula that now stands first moves every later term down. Join those two runs by text.
Version 16 keeps whether a term of `refusals` or `sentences` that has read back also fits, in two new fields, `fits` and `misfit`, and pastes a point of the interval as one side of a face. No row's verdict moves against version 15, unless such a point does not parse as one. With an antt that marks no point, a point is asked whether it fits like any term, and counts among the misfits.
Version 17 has the options `--places` and `--beside`, a row for a context line's `note`, and the new fields `bytes`, `span`, `seconds` and `steps`. The `note` rows are new, and no other row moves against version 16: with AnTT the same, `signatures goals` over `lib`, which has no such line, gave the same 12,621 rows in the same order but for the new fields.
Version 18 pastes a line as `coe`'s. Only rows of `sentences` whose `sort` is `line` move against version 17. With an earlier AnTT, which marks no line, there are none.
Version 19 tries a term of `sentences` that does not fit once more on the faces that its refusal names, and keeps the answer in two new fields, `on_a_face` and `face`. No other field of any row moves against version 18 (over `lib` and the reject fixtures, `sentences refusals`: 1,361 rows).
Version 20 asks that as the tube of `hcom 0 0 ?q`, which needs no text for the place's type, and pastes a formula, a point or a line beneath the binders that the report gives for it. With AnTT the same, over `lib`, the ports and the reject fixtures only `on_a_face` and `face` moved against version 19, and only from null: 34 to true, 1 to false.
Version 21 also pastes a goal's stated type and a context line's type over lines, where `antt check` prints them so: the rows `stated-lines` and `context-lines` are new, and no other row moves. An older antt shows no such lines.
With AnTT the same, over 227 files of Rattle's logic: version 20's 61,798 rows stand among version 21's 62,369 in the same order, the same but for `tool`.
Version 22 reads a goal's list `unfolding`, which AnTT gives apart from the cofibration, into the row `given`, spelled `Υ f` as before. With an older antt its rows are version 21's.

Version 23 also pastes a goal's normal form over lines, the row `unfolded-lines`, and pastes the rows `value` and `boundary` in lines where `antt check` prints them so.
Against an earlier version's rows, with AnTT unchanged, a print that held `?N` can count as "cured", as "for another reason now" or, if its hole is refused by itself, as "out of sight", and "prints that differ" rises.
Between versions before 12 the two LOST lines stay 0.
Against such a version's rows, version 12 counts under "LOST" each print that holds a `_` which nothing decides, and under "LOST FROM SIGHT" a `given` line beside such a goal, which becomes "not tried".
`compare` says in a line of its own how many of the LOST prints hold a `_`.
It also says, in a line of its own, "THE RUNS WERE MADE BY DIFFERENT VERSIONS OF THIS TOOL".
Version 28 reads an instance binder `⦃x : A⦄` in a signature, and names it in its own brackets. Rows move only at definitions that have one.
Version 27 finds the definitions behind the marks `axiom` and `pattern`.
Version 26 puts the `use` lines that a goal or a refusal supposes at the head of the text that its prints are pasted into. With an older antt its rows are version 25's.
Version 25 holds an advised edit's head against the text at the edit's place, which is `f` in `f.0`, and passes over its brackets.
Version 24 takes `x.f` for a mention of `x`, since AnTT prints a chain of fields on a variable so. With an older antt a row moves only where a module is spelled like a variable that is out of scope.

In each run a print is read back, not read back (refused for a fault of its own, or marked), or not judged (no such row, not tried, or the harness's own fault).
`compare` lists each print that has moved from one to another, the first 40 of each list.

- **"LOST: read back then, not read back now"** is what a change has broken.
- **"LOST FROM SIGHT: read back then, not judged now"** is what can no longer be told: a build that crashes, a report whose form has changed, a print that has come to mention a variable "(not in scope)".
- Both are to be 0, or explained.
- "cured" is what the change has mended.
- "not read back in either, for another reason now" can hold a loss, and neither LOST line counts it: a print with a blank left in it that falls from `Unsolved` to `CannotInfer` stands here. Read this list too.
- "new in sight" and "out of sight": rows come and go, since a hole that one run gave up shows its goal and its context lines in the other.
- "prints that differ" counts the rows of both runs whose print is not the same text.
- "BYTES OF THE PRINTS" has a line for each kind of print: how many rows have a print in both runs, and how many in one alone, which are left out of what follows; how many are over 4,096 bytes then and now; and, of those that are so in either run, how many are shorter now, longer, or the same, with their median then and now.
- "STEPS" and "SECONDS", of two runs that made each hole as its file's only one, and of two holes at least: the steps of elaborating the hole's definition, summed, and in how many holes they rose or fell; the seconds that AnTT took for its report, with the mean of what a hole takes against then and its standard error. A hole for which either run shows nothing is left out, and counted. Seconds can be compared only between the two programs of one run with `--beside`.

One run was repeated.
One build was run twice, side by side, over `lib`, the ports and the reject fixtures: the two `rows.jsonl`, of 656,328 rows, were the same bytes.
Against the base below, which another machine had run, `compare` said that nothing had moved.
A call of AnTT that runs out of `--seconds` on a loaded machine could still make two runs differ.

## What it cannot reach

- **Other prints.**
  It pastes a goal's type as it is stated, on one line and over lines, its display by shape, its second forms (`computed:`, `unfolded:`), its boundary and its `given` line, a context line's type, on one line and over lines, and its value, and an error's `expected` and `actual`.
  It does not paste the unfolded form of an error's term, a boundary's face that shows words, an obligation's slot type, a proposed clause (`MissingCases`), a note, or what `antt nf`, `antt info` and a hover print.
- **Lines that are pasted at their printed margin.**
  The later lines of a display by shape, and of a text filled over lines, are set further in by the column of the place, as `docs/primer-goals.md` tells an author to set them: "further in than the declaration that you paste into". No run pastes them at the four to eight columns that `antt check` gives them. Pasted so into a block that begins further to the right, such a line stands to the left of the block, and the file stops as `Layout`.
- **Terms in a message's words.**
  A refusal quotes more terms than the report gives as data: the 565 reject fixtures gave 142.
- **A kernel refusal's own words** (5.21) hold names as text.
- **The signature of a `where`-bound function** gets no check.
- **Where no hole is made:** in a signature or any other type, in a `data` or `record` declaration, in a `do` block, in a system `[ φ ↦ … ]`, in a line `(i. A)`, and in a clause that follows no signature.
- **What a hole costs.**
  Even by itself a hole takes away what the term there decided.
  So 5.5 % of the goals of `lib` and the ports still hold `?N` (9,909 of 179,949; 23.6 % if a hole is not made again by itself), all of them at an argument or at the body of a `λ`.
  They are judged with it, and of what the blank stands for nothing is learned.
- **A second form as a hole shows it alone.**
  Without `--alone`, holes are made in many definitions of a file at a time, and a definition with a hole does not compute. So a `computed` or `unfolded` row has the form that the goal shows beside the other holes of that turn, which can be less computed than what an author sees who makes one hole.
  With all 25,232 goal holes of `lib` and the cubical port each made as its file's only hole: 870 of 4,772 computed forms, 18 %, and 1,395 of 9,393 unfolded forms, 15 %, differed from the run's or appeared only then. The goal as stated differed in 135 of the 25,232.
  **That hid eleven refusals** (since cured): eleven second forms on six holes of the cubical port stopped the file as `Parse` when they were pasted, at the kernel's `box`, and the ordinary run saw none of them.
  So "refused 0" in these two lines does not show that a fault in such forms is cured: for that the holes must be made alone, with `--alone`.
- **A context line that the hole by itself does not show** under the same number and name is "not tried", in the words "nothing is printed": 394 of the 5,133 lines of `lib` and the ports that were asked again.
  Why those contexts differ is not traced.
- **A variable that is not in scope**, a dimension, a cofibration and its proof have no line that can be asked.
- **The places are found by layout and brackets**, not by AnTT's parser.
  A place that is none shows as a hole that AnTT refuses, and is "not tried".
  A place or a definition that the tool misses leaves no row.
  (An independent scan of the signature lines of `lib` and the ports found none lost.)
- **`--most`** keeps 24 holes of a definition by default, spread evenly: 179,947 of the 252,752 places that the tool finds in `lib` and the ports.
- **The corners of the faults about names.**
  Most were shown by made-up texts, and a sweep of real text need not meet them: see `toy/` below.
- **A consumer that goes through a driver of its own** cannot be run: the tool calls `antt report`.

## Its own cases, `--cases`

`--cases` needs no antt, and the gate (`./devloop.sh`) runs it.
It covers the reading of a text, the laying of edits, the marks, the summary and the comparison, on texts and rows that are written into the tool.
For the six makers a stand-in answers in AnTT's place, by the words in the text.
It shows where each of these ends: a value, a boundary and a `given` line that read back, that are read as something else, or that have a name out of scope; a name out of scope in a print and at a variable's name, a print read as another type, a refusal outside the probe, a bracket left open, a stop that nothing pins, a crash, a crash beside an open bracket, a program that answers nothing, a probe without a record, something left undetermined that the second hearing lifts or does not, a definition or a check that the report does not list, a hole that is refused, a signature's control that is refused too.
It also shows a print that holds `?N` beside other holes, when its hole by itself shows a print that reads back, a print that is refused, a print that still holds `?N` (which is pasted, and heard a second time) or one that mentions a variable that the text does not name, and when with the hole by itself AnTT refuses it, crashes, stops the file, or shows no goal or two.
It shows a print that holds the printer's `_`: in a goal, one that the second hearing takes because something decides the `_`, and one that it refuses as `Unsolved`; in a line of the context and in the type beside a `given` line, one that it takes.
A `_` among a λ's binders or in a case's pattern brings no second hearing.
It shows a goal's stated type and a line's type in lines: with the words of the one line, which read back; and, as a control, with a word dropped from one line, which is refused while the one line beside it reads back.
It shows two such lines of one context, a list of three lines, a line that is not asked, a definition's line with a note, a goal that also has a display by shape, and what the summary counts as the line breaks' fault: a refusal of the lines, the harness's own too, where the one line has read back, if only at the second hearing; not a text that is refused in both forms, one whose one line was not judged, or a row that was not tried.
Each of 33 faults planted in the tool turned it red, and so did each of 30 planted in what it does for a hole by itself.
What AnTT itself answers is not covered: for that there are the runs.

## The made-up texts, `toy/`

A small project with goals that mention a name that is hard to write where the goal is shown: a local spelled like an item, a library or a qualifier, a module that no `use` line names, a private item, a module that is passed on, the file's own `Path`.
One module, `NeverUsed`, has a goal whose second forms hold the printer's own `_`.
Each module's first line below the license says what it is for.
The gate holds every declaration of it to be admitted, as of every project below AnTT's root (`crates/antt/tests/project_gate.rs`).
To run the tool over it:

```
python3 tools/paste-back/paste_back.py --antt PROGRAM --tree tools/paste-back/toy --project . --out OUT signatures goals
```

That gave 34 and 215 checks and twelve refusals, all `Scope`: in `Unbrought`, `PrivateItem`, `PassedOn` and `LibraryBinder`.
In `Brought`, which is the control, `LocalHidesItem`, `Shadow` and `OwnPath` no print was refused for a fault of its own.
With `NeverUsed`, it gave 40 and 264 checks and two refusals, both `Unsolved`: the computed and the unfolded form `Sum 0 (suc (sizes _ ts))` in `NeverUsed`.
No print was refused for a name any more.

## The base, and the older counts

The base is a run of the tool over `lib`, the three ports, the reject fixtures, Rattle's logic and `toy/`.
For Rattle's logic the rows are as `--no-texts` leaves them; `sum` still tells `compare` whether a print has changed.

In short, for `lib` and the ports: 19 of 22,327 signatures were refused, 5 of them for a name, and 288 of 570,701 checks of goals, 196 of them for a name.
In Rattle's logic nearly all refusals are for a name.

The base was made before the tool made a hole again by itself.
The maker `goals` was run with that step and without it, with one build over the same texts.
No other row moved.

| the rows that had been marked `?N` | `lib` and the ports | Rattle's logic |
|---|---|---|
| all | 47,527 | 17,861 |
| read back | 35,533 | 12,353 |
| refused for a fault of the print's | 42 | 334 |
| still hold `?N` | 9,944 | 4,445 |
| cut (`…`), not tried, or the harness's own | 2,008 | 729 |

Nearly all of those refusals have causes that were known: 313 name an item that is private to its module, and 25 print an implicit argument as an explicit one.

The prints that still hold `?N` are pasted too (version 4).
A scratch copy of version 3 with that step ran the maker `goals` with a build of the two decisions' code, over the same texts of ours and a newer copy of Rattle's logic.

| the rows that still hold `?N` | `lib` and the ports | Rattle's logic |
|---|---|---|
| all | 9,944 | 4,357 |
| read back | 9,806 | 4,285 |
| refused for a fault of the print's | 112 | 16 |
| marked `‹`, not tried, or the harness's own | 26 | 56 |

Of our 112, 100 have a level's blank under `⊔`, which AnTT read and could not decide (now it can).

These counts cannot be compared with the counts of earlier programs: those made other holes, pasted at other places, and counted their own faults among the refusals.
