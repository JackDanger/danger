# Terms written by hand, and texts that the rules refuse

441 small projects that hold the compiler of matches to its rules, `docs/elaborator/matches/`. `crates/antt/tests/matches_terms.rs` runs them all on every gate (half a minute of one core's work; with its eight workers, 5 to 40 seconds, by the machine's load).

**The test.** The compiler's term for a function's clauses must CONVERT, by `refl` at open arguments, with a term for the same function that the compiler did not make. The kernel compares stuck eliminators whole, motives and methods too, so another order of binders, another side of an equation or another set of entries bound again shows.

**Where the terms come from.** Before any code of the compiler existed, readers of the rules lowered small functions by them, step by step, and let the kernel judge each term, and each clause of it by `refl`. "By hand" here means that: written out from the rules by a reader of them, with no program between. What these folders are worth is that independence, so each `meta.json` says exactly who wrote its term (`term_by`):

| `term_by` | folders | what it means |
|---|---|---|
| `a hand` | 184 | written out from the rules by a reader of them |
| `a program` | 81 | emitted by a small program of the rules, written by another hand than the compiler's |
| `one model call` | 4 | written by one call of a model that held the rules, judged by the kernel |
| `none` | 172 | no term: a text that the rules refuse, a remedy that is only held to be admitted, or a text that was refused once |

`C3` in nine preludes carries a third index by the rule of §9.2; the terms that use it are as they were written.
For 76 of the hand's terms the program's term for the same clauses converts with them.

## A folder

Each is an AnTT project: `antt check fixtures/matches/NAME` runs it as it lies.

| file | what it holds |
|---|---|
| `Prelude.antt` | the data and record declarations, and helpers that both sides share |
| `src.antt` | the function AS AN AUTHOR WRITES IT: `abbrev pub f` and its clauses; nothing lowered |
| `hand.antt` | the term that the compiler did not make, as `f·hand` (`abbrev pub`, so that `refl` sees through it), then each clause stated of it at open pattern variables, by `refl` |
| `stated.antt` | the same statements, said of `src`'s `f` |
| `agree.antt` | `f args ≡ f·hand args` at open arguments, by `refl` |
| `law.antt` | (twelve folders) Law 1 or Law 2 of the rules' 1.3 between two such terms, by `refl` |
| `DERIVATION.txt` | (a few) the steps at length |
| `Lib.antt`, `antt-project.json` | the module list; the project file |
| `meta.json` | see below |

## meta.json

- `verdict`: what the rules say of `src`. `admitted` (344): every module is admitted. `refused` (93): `src` is refused with `refusal.kind` and `refusal.code`, and what rests on it is not reached. `could not tell` (2): a limit. `skipped` (1): what `src` rests on is itself not admitted. `admitted with holes` (1): a sketch.
- `rules`, `derivation`: the rules that the function exercises, and the steps in short. `row`: the row of our table of what is refused that was admitted before.
- `refusal`: the variant of the rules' 18.3, its `code`, the rule and the premise that says no, and `fields`: what each field of the refusal's data must hold (`SCHEMA.md`). The test holds `kind` and `code`; THE FIELDS ARE NOT COMPARED YET. `told_by`: where the elaborator refuses the text before the compiler of matches is asked.
- `remedy`, `remedy_of`: what the rules advise, and the folder `NAME.remedy` in which that advice is carried out and admitted.
- `run_with`: flags that the run wants. `doubt`, `note`: the writer's own.

## The names

The rules' `[RUN …]` marks cite the names.

| prefix | folders | from |
|---|---|---|
| `X.` `B.` `C.` | 47 | texts written with the rules |
| `walk4.` `walk5.` `att-law2.` `att-law3.` | 83 | walks through the rules over new texts, and attacks on the two laws |
| `S.` `W.` `A.` | 29 | studies, walks and attacks with no index equation: recursion, faces, pretypes |
| `H.` | 14 | an older text brought to the rules' present form, or a small text written for a rule that no text reached, by hand; `H.left-alone-…`: three crossings of a real body of text, with terms written before the rule that admits them was built; `H.record-…`: four texts at a record type, three of which keep 7.2's displays under test since a variable there is solved whole |
| `M.` | 8 | the same, by one model call (four of them have a term by hand) |
| `W6.` `G.` | 94 | the program's output (thirteen are texts that it refuses) |
| `R.` | 166 | refused texts and their remedies: `R.21.2.N-…` for a row of 21.2, `R.18.3-Variant-…` for a variant that no row reaches (eight of them, and eight of `W6.`, are admitted and keep their names) |

## Beside them

`SCHEMA.md`: what a refusal's `fields` hold.

## When one fails

There is no list of folders that may fail. Either the compiler departs from the rules, or the rules have moved since the folder was written: read the derivation against the rule as it stands, and mend the one that is wrong. A term in `hand.antt` is never replaced by what the compiler prints.
