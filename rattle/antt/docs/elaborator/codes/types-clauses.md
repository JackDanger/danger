# The types of fields that `crates/antt-elab/src/matter/clauses.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `Beneath`

Binders that no text binds at the refusal's place, beneath which all its terms stand.

It holds `Vec<UnwrittenBinder>`, and the report writes it as that.

## `BinderSort`

One of the three sorts that may only be a binder's domain. None of them is a type.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `cofibrations` | `Cofibrations` | `𝔽`, the cofibrations | none |
| `interval` | `Interval` | `𝕀`, the interval | none |
| `proofs` | `Proofs` | `[φ]`, the proofs of a cofibration | none |

## `FirstOpen`

The first thing in a term that is not determined yet (`meta::Undetermined`).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `level` | `Level` | a level metavariable `introduced_at`: the text that it was introduced for; at a ticket, where a host built it: read it with `Span::placed`. | `shown_as: MetaName`; `stands_for: NotYet`; `introduced_at: crate::span::Span` |
| `metavariable` | `Metavariable` | a metavariable | `which: Box<Open>` |

## `Former`

What a tube or a face was written under (`unify::Former`).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `com` | `Com` | a `com`, whose parts are tubes | none |
| `extension-type` | `ExtensionType` | an extension type, whose parts are faces | none |
| `hcom` | `Hcom` | an `hcom`, whose parts are tubes | none |
| `partial-element` | `PartialElement` | no former: a term at `[φ ∨ ψ] → A`, which is elaborated once in each branch | none |
| `subtype` | `Subtype` | a cubical subtype, whose parts are faces | none |
| `system` | `System` | a system, whose parts are faces | none |

## `KernelsRefusal`

The kernel's refusal of something that a tactic built, as the tactic's own finding quotes it (`crate::tactic::KernelSaid::found`).

| Field | Type | What it is |
|---|---|---|
| `sentence` | `NotYet` | the kernel's sentence |
| `whose` | `Reason` | whose the variables and unknowns are that the sentence shows and the text at the place cannot write |

## `NotExplicit`

How a binder is written that is not explicit.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `implicit` | `Implicit` | `{x : A}` | none |
| `instance` | `Instance` | `⦃x : A⦄` | none |
| `proofs` | `Proofs` | `[φ]`, the proofs of a cofibration | none |

## `OnlyLines`

What alone makes a type a pretype, where that is functions from `𝕀`: the refusal then says how the type of lines is written (`elab::only_lines`).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `lines` | `Lines` | functions from `𝕀` | none |
| `lines-into-a-subtype-with-no-faces` | `LinesIntoASubtypeWithNoFaces` | functions from `𝕀` into a subtype with no faces | none |

## `Open`

A metavariable that is not determined yet, and that a refusal is about: `?3 (the implicit argument {A} of `f`)`. (It has no line and column: some of these refusals are caught, and the check waits, so they are made in right texts too, and a line and a column are read off the whole text.)

| Field | Type | What it is |
|---|---|---|
| `shown_as` | `MetaName` |  |
| `stands_for` | `StandsFor` |  |
| `introduced_at` | `crate::span::Span` | the text that it was introduced for; at a ticket, where a host built it: read it with `Span::placed` |

## `Operator`

The operator of a section, where antt holds its name, `◌+◌`: a `mod _` parameter's it does not. Said as "`◌+◌`", or as "this operator".

It holds `Option<NamedItem>`, and the report writes it as that.

## `PairThatWaited`

The two sides of a comparison that had to wait, as the solver recorded them: either way round.

| Field | Type | What it is |
|---|---|---|
| `beneath` | `Option<Box<Beneath>>` | the binders that conversion went under on its way to the pair, if one of them stands in the pair |
| `sides` | `SidesThatWaited` |  |

## `PrintingMetALimit`

A comparison had failed, so that the refusal's kind and place were known, and a limit was met while antt made the two sides ready to print: so they are not shown.

| Field | Type | What it is |
|---|---|---|
| `failed_within` | `u64` | the steps of the task within which the comparison had failed |
| `met` | `LimitMet` | the limit, of which its own sentence is said |

## `SidesThatWaited`

What was compared.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `levels` | `Levels` | two universe levels | `left: ShownLevel`; `right: ShownLevel` |
| `universe` | `Universe` | the universe of a metavariable's solution, and the universe that it must lie in `of`: the metavariable. `level`: the level of the universe that is wanted. | `of: MetaName`; `level: ShownLevel` |
| `values` | `Values` | two terms, or two types | `left: ShownTerm`; `right: ShownTerm` |

## `Undetermined`

A type that is, or waits for, a metavariable not determined yet, with what decides it (`Elab::undetermined_as_data`).

| Field | Type | What it is |
|---|---|---|
| `which` | `Open` |  |
| `waits_for` | `Option<Open>` | what it waits for, if it stands in for a term that waits for its type |
| `decided_by` | `NotYet` | the edit that decides it, or what it waits for |

## `UnnamedHypotheses`

The names under which a refusal's terms show induction hypotheses that no pattern has named. No text names one, so a term that shows one does not paste back.

It holds `Vec<NamedItem>`, and the report writes it as that.

## `UnwrittenBinder`

A binder that no text binds at the refusal's place.

| Field | Type | What it is |
|---|---|---|
| `name` | `NamedItem` | as antt prints the variable |
| `dimension` | `bool` | whether it is a dimension |

## `Waited`

What is said of a comparison that had to wait for a metavariable, and failed once that was solved, or when it was run again at the end of the declaration. The finding that holds this has the solver's reason alone as its own `reason`: what follows is said after a remark on the wait, each as a passage of its own.

| Field | Type | What it is |
|---|---|---|
| `shown` | `Reason` | what the metavariables that the sentence shows stand for, and which variables it shows that the text cannot name |
| `holed` | `Reason` | the definitions among the terms shown that stand by their signatures alone, or do not unfold here |
