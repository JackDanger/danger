# The types of fields that `crates/antt-elab/src/matter/at_a_limit.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `Phase`

What an elaboration's steps are spent on (`elab::Phase`).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `clauses` | `Clauses` | the clause compiler | none |
| `confirmation` | `Confirmation` | the check that the written clauses hold of what they were compiled to | none |
| `signature` | `Signature` | the signature | none |
| `terms` | `Terms` | terms, and whatever no other kind claims | none |
| `unification` | `Unification` | every run of the unifier, with the solving that it sets off | none |
| `zonking` | `Zonking` | putting solutions in the places of solved metavariables | none |

## `Question`

What a task was deciding when it stopped.

| Field | Type | What it is |
|---|---|---|
| `doing` | `NotYet` | the question, as it stands after "it stopped while" |
| `about` | `NotYet` | what is told about that question |

## `SpentOn`

So many of a task's steps went into one kind of work.

| Field | Type | What it is |
|---|---|---|
| `phase` | `Phase` | the kind of work |
| `steps` | `u64` | the steps that went into it |

## `Stretch`

A stretch of the text, as antt writes one: `3:1–3:20`.

| Field | Type | What it is |
|---|---|---|
| `from` | `Place` | where it begins; the place has the whole range |
| `to` | `Option<Place>` | where it ends, one past its last character; none: a host's ticket, which is one place |

## `WhereATaskStopped`

Where a declaration's elaboration stood when a limit stopped it, and where its steps had gone.

| Field | Type | What it is |
|---|---|---|
| `steps` | `u64` | the steps that the task had taken; fewer than the finding's `met` names, if the kernel's check met the step limit and this task is a second elaboration, cut short |
| `at` | `Option<Stretch>` | the text that was being elaborated; none: no place was kept |
| `deciding` | `Option<Question>` | what the task was deciding |
| `phases` | `Vec<SpentOn>` | the steps of the task that stopped, by what they were spent on: all six kinds, in the order signature, terms, unification, clauses, confirmation, zonking; empty: the task kept none, or they do not add up to its steps. (The report's `steps.phases` adds up all the declaration's tasks, so it can hold more.) |
| `compared` | `Option<NotYet>` | the comparison that it stopped in: its two types, and two calls that it had gone on to compute; before it, what the kernel's check had unfolded that holds a recursion |
