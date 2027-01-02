# Claims

A model makes claims: each `invariant`, `transition`, `property` and refinement it declares, and
the built-in ones that no declaration asks for: no `panic`, no `overflow`, no `deadlock` and no
`leak`. A run gives every claim one status. It succeeds only when every claim is settled.

| Status | Meaning | Settled |
|---|---|---|
| `proved` | Induction covers every run, provided the claims listed in `given` hold | Once each of those is settled |
| `checked` | Every state was explored, at the model's values | Yes |
| `broken` | A real run breaks it. The trace shows it | No |
| `unproved` | A proof was tried and failed, and no run is known to break it | No |
| `unchecked` | Nothing decided it | No |

`crates/danger-rt/src/claims.rs` defines how the answers of several engines combine:

- A real failing run outranks every proof.
- Answers add up. A search that stops early takes nothing from a proof.
- A proof reaches no further than what it rests on. An invariant proved up to the first overflow
  is settled only when `overflow` is, and then for the narrower of the two scopes.
- When the prover itself comes to a failing state by a run, at values of the params that the model
  does not use, a full search of the model does not settle the claim. `next` names the values to
  search. The explorer tries them first, and the reason says so if it did not reach the failure.
- Proofs that rest on each other settle nothing until something else settles one of them.
- A `property` is searched for in full though some declared claim is not proved. It assumes those,
  lists them in `given`, and its message ends "given `X`, which is not proved": it is settled
  once they are.

The scope of a settled claim is `every` for every value of the params, `model` for the model's
values, `limited` for every value of the params that `reason` names or that the model's constraints on them allow, `capped` for
those up to a limit that the prover chose and `reason` names, which includes the model's, or `constrained` for the states that the model's `constraint`s allow. A proof joins an unlock
or a send to the step before it, as the search does. `--fine` is there to test that joining: with it both
wait until the step is over and are then steps of their own, for the proof as for the search.

## Contracts on return

`ensures NAME on return { P } unless { U }` on a `proc` is a claim about what an operation leaves
behind for its caller: `P` holds in the state just after each step in which the process returns,
unless `U` does. It has the statuses above, as an invariant has. A change that stops a DROP from
doing its own cleanup passes every invariant, since a later background pass still cleans up, and
every `eventually`, for the same reason. It breaks a contract on the DROP's return.

- `check` reports a broken contract with the run that ends at the return.
- `prove` proves it by induction, as an invariant: a fact about where the process stands before it
  returns may be needed, as a `lemma`.
- `audit` turns each comparison of `P` and `U` around. A turn that no run notices is `untested`:
  either no return reaches it, or an `unless` always holds there.

Write a `variant` that leaves the duty out, with `expect [VARIANT] => violates NAME;`. The syntax is
in [syntax.md](syntax.md#contracts-on-return).

## Claims and requirements

`covers "R-C3"` after a claim's name says which requirement of a Markdown file it stands for, and
`danger coverage --requirements FILE.md MODEL.dg` lists each requirement with its claims, their
verdicts and the variants that break them. It fails on a requirement that no claim covers, or whose
claims no variant breaks. See [cli.md](cli.md#requirements).

## After a failure

The local search does not stop at the first failure. It prints that trace at once and goes on, so that one
run gives each broken claim its own shortest trace. It ends at twice the states it had at the first failure,
or at 20,000 if that is more. When it looks for the claims of a `violates` (`danger test`, `--until`), it
goes to four times as many, or 200,000: then a claim that it has not broken is `unchecked`, and the
`expect` fails with `No run that this search made breaks ..`. It never searches on for ever, even where
the states have no end (a counter that only grows) and no run can show a liveness claim broken.

- A state that breaks an invariant, or a step that breaks a transition, is an ordinary part of the run. If
  the search sees every state, the claims that nothing broke are `checked`.
- A panic or an overflow ends its run. What the process would do next is unknown, so a claim that it
  could still change stays undecided. An invariant is `checked` if the process that panics can write
  neither what the invariant reads, nor what the processes read that write that. This is not worked out
  for a program with mailboxes, `start`, monitors, `havoc`, a `constraint` that cuts the search, or an
  ordering weaker than `seqcst`. All else waits until the panic is fixed.
- An invariant that panics is not asked again. It stays undecided, as does whichever of `panic` and
  `overflow` is not broken yet.
- `danger test` stops once each failure that a case expects has been found, or as soon as the first
  one is another.
- The MIR explorer goes on in the same way and for as long. Its verdict on what holds is one for the whole
  program, so the claims that nothing broke stay undecided until the others are fixed.

## A search that cannot end

A counter that never stops makes a model endless, and a larger `--max-states` only moves the point where
the search is cut. A cut search looks at the run to one of its last states. When the search does not get
wider and a word grows at every point of that run, or a word grows by 256 or more, the claim's reason names
it, and `next` is a step that ends: `--prove`, then a `constraint` on that word. This is a hint and
settles nothing.

## Exit codes

| Code | Meaning | What to do |
|---|---|---|
| 0 | Every claim is settled, or the source accepts the gap | Nothing |
| 1 | A claim is broken | Fix the program: the trace is a real run |
| 2 | A claim is undecided | Follow the claim's `next` |
| 3 | The checker refuses the program | Read the reason. It may have behaviors the checker does not explore |
| 4 | The input or command line is not valid, or a tool is missing | Fix that first. No claim was tried |

## A process that waits for ever

By default a process is weakly fair: it moves if it stays able to. One that needs a lock which another
keeps taking is able to again and again, but never for good, so a `leads_to` or `eventually` claim that
needs it to move is broken. Below the trace, `WAITS` names the process and the step that stops it.

`next` gives a `fair strong NAME;` line, or an `unfair` to drop, only after a second search in which
nothing breaks the claim with that change. The line is an assumption about the real program. Write it
where the lock hands out turns, as one with a queue does. Otherwise change the program, for example so
that the waiter reads an atomic. If no `fair` line would settle the claim, the report says so.

## Accepting a gap

```rust
accept overflow: "a ticket lock hands out fewer than 2^32 tickets between restarts";
```

`accept CLAIM: "REASON";` names one claim by its id. It lets an undecided claim pass and is shown
in every report. It never excuses a broken claim, never settles a proof that rests on the claim,
and never lets an optimization rely on it. Accepting a claim that is settled anyway is an error,
so an acceptance goes away once it has done its job. There is no flag for it: a gap belongs in the
source, where a review sees it.

An acceptance speaks for the default case, where it must still be needed. A run of a `variant` or a
named `model` never calls it stale, and `--spec` does not read it.

`danger audit` reads two more ids: a break that no claim notices, and a `variant` that no `expect`
line runs. See [Auditing claims](audit.md#accepting-a-gap).

## Expecting a proof

`expect [] => pass;` needs every claim settled or accepted. A model whose states never end can
state instead what is proved:

```rust
expect [] => proved lag given overflow;
```

`danger test` then runs the prover, and the case matches only if the claim is proved, the proof
rests on exactly the claims listed, and a short search finds nothing broken. A proof that comes to rest on more, or
on less, fails the case, so the line stays true.

A proof for the model's own values of the params meets that line too. To ask for more, say so:

```rust
expect [] => proved lag for every size given overflow;
```

Then the case fails unless the proof covers every value of the params that the model's constraints on them allow. Write it
wherever you have such a proof: a later change that leaves only a proof for the model's values then fails the test.
