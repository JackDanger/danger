# Claims

A model makes claims: each `invariant`, `transition`, `property` and refinement it declares, and
the built-in ones that no declaration asks for: no `panic`, no `overflow`, no `deadlock` and no
`leak`. A run gives every claim one status. It succeeds only when every claim is settled.

| Status | Meaning | Settled |
|---|---|---|
| `proved` | Induction covers every run, provided the claims listed in `given` hold | Once each of those is settled |
| `checked` | Every state was explored | Yes |
| `broken` | A real run breaks it. The trace shows it | No |
| `unproved` | A proof was tried and failed, and no run is known to break it | No |
| `unchecked` | Nothing decided it | No |

`crates/danger-rt/src/claims.rs` defines how the answers of several engines combine:

- A real failing run outranks every proof.
- Answers add up. A search that stops early takes nothing from a proof.
- A proof reaches no further than what it rests on. An invariant proved up to the first overflow
  is settled only when `overflow` is, and then for the narrower of the two scopes.
- Proofs that rest on each other settle nothing until something else settles one of them.

The scope of a settled claim is `every` for every value of the params, `model` for the model's
values, or `constrained` for the states that the model's `constraint`s allow.

## Exit codes

| Code | Meaning | What to do |
|---|---|---|
| 0 | Every claim is settled, or the source accepts the gap | Nothing |
| 1 | A claim is broken | Fix the program: the trace is a real run |
| 2 | A claim is undecided | Follow the claim's `next` |
| 3 | The checker refuses the program | Read the reason. It may have behaviors the checker does not explore |
| 4 | The input or command line is not valid, or a tool is missing | Fix that first. No claim was tried |

## Accepting a gap

```rust
accept overflow: "a ticket lock hands out fewer than 2^32 tickets between restarts";
```

`accept CLAIM: "REASON";` names one claim by its id. It lets an undecided claim pass and is shown
in every report. It never excuses a broken claim, never settles a proof that rests on the claim,
and never lets an optimization rely on it. Accepting a claim that is settled anyway is an error,
so an acceptance goes away once it has done its job. There is no flag for it: a gap belongs in the
source, where a review sees it.
