# Hot swapping with rRETL lens pairs, proved in AnTT

A small model of in-memory hot swapping between two versions of a program. State is moved from
v1 to v2 a unit at a time while requests keep coming in, and it can be rolled back the same way.
It is a design prototype for later Rattle programs. There is no database: everything is in memory.
AnTT checks the model in `src/`. The separate [live demo](live/) runs native Rattle code on macOS.

## Use it in your own program

The next Homebrew release after 2026-12-23 has `rattle-live`, and the next Python package has
`python -m rattle_native live`. It runs a program and swaps in each change that you save, with the state kept:

```sh
rattle-live new counter && cd counter && rattle-live
```

It's an experimental development tool. The program has to use the crate `traceable`, and actions that can't be
undone, such as payments, aren't taken back. AnTT checks only the migration model on this page, and not that tool.
[How to use it](../rattle/tools/trace-back/README.md#write-your-own-program).

## Try a live upgrade

Install the [native Mac compiler](../rattle/tools/release/GETTING-STARTED.md) and put `rattle`
on PATH or set `RATTLE_BIN`. From the repository root run `python3 hotswap/live/live.py`.
Use Python 3.9 or newer and Homebrew Bash. In another editor, change the increment in
`hotswap/live/v2.rt` whenever you want to try a new version.

```text
tick ada
build
tick ada
switch
tick ada
rows
surname grace Hopper
rollback
get grace
get ada
quit
```

Wait for the build to finish before `switch`. With the supplied files Ada's count goes
1 → 2 → 4. At `rows`, Ada has split name fields while Grace still has one name.
The surname edit sets the missing separator bit, so v1 reads “Grace Hopper” after rollback.
Repeat `build` and `switch` to load another edit without restarting the host.

A Python host serializes requests per session. Different sessions can run concurrently. Each tick runs a fresh
native Rattle child with the count as input. A request selects its executable after acquiring the session lock.
A switch changes the selection for subsequent requests, including ones still waiting for that lock. A failed build or startup check leaves the
active binary unchanged. Failed requests and counts outside u32 leave the row untouched.
Run only trusted local code. The host provides no sandbox or durable storage.

Run `python3 -B hotswap/live/test_live.py` for native switching, rollback, failure cases
and 341 name round trips. The demo deliberately changes counter behavior between versions.
The trace refinement theorem below requires equivalent behavior and does not cover that change.

### Requests in flight

Run `python3 -B hotswap/live/concurrent_demo.py` from the repository root.
The demo pauses an Ada request after it selects v1. It switches to v2 and
edits Grace while Ada is still busy. A second Ada request waits, then migrates
the result of the first. The demo repeats the schedule during rollback and
checks that Grace keeps her surname. Sixteen competing increments of Ada
must then return each count from 7 through 22 exactly once.

The switch is global but each request pins its version independently.
Old binaries stay available until the host exits. The AnTT model assumes
atomic per-key steps. The lock protocol and its progress are tested here
and remain outside the model. The demo covers a fixed set of keys.

## The design

- **The store** maps keys to independent units (sessions, records). Units refer to each other by
  key, never by pointer, and no step changes a key.
- **A unit** is `old x` (a v1 state), `new y r` (a v2 state with its residual `r` kept beside it in
  memory) or `born y` (created under v2, so it has no residual).
- **An rRETL pair** has `fwd : S1 → S2`, `rex : S1 → R` (exactly what `fwd` loses) and
  `inv : S2 → R → S1`. Its laws are:
  - Roundtrip: `inv (fwd x) (rex x) ≡ x`.
  - Putback: for `y` that fits `r` (stays in the pair's image), `fwd (inv y r) ≡ y` and
    `rex (inv y r) ≡ r`.

  A `born` unit has no residual, so it goes down by a declared `down : S2 → S1`, which may lose
  information.
- **Migration is gradual.** `migrate` turns `old x` into `new (fwd x) (rex x)`, one key at a time,
  and requests can come in between any two steps. With the read barrier on (v2 active), a request
  that hits an Old unit migrates it first and is then served by v2. With it off, Old units are
  served by v1 and migrated units by v2.
- **Rollback is gradual too.** `rollback` turns `new y r` into `old (inv y r)`, so edits made under
  v2 are carried back. It turns `born y` into `old (down y)`.
- **What v1 sees** of a unit is `view`: `x`, `inv y r` or `down y`. What v2 sees is `view2`:
  `fwd x`, `y` or `y`. The abstract state of a store is `view` at every key.

The example pair (`src/Example.antt`) maps v1 `{count : u32, name}` to v2
`{count : u64, first, last}`. Text is a list of character codes. `fwd` cuts the name at its first
space. It loses one bit: whether there was a space when nothing follows it ("Ada" and "Ada " both
become first "Ada", last ""), and `rex` keeps that bit. `fits y r` is the check that a runtime can
run: the count fits in u32, the first name has no space, and the residual says "space" or the last
name is empty. `down` guesses the bit and clamps the count to u32, so it is lossy.

## The theorems

`src/Swap.antt` holds the general model over any pair, with the laws as hypotheses.
`src/Example.antt` holds the example and the general theorems applied to it.

**1. Lens laws (example)**
- `roundtrip`: `inv (fwd x) (rex x) ≡ x` for every v1 state.
- `putback`: for every `y`, `r` with `fits y r ≡ true`, `fwd (inv y r) ≡ y` and `rex (inv y r) ≡ r`.
- `forward-loses`: `fwd` really loses information: "Ada" and "Ada " map to the same v2 state, and
  only `rex` tells them apart.
- `fits-needed`: putback without its condition is false. Some edit (a last name for "Grace") is
  lost by `fwd ∘ inv`.
- `fits-image` (general): whatever fits is exactly what some v1 state migrates to.

**2. View invariance**
- `view-migrate`: migrating a unit does not change its v1 view. This uses only the roundtrip law.
- `view-rollback`: neither does rolling it back. This needs no law.
- `moves-view`: after any sequence of migration and rollback steps, at any keys, the store's
  abstract state is unchanged.
- `invisible`: so any observer of the v1-level state gets the same answer.
- `ex-invisible`: the example form. Any mixed store reached from a v1 store `st` has abstract
  state `st`.

**3. Refinement over traces.** A trace mixes `move (up k)`, `move (undo k)` and `req k e`.
- `SimState`, `SimOut` are the refinement condition: `step2 (fwd x) e` has state
  `fwd (step1 x e).state` and the same output.
- `outputs-refine`: under that condition alone, for any trace of requests and migration steps
  (no rollback), in either mode (read barrier, or v1 on Old units), the swapping program gives the
  same outputs as v1 alone. The proof is by induction on the trace. It keeps a relation per key,
  `Weak`: an Old unit equals the v1 state, and a New unit's v2 state is `fwd` of it.
- `trace-refines`: rollback steps can be anywhere in the trace if also `Stable` holds: no v1
  request changes what `fwd` loses (`rex (step1 x e).state ≡ rex x`). Then the outputs match v1
  alone, and the final store's abstract state is v1's final state. The proof keeps the relation
  `Strong`, which also says the residual is right.
- `ex-refines`: the example meets `SimState`, `SimOut` and `Stable` (`sim-state`, `sim-out`,
  `stable`) for its requests `bump` (saturating u32 increment), `peek` and `rename`. So the theorem
  holds for every trace and every v1 store.
- `demo-run`: a concrete trace (bump, migrate, rename served by v2, roll back, peek), evaluated by
  the checker.

**4. Rollback**
- `rollback-migrate`: rolling back a migrated unit is rolling back the unit. This uses the
  roundtrip law.
- `exact-restore`: with no edits, a full rollback after any migration and rollback steps restores
  the exact original store. `ex-restore` is the example.
- `rollback-keeps-edit`: for `new y r` with `y` fitting `r`, migrating the rolled-back unit gives
  `new y r` back, so the v2 edit is carried into the v1 state. `rollback-view2` says the same
  through `view2`.
- `edits-survive`: a whole run of v2 edits that keep the unit fitting survives a rollback.
  `ex-edits` applies it to the example, where every request keeps a unit fitting (`keeps-fit`).
- `demo-carried`: "Ada Lovelace", migrated, last name set to "Byron" under v2 (an edit v1 cannot
  express), rolls back to "Ada Byron".
- `demo-refused`, `demo-dropped`: for "Grace" (no space), setting a last name does not fit, and a
  rollback by the residual would drop it. A runtime must check `fits` before accepting such an
  edit, or before rolling back.
- `repair-stable`, `repair-complete`, `surname-survives` and `demo-repaired` show how to
  update the residual for a surname edit. The edit survives ordinary requests and rollback.
  This cannot fix overflow or a space inside the first name.
- `born-rollback`, `down-exact`, `down-lossy`: a born unit rolls back to `down y`. Its v2 view is
  `fwd (down y)`. In the example that equals `y` when the count fits u32 and the first name has no
  space, and it differs for a count of 2^32.

**5. Invariants across the switch**
- `inv-transfer`: v1's invariant (count < 2^32) gives v2's invariant (count < 2^64, first name
  without a space) after `fwd`.
- `fits-fwd`: a freshly migrated valid unit fits its residual, so v2 edits start inside the image.
- `rollback-valid`, `down-valid`: rolling back a fitting unit, or taking a born unit down, gives a
  valid v1 state.
- `switch-ready`, `ex-switch`: from a v1 store where every unit holds Inv1, after any sequence of
  migration steps every Old unit still holds Inv1 and every New unit holds Inv2. So v2's
  preconditions hold at the switch and throughout.

## Checking

```sh
cd hotswap
nice -n 10 ../rattle/build/cargo-mac/release/antt check -j 1 --no-cache src
```

`../rattle/build/cargo-mac/release/antt` is the native AnTT built as in
[ARM64-MACOS.md](../rattle/docs/ARM64-MACOS.md); any AnTT build of this repository works. The check takes about
0.5 s and exits 0 with 132 declarations admitted, no holes and no axioms. Without `--no-cache`, it
uses AnTT's cache. `antt-project.json` mounts `std` and `native` from `../antt/lib` and enables the
`nat` extension.

## What is NOT modelled

- **Threads and in-flight requests.** Steps are atomic and happen one at a time in the trace order.
  A request that has started under v1 and is still running when its unit migrates, two requests
  racing on one unit, and locking are all absent. In a real program, each unit's migrate or serve
  step must run under that unit's lock, or on its owning thread.
- **Requests that touch several units.** Each request reads and writes one key. Keys are stable
  values, but a request that reads unit A (migrated) and unit B (old) is not covered.
- **Pointers.** Units refer to each other only by key, which is what makes per-unit migration sound.
  A pointer into a unit's memory, which changes when the unit is replaced, is outside the model.
- **External resources.** Sockets, files, timers, device handles and other state outside the store
  cannot be migrated by a pure function, and none of them is modelled.
- **Timing and resources.** The model says nothing about how fast migration goes, how much memory
  holding both `y` and `r` costs, or when the residuals can be dropped (after a commit point
  following which no rollback is allowed).
- **Born units in refinement.** `outputs-refine` and `trace-refines` relate stores without `born`
  units (a v1-only run has nothing to compare them with). Born units are covered only by the
  rollback and invariant theorems.
- **The live host.** The proofs cover the AnTT functions. Process execution, the Python
  implementation and the compiled Rattle binaries remain outside that proof.
