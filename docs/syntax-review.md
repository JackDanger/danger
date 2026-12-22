# Review of `docs/syntax.md` (Danger surface syntax)

I read the proposal, DESIGN.md, PROTOTYPE.md, the five examples, `model.rs`, `check.rs` and `net.rs`. Nothing was edited. I could not check Rattle's own semantics for `ghost` or `old`, so those points are flagged as questions.

## Ranked issues

**1. `ghost { }`, `announce` and `transition` take their meaning from step placement, which "nobody writes".**
- **Problem:** DESIGN §3.3 requires shared-ghost writes and monitor observations to be anchored to one real operation. The proposal keeps them free-floating; they attach to whatever step the checker forms.
- **Failure:** P1 runs `store x = 1; announce Stored;` and P2 runs `let v = load x; announce Saw(v);`. Natively `Saw(1)` can precede `Stored`; in the model it never does, so a monitor asserting that order passes. Worse, adding a `try_recv` elsewhere demotes `send` to N (§2.4), steps split, and verdicts change from an unrelated edit.
- **`transition` failure:** with `counter += 1; send ..; black = false`, the reduced mode sees one step and `--fine` sees two. The modes disagree on any non-transitive predicate, which breaks the cross-validation contract.
- **Fix:** anchor in the syntax, and restrict `transition` to shared and anchored ghost state.
  ```
  store x = 1 with { announce Stored; log.push(1); }
  let ok: bool = cas(S, a, b) with |ok| { if ok { .. } }
  ```

**2. "Desugar before Rattle's parser" with contextual keywords is an unproved second parser.**
- **Problem:** Danger statements nest inside Rattle blocks, and Rattle expressions nest inside Danger statements. The pre-pass must therefore find statement and expression boundaries itself, and the no-backtrack proof covers a language no user writes.
- **Failures:**
  - `send to to peer;` with a local named `to`. The proposal's own example has `let to`, and it works only because `node[to]` is bracketed.
  - `announce (a, b);`, `assert (x);` and `load (S)` are calls or statements depending on a second token.
  - `receive {` and `either {` collide with struct literals.
  - A catch-all binding named `after` silently becomes a timeout. `after(d)` is also a tuple-struct pattern.
  - `ghost` is already Rattle-reserved. Either Danger steals it or the two meanings collide (unverified which).
  - `old.x` may collide with Rattle's contract syntax (unverified).
  - Type and borrow errors point into desugared text.
- **Fix:** hard-reserve Danger keywords inside `proc`/`machine`/`spec`/`monitor` bodies, with `r#to` as the escape. Keep them contextual only at item level. Use call forms for operations: `cas(S, old, new)`, `fetch_add(S, v)`. Extend the forked grammar and re-run the proof, rather than pre-passing.
- **Model lowering:** it cannot be a desugaring at all. It needs control flow, which is why the "no interleaving in `match`" limit exists in the prototype.

**3. Fairness is hard-wired, which contradicts DESIGN §3.7 ("no default fairness", per-action WF/SF).**
- **Problem:** `check.rs` knows only weak fairness per process and strong fairness per (receiver, sender). There are no named actions.
- **Failure:** in any retransmission protocol (alternating bit, Paxos with loss), the adversary always picks `drop`. Liveness then fails with no way to state SF(deliver).
- **Spec liveness:** a `spec` has no processes, so its `property` has no defined fairness. `refines` is safety-only, so a program that never decides still refines Consensus.
- **Fix:**
  ```
  fair strong link.deliver;
  fair weak worker[i];
  spec S { fair action decide(v in VALUES) when .. { .. } }
  ```
  `refines` should then check each fair action as a leads-to, and print "safety only" otherwise.

**4. The fault and environment model is gone.**
- **Problem:** the prototype's `send lossy` is dropped. There is no duplication, no crash/restart (§3.8), no timers beyond `after`, and no bounded mailbox with back-pressure. Raft, 2PC with coordinator failure and lease protocols cannot be written.
- **Fix:**
  ```
  proc acceptor[a in 0..N] daemon mailbox(lossy, duplicating) crashes(MAX_CRASH) {
      durable let promised: u64 = 0;
      ..
  }
  ```
  Add `mailbox(bound K)`, whose `send` blocks and is N.

**5. Unmatched messages are silently deferred, contradicting DESIGN §3.5 (an error, as in P).**
- **Failure:** porting the Paxos proposer, stale `Promise`s that today fall into `_ => {}` now stay queued forever. Each leftover permutation is a distinct state, and natively the mailbox leaks with O(n) scans. In a `daemon`, a mistyped handler is never reported.
- **Fix:** unhandled is an assertion failure. Deferral is explicit: `defer Msg::Accept { .. };`.
- **Related:** `from s` has no value on `unordered` mailboxes, because `net.rs` stores `ANY_SENDER`. Reject it there.

**6. `forall` has an invisible extent and two meanings.**
- **Failure:** `property detected: forall n in node: !n.active ~> terminated;` parses as the per-index prefix form, ∀n (¬active ~> T). The author meant (∀n ¬active) ~> T. Both compile and the verdicts differ.
- **Second failure:** in `f(forall x in s: p(x), y)` the body swallows `, y`.
- **Fix:** mirror `for`, with the no-struct-literal head rule: `forall n in node { !n.active }`. Reserve the prefix form under a different word: `property p for i in 0..2: P ~> Q;`.

**7. `model { CAP = 2; }` overrides constants that appear in types.**
- **Problem:** the MPMC queue has `[u64; CAP]` and `const fn initial_sequence() -> [u64; CAP]`. DESIGN §3.9 and §6.2 forbid model constants in types. Otherwise every model is a full rebuild, or the examples do not port.
- **Fix:**
  ```
  param CAP: usize = 1024;
  shared slot: [u64; CAP] = |k| 0;
  ```
  `param` is banned in ordinary types; shared arrays lower to slices in the model.
- **Related:** Peterson's `if !MODEL { .. }` has no stated equivalent. Keep one mechanism, `cfg!(model)`, alongside `model {}`. `#[model]`, `#[native]`, `MODEL` and features make four.

**8. Arm and handler bodies cannot interleave.**
- **Problem:** a `machine` handler cannot `lock`, `load` or do a nested `receive` (P's `receive` in a handler). Machines are then pure-message toys.
- **Fix:** lower each arm to "bind message and arm index, then branch", which is the workaround users are told to hand-write.

**9. `load .. until` is sound in the model but under-specified natively.**
- **Soundness:** erasing failed loads is sound, because a discarded read commutes with everything. Deadlock detection improves over spin loops. Under weak fairness an intermittently true condition can starve, which matches native behaviour.
- **Native obligation:** every write to an awaited `shared` must wake waiters, and `u64` needs a side word. Otherwise a lost wake-up is a native hang the model lacks, which violates T4. State this as a rule.
- **Gap:** it covers one location (Peterson's wait cannot use it), and there is no condition variable at all.
- **Fix:** add a conditional critical region as a single R operation, with native notify on unlock: `lock M until M.len > 0 { .. }`.

**10. `either` is sound but adds no power.**
- **Problem:** commit-then-block is faithful to native behaviour, but it is exactly `choose` plus `if`. It also inverts PlusCal's `either`, where a disabled branch is not taken, so experts will misread it.
- **Fix:** use DESIGN's named alternatives, which are the hook for item 3: `choose { more => { .. } stop => { .. } }`.

**11. Smaller gaps.**
- Nondeterministic init: `shared x: u8 = choose 0..3;`, also for spec `var`. An init process distorts refinement's init check.
- `worker[i].enabled()`: the checker already keeps the bitmask.
- `constraint EXPR;`, `symmetric` and `view` inside `model`.
- Dynamic creation: `proc w[k in 0..MAX] dormant` plus `spawn w[k];`.
- `expect [f] model big => ..`.
- `spec` constants: `refines Consensus(VALUES = ..)`.
- `at(cs)` as an identifier. The string form panics at check time on a typo.
- CHOOSE and sets: iterators over `BTreeSet` suffice.

**12. Cut.**
- `broadcast`: a `for` loop of sends in the same step.
- `either`: see item 10.
- `ignore A, B`: use the or-pattern `A | B`.
- `machine`: keep only if item 5 makes it stricter than `proc` plus `receive`.

## Constructs that hold up

- **`eventually P` as init ~> P:** sound. Fingerprint-equal revisits of the initial state have the same fair futures.
- **Parameterized actions:** sound for safety and better than the old `next |a, b|`. Allow state-dependent domains, and say that a merged step performing two abstract actions needs a `label`.
- **Selective receive under pairwise FIFO:** the receive stays R and `send` stays L, given `after` is modelled as always enabled. That is an over-approximation, sound for safety.

The proposal also breaks its own rule that unimplemented syntax is "a silent lie". The prototype parser has no `receive`, `either`, `announce`, `monitor`, `transition`, `spec` or `until`.

## Recommended grammar

```
stmt     := op ["with" [ "|" ident "|" ] block] ";"
op       := "store" place "=" expr
          | "let" pat ":" ty "=" ("load" place ["until" expr] | rmw "(" place {"," expr} ")")
          | "lock" ident ["until" expr] block
          | "send" expr "to" expr
          | "choose" "{" {ident "=>" block} "}"
          | "receive" "{" {arm} ["else" ["after" "(" expr ")"] "=>" block] "}"
arm      := pat ["from" ident] ["if" expr] "=>" block
          | "defer" pat ";"
quant    := ("forall" | "exists") ident "in" expr block
property := "property" ident [ "for" ident "in" expr ] ":" temporal ";"
fair     := "fair" ("weak" | "strong") action_path ";"
action   := ["fair" ["strong"]] "action" ident "(" params ")" "when" expr block
procmods := "daemon" | "unfair" | "mailbox" "(" disc {"," disc} ")" | "crashes" "(" expr ")" | "dormant"
```

`else` is Rattle-reserved, so it can never be a binding.

```danger
param ACCEPTORS: usize = 3;

proc acceptor[a in 0..ACCEPTORS] daemon mailbox(lossy) crashes(1) {
    durable let promised: u64 = 0;
    loop {
        receive {
            Msg::Prepare { ballot } from p if ballot > promised => {
                promised = ballot;
                send Msg::Promise { ballot } to p;
            }
            Msg::Accept { ballot, value } from p if ballot >= promised => {
                promised = ballot;
                send Msg::Accepted { ballot, value } to p;
            } with { votes.insert((ballot, value, a)); announce Voted(a, ballot); }
            Msg::Prepare { .. } | Msg::Accept { .. } => {}
        }
    }
}

fair strong acceptor.deliver;
property decided: eventually forall p in proposer { p.done() };
property detected: forall n in node { !n.active } && in_flight == 0 ~> terminated;
```
