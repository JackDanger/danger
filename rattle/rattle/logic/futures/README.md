# Futures

An `async fn` is proved as straight-line code. Start with `../descriptions/src/Futures.antt`, which is the only file that a function's statement mentions.

```rattle
async fn set_later(target: &mut u8, value: u8)
    ensures { target.new ≡ value }
    canceled { target.new ≡ target.old }
{
    let mut copy = 0;
    other::set_later(&mut copy, value).await;
    *target = copy;
}
```

## Big ideas

1. **Its result is an ordinary opaque type.** A caller is proved for any type whose `Future` and `Drop` keep the clauses.
2. **An `await` is a call that may also be canceled.** Every variable, loan and fact is still there afterwards. The `canceled` clause is a goal at each `await`, and before the first poll. A linear future has no drop, and so none of those goals.
3. **Nobody writes an invariant for a state.** A suspended future owns what the checker's state means at its `await`, so its type is worked out from the derivation.
4. **The proof is of the state machine's own MIR.** That is four ordinary functions, which create, poll, finish and drop it. The derivation from a label on also serves a poll that starts there.
5. **A late poll panics.** So `poll` requires nothing. The function's `panics_only_if` covers only the polls that find it pending, and a caller that can't panic has to show that its own do.

## Reading order

| File | What it has |
|---|---|
| `Members`, `Hidden` | The ghost members and the type that it doesn't see |
| `Task`, `Entering` | How each of the four functions gets at the state |

The body is proved by `../checker/src/Async`, whose tests have the statement and proof of the function above. All of it rests on `../coroutines`, which has one theorem for any coroutine that is proved by hand.

## Limits

- No contract says that a future is ever ready. A total one only returns from each poll.
- An `async fn` has only plain clauses, and can't hold a lock with a level across an `await`.
- No ghost variable outlasts an `await`, since the future's name would have to carry its formula.
- The checker reaches through a `&pin mut` only if its type is `Unpin`.
- A tuple and an array have no pinned states, so a future in one can't be pinned there.
- The thread locals that the body uses have to be alive at every total poll, whichever part of it runs. The compiler infers them, and has no proof for an `async fn` whose `total_if` lists them with `AreAlive`.
- A type's invariant can't be broken across an `await` behind a `&mut`, since the future may be forgotten.
