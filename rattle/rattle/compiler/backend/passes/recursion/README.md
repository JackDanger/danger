# Recursion to a loop

A function's last calls of itself become jumps to the top of one loop around its body.
If it adds, multiplies or takes `^` of an earlier value with the call's result, a variable gathers those values instead.

## Big ideas

- **It is a pass on MIR,** so it holds on every target and for shared generic code.
- **The loop's silent step stands for the call's.** So an endless recursion becomes an endless loop, which MIR allows, since running out of stack is never forced.
- **It adds nothing.** It has no new variable and names no new table, and can follow any other pass.

## What to read

`theory/src/Recurred.antt` states the theorem about programs, and `executable/specs/Recurred.antt` takes it to `IsBuiltFrom`.

## Limits

- The compiler runs it only at O3.
- A call inside a `with_storage` or a `with_witness` stays, even if the storage is unused. An endless recursion there runs out of addresses, and a loop wouldn't. A borrowed parameter has such a storage, so a call in an arm of `match n.cmp(&k)` stays, as does one in an arm of `match s.split_first()`, and takes a frame at each depth.
- A gatherer, or a cycle among the arguments, needs a spare variable of the right type.
- A joined value has to be a parameter, a constant, or assigned earlier in an enclosing body, since it is read before the call and not after.
- With a gatherer, no `return` may be inside a storage.
- A result that is joined twice or tested twice keeps its call.

## Origin

The tree's `NOTICE` says where the idea and the three operations come from.
