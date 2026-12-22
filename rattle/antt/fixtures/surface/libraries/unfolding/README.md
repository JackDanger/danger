# Library fixture `unfolding` — texts written against rules for what conversion unfolds first

Where conversion meets two folded applications of two different definitions, it unfolds the one that was admitted
later and compares again. Other rules have been tried in its place, and each text here was written to make one of
them lose: it is cheap under the rule above, and dear or refused under that one. Which rules, what each text cost under
them.

- The fixture gate holds that every module is admitted at the default limit.
- `crates/antt/tests/what_conversion_unfolds_first_cost.rs` holds their steps.

## What each text guards

Each module's header says it in full. (A wrapper here holds a `let` so that the rule tried did not take it for an alias.)

| modules | what must stay so |
|---|---|
| AnAliasKeepsTheTurnFromItsArgument, ANotationKeepsTheTurnFromItsArgument | a definition that rests on an alias unfolds before it, so the two sides meet at the alias, folded; the alias is not opened first, which would set its argument's head against the other side |
| AConstructorsWrapperKeepsTheTurnFromItsArgument | the same of an alias and a later definition that does not rest on it |
| AnObjectMapMeetsItsFunctorFolded, AWideObjectMapMeetsItsFunctorFolded, AnAliasThatUsesItsVariableSixTimesIsMetFolded, TwentyComparisonsOfAnObjectMapWithItsFunctor, AnAliasThatUsesItsVariableSixtyTimesIsMetFolded | an alias that uses its variable several times is met folded and its argument compared once |
| ABodyOfSixtyFourNodesIsNoCliff with ABodyOfSixtyFiveNodesIsNoCliff | the size of a body that is never opened decides nothing |
| UsesFun3, UsesFun4, UsesFunLifted | neither a module's name nor a `use` line that nothing uses decides anything |
| PickUses, with PickF and PickQ | a `use` line that nothing uses raises no module: with PickF's line counted, `uses` would have another body, and taking the line off would move it (`crates/antt/tests/unused_oracle.rs`) |
| AHeadBehindAWrapperIsNotMetTooSoon | two sides are not taken to meet at a head that stands behind a wrapper, where the arguments would be compared first |
| TheSideThatNeedNotUnfoldStaysFolded | the side that need not unfold is not run |

## Modules that import one another

```text
Base ← Lib, Fun3, Fun4        (Lib: an alias and a wrapper over it; Fun3, Fun4: one function under two names)
Tall1 ← Tall2
Base, Tall2 ← FunLifted       (the same function, with a `use` line that nothing uses)
Base, Lib, Fun3 ← UsesFun3    (likewise UsesFun4, UsesFunLifted)
Tall1, Tall2 ← Tall3
Base, Tall3 ← PickF           (the line for Tall3 is one that nothing uses)
Base, Tall1, Tall2 ← PickQ
Base, PickF, PickQ ← PickUses
```
