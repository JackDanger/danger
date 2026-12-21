# The types of fields that `crates/antt-elab/src/matter/matches.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `Across`

Where a call in a `mutual` block gets smaller: what it passes at an argument of the function that it calls is a proper part of the pattern at an argument of the function in whose clause it stands (the matches specification, 11.9.1).

| Field | Type | What it is |
|---|---|---|
| `from` | `u32` | the argument of the function in whose clause the call stands, from 1, the implicit ones counted |
| `from_barred` | `Option<Bar>` | why that function cannot recurse on it, if it cannot |
| `to` | `u32` | the argument of the function that is called, counted likewise |
| `to_barred` | `Option<Bar>` | why that function cannot recurse on it, if it cannot |

## `Arose`

Where an equation arose.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `case` | `Case` | in the case of a constructor: between an index of the constructor's declared type and that of the type that is matched on (the matches specification, 5.2, 12.2, 13.4) | none |
| `opening` | `Opening` | out of an equation at a record type, which was taken apart: with the way down to the component, by the fields' names (the matches specification, 8.2) | `path: Vec<NamedItem>` |
| `rec-node` | `RecNode` | where the recursion goes more than one constructor deep: between an index of the type that is recursed on and its copy (the matches specification, 11.7) | none |

## `Asked`

Which rule was asking, and which of its premises (the matches specification, 18.3, rule C, 5).

| Field | Type | What it is |
|---|---|---|
| `rule` | `Rule` | the rule |
| `premise` | `Premise` | the premise |

## `Bar`

Why a function of a `mutual` block cannot recurse on one of its arguments, whatever the block's calls do (the matches specification, 11.9.2).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `no-below` | `NoBelow` | a recursion on it would have to be the function's first match, and is not `closed_by`: why it would have to be. `in_every_clause`: every clause writes a constructor there, and at an earlier argument too, which is matched first; else: some clause writes none there. | `closed_by: ClosedBy`; `in_every_clause: bool` |
| `no-constructor` | `NoConstructor` | no clause of the function writes a constructor there | none |
| `no-data-type` | `NoDataType` | its type is no data type | none |

## `Barred`

An argument at which some clause of a function of a `mutual` block writes a constructor, and on which it cannot recurse.

| Field | Type | What it is |
|---|---|---|
| `argument` | `u32` | which argument, from 1, the implicit ones counted |
| `bar` | `Bar` | why not |

## `Call`

A call of the function in a clause's body.

| Field | Type | What it is |
|---|---|---|
| `callee` | `Option<NamedItem>` | the function that is called: the caller itself, or another member of its block; none in an `elim` expression, where the "call" is a hypothesis's name (the matches specification, 12.4) Spelled only, as `Skeleton::head` is. |
| `at` | `Span` | where the call is written |
| `written` | `Quoted` | the call as it is written |

## `Clause`

A clause, or a case of an `elim` expression.

| Field | Type | What it is |
|---|---|---|
| `at` | `Span` | the whole clause, or the whole case |
| `number` | `u32` | from 1, as a reader counts |

## `Client`

For whom a witness was wanted (the matches specification, 17.3).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `left-out` | `LeftOut` | the type of what a step leaves out | none |
| `parameters` | `Parameters` | the parameters of the type of the argument that is recursed on | none |
| `solution` | `Solution` | the solution of Field or Binder | none |
| `stays` | `Stays` | the type of an argument at a pretype | none |

## `ClosedBy`

Why a declaration's shape has no such derived definition (the matches specification, 18.6).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `host` | `Host` | the host that declared the type asked for no derived definitions | none |
| `index` | `Index` | the type has an index | none |
| `mutual` | `Mutual` | the type stands in a `mutual` block | none |
| `path-constructor` | `PathConstructor` | the type has a path constructor | none |

## `Column`

What a call does at a place of the patterns (the matches specification, 11.2).

| Field | Type | What it is |
|---|---|---|
| `place` | `PatPlace` | the place |
| `does` | `Descent` | what the call does there |
| `barred_by` | `Option<Box<Call>>` | Where the call gets smaller there: another call that neither does so nor passes its pattern again, so that no recursion there serves both. Sought in the second run of a refused declaration. |

## `ComparedAt`

What a refused comparison compared: the owned twin of a conversion's no (the matches specification, 18.2).

| Field | Type | What it is |
|---|---|---|
| `sides` | `Sides` | the two values |
| `ty` | `Option<ShownTerm>` | the type at which they were compared; none where two types were |
| `reason` | `Reason` | The clauses after the sentence, at a comparison of the text's: what each `?N` that the two sides show stands for, which variables the text cannot name, which definitions stand by their signatures alone. Empty at any other comparison. |

## `CubeOrigin`

What a cube came from (the matches specification, 14.1).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `argument` | `Argument` | a dimension argument of the declared type | none |
| `constructor` | `Constructor` | a path constructor's case | `constructor: Box<NamedItem>` |
| `goal` | `Goal` | a goal that is an extension type, for whose dimensions the clauses write patterns | none |

## `Cut`

How a `mutual` block can be cut in two, going by the calls that its clauses write.

| Field | Type | What it is |
|---|---|---|
| `first` | `Vec<NamedItem>` | the functions that can be declared first: none of them calls one of `then`. In both lists functions that call each other stand together, after the others that they call. |
| `then` | `Vec<NamedItem>` | the other functions |

## `Derived`

A derived definition of a data type (the matches specification, 9.6).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `ap` | `Ap` | `Y.ap_c` | `constructor: Box<NamedItem>` |
| `below` | `Below` | `Y.Below` | none |
| `no-confusion` | `NoConfusion` | `Y.no_confusion` | none |
| `rec-below` | `RecBelow` | `Y.rec_below` | none |

## `Descent`

What a call does at a place.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `descends` | `Descends` | its argument is a proper part of the pattern | none |
| `neither` | `Neither` | neither | none |
| `repeats` | `Repeats` | its argument is the pattern again | none |

## `Entry`

An entry of the state.

| Field | Type | What it is |
|---|---|---|
| `name` | `Option<NamedItem>` | as the message's terms show it; none where nothing can name it |
| `ty` | `Option<ShownTerm>` | none at a cube, and where the crate told no more of the entry than its variable |
| `kind` | `EntryKind` | what kind of entry it is |
| `stands` | `Option<Stands>` | where it stands in the text's patterns; none for what stands at no pattern place (a hypothesis, an equation), and in a refusal that is made with no function's clauses in hand |

## `EntryKind`

What kind of entry it is.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `cube` | `Cube` | a cube: dimensions with their faces | none |
| `equation` | `Equation` | an equation | none |
| `hypothesis` | `Hypothesis` | an induction hypothesis, or the record of the hypotheses at every smaller part | none |
| `variable` | `Variable` | a variable | none |

## `Equation`

An equation `Id T v u` of a case: by the side, and never as left and right (the matches specification, 3.6).

| Field | Type | What it is |
|---|---|---|
| `ty` | `ShownTerm` | T |
| `target` | `ShownTerm` | v, the side of the constructor's declared target |
| `scrutinee` | `ShownTerm` | u, the side of the type that is matched on |
| `index` | `u32` | the index position that it descends from, from 1 |
| `path` | `Option<Vec<TargetStep>>` | where v stands in the constructor's declared type, beneath that index: the way down; an equation that a recursion puts has none |

## `FaceKind`

The kind of a face that is no earlier constructor's value (the matches specification, 14.1).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `coercion` | `Coercion` | a coercion | none |
| `composite` | `Composite` | a composition | none |
| `goal` | `Goal` | the goal's own boundary | none |
| `hypothesis` | `Hypothesis` | a recursive field, bare or applied | none |

## `Form`

The three forms of text that are a match (the matches specification, sections 4, 12, 13).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `clauses` | `Clauses` | a function's clauses | none |
| `local-elim` | `LocalElim` | an `elim` expression | none |
| `statement` | `Statement` | the statement of a clause | none |

## `FreePart`

A part of a side of an equation that may compute further.

| Field | Type | What it is |
|---|---|---|
| `term` | `ShownTerm` | the part |
| `by` | `MayComputeBy` | why it may compute further, as far as its head says |

## `HangsOn`

The last entry after `before` that a value or a type depends on, so that it does not live before `before` (`NotBefore`).

| Field | Type | What it is |
|---|---|---|
| `entry` | `Entry` | the entry |
| `typed_over_before` | `bool` | The entry's own type, read back, names `before`: as the two are declared, the entry cannot be bound before it. |

## `HeadKind`

The head form of a type.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `data` | `Data` | a data type | none |
| `declared-record` | `DeclaredRecord` | a declared record | none |
| `ext` | `Ext` | a path or extension type | none |
| `former` | `Former` | another former | none |
| `pi` | `Pi` | a function type | none |
| `record` | `Record` | a record type with no name: a `×` type | none |
| `stuck` | `Stuck` | none: it is stuck | none |
| `subtype` | `Subtype` | a cubical subtype | none |
| `universe` | `Universe` | a universe | none |

## `Hypothesis`

A hypothesis of the recursion that a refusal's terms show, by the name that they show it by. A clause names none: its author writes the recursive call.

| Field | Type | What it is |
|---|---|---|
| `shown_as` | `NamedItem` | the name by which the refusal's terms show it |
| `what` | `HypothesisOf` | what it is a hypothesis of |

## `HypothesisOf`

What a `Hypothesis` is one of.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `field` | `Field` | of one field of the constructor that the recursion has split on: what the function gives there; `field`: the field as it now stands, where that is known | `field: Option<ShownTerm>` |
| `record` | `Record` | The record of the hypotheses at every smaller part, by which a recursion more than one constructor deep goes. | none |

## `Invariant`

The invariants of a state (the matches specification, 3.9).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `names-what-has-left` | `NamesWhatHasLeft` | no value names a variable that has left | none |
| `order` | `Order` | the state's order is the order in which the term binds | none |
| `slots` | `Slots` | every slot's value has its slot's type | none |
| `telescope` | `Telescope` | the context is a well-typed telescope, and the goal a type over it | none |

## `MayComputeBy`

Why a stuck value may compute further: what stands at its head.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-definition-with-holes` | `ADefinitionWithHoles` | a definition that stands by its signature alone, since it, or its `mutual` block, has holes: it computes once they are filled | `definition: NamedItem` |
| `a-sealed-definition` | `ASealedDefinition` | a definition that does not unfold here: it computes where that is unfolded; the finding's `reason` says what to do about it | `definition: NamedItem` |
| `an-outer-variable` | `AnOuterVariable` | a variable that is bound outside the match: it computes at other values of that variable | `variable: NamedItem` |
| `something-else` | `SomethingElse` | none of these is seen at its head | none |

## `Missing`

A case that no clause covers (the matches specification, 4.8), as the clause that is to be written for it.

| Field | Type | What it is |
|---|---|---|
| `case` | `Skeleton` | the clause's left-hand side; of an `elim` expression, the case's pattern |
| `empty` | `Option<NamedItem>` | An argument of that case, as `case` names it, whose type has no constructor that fits there: `elim y [ ]` will do for the clause's body. None: an absurd split was tried of each variable that `case` can name, and none is admitted. |
| `split` | `Option<u32>` | For a case missing from a clause or case whose whole body is `elim y [ ]`: the index in `case.places` of the pattern for `y`. None if no place is `y`'s. |

## `Near`

What is near an equation that no step solves.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `cycle-at-no-live-variable` | `CycleAtNoLiveVariable` | a cycle at no live variable (the matches specification, 7.4) | none |
| `heads-at-an-indexed-family` | `HeadsAtAnIndexedFamily` | one head constructor on both sides, of an indexed family, which is not invertible (the matches specification, 7.3) | none |
| `heads-at-path-constructors` | `HeadsAtPathConstructors` | a head constructor on each side, at a type with path constructors (the matches specification, 14.7) | none |
| `sides-are-one` | `SidesAreOne` | the two sides are one variable, or one component of one: deletion, which is not taken (the matches specification, 7.10) | none |
| `sides-convert` | `SidesConvert` | the sides convert (the matches specification, 7.10) | none |

## `NotBefore`

What is told where a type or a value was to depend on nothing from a certain variable on (to "live before" it), and does depend on something there (the matches specification, section 6).

| Field | Type | What it is |
|---|---|---|
| `asked_of` | `TypeOrValue` | whether the type or the value was asked about |
| `compared` | `ComparedAt` | the value and its copy at fresh variables |
| `before` | `Entry` | the variable that it was to live before |
| `asked` | `Asked` | the rule that asked |
| `hangs_on` | `Option<HangsOn>` | On what it hangs. Sought in the second run of a refused declaration (the matches specification, 18.2): none until then, and none where nothing was found. |

## `Of`

Of which match a refusal is: every finding's first field, boxed. Whether a refusal is a match's is asked of `super::Matter::of_a_match`, and never of a code's first letters.

| Field | Type | What it is |
|---|---|---|
| `label` | `Skeleton` | `f p̄` as it stood where the premise failed |
| `written_as` | `Form` | Which form of text the match is. Section 18.2 of the matches specification calls this field `form`, a name that the JSON keeps for itself (`super::may_name_a_field`). |

## `Passed`

A variable on which the function might have recursed, and was passed over (the matches specification, 11.3).

| Field | Type | What it is |
|---|---|---|
| `candidate` | `Entry` | the variable |
| `why` | `PassedWhy` | why it was passed over |

## `PassedWhy`

Why it was passed over.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `no-below` | `NoBelow` | it is not the variable that is matched on at that point, and its type supports no recursion deeper than one constructor | `closed_by: ClosedBy` |
| `no-head-form` | `NoHeadForm` | its type is no data type, or is stuck | none |

## `PatPlace`

A place in the patterns (the matches specification, 11.1): an argument of the function, and a path down through its pattern.

| Field | Type | What it is |
|---|---|---|
| `argument` | `u32` | which argument, from 1, the implicit ones counted |
| `path` | `Vec<PatStep>` | the way down from that argument, through its pattern; empty: the argument itself |

## `PatStep`

A step of a `PatPlace`.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `con` | `Con` | a field of a constructor pattern `constructor`: the constructor. `field`: among all that the constructor declares, its implicit fields counted, and then its dimensions; from 1. `written`: how a pattern writes that field. | `constructor: NamedItem`; `field: u32`; `written: WrittenAs` |
| `field` | `Field` | a field of a record's pattern, whose label is not its place | `field: NamedItem` |
| `tuple` | `Tuple` | a component of a tuple pattern, from 1 | `component: u32` |

## `Premise`

A premise of a rule, by what it asks.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `body` | `Body` | a clause's body is read (the matches specification, 9.7) | none |
| `carrying` | `Carrying` | a state is carried through a substitution (the matches specification, 7.9) | none |
| `conversion` | `Conversion` | a conversion (the matches specification, 2.4) | none |
| `declared` | `Declared` | a declaration is read (the matches specification, 19.5) | none |
| `emission` | `Emission` | a term is built (the matches specification, 19.6) | none |
| `entry-sort` | `EntrySort` | the sort of an entry's type (the matches specification, 15.1) | none |
| `goal-head` | `GoalHead` | the head form of the type that an `elim [ … ]` is checked against (the matches specification, 12.2) | none |
| `goal-sort` | `GoalSort` | the goal is a Kan type (the matches specification, 15.4) | none |
| `guard` | `Guard` | the rule's guard (the matches specification, 7.0) | none |
| `index` | `Index` | an index is read down (the matches specification, 11.5) | none |
| `invariant` | `Invariant` | an invariant of the state (the matches specification, 3.9) | none |
| `left-out` | `LeftOut` | the type of what the step leaves out lives before the solved variable (the matches specification, 6.3) | none |
| `other-side` | `OtherSide` | the other side lives before the solved variable (the matches specification, 7.5, 7.6) | none |
| `parameters` | `Parameters` | the parameters live before the reach (the matches specification, 11.5) | none |
| `stays` | `Stays` | the type of what stays lives before the variable in hand (the matches specification, 15.2) | none |
| `type` | `Type` | the equation's type lives before the solved variable (the matches specification, 7.5, 7.6) | none |
| `type-head` | `TypeHead` | the head form of a type (the matches specification, 2.2) | none |
| `value-head` | `ValueHead` | the head form of a value (the matches specification, 2.3) | none |
| `wall` | `Wall` | no cube with a face is crossed (the matches specification, 14.4) | none |
| `witness` | `Witness` | the witness (the matches specification, 17.2) | none |

## `Pulls`

A call in a `mutual` block, with where it gets smaller.

| Field | Type | What it is |
|---|---|---|
| `call` | `Call` | the call |
| `caller` | `NamedItem` | the function in whose clause it stands |
| `of_a_sibling` | `bool` | it calls another function of the block than that one |
| `descends` | `Vec<Across>` | every pair of arguments between which it gets smaller |
| `parted` | `Option<Box<Cut>>` | if the function that is called never calls the caller: the cut that puts it first |

## `ReachStart`

Why a recursion generalizes from the argument from which it does (the matches specification, 11.5).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `block` | `Block` | in a block of functions the recursion generalizes all that stands before the argument that is recursed on (the matches specification, 11.9) | none |
| `call` | `Call` | a call that counts writes something other than the argument's own variable at this place `call`: the call. `place`: the place. `one_element`: The argument's type has one element, so what the call writes there converts with the variable. Sought in the second run of a refused declaration (the matches specification, 18.2): `false` means either that it has not one element or that this has not yet been sought. | `call: Call`; `place: PatPlace`; `one_element: bool` |
| `index` | `Index` | an index of the type of the argument that is recursed on names it | `place: TargetPlace` |

## `Rule`

A rule of the specification, by the step's name.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `absurd-split` | `AbsurdSplit` | an absurd split (the matches specification, 4.8) | none |
| `absurd-subtree` | `AbsurdSubtree` | an absurd subtree (the matches specification, 14.6) | none |
| `binder` | `Binder` | Binder (the matches specification, 7.6) | none |
| `call` | `Call` | how a call is served (the matches specification, 11.8) | none |
| `column` | `Column` | the choice of a column (the matches specification, 4.5) | none |
| `face` | `Face` | the face check (the matches specification, 14.5) | none |
| `field` | `Field` | Field (the matches specification, 7.5) | none |
| `heads` | `Heads` | Heads (the matches specification, 7.7) | none |
| `ind` | `Ind` | `ind y` (the matches specification, 11.6) | none |
| `indirect-slot` | `IndirectSlot` | a pattern at an indirect slot (the matches specification, 4.7) | none |
| `inside-a-cube` | `InsideACube` | a split after a cube (the matches specification, 14.4) | none |
| `leaf` | `Leaf` | a leaf (the matches specification, 9.7) | none |
| `local-elim` | `LocalElim` | the `elim` expression (the matches specification, section 12) | none |
| `lowering` | `Lowering` | the lowering (the matches specification, section 9) | none |
| `mutual` | `Mutual` | functions declared together (the matches specification, 11.9) | none |
| `one-element` | `OneElement` | One element (the matches specification, 7.1) | none |
| `opening` | `Opening` | an opening at a tuple pattern (the matches specification, 8.1) | none |
| `reach` | `Reach` | what a node generalizes (the matches specification, 11.5) | none |
| `rec` | `Rec` | `rec y` (the matches specification, 11.7) | none |
| `record` | `Record` | Record (the matches specification, 7.2) | none |
| `refute` | `Refute` | Refute (the matches specification, 7.4) | none |
| `root` | `Root` | the initial state (the matches specification, 3.8) | none |
| `search` | `Search` | the search for recursion nodes (the matches specification, 11.3) | none |
| `split` | `Split` | a split (the matches specification, 5.1) | none |
| `statement` | `Statement` | the statement of a clause (the matches specification, section 13) | none |

## `Side`

A side of an `Equation`.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `scrutinee` | `Scrutinee` | the side of the type that is matched on | none |
| `target` | `Target` | the side of the constructor's declared type | none |

## `Sides`

The two sides of a `ComparedAt`.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `demanded` | `Demanded` | the text at the span gives one, and its surroundings demand the other | `expected: ShownTerm`; `actual: ShownTerm` |
| `either-way` | `EitherWay` | neither is the expected one | `one: ShownTerm`; `other: ShownTerm` |

## `Skeleton`

A label as a clause's left-hand side (the matches specification, 3.5, 4.8). It is FLAT: a pattern nests as deep as its author likes, and no type here nests with it, so that every walk over one is a loop.

| Field | Type | What it is |
|---|---|---|
| `head` | `Option<NamedItem>` | The function, as a clause that stands where its clauses stand writes it before its arguments: `f`, `◌+◌`, and `(x)` where the bare word would be read as a part of an operator's name. None at an `elim` expression. SPELLED ONLY: it has no whole name here, since a `where` function is no item of its module, and whether the function is one is not known where a refusal is made. |
| `operator` | `bool` | Whether the function's name is an operator's that is sure to be read in operator form there: `a + b`. |
| `arguments` | `u32` | how many arguments there are, the implicit ones counted (a missing case of an `elim` can leave out the implicit binders that the form opens) |
| `places` | `Vec<SkeletonPlace>` | The places IN PREORDER: each argument, and after a place that has parts, its parts, each again followed by its own. |

## `SkeletonHolds`

What stands at a place of a `Skeleton`.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `con` | `Con` | A split put `c Δc` there (the matches specification, 5.1): so many of the places that follow are its fields. In a missing case it may be a definition marked `pattern`, and those places its arguments. `constructor` is spelled as a PATTERN at that place of the text writes it: `(x)`, `D.c`. `operator`: its name is an operator's that is sure to be read in operator form there. | `constructor: NamedItem`; `parts: u32`; `operator: bool` |
| `decided` | `Decided` | the equations decided it: a clause writes a blank there | `value: ShownTerm` |
| `dimension` | `Dimension` | a dimension | `name: Option<NamedItem>` |
| `record` | `Record` | an opening put a record there that takes no tuple pattern: one of the places that follow for each label | `labels: Vec<NamedItem>` |
| `tuple` | `Tuple` | an opening put a tuple there (the matches specification, 8.1): so many of the places that follow are its components | `parts: u32` |
| `variable` | `Variable` | a live variable; no name where no pattern names it | `name: Option<NamedItem>` |

## `SkeletonPlace`

An argument's place in a `Skeleton`.

| Field | Type | What it is |
|---|---|---|
| `implicit` | `Option<NamedItem>` | at an implicit argument or field, its binder's name: it is written `{x = …}` |
| `holds` | `SkeletonHolds` | what stands there |

## `SolvedWhole`

A variable at a record type that an equation has solved whole.

| Field | Type | What it is |
|---|---|---|
| `variable` | `Entry` |  |
| `at` | `HeadKind` | the head form of its type: a `×` type, or a declared record |

## `Stands`

Where an entry of the state stands in the patterns of the function's clauses (the matches specification, 11.1).

| Field | Type | What it is |
|---|---|---|
| `argument` | `u32` | which argument of the function, from 1, the implicit ones counted |
| `whole` | `bool` | Whether it is that argument whole, which the signature declares. Otherwise it is a part of it: a field of a constructor pattern, a component of a tuple. |
| `named_in_the_text` | `bool` | Whether the entry's name is one that a clause of the text writes at that place. Otherwise it is the signature's or a declaration's name for it, or is made up. |
| `part_of` | `Option<NamedItem>` | Where the text has a variable and the match has taken its value apart (an opening in the equations, 8.2): that variable, as the text names it. |

## `TargetPlace`

A place in a constructor's declared target (the matches specification, 3.6).

| Field | Type | What it is |
|---|---|---|
| `index` | `u32` | the index position, from 1 |
| `path` | `Vec<TargetStep>` | the way down from that index, through constructors and records |

## `TargetStep`

A step of a `TargetPlace`.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `con` | `Con` | a field of a constructor, from 1 | `constructor: NamedItem`; `field: u32` |
| `field` | `Field` | a record's field, by its name | `name: NamedItem` |

## `TypeOrValue`

Whether the type or the value was asked about.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `type` | `Type` | the type | none |
| `value` | `Value` | the value | none |

## `ValueKind`

The head form of a value.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `component` | `Component` | a component of one | none |
| `con` | `Con` | a point constructor | none |
| `other` | `Other` | anything else | none |
| `path-con` | `PathCon` | a path constructor | none |
| `variable` | `Variable` | a live variable of the match | none |

## `Valued`

A value with its type.

| Field | Type | What it is |
|---|---|---|
| `value` | `ShownTerm` | the value |
| `ty` | `ShownTerm` | its type |

## `WrittenAs`

How a pattern writes a field of a constructor.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `named` | `Named` | in braces, by its name: it is an implicit field | `name: NamedItem` |
| `nth` | `Nth` | without braces: which, from 1, among the explicit fields and then the dimensions | `nth: u32` |
