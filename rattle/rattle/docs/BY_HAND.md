# A proof by hand

Code that follows a raw pointer is proved by hand in separation logic, as is [some safe code](../compiler/proving/derivation/README.md#when-you-prove-by-hand). A script steps through the function's MIR, the compiler's intermediate code, and tracks the memory that it owns. This page assumes [the guide](GUIDE.md) and some AnTT.

[This program](../tests/programs/operations/src/main.rt) writes a byte through one pointer, and reads it through another. Each function that it calls is [one operation of MIR](../library/core/src/operations.rt).

```rattle
fn main() -> u8
    ensures { result ≡ 7 }
{
    let mut byte: u8 = 0;
    let start = &raw mut byte;
    unsafe {
        let address = addr(start);
        store(with_addr(start, address), 7);
        load(start)
    }
}
```

## Assertions and formulas

An assertion says what you own, and `P ∗ Q` owns both, separately. The entailment `P ⊢ Q` trades `P` for `Q`, and may forget part of it. `itself` proves `P ⊢ P`, `a ⨾ b` chains two entailments, and `mono a b` applies one to each side of a `∗`.

| Assertion | What it owns |
|---|---|
| `room c p` | A place at `p` for the MIR type `c`, which needn't hold a value |
| `points c q p v` | The share `q` of such a place, which holds `v`. Any share can read, and only `whole` can write. |
| `raw_bytes p n` | `n` bytes at `p` |
| `own T m v` | All that the value `v` of the source type `T` owns. Clauses see its model `m`, decoded. |
| `place T m p` | A place at `p` that holds such a value, and all that the value owns |
| `shared T κ m p` | What a `&'κ T` to `p` has. It can be copied. |
| `alive τ` | A token, which keeps the lifetime `τ.lifetime` from ending |
| `observed λ π. P` | A fact about the last values `π` of `&mut`s. A plain clause is one. |

A [formula](../logic/ownership/src/Formula.antt) is an assertion as data, so that a contract or an invariant can store it. A starred clause is one, as in `requires* { specs.bytes_at target (specs.size_of T-name) }`. `mean` turns a formula into an assertion, and its `⋆` into `∗`. [`core` has those for raw memory](../library/core/specs/Unsafe/Memory.antt).

## The goal

`goals.f` says that `f`'s MIR, `src.f`, meets its contract in any program that has what it uses. If `proofs/Lib.antt` exports a proof of that as `f-by_hand`, it replaces the compiler's, unless `f` has a `prove!`. Here is [the program's](../tests/programs/operations/proofs/Lib.antt), without its imports. Its file's header is `mod proofs {𝓁} ⦃this_target : ThisTarget⦄ where`, which binds the level since some of those imports take it.

```antt
mod _ ⦃R : Resources⦄ ⦃S : Setting⦄ where
  pub main-by_hand : goals.main
  main-by_hand G B x uses _ _ =
      implementing src.main [] (goal_contract main-contract none B x)
        (known_by G B.callees goals.main-uses uses) refl refl
        λ _ _ _ _ _. do
          _ ← reserving "byte" "storage" refl
          is_place ← learn [ "byte" ] (room_place _ _)
          storing "byte" refl itself
          addressing refl is_place
          past_copies refl
          assigning refl
          past_copies refl
          assigning refl
          storing "byte" refl (points_room _ _ _)
          past_copies refl
          loading _ _ "byte" refl itself
          releasing "byte" "storage" refl (mono (points_room _ _ _) itself)
          returning refl
          leaving [] refl (Written.plain_result G (Ty.int u8) _ (Value.int u8 (pos 7)) λ _. refl)
```

- `G` is what every proof is given, `B` is what the caller wants, such as whether the call has to end, and `x` has the generic arguments.
- `uses` says that the program has each type, callee and fact in `goals.f-uses`.
- The next, `met` below, says that the function's bounds are met and its thread locals are alive. The last gives any permission to be unconfined.

`implementing` enters the body, and its `[]` lists the generic arguments' MIR types. The `λ` binds what the caller picks, such as the arguments, then a token for the call's lifetime, the thread, and a fact about each of those two.

Most calls, and effects such as mapping pages, need to know what the caller allows. Two other entries bind that first. `implementing_listed` is for a function that [`specs/Allows.antt` limits](../compiler/proving/statements/README.md#a-modules-limit), such as [a global allocator's](../library/bump/proofs/Methods.antt). `implementing_plain` is for one whose contract limits only its panics.

## The script

A script holds assertions by name. It starts with `"pre"`, the precondition. It also has `"alive"` and `"thread"`, which calls borrow and `leaving` gives back.

Each step proves the next [statement](../logic/semantics/language/src/Syntax.antt). Its `refl` has AnTT compute the operands from what is known of the locals. As you write, `bazel run //PACKAGE:NAME.dev -- --only PREFIX` rechecks just the functions so named, and those that they use.

| Source | MIR | Step |
|---|---|---|
| `let mut byte` | `with_storage`, since its address is taken | `reserving` gives `"byte"`, a `room`, and `"storage"`, the right to free it. |
| `= 0` | `store` | `storing` turns that `room` into `points`. |
| `&raw mut byte` | `address_of` | `addressing` needs to know that the place is aligned, and so on. `learn` got that from the `room`. |
| `addr`, `with_addr` | `assign` | `assigning` computes each. The second gives `start` again. |
| `store` | `store` | `storing` needs a `room`, so `points_room` forgets the 0. |
| `load` | `load` | `loading` reads the 7 from `"byte"`. |
| The end of `byte`'s scope | The end of `with_storage` | `releasing` gives up `"byte"` and `"storage"`. |
| The result | `return` | `returning` finds the value. Then `leaving` proves the postcondition from the names that it lists, and here `λ _. refl` shows that 7 is 7. |

MIR copies values to temporaries, and `past_copies` runs up to 16 copies that come next. Constants count, such as the `unit` that a call of `store` gives. Sequences, blocks and exits need no step. These are the other common ones:

| For | Step |
|---|---|
| An operator that may be undefined | `computing`, with a proof that it isn't, such as `usize_result`, `usize_difference` or `in_range_if` |
| `&mut *p`, where you don't own the place | `addressing_part`, with a proof that `p` isn't null |
| `cond` | `branching`, or `deciding` if you know the condition. `branching` takes the true path's script, and the rest of the block is the false path's. |
| `switch` | `taking_each_arm`, or `switching` if you know the number |
| Proving what follows a branch once | `joining` with an `Invariant`, and `arriving` on each path |
| `loop` | `looping` with an `Invariant`, and `repeating` at the end of a turn |
| `call` | `calling_at`, below, or `invoking`, which needs no `CanCall` |
| An allocator's operations | `performing` and then `receiving` to map pages, `on_word` for `operations::atomic_*`, `finding_static`, `finding_thread_local` and `copying_bytes` |
| Changing what you hold | `have [ ins ] [ outs ]` with an entailment, `update` with a ghost step, or `obtain` to open an `exists` |

An `Invariant` names the locals that change by their numbers in the MIR. [This one](../tests/programs/by_hand/scan) is for a scan by `*start.add(index)`, where `index` is local 4. Its `size` has to shrink even in partial code, unless you use [`looping_freely`](../tests/programs/queue/tasks/proofs/Work.antt).

```antt
let scanned : Invariant = record {
  Ghost = (index : ℕ) × index ≤ count × NoZeroBefore bytes index;
  locals = λ z. [ (4, a_usize z.0) ];
  holds = λ _. shared_places byte.name κ start models;
  size = λ z. count - z.0;
}
z ← looping scanned (0, omega, λ _ below. absurd omega) [ "slice" ] "slice" refl itself
```

A branch's fact is about MIR's values, and `grind` reads it, as in `let below : index < count = grind`.

## Reading a goal

End an unfinished script with `?`, and the error prints the goal there, as one long line. Skip its list of `uses`, and find `post = ..`. After that come the named assertions, which at first show as `after_call τ t "pre" ..`, and then each local's number, type and value. The MIR that is left starts at `about (to_run`, so a `?` as the first step lists the whole body. Its `uses` have the names of its callees' contracts. After an `update`, that list and `post` may show twice before the names, and in a loop the list shows again after the MIR.

## Arguments and clauses

[`there_and_back(target, value)`](../library/core/tests/unaligned/pointers/src/lib.rt) writes `value` to the bytes that its `requires*` owns, and reads it back. [Its proof](../library/core/tests/unaligned/pointers/proofs/Lib.antt) starts like this, with `g` for the generic arguments and `a` for what the caller picks. Its calls need the two `let instance` lines.

```antt
there_and_back-by_hand G B g uses met _ =
    implementing_plain src.there_and_back [ concrete_of g.T.name ] contracts.there_and_back-contract none B g
      (known_by G B.callees goals.there_and_back-uses uses) refl refl
      λ no_limit (a, _) τ t lasts suits. do
        let instance unlimited = no_limit
        let instance calm = entered B t suits
        let has = use_among G B.callees goals.there_and_back-uses uses
        let T = g.T.name
        let c = concrete_of T
        let p = nth_pointer a.values 0
        let m = left_of (right_of a.models)
        let v = first_value (other_values a.values)
        have [ "pre" ] [ "arguments", "_", "bytes" ] itself
        have [ "arguments" ] [ "_", "value", "_" ] itself
        naming_pointer 0 refl λ is_raw. is_raw
```

`"pre"` is `arguments ∗ clause ∗ star₁ ∗ star₂ ..`, and `have` splits it. The last name takes all that is left.

- `arguments` is one group, with an `own` for each argument and then `emp`, which owns nothing.
- `clause` has the `requires` and what the caller allows, so it is always there. Name it `"requires"`, and after `asked ← learn [ "requires" ] (asked_possible _)`, the `requires` is `asked.1.0`.
- Each `requires*` is a star. A function whose only starred clauses are `ensures*` has `emp` here, and one with none has just two parts.

A ghost parameter `model` is `(ghost_of a).model`. The arguments are the first locals, but a step can't compute with one until it knows the value's form:

- `naming_pointer` makes local 0 the pointer `p` above. `naming_latest_pointer` does that for a call's result.
- `_ ← naming_size _ _ G 1 "count" refl` makes local 1 the `usize` `nth_number a.models 1`. It takes that argument's `own` off the front of `"count"`, which is the rest of the group.
- Other integers have no such step. [This proof](../library/core/proofs/Unsafe/Memory/RawBytes.antt) reads a `u8` with `scalar_out`, `typing` and `rewriting`. Its lemma `as_byte` is private, but `value_of_content (is_unsigned u8 refl)` serves.

For a scalar result, give `leaving` a `plain_result` if no clause is starred, and a `starred_result` if any is, even only a `requires*`. The latter takes the proof of a plain `ensures` wrapped in `record { lower = .. }`. For another result, start with `choosing` its model, as `there_and_back` does, and end with `with_clause` if the function has an `ensures`, or else `with_plain`. `pair_in` makes a pair.

## Calling a function

A call sees only its callee's contract. State what the call takes and gives as a `CanCall`, and prove that `by_contract`. The same proof goes on to `ptr::write_unaligned(target, value)`:

```antt
let write = core.ptr-unaligned-write_unaligned-contract
let writing :
    CanCall B τ t (callee_at write S.declarations (record { T = g.T }))
      [ (raw_pointer_type, ptr p), (c, v) ]
      (own T m v ∗ raw_bytes p (size_of T))
      (λ _. mean (stored_at T p m))
      unit_type =
  by_contract (with_bound B write (record { T = g.T }))
    (bounded_callee G B write (record { T = g.T }) (has (calls_function write) refl) (tt, met))
    (passing_in [] [ pointer_model p, m ] [ ptr p, v ]) refl
    (lasts, passed_on B t _ suits, may_call_at B B.witnesses.during B.witnesses.level 1)
    (mono (add_emp ⨾ mono (scalar_owned G _ (ptr p)) alone)
      (with_plain (λ _. asking_only B.wanted tt) ⨾ comm _ _))
    λ w _. starred_part _ _ (λ _. mean (stored_at T p m)) w
past_copies refl
_ ← calling_at directly writing [ "value", "bytes" ] "stored" refl itself
```

In order, `by_contract` takes:

1. The contract, at the call's generic arguments.
2. That the program has the callee, and its bounds are met. `has` finds an entry of `uses`. For a callee with no bound, `(tt, met)` is usually `(tt, tt)`. But a callee may have bounds that its source doesn't write: `add::<u8>` needs `(tt, (for_ever, tt))`. The probe `{! met !}` shows the shape of your own.
3. The arguments' models and values, and `refl`. `Written.with_ghost` also passes ghost arguments.
4. That the call suits this lifetime and thread, does only what its caller may, and ends if it has to.
5. That what you give up entails its precondition. For a total callee that can't panic, `asking_only` proves the `clause`. After `implementing_listed`, use `asking_listed`, or `asking_fallibly` in an allocator.
6. That its postcondition entails what you get. `plain_part` reads a plain one. `starred_part` reads a starred one that ignores the result or takes it as a pointer, and `starred_size` a fact about a `usize`.

`f-contract` is in `Rattle.CRATE.contracts` if `f` is a trait's method, `main` or `pub`, even in a private module, and otherwise in `Rattle.CRATE.crate.contracts`. Facts about the host, such as that atomics are aligned, are in `uses` under [fixed numbers](../logic/descriptions/src/Linking/HostFacts.antt). `fact_among` finds one, as [here](../library/core/tests/marked/proofs/Lib.antt).

`invoking` takes the same parts with no `CanCall`, and leaves the postcondition under a name. There are two sets of steps for those parts. Keep to one for each call.

In a function with no mark, `uses` may list a callee under `calls_partially`. Then `the_callee`, `the_row` and `drops_atomic` fail with "expected `none ≡ some ..`". Use `the_partial`, or `called_partially` as [this proof](../tests/programs/queue/tasks/proofs/Shim.antt) does. There is no such step yet for rows or for `ScalarDrops`, so mark the function `#[total]` if you can.

| The callee's bounds | Callee | One with `spec rows` | Contract | Lifetime | May call |
|---|---|---|---|---|---|
| None, or met for ever, as by `u8` | `the_callee` | `the_row` | `callee_contract` | `⊑_static` | `calls_down` |
| Met by the caller's own, in `met` | `bounded_callee` | `bounded_row` | `with_bound` | From `lasts` | `calls_bounded` |

- A type argument such as `u8` is `unsigned_source u8`, and `for_ever` meets the bound that it lasts. For a `T` behind a `&'a`, that is `live_throughout G B g.T-lives T met.0 met.1.0`.
- A row names its own lifetime.
- `finding G B met` passes on that the heap is alive, to a call that allocates or frees.
- Use `only_starred` for a callee with a `requires*`, and `without_starred` for one with only an `ensures*`.
- `starred_fact` reads an `ensures*` that is a fact about the result, and `rewriting_latest` puts that in the local.

## Borrows

The signature's first lifetime is `κ = a.ghost.0 0`, and `⊑_trans lasts (meet_left κ _)` shows that the call is within it. That is `in_use` below. Opening a borrow takes `"alive"`, and closing it gives that back. These steps need `let instance builtins = G.runtime.builtins`, and those on slices also need `slices_used`.

### Reading through a `&`

```rattle
pub unsafe fn byte_at(bytes: &[u8], index: usize) -> u8
    requires { index < length bytes.now }
    ensures { get_elem? bytes.now index ≡ Some result }
{
    unsafe { *bytes.as_ptr().add(index) }
}
```

[Its proof](../tests/programs/by_hand/slice/proofs/Lib.antt) opens the slice's `own`, and then calls `as_ptr`, which has rows.

```antt
facts ← obtain "slice" (ref_slice_out _ κ byte.name (left_of a.models) slice)
let as_ptr = core.slice-impl-RefSlice-a-T-as_ptr-contract
let rows = core.slice-impl-RefSlice-a-T-as_ptr-rows
_ ←
    invoking τ t
      (the_row G B as_ptr rows (record { lifetime-a = []; T = byte })
        (has (calls_rows lower_rank as_ptr rows) refl) (tt, (for_ever, (for_ever, tt)))
        (row_for_index tt))
      slice [] "field" refl ⊑_static (passed_on B t _ suits) (calls_down B 1) itself
is_start ← obtain "field" itself
```

`*const T::add` ensures `elements_away`, which `away_is_element` turns into the `element` that `*mut T::add` ensures. The load then takes a share of one byte, for as long as it holds the token. `one_shared` uses the elements up, so a loop first copies them with `shared_places_twice`. For a `&u8`, `ref_out` gives the `shared`.

```antt
have [ "slice" ] [ "byte" ] (one_shared byte.name κ start models index inside)
update [ "byte", "alive" ] [ "byte", "alive" ]
    (look_scalar _ τ (model_at models index) slot in_use)
found ← obtain "byte" itself
update [ "byte", "alive" ] [ "byte" ] (read_open emp τ _ slot found.0 in_use)
share ← obtain "byte" itself
have [ "byte" ] [ "opened", "byte" ] itself
loading share found.0 "byte" refl itself
update [ "opened", "byte" ] [ "alive" ] (read_close emp κ τ _)
```

### Writing through a `&mut`

A `&mut`'s model is `mut γ now`, where `γ` is a number that names it. A clause's `.old` is `now`, and its `.new` is `π γ`.

```rattle
pub fn clear(target: &mut u8)
    ensures { target.new ≡ 0 }
{
    unsafe { *(target as *mut u8) = 0 }
}
```

[The proof](../tests/programs/by_hand/borrows/proofs/Lib.antt) opens the borrow to a `place`, writes, and closes it at the new model. Giving the reference up then fixes its last value, and `to_clause` turns that fact into the `ensures`.

```antt
is_mut ← learn [ "target" ] (mut_shape κ byte m v)
have [ "target" ] [ "target" ] (along (λ n. own (Mut κ byte) n v) is_mut)
update [ "target", "alive" ] [ "opened", "place" ]
    (mut_open emp τ byte γ (mut_now m) v (⊑_trans lasts (meet_left κ _)))
old ← obtain "place" itself
have [ "place" ] [ "place", "_" ] itself
naming_pointer 0 refl as_raw
is_place ← learn [ "place" ] (points_place _ _ _ old)
addressing refl is_place
storing "place" refl (points_room _ _ _)
have [ "place" ] [ "place" ]
    (alone ⨾ mono itself (scalar_owned G _ zero) ⨾ place_in _ _ zero byte)
update [ "opened", "place" ] [ "target", "alive" ]
    (mut_close emp κ τ byte γ (scalar_model zero) v)
returning refl
leaving [ "target" ] refl (
    mut_drop κ byte γ _ v
    ⨾ tracks_ends γ _
    ⨾ add_emp
    ⨾ choosing _ nil
        (mono (scalar_owned G _ Value.unit) (to_clause λ π ends. ap number_of ends)))
```

### Returning a loan

```rattle
pub unsafe fn element_mut<'a, T>(all: &'a mut [T], index: usize) -> &'a mut T
    requires { index < length all.old }
    ensures lends { get_elem? all.old index ≡ Some result.old }
    ensures writes_back { all.new ≡ set all.old index result.new }
{
    unsafe { &mut *all.as_mut_ptr().add(index) }
}
```

All of the lending is a ghost step, before any statement. It trades the slice's borrow for the element's, under a new name `ε`, and for `"ends"`, which says how `π γ` follows from `π ε`. The code then only has to reach the same address.

```antt
update [ "slice", "alive" ] [ "array" ] (open_slice _ τ T m slice in_use)
is ← obtain "array" itself
update [ "array" ] [ "all" ]
    (mut_element emp τ T count (mut_name m) (mut_now m) (ptr start) in_use index inside)
ε ← obtain "all" itself
have [ "all" ] [ "element", "ends", "alive" ] itself
```

A method call on a `&mut [T]` first takes it apart and builds it again, so the same file rewrites local 0 by `slice_parts`. `read_last` reads a slice's `.new`. `mut_split` cuts one in two, `mut_onto` lends any part of an opened place, and `observed_both` joins two such facts, as [here](../tests/programs/by_hand/lifetime/proofs/Lending.antt).

## One block

This is often the shorter road. Label the unsafe code, and the compiler proves the rest, with its loops and branches. Start the block where the pointer is made, since nothing else ties it to the slice.

```rattle
'read: {
    byte = unsafe { *bytes.as_ptr().add(index) };
}
```

`Invariants.antt` gives the block a contract, over the variables before and after it.

```antt
abbrev pub first_zero-read {𝓁} : first_zero-read-given {𝓁, _}
first_zero-read = record {
  requires = λ old. old.index < length old.bytes.now;
  ensures = λ old new. get_elem? old.bytes.now old.index ≡ some new.byte;
}
```

[Its proof](../tests/programs/by_hand/block/proofs/Lib.antt) has the steps of `byte_at`'s, between another start and another end. Each variable is an assertion under its own name.

```antt
pub first_zero-read : (e : Entry needs.first_zero-subject) → needs.first_zero-read-goal e
first_zero-read e h _ _ = do
  let old = needs.first_zero-read-before e h
  -- ..
  arriving (needs.first_zero-read-after e h (record { byte = (scalar_model found.0, found.0) }))
      [ "requires", "bytes", "index", "byte" ] refl
      (mono (observed_mono λ _ _. (refl, record { lower = at }))
        (mono itself (mono itself alone)))
      itself tt
```

- `G`, `B`, `uses`, `t` and `suits` are `e.basics`, `e.budget`, `e.uses_hold`, `e.thread` and `e.offers`. The token is `h.token`, `κ` is `h.lifetimes 0`, and `in_use` is `h.lasts 0`.
- A variable `x` has `old.x.model` and `old.x.value`. One that the block doesn't write goes back as it came. So copy a `&[T]` with `ref_slice_twice`, and in place of `naming_size`, rewrite by `size_by_model` and back.
- There is no `no_limit`, and so no `asking_only`. For a callee that does nothing, use `doing_nothing`.

## A type that owns raw memory

An `impl Owns` says what a type's values own, where its fields' types don't. Each function that reaches a field is then proved by hand.

```rattle
pub struct Held(NonNull<u64>);

unsafe impl Owns for Held {
    ghost Value = { ℕ };
    ghost decode = { λ _ model. specs.number_of model };
    ghost definition = { specs.definition Self-mir };
}
```

`Value` is the type that clauses see. `decode` reads one off a `Model`, which is a tree of numbers that your proofs pick. Its first argument is `π`, which a generic type passes to `T-decode`. `definition` has three formulas.

```antt
abbrev pub holding : Concrete → Pointer → Value
holding self p = aggregate self 0 (to_values [ ptr p ])

abbrev pub definition {𝓁} : ⦃D : Declarations⦄ (self : Concrete) → Definition {𝓁}
definition self = record {
  owned = λ model value.
      fsome ((p : Pointer) × (holding self p ≡ value))
        λ z. value_at word z.0 model ⋆ allocation word z.0 1;
  lent = λ _ _ _. ffalse;
  pinned = none;
}
```

| Field | What it says |
|---|---|
| `owned model value` | What the owner of that MIR value holds. Here the value is a struct of one pointer, and `fsome` is "for some". |
| `lent κ model p` | What a `&'κ` to one at `p` holds. It has to fix all that a clause sees. `ffalse` serves if nothing reads through a `&`. Otherwise `look_at` opens it, given a sharing law such as [`Vec`'s](../tests/programs/vec/vec/proofs/Laws.antt). |
| `pinned` | What a pinned place may hold instead, or `none`. Any type can be pinned just as it is owned. |

[A proof](../tests/programs/by_hand/held/proofs/Lib.antt) takes the definition from `uses`, and `owned_out` opens a value.

```antt
let held = concrete_of types.Held-name
let means =
    without_parameters types.Held-head definition (has contracts.Held-ownership refl)
let model = left_of a.models
z ← obtain "pre" (first _ ⨾ first _ ⨾ owned_out means held model (first_value a.values))
let p = z.0
rewriting 0 refl (sym z.1)
have [ "pre" ] [ "place", "block" ] itself
```

`owned_in` makes one. It takes the formula as `defining`, which most assertions already are, and a lemma like `allocation_defining` gives the others.

```antt
leaving [ "place", "value", "block" ] refl (
    choosing _ model (
      assoc' _ _ _
      ⨾ mono (place_in model p _ word) (allocation_defining word p 1)
      ⨾ choosing _ (p, refl) itself
      ⨾ owned_in means held model (holding held p)
      ⨾ with_clause λ _. refl))
```

Such a type may owe more proofs. If it is `Send` or `Sync`, that is [`Held-threads-by_hand`](../library/core/README.md#reading-a-contract), unless the compiler finds it. A `drop` gets its value from `unpinned`, and a derived one is proved by hand too, if a field needs dropping. These members are optional:

| Member | What it says |
|---|---|
| `ghost agrees = { true };` | `decode` applies `T-decode` only to parts of its model, so a type may recur through this one. The goal is `NAME-agrees`. |
| `ghost is_elastic = { true };` | A loan inside it can escape on just one branch. |
| `ghost facts = { λ it. .. };` | [What holds of every value](../compiler/proving/statements/README.md#a-types-facts) |
| `ghost keeps_invariants = { true };` | `definition` names [a type whose name keeps its invariant](../compiler/proving/statements/README.md#invariants). |
| `ghost reads_ends = { true };` | `decode` [reads `π` itself](../compiler/proving/statements/README.md#hidden-parts). |
| `ghost allows: { .. };` | With a type and no value, it is a ghost parameter of the type, as [`File`'s](../library/std/src/fs/file.rt) is. |

### An atomic

A clause sees nothing inside an `AtomicU32`. To keep an invariant on one, wrap it in such a type. [This one](../tests/programs/by_hand/atomic) only ever holds even numbers, and its `next` is `self.0.fetch_add(2, Ordering::Relaxed)`.

```antt
abbrev pub always_even : AtomicInvariant {𝓁}
always_even = record { each = is_even; latest = none }

abbrev pub definition : ⦃D : Declarations⦄ (self : Concrete) → Definition
definition self = definition_under self λ _. always_even
```

`look_under` opens a `&` to it. Then you prove that the operation keeps the invariant, whichever value it finds, which is `adds_two` here, and pass that to the method's row. An ordering is its variant's number, from 0 for `Relaxed` to 4 for `SeqCst`.

```antt
let access : Access = record {
  action = adds 2;
  lifetime = κ;
  address = p;
  order = 0;
  is_order = omega;
}
keeping_each "law" is_even (adds 2) ftrue is_even adds_two
have [] [ "nothing" ] itself
_ ←
    invoking τ t
      (the_row G B f rows (record {}) (has (calls_rows lower_rank f rows) refl) (tt, tt)
        (one_step_row (is_unsigned u32 refl) access _ _ ftrue is_even refl
          (any_operation is_even)))
      tt [ "word", "law", "nothing" ] "found" refl is_within (passed_on B t _ suits)
      (calls_down B 1) itself
found ← obtain "found" itself
```

`each` holds of every value that was written. `latest` is for what only the last one owns, and its steps are `keeping_only_latest`, `keeping_either`, `updating` and `exchanging`.

## Where the lemmas are

| For | See |
|---|---|
| Each statement's step | [`RattleSep.Statements`](../logic/sep/src/Statements) |
| Scripts and entailments | [`SepScript`](../logic/specs/src/Proofs/SepScript.antt) and [`SepAssertion`](../logic/specs/src/Proofs/SepAssertion.antt), in `RattleSpecs.Proofs` |
| `implementing` and `leaving` | [`RattleContracts.Steps`](../logic/contracts/src/Steps.antt) |
| `learn`, `obtain`, `choosing`, `give` and `for_each` | [`RattleSep.Obtaining`](../logic/sep/src/Obtaining.antt), and [`SepObtaining`](../logic/specs/src/Proofs/SepObtaining.antt) and [`SepQuantifiers`](../logic/specs/src/Proofs/SepQuantifiers.antt) in `RattleSpecs.Proofs` |
| Splitting a place into bytes, fields or elements | [`RattleSep.Places`](../logic/sep/src/Places) |
| What a scalar, a struct, a `&` or a `&mut` owns | [`RattleTypes.Builtin`](../logic/types/src/Builtin) |
| Opening and splitting a slice's borrow | [`RattleTypes.Slice.References`](../logic/types/src/Slice/References.antt) |
| Atomics | [`RattleContracts.AtomicSteps`](../logic/contracts/src/AtomicSteps.antt) for `on_word`, and [`Rattle.core.specs.Lemmas.Threads`](../library/core/specs/Lemmas/Threads) for types like `AtomicU32`, as in [this crate](../library/core/tests/threads/claim) |
| Dropping an `Atomic` or an `UnsafeCell` of a scalar | [`Rattle.alloc.specs.Lemmas.ScalarDrops`](../library/alloc/specs/Lemmas/ScalarDrops.antt) |
| Arguments, calls and results | [`Rattle.core.specs.Lemmas.Steps`](../library/core/specs/Lemmas/Steps) and [`Written`](../library/core/specs/Lemmas/Written). Where both have a lemma, such as `plain_result` or `asking_only`, `Written`'s takes the proof of a written clause, and the other takes `tt` if there is none. |
| Raw memory, slices and allocators | [`Rattle.core.specs.Lemmas.Unsafe`](../library/core/specs/Lemmas/Unsafe) |

Read [the proofs of a `Vec`](../tests/programs/vec/vec/proofs) next, for borrows, branches and loops, and [`bump`](../library/bump) for a static and an `impl Owns`. [This crate](../compiler/proving/proof-terms/tests/examples/resources/hands) proves single blocks by hand, and leaves the rest to the compiler.

## What has no tool yet

- **No one module exports the steps.** Start from an example's `use` lines.
- **No step lends two parts and keeps a rest.** Split first, and lend from each half.
- **A bound is reached by its position,** as in `met.1.0`, so adding one may move the others.
- **Some of the lemmas that the library's allocators use are private,** so your own allocator has to copy them.
