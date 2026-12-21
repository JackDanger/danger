# The wire between an elaborator and the kernel

A caller of `antt-judge` sends one frame for what is to be admitted or judged, and gets one answer.

## The calls

```rust
impl Kernel {            // Send + Sync; one for a session; it holds Prim.Fiber, Prim.IsContr and Prim.Equiv
    pub fn open() -> Kernel;
    pub fn connect(&self) -> Door;      // Send; may outlive the borrow
}
impl Door {
    /// Runs on the caller's thread, and does not go below the address `floor` of its stack (0: no limit).
    /// `false`: the bytes are no frame, or `answer` holds the words `the kernel broke` or `the kernel has no room left`; the door is not used again. It never unwinds.
    pub fn exchange(&mut self, frame: &[u8], floor: usize, answer: &mut Vec<u8>) -> bool;
}
```
Doors exchange at the same time. What an answer has said yes to is seen by every frame that is sent after it. No door is in use while a `bind` is sent.

## Bytes

Numbers are unsigned LEB128. `text` is a length and UTF-8. `[x]` is a count, then that many x.

```
frame = steps bytes part…         the limits of each task in it: steps (2^64 − 1: none), and bytes of values
part  = 0 id text                 definition id is the built-in one of that name
      | 1 id def | 2 id data | 3 id record          check it and add it
      | 17 id def | 18 id data | 19 id record       add it on trust (scope and shape alone; it may be read when first needed)
      | 4 id nodes t              check t against the type of id, which has no body yet, and give it
      | 20 id nodes t             the same on trust
      | 8 id                      no body comes: from now on it is an axiom
      | 9 id nodes t              check t against the type of id, which was checked as a definition of kind 5, and is not among the reads; t names only what was added before id. Nothing stays
      | 5 nodes [id] [text] kind t t (t)            judge; the definitions to unfold first (a hint); level names
                                  kind 0: ty tm;  1: a b, as types;  2: a b ty.  Each side is typed first. Nothing stays
                                  kind 3: ty tm, with the reads of a definition of kind 5 and of part 9, and the cost of the dearer; no definitions to unfold first
      | 6 text id                 literals of the extension (nat, char, string) inhabit the one sort of data id
      | 7 text k id               its operation number k (antt-native's OPS) answers for definition id
def   = nodes [text] rank kind t (t)                level names; rank: a number up to 2^128, the higher unfolds first
        kind 0: type body;  1: type, an axiom;  2: type, sealed;  3: bound, a symbol;  4: type, with no body yet;
        5: the same, of what is to hold the body of a seal
data  = nodes [text] level tele [tele] [con]        level names, universe, parameters, each sort's indices, constructors
con   = [field] sort [t] [text] [t]                 fields, target sort and indices, dimensions, boundary as face, term, face, term…
field = 0 text t | 1 text tele sort [t]
record = nodes [text] level tele tele               level names, universe, parameters, fields
tele  = [text t]
nodes = [node]                    t: a node's number among them
level = n [parameter offset]
```
**Ids** are the elaborator's: one count each for definitions (symbols too), data declarations and records, below 2^31, not in order, with gaps. An id is used for one item; after a limit the same part may come again. To name an id that does not stand is no frame, but that a boundary names its own declaration. Items have no names, and nothing is removed.
**A node** is a tag byte, then its operands. A child `c` is the distance back to an earlier node, at least 1. Variables of every class share one numbering by de Bruijn index, and ↑ marks a child under one more variable. `../export-format.md`, section 2, says what each child is, in the same order, under other tags.

| tags | operands |
|---|---|
| 0 Var; 4 Type | index; `L` |
| 1 Def, 15 RecordTy; 49 CofSym | `id [L]`; `id` |
| 11 DataTy, 13 Elim; 14 PathCon | `id sort [L]`; `id con [L]` |
| 12 Con | `id con [c]`: the fields, no parameters |
| 2 Let; 5 Pi | `S c c c↑`; `S c c↑` |
| 6 Lam, 27 Bind, 28 ILam, 29 CLam, 31 Ext, 33 ExtLam; 30 LamP | `S c↑`; `c c↑` |
| 3 The, 7 App, 20 CofEq, 21 CofAnd, 22 CofOr, 32 ExtBody | `c c` |
| 25 PrfType, 36 InS, 37 OutS; 35 SubTy; 39 Coe, 40 FCoe, 43 V | `c`; `c c c`; `c c c c` |
| 8 RecTy, 9 Rec; 10 Proj | `[S c]`, where field k of a RecTy stands under the k earlier ones; `c S` |
| 34 ExtApp, 38 Sys, 41 TCoe, 42 HCom, 44 VIn, 45 VProj, 46 Box, 47 Cap, 50 Spec | `[c]` |
| 16 𝕀, 17 0, 18 1, 19 𝔽, 23 ⊤, 24 ⊥, 26 * | none |
| 48 Lit | `text length payload` |
| 53 Stated | `id k`: the declared type of definition id past its first k binders, which must be closed; allowed wherever a pretype is |

**What is bound** over the terms of a declaration: over a parameter, the earlier parameters; over an index or a record's field, all parameters and the earlier indices or fields; over an external field's type and the target's indices, the parameters and the earlier EXTERNAL fields; over a recursive field's domains and indices, those and its earlier domains; over a boundary, the parameters, all fields, then the dimensions.

**S and L** are places in two lists, of names and of levels, that the door keeps from frame to frame. The next free place is followed by the new entry, `text` or `level`. After any answer the door has been told all that the frame tells. Labels of fields are equal by their text, across doors.

**A part that stands alone** has lists of names and levels of its own, which count from 0; a judgment so written goes through a door of its own. An elaborator also uses these bytes within itself, for terms that are still open, and sends none of those to the kernel: tag 51 (`id prefix skip [c]`) is a blank applied to `prefix` variables, from index `skip` on, and to the children; tag 52 is a proof that is not written; a level's parameter from 65,536 on is an open level.

**No body yet** (kinds 4 and 5): it looks as any definition does. A task that would unfold it, or open a seal to it, stops at the limit `body`, with that id among its reads. A gift is refused if the body leads back to id through types and bodies; two gifts at once must not close a circle. What was kept because there was no body is not used after the gift. What is added on trust is well typed over what stands: part 8 is not sent for a definition on whose body such an item leans.

A frame is parts on trust, built-ins and bindings, or ONE part that is checked or judged. The parts are taken in order; the first that is not a yes ends it.

```
answer = 0 cost read…             yes
       | 1 cost read…             a judgment of kind 1 or 2: they differ
       | 2 text cost read…        no, and its kind (docs/kernel/interface.md)
       | 3 limit held most steps cost read…         0 bytes, 1 stack, 2 steps, 3 toil, 4 body, 5 rows, 6 ids, 7 memory
cost   = toil+1 (0: none) steps peak-bytes peak-charged-bytes
read   = byte id                  table × 4 + kind; table 0 definition, 1 data, 2 record; kind 0 interface, 1 body, 2 native answer, 3 rank
```
**Reads** must hold all on which the answer rests: *interface* of each item whose type, declaration, seal or bound was looked at (more is sound: all that the terms read mention); *body* of each definition that was unfolded, or found to have none (of a symbol it may be sent in place of the interfaces of all that the symbol entails); *native answer* of each operation that answered, and of each data type of which a literal was met; *rank* of each definition or symbol whose rank was compared. They are a function of the part and of what it rests on.
**At a limit** `most` is the frame's figure for steps and bytes; of the other limits `antt-judge` sends 0. It sends rows where a task's heap (512 GiB), frames (8 GiB) or code (2 GiB) can grow no more, and ids once the session has 2²⁶ items or 8 GiB of terms.
**A no** is its kind alone. Where and why are the caller's to find (`../elaborator/s7-report-and-formatter.md`, §7.2).
**Toil** is not counted: limit 3 is not sent, and the cost says none.
**Steps**: the kernel counts in its own unit, and divides by one constant, so that a limit in steps takes about the time that it took in the old kernel, and what passed there passes. The count does not turn on threads or on earlier frames. It is the count of the run that answered: a task that meets its limit in an attempt is begun again another way, so it may pass under a limit below the steps that it reports under a higher one.
**Reading** a part adds nothing to the cost. It has the frame's steps, or 2^25 if that is more: once for a declaration, and in another part once for building the terms and once for each term. It counts what is derived from a data declaration, long lists that a node copies, and the walks of a term that stands under variables of several classes. The tables of those walks are held to the frame's bytes, or to 8 MiB if that is more.
