# fixtures/ — programs with pinned verdicts

Each kernel fixture is one file in the textual core format (`crates/antt-text`), with the
extension `.core.antt` that every core file carries (plain `.antt` is the surface language; the
extension alone decides which front end a file belongs to — the `-- expect:` header pins the
verdict and nothing else), under one of two trees (surface-language fixtures live under a third,
`surface/`, described last):

- `accept/<area>/<Name>.core.antt` — must check. Its first line is the header `-- expect: accept`.
  An optional second line `-- nf: <definition>` names a definition whose β-normal form
  (everything unfolded) must equal the sidecar `<Name>.core.nf` beside it, byte for byte apart
  from trailing whitespace.
- `reject/<area>/<Name>.core.antt` — must be rejected, for a stated reason: its first line is the
  header `-- expect: reject [Kind] <definition>`, where `Kind` is a variant of the kernel's
  `ErrorKind` (`TypeMismatch`, `MetaInKernel`, `LevelScope`, …) or one of the front end's own kinds,
  `Parse`, `UnboundName` (a definition mentioning itself or a later definition fails there,
  before the kernel is asked), `AmbiguousName` (a bare constructor name that constructors of
  several sorts bear: write `X.c`) and `NotStrictlyPositive` (a data declaration the signature
  language cannot express), and `<definition>` names the definition in which the
  rejection must arise (omit it only for a `Parse` error before any definition is read).
  Rejection with a different kind, or in a different definition, is a failure, not a pass —
  a must-reject program that fails for an unrelated reason has tested nothing.

The directory and the header must agree (the gate checks it), so a file read on its own says
what it expects. After the header come the two license lines (within a header of
more than three lines, after its first or second line), then comments saying *why* this program must be accepted or
rejected, citing the design (`docs/…`) — AnTT has no reference implementation to be byte-exact
against, so the expectation is argued. Names in fixtures follow AnTT's convention: types
UpperCamelCase, all else snake case; many texts use camel case or kebab-case.

`<area>` follows the design's topic files under `docs/kernel/` (core, cubical, universe,
signatures, eliminators, kan-data, indexed-families, hits, …). A reject fixture's honest twin — the nearby program
that must be accepted — lives under `accept/` in the same area with the same name plus `Twin`,
so the pair is reviewed together. Where one accept fixture is the twin of several, each reject fixture
names it on the last line of its comment instead:
``-- twin: accept/<area>/<Name>.core.antt; its `<definition>`; broken: <what>``.

The area `theory` is keyed by the rows of the written theory (`docs/kernel/theory.md` and the files beside
it), so that a reader goes from a row to its fixtures and back. `docs/kernel/theory-index.md` has the tables,
and `crates/antt/tests/theory_index.rs` holds the tables and the headers to each other.
- A name begins with the id of the chief row it holds: `G1HcomGoesUnderASharedConstructor`,
  `HU2CoeAtAComposite`, `J0CasesNeedEveryCase`. File names are ASCII: Δ2 is spelled `Delta2`, HE.1a `HE1a`,
  X1-face `X1Face`. (`B5Read…`, `B6Read…` and `B6…Reading` hold the clauses B5ᴰ and B6ᴰ. `E…` and `G…` without a
  number hold an equation that sections 19 and 20 say AnTT does NOT have.)
- Line 2 is `-- theory: <ids>`, parted by ", ": rows, rules inside a row (J0.7a, P6.β), section numbers.
- A reject fixture that has a twin names it on line 3, with the part that was broken:
  `-- twin: accept/<area>/<Name>.core.antt; broken: <what>`. The twin is named there and not by the suffix
  `Twin`, because one accept fixture is the twin of several. Where the twin is a fixture of an older area, the
  line also names the definition meant.
- Beside the declarations and helpers it needs, a file has ONE definition: `row` in an accept fixture, `claim`
  in a reject one. (Where the declaration itself is what is refused there is no `claim`.) Everything generic is
  bound in its own telescope, so a generator can read off the telescope what it may instantiate.
- What the definition's type states:
  - an equation of elements, as `Path T lhs rhs`, with one of the two sides (or a third term equal to both) as
    the body. (`E1AtTwoSorts` has a record of two paths.)
  - a row's EXTENT, as `Sub T [faces ↦ …]` with `in_s` of the constant as the body (`…LandsInItsExtent`).
    `HU2CoeAtAComposite` and its reject state their equation so too, `Sub T [⊤ ↦ lhs]` with the right side as the
    body, so that the display's letters can stand as `let`s.
  - an equation of FORMS or of levels, as `J → J'` with the identity as the body. Several at once are handed
    to a continuation (`C8…`, `J8EqualityOfForms…`). `L1…` states an equation of elements so, as `P u → P v`.
  - a typing, or the truth of a cofibration (an application to `*`).

The contract is AnTT's default:
only *expected*
behavior is committed, never the checker's current output; there is no known-failures list
and no per-run judgment; and a fixture joins the gate in the same change that makes the
kernel agree with it, so the gate is green at every commit and a fixture, once in, never
regresses.

The gate is `crates/antt/tests/fixture_gate.rs` (`cargo test -p antt --test fixture_gate`,
and part of `./devloop.sh`): it walks this directory in sorted order, loads every fixture into a
fresh session on the kernel's large stack, and reports every failure at the end. It refuses to
pass vacuously: an accept fixture that admits no definition fails, and so does an empty tree. To try one
file by hand: `cargo run -p antt -- check fixtures/reject/core/Russell.core.antt`.

In our own tests every core fixture is also held to its header by the reference checker, which is not published,
within 20 million of its steps for a declaration.

## Surface-language fixtures (`surface/`)

`surface/accept/<area>/<Name>.antt` and `surface/reject/<area>/<Name>.antt` are programs in
the surface language (`docs/surface-syntax.md`, elaborated per `docs/elaborator/`), checked
through the elaborator and the kernel's front door by the second test in the same gate
(`surface_fixture_gate`). Each is a module of the library `accept` or `reject`, so a `mod` line names it:
`accept/Lib.antt` lists the areas and `accept/<area>.antt` the area's fixtures (`report/Lib.antt` lists `report`'s
fixtures itself), and a new fixture is a file and a line there. Those files of `mod` lines are no fixtures and have no
`-- expect:` header. In a new fixture mark a definition `abbrev` unless the fixture is about what unfolds, so
that it tests what it names and not what is abstract, and `pub` only what another module names.
An older fixture may say that a match "goes by index equations" where the match now states none;
a unit test of `antt-elab` still checks each such fixture by the equations too, and holds a reject
fixture's line `-- by the equations: <text>`, the words of that refusal, as the gate holds `-- message:`.
Same header convention, read per declaration: `-- expect: accept`
means every declaration must be admitted; `-- expect: reject [Kind] <name>` names the one
declaration that must end rejected and the kind of its first error — an elaborator kind
(`ImplicitRequired`, `TypeMismatch`, `ConstructorOfWrongType`, `NotStrictlyPositive`,
`DependsOnUnadmitted`, …; `crates/antt-elab/src/elab/error.rs`), the pseudo-kind `Unsolved` for a
declaration withheld because a metavariable was left undetermined (no error; its `-- message:`
lines are matched against the reported obligations), `HasHoles` for one that has goals and no error, or, when the kernel rejected the
elaborated term, the kernel's own kind — while no other declaration may be rejected (one with
holes is allowed: that is how a dependent's rejection is provoked). Optional `-- message: <text>`
lines right after line 1 each pin one line the rendered errors of that declaration must contain
(for error texts the specification fixes, such as a missing case's clause skeleton). A fixture in which several declarations are
refused names the others on lines `-- also: [Kind] <name>`, one each: every one of them must end rejected with that kind, one that is
only skipped because it rests on a refused one too (`[DependsOnUnadmitted]`). So a file of pairs of spellings pins that both of a pair
get one verdict. A line `-- code: <code> <name>` pins the code of the first error of a declaration that line 1 or an `-- also:` line
names (`docs/elaborator/messages-as-data.md`): the compiler of matches has several codes under one kind (`match-no-step-solves-the-equation` and
`match-equation-solves-a-variable-by-what-stands-after-it` under `IndexEquationNotSolved`). Write the `-- message:` and `-- flags:` lines before these two kinds:
other tests that read a header stop at the first line that they do not know. In a head comment "matches §11.5" is rule 11.5
of the specification of the compiler of matches, `docs/elaborator/matches/` (one file a
section, `sNN.md`). A
`-- flags: --allow-holes` line among them states the verdict under that switch of
`antt check` (the only one there is; the gates, the report goldens and the steps oracle all honor
it; a `-- flags:` line anywhere else is refused), and with it a third verdict is available:
`-- expect: accept-with-holes` — every declaration admitted or a holed one admitted by its
signature, at least one of the latter (`docs/elaborator/s5-metavariables.md` §5.7);
its `-- message:` lines read `<user> -> <holed>` and pin entries of the user's
`depends_on_holes`. The `holes/` areas and the library `libraries/holes/` hold these. A fourth verdict takes no flags line:
`-- expect: accept-with-axioms` — every declaration admitted or an axiom, and the file declares or rests on an
axiom that its library's project file lists under `"axioms"`. The gate also holds the run's list of axioms to what the kernel holds with no body. Its
`-- message:` lines read `<user> -> <axiom>` and pin entries of the user's `depends_on_axioms` (the file's own axiom bare, another
module's by its whole name); `<user> ->`, with nothing after the arrow, pins that the user rests on none. The `axioms/` areas and the
library `libraries/axioms/` hold these; a reject fixture may import a module that declares an axiom. A refusal that stops the whole
file is no fixture of this gate: the parser's refusals of a misplaced `axiom` are unit tests
(`crates/antt-elab/src/tests/axioms.rs`). `-- nf:` and
a `.nf` sidecar work as above (the file is plain `.antt`, so the editor front ends read it as the
surface language; the `-- expect:` line pins the verdict only). `<area>` follows the elaborator specification's
topics (core, records, signatures, clauses, cubical, …).
To try one by hand:
`cargo run -p antt -- check fixtures/surface/reject/core/TypeMismatch.antt`.

`surface/accept`, `surface/reject` and `surface/report` are three libraries, each with its project file
(docs/packaging.md §2.2), so `surface/reject/core/TypeMismatch.antt` is the module `reject.core.TypeMismatch`, and its items'
kernel names begin so. So it is with `native/accept` and `native/reject`.
What AnTT prints about a fixture still writes the fixture's own items bare, except where a binder, a label or a
`where` function hides one, in names that are given as data, and in the kernel's refusals.

`native/accept/<Name>.antt` and `native/reject/<Name>.antt` are surface fixtures read the same way
(`native_fixture_gate`, in the same file) in a run that enables the `nat`, `char` and `string` extensions
(`--allow-native-ext nat,char,string`). They have a tree of their own because the other tests that walk `surface/`
enable nothing. To try one: `cargo run -p antt -- check --allow-native-ext nat
fixtures/native/accept/Arithmetic.antt`.

`surface/report/<Name>.antt` are programs whose point is the REPORT they produce — holes with
their goals (context entries, the assumed cofibration, the boundary a filler must extend), a
probe's outcome, an unreachable hole: each has a `-- report: <what it pins>` first line and the
argued comments, and is checked only through the golden `<Name>.report.json` beside it, which is
`antt report fixtures/surface/report/<Name>.antt` run from the workspace root with the wall-clock counters
and step counts zeroed (`crates/antt/tests/report.rs` `report_goldens`; the verdict surface gate
does not walk this tree, since a file with holes is neither an accept nor a reject fixture). A few
accept/reject fixtures carry such a golden too (an obligation's `decided_by`, a skipped
dependent, an error's `related`, the notes on an accepted declaration, which no header line can pin). A golden is expected output like any fixture: renewing one
(`ANTT_BLESS_REPORT_GOLDENS=1 cargo test -p antt --test antt_report`) means reading the new report
against the program's comments before committing it, never pinning whatever was printed.

`surface/libraries/<lib>/` are LIBRARY fixtures (docs/packaging.md §2.2): a tree with a
hand-written project file `antt-project.json` at its root and modules under `src/`, importing
each other (`from basic.Data.Nat use ℕ, suc as s`; module name = the library's name and the path below `src/`; each file is named by a
`mod` line of its parent, from `src/Lib.antt` down, so a new fixture there is a file and a line; a file
that holds `mod` lines alone is no fixture: it has no `-- expect:` header and must be accepted; an accept fixture that holds `use` and `mod` lines alone admits nothing, and need not). Every
`.antt` in such a tree carries the same header (accept, or `reject [Kind] <name>` for the
import-related scope errors) and the gate checks it exactly as `antt check` would: through the
project file above it, its imports read and elaborated first — `session::check_path`, the same
call the accept/reject fixtures go through. Every library fixture, accept or reject, also requires the modules it imports to be admitted (the reject is about a declaration of the file itself). To try
one: `cargo run -p antt -- check fixtures/surface/libraries/basic/src/App/Main.antt`.
A library may carry a `README.md`
beside its project file saying what it is for; `libraries/incr/` is the one whose modules exist
for INCREMENTAL checking — each depends on the others in one stated way, and its README tabulates
which declarations a given edit must re-elaborate (the incremental-checking oracle,
`crates/antt/tests/incremental_oracle.rs`, runs over it).

## Two folders that are no trees of accept and reject

- `matches/`: small projects that hold the compiler of matches to `docs/elaborator/matches/`: a function's clauses beside a term for it that the compiler did not make, with which the
  compiler's must convert; and texts that the rules refuse, each with its code and, for many, its remedy. Its own `README.md` says what a folder holds; `crates/antt/tests/matches_terms.rs` runs them.
- `calls/`: a corpus of attacks on the spot where a recursive call is served, with tables of what AnTT must say of each. Its own `README.md`; `crates/antt/tests/calls_table.rs`.
