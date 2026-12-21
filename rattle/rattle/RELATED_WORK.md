# Related work

Each entry names a work, and the idea that we take from it. `NOTICE` has the attributions and licenses for outside code.

## compiler/base

- rustc's `IndexVec` and the Zig compiler's data-oriented design: flat tables with typed indices.
- rustc's `DefPathHash`: the hash of an item's path as its id.
- rust-analyzer: spans that count from the start of their item.
- Fowler, Noll and Vo, *The FNV Non-Cryptographic Hash Algorithm*: the hash of a path.

## compiler/encoding

- Hutton and Meijer, *Monadic Parsing in Haskell* (JFP 1998): formats as parser combinators.
- Ramananandro et al., *EverParse* (USENIX Security 2019): an encoder and a decoder that are both proved against one reference parser.
- Aumasson and Bernstein, *SipHash: a Fast Short-Input PRF* (Indocrypt 2012): the default hasher.
- Collet, *xxHash Fast Digest Algorithm*: the checksum's four lanes, and its step of two products around a rotation.

## compiler/syntax

- McBride and Paterson, *Applicative Programming with Effects* (JFP 2008): the grammar's notation.
- Pratt, *Top Down Operator Precedence* (1973), and Clarke, *The Top-Down Parsing of Expressions* (1986): precedence climbing.
- Cichelli, *Minimal Perfect Hash Functions Made Simple* (1980): finding keywords by a perfect hash.
- The Zig compiler's syntax tree: one array, with a node's children side by side.
- rust-analyzer: typed views over an untyped tree, marks that become nodes, and an outline that leaves bodies out.
- syn: the shape of a use tree.

## compiler/syntax/expand

- The *Rust Reference*, "Macros by example", and Rust's RFC 3698: rules, fragments, hygiene and `derive()` rules.
- rustc's macro matcher: following every way through a rule at once, and refusing a fragment that isn't the only way on.
- Thompson, *Regular Expression Search Algorithm*: compiling a pattern to a program of forks and jumps.

## compiler/backend/passes/quick-specialize and compiler/backend/codegen/quick

- Swift's compiler: specializing as an optimization, over generic code that is compiled once.
- Johnson, Amini and Li, *ThinLTO: Scalable and Incremental LTO* (CGO 2017): a summary of each function.
- Tarjan, *Depth-First Search and Linear Graph Algorithms* (1972), and Kahn, *Topological Sorting of Large Networks* (1962): the order in which instances are finished and named.
- Demers, Keshav and Shenker, *Analysis and Simulation of a Fair Queueing Algorithm* (SIGCOMM 1989): loosely, how callees share fuel.
- Poletto and Sarkar, *Linear Scan Register Allocation* (TOPLAS 1999), and Wimmer and Franz, *Linear Scan Register Allocation on SSA Form* (CGO 2010): the allocator, and lifetimes over loops.
- Granlund and Montgomery, *Division by Invariant Integers using Multiplication* (PLDI 1994), and Lemire, Kaser and Kurz, *Faster Remainder by Direct Computation* (2019): division by a constant.

## compiler/backend/codegen/optimizing

- Our earlier compiler: the passes, their order, and the proofs that `NOTICE` names.
- Rideau and Leroy, *Validating Register Allocation and Spilling* (CC 2010): the check of an allocation. Only the paper was read.
- Cytron et al., *Efficiently Computing Static Single Assignment Form and the Control Dependence Graph* (TOPLAS 1991): where values merge.
- Cooper, Harvey and Kennedy, *A Simple, Fast Dominance Algorithm* (2001): the dominator tree.
- Granlund and Montgomery, *Division by Invariant Integers Using Multiplication* (PLDI 1994): division by a constant.
- Möller and Granlund, *Improved Division by Invariant Integers* (IEEE Transactions on Computers, 2011): 128-bit division.
- Ball and Larus, *Branch Prediction for Free* (PLDI 1993), and Wu and Larus, *Static Branch Frequency and Program Profile Analysis* (1994): rare arms, and the cost of a spill.
- Pettis and Hansen, *Profile Guided Code Positioning* (PLDI 1990): placing callees near their callers.
- Knoop, Rüthing and Steffen, *Partial Dead Code Elimination* (PLDI 1994): sinking loads of fields.
- Larsen and Amarasinghe, *Exploiting Superword Level Parallelism with Multimedia Instruction Sets* (PLDI 2000): packing neighboring operations.
- LLVM: three thresholds in `passes/expand`. The lowering's float sequences are those cited for `compiler/backend/codegen/baseline`.

## compiler/pool

- Polychronopoulos and Kuck, *Guided Self-Scheduling* (IEEE Transactions on Computers, 1987): threads claim chunks that shrink with the work that is left.
- Fang, Tang, Yew and Zhu, *Dynamic Processor Self-Scheduling for General Parallel Nested Loops* (IEEE Transactions on Computers, 1990): a shared list of open loops, each with a counter of its own.

## compiler/engine

- Mokhov, Mitchell and Peyton Jones, *Build Systems à la Carte* (ICFP 2018): correctness as agreement with a clean build, early cutoff, and the restarting scheduler.
- The red-green algorithm, as described in the Rust Compiler Development Guide and the Salsa book: a revision at which each result last changed, and one at which it was last verified.
- Bazel's Skyframe, as described in its documentation: a function that restarts may ask for several keys at once.
- Berger, McKinley, Blumofe and Wilson, *Hoard* (ASPLOS 2000): a heap for each thread, and a shared one that bounds what they keep.

## logic/semantics

- Haas et al., *Bringing the Web up to Speed with WebAssembly* (PLDI 2017): blocks, loops and exits by depth.
- Jung et al., MiniRust: the target's parameters, abstract bytes, and a pointer as an address with a provenance.
- Pestov, *Compiling Swift Generics*: witnesses as arguments.
- Xia et al., *Interaction Trees* (POPL 2020): calls as open operations, and recursion as their handler.
- Chappe et al., *Choice Trees* (POPL 2023): nondeterministic choice as a node.
- Ahrens, Capriotti and Spadotti, *Non-wellfounded Trees in Homotopy Type Theory* (TLCA 2015): infinite trees without coinduction, through AnTT's library.
- Memarian et al., *Exploring C Semantics and Pointer Provenance* (POPL 2019), and Lepigre et al., *VIP* (POPL 2022): exposed provenance, and the idioms that it has to allow.
- Kaiser et al., *Strong Logic for Weak Memory* (ECOOP 2017), and Dang et al., *RustBelt Meets Relaxed Memory* (POPL 2020): acquire and release as messages and views.
- IEEE 754-2019, and Rust's RFC 3514, *Float semantics*: float arithmetic, and a NaN's bits as a choice.
- Rust's `std::simd`: portable vectors with a fixed number of lanes, and masks.
- FIPS 180-4, *Secure Hash Standard*: SHA-256's rounds and schedule.

## compiler/backend/refinement

- Cho et al., *Sequential Reasoning for Optimizing Compilers under Weak Memory Concurrency*: a backend's proof sees one thread, whose memory changes only where it synchronizes.
- Lahav et al., *Making Weak Memory Models Fair*: fairness to writes.
- Sewell et al., *x86-TSO* (CACM 2010): a store buffer for each thread.
- Jones, *Tentative Steps Toward a Development Method for Interfering Programs* (TOPLAS 1983): rely and guarantee, for the parts of one instruction's access.
- The papers on CompCert and Concurrent CompCert: simulations, and relations between two memories.

## compiler/body

- Rust RFCs 1211, *MIR*, and 320, *Non-zeroing dynamic drop*: places, explicit drops and drop flags.
- Rust RFC 2025, *Nested method calls*: two-phase borrows.
- withoutboats, *Pinned Places* (2024): pinned references and fields as part of the language.
- The *Rust Compiler Development Guide*: the typed tree, method lookup and coercions.

## logic/sep, logic/types and logic/contracts, and their definitions

- Jung et al., *Iris from the Ground Up* (JFP 2018): resource algebras, invariants and ghost updates.
- Krebbers, Timany and Birkedal, *Interactive Proofs in Higher-Order Concurrent Separation Logic* (POPL 2017): a proof mode with named hypotheses.
- Jung, Jourdan, Krebbers and Dreyer, *RustBelt* (POPL 2018): the lifetime logic, a type's ownership and sharing, and delayed sharing.
- Dang, Jourdan, Kaiser and Dreyer, *RustBelt Meets Relaxed Memory* (POPL 2020): assertions and lifetime tokens that depend on a view.
- Vafeiadis and Narayan, *Relaxed Separation Logic* (OOPSLA 2013): an atomic whose messages carry resources.
- Matsushita and Tsukada, *Nola* (PLDI 2025): borrows and invariants that hold formulas, with no later modality.
- Gäher et al., *RefinedRust* (PLDI 2024), and its follow-up (OOPSLA 2026): ghost names for `&mut`.
- Ni and Shao, *Certified Assembly Programming with Embedded Code Pointers* (POPL 2006): stored specs as syntax, checked against one table.
- da Rocha Pinto, Dinsdale-Young and Gardner, *TaDA* (ECOOP 2014): logical atomicity.
- Jacobs, Bosnacki and Kuiper, *Modular Termination Verification* (ECOOP 2015): measures that cross modules and callbacks.
- Leino, Müller and Smans, *Deadlock-Free Channels and Locks* (ESOP 2010): obligations with levels.
- Hamin and Jacobs, *Deadlock-Free Monitors* (ESOP 2018): the test of a bounded channel.
- Reinhard and Jacobs, *Ghost Signals* (CAV 2021): termination of busy waiting under a fair scheduler.
- Dice and Kogan, *Hemlock: Compact and Scalable Mutual Exclusion* (SPAA 2021): the fair queue lock in the allocator's test.
- Lepigre et al., *VIP: Verifying Real-World C Idioms with Integer-Pointer Casts* (POPL 2022): the casts that the tests prove.

## compiler/interpreter

- Jung et al., *Miri: Practical Undefined Behavior Detection for Rust* (POPL 2026): an interpreter that finds undefined behavior, with a seed for addresses, schedules and weak memory.
- Fidge, *Timestamps in Message-Passing Systems That Preserve the Partial Ordering* (1988), and Flanagan and Freund, *FastTrack* (PLDI 2009): vector clocks, and forgetting accesses that a later one covers.
- Steele, Lea and Flood, *Fast Splittable Pseudorandom Number Generators* (OOPSLA 2014): SplitMix64.
- FIPS 180-4, *Secure Hash Standard*: the SHA-256 steps.

## compiler/backend/abi/layout

- rustc's rules for enum tags and niches, by way of `logic/semantics`.

## compiler/borrowck

- Rust RFC 2094, *Non-lexical lifetimes*, and Polonius: origins, loans and kills.
- rustc's borrow checker: which places conflict, liveness for drops, reborrows, placeholders, the bounds that a closure passes up, and the wording of errors.

## compiler/elaborate

- Maranget, *Warnings for Pattern Matching* (JFP 2007): checking that a match is exhaustive.
- Maranget, *Compiling Pattern Matching to Good Decision Trees* (ML 2008): choosing a match's arm by nested switches.
- Le Fessant and Maranget, *Optimizing Pattern Matching* (ICFP 2001): one switch for each run of arms, and reordering arms that share no value.
- Rust 2024's scopes of temporaries, and Rust 2021's closure captures.
- rustc's derived `Clone`: it only copies a type that has no parameters and derives `Copy`.

## compiler/backend/x86/assembler and compiler/backend/codegen/baseline

- The x86-64 instruction encodings, and the System V x86-64 psABI's argument registers.
- The instruction sequences that GCC and LLVM emit to convert between `u64` and floats, and to round ties away from zero.
- Boldo and Melquiond, on rounding to odd: a sticky bit keeps a second rounding correct.

## compiler/backend/link and compiler/backend/runtime

- The System V gABI, its x86-64 supplement and GNU's extensions: the ELF format, relative relocations, dynamic symbols, the build id and a process's first stack.
- Linux's system call numbers and flags, and its per-CPU variables: thread locals at one distance from a master copy.
- Drepper and Molnar, *The Native POSIX Thread Library for Linux* (2003): an ended thread's stack is kept for a later one.
- lld's output: which segments and sections to write.

## compiler/backend/abi/tables

- Pestov and McCall, *Implementing Swift Generics* (LLVM Developers' Meeting 2017): type metadata and witness tables that are built and cached at run time.
- Herlihy, *Wait-Free Synchronization* (TOPLAS 1991): one thread finishes another's operation.
- Bagwell, *Ideal Hash Trees* (2001): a tree that branches on a hash's bits.
- The *Rust Compiler Development Guide*: collecting instances from `main`, with a limit that catches polymorphic recursion.
- Lemire, *Fast Random Integer Generation in an Interval* (2019): scaling a hash to a range by multiplying.

## compiler/proving/derivation

- Matsushita, Denis, Jourdan and Dreyer, *RustHornBelt*: observations of a reference's last value.
- The Rust project's Polonius: a lifetime as a set of loans, which may differ from point to point.

## examples/ray_tracer

For the spec and the proofs:

- Kajiya, *The Rendering Equation* (SIGGRAPH 1986): the equation, and path tracing.
- Guibas, Salesin and Stolfi, *Epsilon Geometry* (SoCG 1989): a test may answer for a shape that is off by ε.
- Jarosz et al., *Orthogonal Array Sampling for Monte Carlo Rendering* (EGSR 2019): even patterns, and Bose's way to build one.
- Cranley and Patterson, *Randomization of Number Theoretic Methods for Multiple Integration* (1976): shifting a pattern by noise.
- Reinhard et al., *Photographic Tone Reproduction for Digital Images* (SIGGRAPH 2002): the tone curve.
- Bishop, *Foundations of Constructive Analysis* (1967): comparing reals to within a margin.
- Higham, *Accuracy and Stability of Numerical Algorithms* (2002): the model of rounding.
- Darboux, *Mémoire sur les fonctions discontinues* (1875): upper and lower sums.
- Christensen, *On Some Measures Analogous to Haar Measure* (1970): why a rotation keeps a mean over the sphere.
- Tarski, *A Lattice-Theoretical Fixpoint Theorem and Its Applications* (1955): why the equation has a solution.
- Sinai, *Dynamical Systems with Elastic Reflections* (1970), and Burago, Ferleger and Kononenko, *Uniform Estimates on the Number of Collisions in Semi-Dispersing Billiards* (1998): convex mirrors spread rays.
- Mattila, *Geometry of Sets and Measures in Euclidean Spaces* (1995): sets that lie on curves.

For the renderers:

- Kay and Kajiya, *Ray Tracing Complex Scenes* (SIGGRAPH 1986): slabs.
- Wald et al., *Interactive Rendering with Coherent Ray Tracing* (2001), and Laine, Karras and Aila, *Megakernels Considered Harmful* (2013): packets, and paths that take each step together.
- Haines, Günther and Akenine-Möller, *Precision Improvements for Ray/Sphere Intersection* (Ray Tracing Gems, 2019): a chord from the ray's closest point.
- MacDonald and Booth, *Heuristics for Ray Tracing Using Space Subdivision* (1990), and Wald, *On Fast Construction of SAH-based Bounding Volume Hierarchies* (2007): cutting by area, in parallel.
- Wald, Benthin and Boulos, *Getting Rid of Packets* (2008), and Benthin et al., *Combining Single and Packet-Ray Tracing* (TVCG 2012): wide nodes, and rays that leave their packets.
- Ylitie, Karras and Laine, *Efficient Incoherent Ray Traversal on GPUs Through Compressed Wide BVHs* (HPG 2017): folding a binary tree into wide nodes.
- Boulos, Wald and Shirley, *Geometric and Arithmetic Culling Methods for Entire Ray Packets* (2006), and Gribble and Ramani, *Coherent Ray Tracing via Stream Filtering* (2008): one test for a beam, and dropping the packets that miss.
- Sadeghi, Chen and Jensen, *Coherent Path Tracing* (2009), and Niederreiter, *Point Sets and Sequences with Small Discrepancy* (1987): paths that stay together, and a pattern from rows of bits.
- Root et al., *A Compilation Model for Divergent Parallel Workloads* (2026), after Wald et al., *Embree* (SIGGRAPH 2014): near children first, and eight leaves at once.
- Gyurgyik et al., *Composable Rewrites for Layouts of Algebraic Data Types* (2026): narrow items, and separate layouts for building and for queries.
- Chen et al., *Improving Hash Join Performance through Prefetching* (ICDE 2004), and Kocberber, Falsafi and Grot, *Asynchronous Memory Access Chaining* (PVLDB 2015): walks that take turns while their nodes are prefetched.
- Aila and Laine, *Understanding the Efficiency of Ray Traversal on GPUs* (HPG 2009): a slab in one fused multiply-add.

For the scenes:

- Pfister et al., *Surfels* (SIGGRAPH 2000): loosely, a surface of small balls.
- Hart, *Sphere Tracing* (1996), and Quilez's articles: distance fields, rounded boxes, the smooth minimum and the idea of turning each layer of noise.
- Bentley, *Multidimensional Binary Search Trees Used for Associative Searching* (1975): the search for shared faces.
- Perlin, *An Image Synthesizer*, and Peachey, *Solid Texturing of Complex Surfaces* (both SIGGRAPH 1985): noise at several scales, and solid wood.
- Roberts, *The Unreasonable Effectiveness of Quasirandom Sequences* (2018): the desk's dither.
- Schlick, *An Inexpensive BRDF Model for Physically-based Rendering* (1994): the water's gloss.
- Catmull and Rom, *A Class of Local Interpolating Splines* (1974), and Vogel, *A Better Way to Construct the Sunflower Head* (1979): curves and spirals.

## examples/rounding

- Lefèvre and Muller, *Worst Cases for Correct Rounding of the Elementary Functions in Double Precision* (ARITH 2001): finding hard cases as the points of a grid near short lines, and one search for a function and its inverse. Our search of a line is the usual recursion for sums of floors.
- Martin-Dorel, Hanrot, Mayero and Théry, *Formally Verified Certificate Checkers for Hardest-to-Round Computation* (2015): a proof assistant checks the results of such a search. Here it runs the search.
- Makino and Berz, *Taylor Models and Other Validated Functional Inclusion Methods* (2003), and van der Hoeven, *Ball Arithmetic* (2009): enclosing a curve in a polynomial with errors.

## Tests and benchmarks

- Knuth's MMIX, and *Numerical Recipes*: the constants of linear congruential generators.
- Dekker's algorithm: the lock in `tests/programs/dekker`.
- McIlroy, *A Killer Adversary for Quicksort* (1999): the adversary in `tests/library/sorting/sorts.rt`.

## compiler/traits

- Kahl and Scheffczyk, *Named Instances for Haskell Type Classes* (Haskell 2001): named impls beside a default.
- White, Bour and Yallop, *Modular Implicits* (ML 2014): a collection's type includes its order.
- Winant and Devriese, *Coherent Explicit Dictionary Application for Haskell* (Haskell 2018): checking that a function's bounds agree where an impl is passed to it.

## compiler/typeck

- Brent, *An Improved Monte Carlo Factorization Algorithm* (BIT 1980): finding a circle of `Deref` impls while remembering one type. The trait solver finds a circle of bounds the same way.

## compiler/driver

- Content-defined chunking: where a batch of items starts.
- Lenstra, Lenstra and Lovász, *Factoring Polynomials with Rational Coefficients* (1982), and Babai, *On Lovász' Lattice Reduction and the Nearest Lattice Point Problem* (1986): how a test finds a name with a chosen hash.

## tools/format

- Wadler, *A Prettier Printer* (2003), and Oppen, *Prettyprinting* (TOPLAS 1980): groups that break together, kept in a flat list.
- Our earlier formatter: the layout rules and their widths, which follow rustfmt's style.

## tools/tracer

- Taudul, *Tracy Profiler: The User Manual*: zones that are stamped with the processor's clock, in a buffer for each thread.
- Hunt and Brubacher, *Detours: Binary Interception of Win32 Functions* (1999): replacing a function's first instructions with a jump.
- Hollingsworth, *An Online Computation of Critical Path Profiling* (SPDT 1996): the longest chain.
- Anderson and Lazowska, *Quartz: A Tool for Tuning Parallel Program Performance* (SIGMETRICS 1990): dividing each moment among the busy threads.
- *Trace Event Format*: the JSON for viewers.

## tools/frames

- Heckel, *A Technique for Isolating Differences Between Files* (Communications of the ACM, 1978): match the lines that are unique, and spread each match to its neighbors.
- *DWARF Debugging Information Format, Version 5*: inlined subroutines, range lists and line programs.

## library/core

- Reitz, Fromherz and Protzenko, *StarMalloc: Verifying a Modern, Hardened Memory Allocator* (OOPSLA 2024): what an allocator's contract gives and takes back.
- Muła, *SIMD-friendly algorithms for substring searching* (2016): testing a needle's first and last bytes at many positions at once.
- Cody and Waite, *Software Manual for the Elementary Functions* (1980): taking a constant off an argument in parts.
- Payne and Hanek, *Radian Reduction for Trigonometric Functions* (SIGNUM Newsletter, 1983): leaving out the digits of 2 / π that only count whole turns.
- Gal, *Computing Elementary Functions: A New Approach for Achieving High Accuracy and Good Performance* (1986): moving a table's marks until its entries need no second float.
- Knuth, *The Art of Computer Programming*, volume 2, section 4.6.4: evaluating a polynomial from adapted coefficients.
- Hastings, *Approximations for Digital Computers* (1955): an arccosine as the root of `1 - x` times a polynomial.
- Tang, *Table-Driven Implementation of the Logarithm Function in IEEE Floating-Point Arithmetic* (TOMS 1990): starting from the nearest of 129 evenly spaced marks.
- Estrin, *Organization of Computer Systems: The Fixed Plus Variable Structure Computer* (1960): evaluating a polynomial's terms in pairs.
- Ziv, *Fast Evaluation of Elementary Mathematical Functions with Correctly Rounded Last Bit* (TOMS 1991): keeping an estimate if all that is near it rounds alike, and else trying more precision.
- Brent, *The Complexity of Multiple-Precision Arithmetic* (1976): halving an argument until its series is short, and then squaring or doubling back.
- Schraudolph, *A Fast, Compact Approximation of the Exponential Function* (Neural Computation, 1999): computing a power of two's bits as a number.
- Graillat, Langlois and Louvet, *Compensated Horner Scheme* (2005): carrying the roundings of a polynomial's steps in a second float.
- Dekker, *A Floating-Point Technique for Extending the Available Precision* (1971): faithful rounding, and the exact error of a sum.
- Daumas and Melquiond, *Certification of Bounds on Expressions Involving Rounded Operators* (TOMS 2010): bounding rounding errors by intervals, on pieces of the argument's range.
- Higham, *Accuracy and Stability of Numerical Algorithms* (2002): the form of `powi`'s bound.
- Lawson, *Contributions to the Theory of Linear Least Maximum Approximation* (thesis, 1961): weighting least squares until the errors are even.
- Brisebarre and Chevillard, *Efficient Polynomial L∞-Approximations* (ARITH 2007): searching a lattice for coefficients that are floats.
- Bairstow, *Applied Aerodynamics* (1920): finding a polynomial's quadratic factor by Newton's method.
- Sanathanan and Koerner, *Transfer Function Synthesis as a Ratio of Two Complex Polynomials* (1963): fitting a quotient, relative to the last round's denominator.
- Mahler, *Zur Approximation der Exponentialfunktion und des Logarithmus* (1932), and Khémira and Voutier, *Approximation diophantienne et approximants de Hermite-Padé de type I de fonctions exponentielles* (2011), as Brisebarre and Hanrot's *Integer Points Close to a Transcendental Curve* reports it: how near an exponential can be to a fraction.
- Schneider, *Transzendenzuntersuchungen periodischer Funktionen* (1934), Laurent, Mignotte and Nesterenko, *Formes linéaires en deux logarithmes et déterminants d'interpolation* (1995), and Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups* (2000): how near a power of 2 or 10 can be to a fraction, by an auxiliary function from the pigeonhole principle and a count of its zeros.
- Siegel, *Über einige Anwendungen diophantischer Approximationen* (1929): small linear forms in two numbers have to be in proportion, which extends that bound to a sine or cosine.
- Lefèvre and Muller, *Worst Cases for Correct Rounding of the Elementary Functions in Double Precision* (ARITH 2001): five hard arguments in the test of correct rounding.
- Muller, *Elementary Functions* (2016), Ng, *Argument Reduction for Huge Arguments* (1992), and Sibidanov, Zimmermann and Glondu, *The CORE-MATH Project* (ARITH 2022): five known angles in the test of refined guesses. They are the `f64` nearest to a multiple of a quarter turn, 10^22, and three hard cases of `f32`.
- Clinger, *How to Read Floating Point Numbers Accurately* (PLDI 1990), and Lemire, *Number Parsing at a Gigabyte per Second* (2021): reading a float by one exact operation, or from an estimate.
- Crochemore and Perrin, *Two-Way String-Matching* (JACM 1991): the search for a string.
- Warren, *Hacker's Delight*: counting bits, multiplying halves of words, and a logarithm to base 10 from the number of bits.
- Zimmermann, *Karatsuba Square Root* (1999): our square root of a 128-bit integer has a similar step.

## library/os

- Drepper, *Futexes Are Tricky* (2011): a lock whose word says whether anyone sleeps, so that it makes no system call unless threads contend.
- Dice and Kogan, *Hemlock* (SPAA 2021) and *Fissile Locks* (NETYS 2020): the lock's queue, and the word in front of it.

## library/heap

- Leijen, Zorn and de Moura, *Mimalloc: Free List Sharding in Action* (MSR-TR-2019-18): segments, pages, their three free lists and delayed frees.
- Mellor-Crummey and Scott, *Algorithms for Scalable Synchronization on Shared-Memory Multiprocessors* (TOCS 1991): joining a list by a swap, and linking afterwards.
- Michael, *Scalable Lock-Free Dynamic Memory Allocation* (PLDI 2004), and *Hoard*, above: ideas for sharing the pages of ended threads.

## library/std

For `HashMap`:

- Kulukundis, *Designing a Fast, Efficient, Cache-friendly Hash Table, Step by Step* (CppCon 2017), on Abseil's tables: comparing a window of control bytes at once.
- Amble and Knuth, *Ordered Hash Tables* (1974), and Bronson and Shi, *Open-sourcing F14* (2019), on Folly's: marking where a key went on, in place of tombstones.
- López Muñoz, *Inside `boost::unordered_flat_map`* (2022): 254 tags that come from a table, and lowering the capacity at a removal so that marks get cleared.
- CPython's `dict`, and Hull and Dobell, *Random Number Generators* (1962): probing by a linear congruence of full period.

For `BTreeMap`:

- Bayer and McCreight, *Organization and Maintenance of Large Ordered Indexes* (1972): the tree.
- Schlegel, Gemulla and Lehner, *k-Ary Search on Modern Processors* (DaMoN 2009): several independent comparisons in each round of a search.
- Shneiderman, *Jump Searching: A Fast Sequential Search Technique* (CACM 1978): the scan in strides.
- Khuong and Morin, *Array Layouts for Comparison-Based Searching* (2017): when a search should branch.
- PostgreSQL's B-tree: splitting a node unevenly when keys come in order.
- Graefe, *Modern B-Tree Techniques* (2011): loading sorted entries along a tree's right edge.
- Guibas and Sedgewick, *A Dichromatic Framework for Balanced Trees* (FOCS 1978): splitting full nodes on the way down.

For other types:

- Go's channels: handing over a blocked sender's message, in `mpsc`.
- Verus and Creusot: an owner of blocks that has no size, in `LinkedList`.
