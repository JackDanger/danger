# An x86 machine model

A small-step semantics for x86 machines with any number of processors. It is written twice: in Lean (`lean/`, the source of truth) and in AnTT (`antt/`, the same files and names except as `antt/README.md` lists).

An instruction denotes a tree (a `Prog`). A node is a request to the rest of the machine (translate this address, load these bytes, pick a number), with one subtree per possible answer. A leaf is the new registers (with the old RIP, if the instruction is to run again), an exception, a stop such as HLT, a switch between host and guest, or stuck, where the model stops describing the processor. Answering one request is one step, and steps of different processors interleave. What is not yet modelled is stuck, or in a few cases reads as any value (`docs/COVERAGE.md`). Device memory (so also the xAPIC and I/O APIC), memory types, machine checks and system management mode are not modelled.

    bytes ──decode──▶ instruction ──meaning──▶ tree of requests
                                                      │ one request per step
        processor 0   …   processor n−1  ◀────────────┘
        registers, TLB, APIC, the rest of its tree
              │                     │
              ▼                     ▼
           memory                platform
           ▲                     clocks, ports, shared MSRs, interrupt messages
           └── devices
    memory = bytes + for each processor and device, a store buffer and code fetched early

The claim, which is tested and not proved, is that whatever a real system does, some run of `x86 cfg` does too, up to the first stuck state or failed assumption. The configuration `cfg` fixes the processors, the RAM and the profile, which says how these chips behave where chips differ.

| Document | Contents |
|---|---|
| `docs/CLAIM.md` | The claim, its main limits, evidence and assumptions |
| `docs/THEOREMS.md` | What the theorems and `Fair` do not say |
| `docs/COVERAGE.md` | What is modelled, stuck, looser than a manual or narrower |
| `docs/MEMORY.md` | Where Intel and AMD depart from x86-TSO |
| `docs/GUESTS.md` | Virtual machines: assumptions, behaviour taken from chips, and open results |
| `docs/ERRATA.md` | Published chip bugs that the model leaves out |

## Theorems

Each is proved in Lean and in AnTT. The reference (`Theory/Ex86`) is x86-TSO on bytes, with non-temporal stores and SFENCE. It adds string stores, which reorder and repeat as the profile says. `docs/THEOREMS.md` has the limits of these statements.

| Statement | Says |
|---|---|
| `RunsAreEx86` | The reference follows the data accesses of a run, reordered as `Label.passes` allows, on bytes that no page walk or implicit update writes |
| `MemoryIsEx86` | The reference follows the memory system alone, on the same bytes; given two choices that both vendors allow, the memory system can do whatever the reference does |
| `Ex86IsTso` | On whole cells, the reference allows just what the published x86-TSO machine does |
| `ProfileMonotone` | A larger profile only adds steps |
| `SubsetMonotone` | If no device accesses memory, a machine with fewer instructions that is never stuck follows the infinite runs of the larger one |
| `InterpreterExact` | The interpreter takes exactly the steps of the machine |
| `EncodeDecodes`, `EncodingsDecode` | The bytes that the encoder writes or lists decode to the instruction |
| `EncodeComplete` | The encoder fails only if no bytes decode to the instruction |
| `EncodePortablyDecodes`, `PortableEncodingsDecode` | Portable bytes decode to the instruction on either vendor and with more features |
| `EncodePortablyComplete` | Portable encoding fails only if some extension of the base, real or not, has no bytes for the instruction |

## Reading order

Paths are under `lean/X86/`.

1. `Model`: the machine and the instruction set, put together.
2. `State/Regs`: the registers.
3. `Machine/Request`, `Machine/Prog`: requests, and trees of them.
4. `Machine/Memory`: store buffers and what orders them, for any type that names the processors (`Fin n` here, thread numbers in `../x86-user`).
5. `Machine/Processor`, `Machine/Label`, `Machine/Step`: one processor, what a step shows, and every step rule.
6. `Sem/Sem`: the monad that instructions are written in.
7. `Fetch`, `Cycle`, `Isa`, `Reset`: fetch, decode and run one instruction; add exceptions and interrupts; the state after reset. `State/Virt`, `Virt/Cycle`, `Virt/Supervise`: add guests.
8. One family: its part of `Syntax/`, then `Insn/General/BitOps` and its lines in `Decode/Map`, for example.
9. `Theory/Theorems`, `Chip/Claim`: what is proved and what is claimed.

Each directory uses only those above it, except that `Theory/Theorems` names the interpreter.

| Directory | Contents |
|---|---|
| `Base` | Words, sizes, addresses, total maps and transition systems |
| `Config` | What is fixed at start: processors, features, choices and profiles, chip results, vendor quirks |
| `State` | One processor's registers and interrupt controller, and the control structures and exit reports of virtual machines |
| `Machine` | Requests, memory, paging and its caches (`Guest/` adds a second page table, and the events that a host sees first), shootdowns, interrupts, timers, steps, and how runs begin (`Fresh`), end (`Outcome`) and make progress (`Fair`) |
| `Sem` | The monad of instructions, and how they reach registers, memory and the stack |
| `Delivery` | How interrupts and faults enter the kernel, and task switches |
| `Syntax`, `Arith`, `Msr` | The instructions; pure arithmetic; system registers by number |
| `Insn` | The meaning of each family, joined in `Instr` |
| `Decode` | How bytes are read. `Map/` has one table for each opcode map, derived from Intel XED (see NOTICE) |
| `Encode` | How bytes are written. The machine does not use it. A new line in `Decode/Map` needs a form in `Map/` |
| `Virt` | Virtual machines, as a handler around programs: `Vmx/` for Intel, `Svm/` for AMD |
| `Chip` | The processors covered (`Covered`) and measured (`Chip`), which choices each shows (`Standing`), their exact results, and the claim |
| `Theory` | The reference memory models (`Tso`, `Ex86`), the events of runs, and the statements |
| `Exec`, `Proofs` | The interpreter and the proofs; neither is part of the definition |

## Build and use

Run the AnTT commands under `../env.sh`, which finds AnTT as `../README.md` says.

- **Lean:** run `lake build` in `lean/`. It fails if a statement has no proof, or if a module that `X86` imports uses an axiom other than `propext`, `Classical.choice` and `Quot.sound` (`Proofs/Proved`). `lake build --wfail` also refuses `sorry` anywhere, and `lake env leanchecker X86` checks every proof again in Lean's kernel. That takes about 2.5 GB of memory for each thread, and `LEAN_NUM_THREADS` sets their number.
- **AnTT:** run `antt check X86` in `antt/`, as `antt/README.md` says.
- **As a library:** `require` the package `x86` at `lean/` (with git, `subDir = "x86-model/x86/lean"`) and `import X86`. Besides the theorems, clients may use `Interp.run_endsIn` (not for `closed` machines), `Encode.extends_baseline`, the monad laws of `Prog` and `Sem`, `Proofs/Basics`, `Proofs/Bytes`, `Proofs/Bare`, `Proofs/Reachable`, `Proofs/Instances` (printing and comparing instructions; default registers, which unlike `UserConfig.systemRegs` in `../x86-user` are not in 64-bit mode) and AnTT's `Proofs/Unfold`. The other lemmas may change, and many are private in AnTT.
- **Tips:** Run one instruction at a time, as the example `Add` does. Some read the registers they started with (`startRegs`), so two bound in `Sem` are not a run. A run uses `x86Isa`, which adds the fetch and the traps. IRET and delivery branch millions of ways, so reason about `Prog.interleave` and do not unfold it. `bv_decide` needs `attribute [bv_normalize]` on `Bits` and on the functions of `Base/Bits` in the goal, after `simp [Table.get_set, Size.bits]`. What goes through `Nat` or `List`, such as shifts by a register, comparisons, bit counts, lanes and PF, needs lemmas. `omega` skips facts typed `PAddr` until `unfold PAddr at *`, and takes `Bits.toNat` and `BitVec.toNat` as different terms. `bv_decide` may add an axiom, which `checkProved` refuses. To find an instruction, search `Decode/Map` for its mnemonic.
- **Examples:** `example/` runs a machine, and proves facts about one instruction and its bytes, in both languages. `lake build` in `lean/` builds it too; for AnTT run `antt check .` in `example/`. `plainHost` in `../x86-user` has a valid configuration.
- **Changing the model:** a new instruction needs its `Syntax`, meaning, line in `Decode/Map`, form in `Encode/Map` and entries under `Proofs/Encode` and `Proofs/Instances`; an undefined result needs a `ChipResult`, its standing and a case in `Chip/Results`. The build does not find every rule that a new `StoreKind` must join: search for the other kinds, also in `../x86-user`. A family added to `Vendor.chips` takes, unmeasured, the rows of `intelChips` or `amdChips` and of lists built on them, and the results that go by `Chip.isIntel`.
- **User code** under a kernel specification is in `../x86-user`.

## Glossary

Memory:

- **Store buffer**: a processor's pending writes. Its own loads see them; other processors see them once they leave.
- **x86-TSO**: the standard memory model, in which these buffers are first in, first out.
- **rmw**: a read-modify-write, such as compare-and-swap. A **locked instruction** does one in a single indivisible step.
- **Tearing**: one access done as several smaller ones that other processors can come between.
- **Non-temporal store**: a store that may leave the buffer out of order.
- **Serializing instruction**: one that empties the buffer and discards code fetched early.

Paging:

- **Linear and physical address**: the virtual address a program computes, and the memory location it maps to.
- **Page walk, TLB**: the lookup of that mapping in tables held in memory, and the cache of lookups.
- **PCID**: a number that tags TLB entries with their address space, so that a switch can keep them.
- **Shootdown**: making other processors drop TLB entries, by interrupt or with AMD's INVLPGB.
- **Read-ahead**: on AMD, a load or fetch made while an older access waits for its page walk. `readingAhead` is another thing: the early reads of one instruction.

Privilege and interrupts:

- **Ring (CPL)**: the privilege level, 0 for the kernel and 3 for user code.
- **Segment**: a base, limit and rights applied before paging, mostly disabled in 64-bit mode.
- **MSR, APIC**: numbered system registers, and the per-processor interrupt controller. It is reached through MSRs in x2APIC mode, and through device memory (not modelled) in xAPIC mode.
- **Fault, trap, interrupt**: forced calls into the kernel, together `Interrupt`. A fault undoes its instruction, a trap follows it, an external interrupt comes from outside.
- **APIC signal**: an interrupt message on its way to a processor.
- **IPI**: an interrupt that one processor sends to another.
- **EOI**: the write by which a handler tells the APIC that its interrupt is finished.
- **TPR, PPR**: the APIC's task and processor priorities, which hold back lower interrupts.
- **IF, GIF, RF**: flags. IF lets interrupts in, AMD's GIF lets any event in, and RF skips one instruction breakpoint.
- **INIT, SIPI**: the messages that reset a processor and start it. A SIPI is also called a startup signal.

How chips differ:

- **Choice**: a named behaviour that some chips show and others need not, often weaker ordering than x86-TSO.
- **Profile**: whether a machine never, sometimes or always shows each choice. One that is not settled may show in one execution and not in the next. An open case that no choice names stays open under every profile.
- **Chip result**: a result that each processor computes by a fixed function of its own: estimates, x87 functions, versions of the BF16 and FP8 rules, and undefined results that the profile does not free.
- **Quirk**: a rule for Intel only or for AMD only, which fixes a result or leaves it open. It follows the processor's vendor, so no profile covers both vendors. A profile can add to a quirk's result but not remove it, unless `Quirk.liftedBy` or its comment names a choice that lets either vendor act as the other.
- **Reading**: a choice that lets an instruction follow the letter of a manual, where chips do otherwise or the manual has two versions. Outside memory order, most choices are readings, or say what chips do where a manual is silent, leaves the case open, lists an erratum or is not followed.

Virtual machines:

- **Host, guest**: the code that starts a virtual machine, and the code inside it.
- **VMCS, VMCB**: Intel's and AMD's control structure for one guest.
- **Lease**: memory that a processor uses for a guest, which software must leave alone for now.
- **Exit**: a return from guest to host, for an event that the host chose to intercept.
- **EPT, nested paging**: a second page table, from the guest's physical addresses to real ones.
- **ASID, VPID**: AMD's and Intel's number that marks TLB entries with their guest.
- **AVIC, APIC-access page**: AMD's and Intel's ways to give a guest an interrupt controller without exits.

## Related work

- Memory: `Theory/Tso` is x86-TSO (Sewell et al., CACM 2010), and `Theory/Ex86` follows Ex86 (Raad et al., POPL 2022). Both also have an equivalent axiomatic form, which this package lacks. TransForm (Hossain et al., ISCA 2020) estimates axioms for address translation on Intel's x86, Alglave et al. (TOPLAS 2021) give mixed-size axioms, and Chong et al. (PLDI 2018) model transactions. Persistency (Px86, Raad et al., POPL 2020, and the rest of the Ex86 paper) is not modelled. Lahav et al. (OOPSLA 2021) define fairness for store buffers.
- System level: Degenbaev (thesis, Saarland 2012) specifies a multiprocessor x86 with TSO, caches, TLBs, code fetch, the APIC and AMD's virtual machines, outside a prover. Kovalev (thesis, Saarland 2013) models multicore x64 with TLBs to verify a hypervisor's shadow page tables. Myreen (POPL 2010) models stale code in an instruction cache. Chen et al. (VSTTE 2014) reduce TSO with MMUs to interleaving. Simner et al. model fetch (ESOP 2020) and virtual memory (ESOP 2022) for Arm.
- Design: instructions as trees of requests are finite interaction trees (Xia et al., POPL 2020). ArchSem (Pérami et al., POPL 2026) is a Rocq framework of the same shape. The paper instantiates it for Arm and RISC-V; its repository also has x86.
- Executable models: x86isa in ACL2 (Goel et al., Provably Correct Systems, 2017) has a system mode and libraries for proofs about machine code. It has been translated to the Sail language.
- User-level instructions: Strata (Heule et al., PLDI 2016) and the K semantics (Dasgupta et al., PLDI 2019) cover 1,795 and 3,155 Haswell instruction variants.
- Chips: libLISA (Craaijo et al., OOPSLA 2024) infers each chip's semantics, undefined results included; the `measured` level of evidence (`docs/CLAIM.md`) fixes such results by hand and by test.
- Decoding: RockSalt (Morrisett et al., PLDI 2012) builds a decoder for part of 32-bit x86 from grammars in Coq. Tan and Morrisett (JAR 2018) specify decoding and encoding in one grammar. The decoder here is tested against chips, or objdump and XED, from which its tables derive, where none was run, and the encoder is proved against it.
- Compilers and programs: CompCert (Leroy, CACM 2009) stops at assembly; CompCertTSO (Ševčík et al., JACM 2013) targets x86-TSO, CompCertELF (Wang et al., OOPSLA 2020) object files, and CakeML (Fox et al., CPP 2017) bytes. Kennedy et al. (PPDP 2013) assemble x86 in Coq, and Xu et al. (CAV 2021) generate proved encoders and decoders. Goel et al. (FMCAD 2014) prove programs that make system calls.

## Sources

SDM is Intel's Software Developer's Manual (325462-092) and APM is AMD's Architecture Programmer's Manual (40332, 4.10), cited by volume and section. AVX10.2 (361050-007), APX (355828-008) and FRED (346446-009) are Intel's specifications of those extensions, and ISE is its reference for future ones (319433-062). A citation names where the case is treated, and the model may allow more than the text there. "A against B" follows A where B says otherwise.
