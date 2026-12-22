# The AnTT elaborator — specification

For whoever builds or uses it; kept level with the code (`../overview.md` lists what exists).
Nothing here changes what the kernel accepts or what is definitionally equal: all that the elaborator makes reaches the kernel as finished terms and is checked there (`docs/kernel/lowering-contract.md`, `wire.md`), but for what a run takes on trust, which `docs/what-accepted-says.md` lists.
Papers are cited by section: "SS" is Slattery–Sterling, *Bidirectional elaborators à la carte*; "CA" Cockx–Abel, *Elaborating dependent (co)pattern matching*; "GMM" Goguen–McBride–McKinna, *Eliminating dependent pattern matching*; "EZ" Kovács's elaboration-zoo; "DN" Danielsson–Norell, *Parsing mixfix operators*.

**Contents**, one file a chapter:
- [`s1-pipeline.md`](s1-pipeline.md): §1, crates, phases, the prelude, determinism; [`crates.md`](crates.md): the crates one by one
- [`s2-lexing-layout-mixfix.md`](s2-lexing-layout-mixfix.md): §2, tokens, layout, declarations and expressions, operators
- [`s3-scope-and-resolution.md`](s3-scope-and-resolution.md): §3, scopes, a module's table, who may name what
- [`s4-bidirectional-rules.md`](s4-bidirectional-rules.md): §4, the rule of each form, declarations, implicits, instances, tactics, unfolding
- [`s5-metavariables.md`](s5-metavariables.md): §5, blanks, unification, levels, waiting, the horizon, verdicts
- [`matches/`](matches/README.md): clauses and `elim` to eliminators, with a numbering of its own, cited as "matches §N"
- [`s6-derived-definitions.md`](s6-derived-definitions.md): §6.7, what is derived for each data type
- [`s6-what-the-kernel-is-asked.md`](s6-what-the-kernel-is-asked.md): §6.8, the check that each written clause holds
- [`s7-report-and-formatter.md`](s7-report-and-formatter.md): §7, the report, hovers, the formatter; [`messages-as-data.md`](messages-as-data.md) and [`codes/`](codes/README.md): messages as typed values
- [`appendix-grammar-and-names.md`](appendix-grammar-and-names.md): the grammar; generated and reserved names

Section numbers (§2.4, `matches/` §7) are stable, and are what comments in the code cite; rules have numbers of their own (R4.5.11, C5).

## 0. The principles

1. **Forced solutions only.**
   A blank is solved when the constraints leave one candidate; nothing is chosen, defaulted, or put off past the declaration's end; unfolding changes cost, not answers (§5).
2. **What determines an implicit is found at the declaration**, and one that nothing determines is written at its uses (§4.11).
3. **An instance is the one fit in scope** (§4.11a); search is the tactics', when the author calls them (§4.13).
4. **The report is the interface**: one document a run, and holes never block (§7).
5. **Cubical structure is never inferred**, and a face never solves a blank (§4.8, §5.3).
6. **Wait, never retry**: a rule that lacks a type waits before it works, and no check is tried again (§4.5, §5.3; R4.1.13 lists the texts that are read twice).
7. **Nothing is evaluated before its check has held**, and all text that is read reaches the kernel (§5.3; §4.16 has what is not read).

The rules are cooltt-style check and synthesize rules in direct style; commutativity (SS §1.2.5, Lemma 3.19) is the solver's criterion of correctness, and the guarantee of well-typed output is the kernel's check.
The surface language is `docs/surface-syntax.md`'s, and what editors are owed `docs/tooling.md`'s.

**Stability under substitution.**
An elaborated term is stable under substitution, also where a tactic wrote it: that is the kernel's law.
A text that is elaborated again at an instance is promised its verdict and its term for the core forms and for matches (`matches/` §1, Law 2, with the exceptions stated there).
An implicit argument, a blank or an instance argument may be refused at an instance, and is never another term, as long as the candidates of a look-up stay what they were (a split on an instance changes them).
A tactic may refuse at an instance, or find another proof.
