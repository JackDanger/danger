*Part of the AnTT elaborator specification; [`README.md`](README.md) in this directory is the entry and indexes the chapters.*

## Appendix A. Concrete grammar (after layout; `⟨ ;; ⟩` virtual)

A test holds this grammar to the parser: what one accepts the other must too. `crates/antt-elab/tests/the_written_grammar_is_the_parsers.rs` reads this page.

**Tokens** (§2.1). A quoted word is a reserved word, a mark of punctuation, or a name that is a word only where the grammar quotes it (`pattern`, `instance`, `instances`, `syntax`, `←`, `*`, `+`, `⊔`, `≥`); `'0'` and `'1'` are the numerals of that value. `from` is a word, and no `Name`, only where nothing but marks stands before it on its line or in its block, no bracket is open, the line is no further line of an `open` or `from` line, and a `use` follows outside brackets, before any `:`, `=`, `;`, `where`, `mutual`, `open`, `let`, `in` or `do`. `!'x'` says that the next token is not `x`. `⟨`, `;;` and `⟩` open, part and close a layout block (§2.2). The classes: `Name`; `QName`, a dotted name; `Numeral`, one that fits 32 bits; `BigNumeral`, a larger one; `Digits`, a `Numeral` in plain digits; `Text`, a quoted text; `Proj`, `.f` or `.0` with no space before it; `Hole`, `?`, `?name` or a printed blank `?12`; `LevelBlank`, `?ℓ12`; `SyntaxOpen`, `SyntaxBody` and `SyntaxClose`, the three tokens of a use of imported syntax.

**What the rules cannot say.** The parser also refuses these, under the code that is given:

- `space-round-the-dot-of-a-group`: a space before or after the dot of `a.{b}` in a `use` line, or of `f.x` and `f.{x}` in the list of an `open` line.
- `second-module-line`: a second `module` line in a header.
- `hole-given-to-a-module`: a hole among the arguments on a `use` or `from` line.
- `two-dots-beside-more`: `..` behind a module's path in a file with more than `mod`, `use` and `from` lines, or with such a line that gives terms or names a level.
- `no-line-for-a-named-block`: in a named block, a `use` or `from` line that brings syntax, or has a glob or `..`; in `mod _`, such a line if it applies no module.
- `header-line-below-a-declaration`: below the header, a `use` or `from` line that applies no module, stands in no named block and does not begin with the name of one above; but not a `from` line in `mod _`.
- `use-above-its-block`: such a line, where the block of that name stands further down.
- `group-outside-the-header`: a brace right after the dot that ends a binder, `λ x.{…}`.
- `package-elsewhere-in-a-header`: a path that begins with `package.` in the braces of a `use` line, or in the list of a `from` line.
- `hole-in-the-value-of-an-open`: a hole in the expression of an `open` line.
- `comma-after-a-cofibration`: `[ x, ]` where `[ x ]` is a cofibration (§2.3 "Lists").
- `open-not-under-its-field`: an `open` line of a record that does not stand directly under the field that it names.
- Under several codes, a bare `←` used as a `Name` where the parser reads it as the arrow. That is right after a statement's first token or bracket group, elsewhere in the statement's own sequence, second behind a `do` block, and first in a parenthesis (§2.3 "`do`").
- In a cofibration, `∀` used as a `Name` before another name: the parser reads it as the binder.

```
file      ::= ⟨ ⟩ | ⟨ (header ;;)* (header | decl (;; decl)*) ⟩      -- every header line stands above every decl
header    ::= use | 'pub'? 'mod' Name | 'module' (lvls binder* | binder+) | 'mod' Name lvls? binder* 'where' ⟨ ⟩      -- docs/packaging.md §1
use       ::= 'unfoldable'? 'pub'? ('use' tree | 'from' path 'use' ('*' ('as' Name)? | listed) | applied)
applied   ::= 'use' '(' passed ')' (('as' Name)? | '.' '{' (branch (',' branch)* ','?)? '}') | 'use' passed ('as' Name)? | 'from' passed 'use' listed      passed ::= path (items | '..')
listed    ::= (leaf (',' leaf)* ','?)?      leaf ::= !'*' path ('as' Name)? | 'syntax' Name ('as' Name)?      -- `from a.b use c, d` is `use a.b.{c, d}`, and `from a.b use *` is `use a.b.*`
tree      ::= path ('as' Name)? | path '.' '{' (branch (',' branch)* ','?)? '}'      branch ::= tree | 'syntax' Name ('as' Name)?      path ::= QName | Name      -- right behind 'use', in no braces, a path names a module alone, and in braces an item alone; a path written with a bare last name `*`, `a.b.*`, is a glob (one QName token); `syntax` is a word only in braces and in `listed`, and a word with its pair behind it, `quote {◌}`, is that one Name
marks     ::= ('unfoldable'? 'abbrev'? | 'axiom') 'pub'?       pattern ::= 'pattern' 'unfoldable'? 'abbrev'      -- in front of what they mark; a line may be broken behind one, if the next stands further right (§2.2 (2))
decl      ::= local | 'instance' marks sig | (marks | pattern 'pub'?) (sig | Name items? body) | 'pub'? (data | record | ruleset | bundle) | ('unfoldable'? 'abbrev'? | pattern) mutual | modanon | 'pub'? modnamed | unfolding | use      -- a mark on a clause is read and then refused
local     ::= fixity | 'instance'? sig | def | open            -- all that a `where` block takes (no data/record: D3)
unfolding ::= 'unfolding' path+                                -- s4 §4.14: a line of its own. It is read wherever a decl may stand but in a `where` block, and then refused unless it stands directly under a sig, above the first clause, or first in a `mutual` block of functions or a `module _` block
fixity    ::= ('infix' | 'infixl' | 'infixr') Numeral Name+
sig       ::= Name lvls? ':' expr                              lvls ::= '{' ((!'≥' Name | '(' least ')')+ | !'≥' least) '}'      least ::= Name '≥' level        -- a definition's level parameters follow its name, before the colon: `f {ℓ} : T`, `f {ℓ ℓ'} : {A : Type ℓ} … → T`, as on data/record/module heads (no ':' or '=' inside, and the colon right after, distinguish lvls from a clause's `{x = p}` pattern)
def       ::= (!'record' items | values items?) body           body ::= '=' expr ('where' ⟨ local (;; local)* ⟩)?      -- the items are resolved by §2.4; their head after resolution must be the preceding sig's name
data      ::= 'data' Name lvls? binder* ':' expr 'where' ⟨ (con (;; con)*)? ⟩
con       ::= Name+ ':' expr | fixity                          -- several names share a type ("true false : Bool")
record    ::= 'record' Name lvls? binder* ':' expr 'where' ⟨ (fld (;; fld)*)? ⟩  -- fields optional (a unit type)
fld       ::= 'pub'? (typed | 'open' label 'use' ('*' | fields | unbraced)) | fixity      typed ::= label ('as' Name)? ':' expr      label ::= Name | Digits
mutual    ::= 'mutual' ⟨ decl (;; decl)* ⟩
modanon   ::= ('module' | 'mod') '_' lvls? binder* 'where' ⟨ (decl (;; decl)*)? ⟩
modnamed  ::= 'mod' Name lvls? (binder* | (Name | '{' !'≥' Name '}' | '⦃' Name '⦄')+) 'where' ⟨ decl (;; decl)* ⟩
open      ::= 'open' expr 'use' (fields | unbraced)            -- surface-syntax.md §2.2 "record": one record VALUE's fields; a variable or definition with `.f` projections makes no definition
bundle    ::= 'unfolding' Name '=' (path | '(' path (',' path)* ','? ')')      -- s4 §4.14, R4.14.9; at the top level of a file or of a `module _` block
ruleset   ::= ('ruleset' | 'instances') Name '=' atom          -- `instances` is a word in this place alone, before a name or parentheses that end the declaration, and not under the signature of a function whose clause it may be (s4 §4.11a); s4 §4.13 "Named sets": read as the list of a tactic's call, `(e , ← e')`, then each entry must be a definition's, a constructor's or a set's own name; at the top level of a file or of a `module _` block
fields    ::= '{' field (',' field)* ','? '}'                  field ::= opened | label '.' (field | fields)      unbraced ::= !'*' field (',' !'*' field)* ','?      -- no glob
opened    ::= label ('as' Name)?                               -- with no 'as', a numbered field `0` is opened as `«0»`
binder    ::= '(' var+ ':' expr ')' | '{' var+ ':' expr '}' | '⦃' Name+ ':' expr '⦄' | '[' cof ']'      var ::= Name | '_'      -- `(p : [ φ ])` is read and then refused: a proof is never named (s4 §4.4 (ii))
expr      ::= ((binder+ | closed+ | begun) '→')* (tail | items | closed+ tail | begun (tail | coerce)?)      begun ::= closed+ (do Name closed*)+      -- `→` is right-associative; `(i j : 𝕀) → A sys`, with dimensions alone and a restriction last, is Ext; the items are resolved by §2.4
tail      ::= 'λ' lbind+ '.' expr | let 'in' expr | 'unfold' path+ 'in' expr | do      let ::= 'let' ('instance'? Name | tuple | values) (':' expr)? '=' expr      -- §2.3 "What may end a sequence": to §2.4 a tail is an atom; `unfold`: s4 §4.15, the names are held to what an `unfolding` line's are
do        ::= 'do' ⟨ (stmt (;; | ';'))* expr ⟩                 stmt ::= bind '←' expr | let | expr      -- §2.3 "`do`"; the ';' is none of a record's (§2.2 (6))
lbind     ::= bind | '(' var var+ ':' expr ')'
bind      ::= var | '{' Name ('=' Name)? '}' | '⦃' Name ('=' Name)? '⦄' | '(' (var | tuple | values) ':' expr ')' | tuple | values      -- a tuple and a record's values are patterns here: every pattern is read as an expr and reinterpreted (§2.3)
items     ::= closed+ | closed* coerce                         coerce ::= coe (tail | coerce)      coe ::= ('coe' | 'fcoe' | 'tcoe') atom atom line      -- coerce: a coercion whose last argument is a tail
closed    ::= atom | '{' Name '=' expr '}' | '⦃' Name ('=' expr)? '⦄' | '{' level (',' level)* ','? '}' | '×' | '(' var+ ':' expr ')' '×'      -- `×` and the binder `(x : A) ×` are resolved by §2.4 at infixr 2 / prefix 2; a `sys` after the first item is postfix restriction; `{x}` and `⦃x⦄` are patterns too
atom      ::= path | Numeral | BigNumeral | Text | '_' | hole | paren | SyntaxOpen SyntaxBody SyntaxClose Proj* | '[' cof ']' | list | sys
            | values | 'record' '{' typed (';' typed)* ';'? '}'      -- a record's value; a record type with no name. 'record' '{' '}' is both: the type that is expected tells
            | 'record' (path | hole | '_' | paren) anew        -- that value, with these fields given anew
            | 'Type' latom | '𝕀' | '𝔽'                         -- Type takes a level ATOM: Type 0, Type ℓ, Type (ℓ ⊔ ℓ')
            | coe atom | 'hcom' atom atom cap tubes | 'com' atom atom line cap tubes | 'elim' ((head | list) ('as' head+)?)? cases
head      ::= !'[' atom                                        cap ::= head | '[' cof ']' | list      hole ::= Hole | '{!' expr? '!}'
paren     ::= ('(' '←'? expr ')' | tuple) Proj* | '(' cof ')'  tuple ::= '(' expr (',' expr)+ ','? ')'      -- '(' '←' expr ')': a nested action of a `do` statement, or a tactic's list of one marked entry (§2.3 "`do`")
values    ::= 'record' (given | rest)      rest ::= '{' (label '=' expr ';')* '..' ';'? '}'      -- `..` in a pattern alone
                                            given ::= '{' (label '=' expr (';' label '=' expr)* ';'?)? '}'
anew      ::= '{' ((label | QName) '=' expr (';' (label | QName) '=' expr)* ';'?)? '}'      -- `f.g = e` gives a field of the field `f`
list      ::= '[' expr (',' expr)* ','? ']'                    -- §2.3 "Lists": `[ x ]` is a binder where one can stand, and else a list
line      ::= '(' var '.' expr ')'
sys       ::= '[' ('|'? face ('|' face)*)? ']'    face ::= cof '↦' expr       tubes ::= '[' ('|'? tube ('|' tube)*)? ']'    tube ::= cof '↦' var '.' expr
cases     ::= '[' ('|'? case ('|' case)*)? ']'                 case ::= items '↦' expr     -- the items resolve to  c pat* dim*  or, after the first case, to a catch-all;  '[ ]' spaced ('[]' is a name)
cof       ::= cof sign cof | sign Name '.' cof | dim '=' dim | '(' cof ')' | Name     dim ::= '0' | '1' | Name     sign ::= Name | QName   -- a sign is to mean Prim.Cof's ∧, ∨ or ∀; ∧ tighter than ∨, both right-assoc; ∀ i. extends as far right as it can
level     ::= latom | level '+' Numeral | level '⊔' level            latom ::= Numeral | !'+' !'⊔' Name | '_' | LevelBlank | '(' level ')'
```

## Appendix B. Generated and reserved names

A name is a list of segments, and a segment is a user's or one that AnTT made (`antt_text::names::Made`). A user's is printed bare. One that AnTT made begins with `@`, which no name holds, escaped or not, and the lexer refuses it in a text:

| segment | what the name is |
|---|---|
| `f.@3` | an auxiliary definition: what a block's members share, or a large solution (§5.9) |
| `f.@call-1` | a large term that a tactic's call gave in a clause of `f` |
| `f.@where.g` | `g`, lifted from `f`'s `where` block; nested, `f.@where.g.@where.h` (§4.12) |
| `f.@where.g.@again-2` | a second `g`, of another clause |
| `f.@unfolding` | the definition that holds the body of an `f` that is abstract or unfolds something (§4.14) |
| `@{f}`, `@{even,odd}` | behind the module's name: the proposition symbol of an abstract `f`, or of a `mutual` block of functions (§4.14) |
| `x.@unfold-1` | the constant of an `unfold … in` (§4.15) |
| `h.@abbrev` | the twin of an `abbrev` in a block |
| `x.@generated` | a declaration under a name generated to declare by, among them `module.@generated`, which takes the parameters of a `module` line, the definition that lists the arguments of a `use` line (after its first name), and the definition that an `open` makes of a value that is a term (`◌⋆◌.@generated`, after the first opened name; a file's next under that name is `◌⋆◌2.@generated`; in a `where` block it is `f.@where.opened.@generated`) |
| `f.@clauses` | the equations of those clauses of `f` that call a function of its block (`matches/` §13) |
| `Y.@belows` | the record of a `mutual` signature's `Below`s (§6.7) |
| `f.@elim` | the variable to which a compiled function's eliminator is bound (`matches/` §9.8a) |
| `@passing-0` | reserved; no run makes it |

What a named block `X` declares is `X.f`, and these names go on from that: `X.f.@where.g`, `@{X.f}`, `X.module.@generated`.

Generated, and not to be declared by users (where a constructor has such a name, the definition's is primed, `X.below'`, `X.ap'_c`: §6.7): `R.f` — the projection function of field `f` of record `R` (this one *is* writable as a reference, `surface-syntax.md` §2.2); `X.NoConfusion`, `X.no_confusion`, `X.diag`, `X.set_by_fields`, `X.discrete_by_fields`, `X.ap_c` (per constructor `c`), `X.tail_c_d` (per constructor `c` and dependent field position `d` with two or more fields after it — `d` the 0-based position, after the LAST `_` since a constructor's name may have its own), and `X.Below`, `X.below`, `X.rec_below` — §6.7, per qualifying sort (these too are writable as *references*, like `R.f` — as built; and as references they take `X`'s parameters as `X` does — the enclosing `module _` blocks' silently from inside those blocks, `X`'s implicit parameters implicitly, §4.2 — as built); `Prim.Id`, `Prim.refl`, `Prim.J`, `Prim.J'` (the symmetric eliminator), `Prim.tr`, `Prim.Unit`, `Prim.tt`.
A binder that the text did not name is shown in a goal under the name that its type gives it, primed if that is taken, and marked `(not in scope)`; a constructor's field with no name there is shown so as `x` where the goal names it, and a part of a tuple pattern always; any other binder with none is `_`, unmarked.
