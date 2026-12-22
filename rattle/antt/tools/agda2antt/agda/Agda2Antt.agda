-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- agda2antt, Agda side: render reflected definitions as S-expressions and walk the
-- definition-level dependency closure of a seed list, printing one record per name through
-- debugPrint (verbosity key "agda2antt", level 10). Driven by a generated Dump module; see
-- tools/agda2antt/README.md in antt. Runs inside Agda 2.8.0's type checker (no GHC needed);
-- nothing here is --safe (TERMINATING pragmas on the walker) and nothing here is imported by
-- library code.
-- No OPTIONS pragma: the driver (src/agda.rs) writes this file, as Agda2anttWork/Quote.agda (a name
-- space no library is expected to use), beside its Dump module, and the
-- 'flags:' line of the library they share sets the flags of both.
module Agda2anttWork.Quote where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat using (Nat; zero; suc; _==_; _<_; _-_)
open import Agda.Builtin.List
open import Agda.Builtin.String
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.Char using (Char; primCharEquality)
open import Agda.Builtin.Float using (Float; primShowFloat)
open import Agda.Builtin.Word using (Word64; primWord64ToNat)
open import Agda.Builtin.Sigma
open import Agda.Primitive using (Level; lzero; lsuc)

infixl 1 _>>=_ _>>_
_>>=_ : ∀ {a b} {A : Set a} {B : Set b} → TC A → (A → TC B) → TC B
_>>=_ = bindTC
_>>_ : ∀ {a b} {A : Set a} {B : Set b} → TC A → TC B → TC B
m >> k = bindTC m (λ _ → k)

------------------------------------------------------------------------
-- Output: difference lists of strings, so rendering is linear.

Out : Set
Out = List String → List String

ε : Out
ε k = k

infixr 5 _◇_
_◇_ : Out → Out → Out
(f ◇ g) k = f (g k)

s : String → Out
s x k = x ∷ k

num : Nat → Out
num n = s (primShowNat n)


str : String → Out
str x = s (primShowString x)

-- (tag a b c)
node : String → Out → Out
node t body = s "(" ◇ s t ◇ body ◇ s ")"

sp : Out → Out
sp o = s " " ◇ o

-- A name prints as ["Q.name" i m]: the qualified name and the two words of its NameId, the
-- name's index within its file first and the hash of the file's top-level module name second,
-- because distinct internal names can print alike (every pattern lambda of a module is
-- "M..extendedlambda0" to primShowQName).
qn : Name → Out
qn n = s "[" ◇ s (primShowString (primShowQName n)) ◇ sp (num (primWord64ToNat (fst (primQNameToWord64s n)))) ◇ sp (num (primWord64ToNat (snd (primQNameToWord64s n)))) ◇ s "]"

------------------------------------------------------------------------
-- Rendering reflected syntax.

vis : Visibility → Out
vis visible = s "v"
vis hidden = s "h"
vis instance′ = s "i"

rel : Relevance → Out
rel relevant = s "r"
rel irrelevant = s "i"

qty : Quantity → Out
qty quantity-0 = s "0"
qty quantity-ω = s "w"

ainfo : ArgInfo → Out
ainfo (arg-info v (modality r q)) = vis v ◇ rel r ◇ qty q

rlit : Literal → Out
rlit (nat n) = node "nat" (sp (num n))
rlit (word64 n) = node "w64" (sp (num (primWord64ToNat n)))
rlit (float x) = node "float" (sp (str (primShowFloat x)))
rlit (char c) = node "char" (sp (s (primShowChar c)))
rlit (string x) = node "string" (sp (str x))
rlit (name x) = node "qname" (sp (qn x))
rlit (meta x) = node "lmeta" (sp (str (primShowMeta x)))

mutual
  {-# TERMINATING #-}
  rterm : Term → Out
  rterm (var x args) = node "var" (sp (num x) ◇ rargs args)
  rterm (con c args) = node "con" (sp (qn c) ◇ rargs args)
  rterm (def f args) = node "def" (sp (qn f) ◇ rargs args)
  rterm (lam v (abs x t)) = node "lam" (sp (vis v) ◇ sp (str x) ◇ sp (rterm t))
  rterm (pat-lam cs args) = node "plam" (sp (node "clauses" (rclauses cs)) ◇ rargs args)
  rterm (pi (arg i a) (abs x b)) = node "pi" (sp (ainfo i) ◇ sp (str x) ◇ sp (rterm a) ◇ sp (rterm b))
  rterm (agda-sort so) = node "sort" (sp (rsort so))
  rterm (lit l) = node "lit" (sp (rlit l))
  rterm (meta x args) = node "meta" (sp (str (primShowMeta x)) ◇ rargs args)
  rterm unknown = s "(unknown)"

  rargs : List (Arg Term) → Out
  rargs [] = ε
  rargs (arg i t ∷ as) = sp (node "arg" (sp (ainfo i) ◇ sp (rterm t))) ◇ rargs as

  rsort : Sort → Out
  rsort (set t) = node "set" (sp (rterm t))
  rsort (lit n) = node "slit" (sp (num n))
  rsort (prop t) = node "prop" (sp (rterm t))
  rsort (propLit n) = node "plit" (sp (num n))
  rsort (inf n) = node "inf" (sp (num n))
  rsort unknown = s "(sunknown)"

  rpat : Pattern → Out
  rpat (con c ps) = node "pcon" (sp (qn c) ◇ rpats ps)
  rpat (dot t) = node "pdot" (sp (rterm t))
  rpat (var x) = node "pvar" (sp (num x))
  rpat (lit l) = node "plit" (sp (rlit l))
  rpat (proj f) = node "pproj" (sp (qn f))
  rpat (absurd x) = node "pabsurd" (sp (num x))

  rpats : List (Arg Pattern) → Out
  rpats [] = ε
  rpats (arg i p ∷ ps) = sp (node "arg" (sp (ainfo i) ◇ sp (rpat p))) ◇ rpats ps

  rtel : Telescope → Out
  rtel [] = ε
  rtel ((x , arg i t) ∷ tel) = sp (node "b" (sp (str x) ◇ sp (ainfo i) ◇ sp (rterm t))) ◇ rtel tel

  rclause : Clause → Out
  rclause (clause tel ps t) = node "clause" (sp (node "tel" (rtel tel)) ◇ sp (node "pats" (rpats ps)) ◇ sp (rterm t))
  rclause (absurd-clause tel ps) = node "absurd-clause" (sp (node "tel" (rtel tel)) ◇ sp (node "pats" (rpats ps)))

  rclauses : List Clause → Out
  rclauses [] = ε
  rclauses (c ∷ cs) = sp (rclause c) ◇ rclauses cs

rnames : List Name → Out
rnames [] = ε
rnames (n ∷ ns) = sp (qn n) ◇ rnames ns

rfields : List (Arg Name) → Out
rfields [] = ε
rfields (arg i n ∷ fs) = sp (node "field" (sp (ainfo i) ◇ sp (qn n))) ◇ rfields fs

rdefn : Definition → Out
rdefn (function cs) = node "function" (rclauses cs)
rdefn (data-type pars cs) = node "data" (sp (num pars) ◇ rnames cs)
rdefn (record-type c fs) = node "record" (sp (qn c) ◇ rfields fs)
rdefn (data-cons d q) = node "data-cons" (sp (qn d) ◇ sp (qty q))
rdefn axiom = s "(axiom)"
rdefn prim-fun = s "(prim)"

rassoc : Associativity → Out
rassoc left-assoc = s "left"
rassoc right-assoc = s "right"
rassoc non-assoc = s "non"

rfixity : Fixity → Out
rfixity (fixity a (related x)) = node "fixity" (sp (rassoc a) ◇ sp (str (primShowFloat x)))
rfixity (fixity a unrelated) = node "fixity" (sp (rassoc a) ◇ sp (s "unrelated"))

------------------------------------------------------------------------
-- Collecting the names a definition mentions (heads of def/con, pattern constructors,
-- projections, dotted terms, literals naming things).

mutual
  {-# TERMINATING #-}
  namesT : Term → List Name → List Name
  namesT (var x args) acc = namesA args acc
  namesT (con c args) acc = namesA args (c ∷ acc)
  namesT (def f args) acc = namesA args (f ∷ acc)
  namesT (lam v (abs x t)) acc = namesT t acc
  namesT (pat-lam cs args) acc = namesA args (namesCs cs acc)
  namesT (pi (arg i a) (abs x b)) acc = namesT b (namesT a acc)
  namesT (agda-sort (set t)) acc = namesT t acc
  namesT (agda-sort (prop t)) acc = namesT t acc
  namesT (agda-sort _) acc = acc
  namesT (lit (name x)) acc = x ∷ acc
  namesT (lit _) acc = acc
  namesT (meta x args) acc = namesA args acc
  namesT unknown acc = acc

  namesA : List (Arg Term) → List Name → List Name
  namesA [] acc = acc
  namesA (arg i t ∷ as) acc = namesA as (namesT t acc)

  namesP : Pattern → List Name → List Name
  namesP (con c ps) acc = namesPs ps (c ∷ acc)
  namesP (dot t) acc = namesT t acc
  namesP (proj f) acc = f ∷ acc
  namesP _ acc = acc

  namesPs : List (Arg Pattern) → List Name → List Name
  namesPs [] acc = acc
  namesPs (arg i p ∷ ps) acc = namesPs ps (namesP p acc)

  namesTel : Telescope → List Name → List Name
  namesTel [] acc = acc
  namesTel ((x , arg i t) ∷ tel) acc = namesTel tel (namesT t acc)

  namesCs : List Clause → List Name → List Name
  namesCs [] acc = acc
  namesCs (clause tel ps t ∷ cs) acc = namesCs cs (namesT t (namesPs ps (namesTel tel acc)))
  namesCs (absurd-clause tel ps ∷ cs) acc = namesCs cs (namesPs ps (namesTel tel acc))

appendN : List Name → List Name → List Name
appendN [] ys = ys
appendN (x ∷ xs) ys = x ∷ appendN xs ys

fieldNames : List (Arg Name) → List Name
fieldNames [] = []
fieldNames (arg i n ∷ fs) = n ∷ fieldNames fs

namesD : Definition → List Name
namesD (function cs) = namesCs cs []
namesD (data-type pars cs) = cs
namesD (record-type c fs) = c ∷ fieldNames fs
namesD (data-cons d q) = d ∷ []
namesD _ = []

------------------------------------------------------------------------
-- A set of names as an unbalanced search tree on primQNameLess.

data NameSet : Set where
  leaf : NameSet
  br : NameSet → Name → NameSet → NameSet

member : Name → NameSet → Bool
member n leaf = false
member n (br l m r) with primQNameLess n m | primQNameLess m n
... | true | _ = member n l
... | false | true = member n r
... | false | false = true

insert : Name → NameSet → NameSet
insert n leaf = br leaf n leaf
insert n t@(br l m r) with primQNameLess n m | primQNameLess m n
... | true | _ = br (insert n l) m r
... | false | true = br l m (insert n r)
... | false | false = t

------------------------------------------------------------------------
-- The walk. One record per name:
--   (entry "Q.name" (type T) (defn D) (fixity …)), a function's with (principal …) after the fixity,
-- printed at -v agda2antt:10. Errors from getType/getDefinition on odd names (e.g. pattern
-- synonyms) are caught and reported as (entry "Q.name" (error)).

-- A record is printed as ONE string: the memory a walk needs grows with the number of parts that
-- debugPrint is given. Each pair of neighbors is forced as it is joined. If the joins were left
-- lazy, they would hold every part of a record in memory at once.
joinedInTwos : List String → List String
joinedInTwos [] = []
joinedInTwos (x ∷ []) = x ∷ []
joinedInTwos (x ∷ y ∷ r) = primForce (primStringAppend x y) (λ z → z ∷ joinedInTwos r)

{-# TERMINATING #-}
joined : List String → String
joined [] = ""
joined (x ∷ []) = x
joined xs = joined (joinedInTwos xs)

emit : Out → TC ⊤
emit o = primForce (joined (o [])) (λ text → debugPrint "agda2antt" 10 (strErr text ∷ []))

-- Agda treats some functions like record fields: it leaves the arguments before one principal
-- argument out of their clauses and calls. It elaborates the bare name of such a function, and of
-- no other, to λs over the arguments around a call of the original. In that call the arguments
-- Agda leaves out are 'unknown', and the next one is the principal argument.
orUnknown : Bool → Out → Out
orUnknown true o = o
orUnknown false _ = s "?"

principalAfter : Nat → List (Arg Term) → Out
principalAfter l (arg _ unknown ∷ as) = principalAfter l as
principalAfter l [] = num l
principalAfter l (arg _ (var j []) ∷ _) = orUnknown (j < l) (num (l - suc j))
principalAfter _ _ = s "?"

principalIn : Nat → Term → Out
principalIn l (lam _ (abs _ t)) = principalIn (suc l) t
principalIn zero _ = s "-"
principalIn l (def _ as) = principalAfter l as
principalIn _ _ = s "?"

-- (principal K): the function's K-th argument, from 0, is the principal one; (principal -): none
-- is; (principal ?): Agda did not say. 'workOnTypes' keeps Agda from inlining the function and lets
-- it elaborate an erased name. Elaborating a macro's name would run the macro.
principalOf : Bool → Name → TC Out
principalOf true _ = returnTC (s "-")
principalOf false n =
  catchTC (workOnTypes (onlyReduceDefs [] (reduce (def n []))) >>= λ t → returnTC (principalIn 0 t))
          (returnTC (s "?"))

rprincipal : Definition → Name → TC Out
rprincipal (function _) n =
  isMacro n >>= λ macro? → principalOf macro? n >>= λ k → returnTC (sp (node "principal" (sp k)))
rprincipal _ _ = returnTC ε

dumpOne : Name → TC (List Name)
dumpOne n =
  catchTC
    (getDefinition n >>= λ d →
     getType n >>= λ ty →
     rprincipal d n >>= λ principal →
     emit (node "entry" (sp (qn n) ◇ sp (node "type" (sp (rterm ty))) ◇ sp (rdefn d) ◇ sp (rfixity (primQNameFixity n)) ◇ principal)) >>
     returnTC (appendN (namesD d) (namesT ty [])))
    (emit (node "entry" (sp (qn n) ◇ sp (s "(error)"))) >> returnTC [])

-- 'dumpOne' computes its list only as it is read, and the unread rest keeps the whole definition
-- and type in memory, for every ancestor at once in this depth-first walk. So the unseen names are
-- computed to the end first. 'forced' passes on the list it computed: a new copy would not be.
unseen : NameSet → List Name → List Name
unseen seen [] = []
unseen seen (x ∷ xs) with member x seen
... | true = unseen seen xs
... | false = x ∷ unseen (insert x seen) xs

lengthForcing : List Name → Nat → Nat
lengthForcing [] k = k
lengthForcing (x ∷ xs) k = primForce x (λ _ → lengthForcing xs (suc k))

forced : ∀ {a} {A : Set a} → List Name → (List Name → TC A) → TC A
forced xs k = primForce (lengthForcing xs 0) (λ _ → k xs)

{-# TERMINATING #-}
walk : List Name → NameSet → Nat → TC Nat
walk [] seen k = returnTC k
walk (n ∷ ns) seen k with member n seen
... | true = walk ns seen k
... | false = dumpOne n >>= λ more → forced (unseen seen more) λ more →
              walk (appendN more ns) (insert n seen) (suc k)

-- The walk cut at FILE boundaries (the driver's 'dump --own'): only names of the given files are
-- rendered and followed; a name of another file is dropped and left to that file's own
-- dump. A file is recognized by the SECOND word of a name's id (the first is the name's index
-- in its file): the hash of the top-level module's name, which every name declared in one file
-- shares: its private and where-bound definitions, its with-functions, the names in its nested
-- and anonymous modules and the names that a module application copies into it. 'own' below
-- is the list of those second words for the files that count as the root's.
modOf : Name → Nat
modOf n = primWord64ToNat (snd (primQNameToWord64s n))

-- The built-in equality: a file's hash is a number of twenty digits, and an equality by
-- recursion on 'suc' counts down from it and so does not end in practice.
elemNat : Nat → List Nat → Bool
elemNat n [] = false
elemNat n (m ∷ ms) with n == m
... | true = true
... | false = elemNat n ms

-- Like 'unseen', and also drops each name of a file that is not in 'own'.
ownUnseen : List Nat → NameSet → List Name → List Name
ownUnseen own seen [] = []
ownUnseen own seen (x ∷ xs) with elemNat (modOf x) own
... | false = ownUnseen own seen xs
... | true with member x seen
...   | true = ownUnseen own seen xs
...   | false = x ∷ ownUnseen own (insert x seen) xs

{-# TERMINATING #-}
walkIn : List Nat → List Name → NameSet → Nat → TC Nat
walkIn own [] seen k = returnTC k
walkIn own (n ∷ ns) seen k with member n seen
... | true = walkIn own ns seen k
... | false with elemNat (modOf n) own
...   | false = walkIn own ns (insert n seen) k
...   | true = dumpOne n >>= λ more → forced (ownUnseen own seen more) λ more →
               walkIn own (appendN more ns) (insert n seen) (suc k)

-- Does the first list begin the second?
prefixOf : List Char → List Char → Bool
prefixOf [] _ = true
prefixOf (_ ∷ _) [] = false
prefixOf (c ∷ cs) (d ∷ ds) with primCharEquality c d
... | true = prefixOf cs ds
... | false = false

-- The root's OWN files, as their hashes, each once: an exported name may be another module's,
-- re-exported ('open import X public'); primShowQName prints a name by the module that
-- declares it, so the root's own seeds are those that print with the root's name and a dot in
-- front. A FILE whose name extends the root's (Q.Base under the root Q) then counts as the
-- root's too when the root re-exports it: its definitions are kept here as well as in that
-- file's own dump, and 'emit' keeps one copy. A root none of whose seeds is its own (it only
-- re-exports) has no own file, and its dump holds no definition.
ownMods : List Char → List Name → List Nat → List Nat
ownMods root [] acc = acc
ownMods root (n ∷ ns) acc with prefixOf root (primStringToList (primShowQName n))
... | false = ownMods root ns acc
... | true with elemNat (modOf n) acc
...   | true = ownMods root ns acc
...   | false = ownMods root ns (modOf n ∷ acc)

-- The sampler's entry point (agda.rs 'sample'): the normal form of a closed term, printed as one
-- record (value K T), T rendered like every other term here. The driver evaluates
-- 'value K (TERM)' through the same interaction command as 'go'.
-- Before the value, one record (ctor C D) for each constructor C in it, D its data or record
-- type: a constructor prints under its type's name ("M.D.c") where Agda's source says "M.c",
-- and the reader writes the latter.
ctorOf : Name → TC ⊤
ctorOf c =
  catchTC
    (getDefinition c >>= λ where
      (data-cons d _) → emit (node "ctor" (sp (qn c) ◇ sp (qn d)))
      _ → returnTC tt)
    (returnTC tt)

ctorsOf : List Name → TC ⊤
ctorsOf [] = returnTC tt
ctorsOf (c ∷ cs) = ctorOf c >> ctorsOf cs

macro
  value : Nat → Term → Term → TC ⊤
  value k t hole =
    normalise t >>= λ v →
    ctorsOf (namesT v []) >>
    emit (node "value" (sp (num k) ◇ sp (rterm v))) >>
    unify hole (quoteTerm tt)

-- Entry point: the driver writes  seeds = (quote M.a) ∷ (quote M.b) ∷ … ∷ []  into the generated Dump
-- module and evaluates  go seeds  through the interaction protocol's Cmd_compute_toplevel
-- IgnoreAbstract (agda.rs), so that getDefinition sees abstract and opaque bodies.
macro
  go : List Name → Term → TC ⊤
  go seeds hole =
    emit (s "(begin)") >>
    walk seeds leaf 0 >>= λ k →
    emit (node "end" (sp (num k))) >>
    unify hole (quoteTerm tt)

-- A seed of another file (the root re-exports it) is not rendered here: one record says so,
-- '(elsewhere ["Q.name" I H])', so that the driver can dump that file too: nothing that the
-- root's own definitions mention need lead there.
elsewhere : List Nat → List Name → TC ⊤
elsewhere own [] = returnTC tt
elsewhere own (n ∷ ns) with elemNat (modOf n) own
... | true = elsewhere own ns
... | false = emit (node "elsewhere" (sp (qn n))) >> elsewhere own ns

-- 'go' with the walk cut at the root's own file(s): 'goOwn "M." seeds' (the root's name with
-- its dot).
macro
  goOwn : String → List Name → Term → TC ⊤
  goOwn root seeds hole =
    emit (s "(begin)") >>
    elsewhere (ownMods (primStringToList root) seeds []) seeds >>
    walkIn (ownMods (primStringToList root) seeds []) seeds leaf 0 >>= λ k →
    emit (node "end" (sp (num k))) >>
    unify hole (quoteTerm tt)
