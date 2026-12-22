-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Each unit runs long enough to be lowered (docs/kernel/judge.md). Over the items above the first unit and its own, `yes` is admitted and `no` refused.
-- `native` binds the sort of the extension nat, or its operation of that number. No unit opens their seals.

data B : Type 0 where
  tt : B
  ff : B

data N : Type 0 where
  zero : N
  suc : N → N

data O : Type 0 where
  lt : O
  eq : O
  gt : O

data Bx (A : Type 0) : Type 0 where
  bx : A → Bx A

data L : Type 0 where
  nil : L
  cons : L → L

native N

symbol υn

symbol υa

sealed plus : Sub (N → N → N) [Υ υn ↦ λ a b. a]

native plus 0

sealed times : Sub (N → N → N) [Υ υn ↦ λ a b. a]

native times 1

sealed minus : Sub (N → N → N) [Υ υn ↦ λ a b. a]

native minus 2

sealed div : Sub (N → N → N) [Υ υn ↦ λ a b. a]

native div 3

sealed mod : Sub (N → N → N) [Υ υn ↦ λ a b. a]

native mod 4

sealed compare : Sub (N → N → O) [Υ υn ↦ λ a b. lt]

native compare 5

U : Type 0
U = {}

idb : B → B
idb = λ x. x

not : B → B
not = λ b. elim B {0} (λ _. B) ff tt b

-- What f came to at one level is not its value at another.

f {α} : N → {T : Type (α + 1)}
f = λ n. elim N {α + 2} (λ _. {T : Type (α + 1)}) (record {T = Type α}) (λ _ r. r) (elim B {0} (λ _. N) n (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus n n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) tt)

r0 : N → N → Type 1
r0 = λ x n. elim N {2} (λ _. Type 1) (f {0} x).T (λ _ r. r) n

r1 : N → N → Type 2
r1 = λ x n. elim N {3} (λ _. Type 2) (f {1} x).T (λ _ r. r) n

yes : r0 (\nat 100) (\nat 7000) × (r1 (\nat 90) (\nat 7000) × r1 (\nat 100) (\nat 7001))
yes = record {0 = B; 1 = record {0 = Type 0; 1 = Type 0}}

no : r0 (\nat 100) (\nat 7000) × (r1 (\nat 90) (\nat 7000) × r1 (\nat 100) (\nat 7001))
no = record {0 = B; 1 = record {0 = Type 0; 1 = B}}

-- What f came to under the symbol is not its value off it.

sealed c : Sub {b : B} [Υ υa ↦ record {b = tt}]

f : N → {b : B}
f = λ n. elim N {0} (λ _. {b : B}) c (λ _ r. r) (elim B {0} (λ _. N) n (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus n n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) tt)

run : N → N → B
run = λ x n. elim N {0} (λ _. B) (f x).b (λ _ r. r) n

yes : Path B (run (\nat 100) (\nat 7000)) c.b
yes = let h : [Υ υa] → Path B (run (\nat 100) (\nat 7000)) tt = λ [Υ υa]. ⟨_⟩ tt in let g : Path B c.b (run (\nat 90) (\nat 7000)) = ⟨_⟩ c.b in ⟨_⟩ c.b

no : Path B (run (\nat 100) (\nat 7000)) tt
no = let h : [Υ υa] → Path B (run (\nat 100) (\nat 7000)) tt = λ [Υ υa]. ⟨_⟩ tt in let g : Path B c.b (run (\nat 90) (\nat 7000)) = ⟨_⟩ c.b in ⟨_⟩ tt

-- What f came to is not the value of g.

f : N → {b : B}
f = λ n. elim N {0} (λ _. {b : B}) (record {b = tt}) (λ _ r. r) (elim B {0} (λ _. N) n (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus n n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) tt)

g : N → {b : B}
g = λ n. elim N {0} (λ _. {b : B}) (record {b = ff}) (λ _ r. r) (elim B {0} (λ _. N) n (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus n n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) tt)

r0 : N → N → B
r0 = λ x n. elim N {0} (λ _. B) (f x).b (λ _ r. r) n

r1 : N → N → B
r1 = λ x n. elim N {0} (λ _. B) (g x).b (λ _ r. r) n

yes : Path B (r0 (\nat 100) (\nat 7000)) tt × (Path B (r1 (\nat 90) (\nat 7000)) ff × Path B (r1 (\nat 100) (\nat 7000)) ff)
yes = record {0 = ⟨_⟩ tt; 1 = record {0 = ⟨_⟩ ff; 1 = ⟨_⟩ ff}}

no : Path B (r0 (\nat 100) (\nat 7000)) tt × (Path B (r1 (\nat 90) (\nat 7000)) ff × Path B (r1 (\nat 100) (\nat 7000)) tt)
no = record {0 = ⟨_⟩ tt; 1 = record {0 = ⟨_⟩ ff; 1 = ⟨_⟩ tt}}

-- A closure that names a sealed constant changes under the symbol, also where code holds it as a constant.

sealed c : Sub B [Υ υa ↦ tt]

axiom k : B → B → B

mk : B → Bx (B → B)
mk = λ a. bx (λ y. elim B {0} (λ _. B) c a a)

run : (x : B) → N → Bx (B → B)
run = λ x n. elim N {0} (λ _. Bx (B → B)) (elim B {0} (λ _. Bx (B → B)) (mk tt) (mk ff) x) (λ _ r. r) n

yes : [Υ υa] → U
yes = let v : Bx (B → B) = run tt (\nat 7000) in let p : Path (Bx (B → B)) v (bx (λ y. c)) = ⟨_⟩ bx (λ y. c) in let h : [Υ υa] → Path B (elim Bx {0} (B → B) (λ _. B) (λ g. g ff) v) tt = λ [Υ υa]. ⟨_⟩ tt in λ [Υ υa]. record {}

no : [Υ υa] → U
no = let v : Bx (B → B) = run tt (\nat 7000) in let p : Path (Bx (B → B)) v (bx (λ y. c)) = ⟨_⟩ bx (λ y. c) in let h : [Υ υa] → Path B (elim Bx {0} (B → B) (λ _. B) (λ g. g ff) v) ff = λ [Υ υa]. ⟨_⟩ ff in λ [Υ υa]. record {}

-- The same of a closure over a slot.

sealed c : Sub B [Υ υa ↦ tt]

run : (x : B) → N → Bx (B → B)
run = λ x n. elim N {0} (λ _. Bx (B → B)) (bx (λ y. elim B {0} (λ _. B) c x x)) (λ _ r. r) n

yes : [Υ υa] → U
yes = let v : Bx (B → B) = run tt (\nat 7000) in let p : Path (Bx (B → B)) v (bx (λ y. c)) = ⟨_⟩ bx (λ y. c) in let h : [Υ υa] → Path B (elim Bx {0} (B → B) (λ _. B) (λ g. g ff) v) tt = λ [Υ υa]. ⟨_⟩ tt in λ [Υ υa]. record {}

no : [Υ υa] → U
no = let v : Bx (B → B) = run tt (\nat 7000) in let p : Path (Bx (B → B)) v (bx (λ y. c)) = ⟨_⟩ bx (λ y. c) in let h : [Υ υa] → Path B (elim Bx {0} (B → B) (λ _. B) (λ g. g ff) v) ff = λ [Υ υa]. ⟨_⟩ ff in λ [Υ υa]. record {}

-- The same of an argument that waits.

sealed c : Sub B [Υ υa ↦ tt]

run : (g : B → B) → N → Bx B
run = λ g n. elim N {0} (λ _. Bx B) (bx (g c)) (λ _ r. r) n

yes : [Υ υa] → U
yes = let v : Bx B = run (λ z. z) (\nat 7000) in let p : Path U (elim Bx {0} B (λ _. U) (λ _. record {}) v) (record {}) = ⟨_⟩ record {} in let o : Path B (elim Bx {0} B (λ _. B) (λ _. tt) v) tt = ⟨_⟩ tt in let h : [Υ υa] → Path (Bx B) v (bx tt) = λ [Υ υa]. ⟨_⟩ bx tt in λ [Υ υa]. record {}

no : [Υ υa] → U
no = let v : Bx B = run (λ z. z) (\nat 7000) in let p : Path U (elim Bx {0} B (λ _. U) (λ _. record {}) v) (record {}) = ⟨_⟩ record {} in let o : Path B (elim Bx {0} B (λ _. B) (λ _. tt) v) tt = ⟨_⟩ tt in let h : [Υ υa] → Path (Bx B) v (bx ff) = λ [Υ υa]. ⟨_⟩ bx ff in λ [Υ υa]. record {}

-- One text reads the field b of two record types, where it has two places.

many : (A : Type 0) → (A → B) → (N → A) → N → B
many = λ A g r n. elim N {0} (λ _. B) (g (r n)) (λ m h. elim B {0} (λ _. B) h h (g (r m))) n

mk : N → B
mk = λ n. elim N {0} (λ _. B) tt (λ _ _. tt) n

yes : Path B (many {a : N; b : B} (λ r. r.b) (λ n. record {a = n; b = mk n}) (\nat 5000)) tt × Path B (many {b : B; a : B} (λ r. r.b) (λ n. record {b = ff; a = mk n}) (\nat 10)) ff
yes = record {0 = ⟨_⟩ tt; 1 = ⟨_⟩ ff}

no : Path B (many {a : N; b : B} (λ r. r.b) (λ n. record {a = n; b = mk n}) (\nat 5000)) tt × Path B (many {b : B; a : B} (λ r. r.b) (λ n. record {b = ff; a = mk n}) (\nat 10)) tt
no = record {0 = ⟨_⟩ tt; 1 = ⟨_⟩ tt}

-- The place of a field may be past 255.

R : Type 0
R = {g0 : B; g1 : B; g2 : B; g3 : B; g4 : B; g5 : B; g6 : B; g7 : B; g8 : B; g9 : B; g10 : B; g11 : B; g12 : B; g13 : B; g14 : B; g15 : B; g16 : B; g17 : B; g18 : B; g19 : B; g20 : B; g21 : B; g22 : B; g23 : B; g24 : B; g25 : B; g26 : B; g27 : B; g28 : B; g29 : B; g30 : B; g31 : B; g32 : B; g33 : B; g34 : B; g35 : B; g36 : B; g37 : B; g38 : B; g39 : B; g40 : B; g41 : B; g42 : B; g43 : B; g44 : B; g45 : B; g46 : B; g47 : B; g48 : B; g49 : B; g50 : B; g51 : B; g52 : B; g53 : B; g54 : B; g55 : B; g56 : B; g57 : B; g58 : B; g59 : B; g60 : B; g61 : B; g62 : B; g63 : B; g64 : B; g65 : B; g66 : B; g67 : B; g68 : B; g69 : B; g70 : B; g71 : B; g72 : B; g73 : B; g74 : B; g75 : B; g76 : B; g77 : B; g78 : B; g79 : B; g80 : B; g81 : B; g82 : B; g83 : B; g84 : B; g85 : B; g86 : B; g87 : B; g88 : B; g89 : B; g90 : B; g91 : B; g92 : B; g93 : B; g94 : B; g95 : B; g96 : B; g97 : B; g98 : B; g99 : B; g100 : B; g101 : B; g102 : B; g103 : B; g104 : B; g105 : B; g106 : B; g107 : B; g108 : B; g109 : B; g110 : B; g111 : B; g112 : B; g113 : B; g114 : B; g115 : B; g116 : B; g117 : B; g118 : B; g119 : B; g120 : B; g121 : B; g122 : B; g123 : B; g124 : B; g125 : B; g126 : B; g127 : B; g128 : B; g129 : B; g130 : B; g131 : B; g132 : B; g133 : B; g134 : B; g135 : B; g136 : B; g137 : B; g138 : B; g139 : B; g140 : B; g141 : B; g142 : B; g143 : B; g144 : B; g145 : B; g146 : B; g147 : B; g148 : B; g149 : B; g150 : B; g151 : B; g152 : B; g153 : B; g154 : B; g155 : B; g156 : B; g157 : B; g158 : B; g159 : B; g160 : B; g161 : B; g162 : B; g163 : B; g164 : B; g165 : B; g166 : B; g167 : B; g168 : B; g169 : B; g170 : B; g171 : B; g172 : B; g173 : B; g174 : B; g175 : B; g176 : B; g177 : B; g178 : B; g179 : B; g180 : B; g181 : B; g182 : B; g183 : B; g184 : B; g185 : B; g186 : B; g187 : B; g188 : B; g189 : B; g190 : B; g191 : B; g192 : B; g193 : B; g194 : B; g195 : B; g196 : B; g197 : B; g198 : B; g199 : B; g200 : B; g201 : B; g202 : B; g203 : B; g204 : B; g205 : B; g206 : B; g207 : B; g208 : B; g209 : B; g210 : B; g211 : B; g212 : B; g213 : B; g214 : B; g215 : B; g216 : B; g217 : B; g218 : B; g219 : B; g220 : B; g221 : B; g222 : B; g223 : B; g224 : B; g225 : B; g226 : B; g227 : B; g228 : B; g229 : B; g230 : B; g231 : B; g232 : B; g233 : B; g234 : B; g235 : B; g236 : B; g237 : B; g238 : B; g239 : B; g240 : B; g241 : B; g242 : B; g243 : B; g244 : B; g245 : B; g246 : B; g247 : B; g248 : B; g249 : B; g250 : B; g251 : B; g252 : B; g253 : B; g254 : B; g255 : B; g256 : B; g257 : B; g258 : B; g259 : B; last : B}

get : R → N → B
get = λ r n. elim N {0} (λ _. B) r.last (λ _ _. r.last) (elim B {0} (λ _. N) n (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus n n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) tt)

run : R → N → N → N → B
run = λ x s u n. elim N {0} (λ _. B) (elim B {0} (λ _. B) (get x u) (get x u) (get x s)) (λ _ r. r) n

yes : Path B (run (record {g0 = tt; g1 = tt; g2 = tt; g3 = tt; g4 = tt; g5 = tt; g6 = tt; g7 = tt; g8 = tt; g9 = tt; g10 = tt; g11 = tt; g12 = tt; g13 = tt; g14 = tt; g15 = tt; g16 = tt; g17 = tt; g18 = tt; g19 = tt; g20 = tt; g21 = tt; g22 = tt; g23 = tt; g24 = tt; g25 = tt; g26 = tt; g27 = tt; g28 = tt; g29 = tt; g30 = tt; g31 = tt; g32 = tt; g33 = tt; g34 = tt; g35 = tt; g36 = tt; g37 = tt; g38 = tt; g39 = tt; g40 = tt; g41 = tt; g42 = tt; g43 = tt; g44 = tt; g45 = tt; g46 = tt; g47 = tt; g48 = tt; g49 = tt; g50 = tt; g51 = tt; g52 = tt; g53 = tt; g54 = tt; g55 = tt; g56 = tt; g57 = tt; g58 = tt; g59 = tt; g60 = tt; g61 = tt; g62 = tt; g63 = tt; g64 = tt; g65 = tt; g66 = tt; g67 = tt; g68 = tt; g69 = tt; g70 = tt; g71 = tt; g72 = tt; g73 = tt; g74 = tt; g75 = tt; g76 = tt; g77 = tt; g78 = tt; g79 = tt; g80 = tt; g81 = tt; g82 = tt; g83 = tt; g84 = tt; g85 = tt; g86 = tt; g87 = tt; g88 = tt; g89 = tt; g90 = tt; g91 = tt; g92 = tt; g93 = tt; g94 = tt; g95 = tt; g96 = tt; g97 = tt; g98 = tt; g99 = tt; g100 = tt; g101 = tt; g102 = tt; g103 = tt; g104 = tt; g105 = tt; g106 = tt; g107 = tt; g108 = tt; g109 = tt; g110 = tt; g111 = tt; g112 = tt; g113 = tt; g114 = tt; g115 = tt; g116 = tt; g117 = tt; g118 = tt; g119 = tt; g120 = tt; g121 = tt; g122 = tt; g123 = tt; g124 = tt; g125 = tt; g126 = tt; g127 = tt; g128 = tt; g129 = tt; g130 = tt; g131 = tt; g132 = tt; g133 = tt; g134 = tt; g135 = tt; g136 = tt; g137 = tt; g138 = tt; g139 = tt; g140 = tt; g141 = tt; g142 = tt; g143 = tt; g144 = tt; g145 = tt; g146 = tt; g147 = tt; g148 = tt; g149 = tt; g150 = tt; g151 = tt; g152 = tt; g153 = tt; g154 = tt; g155 = tt; g156 = tt; g157 = tt; g158 = tt; g159 = tt; g160 = tt; g161 = tt; g162 = tt; g163 = tt; g164 = tt; g165 = tt; g166 = tt; g167 = tt; g168 = tt; g169 = tt; g170 = tt; g171 = tt; g172 = tt; g173 = tt; g174 = tt; g175 = tt; g176 = tt; g177 = tt; g178 = tt; g179 = tt; g180 = tt; g181 = tt; g182 = tt; g183 = tt; g184 = tt; g185 = tt; g186 = tt; g187 = tt; g188 = tt; g189 = tt; g190 = tt; g191 = tt; g192 = tt; g193 = tt; g194 = tt; g195 = tt; g196 = tt; g197 = tt; g198 = tt; g199 = tt; g200 = tt; g201 = tt; g202 = tt; g203 = tt; g204 = tt; g205 = tt; g206 = tt; g207 = tt; g208 = tt; g209 = tt; g210 = tt; g211 = tt; g212 = tt; g213 = tt; g214 = tt; g215 = tt; g216 = tt; g217 = tt; g218 = tt; g219 = tt; g220 = tt; g221 = tt; g222 = tt; g223 = tt; g224 = tt; g225 = tt; g226 = tt; g227 = tt; g228 = tt; g229 = tt; g230 = tt; g231 = tt; g232 = tt; g233 = tt; g234 = tt; g235 = tt; g236 = tt; g237 = tt; g238 = tt; g239 = tt; g240 = tt; g241 = tt; g242 = tt; g243 = tt; g244 = tt; g245 = tt; g246 = tt; g247 = tt; g248 = tt; g249 = tt; g250 = tt; g251 = tt; g252 = tt; g253 = tt; g254 = tt; g255 = tt; g256 = tt; g257 = tt; g258 = tt; g259 = tt; last = ff}) (\nat 1) (\nat 2) (\nat 7000)) ff
yes = ⟨_⟩ ff

no : Path B (run (record {g0 = tt; g1 = tt; g2 = tt; g3 = tt; g4 = tt; g5 = tt; g6 = tt; g7 = tt; g8 = tt; g9 = tt; g10 = tt; g11 = tt; g12 = tt; g13 = tt; g14 = tt; g15 = tt; g16 = tt; g17 = tt; g18 = tt; g19 = tt; g20 = tt; g21 = tt; g22 = tt; g23 = tt; g24 = tt; g25 = tt; g26 = tt; g27 = tt; g28 = tt; g29 = tt; g30 = tt; g31 = tt; g32 = tt; g33 = tt; g34 = tt; g35 = tt; g36 = tt; g37 = tt; g38 = tt; g39 = tt; g40 = tt; g41 = tt; g42 = tt; g43 = tt; g44 = tt; g45 = tt; g46 = tt; g47 = tt; g48 = tt; g49 = tt; g50 = tt; g51 = tt; g52 = tt; g53 = tt; g54 = tt; g55 = tt; g56 = tt; g57 = tt; g58 = tt; g59 = tt; g60 = tt; g61 = tt; g62 = tt; g63 = tt; g64 = tt; g65 = tt; g66 = tt; g67 = tt; g68 = tt; g69 = tt; g70 = tt; g71 = tt; g72 = tt; g73 = tt; g74 = tt; g75 = tt; g76 = tt; g77 = tt; g78 = tt; g79 = tt; g80 = tt; g81 = tt; g82 = tt; g83 = tt; g84 = tt; g85 = tt; g86 = tt; g87 = tt; g88 = tt; g89 = tt; g90 = tt; g91 = tt; g92 = tt; g93 = tt; g94 = tt; g95 = tt; g96 = tt; g97 = tt; g98 = tt; g99 = tt; g100 = tt; g101 = tt; g102 = tt; g103 = tt; g104 = tt; g105 = tt; g106 = tt; g107 = tt; g108 = tt; g109 = tt; g110 = tt; g111 = tt; g112 = tt; g113 = tt; g114 = tt; g115 = tt; g116 = tt; g117 = tt; g118 = tt; g119 = tt; g120 = tt; g121 = tt; g122 = tt; g123 = tt; g124 = tt; g125 = tt; g126 = tt; g127 = tt; g128 = tt; g129 = tt; g130 = tt; g131 = tt; g132 = tt; g133 = tt; g134 = tt; g135 = tt; g136 = tt; g137 = tt; g138 = tt; g139 = tt; g140 = tt; g141 = tt; g142 = tt; g143 = tt; g144 = tt; g145 = tt; g146 = tt; g147 = tt; g148 = tt; g149 = tt; g150 = tt; g151 = tt; g152 = tt; g153 = tt; g154 = tt; g155 = tt; g156 = tt; g157 = tt; g158 = tt; g159 = tt; g160 = tt; g161 = tt; g162 = tt; g163 = tt; g164 = tt; g165 = tt; g166 = tt; g167 = tt; g168 = tt; g169 = tt; g170 = tt; g171 = tt; g172 = tt; g173 = tt; g174 = tt; g175 = tt; g176 = tt; g177 = tt; g178 = tt; g179 = tt; g180 = tt; g181 = tt; g182 = tt; g183 = tt; g184 = tt; g185 = tt; g186 = tt; g187 = tt; g188 = tt; g189 = tt; g190 = tt; g191 = tt; g192 = tt; g193 = tt; g194 = tt; g195 = tt; g196 = tt; g197 = tt; g198 = tt; g199 = tt; g200 = tt; g201 = tt; g202 = tt; g203 = tt; g204 = tt; g205 = tt; g206 = tt; g207 = tt; g208 = tt; g209 = tt; g210 = tt; g211 = tt; g212 = tt; g213 = tt; g214 = tt; g215 = tt; g216 = tt; g217 = tt; g218 = tt; g219 = tt; g220 = tt; g221 = tt; g222 = tt; g223 = tt; g224 = tt; g225 = tt; g226 = tt; g227 = tt; g228 = tt; g229 = tt; g230 = tt; g231 = tt; g232 = tt; g233 = tt; g234 = tt; g235 = tt; g236 = tt; g237 = tt; g238 = tt; g239 = tt; g240 = tt; g241 = tt; g242 = tt; g243 = tt; g244 = tt; g245 = tt; g246 = tt; g247 = tt; g248 = tt; g249 = tt; g250 = tt; g251 = tt; g252 = tt; g253 = tt; g254 = tt; g255 = tt; g256 = tt; g257 = tt; g258 = tt; g259 = tt; last = ff}) (\nat 1) (\nat 2) (\nat 7000)) tt
no = ⟨_⟩ tt

-- A hypothesis at a variable is the eliminator of its field's sort.

data X | Y : Type 0 where
  x0 : X
  y0 : Y
  ys : Y → Y

run : (y : Y) → N → L
run = λ y n. elim N {0} (λ _. L) (elim Y {0} (λ _. L → L) (λ _. L → L) (λ a. a) (λ a. cons a) (λ _ r a. r (r a)) (ys (ys y)) nil) (λ _ r. r) n

yes : (y : Y) → Path L (run y (\nat 7000)) (elim Y {0} (λ _. L → L) (λ _. L → L) (λ a. a) (λ a. cons a) (λ _ r a. r (r a)) y (elim Y {0} (λ _. L → L) (λ _. L → L) (λ a. a) (λ a. cons a) (λ _ r a. r (r a)) y (elim Y {0} (λ _. L → L) (λ _. L → L) (λ a. a) (λ a. cons a) (λ _ r a. r (r a)) y (elim Y {0} (λ _. L → L) (λ _. L → L) (λ a. a) (λ a. cons a) (λ _ r a. r (r a)) y nil))))
yes = λ y. ⟨_⟩ run y (\nat 7000)

no : (y : Y) → Path L (run y (\nat 7000)) (elim Y {0} (λ _. L → L) (λ _. L → L) (λ a. a) (λ a. cons a) (λ _ r a. r (r a)) y (elim Y {0} (λ _. L → L) (λ _. L → L) (λ a. a) (λ a. cons a) (λ _ r a. r (r a)) y (elim Y {0} (λ _. L → L) (λ _. L → L) (λ a. a) (λ a. cons a) (λ _ r a. r (r a)) y (elim Y {0} (λ _. L → L) (λ _. L → L) (λ a. a) (λ a. cons a) (λ _ r a. r (r a)) y (cons nil)))))
no = λ y. ⟨_⟩ run y (\nat 7000)

-- The same where the field is of the other sort.

data X | Y : Type 0 where
  x0 : X
  xs : Y → X
  ys : X → Y

run : (y : X) → N → L
run = λ y n. elim N {0} (λ _. L) (elim X {0} (λ _. L → L) (λ _. L → L) (λ a. cons a) (λ _ r a. r (r a)) (λ _ r a. r (r a)) (xs (ys y)) nil) (λ _ r. r) n

yes : (y : X) → Path L (run y (\nat 7000)) (elim X {0} (λ _. L → L) (λ _. L → L) (λ a. cons a) (λ _ r a. r (r a)) (λ _ r a. r (r a)) y (elim X {0} (λ _. L → L) (λ _. L → L) (λ a. cons a) (λ _ r a. r (r a)) (λ _ r a. r (r a)) y (elim X {0} (λ _. L → L) (λ _. L → L) (λ a. cons a) (λ _ r a. r (r a)) (λ _ r a. r (r a)) y (elim X {0} (λ _. L → L) (λ _. L → L) (λ a. cons a) (λ _ r a. r (r a)) (λ _ r a. r (r a)) y nil))))
yes = λ y. ⟨_⟩ run y (\nat 7000)

no : (y : X) → Path L (run y (\nat 7000)) (elim X {0} (λ _. L → L) (λ _. L → L) (λ a. cons a) (λ _ r a. r (r a)) (λ _ r a. r (r a)) y (elim X {0} (λ _. L → L) (λ _. L → L) (λ a. cons a) (λ _ r a. r (r a)) (λ _ r a. r (r a)) y (elim X {0} (λ _. L → L) (λ _. L → L) (λ a. cons a) (λ _ r a. r (r a)) (λ _ r a. r (r a)) y (elim X {0} (λ _. L → L) (λ _. L → L) (λ a. cons a) (λ _ r a. r (r a)) (λ _ r a. r (r a)) y (cons nil)))))
no = λ y. ⟨_⟩ run y (\nat 7000)

-- The same at indices.

data Vc : B → Type 0 where
  v0 : (b : B) → Vc b
  vs : (b : B) → Vc (not b) → Vc b

run : (y : Vc (not (not tt))) → N → L
run = λ y n. elim N {0} (λ _. L) (elim Vc {0} (λ _ _. L → L) (λ _ a. cons a) (λ _ _ r a. r (r a)) tt (vs tt (vs (not tt) y)) nil) (λ _ r. r) n

yes : (y : Vc (not (not tt))) → Path L (run y (\nat 7000)) (elim Vc {0} (λ _ _. L → L) (λ _ a. cons a) (λ _ _ r a. r (r a)) tt y (elim Vc {0} (λ _ _. L → L) (λ _ a. cons a) (λ _ _ r a. r (r a)) tt y (elim Vc {0} (λ _ _. L → L) (λ _ a. cons a) (λ _ _ r a. r (r a)) tt y (elim Vc {0} (λ _ _. L → L) (λ _ a. cons a) (λ _ _ r a. r (r a)) tt y nil))))
yes = λ y. ⟨_⟩ run y (\nat 7000)

no : (y : Vc (not (not tt))) → Path L (run y (\nat 7000)) (elim Vc {0} (λ _ _. L → L) (λ _ a. cons a) (λ _ _ r a. r (r a)) tt y (elim Vc {0} (λ _ _. L → L) (λ _ a. cons a) (λ _ _ r a. r (r a)) tt y (elim Vc {0} (λ _ _. L → L) (λ _ a. cons a) (λ _ _ r a. r (r a)) tt y (elim Vc {0} (λ _ _. L → L) (λ _ a. cons a) (λ _ _ r a. r (r a)) tt y (cons nil)))))
no = λ y. ⟨_⟩ run y (\nat 7000)

-- Each hypothesis belongs to its own field.

data T : Type 0 where
  l : B → T
  w : (B → T) → (B → T) → T

e : T → B
e = λ t. elim T {0} (λ _. B) (λ b. b) (λ _ h _ k. elim B {0} (λ _. B) (k tt) (k ff) (h tt)) t

run : (x : T) → N → B
run = λ x n. elim N {0} (λ _. B) (e x) (λ _ r. r) n

yes : Path B (run (w (λ _. l tt) (λ b. l (not b))) (\nat 7000)) ff
yes = ⟨_⟩ ff

no : Path B (run (w (λ _. l tt) (λ b. l (not b))) (\nat 7000)) tt
no = ⟨_⟩ tt

-- A hypothesis at a variable keeps the indices of its field.

data Vc : N → Type 0 where
  v0 : Vc (\nat 0)
  vs : (n : N) → Vc n → Vc (suc n)

e : (n : N) → Vc n → Bx N
e = λ n v. elim Vc {0} (λ _ _. Bx N) (bx (\nat 0)) (λ m _ h. bx (elim Bx {0} N (λ _. N) (λ z. z) h)) n v

run : (m : N) → Vc (suc m) → N → Bx N
run = λ m x n. elim N {0} (λ _. Bx N) (e (suc m) x) (λ _ r. r) n

yes : (m : N) (y : Vc m) → Path (Bx N) (run m (vs m y) (\nat 7000)) (bx (elim Bx {0} N (λ _. N) (λ z. z) (e m y)))
yes = λ m y. ⟨_⟩ run m (vs m y) (\nat 7000)

no : (m : N) (y : Vc m) → Path (Bx N) (run m (vs m y) (\nat 7000)) (bx (elim Bx {0} N (λ _. N) (λ z. z) (bx (\nat 0))))
no = λ m y. ⟨_⟩ run m (vs m y) (\nat 7000)

-- A method uses its hypothesis under 70 further binders.

e : L → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B
e = λ l. elim L {0} (λ _. B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B → B) (λ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 a55 a56 a57 a58 a59 a60 a61 a62 a63 a64 a65 a66 a67 a68 a69. a0) (λ _ h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 a55 a56 a57 a58 a59 a60 a61 a62 a63 a64 a65 a66 a67 a68 a69. not (h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 a55 a56 a57 a58 a59 a60 a61 a62 a63 a64 a65 a66 a67 a68 a69)) l

run : (x : L) (y : B) → N → B
run = λ x y n. elim N {0} (λ _. B) (e x y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y) (λ _ r. r) n

yes : Path B (run (cons nil) tt (\nat 7000)) ff
yes = ⟨_⟩ ff

no : Path B (run (cons nil) tt (\nat 7000)) tt
no = ⟨_⟩ tt

-- A let is handed on before it is the result.

run : (B → B) → (Bx B → B) → B → N → B
run = λ g k x n. elim N {0} (λ _. B) (let y : B = g (g x) in elim B {0} (λ _. B) y ff (k (bx y))) (λ _ r. r) n

yes : Path B (run (λ a. not (not a)) (λ _. tt) tt (\nat 7000)) tt
yes = ⟨_⟩ tt

no : Path B (run (λ a. not (not a)) (λ _. tt) tt (\nat 7000)) ff
no = ⟨_⟩ ff

-- A closed composite is computed where a call forces it first.

f : B → B → B
f = λ a. elim B {0} (λ _. B → B) not idb a

run : B → N → B
run = λ x n. elim N {0} (λ _. B) (f (hcom 0 1 B [] tt) x) (λ _ r. r) n

yes : Path B (run tt (\nat 7000)) ff
yes = ⟨_⟩ ff

no : Path B (run tt (\nat 7000)) tt
no = ⟨_⟩ tt

-- Arguments past the indices keep their order.

data Z : B → B → Type 0 where
  z0 : (b c : B) → Z b c
  z1 : (b c : B) → Z b c → Z b c

run : (e : (b c : B) → Z b c → N → N → N → N → N) (z : Z tt ff) (x : N) → N → N
run = λ e z x n. elim N {0} (λ _. N) (e tt ff z x (\nat 2) (\nat 3) (\nat 4)) (λ _ r. r) n

yes : Path N (run (elim Z {0} (λ _ _ _. N → N → N → N → N) (λ b c p q r s. plus (times (\nat 10) (plus (times (\nat 10) (plus (times (\nat 10) p) q)) r)) s) (λ _ _ _ h. h)) (z0 tt ff) (\nat 1) (\nat 7000)) (\nat 1234)
yes = ⟨_⟩ \nat 1234

no : Path N (run (elim Z {0} (λ _ _ _. N → N → N → N → N) (λ b c p q r s. plus (times (\nat 10) (plus (times (\nat 10) (plus (times (\nat 10) p) q)) r)) s) (λ _ _ _ h. h)) (z0 tt ff) (\nat 1) (\nat 7000)) (\nat 3434)
no = ⟨_⟩ \nat 3434

-- Cases that are short of their scrutinee are a function.

data Z : B → B → Type 0 where
  z0 : (b c : B) → Z b c
  z1 : (b c : B) → Z b c → Z b c

run : (e : (b c : B) → Z b c → B) (x : B) → N → Bx (Z tt ff → B)
run = λ e x n. elim N {0} (λ _. Bx (Z tt ff → B)) (elim B {0} (λ _. Bx (Z tt ff → B)) (the ((Z tt ff → B) → Bx (Z tt ff → B)) (λ g. bx g) (e tt ff)) (bx (λ _. x)) x) (λ _ r. r) n

yes : Path B (elim Bx {0} (Z tt ff → B) (λ _. B) (λ g. g (z1 tt ff (z0 tt ff))) (run (elim Z {0} (λ _ _ _. B) (λ b c. c) (λ _ _ _ r. not r)) tt (\nat 7000))) tt
yes = ⟨_⟩ tt

no : Path B (elim Bx {0} (Z tt ff → B) (λ _. B) (λ g. g (z1 tt ff (z0 tt ff))) (run (elim Z {0} (λ _ _ _. B) (λ b c. c) (λ _ _ _ r. not r)) tt (\nat 7000))) ff
no = ⟨_⟩ ff

-- The same as a result that is applied further.

data Z : B → B → Type 0 where
  z0 : (b c : B) → Z b c
  z1 : (b c : B) → Z b c → Z b c

run : (e : (b c : B) → Z b c → B) (x : B) → N → (Z tt ff → B)
run = λ e x n. elim N {0} (λ _. (Z tt ff → B)) (e tt ff) (λ _ r. r) n

yes : Path B (run (elim Z {0} (λ _ _ _. B) (λ b c. c) (λ _ _ _ r. not r)) tt (\nat 7000) (z1 tt ff (z0 tt ff))) tt
yes = ⟨_⟩ tt

no : Path B (run (elim Z {0} (λ _ _ _. B) (λ b c. c) (λ _ _ _ r. not r)) tt (\nat 7000) (z1 tt ff (z0 tt ff))) ff
no = ⟨_⟩ ff

-- A comparison at a variable is stuck.

run : (x : N) → N → N
run = λ x n. elim N {0} (λ _. N) (elim O {0} (λ _. N) (\nat 1) (\nat 2) (\nat 3) (compare x (\nat 5))) (λ _ r. r) n

yes : (x : N) → Path N (run x (\nat 7000)) (elim O {0} (λ _. N) (\nat 1) (\nat 2) (\nat 3) (compare x (\nat 5)))
yes = λ x. ⟨_⟩ elim O {0} (λ _. N) (\nat 1) (\nat 2) (\nat 3) (compare x (\nat 5))

no : (x : N) → Path N (run x (\nat 7000)) ((\nat 1))
no = λ x. ⟨_⟩ (\nat 1)

-- A method that gives an operation keeps its arguments in order.

m : {o : N → N → N} → N → N → N
m = λ e. e.o

run : (d : {o : N → N → N}) (x : N) → N → Bx N
run = λ d x n. elim N {0} (λ _. Bx N) (elim B {0} (λ _. Bx N) (bx (m d x (\nat 2))) (bx x) (elim N {0} (λ _. B) tt (λ _ _. tt) (m d x x))) (λ _ r. r) n

yes : Path (Bx N) (run (record {o = minus}) (\nat 9) (\nat 7000)) (bx (\nat 7))
yes = ⟨_⟩ bx (\nat 7)

no : Path (Bx N) (run (record {o = minus}) (\nat 9) (\nat 7000)) (bx (\nat 0))
no = ⟨_⟩ bx (\nat 0)

-- A call that gives an axiom at some arguments keeps them.

sealed ax : Sub (B → N → N → N) [Υ υa ↦ λ _ a _. a]

m : B → N → N → N
m = λ e. ax e

run : (x : N) → N → Bx N
run = λ x n. elim N {0} (λ _. Bx N) (bx (m tt x x)) (λ _ r. r) n

yes : (x : N) → Path N (m tt x x) (ax tt x x) × Path (Bx N) (run x (\nat 7000)) (bx (ax tt x x))
yes = λ x. record {0 = ⟨_⟩ ax tt x x; 1 = ⟨_⟩ bx (ax tt x x)}

no : (x : N) → Path N (m tt x x) (ax tt x x) × Path (Bx N) (run x (\nat 7000)) (bx (ax ff x x))
no = λ x. record {0 = ⟨_⟩ ax tt x x; 1 = ⟨_⟩ bx (ax ff x x)}

-- A call that gives a field of an axiom is no operation.

sealed ar : Sub {o : N → N → N} [Υ υa ↦ record {o = λ a _. a}]

m : B → N → N → N
m = λ e. ar.o

run : (x : N) (y : N) → N → Bx N
run = λ x y n. elim N {0} (λ _. Bx N) (bx (m tt x y)) (λ _ r. r) n

yes : (x y : N) → Path N (m tt x x) (ar.o x x) × Path (Bx N) (run x y (\nat 7000)) (bx (ar.o x y))
yes = λ x y. record {0 = ⟨_⟩ ar.o x x; 1 = ⟨_⟩ bx (ar.o x y)}

no : (x y : N) → Path N (m tt x x) (ar.o x x) × Path (Bx N) (run x y (\nat 7000)) (bx (ar.o y x))
no = λ x y. record {0 = ⟨_⟩ ar.o x x; 1 = ⟨_⟩ bx (ar.o y x)}

-- The quotient of a long numeral is forced where it is added.

run : (x : N) → N → N
run = λ x n. elim N {0} (λ _. N) (plus (div x (\nat 1180591620717411303424)) (\nat 1)) (λ _ r. r) n

yes : Path N (run (\nat 6933316722256889501243270035054617317131441484599852861651231094188457364439209085813870473832966342440273813299012232529049465491543916699306806935208247918877367933262578721403897336340838931303460230987697607627566243927526286929418528390774721282385474016031964189152148875755594499691276787846019565102537919126221646506678418775883216359004272415616249) (\nat 7000)) (\nat 5872747697500778398629444563429379617057098550429505680851756705388596632513996678424523273205024547103285638242738669654750366253761567756896611436065722661423425482388486547885743289700326389249220184807165558289739036653439871442641714876731153960617817501294406757884974413439001893204283948182463441453494262320650399581792088766888)
yes = ⟨_⟩ \nat 5872747697500778398629444563429379617057098550429505680851756705388596632513996678424523273205024547103285638242738669654750366253761567756896611436065722661423425482388486547885743289700326389249220184807165558289739036653439871442641714876731153960617817501294406757884974413439001893204283948182463441453494262320650399581792088766888

no : Path N (run (\nat 6933316722256889501243270035054617317131441484599852861651231094188457364439209085813870473832966342440273813299012232529049465491543916699306806935208247918877367933262578721403897336340838931303460230987697607627566243927526286929418528390774721282385474016031964189152148875755594499691276787846019565102537919126221646506678418775883216359004272415616249) (\nat 7000)) (\nat 5872747697500778398629444563429379617057098550429505680851756705388596632513996678424523273205024547103285638242738669654750366253761567756896611436065722661423425482388486547885743289700326389249220184807165558289739036653439871442641714876731153960617817501294406757884974413439001893204283948182463441453494262320650399581792088766889)
no = ⟨_⟩ \nat 5872747697500778398629444563429379617057098550429505680851756705388596632513996678424523273205024547103285638242738669654750366253761567756896611436065722661423425482388486547885743289700326389249220184807165558289739036653439871442641714876731153960617817501294406757884974413439001893204283948182463441453494262320650399581792088766889

-- The same where a let names it.

run : (x : N) → N → N
run = λ x n. elim N {0} (λ _. N) (let q : N = div x (\nat 1180591620717411303424) in plus (mod q (\nat 8)) q) (λ _ r. r) n

yes : Path N (run (\nat 6933316722256889501243270035054617317131441484599852861651231094188457364439209085813870473832966342440273813299012232529049465491543916699306806935208247918877367933262578721403897336340838931303460230987697607627566243927526286929418528390774721282385474016031964189152148875755594499691276787846019565102537919126221646506678418775883216359004272415616249) (\nat 7000)) (\nat 5872747697500778398629444563429379617057098550429505680851756705388596632513996678424523273205024547103285638242738669654750366253761567756896611436065722661423425482388486547885743289700326389249220184807165558289739036653439871442641714876731153960617817501294406757884974413439001893204283948182463441453494262320650399581792088766894)
yes = ⟨_⟩ \nat 5872747697500778398629444563429379617057098550429505680851756705388596632513996678424523273205024547103285638242738669654750366253761567756896611436065722661423425482388486547885743289700326389249220184807165558289739036653439871442641714876731153960617817501294406757884974413439001893204283948182463441453494262320650399581792088766894

no : Path N (run (\nat 6933316722256889501243270035054617317131441484599852861651231094188457364439209085813870473832966342440273813299012232529049465491543916699306806935208247918877367933262578721403897336340838931303460230987697607627566243927526286929418528390774721282385474016031964189152148875755594499691276787846019565102537919126221646506678418775883216359004272415616249) (\nat 7000)) (\nat 5872747697500778398629444563429379617057098550429505680851756705388596632513996678424523273205024547103285638242738669654750366253761567756896611436065722661423425482388486547885743289700326389249220184807165558289739036653439871442641714876731153960617817501294406757884974413439001893204283948182463441453494262320650399581792088766895)
no = ⟨_⟩ \nat 5872747697500778398629444563429379617057098550429505680851756705388596632513996678424523273205024547103285638242738669654750366253761567756896611436065722661423425482388486547885743289700326389249220184807165558289739036653439871442641714876731153960617817501294406757884974413439001893204283948182463441453494262320650399581792088766895

-- Its remainder by what is no power of two.

run : (x : N) → N → N
run = λ x n. elim N {0} (λ _. N) (mod (div x (\nat 1000000000)) (\nat 1000)) (λ _ r. r) n

yes : Path N (run (\nat 6933316722256889501243270035054617317131441484599852861651231094188457364439209085813870473832966342440273813299012232529049465491543916699306806935208247918877367933262578721403897336340838931303460230987697607627566243927526286929418528390774721282385474016031964189152148875755594499691276787846019565102537919126221646506678418775883216359004272415616249) (\nat 7000)) (\nat 272)
yes = ⟨_⟩ \nat 272

no : Path N (run (\nat 6933316722256889501243270035054617317131441484599852861651231094188457364439209085813870473832966342440273813299012232529049465491543916699306806935208247918877367933262578721403897336340838931303460230987697607627566243927526286929418528390774721282385474016031964189152148875755594499691276787846019565102537919126221646506678418775883216359004272415616249) (\nat 7000)) (\nat 273)
no = ⟨_⟩ \nat 273

-- Long numerals are compared by value.

c : N → N → N
c = λ a b. elim O {0} (λ _. N) (\nat 1) (\nat 2) (\nat 3) (compare a (elim B {0} (λ _. N) b (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus b b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) tt))

run : (x : N) (y : N) (s : N) → N → N
run = λ x y s n. elim N {0} (λ _. N) (plus (times (\nat 0) (plus (c s (\nat 9)) (plus (c (\nat 9) s) (c s s)))) (c x y)) (λ _ r. r) n

yes : Path N (run (\nat 6933316722256889501243270035054617317131441484599852861651231094188457364439209085813870473832966342440273813299012232529049465491543916699306806935208247918877367933262578721403897336340838931303460230987697607627566243927526286929418528390774721282385474016031964189152148875755594499691276787846019565102537919126221646506678418775883216359004272415616249) (\nat 6933316722256889501243270035054617317131441484599852861651231094188457364439209085813870473832966342440273813299012232529049465491543916699306806935208247918877367933262578721403897336340838931303460230987697607627566243927526286929418528390774721282385474016031964189152148875755594499691276787846019565102537919126221646506678418775883216359004272415616250) (\nat 4) (\nat 7000)) (\nat 1)
yes = ⟨_⟩ \nat 1

no : Path N (run (\nat 6933316722256889501243270035054617317131441484599852861651231094188457364439209085813870473832966342440273813299012232529049465491543916699306806935208247918877367933262578721403897336340838931303460230987697607627566243927526286929418528390774721282385474016031964189152148875755594499691276787846019565102537919126221646506678418775883216359004272415616249) (\nat 6933316722256889501243270035054617317131441484599852861651231094188457364439209085813870473832966342440273813299012232529049465491543916699306806935208247918877367933262578721403897336340838931303460230987697607627566243927526286929418528390774721282385474016031964189152148875755594499691276787846019565102537919126221646506678418775883216359004272415616250) (\nat 4) (\nat 7000)) (\nat 2)
no = ⟨_⟩ \nat 2

-- A function that a long run returns unfolds a sealed constant once its symbol holds, also where all that it captures is closed.

sealed c : Sub B [Υ υa ↦ tt]

mk : B → B → Bx (B → B)
mk = λ a z. bx (λ y. elim B {0} (λ _. B) c a a)

run : (x : B) → N → Bx (B → B)
run = λ x n. elim N {0} (λ _. Bx (B → B)) (mk tt x) (λ _ r. r) n

yes : [Υ υa] → U
yes = let v : Bx (B → B) = run tt (\nat 7000) in let p : Path (Bx (B → B)) v (bx (λ y. c)) = ⟨_⟩ bx (λ y. c) in let h : [Υ υa] → Path B (elim Bx {0} (B → B) (λ _. B) (λ g. g ff) v) tt = λ [Υ υa]. ⟨_⟩ tt in λ [Υ υa]. record {}

no : [Υ υa] → U
no = let v : Bx (B → B) = run tt (\nat 7000) in let p : Path (Bx (B → B)) v (bx (λ y. c)) = ⟨_⟩ bx (λ y. c) in let h : [Υ υa] → Path B (elim Bx {0} (B → B) (λ _. B) (λ g. g ff) v) ff = λ [Υ υa]. ⟨_⟩ ff in λ [Υ υa]. record {}

-- A let-bound partial application is the same function at each of its uses.

run : (g : B → B → B) (x : B) → N → B
run = λ g x n. elim N {0} (λ _. B) (let h : B → B = g x in elim B {0} (λ _. B) (h ff) (h ff) (h tt)) (λ _ r. r) n

yes : Path B (run (λ a b. b) tt (\nat 7000)) ff
yes = ⟨_⟩ ff

no : Path B (run (λ a b. b) tt (\nat 7000)) tt
no = ⟨_⟩ tt

-- A quotient of a long numeral is a numeral wherever it is used, after its remainder was taken.

run : (x : N) → N → N
run = λ x n. elim N {0} (λ _. N) (let q : N = div x (\nat 1180591620717411303424) in elim N {0} (λ _. N) q (λ _ _. q) (mod q (\nat 8))) (λ _ r. r) n

yes : Path N (run (\nat 6933316722256889501243270035054617317131441484599852861651231094188457364439209085813870473832966342440273813299012232529049465491543916699306806935208247918877367933262578721403897336340838931303460230987697607627566243927526286929418528390774721282385474016031964189152148875755594499691276787846019565102537919126221646506678418775883216359004272415616249) (\nat 7000)) (\nat 5872747697500778398629444563429379617057098550429505680851756705388596632513996678424523273205024547103285638242738669654750366253761567756896611436065722661423425482388486547885743289700326389249220184807165558289739036653439871442641714876731153960617817501294406757884974413439001893204283948182463441453494262320650399581792088766887)
yes = ⟨_⟩ \nat 5872747697500778398629444563429379617057098550429505680851756705388596632513996678424523273205024547103285638242738669654750366253761567756896611436065722661423425482388486547885743289700326389249220184807165558289739036653439871442641714876731153960617817501294406757884974413439001893204283948182463441453494262320650399581792088766887

no : Path N (run (\nat 6933316722256889501243270035054617317131441484599852861651231094188457364439209085813870473832966342440273813299012232529049465491543916699306806935208247918877367933262578721403897336340838931303460230987697607627566243927526286929418528390774721282385474016031964189152148875755594499691276787846019565102537919126221646506678418775883216359004272415616249) (\nat 7000)) (\nat 5872747697500778398629444563429379617057098550429505680851756705388596632513996678424523273205024547103285638242738669654750366253761567756896611436065722661423425482388486547885743289700326389249220184807165558289739036653439871442641714876731153960617817501294406757884974413439001893204283948182463441453494262320650399581792088766888)
no = ⟨_⟩ \nat 5872747697500778398629444563429379617057098550429505680851756705388596632513996678424523273205024547103285638242738669654750366253761567756896611436065722661423425482388486547885743289700326389249220184807165558289739036653439871442641714876731153960617817501294406757884974413439001893204283948182463441453494262320650399581792088766888

-- compare orders long numerals by value, after short ones were compared at the same place.

c : N → N → N
c = λ a b. elim O {0} (λ _. N) (\nat 1) (\nat 2) (\nat 3) (compare a (elim B {0} (λ _. N) (b) (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus b b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) b) tt))

run : (x : N) (y : N) (s : N) → N → N
run = λ x y s n. elim N {0} (λ _. N) (plus (times (\nat 0) (plus (c s (\nat 9)) (plus (c (\nat 9) s) (c s s)))) (c x y)) (λ _ r. r) n

yes : Path N (run (\nat 6933316722256889501243270035054617317131441484599852861651231094188457364439209085813870473832966342440273813299012232529049465491543916699306806935208247918877367933262578721403897336340838931303460230987697607627566243927526286929418528390774721282385474016031964189152148875755594499691276787846019565102537919126221646506678418775883216359004272415616250) (\nat 6933316722256889501243270035054617317131441484599852861651231094188457364439209085813870473832966342440273813299012232529049465491543916699306806935208247918877367933262578721403897336340838931303460230987697607627566243927526286929418528390774721282385474016031964189152148875755594499691276787846019565102537919126221646506678418775883216359004272415616249) (\nat 4) (\nat 7000)) (\nat 3)
yes = ⟨_⟩ \nat 3

no : Path N (run (\nat 6933316722256889501243270035054617317131441484599852861651231094188457364439209085813870473832966342440273813299012232529049465491543916699306806935208247918877367933262578721403897336340838931303460230987697607627566243927526286929418528390774721282385474016031964189152148875755594499691276787846019565102537919126221646506678418775883216359004272415616250) (\nat 6933316722256889501243270035054617317131441484599852861651231094188457364439209085813870473832966342440273813299012232529049465491543916699306806935208247918877367933262578721403897336340838931303460230987697607627566243927526286929418528390774721282385474016031964189152148875755594499691276787846019565102537919126221646506678418775883216359004272415616249) (\nat 4) (\nat 7000)) (\nat 1)
no = ⟨_⟩ \nat 1

-- A method with fewer λs than fields and hypotheses is given its hypothesis.

stepf : N → N
stepf = λ r. plus r (\nat 1)

run : (x : L) → N → N
run = λ x n. elim N {0} (λ _. N) (elim L {0} (λ _. N) (\nat 0) (λ _. stepf) x) (λ _ r. r) n

yes : Path N (run (cons (cons nil)) (\nat 7000)) (\nat 2)
yes = ⟨_⟩ \nat 2

no : Path N (run (cons (cons nil)) (\nat 7000)) (\nat 1)
no = ⟨_⟩ \nat 1

-- A closed partial application takes further arguments after those that it has.

run : (x : N) → N → N
run = λ x n. elim N {0} (λ _. N) (the ((N → N) → N) (λ g. g x) (minus (\nat 9))) (λ _ r. r) n

yes : Path N (run (\nat 2) (\nat 7000)) (\nat 7)
yes = ⟨_⟩ \nat 7

no : Path N (run (\nat 2) (\nat 7000)) (\nat 0)
no = ⟨_⟩ \nat 0

-- A closed function is run under the symbols that hold.

sealed c : Sub B [Υ υa ↦ tt]

mkf : B → B → B
mkf = λ a. elim B {0} (λ _. B → B) (λ y. elim B {0} (λ _. B) c y y) (λ _. c) a

run : (x : B) → N → B
run = λ x n. elim N {0} (λ _. B) (mkf tt x) (λ _ r. r) n

yes : [Υ υa] → Path B (run tt (\nat 7000)) tt
yes = λ [Υ υa]. ⟨_⟩ tt

no : [Υ υa] → Path B (run tt (\nat 7000)) ff
no = λ [Υ υa]. ⟨_⟩ ff

-- A hypothesis that is stuck on a variable is the eliminator of the field's sort.

data X | Y : Type 0 where
  x0 : X
  xs : Y → X
  ys : X → Y

run : (x : X) → N → B
run = λ x n. elim N {0} (λ _. B) (elim X {0} (λ _. B) (λ _. B) tt (λ _ r. r) (λ _ r. r) x) (λ _ r. r) n

yes : (y : Y) → Path B (run (xs (ys (xs y))) (\nat 7000)) (elim Y {0} (λ _. B) (λ _. B) tt (λ _ r. r) (λ _ r. r) y)
yes = λ y. ⟨_⟩ elim Y {0} (λ _. B) (λ _. B) tt (λ _ r. r) (λ _ r. r) y

no : (y : Y) → Path B (run (xs (ys (xs y))) (\nat 7000)) (tt)
no = λ y. ⟨_⟩ tt

-- The eliminator of ℕ at suc of a call gives the method that call's value.

run : (x : N) → N → N
run = λ x n. elim N {0} (λ _. N) (elim N {0} (λ _. N) (\nat 9) (λ m _. m) x) (λ _ r. r) n

i : N → N
i = λ a. a

yes : Path N (run (suc (i (\nat 4))) (\nat 7000)) (\nat 4)
yes = ⟨_⟩ \nat 4

no : Path N (run (suc (i (\nat 4))) (\nat 7000)) (\nat 5)
no = ⟨_⟩ \nat 5

-- The same of the eliminator at suc of a call, many times at one place.

p : N → N → N
p = λ x n. elim N {0} (λ _. N) (\nat 9) (λ m _. m) x

i : N → N
i = λ a. a

many : N → N
many = λ n. elim N {0} (λ _. N) (\nat 0) (λ m r. plus r (p (suc (i m)) m)) n

yes : Path N (many (\nat 3000)) (\nat 4498500)
yes = ⟨_⟩ \nat 4498500

no : Path N (many (\nat 3000)) (\nat 4501500)
no = ⟨_⟩ \nat 4501500

-- A stuck elimination keeps its further arguments in their order.

axiom k : B → B → B

run : (x : B) (a : B) (b : B) → N → B
run = λ x a b n. elim N {0} (λ _. B) (elim B {0} (λ _. B → B → B) (λ u v. u) (λ u v. v) x a b) (λ _ r. r) n

yes : (x a b : B) → Path B (run x a b (\nat 7000)) (elim B {0} (λ _. B → B → B) (λ u v. u) (λ u v. v) x a b)
yes = λ x a b. ⟨_⟩ elim B {0} (λ _. B → B → B) (λ u v. u) (λ u v. v) x a b

no : (x a b : B) → Path B (run x a b (\nat 7000)) (elim B {0} (λ _. B → B → B) (λ u v. u) (λ u v. v) x b a)
no = λ x a b. ⟨_⟩ elim B {0} (λ _. B → B → B) (λ u v. u) (λ u v. v) x b a

-- Each recursive field has its own hypothesis.

data T : Type 0 where
  l : B → T
  c : T → T → T

run : (x : T) → N → B
run = λ x n. elim N {0} (λ _. B) (elim T {0} (λ _. B) (λ b. b) (λ _ h _ k. k) x) (λ _ r. r) n

yes : Path B (run (c (l tt) (l ff)) (\nat 7000)) ff
yes = ⟨_⟩ ff

no : Path B (run (c (l tt) (l ff)) (\nat 7000)) tt
no = ⟨_⟩ tt

-- A reference in a polymorphic body is read at the caller's levels.

u {γ} : B → Type (γ + 1)
u = λ b. elim B {γ + 2} (λ _. Type (γ + 1)) (Type γ) (Type γ) b

run {α} : B → N → Type (α + 1)
run = λ x n. elim N {α + 2} (λ _. Type (α + 1)) (u {α} x) (λ _ r. r) n

yes {β} : run {1} tt (\nat 7000)
yes = Type 0

no {β} : run {1} tt (\nat 7000)
no = B

-- A λ that is passed on keeps its levels.

ap {γ} : (B → Type (γ + 1)) → N → Type (γ + 1)
ap = λ g n. elim N {γ + 2} (λ _. Type (γ + 1)) (g tt) (λ _ r. r) n

run {α} : B → N → Type (α + 1)
run = λ x n. elim N {α + 2} (λ _. Type (α + 1)) (ap {α} (λ y. elim B {α + 2} (λ _. Type (α + 1)) (Type α) (Type α) x) (\nat 3)) (λ _ r. r) n

yes {β} : run {1} tt (\nat 7000)
yes = Type 0

no {β} : run {1} tt (\nat 7000)
no = B

-- A λ that is passed on keeps the symbols that hold.

sealed c : Sub B [Υ υa ↦ tt]

ap : (B → B) → N → B
ap = λ g n. elim N {0} (λ _. B) (g tt) (λ _ r. r) n

run : (x : B) → N → B
run = λ x n. elim N {0} (λ _. B) (ap (λ y. elim B {0} (λ _. B) c x x) (\nat 3)) (λ _ r. r) n

yes : [Υ υa] → Path B (run tt (\nat 7000)) tt
yes = λ [Υ υa]. ⟨_⟩ tt

no : [Υ υa] → Path B (run tt (\nat 7000)) ff
no = λ [Υ υa]. ⟨_⟩ ff

-- A coe in a polymorphic body is read at its levels.

data Bx2 {γ} (A : Type γ) : Type γ where
  bx2 : A → Bx2 A

run {α} : B → N → Type (α + 1)
run = λ x n. elim N {α + 2} (λ _. Type (α + 1)) (elim Bx2 {α + 2 α + 2} (Type (α + 1)) (λ _. Type (α + 1)) (λ z. z) (elim B {α + 2} (λ _. Bx2 {α + 2} (Type (α + 1))) (bx2 (coe 0 1 (_. Type (α + 1)) (elim B {α + 2} (λ _. Type (α + 1)) (Type α) (Type α) x))) (bx2 (Type α)) x)) (λ _ r. r) n

yes {β} : run {1} tt (\nat 7000)
yes = Type 0

no {β} : run {1} tt (\nat 7000)
no = B

-- An hcom is computed under the symbols that hold.

sealed c : Sub B [Υ υa ↦ tt]

run : (x : B) → N → B
run = λ x n. elim N {0} (λ _. B) (hcom 0 1 B [] (elim B {0} (λ _. B) c x x)) (λ _ r. r) n

yes : [Υ υa] → Path B (run tt (\nat 7000)) tt
yes = λ [Υ υa]. ⟨_⟩ tt

no : [Υ υa] → Path B (run tt (\nat 7000)) ff
no = λ [Υ υa]. ⟨_⟩ ff

-- A call that is put into a constructor keeps its levels.

data Bx2 {γ} (A : Type γ) : Type γ where
  bx2 : A → Bx2 A

u {γ} : B → Type (γ + 1)
u = λ b. elim B {γ + 2} (λ _. Type (γ + 1)) (Type γ) (Type γ) b

open {γ} : Bx2 {γ + 2} (Type (γ + 1)) → N → Type (γ + 1)
open = λ w n. elim N {γ + 2} (λ _. Type (γ + 1)) (elim Bx2 {γ + 2 γ + 2} (Type (γ + 1)) (λ _. Type (γ + 1)) (λ z. z) w) (λ _ r. r) n

run {α} : B → N → Type (α + 1)
run = λ x n. elim N {α + 2} (λ _. Type (α + 1)) (open {α} (bx2 (u {α} x)) (\nat 3)) (λ _ r. r) n

yes {β} : run {1} tt (\nat 7000)
yes = Type 0

no {β} : run {1} tt (\nat 7000)
no = B

-- A call with more arguments than its body binds is read at its levels.

D : Type 0
D = {f : B → B}

dT : D
dT = record {f = λ _. tt}

rc {α} : D → {f : B → Type (α + 1)}
rc = λ d. record {f = λ _. Type α}

mk {α} : D → B → Type (α + 1)
mk = λ d. (rc {α} d).f

t0 : B → Type 1
t0 = λ x. mk {0} dT x

t1 : B → Type 2
t1 = λ x. mk {1} dT x

yes : t0 tt × t1 tt
yes = record {0 = B; 1 = Type 0}

no : t0 tt × t1 tt
no = record {0 = B; 1 = B}

-- A function takes the arguments past its λs in their order.

d : N → N → N → N
d = λ c a b. minus a b

many : (N → N → N → N) → N → N
many = λ g n. elim N {0} (λ _. N) (\nat 0) (λ m r. plus r (g m m (\nat 1))) n

yes : Path N (many (λ c. d c) (\nat 3000)) (\nat 4495501)
yes = ⟨_⟩ \nat 4495501

no : Path N (many (λ c. d c) (\nat 3000)) (\nat 1)
no = ⟨_⟩ \nat 1

-- A hypothesis that is applied inside an argument is the eliminator at its own field.

len : L → N
len = λ l. elim L {0} (λ _. N) (\nat 0) (λ _ r. plus r (\nat 1)) l

data T : Type 0 where
  l : T
  c : T → T → T

run : T → N → N
run = λ x n. elim N {0} (λ _. N) (len (elim T {0} (λ _. L → L) (λ a. cons a) (λ _ h _ k a. h (k a)) x nil)) (λ _ r. r) n

yes : Path N (run (c (c l l) l) (\nat 7000)) (\nat 3)
yes = ⟨_⟩ \nat 3

no : Path N (run (c (c l l) l) (\nat 7000)) (\nat 4)
no = ⟨_⟩ \nat 4

-- A seal under more than four symbols opens by its own face, not by another's.

symbol p0

symbol p1

symbol p2

symbol p3

symbol p4

symbol p5

symbol p6

symbol p7

sealed c : Sub B [Υ p0 ∧ Υ p1 ∧ Υ p2 ∧ Υ p3 ∧ Υ p4 ∧ Υ p5 ↦ tt]

sealed d : Sub B [Υ p0 ∧ Υ p1 ∧ Υ p2 ∧ Υ p3 ∧ Υ p4 ∧ Υ p7 ↦ tt]

yes : [Υ p0 ∧ Υ p1 ∧ Υ p2 ∧ Υ p3 ∧ Υ p4 ∧ Υ p5 ∧ Υ p6] → Path B c tt × Path B d d
yes = λ [Υ p0 ∧ Υ p1 ∧ Υ p2 ∧ Υ p3 ∧ Υ p4 ∧ Υ p5 ∧ Υ p6]. record {0 = ⟨_⟩ tt; 1 = ⟨_⟩ d}

no : [Υ p0 ∧ Υ p1 ∧ Υ p2 ∧ Υ p3 ∧ Υ p4 ∧ Υ p5 ∧ Υ p6] → Path B c tt × Path B d tt
no = λ [Υ p0 ∧ Υ p1 ∧ Υ p2 ∧ Υ p3 ∧ Υ p4 ∧ Υ p5 ∧ Υ p6]. record {0 = ⟨_⟩ tt; 1 = ⟨_⟩ tt}

-- It is shut again where one of them does not hold.

symbol p0

symbol p1

symbol p2

symbol p3

symbol p4

symbol p5

symbol p6

symbol p7

sealed c : Sub B [Υ p0 ∧ Υ p1 ∧ Υ p2 ∧ Υ p3 ∧ Υ p4 ∧ Υ p5 ↦ tt]

yes : U
yes = let h : [Υ p0 ∧ Υ p1 ∧ Υ p2 ∧ Υ p3 ∧ Υ p4 ∧ Υ p5 ∧ Υ p6] → Path B c tt = λ [Υ p0 ∧ Υ p1 ∧ Υ p2 ∧ Υ p3 ∧ Υ p4 ∧ Υ p5 ∧ Υ p6]. ⟨_⟩ tt in let g : [Υ p0 ∧ Υ p1 ∧ Υ p2 ∧ Υ p3 ∧ Υ p4 ∧ Υ p6] → Path B c c = λ [Υ p0 ∧ Υ p1 ∧ Υ p2 ∧ Υ p3 ∧ Υ p4 ∧ Υ p6]. ⟨_⟩ c in record {}

no : U
no = let h : [Υ p0 ∧ Υ p1 ∧ Υ p2 ∧ Υ p3 ∧ Υ p4 ∧ Υ p5 ∧ Υ p6] → Path B c tt = λ [Υ p0 ∧ Υ p1 ∧ Υ p2 ∧ Υ p3 ∧ Υ p4 ∧ Υ p5 ∧ Υ p6]. ⟨_⟩ tt in let g : [Υ p0 ∧ Υ p1 ∧ Υ p2 ∧ Υ p3 ∧ Υ p4 ∧ Υ p6] → Path B c tt = λ [Υ p0 ∧ Υ p1 ∧ Υ p2 ∧ Υ p3 ∧ Υ p4 ∧ Υ p6]. ⟨_⟩ tt in record {}

-- Code finds a variable among 200 that a function captures.

many : (N → N) → N → N
many = λ f n. elim N {0} (λ _. N) (\nat 0) (λ m r. plus r (f m)) n

k : N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N → N
k = λ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 x114 x115 x116 x117 x118 x119 x120 x121 x122 x123 x124 x125 x126 x127 x128 x129 x130 x131 x132 x133 x134 x135 x136 x137 x138 x139 x140 x141 x142 x143 x144 x145 x146 x147 x148 x149 x150 x151 x152 x153 x154 x155 x156 x157 x158 x159 x160 x161 x162 x163 x164 x165 x166 x167 x168 x169 x170 x171 x172 x173 x174 x175 x176 x177 x178 x179 x180 x181 x182 x183 x184 x185 x186 x187 x188 x189 x190 x191 x192 x193 x194 x195 x196 x197 x198 x199. many (λ m. elim N {0} (λ _. N) (plus (plus (plus (plus (plus (plus (plus (x0) (plus (x1) (x2))) (plus (x3) (plus (x4) (x5)))) (plus (plus (x6) (plus (x7) (x8))) (plus (x9) (plus (x10) (x11))))) (plus (plus (plus (x12) (plus (x13) (x14))) (plus (x15) (plus (x16) (x17)))) (plus (plus (x18) (plus (x19) (x20))) (plus (plus (x21) (x22)) (plus (x23) (x24)))))) (plus (plus (plus (plus (x25) (plus (x26) (x27))) (plus (x28) (plus (x29) (x30)))) (plus (plus (x31) (plus (x32) (x33))) (plus (x34) (plus (x35) (x36))))) (plus (plus (plus (x37) (plus (x38) (x39))) (plus (x40) (plus (x41) (x42)))) (plus (plus (x43) (plus (x44) (x45))) (plus (plus (x46) (x47)) (plus (x48) (x49))))))) (plus (plus (plus (plus (plus (x50) (plus (x51) (x52))) (plus (x53) (plus (x54) (x55)))) (plus (plus (x56) (plus (x57) (x58))) (plus (x59) (plus (x60) (x61))))) (plus (plus (plus (x62) (plus (x63) (x64))) (plus (x65) (plus (x66) (x67)))) (plus (plus (x68) (plus (x69) (x70))) (plus (plus (x71) (x72)) (plus (x73) (x74)))))) (plus (plus (plus (plus (x75) (plus (x76) (x77))) (plus (x78) (plus (x79) (x80)))) (plus (plus (x81) (plus (x82) (x83))) (plus (x84) (plus (x85) (x86))))) (plus (plus (plus (x87) (plus (x88) (x89))) (plus (x90) (plus (x91) (x92)))) (plus (plus (x93) (plus (x94) (x95))) (plus (plus (x96) (x97)) (plus (x98) (x99)))))))) (plus (plus (plus (plus (plus (plus (x100) (plus (x101) (x102))) (plus (x103) (plus (x104) (x105)))) (plus (plus (x106) (plus (x107) (x108))) (plus (x109) (plus (x110) (x111))))) (plus (plus (plus (x112) (plus (x113) (x114))) (plus (x115) (plus (x116) (x117)))) (plus (plus (x118) (plus (x119) (x120))) (plus (plus (x121) (x122)) (plus (x123) (x124)))))) (plus (plus (plus (plus (x125) (plus (x126) (x127))) (plus (x128) (plus (x129) (x130)))) (plus (plus (x131) (plus (x132) (x133))) (plus (x134) (plus (x135) (x136))))) (plus (plus (plus (x137) (plus (x138) (x139))) (plus (x140) (plus (x141) (x142)))) (plus (plus (x143) (plus (x144) (x145))) (plus (plus (x146) (x147)) (plus (x148) (x149))))))) (plus (plus (plus (plus (plus (x150) (plus (x151) (x152))) (plus (x153) (plus (x154) (x155)))) (plus (plus (x156) (plus (x157) (x158))) (plus (x159) (plus (x160) (x161))))) (plus (plus (plus (x162) (plus (x163) (x164))) (plus (x165) (plus (x166) (x167)))) (plus (plus (x168) (plus (x169) (x170))) (plus (plus (x171) (x172)) (plus (x173) (x174)))))) (plus (plus (plus (plus (x175) (plus (x176) (x177))) (plus (x178) (plus (x179) (x180)))) (plus (plus (x181) (plus (x182) (x183))) (plus (x184) (plus (x185) (x186))))) (plus (plus (plus (x187) (plus (x188) (x189))) (plus (x190) (plus (x191) (x192)))) (plus (plus (x193) (plus (x194) (x195))) (plus (plus (x196) (x197)) (plus (x198) (x199))))))))) (λ _ _. x70) m) (\nat 3000)

yes : Path N (k (\nat 0) (\nat 1) (\nat 2) (\nat 3) (\nat 4) (\nat 5) (\nat 6) (\nat 7) (\nat 8) (\nat 9) (\nat 10) (\nat 11) (\nat 12) (\nat 13) (\nat 14) (\nat 15) (\nat 16) (\nat 17) (\nat 18) (\nat 19) (\nat 20) (\nat 21) (\nat 22) (\nat 23) (\nat 24) (\nat 25) (\nat 26) (\nat 27) (\nat 28) (\nat 29) (\nat 30) (\nat 31) (\nat 32) (\nat 33) (\nat 34) (\nat 35) (\nat 36) (\nat 37) (\nat 38) (\nat 39) (\nat 40) (\nat 41) (\nat 42) (\nat 43) (\nat 44) (\nat 45) (\nat 46) (\nat 47) (\nat 48) (\nat 49) (\nat 50) (\nat 51) (\nat 52) (\nat 53) (\nat 54) (\nat 55) (\nat 56) (\nat 57) (\nat 58) (\nat 59) (\nat 60) (\nat 61) (\nat 62) (\nat 63) (\nat 64) (\nat 65) (\nat 66) (\nat 67) (\nat 68) (\nat 69) (\nat 70) (\nat 71) (\nat 72) (\nat 73) (\nat 74) (\nat 75) (\nat 76) (\nat 77) (\nat 78) (\nat 79) (\nat 80) (\nat 81) (\nat 82) (\nat 83) (\nat 84) (\nat 85) (\nat 86) (\nat 87) (\nat 88) (\nat 89) (\nat 90) (\nat 91) (\nat 92) (\nat 93) (\nat 94) (\nat 95) (\nat 96) (\nat 97) (\nat 98) (\nat 99) (\nat 100) (\nat 101) (\nat 102) (\nat 103) (\nat 104) (\nat 105) (\nat 106) (\nat 107) (\nat 108) (\nat 109) (\nat 110) (\nat 111) (\nat 112) (\nat 113) (\nat 114) (\nat 115) (\nat 116) (\nat 117) (\nat 118) (\nat 119) (\nat 120) (\nat 121) (\nat 122) (\nat 123) (\nat 124) (\nat 125) (\nat 126) (\nat 127) (\nat 128) (\nat 129) (\nat 130) (\nat 131) (\nat 132) (\nat 133) (\nat 134) (\nat 135) (\nat 136) (\nat 137) (\nat 138) (\nat 139) (\nat 140) (\nat 141) (\nat 142) (\nat 143) (\nat 144) (\nat 145) (\nat 146) (\nat 147) (\nat 148) (\nat 149) (\nat 150) (\nat 151) (\nat 152) (\nat 153) (\nat 154) (\nat 155) (\nat 156) (\nat 157) (\nat 158) (\nat 159) (\nat 160) (\nat 161) (\nat 162) (\nat 163) (\nat 164) (\nat 165) (\nat 166) (\nat 167) (\nat 168) (\nat 169) (\nat 170) (\nat 171) (\nat 172) (\nat 173) (\nat 174) (\nat 175) (\nat 176) (\nat 177) (\nat 178) (\nat 179) (\nat 180) (\nat 181) (\nat 182) (\nat 183) (\nat 184) (\nat 185) (\nat 186) (\nat 187) (\nat 188) (\nat 189) (\nat 190) (\nat 191) (\nat 192) (\nat 193) (\nat 194) (\nat 195) (\nat 196) (\nat 197) (\nat 198) (\nat 199)) (\nat 229830)
yes = ⟨_⟩ \nat 229830

no : Path N (k (\nat 0) (\nat 1) (\nat 2) (\nat 3) (\nat 4) (\nat 5) (\nat 6) (\nat 7) (\nat 8) (\nat 9) (\nat 10) (\nat 11) (\nat 12) (\nat 13) (\nat 14) (\nat 15) (\nat 16) (\nat 17) (\nat 18) (\nat 19) (\nat 20) (\nat 21) (\nat 22) (\nat 23) (\nat 24) (\nat 25) (\nat 26) (\nat 27) (\nat 28) (\nat 29) (\nat 30) (\nat 31) (\nat 32) (\nat 33) (\nat 34) (\nat 35) (\nat 36) (\nat 37) (\nat 38) (\nat 39) (\nat 40) (\nat 41) (\nat 42) (\nat 43) (\nat 44) (\nat 45) (\nat 46) (\nat 47) (\nat 48) (\nat 49) (\nat 50) (\nat 51) (\nat 52) (\nat 53) (\nat 54) (\nat 55) (\nat 56) (\nat 57) (\nat 58) (\nat 59) (\nat 60) (\nat 61) (\nat 62) (\nat 63) (\nat 64) (\nat 65) (\nat 66) (\nat 67) (\nat 68) (\nat 69) (\nat 70) (\nat 71) (\nat 72) (\nat 73) (\nat 74) (\nat 75) (\nat 76) (\nat 77) (\nat 78) (\nat 79) (\nat 80) (\nat 81) (\nat 82) (\nat 83) (\nat 84) (\nat 85) (\nat 86) (\nat 87) (\nat 88) (\nat 89) (\nat 90) (\nat 91) (\nat 92) (\nat 93) (\nat 94) (\nat 95) (\nat 96) (\nat 97) (\nat 98) (\nat 99) (\nat 100) (\nat 101) (\nat 102) (\nat 103) (\nat 104) (\nat 105) (\nat 106) (\nat 107) (\nat 108) (\nat 109) (\nat 110) (\nat 111) (\nat 112) (\nat 113) (\nat 114) (\nat 115) (\nat 116) (\nat 117) (\nat 118) (\nat 119) (\nat 120) (\nat 121) (\nat 122) (\nat 123) (\nat 124) (\nat 125) (\nat 126) (\nat 127) (\nat 128) (\nat 129) (\nat 130) (\nat 131) (\nat 132) (\nat 133) (\nat 134) (\nat 135) (\nat 136) (\nat 137) (\nat 138) (\nat 139) (\nat 140) (\nat 141) (\nat 142) (\nat 143) (\nat 144) (\nat 145) (\nat 146) (\nat 147) (\nat 148) (\nat 149) (\nat 150) (\nat 151) (\nat 152) (\nat 153) (\nat 154) (\nat 155) (\nat 156) (\nat 157) (\nat 158) (\nat 159) (\nat 160) (\nat 161) (\nat 162) (\nat 163) (\nat 164) (\nat 165) (\nat 166) (\nat 167) (\nat 168) (\nat 169) (\nat 170) (\nat 171) (\nat 172) (\nat 173) (\nat 174) (\nat 175) (\nat 176) (\nat 177) (\nat 178) (\nat 179) (\nat 180) (\nat 181) (\nat 182) (\nat 183) (\nat 184) (\nat 185) (\nat 186) (\nat 187) (\nat 188) (\nat 189) (\nat 190) (\nat 191) (\nat 192) (\nat 193) (\nat 194) (\nat 195) (\nat 196) (\nat 197) (\nat 198) (\nat 199)) (\nat 229831)
no = ⟨_⟩ \nat 229831

-- What a call came to under the symbol opens no seal outside it.

data Pr : Type 0 where
  mk : B → B → Pr

d0 : B
d0 = tt

sealed se : Sub B [Υ υa ↦ d0]

g : B
g = se

yes : (P : Pr → Type 0) → let F : B → B → Pr = elim L {0} (λ _. B → B → Pr) (λ y x. elim B {0} (λ _. Pr) (elim B {0} (λ _. Pr) (mk x tt) (mk x ff) x) (mk x x) y) (λ _ h y x. h y x) (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) in (K : ([Υ υa] → P (mk tt tt) → P (F tt g)) → B) → (Q : B → Type 0) → Q (K (λ [Υ υa]. λ v. v)) → P (F tt tt) → P (mk tt tt)
yes = λ P K Q u w. w

no : (P : Pr → Type 0) → let F : B → B → Pr = elim L {0} (λ _. B → B → Pr) (λ y x. elim B {0} (λ _. Pr) (elim B {0} (λ _. Pr) (mk x tt) (mk x ff) x) (mk x x) y) (λ _ h y x. h y x) (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) in (K : ([Υ υa] → P (mk tt tt) → P (F tt g)) → B) → (Q : B → Type 0) → Q (K (λ [Υ υa]. λ v. v)) → P (F tt tt) → P (mk g tt)
no = λ P K Q u w. w

-- What a call came to at one variable is not its value at another of that depth.

data Pr : Type 0 where
  mk : B → B → Pr

d0 : B
d0 = tt

g : Ext (i. B) [] → B
g = λ l. l @ 0

yes : (P : Pr → Type 0) → (w : B) → let F : B → B → Pr = elim L {0} (λ _. B → B → Pr) (λ y x. elim B {0} (λ _. Pr) (elim B {0} (λ _. Pr) (mk x tt) (mk x ff) x) (mk d0 w) y) (λ _ h y x. h y x) (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) in (K : ((x : Path B tt tt) → P (mk tt tt) → P (F tt (g (⟨i⟩ x @ i)))) → B) → (Q : B → Type 0) → Q (K (λ x v. v)) → (x : Path B tt tt) → P (F tt tt) → P (mk (g (⟨i⟩ x @ i)) tt)
yes = λ P w K Q u x v. v

no : (P : Pr → Type 0) → (w : B) → let F : B → B → Pr = elim L {0} (λ _. B → B → Pr) (λ y x. elim B {0} (λ _. Pr) (elim B {0} (λ _. Pr) (mk x tt) (mk x ff) x) (mk d0 w) y) (λ _ h y x. h y x) (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) in (K : ((x : Path B tt tt) → P (mk tt tt) → P (F tt (g (⟨i⟩ x @ i)))) → B) → (Q : B → Type 0) → Q (K (λ x v. v)) → (x : Path B ff ff) → P (F tt tt) → P (mk (g (⟨i⟩ x @ i)) tt)
no = λ P w K Q u x v. v

-- An argument that has come to data before the call gives way in the frame as in the key.

data Pr : Type 0 where
  mk : B → B → Pr

d0 : B
d0 = tt

sealed se : Sub B [Υ υa ↦ d0]

g : B
g = se

yes : (P : Pr → Type 0) → let F : B → B → Pr = elim L {0} (λ _. B → B → Pr) (λ y x. elim B {0} (λ _. Pr) (mk x tt) (mk x x) y) (λ _ h y x. elim B {0} (λ _. Pr) (h y x) (h y x) x) (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) in (K : (P (mk ff tt) → P (F tt ff)) → ([Υ υa] → P (mk tt tt) → P (F tt g)) → B) → (Q : B → Type 0) → Q (K (λ v. v) (λ [Υ υa]. λ v. v)) → P (F tt tt) → P (mk tt tt)
yes = λ P K Q u w. w

no : (P : Pr → Type 0) → let F : B → B → Pr = elim L {0} (λ _. B → B → Pr) (λ y x. elim B {0} (λ _. Pr) (mk x tt) (mk x x) y) (λ _ h y x. elim B {0} (λ _. Pr) (h y x) (h y x) x) (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons (cons nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) in (K : (P (mk ff tt) → P (F tt ff)) → ([Υ υa] → P (mk tt tt) → P (F tt g)) → B) → (Q : B → Type 0) → Q (K (λ v. v) (λ [Υ υa]. λ v. v)) → P (F tt tt) → P (mk g tt)
no = λ P K Q u w. w

-- A head form that names a variable is not carried over a face to a call that names it no more.

data Pr : Type 0 where
  mk : B → B → Pr

g : Ext (i. B) [] → B
g = λ l. l @ 0

F : Path B tt tt → B → Pr
F = λ a w. mk (a @ 0) tt

yes : (P : Pr → Type 0) → (w : B) → (x : Path B tt tt) → P (F (⟨_⟩ tt) w) → P (mk (g (⟨j⟩ x @ j)) tt)
yes = λ P w. let junk : (z : B) → (y : Path B tt tt) → (p : Path (Path B (g (⟨j⟩ y @ j)) tt) (⟨_⟩ tt) (⟨_⟩ tt)) → (i : 𝕀) → B = λ z y p (i : 𝕀). let v : Pr = F (p @ i) w in let e : P v → P (mk tt tt) = λ c. c in let h : [i = 0] → P v → P v = λ [i = 0]. λ c. c in tt in λ x c. c

no : (P : Pr → Type 0) → (w : B) → (x : Path B ff ff) → P (F (⟨_⟩ tt) w) → P (mk (g (⟨j⟩ x @ j)) tt)
no = λ P w. let junk : (z : B) → (y : Path B tt tt) → (p : Path (Path B (g (⟨j⟩ y @ j)) tt) (⟨_⟩ tt) (⟨_⟩ tt)) → (i : 𝕀) → B = λ z y p (i : 𝕀). let v : Pr = F (p @ i) w in let e : P v → P (mk tt tt) = λ c. c in let h : [i = 0] → P v → P v = λ [i = 0]. λ c. c in tt in λ x c. c

-- Functions that are equal at one type are not taken for equal at another.

data Pr (A : Type 0) : Type 0 where
  mk : Bx A → B → Pr A

data Eq (A : Type 0) (a : A) : (b : A) → Type 0 where
  refl : Eq A a a

d0 : B
d0 = tt

U3 : Type 0
U3 = U → U → U

B3 : Type 0
B3 = B → B → B

g : Bx U3
g = bx (λ a b. a)

ev : N → B
ev = λ n. elim N {0} (λ _. B) tt (λ _ h. h) n

T : (A : Type 0) → Bx A → Pr A → Type 0
T = λ A y p. elim Pr {1} A (λ _. Type 0) (λ x _. Eq (Bx A) y x) p

yes : Eq (Bx B3) (bx (λ a b. b)) (bx (λ a b. b))
yes = let w : Eq B tt (ev (\nat 16384)) = refl in let F : (Pr U3 → Pr U3) → Bx U3 → Pr U3 = λ k x. k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (mk x d0)))))))))))))))))))))))))))))))))))))))) in let k : Pr U3 → Pr U3 = λ r. r in let F2 : (Pr B3 → Pr B3) → Bx B3 → Pr B3 = λ k x. k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (mk x d0)))))))))))))))))))))))))))))))))))))))) in let k2 : Pr B3 → Pr B3 = λ r. r in let e0 : Eq (Bx U3) (bx (λ a b. record {})) g = refl in let p0 : T U3 (bx (λ a b. b)) (F k (bx (λ a b. record {}))) = refl in let p1 : T U3 (bx (λ a b. b)) (F k (bx (λ a b. b))) = refl in let e1 : T U3 (bx (λ a b. b)) (F k g) = refl in the (T B3 (bx (λ a b. b)) (F2 k2 (bx (λ a b. b)))) refl

no : Eq (Bx B3) (bx (λ a b. b)) (bx (λ a b. a))
no = let w : Eq B tt (ev (\nat 16384)) = refl in let F : (Pr U3 → Pr U3) → Bx U3 → Pr U3 = λ k x. k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (mk x d0)))))))))))))))))))))))))))))))))))))))) in let k : Pr U3 → Pr U3 = λ r. r in let F2 : (Pr B3 → Pr B3) → Bx B3 → Pr B3 = λ k x. k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (k (mk x d0)))))))))))))))))))))))))))))))))))))))) in let k2 : Pr B3 → Pr B3 = λ r. r in let e0 : Eq (Bx U3) (bx (λ a b. record {})) g = refl in let p0 : T U3 (bx (λ a b. b)) (F k (bx (λ a b. record {}))) = refl in let p1 : T U3 (bx (λ a b. b)) (F k (bx (λ a b. b))) = refl in let e1 : T U3 (bx (λ a b. b)) (F k g) = refl in the (T B3 (bx (λ a b. b)) (F2 k2 (bx (λ a b. a)))) refl

-- A hypothesis that code makes has the sort of its field: the first of two, where the second is stuck.

data T | F : Type 0 where
  leaf : T
  wrap : T → T
  two : T → T → T
  node : F → T
  end : F
  again : F → F
  pair : F → F → F
  item : T → F → F

Q : B → Type 0
Q = λ e. Path B e e

X : B → Type 0
X = λ e. {p : Q e; w : B}

cnt : N → N
cnt = λ n. elim N {0} (λ _. N) (\nat 0) (λ _ r. plus r (\nat 2)) n

agains : N → F → F
agains = λ n x. elim N {0} (λ _. F) x (λ _ r. again r) n

fF : F → X ff → X ff
fF = λ s. elim F {0} (λ _. X tt → X tt) (λ _. X ff → X ff) (λ acc. acc) (λ a ha acc. ha acc) (λ a ha b hb acc. ha (hb acc)) (λ a ha acc. acc) (λ acc. the (X ff) (record {p = acc.p; w = acc.p @ 0})) (λ a ha acc. ha acc) (λ a ha b hb acc. ha (hb acc)) (λ a ha b hb acc. acc) s

yes : (z : F) → (af : X ff) → Path B (fF (pair end z) af).w ff
yes = λ z af. let wm : Path N (cnt (\nat 4000)) (\nat 8000) = ⟨_⟩ \nat 8000 in let u1 : elim B {1} (λ _. Type 0) {} {} (fF (pair (agains (\nat 1) end) (again end)) (the (X ff) (record {p = ⟨_⟩ ff; w = tt}))).w → {} = λ x. x in let u2 : elim B {1} (λ _. Type 0) {} {} (fF (pair (agains (\nat 2) end) (again end)) (the (X ff) (record {p = ⟨_⟩ ff; w = tt}))).w → {} = λ x. x in let u3 : elim B {1} (λ _. Type 0) {} {} (fF (pair (agains (\nat 3) end) (again end)) (the (X ff) (record {p = ⟨_⟩ ff; w = tt}))).w → {} = λ x. x in let u4 : elim B {1} (λ _. Type 0) {} {} (fF (pair (agains (\nat 4) end) (again end)) (the (X ff) (record {p = ⟨_⟩ ff; w = tt}))).w → {} = λ x. x in ⟨_⟩ ff

no : (z : F) → (af : X ff) → Path B (fF (pair end z) af).w tt
no = λ z af. let wm : Path N (cnt (\nat 4000)) (\nat 8000) = ⟨_⟩ \nat 8000 in let u1 : elim B {1} (λ _. Type 0) {} {} (fF (pair (agains (\nat 1) end) (again end)) (the (X ff) (record {p = ⟨_⟩ ff; w = tt}))).w → {} = λ x. x in let u2 : elim B {1} (λ _. Type 0) {} {} (fF (pair (agains (\nat 2) end) (again end)) (the (X ff) (record {p = ⟨_⟩ ff; w = tt}))).w → {} = λ x. x in let u3 : elim B {1} (λ _. Type 0) {} {} (fF (pair (agains (\nat 3) end) (again end)) (the (X ff) (record {p = ⟨_⟩ ff; w = tt}))).w → {} = λ x. x in let u4 : elim B {1} (λ _. Type 0) {} {} (fF (pair (agains (\nat 4) end) (again end)) (the (X ff) (record {p = ⟨_⟩ ff; w = tt}))).w → {} = λ x. x in ⟨_⟩ tt

-- The same: the second of two is stuck.

data T | F : Type 0 where
  leaf : T
  wrap : T → T
  two : T → T → T
  node : F → T
  end : F
  again : F → F
  pair : F → F → F
  item : T → F → F

Q : B → Type 0
Q = λ e. Path B e e

X : B → Type 0
X = λ e. {p : Q e; w : B}

cnt : N → N
cnt = λ n. elim N {0} (λ _. N) (\nat 0) (λ _ r. plus r (\nat 2)) n

agains : N → F → F
agains = λ n x. elim N {0} (λ _. F) x (λ _ r. again r) n

fF : F → X ff → X ff
fF = λ s. elim F {0} (λ _. X tt → X tt) (λ _. X ff → X ff) (λ acc. acc) (λ a ha acc. ha acc) (λ a ha b hb acc. ha (hb acc)) (λ a ha acc. acc) (λ acc. the (X ff) (record {p = acc.p; w = acc.p @ 0})) (λ a ha acc. ha acc) (λ a ha b hb acc. ha (hb acc)) (λ a ha b hb acc. acc) s

yes : (z : F) → (af : X ff) → Path B (fF (pair (again end) z) af).w ff
yes = λ z af. let wm : Path N (cnt (\nat 4000)) (\nat 8000) = ⟨_⟩ \nat 8000 in let u1 : elim B {1} (λ _. Type 0) {} {} (fF (pair (agains (\nat 1) end) (again end)) (the (X ff) (record {p = ⟨_⟩ ff; w = tt}))).w → {} = λ x. x in let u2 : elim B {1} (λ _. Type 0) {} {} (fF (pair (agains (\nat 2) end) (again end)) (the (X ff) (record {p = ⟨_⟩ ff; w = tt}))).w → {} = λ x. x in let u3 : elim B {1} (λ _. Type 0) {} {} (fF (pair (agains (\nat 3) end) (again end)) (the (X ff) (record {p = ⟨_⟩ ff; w = tt}))).w → {} = λ x. x in let u4 : elim B {1} (λ _. Type 0) {} {} (fF (pair (agains (\nat 4) end) (again end)) (the (X ff) (record {p = ⟨_⟩ ff; w = tt}))).w → {} = λ x. x in ⟨_⟩ ff

no : (z : F) → (af : X ff) → Path B (fF (pair (again end) z) af).w tt
no = λ z af. let wm : Path N (cnt (\nat 4000)) (\nat 8000) = ⟨_⟩ \nat 8000 in let u1 : elim B {1} (λ _. Type 0) {} {} (fF (pair (agains (\nat 1) end) (again end)) (the (X ff) (record {p = ⟨_⟩ ff; w = tt}))).w → {} = λ x. x in let u2 : elim B {1} (λ _. Type 0) {} {} (fF (pair (agains (\nat 2) end) (again end)) (the (X ff) (record {p = ⟨_⟩ ff; w = tt}))).w → {} = λ x. x in let u3 : elim B {1} (λ _. Type 0) {} {} (fF (pair (agains (\nat 3) end) (again end)) (the (X ff) (record {p = ⟨_⟩ ff; w = tt}))).w → {} = λ x. x in let u4 : elim B {1} (λ _. Type 0) {} {} (fF (pair (agains (\nat 4) end) (again end)) (the (X ff) (record {p = ⟨_⟩ ff; w = tt}))).w → {} = λ x. x in ⟨_⟩ tt

-- A hypothesis that code unrolls has the sort of its field.

data T | F : Type 0 where
  leaf : T
  wrap : T → T
  two : T → T → T
  node : F → T
  end : F
  again : F → F
  pair : F → F → F
  item : T → F → F

Q : B → Type 0
Q = λ e. Path B e e

X : B → Type 0
X = λ e. {p : Q e; w : B}

cnt : N → N
cnt = λ n. elim N {0} (λ _. N) (\nat 0) (λ _ r. plus r (\nat 2)) n

agains : N → F → F
agains = λ n x. elim N {0} (λ _. F) x (λ _ r. again r) n

fF : F → X ff → X ff
fF = λ s. elim F {0} (λ _. X tt → X tt) (λ _. X ff → X ff) (λ acc. acc) (λ a ha acc. ha acc) (λ a ha b hb acc. ha (hb acc)) (λ a ha acc. acc) (λ acc. the (X ff) (record {p = acc.p; w = acc.p @ 0})) (λ a ha acc. ha acc) (λ a ha b hb acc. ha (hb acc)) (λ a ha b hb acc. acc) s

yes : (z : F) → (af : X ff) → Path B (fF (agains (\nat 30) (pair (again end) z)) af).w ff
yes = λ z af. let wm : Path N (cnt (\nat 4000)) (\nat 8000) = ⟨_⟩ \nat 8000 in let u1 : elim B {1} (λ _. Type 0) {} {} (fF (pair (agains (\nat 1) end) (again end)) (the (X ff) (record {p = ⟨_⟩ ff; w = tt}))).w → {} = λ x. x in let u2 : elim B {1} (λ _. Type 0) {} {} (fF (pair (agains (\nat 2) end) (again end)) (the (X ff) (record {p = ⟨_⟩ ff; w = tt}))).w → {} = λ x. x in let u3 : elim B {1} (λ _. Type 0) {} {} (fF (pair (agains (\nat 3) end) (again end)) (the (X ff) (record {p = ⟨_⟩ ff; w = tt}))).w → {} = λ x. x in let u4 : elim B {1} (λ _. Type 0) {} {} (fF (pair (agains (\nat 4) end) (again end)) (the (X ff) (record {p = ⟨_⟩ ff; w = tt}))).w → {} = λ x. x in ⟨_⟩ ff

no : (z : F) → (af : X ff) → Path B (fF (agains (\nat 30) (pair (again end) z)) af).w tt
no = λ z af. let wm : Path N (cnt (\nat 4000)) (\nat 8000) = ⟨_⟩ \nat 8000 in let u1 : elim B {1} (λ _. Type 0) {} {} (fF (pair (agains (\nat 1) end) (again end)) (the (X ff) (record {p = ⟨_⟩ ff; w = tt}))).w → {} = λ x. x in let u2 : elim B {1} (λ _. Type 0) {} {} (fF (pair (agains (\nat 2) end) (again end)) (the (X ff) (record {p = ⟨_⟩ ff; w = tt}))).w → {} = λ x. x in let u3 : elim B {1} (λ _. Type 0) {} {} (fF (pair (agains (\nat 3) end) (again end)) (the (X ff) (record {p = ⟨_⟩ ff; w = tt}))).w → {} = λ x. x in let u4 : elim B {1} (λ _. Type 0) {} {} (fF (pair (agains (\nat 4) end) (again end)) (the (X ff) (record {p = ⟨_⟩ ff; w = tt}))).w → {} = λ x. x in ⟨_⟩ tt

-- What was dropped above a goal that holds by its type is not remembered as equal.

data LB : Type 0 where
  nl : LB
  cn : B → LB → LB

K : B → B → B
K = λ a b. a

tA : N → Type 0 → Type 0
tA = λ n x. elim N {1} (λ _. Type 0) x (λ _ r. r) n

mkL : N → B → LB
mkL = λ n b. elim N {0} (λ _. LB) (cn b nl) (λ _ r. cn tt r) n

mkM : N → B → LB
mkM = λ n b. elim N {0} (λ _. LB) (cn b nl) (λ _ r. cn (K tt b) r) n

axiom sL : LB → B

DL : LB → B
DL = λ l. sL l

axiom dn : (n : N) → B → tA n {}

axiom seen : (n : N) → tA n {} → B → B

yes : (x y : B) (P : B → Type 0) → P (let a : B = DL (mkL (\nat 20000) x) in seen (\nat 12000) (dn (\nat 12000) a) tt) → P (let a : B = DL (mkM (\nat 20000) y) in seen (\nat 12000) (dn (\nat 12000) a) tt)
yes = λ x y P z. z

no : (x y : B) (P : B → Type 0) → P (let a : B = DL (mkL (\nat 20000) x) in seen (\nat 12000) (dn (\nat 12000) a) a) → P (let a : B = DL (mkM (\nat 20000) y) in seen (\nat 12000) (dn (\nat 12000) a) a)
no = λ x y P z. z

-- A field at hand is the field of that label.

mk : B → B → {c : B; u : B; v : B}
mk = λ a b. record {c = tt; u = a; v = b}

axiom h : B → B → B

yes : (x y : B) (P : B → Type 0) → P (h (mk x y).c (mk x y).u) → P (h tt x)
yes = λ x y P z. z

no : (x y : B) (P : B → Type 0) → P (h (mk x y).c (mk x y).v) → P (h tt x)
no = λ x y P z. z

-- The remainder of a quotient of a quotient of a long numeral.

run : (x : N) → N → N
run = λ x n. elim N {0} (λ _. N) (mod (div (div x (\nat 8)) (\nat 8)) (\nat 1024)) (λ _ r. r) n

yes : Path N (run (\nat 9657802140591758043812442031522928437371194636776843099838260055342219733688083412928987321682880332396927287242805644548901834234972280564072880735127568242460394336247761481999342991210220561304479523441956128812808859393388776484808811910915541232693035534590226711458043242074211993816993921587180335757972232760635320184916654001) (\nat 7000)) (\nat 734)
yes = ⟨_⟩ \nat 734

no : Path N (run (\nat 9657802140591758043812442031522928437371194636776843099838260055342219733688083412928987321682880332396927287242805644548901834234972280564072880735127568242460394336247761481999342991210220561304479523441956128812808859393388776484808811910915541232693035534590226711458043242074211993816993921587180335757972232760635320184916654001) (\nat 7000)) (\nat 735)
no = ⟨_⟩ \nat 735
