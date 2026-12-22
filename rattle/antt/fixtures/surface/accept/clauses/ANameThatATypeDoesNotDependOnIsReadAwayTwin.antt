-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- PAIRS OF SPELLINGS, all admitted: reject/clauses/ANameThatATypeDoesNotDependOnIsReadAway with each refused function written by its row's remedy, a
-- written motive or, for the `-box` functions, clauses. `k n b : ⊤` converts with `record {}`; each function stands at a type
-- that converts with its plain twin's and gets the twin's verdict (matches §1.3, Law 1).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

record ⊤ : Type 0 where

data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)

data Holds : ℕ → Type 0 where
  holds : (n : ℕ) → Holds n

step : (m : ℕ) → Holds m → Holds (suc m)
step m h = holds (suc m)

data Over : ⊤ → Type 0 where
  over : (t : ⊤) → Over t

record Named : Type 0 where
  a : ℕ

data Least : ℕ → Type 0 where
  none : Least zero
  some : (m : ℕ) → Least (suc m)

data Seg : Type 0 where
  end : ⊤ → Seg
  seg : (t : ⊤) (i : 𝕀) → Seg [ i = 0 ↦ end t | i = 1 ↦ end t ]

data At (u : ⊤) : ℕ → Type 0 where
  at : (m : ℕ) → ℕ → At u m
  up : (m : ℕ) → At u m → At u (suc m)

data AtAType (p : Type 0) : ℕ → Type 0 where
  type-at : (m : ℕ) → ℕ → AtAType p m
  type-up : (m : ℕ) → AtAType p m → AtAType p (suc m)

data AtANumber (p : ℕ) : ℕ → Type 0 where
  number-at : (m : ℕ) → ℕ → AtANumber p m
  number-up : (m : ℕ) → AtANumber p m → AtANumber p (suc m)

data AtALoop (p : Path Seg (end (record {})) (end (record {}))) : ℕ → Type 0 where
  loop-at : (m : ℕ) → ℕ → AtALoop p m
  loop-up : (m : ℕ) → AtALoop p m → AtALoop p (suc m)

data AtAnOver (p : Over (record {})) : ℕ → Type 0 where
  over-at : (m : ℕ) → ℕ → AtAnOver p m
  over-up : (m : ℕ) → AtAnOver p m → AtAnOver p (suc m)

data AtASquare (p : (i j : 𝕀) → ℕ [ ]) : ℕ → Type 0 where
  square-at : (m : ℕ) → ℕ → AtASquare p m
  square-up : (m : ℕ) → AtASquare p m → AtASquare p (suc m)

data AtASquareOfElements (p : (i j : 𝕀) → ⊤ [ ]) : ℕ → Type 0 where
  squareofelements-at : (m : ℕ) → ℕ → AtASquareOfElements p m
  squareofelements-up : (m : ℕ) → AtASquareOfElements p m → AtASquareOfElements p (suc m)

-- (a family with no index: the nested pattern refines `c`, a variable of a parameter)
data BoxOfAType (p : Type 0) (c : ℕ) : Type 0 where
  type-box : Least c → BoxOfAType p c

data BoxOfANumber (p : ℕ) (c : ℕ) : Type 0 where
  number-box : Least c → BoxOfANumber p c

-- UNDER A PRODUCT TYPE
product-nested-plain : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) → AtAType (Over (record {}) × ℕ) n → Holds n
product-nested-plain n b k v = elim v as (λ n' _. Holds n') [ type-at zero j ↦ holds zero | type-at (suc i) j ↦ holds (suc i) | type-up m x ↦ holds (suc m) ]

product-nested : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) → AtAType (Over (k n b) × ℕ) n → Holds n  -- was refused
product-nested n b k v = elim v as (λ n' _. Holds n') [ type-at zero j ↦ holds zero | type-at (suc i) j ↦ holds (suc i) | type-up m x ↦ holds (suc m) ]

product-hypothesis : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) → AtAType (Over (k n b) × ℕ) n → Holds n  -- was refused
product-hypothesis n b k v = elim v as (λ n' _. Holds n') [ type-at m j ↦ holds m | type-up m (x → h) ↦ step m h ]

product-box-plain : (n : ℕ) (c : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (h : Holds n) → BoxOfAType (Over (record {}) × ℕ) c → Holds n
product-box-plain n c b k h (type-box none) = h
product-box-plain n c b k h (type-box (some m)) = h

product-box : (n : ℕ) (c : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (h : Holds n) → BoxOfAType (Over (k n b) × ℕ) c → Holds n  -- was refused
product-box n c b k h (type-box none) = h
product-box n c b k h (type-box (some m)) = h

product-goal : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (d : Over (record {}) × ℕ) → At (record {}) n → Over (k n b) × ℕ  -- was refused
product-goal n b k d v = elim v as (λ _ _. Over (k n b) × ℕ) [ at m j ↦ d | up m (x → h) ↦ d ]

-- UNDER A Σ TYPE, IN ITS FIRST HALF
sigma-left-nested-plain : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) → AtAType ((x : Over (record {})) × ℕ) n → Holds n
sigma-left-nested-plain n b k v = elim v as (λ n' _. Holds n') [ type-at zero j ↦ holds zero | type-at (suc i) j ↦ holds (suc i) | type-up m x ↦ holds (suc m) ]

sigma-left-nested : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) → AtAType ((x : Over (k n b)) × ℕ) n → Holds n  -- was refused
sigma-left-nested n b k v = elim v as (λ n' _. Holds n') [ type-at zero j ↦ holds zero | type-at (suc i) j ↦ holds (suc i) | type-up m x ↦ holds (suc m) ]

sigma-left-hypothesis : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) → AtAType ((x : Over (k n b)) × ℕ) n → Holds n  -- was refused
sigma-left-hypothesis n b k v = elim v as (λ n' _. Holds n') [ type-at m j ↦ holds m | type-up m (x → h) ↦ step m h ]

sigma-left-box-plain : (n : ℕ) (c : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (h : Holds n) → BoxOfAType ((x : Over (record {})) × ℕ) c → Holds n
sigma-left-box-plain n c b k h (type-box none) = h
sigma-left-box-plain n c b k h (type-box (some m)) = h

sigma-left-box : (n : ℕ) (c : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (h : Holds n) → BoxOfAType ((x : Over (k n b)) × ℕ) c → Holds n  -- was refused
sigma-left-box n c b k h (type-box none) = h
sigma-left-box n c b k h (type-box (some m)) = h

sigma-left-goal : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (d : (x : Over (record {})) × ℕ) → At (record {}) n → (x : Over (k n b)) × ℕ  -- was refused
sigma-left-goal n b k d v = elim v as (λ _ _. (x : Over (k n b)) × ℕ) [ at m j ↦ d | up m (x → h) ↦ d ]

-- UNDER A Σ TYPE, IN ITS SECOND HALF
sigma-right-nested-plain : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) → AtAType ((x : ℕ) × Over (record {})) n → Holds n
sigma-right-nested-plain n b k v = elim v as (λ n' _. Holds n') [ type-at zero j ↦ holds zero | type-at (suc i) j ↦ holds (suc i) | type-up m x ↦ holds (suc m) ]

sigma-right-nested : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) → AtAType ((x : ℕ) × Over (k n b)) n → Holds n  -- was refused
sigma-right-nested n b k v = elim v as (λ n' _. Holds n') [ type-at zero j ↦ holds zero | type-at (suc i) j ↦ holds (suc i) | type-up m x ↦ holds (suc m) ]

sigma-right-hypothesis : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) → AtAType ((x : ℕ) × Over (k n b)) n → Holds n  -- was refused
sigma-right-hypothesis n b k v = elim v as (λ n' _. Holds n') [ type-at m j ↦ holds m | type-up m (x → h) ↦ step m h ]

sigma-right-box-plain : (n : ℕ) (c : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (h : Holds n) → BoxOfAType ((x : ℕ) × Over (record {})) c → Holds n
sigma-right-box-plain n c b k h (type-box none) = h
sigma-right-box-plain n c b k h (type-box (some m)) = h

sigma-right-box : (n : ℕ) (c : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (h : Holds n) → BoxOfAType ((x : ℕ) × Over (k n b)) c → Holds n  -- was refused
sigma-right-box n c b k h (type-box none) = h
sigma-right-box n c b k h (type-box (some m)) = h

sigma-right-goal : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (d : (x : ℕ) × Over (record {})) → At (record {}) n → (x : ℕ) × Over (k n b)  -- was refused
sigma-right-goal n b k d v = elim v as (λ _ _. (x : ℕ) × Over (k n b)) [ at m j ↦ d | up m (x → h) ↦ d ]

-- UNDER A PATH TYPE, IN THE TYPE AND IN BOTH ENDS
path-type-nested-plain : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) → AtAType (Path (Over (record {})) (over (record {})) (over (record {}))) n → Holds n
path-type-nested-plain n b k v = elim v as (λ n' _. Holds n') [ type-at zero j ↦ holds zero | type-at (suc i) j ↦ holds (suc i) | type-up m x ↦ holds (suc m) ]

path-type-nested : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) → AtAType (Path (Over (k n b)) (over (k n b)) (over (k n b))) n → Holds n
path-type-nested n b k v = elim v as (λ n' _. Holds n') [ type-at zero j ↦ holds zero | type-at (suc i) j ↦ holds (suc i) | type-up m x ↦ holds (suc m) ]

path-type-hypothesis : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) → AtAType (Path (Over (k n b)) (over (k n b)) (over (k n b))) n → Holds n
path-type-hypothesis n b k v = elim v as (λ n' _. Holds n') [ type-at m j ↦ holds m | type-up m (x → h) ↦ step m h ]

path-type-box-plain : (n : ℕ) (c : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (h : Holds n) → BoxOfAType (Path (Over (record {})) (over (record {})) (over (record {}))) c → Holds n
path-type-box-plain n c b k h (type-box none) = h
path-type-box-plain n c b k h (type-box (some m)) = h

path-type-box : (n : ℕ) (c : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (h : Holds n) → BoxOfAType (Path (Over (k n b)) (over (k n b)) (over (k n b))) c → Holds n  -- was refused
path-type-box n c b k h (type-box none) = h
path-type-box n c b k h (type-box (some m)) = h

path-type-goal : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (d : Path (Over (record {})) (over (record {})) (over (record {}))) → At (record {}) n → Path (Over (k n b)) (over (k n b)) (over (k n b))  -- was refused
path-type-goal n b k d v = elim v as (λ _ _. Path (Over (k n b)) (over (k n b)) (over (k n b))) [ at m j ↦ d | up m (x → h) ↦ d ]

-- UNDER A PROJECTION OF A DECLARED RECORD
projection-nested-plain : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → Named) → AtANumber (g (record {})).a n → Holds n
projection-nested-plain n b k g v = elim v as (λ n' _. Holds n') [ number-at zero j ↦ holds zero | number-at (suc i) j ↦ holds (suc i) | number-up m x ↦ holds (suc m) ]

projection-nested : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → Named) → AtANumber (g (k n b)).a n → Holds n  -- was refused
projection-nested n b k g v = elim v as (λ n' _. Holds n') [ number-at zero j ↦ holds zero | number-at (suc i) j ↦ holds (suc i) | number-up m x ↦ holds (suc m) ]

projection-hypothesis : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → Named) → AtANumber (g (k n b)).a n → Holds n  -- was refused
projection-hypothesis n b k g v = elim v as (λ n' _. Holds n') [ number-at m j ↦ holds m | number-up m (x → h) ↦ step m h ]

projection-box-plain : (n : ℕ) (c : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → Named) (h : Holds n) → BoxOfANumber (g (record {})).a c → Holds n
projection-box-plain n c b k g h (number-box none) = h
projection-box-plain n c b k g h (number-box (some m)) = h

projection-box : (n : ℕ) (c : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → Named) (h : Holds n) → BoxOfANumber (g (k n b)).a c → Holds n  -- was refused
projection-box n c b k g h (number-box none) = h
projection-box n c b k g h (number-box (some m)) = h

projection-goal : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → Named) → At (record {}) n → Holds (g (k n b)).a  -- was refused
projection-goal n b k g v = elim v as (λ _ _. Holds (g (k n b)).a) [ at m j ↦ holds _ | up m (x → h) ↦ h ]

-- UNDER A COMPONENT OF A PAIR
component-nested-plain : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → ℕ × ℕ) → AtANumber (g (record {})).0 n → Holds n
component-nested-plain n b k g v = elim v as (λ n' _. Holds n') [ number-at zero j ↦ holds zero | number-at (suc i) j ↦ holds (suc i) | number-up m x ↦ holds (suc m) ]

component-nested : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → ℕ × ℕ) → AtANumber (g (k n b)).0 n → Holds n  -- was refused
component-nested n b k g v = elim v as (λ n' _. Holds n') [ number-at zero j ↦ holds zero | number-at (suc i) j ↦ holds (suc i) | number-up m x ↦ holds (suc m) ]

component-hypothesis : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → ℕ × ℕ) → AtANumber (g (k n b)).0 n → Holds n  -- was refused
component-hypothesis n b k g v = elim v as (λ n' _. Holds n') [ number-at m j ↦ holds m | number-up m (x → h) ↦ step m h ]

component-box-plain : (n : ℕ) (c : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → ℕ × ℕ) (h : Holds n) → BoxOfANumber (g (record {})).0 c → Holds n
component-box-plain n c b k g h (number-box none) = h
component-box-plain n c b k g h (number-box (some m)) = h

component-box : (n : ℕ) (c : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → ℕ × ℕ) (h : Holds n) → BoxOfANumber (g (k n b)).0 c → Holds n  -- was refused
component-box n c b k g h (number-box none) = h
component-box n c b k g h (number-box (some m)) = h

component-goal : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → ℕ × ℕ) → At (record {}) n → Holds (g (k n b)).0  -- was refused
component-goal n b k g v = elim v as (λ _ _. Holds (g (k n b)).0) [ at m j ↦ holds _ | up m (x → h) ↦ h ]

-- UNDER THE SCRUTINEE OF AN ELIMINATOR THAT IS STUCK
stuck-eliminator-nested-plain : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → ℕ) → AtANumber (elim (g (record {})) [ zero ↦ zero | suc j ↦ j ]) n → Holds n
stuck-eliminator-nested-plain n b k g v = elim v as (λ n' _. Holds n') [ number-at zero j ↦ holds zero | number-at (suc i) j ↦ holds (suc i) | number-up m x ↦ holds (suc m) ]

stuck-eliminator-nested : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → ℕ) → AtANumber (elim (g (k n b)) [ zero ↦ zero | suc j ↦ j ]) n → Holds n  -- was refused
stuck-eliminator-nested n b k g v = elim v as (λ n' _. Holds n') [ number-at zero j ↦ holds zero | number-at (suc i) j ↦ holds (suc i) | number-up m x ↦ holds (suc m) ]

stuck-eliminator-hypothesis : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → ℕ) → AtANumber (elim (g (k n b)) [ zero ↦ zero | suc j ↦ j ]) n → Holds n  -- was refused
stuck-eliminator-hypothesis n b k g v = elim v as (λ n' _. Holds n') [ number-at m j ↦ holds m | number-up m (x → h) ↦ step m h ]

stuck-eliminator-box-plain : (n : ℕ) (c : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → ℕ) (h : Holds n) → BoxOfANumber (elim (g (record {})) [ zero ↦ zero | suc j ↦ j ]) c → Holds n
stuck-eliminator-box-plain n c b k g h (number-box none) = h
stuck-eliminator-box-plain n c b k g h (number-box (some m)) = h

stuck-eliminator-box : (n : ℕ) (c : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → ℕ) (h : Holds n) → BoxOfANumber (elim (g (k n b)) [ zero ↦ zero | suc j ↦ j ]) c → Holds n  -- was refused
stuck-eliminator-box n c b k g h (number-box none) = h
stuck-eliminator-box n c b k g h (number-box (some m)) = h

stuck-eliminator-goal : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → ℕ) → At (record {}) n → Holds (elim (g (k n b)) [ zero ↦ zero | suc j ↦ j ])  -- was refused
stuck-eliminator-goal n b k g v = elim v as (λ _ _. Holds (elim (g (k n b)) [ zero ↦ zero | suc j ↦ j ])) [ at m j ↦ holds _ | up m (x → h) ↦ h ]

-- UNDER A CASE OF AN ELIMINATOR THAT IS STUCK
stuck-case-nested-plain : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → ℕ) (w : ℕ) → AtANumber (elim w [ zero ↦ g (record {}) | suc j ↦ j ]) n → Holds n
stuck-case-nested-plain n b k g w v = elim v as (λ n' _. Holds n') [ number-at zero j ↦ holds zero | number-at (suc i) j ↦ holds (suc i) | number-up m x ↦ holds (suc m) ]

stuck-case-nested : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → ℕ) (w : ℕ) → AtANumber (elim w [ zero ↦ g (k n b) | suc j ↦ j ]) n → Holds n  -- was refused
stuck-case-nested n b k g w v = elim v as (λ n' _. Holds n') [ number-at zero j ↦ holds zero | number-at (suc i) j ↦ holds (suc i) | number-up m x ↦ holds (suc m) ]

stuck-case-hypothesis : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → ℕ) (w : ℕ) → AtANumber (elim w [ zero ↦ g (k n b) | suc j ↦ j ]) n → Holds n  -- was refused
stuck-case-hypothesis n b k g w v = elim v as (λ n' _. Holds n') [ number-at m j ↦ holds m | number-up m (x → h) ↦ step m h ]

stuck-case-box-plain : (n : ℕ) (c : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → ℕ) (w : ℕ) (h : Holds n) → BoxOfANumber (elim w [ zero ↦ g (record {}) | suc j ↦ j ]) c → Holds n
stuck-case-box-plain n c b k g w h (number-box none) = h
stuck-case-box-plain n c b k g w h (number-box (some m)) = h

stuck-case-box : (n : ℕ) (c : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → ℕ) (w : ℕ) (h : Holds n) → BoxOfANumber (elim w [ zero ↦ g (k n b) | suc j ↦ j ]) c → Holds n  -- was refused
stuck-case-box n c b k g w h (number-box none) = h
stuck-case-box n c b k g w h (number-box (some m)) = h

stuck-case-goal : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → ℕ) (w : ℕ) → At (record {}) n → Holds (elim w [ zero ↦ g (k n b) | suc j ↦ j ])  -- was refused
stuck-case-goal n b k g w v = elim v as (λ _ _. Holds (elim w [ zero ↦ g (k n b) | suc j ↦ j ])) [ at m j ↦ holds _ | up m (x → h) ↦ h ]

-- UNDER A PATH CONSTRUCTOR
path-constructor-nested-plain : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) → AtALoop (λ i. seg (record {}) i) n → Holds n
path-constructor-nested-plain n b k v = elim v as (λ n' _. Holds n') [ loop-at zero j ↦ holds zero | loop-at (suc i) j ↦ holds (suc i) | loop-up m x ↦ holds (suc m) ]

path-constructor-nested : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) → AtALoop (λ i. seg (k n b) i) n → Holds n  -- was refused
path-constructor-nested n b k v = elim v as (λ n' _. Holds n') [ loop-at zero j ↦ holds zero | loop-at (suc i) j ↦ holds (suc i) | loop-up m x ↦ holds (suc m) ]

path-constructor-hypothesis : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) → AtALoop (λ i. seg (k n b) i) n → Holds n  -- was refused
path-constructor-hypothesis n b k v = elim v as (λ n' _. Holds n') [ loop-at m j ↦ holds m | loop-up m (x → h) ↦ step m h ]

-- UNDER A `coe` THAT IS STUCK, IN ITS LINE AND IN ITS ARGUMENT
coercion-nested-plain : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (r : 𝕀) (g : (t : ⊤) → Over t) → AtAnOver (coe 0 r (_. Over (record {})) (g (record {}))) n → Holds n
coercion-nested-plain n b k r g v = elim v as (λ n' _. Holds n') [ over-at zero j ↦ holds zero | over-at (suc i) j ↦ holds (suc i) | over-up m x ↦ holds (suc m) ]

coercion-nested : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (r : 𝕀) (g : (t : ⊤) → Over t) → AtAnOver (coe 0 r (_. Over (k n b)) (g (k n b))) n → Holds n  -- was refused
coercion-nested n b k r g v = elim v as (λ n' _. Holds n') [ over-at zero j ↦ holds zero | over-at (suc i) j ↦ holds (suc i) | over-up m x ↦ holds (suc m) ]

coercion-hypothesis : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (r : 𝕀) (g : (t : ⊤) → Over t) → AtAnOver (coe 0 r (_. Over (k n b)) (g (k n b))) n → Holds n  -- was refused
coercion-hypothesis n b k r g v = elim v as (λ n' _. Holds n') [ over-at m j ↦ holds m | over-up m (x → h) ↦ step m h ]

-- UNDER A SQUARE
square-nested-plain : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → ℕ) → AtASquare (λ i j. g (record {})) n → Holds n
square-nested-plain n b k g v = elim v as (λ n' _. Holds n') [ square-at zero j ↦ holds zero | square-at (suc i) j ↦ holds (suc i) | square-up m x ↦ holds (suc m) ]

square-nested : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → ℕ) → AtASquare (λ i j. g (k n b)) n → Holds n  -- was refused
square-nested n b k g v = elim v as (λ n' _. Holds n') [ square-at zero j ↦ holds zero | square-at (suc i) j ↦ holds (suc i) | square-up m x ↦ holds (suc m) ]

square-hypothesis : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → ℕ) → AtASquare (λ i j. g (k n b)) n → Holds n  -- was refused
square-hypothesis n b k g v = elim v as (λ n' _. Holds n') [ square-at m j ↦ holds m | square-up m (x → h) ↦ step m h ]

-- UNDER A SQUARE IN `⊤`
square-of-elements-nested-plain : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) → AtASquareOfElements (λ i j. record {}) n → Holds n
square-of-elements-nested-plain n b k v = elim v as (λ n' _. Holds n') [ squareofelements-at zero j ↦ holds zero | squareofelements-at (suc i) j ↦ holds (suc i) | squareofelements-up m x ↦ holds (suc m) ]

square-of-elements-nested : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) → AtASquareOfElements (λ i j. k n b) n → Holds n  -- was refused
square-of-elements-nested n b k v = elim v as (λ n' _. Holds n') [ squareofelements-at zero j ↦ holds zero | squareofelements-at (suc i) j ↦ holds (suc i) | squareofelements-up m x ↦ holds (suc m) ]

square-of-elements-hypothesis : (n : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) → AtASquareOfElements (λ i j. k n b) n → Holds n  -- was refused
square-of-elements-hypothesis n b k v = elim v as (λ n' _. Holds n') [ squareofelements-at m j ↦ holds m | squareofelements-up m (x → h) ↦ step m h ]

-- BESIDE `n` ITSELF: THE ARGUMENT DEPENDS ON `n`, THE PART DOES NOT. (Admitted before too. A motive that only passed the name over would rename `n` in `k n b`, which is then ill typed.)
-- Under a pair
data BoxOfAPair (p : ⊤ × ℕ) (c : ℕ) : Type 0 where
  pair-box : Least c → BoxOfAPair p c

beside-the-index-box-plain : (n : ℕ) (c : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) → BoxOfAPair (record {}, n) c → ℕ
beside-the-index-box-plain n c b k (pair-box none) = zero
beside-the-index-box-plain n c b k (pair-box (some m)) = m

beside-the-index-box : (n : ℕ) (c : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) → BoxOfAPair (k n b, n) c → ℕ
beside-the-index-box n c b k (pair-box none) = zero
beside-the-index-box n c b k (pair-box (some m)) = m

-- Under an application
beside-the-index-applied-box-plain : (n : ℕ) (c : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → ℕ → ℕ) → BoxOfANumber (g (record {}) n) c → ℕ
beside-the-index-applied-box-plain n c b k g (number-box none) = zero
beside-the-index-applied-box-plain n c b k g (number-box (some m)) = m

beside-the-index-applied-box : (n : ℕ) (c : ℕ) (b : Fin n) (k : (m : ℕ) → Fin m → ⊤) (g : ⊤ → ℕ → ℕ) → BoxOfANumber (g (k n b) n) c → ℕ
beside-the-index-applied-box n c b k g (number-box none) = zero
beside-the-index-applied-box n c b k g (number-box (some m)) = m

-- WHAT DRAFTS OF THE WALK GOT WRONG. Each of these was admitted before the walk, and must stay so.
-- What is eliminated unfolds to an introduction: `(λ i. zero) i` is left for the kernel, which infers no type of it
abbrev constant-line : ℕ → Path ℕ zero zero
constant-line n = λ i. zero

a-line-applied : (n : ℕ) (i : 𝕀) → AtANumber ((constant-line n) i) n → ℕ
a-line-applied n i v = elim v as (λ _ _. ℕ) [ number-at m j ↦ m | number-up m x ↦ m ]

-- The body of an extension type is evaluated by itself: a panic
a-line-type : (n : ℕ) (f : ℕ → ⊤) → AtAType ((z : 𝕀) → Over (f n) [ ]) n → ℕ
a-line-type n f v = elim v as (λ _ _. ℕ) [ type-at m j ↦ j | type-up m x ↦ m ]

-- `(boxed φ).0` is well typed only under `φ`, and is evaluated outside it: a panic
abbrev Pair : Type 0
Pair = ℕ × ℕ

abbrev Composite : (φ : 𝔽) → Type 0
Composite φ = hcom 0 1 Pair [ φ ↦ _. Pair ]

abbrev boxed : (φ : 𝔽) → Composite φ
boxed φ = ([ φ ↦ (zero, zero) ], (zero, zero))

abbrev Fn : ℕ → Type 0
Fn zero = ⊤ → ℕ
Fn (suc k) = ⊤ → ℕ

under-a-face : (φ : 𝔽) (n : ℕ) (f : ℕ → ⊤) (h : (a : ℕ) → Fn a) → AtANumber (hcom 0 1 (h zero (f n)) [ φ ↦ _. h (boxed φ).0 (f n) ]) n → ℕ
under-a-face φ n f h v = elim v as (λ _ _. ℕ) [ number-at m j ↦ zero | number-up m x ↦ m ]

-- A definition drops the name, at a type with 2²⁴ leaves (so many, so that the wrong order meets a limit): the part is read along its type before the definition is unfolded
abbrev T0 : Type 0
T0 = ⊤

abbrev t0 : T0
t0 = record {}

abbrev T1 : Type 0
T1 = T0 × T0

abbrev t1 : T1
t1 = (t0, t0)

abbrev T2 : Type 0
T2 = T1 × T1

abbrev t2 : T2
t2 = (t1, t1)

abbrev T3 : Type 0
T3 = T2 × T2

abbrev t3 : T3
t3 = (t2, t2)

abbrev T4 : Type 0
T4 = T3 × T3

abbrev t4 : T4
t4 = (t3, t3)

abbrev T5 : Type 0
T5 = T4 × T4

abbrev t5 : T5
t5 = (t4, t4)

abbrev T6 : Type 0
T6 = T5 × T5

abbrev t6 : T6
t6 = (t5, t5)

abbrev T7 : Type 0
T7 = T6 × T6

abbrev t7 : T7
t7 = (t6, t6)

abbrev T8 : Type 0
T8 = T7 × T7

abbrev t8 : T8
t8 = (t7, t7)

abbrev T9 : Type 0
T9 = T8 × T8

abbrev t9 : T9
t9 = (t8, t8)

abbrev T10 : Type 0
T10 = T9 × T9

abbrev t10 : T10
t10 = (t9, t9)

abbrev T11 : Type 0
T11 = T10 × T10

abbrev t11 : T11
t11 = (t10, t10)

abbrev T12 : Type 0
T12 = T11 × T11

abbrev t12 : T12
t12 = (t11, t11)

abbrev T13 : Type 0
T13 = T12 × T12

abbrev t13 : T13
t13 = (t12, t12)

abbrev T14 : Type 0
T14 = T13 × T13

abbrev t14 : T14
t14 = (t13, t13)

abbrev T15 : Type 0
T15 = T14 × T14

abbrev t15 : T15
t15 = (t14, t14)

abbrev T16 : Type 0
T16 = T15 × T15

abbrev t16 : T16
t16 = (t15, t15)

abbrev T17 : Type 0
T17 = T16 × T16

abbrev t17 : T17
t17 = (t16, t16)

abbrev T18 : Type 0
T18 = T17 × T17

abbrev t18 : T18
t18 = (t17, t17)

abbrev T19 : Type 0
T19 = T18 × T18

abbrev t19 : T19
t19 = (t18, t18)

abbrev T20 : Type 0
T20 = T19 × T19

abbrev t20 : T20
t20 = (t19, t19)

abbrev T21 : Type 0
T21 = T20 × T20

abbrev t21 : T21
t21 = (t20, t20)

abbrev T22 : Type 0
T22 = T21 × T21

abbrev t22 : T22
t22 = (t21, t21)

abbrev T23 : Type 0
T23 = T22 × T22

abbrev t23 : T23
t23 = (t22, t22)

abbrev T24 : Type 0
T24 = T23 × T23

abbrev t24 : T24
t24 = (t23, t23)

record Large : Type 0 where
  a : T24
  b : ⊤

abbrev large : ℕ → Large
large n = record { a = t24; b = record {} }

data AtALarge (p : Large) : ℕ → Type 0 where
  large-at : (m : ℕ) → AtALarge p m
  large-up : (m : ℕ) → AtALarge p m → AtALarge p (suc m)

a-definition-drops-the-name : (n : ℕ) → AtALarge (large n) n → ℕ
a-definition-drops-the-name n v = elim v as (λ _ _. ℕ) [ large-at m ↦ m | large-up m x ↦ m ]
