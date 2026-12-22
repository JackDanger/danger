λ A P. (n : ℕ) → (q : Path ℕ n n) → (a : A) → (x : E A n) → (hx : P n x) → PathP (i. P n (glue A n q a x i)) hx (coe 0 1 (w. P (q @ w) (fcoe 0 w (z. E A (q @ z)) x)) hx)
