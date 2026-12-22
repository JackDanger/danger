(P : (n : ℕ) → E n → Type 0) → (n : ℕ) → (q : Path ℕ n n) → (x : E n) → (hx : P n x) → PathP (i. P n (glue n q x i)) hx (coe 0 1 (w. P (q @ w) (fcoe 0 w (z. E (q @ z)) x)) hx)
