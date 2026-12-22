-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- What is refused: a round trip by `refl` at a variable, and formers that break one law. Each former below differs from `good` in one field.
from std.Path use ◌≡◌, refl
from std.Nat use ℕ
from std.Bool use Bool, true
from std.Option use Option
from std.List use List
from std.Former use Former, one_more, this, option, list, children, build

at-an-option : (o : Option ℕ) → build (option this) ℕ ((option this).shape ℕ o) (children (option this) ℕ o) ≡ o
at-an-option o = refl

at-a-list : (xs : List ℕ) → build (list this) ℕ ((list this).shape ℕ xs) (children (list this) ℕ xs) ≡ xs
at-a-list xs = refl

-- admitted: the form of the others is sound
abbrev good : Former {0}
good = record { Of = λ X. X × X; Shape = Unit {0}; count = λ _ n. one_more (one_more n); shape = λ X x. tt; put = λ X x n t. (x.0, (x.1, t)); get = λ X a n v. ((v.0, v.1.0), v.1.1); map = λ X Y h x. (h x.0, h x.1); get-put = λ X x n t. refl; put-get = λ X a n v. refl; get-map = λ X Y h a n v. refl }

-- put loses a child: refused at get-put and at put-get
abbrev loses : Former {0}
loses = record { Of = λ X. X × X; Shape = Unit {0}; count = λ _ n. one_more (one_more n); shape = λ X x. tt; put = λ X x n t. (x.0, (x.0, t)); get = λ X a n v. ((v.0, v.1.0), v.1.1); map = λ X Y h x. (h x.0, h x.1); get-put = λ X x n t. refl; put-get = λ X a n v. refl; get-map = λ X Y h a n v. refl }

-- put makes a child up: refused at put-get alone
abbrev doubles : Former {0}
doubles = record { Of = λ X. X; Shape = Unit {0}; count = λ _ n. one_more (one_more n); shape = λ X x. tt; put = λ X x n t. (x, (x, t)); get = λ X a n v. (v.0, v.1.1); map = λ X Y h x. h x; get-put = λ X x n t. refl; put-get = λ X a n v. refl; get-map = λ X Y h a n v. refl }

-- put loses what is no child: refused at get-put alone
abbrev forgets : Former {0}
forgets = record { Of = λ X. X × Bool; Shape = Unit {0}; count = λ _ n. one_more n; shape = λ X x. tt; put = λ X x n t. (x.0, t); get = λ X a n v. ((v.0, true), v.1); map = λ X Y h x. (h x.0, x.1); get-put = λ X x n t. refl; put-get = λ X a n v. refl; get-map = λ X Y h a n v. refl }

-- map disagrees with the rows: refused at get-map alone
abbrev swaps : Former {0}
swaps = record { Of = λ X. X × X; Shape = Unit {0}; count = λ _ n. one_more (one_more n); shape = λ X x. tt; put = λ X x n t. (x.0, (x.1, t)); get = λ X a n v. ((v.0, v.1.0), v.1.1); map = λ X Y h x. (h x.1, h x.0); get-put = λ X x n t. refl; put-get = λ X a n v. refl; get-map = λ X Y h a n v. refl }
