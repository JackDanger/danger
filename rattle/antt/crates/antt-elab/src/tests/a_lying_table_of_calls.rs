// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a session carries for its read-back serves what is shown alone. So a table that lies gets nothing false admitted.
//! (An ill-typed call can stop the evaluator, which ends that declaration as an internal error, and no other.)

use crate::elab::shown_calls::LIE;
use crate::session::{Status, check_file};
use antt_terms::globals::Def;
use antt_terms::published::Items;
use antt_terms::syntax::DefId;
use antt_text::readback::{ArgumentFrom, EliminatorOf};

/// Each `f…` is false, and `f1` to `f3` would pass if `No`'s call could be taken for `Yes`'s.
const TEXT: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data ⊥ : Type 0 where

data Act : Type 0 where
  goto : ℕ → Act
  fork : Act → Act → Act

abbrev No : (ℕ → Act) → ℕ → Act → Type 0
No f zero x = ⊥
No f (suc k) (goto n) = No f k (f n)
No f (suc k) (fork x y) = No f k x × No f k y

abbrev Yes : (ℕ → Act) → ℕ → Act → Type 0
Yes f zero x = ℕ
Yes f (suc k) (goto n) = Yes f k (f n)
Yes f (suc k) (fork x y) = Yes f k x × Yes f k y

abbrev same : {A : Type 0} → A → A
same u = u

f1 : (f : ℕ → Act) → Yes f 3 (f 0) → No f 5 (fork (goto 0) (goto 0))
f1 f p = (same p, same p)

f2 : (f : ℕ → Act) → Yes f 3 (f 0) → No f 5 (fork (goto 0) (goto 0))
f2 f p = let q : Yes f 3 (f 0) = p in (assumption, assumption)

f3 : (f : ℕ → Act) → No f 5 (fork (goto 0) (goto 0)) → Yes f 3 (f 0)
f3 f p = let q = p.0 in q

f4 : (f : ℕ → Act) → No f 5 (fork (goto 0) (goto 0)) → ⊥
f4 f p = same p.0

f5 : (f : ℕ → Act) → No f 5 (fork (goto 0) (goto 0)) → ℕ
f5 f p = p.now

f6 : (f : ℕ → Act) → No f 5 (fork (goto 0) (goto 0)) → ℕ
f6 f (p, q, r) = zero

hole : (f : ℕ → Act) → No f 5 (fork (goto 0) (goto 0))
hole f = (?, ?)

after : ℕ
after = zero
";

#[test]
fn a_table_that_lies_gets_nothing_false_admitted() {
    let lies: [fn(Items<'_>, EliminatorOf) -> EliminatorOf; 9] = [
        |_, it| it,
        |items, it| {
            let yes = |d: Option<&Def>| d.is_some_and(|d| d.name.ends_with(".Yes"));
            let function = DefId(items.defs().iter().position(yes).expect("declared") as u32);
            EliminatorOf { function, ..it }
        },
        |_, mut it| {
            it.args.reverse();
            it
        },
        |_, mut it| {
            it.args[0] = ArgumentFrom::Env(u32::MAX);
            it
        },
        |_, mut it| {
            it.args.insert(0, ArgumentFrom::After(7));
            it
        },
        |_, mut it| {
            it.args.truncate(1);
            it
        },
        |_, it| EliminatorOf {
            function: DefId(u32::MAX / 2),
            ..it
        },
        |_, mut it| {
            it.args.push(ArgumentFrom::After(it.after));
            it.after += 1;
            it
        },
        |_, mut it| {
            for from in &mut it.args {
                if let ArgumentFrom::Con(c, _) = from {
                    c.con += 9;
                }
            }
            it
        },
    ];
    for (k, lie) in lies.into_iter().enumerate() {
        antt_terms::with_large_stack(move |stack| {
            LIE.set(lie);
            let checked = check_file(TEXT, stack);
            assert!(checked.stopped.is_none(), "lie {k}: {:?}", checked.stopped);
            for d in &checked.decls {
                let is_false = d.name.starts_with('f') || d.name == "hole";
                assert_eq!(
                    d.status == Status::Admitted,
                    !is_false,
                    "lie {k}: {}",
                    d.name
                );
            }
        });
    }
}
