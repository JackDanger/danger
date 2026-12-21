// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a run that decides counts is the same whatever the display answers.

use crate::elab::seen::{DISPLAY, Display};
use crate::session::{ArgumentPlace, CheckOptions, MemoryModules, WantedArgument, check_modules};

/// Each declaration with its status, and what its elaboration and the kernel counted.
type Told = Vec<(String, String, [u64; 4])>;

fn under(display: Display, texts: Vec<String>, with: fn(CheckOptions) -> CheckOptions) -> Told {
    antt_terms::with_large_stack(move |stack| {
        DISPLAY.set(display);
        let roots: Vec<String> = (0..texts.len()).map(|k| format!("lib.M{k}")).collect();
        let mut modules = MemoryModules(roots.iter().cloned().zip(texts).collect());
        let opts = with(CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        });
        let checked = check_modules(&roots, &mut modules, opts).expect("it opens");
        let told = (checked.modules.iter()).flat_map(|m| {
            let name = |d: &str| format!("{}.{d}", m.name);
            (m.decls.iter()).map(move |d| {
                let (steps, bytes) = (d.steps, d.memory.elaboration_peak_charged_bytes);
                let counted = [
                    steps.elaboration,
                    steps.largest_task.elaboration,
                    bytes,
                    steps.kernel,
                ];
                (name(&d.name), format!("{:?}", d.status), counted)
            })
        });
        told.collect()
    })
}

fn alike(one: &Told, other: &Told, what: &str) {
    let apart = (one.iter().zip(other)).find(|(a, b)| a != b);
    assert_eq!(
        apart, None,
        "{what}: steps, those of the largest task, bytes, the kernel's steps"
    );
    assert_eq!(one.len(), other.len(), "{what}");
}

fn alike_under_every_display(texts: Vec<String>) -> Told {
    use Display::{AsItIs, Long, Mute, OutOfReach, WithImplicits};
    let [first, others @ ..] = std::thread::scope(|s| {
        [AsItIs, Mute, Long, OutOfReach, WithImplicits]
            .map(|display| (display, texts.clone()))
            .map(|(display, texts)| s.spawn(move || (display, under(display, texts, |it| it))))
            .map(|run| run.join().expect("it ends"))
    });
    for (display, other) in others {
        alike(&first.1, &other, &format!("{display:?}"));
    }
    first.1
}

/// A dropped refusal of `rw`, notes of `search`, prints under clauses, and holes, one of them beside a parent instance.
const TRIES: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  true false : Bool

data P (a b : Bool) : Type 0 where
  p : P a b

data Q : Type 0 where
  q : Q

abbrev not : Bool → Bool
not true = false
not false = true

abbrev k : ℕ → Bool → Bool
k n b = elim n [ zero ↦ not (not b) | suc m ↦ not b ]

shut : Bool → Bool
shut b = not (not b)

lem : (x : Bool) → Path Bool (not (not (not x))) (not x)
lem true = λ i. false
lem false = λ i. true

any : (x y : Bool) → P x y
any x y = p

idf : {A : Type 0} → A → A
idf x = x

w : (n : ℕ) (b : Bool) → P (shut b) (k n b) → Q
w n b x = q

record R : Type 0 where
  a : Bool
  proof : P a a

hint : (n : ℕ) (b : Bool) → Q
hint n b = w n b (first_of (rw (lem b), search (any)))

abbrev note : (n : ℕ) (b : Bool) → Q
note n b = first_of (search (w n b (search (any, idf b))), search (q))

abbrev field : (r : R) → P r.a r.a
field r = search (idf r.proof)

bytes : (n m : ℕ) (b : Bool) → Q
bytes zero m b = w m b (first_of (search (q), search (any)))
bytes (suc zero) m b = w m b (first_of (search (q), search (any)))
bytes (suc (suc n)) m b = w m b (first_of (search (q), search (any)))

record S : Type 0 where
  x : Bool
  y : Bool

again : (n m : ℕ) (s : S) (c : Bool) → Path Bool s.x c → P c (elim m as (λ _. Bool) [ zero ↦ c | suc j ↦ s.y ]) → P s.x (elim m as (λ _. Bool) [ zero ↦ s.x | suc j ↦ s.y ])
again zero m s c e h = rw e h
again (suc n) m s c e h = rw e h

record Noted (r : R) : Type 0 where
  it : Path (P r.a r.a) (search (idf r.proof)) r.proof

abbrev calls : (n : ℕ) (b : Bool) → P b b
calls zero b = p
calls (suc n) b = search (calls n _)

holes : (n : ℕ) (b : Bool) (r : R) → P b b → Q
holes zero b r x = idf ?
holes (suc n) b r x = w n b ?

record Semi (A : Type 0) : Type 0 where
  op : A → A → A

record Mon (A : Type 0) : Type 0 where
  semi : Semi A

instance abbrev mon_semi : {A : Type 0} ⦃m : Mon A⦄ → Semi A
mon_semi ⦃m⦄ = m.semi

twice : {A : Type 0} ⦃s : Semi A⦄ → A → A
twice ⦃s⦄ x = s.op x x

parent : (A : Type 0) ⦃m : Mon A⦄ (x : A) → Path A (twice x) x
parent A x = idf ?
";

#[test]
fn dropped_tries_notes_and_holes_count_alike() {
    let plain = alike_under_every_display(vec![TRIES.into()]);
    let refused: Vec<_> = plain.iter().filter(|d| d.1 == "Rejected").collect();
    assert!(refused.is_empty(), "{refused:?}");
    let folded = under(Display::AsItIs, vec![TRIES.into()], |it| CheckOptions {
        folds: Some(|_| true),
        ..it
    });
    alike(&plain, &folded, "folds");
    let in_parts = under(Display::AsItIs, vec![TRIES.into()], |mut it| {
        let (of, place) = ("lib.M0.P".into(), ArgumentPlace::FromTheEnd(0));
        it.parts_of_the_goal.push(WantedArgument { of, place });
        it
    });
    alike(&plain, &in_parts, "parts of the goal");
    let with_heads = under(Display::AsItIs, vec![TRIES.into()], |it| CheckOptions {
        heads: Some(|_| true),
        ..it
    });
    alike(&plain, &with_heads, "heads");
}

#[test]
fn a_note_shows_the_recursive_call() {
    antt_terms::with_large_stack(move |stack| {
        let checked = crate::session::check_file_with(TRIES, CheckOptions::on(stack));
        let calls = checked.decls.iter().find(|d| d.name == "calls");
        let notes = &calls.expect("a declaration").notes;
        let shown = |note: &str| note.contains("others read: `calls n b`");
        assert!(notes.iter().any(|it| shown(&it.1.to_string())), "{notes:?}");
    });
}

/// Whether these get a run for words goes by their prints.
const REFUSED: &str = "
dep : (b c : Bool) (x : P (shut b) (not c)) → Path (P (shut b) (not c)) x x
dep b c x = λ i. x

eat : {A : Type 0} {x : A} → Path A x x → Q
eat a = q

left : (b c : Bool) (h : P b c) (o : P (shut b) c) → P b c × Q
left b c h o = (h, eat (dep b c o))

app : {A : Type 0} → (A → Q) → A → Q
app f a = f a

lifted : (m : ℕ) (b c : Bool) (e : Path Bool (not c) b) → Q × P (k m c) b
lifted m b c e = (app (λ (y : P _ b). ?) (any (unfold shut in idf {A = Bool} (shut b)) b), rw e (any _ _))
";

#[test]
fn a_run_for_words_leaves_nothing_behind() {
    let text = format!("{TRIES}{REFUSED}");
    alike_under_every_display(vec![text.clone()]);
    let shown = antt_terms::with_large_stack(move |stack| {
        let checked = crate::session::check_file_with(&text, CheckOptions::on(stack));
        let lifted = checked.decls.last().expect("a declaration");
        assert!(lifted.errors[0].words().contains("`k`"));
        lifted.goals[0].context_text()
    });
    assert!(shown.contains("lifted.@unfold-1"), "{shown}");
}

#[test]
fn a_goal_is_shown_alike_under_a_limit_that_the_run_just_meets() {
    let (deep, close) = ("Bool → F (".repeat(30), ")".repeat(30));
    let text = format!(
        "{TRIES}
data F (A : Type 0) : Type 0 where
  f : A → F A

abbrev even : ℕ → Bool
even zero = true
even (suc n) = not (even n)

abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

at : {{A : Type 0}} (b : A) → Path A b b → Q
at b x = q

burn : Path Bool (even (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero)))))))))))) true → Q
burn e = q

t : (b : {deep}Bool{close}) → Q × Q
t b = (at b ?, burn (λ i. true))
"
    );
    antt_terms::with_large_stack(move |stack| {
        let under = |bytes| {
            let limits = antt_terms::store::Limits::on(stack).with_max_bytes(bytes);
            let checked = crate::session::check_file_with(&text, CheckOptions::under(limits));
            let t = checked.decls.last().expect("a declaration");
            let held = t.memory.elaboration_peak_charged_bytes;
            (t.status, t.goals[0].goal_text(), held)
        };
        let free = under(u64::MAX);
        let held = free.2;
        assert_eq!(free.0, crate::session::Status::HasHoles);
        assert_eq!(under(held), free);
        // (so as a module it has a file that serves other budgets too)
        let room = super::axioms::Room::new("after-the-result");
        let alone = |bytes| {
            let limits = antt_terms::store::Limits::on(stack).with_max_bytes(bytes);
            let cache = crate::session::Cache {
                dir: room.0.join(format!("{bytes}")),
                threads: 0,
            };
            let (file, root) = (cache.path_of("lib.M"), ["lib.M".to_string()]);
            let opts = CheckOptions {
                allow_holes: true,
                cache: Some(cache),
                ..CheckOptions::under(limits)
            };
            let mut modules =
                MemoryModules([(root[0].clone(), text.clone())].into_iter().collect());
            check_modules(&root, &mut modules, opts).expect("it opens");
            let file = std::fs::read(file).expect("written");
            let head = crate::artifact::Header::parse(&file).expect("a head");
            Vec::from_iter(head.made_under.iter().map(|it| it.bytes_alone))
        };
        assert_eq!(alone(1 << 30), [false]);
        assert_eq!(alone(held), [false]);
    });
}

#[test]
fn the_refused_and_the_unfinished_fixtures_count_alike() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures");
    let areas = [
        "clauses",
        "core",
        "cubical",
        "hits",
        "holes",
        "records",
        "signatures",
    ];
    let folders = (areas.iter().map(|area| format!("surface/reject/{area}")))
        .chain(["surface/report", "surface/accept/holes", "calls"].map(String::from));
    let mut files: Vec<_> = folders
        .flat_map(|folder| std::fs::read_dir(root.join(folder)).expect("a folder of fixtures"))
        .map(|entry| entry.expect("an entry").path())
        .filter(|file| file.extension().is_some_and(|it| it == "antt"))
        .collect();
    files.sort();
    let read = |file| std::fs::read_to_string(file).expect("readable");
    let told = alike_under_every_display(files.iter().map(read).collect());
    assert!(told.len() > 5_000);
}
