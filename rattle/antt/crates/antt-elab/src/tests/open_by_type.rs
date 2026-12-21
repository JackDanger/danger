// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `open t use …`: the type of the value says which fields the names are.

use super::modules::{Tree, refused_in, run_as};
use crate::elab::error::ElabError;
use crate::session::{CheckOptions, NoModules, Status, check_with};

const LIB: (&str, &str) = ("antt-project.json", r#"{"name":"lib"}"#);

/// Two records with one operator, under these fixities.
fn records(left: &str, right: &str) -> String {
    format!(
        "pub data N : Type 0 where\n  z : N\n\n\
         pub record Left : Type 0 where\n  {left} 7 ◌∙◌\n  pub ◌∙◌ : N → N → N\n  hidden : N\n\n\
         pub record Right : Type 0 where\n  {right} 7 ◌∙◌\n  pub ◌∙◌ : N → N → N\n"
    )
}

/// A type that stands for `record`, a record that holds a value of it, and a function.
fn values(record: &str) -> String {
    format!(
        "from lib.R use {record}\n\nabbrev pub Ops : Type 0\nOps = {record}\n\n\
         pub record Box : Type 0 where\n  pub ops : Ops\n\npub same : Box → Box\nsame b = b\n"
    )
}

/// A text that names neither record. Each statement holds only if the operator groups to the left.
fn reader(line: &str) -> String {
    format!(
        "from lib.R use N\nfrom lib.V use Box, same\n\npub kept : Box → Box\nkept b = same b\n\nmod _ (b : Box) where\n  {line}\n\n  \
         pub t : (x : N) → Id N (x ∙ x ∙ x) ((x ∙ x) ∙ x)\n  t x = refl\n"
    )
}

/// The same in a `where` block.
fn in_a_clause(line: &str) -> String {
    format!(
        "from lib.R use N\nfrom lib.V use Box, same\n\npub kept : Box → Box\nkept b = same b\n\npub t : Box → N → N\nt b x = x\n  where\n    {line}\n\n    \
         grouped : Id N (x ∙ x ∙ x) ((x ∙ x) ∙ x)\n    grouped = refl\n"
    )
}

const LINES: [&str; 5] = [
    "open b.ops use ◌∙◌",
    "open b use ops.{◌∙◌}",
    "open b use ops.◌∙◌",
    "open (same b).ops use ◌∙◌",
    "open same b use ops.{◌∙◌}",
];

/// A check over the cache says what a check from nothing says: after the fixity of the record has changed, after the value's type has come to be another record, and
/// after an edit of the file itself, over which the line comes from its record.
#[test]
fn over_the_cache_an_opened_operator_has_the_fixity_that_it_has_from_nothing() {
    let readers = [reader, in_a_clause].map(|reader| LINES.map(|line| (line, reader)));
    for (n, (line, reader)) in readers.into_iter().flatten().enumerate() {
        let tree = Tree::new(
            &format!("open-by-type-{n}"),
            &[
                LIB,
                ("src/R.antt", &records("infixl", "infixr")),
                ("src/V.antt", &values("Left")),
                ("src/U.antt", &reader(line)),
            ],
        );
        let more = format!("{}\npub more : Type 0\nmore = N\n", reader(line));
        for (file, text, admitted) in [
            ("src/U.antt", reader(line), true),
            ("src/U.antt", more.clone(), true),
            ("src/R.antt", records("infixr", "infixr"), false),
            ("src/R.antt", records("infixl", "infixr"), true),
            ("src/V.antt", values("Right"), false),
            ("src/U.antt", reader(line), false),
            ("src/R.antt", records("infixl", "infixl"), true),
            ("src/U.antt", more, true),
            ("src/V.antt", values("Left"), true),
        ] {
            std::fs::write(tree.path(file), &text).expect("written");
            let from_nothing = refused_in(&tree, &["U"], false);
            assert_eq!(
                from_nothing.is_empty(),
                admitted,
                "{line}: {from_nothing:?}"
            );
            for _ in 0..2 {
                assert_eq!(
                    refused_in(&tree, &["U"], true),
                    from_nothing,
                    "{line}: {text}"
                );
            }
        }
    }
}

/// Ahead of the text below the line the match has no recursive call, and a case `z`, where `o` is an `L`. With the call the match has no such case, and `o` is an `R`. The controls: a
/// fixity line; one record in both cases.
#[test]
fn a_line_that_opens_another_record_than_was_found_ahead_is_refused() {
    let text = "record R : Type 0 where\n  infixr 6 ◌∙◌\n  ◌∙◌ : N → N → N\n\nabbrev T : N → Type 0\nT z = L\nT (s n) = R\n\n\
                data Fin : N → Type 0 where\n  fz : {n : N} → Fin (s n)\n  fs : {n : N} → Fin n → Fin (s n)\n\n\
                data D : N → Type 0 where\n  c0 : (m : N) → D m\n  c : (m : N) → D m → D m\n\n\
                f : (n : N) (b : Fin n) → D n → T n → N\nf n b (c0 m) o = z\nf (s n) fz (c m d) o = z\nf n b (c m d) o = f n b d o ∙ z ∙ z\n  where\n    open o use ◌∙◌\n";
    let all = antt_terms::store::Limits::DEFAULT_MAX_STEPS;
    let (status, errors, _) = told(text, false, all);
    assert_eq!(
        (status, &errors[..]),
        (Status::Rejected, &["Scope ◌∙◌".into()][..])
    );
    for (this, that) in [
        ("    open o", "    infixl 6 ◌∙◌\n    open o"),
        ("T z = L", "T z = R"),
    ] {
        assert_eq!(
            told(&text.replace(this, that), false, all).0,
            Status::Admitted
        );
    }
}

/// Ahead of the text below it the line's first search stops at its bound, and the second opens `L`. So it is in the function's own run, though `computed` has been computed there: a call
/// is a task of its own. `grouped` holds of `L`'s operator, and of `R`'s under no fixity line.
#[test]
fn a_line_opens_the_record_that_was_found_ahead() {
    let text = "record R : Type 0 where\n  infixr 6 ◌∙◌\n  ◌∙◌ : N → N → N\n\nrecord Packed : Type 1 where\n  T : Type 0\n  value : T\n\n\
                abbrev unpacked : (p : Packed) → p.T\nunpacked p = p.value\n\nabbrev add : N → N → N\nadd z b = b\nadd (s a) b = s (add a b)\n\n\
                abbrev mul : N → N → N\nmul z b = z\nmul (s a) b = add b (mul a b)\n\nabbrev drop : N → N\ndrop z = z\ndrop (s n) = drop n\n\n\
                abbrev Same : N → N → Type 0\nSame a b = (i : 𝕀) → N [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev dear : N\ndear = drop (mul 60 60)\n\n\
                abbrev by_r : R → Same dear z → Packed\nby_r m p = record { T = R; value = m }\n\nabbrev by_l : L → Packed\nby_l m = record { T = L; value = m }\n\n\
                f : L → R → N\nf m n = unfold sealed in z\n  where\n    computed : Same dear z\n    computed i = z\n\n    \
                open unpacked (first_of (search (by_r n) steps 800, search (by_l m))) use ◌∙◌\n\n    \
                grouped : Same (n.◌∙◌ (n.◌∙◌ z z) z) (n.◌∙◌ (n.◌∙◌ z z) z)\n    grouped i = z ∙ z ∙ z\n";
    let all = antt_terms::store::Limits::DEFAULT_MAX_STEPS;
    let with_a_line = text.replace("    open unpacked", "    infixl 6 ◌∙◌\n    open unpacked");
    for text in [text, &with_a_line] {
        assert_eq!(told(text, false, all).0, Status::Rejected);
        let of_l = text.replace("n.◌∙◌", "m.◌∙◌");
        assert_eq!(told(&of_l, false, all).0, Status::Admitted);
    }
}

/// The reading that finds which modules a text needs types nothing, and knows no fixity of an opened operator. It still reads every name: a leaf that
/// is used behind such an operator counts as used, and one that nothing uses as unused.
#[test]
fn the_unused_leaves_of_a_text_with_an_opened_operator_are_exact() {
    let (records, values) = (records("infixl", "infixr"), values("Left"));
    for reader in [
        "from lib.R use N, z, Right\nfrom lib.V use Box\n\nmod _ (b : Box) where\n  open b use ops.{◌∙◌}\n\n  pub t : N → N\n  t x = x ∙ x ∙ z\n",
        "from lib.R use N, z, Right\nfrom lib.V use Box\n\npub t : Box → N → N\nt b x = x ∙ x ∙ z\n  where\n    open b use ops.{◌∙◌}\n",
    ] {
        let files = [("lib.R", &*records), ("lib.V", &values), ("lib.U", reader)];
        let above = run_as(&files, "lib.App", "from lib.U use t\n");
        let below = (above.modules.iter().find(|m| m.name == "lib.U")).expect("it is reported");
        let itself = run_as(&files[..2], "lib.U", reader);
        assert!(above.accepted() && itself.accepted());
        for unused in [&below.unused, &itself.unused] {
            let unused: Vec<_> = unused.iter().map(|at| at.text(reader)).collect();
            assert_eq!(unused, ["Right"]);
        }
    }
}

const SIDES: &str = "data N : Type 0 where\n  z : N\n  s : N → N\n\ndata Side : Type 0 where\n  l : Side\n  r : Side\n\n\
                     record L : Type 0 where\n  infixl 6 ◌∙◌\n  ◌∙◌ : N → N → N\n  e : N\n\nabbrev Of : Side → Type 0\nOf l = L\nOf r = N\n\n\
                     wrong : Type 0\nwrong = Type 0\n\nsealed : Type 0\nsealed = L\n\n";

/// Of `f` in `text`: its status, each error's kind and place and each note, and whether it stands by its signature.
fn told(text: &str, allow_holes: bool, max_steps: u64) -> (Status, Vec<String>, bool) {
    let text = format!("{SIDES}{text}");
    antt_terms::with_large_stack(move |stack| {
        let limits = antt_terms::store::Limits::on(stack).with_max_steps(max_steps);
        let options = CheckOptions {
            allow_holes,
            ..CheckOptions::under(limits)
        };
        let c = check_with(&text, "lib.U", &mut NoModules, options);
        let mut named = c.decls.iter().filter(|d| d.name == "f");
        let f = named.next().expect("it is reported");
        assert!(named.next().is_none() && c.stopped.is_none(), "{text}");
        let said = |e: &ElabError| format!("{:?} {}", e.kind, e.span.text(&text));
        let notes = f.notes.iter().map(|(_, words)| words.clone());
        let said = f.errors.iter().map(said).chain(notes);
        // (a place may hold the right side, with the operator or without)
        let said = said.map(|said| said.replace(" ∙ e", ""));
        (f.status, said.collect(), f.assumed)
    })
}

/// A line that lists an operator is asked about before the text below it is read, and one that lists none is not. The function gets the same status, errors and notes
/// either way, with holes allowed too: where the question finds nothing, the function's own run reports.
#[test]
fn an_operator_in_the_list_of_a_where_blocks_line_moves_no_verdict() {
    let all = antt_terms::store::Limits::DEFAULT_MAX_STEPS;
    for (head, value, status) in [
        ("f : L → N\nf m", "m", Status::Admitted),
        ("f : (d : Side) → Of d → N\nf d m", "m", Status::Rejected),
        ("f : N → N\nf m", "m", Status::Rejected),
        ("f : L → z\nf m", "m", Status::Rejected),
        ("f : _ → N\nf m", "m", Status::Unsolved),
        ("f : ? → N\nf m", "m", Status::Rejected),
        ("f : L → ?\nf m", "m", Status::HasHoles),
        ("f : Side → L → N\nf l m = z\nf z m", "m", Status::Rejected),
        (
            "f : Side → L → N\nf l m n = z\nf r m n",
            "m",
            Status::Rejected,
        ),
        ("f : Side → L → N\nf r m", "m", Status::Rejected),
        ("f : N → N\nf z = z\nf (s (n → m))", "m", Status::Rejected),
        (
            "f : Side → L → N\nf l m = z\nf r m = z\nf l m",
            "m",
            Status::Rejected,
        ),
        ("f : Id Side l r → L → N\nf refl m", "m", Status::Rejected),
        ("f : N → L → N\nf (s n) m = z\nf l m", "m", Status::Rejected),
        ("f : {! L !} → N\nf m", "m", Status::Rejected),
        (
            "f : (p : Side × N) → Id Side p.0 l → Of p.0 → N\nf p refl m",
            "m",
            Status::Admitted,
        ),
        ("f : L → N\nf m", "m.e", Status::Rejected),
        ("f : L → N\nf m", "m.nope", Status::Rejected),
        ("f : wrong → L → N\nf w m", "m", Status::Skipped),
    ] {
        let text = |list: &str| {
            let body = if list == "e" { "e" } else { "e ∙ e ∙ e" };
            format!("{head} = {body}\n  where\n    open {value} use {list}\n")
        };
        assert_eq!(told(&text("e"), false, all).0, status, "{head}");
        for holes in [false, true] {
            let (without, with) = (
                told(&text("e"), holes, all),
                told(&text("e, ◌∙◌"), holes, all),
            );
            assert_eq!(without, with, "{head}, {value}, {holes}");
        }
    }
}

/// A term is read once, where the line stands: what is wrong with it is told there, and a written signature `_` still says nothing.
#[test]
fn a_term_that_a_where_block_opens_is_refused_at_its_place() {
    let all = antt_terms::store::Limits::DEFAULT_MAX_STEPS;
    let same = "same : L → N → L\nsame m n = m\n\n";
    for (block, said) in [
        ("open same m z use e", None),
        ("open s m.e use e", Some("ExpectedRecord s m.e")),
        ("open same l z use e", Some("ConstructorOfWrongType l")),
        ("open same m _ use e", Some("CannotInfer _")),
        (
            "open record { e = z } use e",
            Some("CannotInfer record { e = z }"),
        ),
        ("open f m use e", Some("Scope f")),
        (
            "k : _\n    k = m\n\n    open k use e",
            Some("CannotInfer _"),
        ),
    ] {
        for list in ["use e", "use e, ◌∙◌"] {
            let block = block.replace("use e", list);
            let text = format!("{same}f : L → N\nf m = e\n  where\n    {block}\n");
            let errors = told(&text, false, all).1;
            assert_eq!(errors.first().map(String::as_str), said, "{block}");
        }
    }
}

/// A goal below such a line shows the term, which can be pasted, and not the name that antt made for it.
#[test]
fn a_goal_shows_the_term_that_a_where_block_opens() {
    let text = format!(
        "{SIDES}same : L → L\nsame m = m\n\nf : L → N\nf m = g ?\n  where\n    open same m use e\n\n    g : Id N e e → N\n    g p = z\n"
    );
    let c = run_as(&[], "lib.U", &text);
    let f = c.decls.iter().find(|d| d.name == "f").expect("reported");
    let goal = f.goals[0].goal.as_ref().expect("it has a type");
    assert_eq!(goal.glued, "Id N (same m).e (same m).e");
}

/// A function with a text that was not parsed is refused at the operator that it uses, though nothing reads that text: under a face that cannot hold, in a pattern. A fixity
/// line avoids it. An operator of a line above the function that was refused is not taken for one of these.
#[test]
fn a_text_that_was_not_parsed_is_never_admitted() {
    let all = antt_terms::store::Limits::DEFAULT_MAX_STEPS;
    let never = "f : (i : 𝕀) → [ i = 0 ∧ i = 1 ] → L → K → N\nf i m n =";
    let text = |head: &str, lines: &str| {
        format!(
            "record K : Type 0 where\n  ◌⊕◌ : N → N → N\n  ◌*◌ : N → N → N\n\nopen z use ◌*◌\n\n{head}\n  where\n    {lines}\n"
        )
    };
    let both = "open m use ◌∙◌\n    open n use ◌⊕◌";
    let at = |part: &str| (Status::Rejected, format!("Scope {part}"));
    for (head, lines, wanted) in [
        (format!("{never} z ∙ ∙ z"), both.to_string(), at("∙")),
        (format!("{never} z ∙ z"), both.to_string(), at("∙")),
        (format!("{never} z ⊕ z"), both.to_string(), at("⊕")),
        (
            "f : N → L → K → N\nf l m n = z".to_string(),
            format!("{both}\n    g : N → N\n    g (x ∙ y) = z"),
            at("∙"),
        ),
    ] {
        let (status, said, _) = told(&text(&head, &lines), false, all);
        assert_eq!((status, said[0].clone()), wanted, "{head}");
    }
    let told = |body: &str, lines: &str| told(&text(&format!("{never} {body}"), lines), false, all);
    assert_eq!(told("z", both).0, Status::Admitted);
    let declared = format!("infixl 6 ◌∙◌\n    {both}");
    assert_eq!(told("z ∙ z", &declared).0, Status::Admitted);
    assert!(told("z * z", both).1[0].starts_with("not checked: `◌*◌`"));
}

/// Under a sealed type the text below the line was not parsed, so the trial run with the type unfolded comes to no verdict, and still names the line to write.
#[test]
fn a_trial_run_that_gets_past_the_line_comes_to_no_verdict() {
    let text = "f : sealed → N\nf m = e ∙ e ∙ e\n  where\n    open m use e, ◌∙◌\n";
    let all = antt_terms::store::Limits::DEFAULT_MAX_STEPS;
    let (status, said, _) = told(text, false, all);
    assert_eq!((status, &*said[0]), (Status::Rejected, "ExpectedRecord m"));
    assert!(said[1].contains("came to no verdict") && said[1].contains("`unfolding sealed`"));
    let written = text.replace("N\nf m", "N\nunfolding sealed\nf m");
    assert_eq!(told(&written, false, all).0, Status::Admitted);
}

/// A break in the question is the function's, as a bug of antt's. Over the cache the question is answered from its record, so a break that is planted there is not met.
#[test]
fn the_question_is_answered_from_its_record() {
    use crate::session::{Cache, Fault, FaultAt, check_with_fault};
    let dir = std::env::temp_dir().join(format!("antt-open-ahead-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let broke = |cached: bool, declaration: &str| {
        let text = format!("{SIDES}f : L → N\nf m = e ∙ e ∙ e\n  where\n    open m use ◌∙◌, e\n");
        let cache = cached.then(|| Cache {
            dir: dir.clone(),
            threads: 0,
        });
        let (declaration, at) = (declaration.to_string(), FaultAt::Body);
        antt_terms::with_large_stack(move |stack| {
            let options = CheckOptions {
                cache,
                ..CheckOptions::on(stack)
            };
            let fault = Fault { declaration, at };
            let c = check_with_fault(&text, "lib.U", &mut NoModules, options, fault);
            let f = c.decls.iter().find(|d| d.name == "f").expect("reported");
            (f.status, f.antt_bug())
        })
    };
    assert_eq!(broke(false, "f"), (Status::Rejected, true));
    assert_eq!(broke(true, "none"), (Status::Admitted, false));
    assert_eq!(broke(true, "f"), (Status::Admitted, false));
    let _ = std::fs::remove_dir_all(&dir);
}

/// The question runs under the declaration's limit on steps. One that meets it is told as a limit, and the function does not stand by its signature for it.
#[test]
fn a_limit_that_the_question_meets_is_told_as_a_limit() {
    let text = "abbrev twice : N → N\ntwice z = z\ntwice (s n) = s (s (twice n))\n\nabbrev T : N → Type 0\nT z = L\nT (s n) = T n\n\n\
                abbrev big : N\nbig = twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (s z))))))))))))))))\n\n\
                f : T big → N\nf m = e ∙ e ∙ e\n  where\n    open m use ◌∙◌, e\n";
    assert_eq!(told(text, false, 10_000_000).0, Status::Admitted);
    for holes in [false, true] {
        let (status, errors, stands) = told(text, holes, 20_000);
        assert_eq!((status, stands), (Status::Rejected, false));
        assert!(errors[0].contains("ResourceLimit"), "{errors:?}");
    }
    // (also where the function's own run comes to the unparsed text in fewer steps than the question takes, whatever is refused below it)
    let text = "f : L → (i : 𝕀) → (Side → N) [ ]\nf m i l = z\nf m i r = e ∙ e ∙ e\n  where\n    open m use ◌∙◌, e\n\ng : N → N\ng n = nope\n";
    for (holes, steps) in [false, true]
        .into_iter()
        .flat_map(|holes| (40..200).map(move |n| (holes, n)))
    {
        let (status, errors, stands) = told(text, holes, steps);
        let not_told = errors.iter().any(|e| e.starts_with("Scope"));
        assert!(
            !not_told && !stands && (status == Status::Admitted || !errors.is_empty()),
            "{steps}: {errors:?}"
        );
    }
}

/// Below a line that is refused the check leaves a declaration at the operator, and the reading before it has read the path behind: no fault of antt's.
#[test]
fn a_path_behind_an_operator_of_a_refused_line_is_read_by_the_first_reading_alone() {
    let records = records("infixl", "infixr");
    let reader =
        "from lib.R use N, z\n\nopen z use ◌∙◌\n\npub t : N\nt = let a = z ∙ z in lib.W.w\n";
    let w = "from lib.R use N, z\n\npub w : N\nw = z\n";
    let files = [("lib.R", &*records), ("lib.W", w), ("lib.U", reader)];
    let above = run_as(&files, "lib.App", "from lib.U use t\n");
    assert!(!above.accepted() && above.caught.is_empty());
}

/// Under a header that has a hole the value is not admitted, and its type is known all the same: what writes the operator is read, and has holes as all else in the block has.
#[test]
fn under_a_header_with_a_hole_an_opened_operator_has_its_fixity() {
    let (records, values) = (records("infixl", "infixr"), values("Left"));
    let files = [("lib.R", &*records), ("lib.V", &values)];
    for line in LINES {
        let text = reader(line).replace("(b : Box) where", "(b : Box) (h : ?) where");
        let c = run_as(&files, "lib.U", &text);
        let t = c.decls.iter().find(|d| d.name == "t").expect("reported");
        assert_ne!(t.status, crate::session::Status::Rejected, "{line}");
    }
}

/// A goal lists the names that the line brought, those under a part of a `×` type too.
#[test]
fn a_goal_lists_the_names_of_groups() {
    let records = records("infixl", "infixr");
    let text = "from lib.R use N, Left\n\nmod _ (p : N × Left) where\n  open p use 0 as a, 1.{◌∙◌}\n\n  t : N\n  t = ?\n";
    let c = run_as(&[("lib.R", &records)], "lib.U", text);
    let t = c.decls.iter().find(|d| d.name == "t").expect("reported");
    let listed: Vec<_> = t.goals[0].opened.iter().map(|e| &*e.name).collect();
    assert_eq!(listed, ["a", "◌∙◌"]);
}

/// A variable with projections is that however it is spelled: the line makes no definition of it.
#[test]
fn a_value_is_one_however_it_is_spelled() {
    let (records, values) = (records("infixl", "infixr"), values("Left"));
    let files = [("lib.R", &*records), ("lib.V", &values)];
    for value in ["b.ops", "(b.ops)", "(b).ops", "((b).ops)"] {
        let text = reader(&format!("open {value} use ◌∙◌"));
        let c = run_as(&files, "lib.U", &text);
        let declared: Vec<_> = c.decls.iter().map(|d| &*d.name).collect();
        assert!(c.accepted(), "{value}");
        assert_eq!(declared, ["kept", "t"], "{value}");
    }
}

/// Each refusal is told once, under the line's first name or the definition that it makes, and what uses its names is skipped, in operator form too.
#[test]
fn a_refused_line_is_told_once() {
    let (records, values) = (records("infixl", "infixr"), values("Left"));
    let files = [("lib.R", &*records), ("lib.V", &values)];
    for (value, list, code, at) in [
        ("b", "ops.{◌∙◌, nope}", "record-has-no-field", "nope"),
        ("b", "ops.{◌∙◌, hidden}", "private-field", "hidden"),
        ("b", "nope.{◌∙◌}", "record-has-no-field", "nope"),
        ("b.ops", "◌∙◌.{◌∙◌}", "open-at-no-record", "◌∙◌"),
        ("same", "◌∙◌", "open-at-no-record", "same"),
        ("same b", "ops.{◌∙◌, nope}", "record-has-no-field", "nope"),
        ("same b", "ops.{◌∙◌, hidden}", "private-field", "hidden"),
        (
            "(same b).ops.◌∙◌",
            "◌∙◌",
            "open-at-no-record",
            "same b).ops.◌∙◌",
        ),
    ] {
        let text = reader(&format!("open {value} use {list}"));
        let c = run_as(&files, "lib.U", &text);
        let errors: Vec<_> = (c.decls.iter().flat_map(|d| &d.errors))
            .filter(|e| e.kind != crate::elab::error::ElabErrorKind::DependsOnUnadmitted)
            .map(|e| (e.message.matter().map(|m| m.code()), e.span.text(&text)))
            .collect();
        assert_eq!(errors, [(Some(code), at)], "{text}");
        assert!(c.stopped.is_none() && !c.accepted(), "{text}");
    }
}

/// The editor goes from a name in the list, from a group's field and from a use to the field's declaration, in a block and in a `where` block.
#[test]
fn the_editor_is_led_to_the_fields() {
    use antt_ide::{Analysis, DefSite, Span};
    let src = "data N : Type 0 where\n  z : N\n\nrecord In : Type 0 where\n  a : N\n\nrecord Out : Type 0 where\n  inner : In\n\n\
               mod _ (o : Out) where\n  open o use inner.{a as b}\n\n  t : N\n  t = b\n\nu : Out → N\nu p = c\n  where\n    open p use inner.{a as c}\n\n\
               record Op : Type 0 where\n  ◌∙◌ : N → N → N\n\nv : Op → N\nv q = z ∙ z\n  where\n    infixl 6 ◌∙◌\n    open q use ◌∙◌\n";
    let analyzed = super::with_large_stack(move |_| {
        let unlimited = antt_terms::StackBudget::UNLIMITED;
        crate::ide::analyze_path(super::scratch_path(), src, unlimited, None)
    });
    let at = |text: &str| src.find(text).expect("it is there");
    let declared = |text: &str, name: &str| {
        vec![DefSite::ThisFile(Span::new(
            at(text),
            at(text) + name.len(),
        ))]
    };
    for (text, field, name) in [
        ("inner.{a as b", "inner : In", "inner"),
        ("a as b", "a : N", "a"),
        ("b}", "a : N", "a"),
        ("b\n\nu :", "a : N", "a"),
        ("inner.{a as c", "inner : In", "inner"),
        ("a as c", "a : N", "a"),
        ("c}", "a : N", "a"),
        ("c\n  where", "a : N", "a"),
        ("∙ z", "◌∙◌ : N", "◌∙◌"),
    ] {
        let led = analyzed.definition(at(text) as u32);
        assert_eq!(led, declared(field, name), "{text}");
    }
}

/// `antt fmt` lays the list out as it does a `use` line's groups.
#[test]
fn the_list_is_formatted_as_a_use_lines_groups_are() {
    let stack = antt_terms::StackBudget::UNLIMITED;
    let format = |text: &str| crate::fmt::format(text, stack).expect("it parses");
    for (text, laid) in [
        (
            "open  f x  use   a ,b.{ c as d, 0.{1 as e,} } , \n",
            "open f x use a, b.{c as d, 0.{1 as e}}\n",
        ),
        (
            "open r use -_, f.{ -_, _! }\n",
            "open r use -_, f.{ -_, _! }\n",
        ),
        (
            "open do\n      b\n    use unit\n",
            "open do b\n  use unit\n",
        ),
        (
            "open r use a.b as c,\n d.0.{e.f}\n",
            "open r use a.b as c, d.0.{e.f}\n",
        ),
        (
            "open r use\n  a, b.{ -- why\n c}\n",
            "open r use\n    a,\n    b.{ -- why\n      c,\n    }\n",
        ),
    ] {
        assert_eq!(format(text), laid);
        assert_eq!(format(laid), laid);
    }
}
