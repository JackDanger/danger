// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Programs that read to the eye as a proof of `Empty` and say something else, because they hold a
//! character that cannot be seen, or that is drawn out of its place. Each must be refused at that
//! character with nothing admitted.
//!
//! They are Rust tests and not files under `fixtures/surface/reject/` because that gate's header
//! names the declaration that is rejected, which these programs do not reach. (`fixtures/reject/core/`
//! has such files for the core format, whose gate has a verdict for them.)

mod common;

use antt_elab::elab::error::ElabErrorKind;
use antt_elab::session::{CheckOptions, Checked, Status, check_file_with, check_path};
use antt_terms::StackBudget;
use std::path::Path;

fn check(stack: StackBudget, path: &Path, src: &str) -> Checked {
    let opts = CheckOptions::on(stack);
    check_path(path, src, opts)
}

/// [`check`] of a text that is no file.
fn check_text(stack: StackBudget, src: &str) -> Checked {
    let opts = CheckOptions::on(stack);
    check_file_with(src, opts)
}

/// `src` stops at its first `hidden`, with an error that names it, and admits nothing.
fn stops_at(checked: &Checked, src: &str, hidden: char) {
    let e = checked
        .stopped
        .as_ref()
        .unwrap_or_else(|| panic!("not stopped: {src:?}"));
    assert_eq!(e.kind, ElabErrorKind::Parse, "{}", e.message.finding());
    assert_eq!(e.span.start as usize, src.find(hidden).unwrap(), "{src:?}");
    let code = format!("U+{:04X}", u32::from(hidden));
    assert!(
        e.message.finding().contains(&code),
        "{}",
        e.message.finding()
    );
    assert!(checked.decls.is_empty(), "{:?}", checked.decls);
}

/// `·` stands for the hidden character: the second `Empty` is another name, and is `Bool`.
const SECOND_EMPTY: &str = "\
data Empty : Type 0 where

data Bool : Type 0 where
  true false : Bool

abbrev Empty· : Type 0
Empty· = Bool

abbrev bad : Empty·
bad = true
";

/// Here the blanks inside `Bool·→·Empty` are the hidden character, so the three words are one name.
const ONE_NAME: &str = "\
data Empty : Type 0 where

data Bool : Type 0 where
  true false : Bool

abbrev Bool·→·Empty : Type 0
Bool·→·Empty = Bool

abbrev bad : Bool·→·Empty
bad = true
";

#[test]
fn a_second_empty_that_ends_in_a_hidden_character_is_refused() {
    antt_terms::with_large_stack(|stack| {
        // a format control, a blank that is not white space, a default-ignorable code point with
        // no character assigned, a private-use one, a noncharacter
        for hidden in ['\u{1D173}', '\u{2800}', '\u{E0080}', '\u{E000}', '\u{FFFF}'] {
            let src = SECOND_EMPTY.replace('·', &hidden.to_string());
            stops_at(&check_text(stack, &src), &src, hidden);
        }
        // with a visible character in its place the program is in order, so it is the character
        // that the runs above refuse
        let checked = check_text(stack, &SECOND_EMPTY.replace('·', "'"));
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert!(
            checked.decls.iter().all(|d| d.status == Status::Admitted),
            "{:?}",
            checked.decls
        );
    });
}

#[test]
fn three_words_joined_by_blanks_that_are_not_white_space_are_refused() {
    antt_terms::with_large_stack(|stack| {
        for hidden in ['\u{2800}', '\u{3164}', '\u{1D159}'] {
            let src = ONE_NAME.replace('·', &hidden.to_string());
            stops_at(&check_text(stack, &src), &src, hidden);
        }
        let checked = check_text(stack, &ONE_NAME.replace('·', "-"));
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert!(
            checked.decls.iter().all(|d| d.status == Status::Admitted),
            "{:?}",
            checked.decls
        );
    });
}

/// Two right-to-left letters, and no control character. A display draws the last line but one as
/// `abbrev bad : \u{5D1} -- \u{5D0}`, with the type and the comment in each other's place: a proof of `Empty`.
#[test]
fn right_to_left_letters_that_swap_a_type_and_a_comment_are_refused() {
    antt_terms::with_large_stack(|stack| {
        let src = "\
data Empty : Type 0 where

data Bool : Type 0 where
  true false : Bool

abbrev \u{5D0} : Type 0
\u{5D0} = Bool

abbrev \u{5D1} : Type 0
\u{5D1} = Empty

abbrev bad : \u{5D0} -- \u{5D1}
bad = true
";
        stops_at(&check_text(stack, src), src, '\u{5D0}');
        // the mathematical alef and bet are left-to-right characters, and stay names
        let symbols = src.replace('\u{5D0}', "ℵ").replace('\u{5D1}', "ℶ");
        let checked = check_text(stack, &symbols);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert!(
            checked.decls.iter().all(|d| d.status == Status::Admitted),
            "{:?}",
            checked.decls
        );
    });
}

/// What a reader takes the programs above to say is refused on its merits.
#[test]
fn what_the_eye_reads_is_rejected() {
    antt_terms::with_large_stack(|stack| {
        let src = "\
data Empty : Type 0 where

data Bool : Type 0 where
  true false : Bool

abbrev bad : Empty
bad = true
";
        let checked = check_text(stack, src);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let bad = checked.decls.iter().find(|d| d.name == "bad").expect("bad");
        assert_eq!(bad.status, Status::Rejected, "{bad:?}");
    });
}

/// The same across an import: `Thm` imports `Empty·` (which is `Bool`) from `Base` and declares an
/// `Empty` of its own. Both modules are refused, a clean module that imports `Base` gets nothing
/// from it, and a module NAME that holds the character is no module name.
#[test]
fn a_hidden_character_does_not_cross_an_import() {
    antt_terms::with_large_stack(|stack| {
        let hidden = '\u{1D173}';
        let put = |text: &str| text.replace('·', &hidden.to_string());
        let dir = std::env::temp_dir().join(format!("antt-invisible-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).expect("mkdir");
        let write = |name: &str, text: &str| common::write(dir.join(name), text).expect("write");
        write("antt-project.json", r#"{ "name": "t" }"#);
        let base = put(
            "pub data Bool : Type 0 where\n  true false : Bool\n\nabbrev pub Empty· : Type 0\nEmpty· = Bool\n",
        );
        let thm = put(
            "from t.Base use true, Empty·\n\npub data Empty : Type 0 where\n\nabbrev pub bad : Empty·\nbad = true\n",
        );
        let user = "from t.Base use Bool, true\n\nabbrev pub u : Bool\nu = true\n";
        write("src/Base.antt", &base);
        write("src/Thm.antt", &thm);
        write("src/User.antt", user);
        stops_at(&check(stack, &dir.join("src/Thm.antt"), &thm), &thm, hidden);
        stops_at(
            &check(stack, &dir.join("src/Base.antt"), &base),
            &base,
            hidden,
        );
        let checked = check(stack, &dir.join("src/User.antt"), user);
        assert!(
            checked.decls.iter().all(|d| d.status != Status::Admitted),
            "{:?}",
            checked.decls
        );
        // (its `use` line is read and leads to `Base`: what leaves it with nothing is that module's own stop)
        let base = checked.modules.iter().find(|m| m.name == "t.Base");
        let stop = base.and_then(|m| m.stopped.as_ref());
        assert!(
            stop.is_some_and(|e| e.kind == ElabErrorKind::Parse),
            "{:?}",
            checked.stopped
        );
        assert!(antt_elab::project::check_module_name(&put("Base·")).is_err());
        let _ = std::fs::remove_dir_all(&dir);
    });
}

/// A library that looks checked and holds an unchecked file. `src/` shows two modules, `Two.antt` and
/// `Thm.antt`; the second's name ends in a zero-width space, so it is no `.antt` file and the walk
/// that lists a library's modules would pass over it. `antt check <directory>` must not say that
/// the library is accepted: it fails, names the file with the hidden character written out, and
/// does not check the library.
#[test]
fn a_file_that_only_looks_like_a_module_fails_the_librarys_check() {
    let root = std::env::temp_dir().join(format!("antt-hidden-file-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).unwrap();
    let write = |rel: &str, text: &str| common::write(root.join(rel), text).unwrap();
    write("antt-project.json", r#"{"name":"l"}"#);
    write("src/Two.antt", "data Two : Type 0 where\n  ff tt : Two\n");
    let check = || {
        std::process::Command::new(common::antt_program())
            .args(["check", "--no-cache"])
            .arg(&root)
            .output()
            .unwrap()
    };
    assert_eq!(check().status.code(), Some(0));
    write("src/Thm.antt\u{200b}", "absurd : (A : Type 0) → A\n");
    let out = check();
    let said = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(out.status.code(), Some(2), "{said}");
    let named = r#"the name "Thm.antt\u{200b}" cannot be read by eye (format control U+200B)"#;
    assert!(
        said.contains(named) && said.contains("cannot be read by eye is not read"),
        "{said}"
    );
    assert!(
        !said.contains('\u{200b}'),
        "the character itself is printed: {said:?}"
    );
    // named on the command line, the file is not checked as whatever its extension makes it, with
    // a verdict that reads as `Thm.antt`'s; nor is it looked into by any other command
    let hidden = root.join("src/Thm.antt\u{200b}");
    let hidden = hidden.to_str().unwrap();
    let place = format!("{hidden}:1:1");
    for args in [
        vec!["check", "--no-cache", hidden],
        vec!["nf", hidden, "absurd"],
        vec!["fmt", hidden],
        vec!["info", &place],
    ] {
        let out = std::process::Command::new(common::antt_program())
            .args(&args)
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(2), "{args:?}: {said}");
        assert!(
            said.contains(named) && !said.contains('\u{200b}'),
            "{args:?}: {said:?}"
        );
    }
    // an argument that is not UTF-8 is refused in words
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        let out = std::process::Command::new(common::antt_program())
            .arg("check")
            .arg(std::ffi::OsStr::from_bytes(b"Thm.antt\xff"))
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(2), "{said}");
        assert!(said.contains("is not UTF-8"), "{said}");
    }
    let _ = std::fs::remove_dir_all(&root);
}
