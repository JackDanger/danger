// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Layout tests (spec §2.2, docs/elaborator/s2-lexing-layout-mixfix.md).

use crate::error::SyntaxErrorKind;
use crate::layout::layout;
use crate::token::{TokKind, lex};

/// The laid-out stream rendered with `⟨ ;; ⟩` for the virtual tokens.
fn lay(src: &str) -> String {
    let toks = layout(src, lex(src).unwrap()).unwrap_or_else(|e| panic!("{}", e.render(src)));
    toks.toks
        .iter()
        .map(|t| match t.kind {
            TokKind::VOpen => "⟨".to_string(),
            TokKind::VSep => ";;".to_string(),
            TokKind::VClose => "⟩".to_string(),
            TokKind::Eof => "$".to_string(),
            _ => t.span.text(src).to_string(),
        })
        .collect::<Vec<_>>()
        .join(" ")
}

fn lay_err(src: &str) -> String {
    match layout(src, lex(src).unwrap()) {
        Ok(_) => panic!("expected a layout error for:\n{src}"),
        Err(e) => {
            assert_eq!(e.kind, SyntaxErrorKind::Layout, "{}", e.render(src));
            e.render(src)
        }
    }
}

#[test]
fn blocks_items_continuations() {
    let src = "\
data N : T where
  z : N
  s : N
    → N
f : N
f = s
  z";
    assert_eq!(
        lay(src),
        "⟨ data N : T where ⟨ z : N ;; s : N → N ⟩ ;; f : N ;; f = s z ⟩ $"
    );
}

#[test]
fn empty_and_one_line_blocks() {
    // empty at end of file, empty before a less-indented line, one-line block
    assert_eq!(lay("data E : T where"), "⟨ data E : T where ⟨ ⟩ ⟩ $");
    assert_eq!(
        lay("data E : T where\nf : E"),
        "⟨ data E : T where ⟨ ⟩ ;; f : E ⟩ $"
    );
    assert_eq!(
        lay("data B : T where tt ff : B\nx : B"),
        "⟨ data B : T where ⟨ tt ff : B ⟩ ;; x : B ⟩ $"
    );
    // a same-line block continues on later lines at its own column
    assert_eq!(
        lay("data B : T where tt : B\n                 ff : B"),
        "⟨ data B : T where ⟨ tt : B ;; ff : B ⟩ ⟩ $"
    );
}

#[test]
fn nested_where_and_mutual_close_together() {
    let src = "\
mutual
  f : A
  f = g where
    g : A
    g = a
h : B";
    assert_eq!(
        lay(src),
        "⟨ mutual ⟨ f : A ;; f = g where ⟨ g : A ;; g = a ⟩ ⟩ ;; h : B ⟩ $"
    );
    // `where` on its own continuation line opens the block at the next line's column
    let src = "f = g\n  where\n  g : A\n  g = a";
    assert_eq!(lay(src), "⟨ f = g where ⟨ g : A ;; g = a ⟩ ⟩ $");
}

#[test]
fn brackets_suspend_layout() {
    // inside a bracket, lines emit nothing — even at a column that would otherwise close or
    // separate — and the matching closer may return to the block column exactly
    let src = "\
f = elim [
  | z ↦ a
  | s n ↦ b
]
g = c";
    assert_eq!(lay(src), "⟨ f = elim [ | z ↦ a | s n ↦ b ] ;; g = c ⟩ $");
    let src = "\
r = record {
  x = a;
}";
    assert_eq!(lay(src), "⟨ r = record { x = a ; } ⟩ $");
    // nested groups close innermost-first, so each closer on its own line at the block column
    // closes the group that is innermost at that point
    let src = "f = g (h [\n  | z ↦ (k\n  x)\n  ]\n)";
    assert_eq!(lay(src), "⟨ f = g ( h [ | z ↦ ( k x ) ] ) ⟩ $");
}

/// §2.2 rule (5): a `do` block.
#[test]
fn do_blocks() {
    // on the next line, right of the block around it; on `do`'s own line; nested
    assert_eq!(
        lay("f = do\n  x ← a\n  b\ng = c"),
        "⟨ f = do ⟨ x ← a ;; b ⟩ ;; g = c ⟩ $"
    );
    assert_eq!(
        lay("f = do x ← a\n       b\n         c\ng = c"),
        "⟨ f = do ⟨ x ← a ;; b c ⟩ ;; g = c ⟩ $"
    );
    assert_eq!(
        lay("f = do\n  x ← a\n  k λ _. do\n    y ← b\n    c\n  d"),
        "⟨ f = do ⟨ x ← a ;; k λ _ . do ⟨ y ← b ;; c ⟩ ;; d ⟩ ⟩ $"
    );
    // empty: nothing right of the block around it follows
    assert_eq!(lay("f = do\ng = c"), "⟨ f = do ⟨ ⟩ ;; g = c ⟩ $");
    assert_eq!(lay("f = do"), "⟨ f = do ⟨ ⟩ ⟩ $");
    // inside a bracket: it opens there, and the closer ends it, wherever the closer stands
    assert_eq!(
        lay("f = g (do\n  x ← a\n  b) c"),
        "⟨ f = g ( do ⟨ x ← a ;; b ⟩ ) c ⟩ $"
    );
    assert_eq!(
        lay("f = g (do\n    x ← a\n    b\n    ) c"),
        "⟨ f = g ( do ⟨ x ← a ;; b ⟩ ) c ⟩ $"
    );
    assert_eq!(lay("f = g (do\n    b\n  ) c"), "⟨ f = g ( do ⟨ b ⟩ ) c ⟩ $");
    assert_eq!(lay("f = (do)"), "⟨ f = ( do ⟨ ⟩ ) ⟩ $");
    // …and so does a separator of that bracket, but not one of a bracket inside the block
    assert_eq!(
        lay("f = elim [ z ↦ do a | s n ↦ do b ]"),
        "⟨ f = elim [ z ↦ do ⟨ a ⟩ | s n ↦ do ⟨ b ⟩ ]  ⟩ $".replace("  ", " ")
    );
    assert_eq!(
        lay("f = (do\n  a\n  b , c)"),
        "⟨ f = ( do ⟨ a ;; b ⟩ , c ) ⟩ $"
    );
    assert_eq!(
        lay("r = record {\n  x = do\n    a\n    b;\n  y = c;\n}"),
        "⟨ r = record { x = do ⟨ a ;; b ⟩ ; y = c ; } ⟩ $"
    );
    assert_eq!(
        lay("f = (do\n  g (a , b)\n  [ φ ↦ c | ψ ↦ d ])"),
        "⟨ f = ( do ⟨ g ( a , b ) ;; [ φ ↦ c | ψ ↦ d ] ⟩ ) ⟩ $"
    );
    // a bracket opened inside the block suspends the block's layout, as any bracket does
    assert_eq!(
        lay("f = do\n  g (a\n    b)\n  c"),
        "⟨ f = do ⟨ g ( a b ) ;; c ⟩ ⟩ $"
    );
    assert!(lay_err("f = do\n  g (a\n  b)\n  c").contains("still open"));
    // the line that ends it may go on with the item around it
    assert_eq!(
        lay("f = do\n    a\n    b\n  where\n    a = c"),
        "⟨ f = do ⟨ a ;; b ⟩ where ⟨ a = c ⟩ ⟩ $"
    );
    assert_eq!(
        lay("f = let x = do\n          a\n          b\n    in x"),
        "⟨ f = let x = do ⟨ a ;; b ⟩ in x ⟩ $"
    );
    // `where`, `in` and `=` begin no statement: at the block's own column they end it
    assert_eq!(
        lay("f = do\n  a\n  b\n  where\n    a = c"),
        "⟨ f = do ⟨ a ;; b ⟩ where ⟨ a = c ⟩ ⟩ $"
    );
    assert_eq!(
        lay("f = let x = do\n  a\n  b\n  in x"),
        "⟨ f = let x = do ⟨ a ;; b ⟩ in x ⟩ $"
    );
    assert_eq!(
        lay("f = let x : do\n  a\n  = b in x"),
        "⟨ f = let x : do ⟨ a ⟩ = b in x ⟩ $"
    );
    // …right of it they are the statement's
    assert_eq!(
        lay("f = do\n  let x = a\n    in x\n  b"),
        "⟨ f = do ⟨ let x = a in x ;; b ⟩ ⟩ $"
    );
    // after a block of DECLARATIONS a line between two columns is the error it was
    assert!(lay_err("f = a where\n    a = do\n      b\n  c").contains("left of those items"));
}

/// §2.2 rule (6): a `;` ends a `do` block only where it is a record's; every other is left in the
/// block that it stands in.
#[test]
fn a_semicolon_ends_a_do_block_only_in_a_records_braces() {
    assert_eq!(lay("f = do a ; b"), "⟨ f = do ⟨ a ; b ⟩ ⟩ $");
    // beside new lines: the block's column is its first statement's
    assert_eq!(
        lay("f = do a ; b\n       c ; d\n         e\ng = h"),
        "⟨ f = do ⟨ a ; b ;; c ; d e ⟩ ;; g = h ⟩ $"
    );
    // the innermost open block holds it, so an inner block on one line takes the rest
    assert_eq!(
        lay("f = do a ; k λ r. do b ; c"),
        "⟨ f = do ⟨ a ; k λ r . do ⟨ b ; c ⟩ ⟩ ⟩ $"
    );
    assert_eq!(
        lay("f = do a ; k (λ r. do b ; c) ; d"),
        "⟨ f = do ⟨ a ; k ( λ r . do ⟨ b ; c ⟩ ) ; d ⟩ ⟩ $"
    );
    assert_eq!(
        lay("f = do a ; k do b\n                c\n         ; d"),
        "⟨ f = do ⟨ a ; k do ⟨ b ;; c ⟩ ; d ⟩ ⟩ $"
    );
    // no other bracket has a `;` of its own
    assert_eq!(lay("f = (do a ; b)"), "⟨ f = ( do ⟨ a ; b ⟩ ) ⟩ $");
    assert_eq!(lay("f = (do a ; b , c)"), "⟨ f = ( do ⟨ a ; b ⟩ , c ) ⟩ $");
    assert_eq!(
        lay("f = g {x = do a ; b}"),
        "⟨ f = g { x = do ⟨ a ; b ⟩ } ⟩ $"
    );
    assert_eq!(lay("f = {! do a ; b !}"), "⟨ f = {! do ⟨ a ; b ⟩ !} ⟩ $");
    assert_eq!(
        lay("f = elim [ z ↦ do a ; b | s n ↦ do c ; d ]"),
        "⟨ f = elim [ z ↦ do ⟨ a ; b ⟩ | s n ↦ do ⟨ c ; d ⟩ ] ⟩ $"
    );
    // a record's: it ends every block opened in the braces, and none opened in a bracket inside them
    assert_eq!(
        lay("r = record { x = do a ; y = b }"),
        "⟨ r = record { x = do ⟨ a ⟩ ; y = b } ⟩ $"
    );
    assert_eq!(
        lay("r = record { x = k λ r. do a ; y = do k do b ; }"),
        "⟨ r = record { x = k λ r . do ⟨ a ⟩ ; y = do ⟨ k do ⟨ b ⟩ ⟩ ; } ⟩ $"
    );
    assert_eq!(
        lay("r = record\n  { x = do a ; y = b }"),
        "⟨ r = record { x = do ⟨ a ⟩ ; y = b } ⟩ $"
    );
    assert_eq!(
        lay("r = record { x = (do a ; b) ; y = c }"),
        "⟨ r = record { x = ( do ⟨ a ; b ⟩ ) ; y = c } ⟩ $"
    );
    // (an update's braces are a record's; those that follow a record's value are not)
    assert_eq!(
        lay("r = record p { x = do a ; y = b }"),
        "⟨ r = record p { x = do ⟨ a ⟩ ; y = b } ⟩ $"
    );
    assert_eq!(
        lay("r = record (do a ; b) { x = do a ; y = b }"),
        "⟨ r = record ( do ⟨ a ; b ⟩ ) { x = do ⟨ a ⟩ ; y = b } ⟩ $"
    );
    assert_eq!(
        lay("r = f record { x = a } { y = do a ; b }"),
        "⟨ r = f record { x = a } { y = do ⟨ a ; b ⟩ } ⟩ $"
    );
    // (nor are a declaration's; a statement may begin with an update)
    for mark in ["", "pub "] {
        assert_eq!(
            lay(&format!("x = y\n{mark}record R {{x : do a ; b}} : T where")),
            format!("⟨ x = y ;; {mark}record R {{ x : do ⟨ a ; b ⟩ }} : T where ⟨ ⟩ ⟩ $")
        );
    }
    assert_eq!(
        lay("r = record (f a).p.0 { x = do a ; y = b }"),
        "⟨ r = record ( f a ) .p .0 { x = do ⟨ a ⟩ ; y = b } ⟩ $"
    );
    assert_eq!(
        lay("r = record ({ x = do a ; b })"),
        "⟨ r = record ( { x = do ⟨ a ; b ⟩ } ) ⟩ $"
    );
    assert_eq!(
        lay("r = do record p { x = do a ; y = b }"),
        "⟨ r = do ⟨ record p { x = do ⟨ a ⟩ ; y = b } ⟩ ⟩ $"
    );
    // …nor the block that the record stands in
    assert_eq!(
        lay("f = do x ← record { y = do a ; z = b } ; c"),
        "⟨ f = do ⟨ x ← record { y = do ⟨ a ⟩ ; z = b } ; c ⟩ ⟩ $"
    );
    // where no `do` block is open, or a bracket was opened since, it is the parser's to refuse
    assert_eq!(lay("f = a ; b"), "⟨ f = a ; b ⟩ $");
    assert_eq!(lay("f = do g (a ; b)"), "⟨ f = do ⟨ g ( a ; b ) ⟩ ⟩ $");
}

/// A term by itself stands in no block: only its own `do`s open any, a line may begin anywhere, and
/// a term with no `do` comes back token for token.
#[test]
fn a_term_by_itself() {
    use crate::layout::layout_term;
    use crate::span::{LineMap, Span};
    use crate::token::lex_stretch;
    let lay = |src: &str, from: usize| {
        let at = Span {
            start: from as u32,
            end: src.len() as u32,
        };
        let raw =
            lex_stretch(src, at, &[], &LineMap::new(src), crate::token::Guests::NONE).unwrap();
        let before = raw.toks.len();
        let toks = layout_term(src, raw).unwrap_or_else(|e| panic!("{}", e.render(src)));
        let shown = (toks.toks.iter())
            .map(|t| match t.kind {
                TokKind::VOpen => "⟨".to_string(),
                TokKind::VSep => ";;".to_string(),
                TokKind::VClose => "⟩".to_string(),
                TokKind::Eof => "$".to_string(),
                _ => t.span.text(src).to_string(),
            })
            .collect::<Vec<_>>()
            .join(" ");
        (shown, toks.toks.len() - before)
    };
    for src in [
        "f x",
        "  f\nx\n      (y\nz)\n [ φ ↦ a\n| ψ ↦ b ]",
        "f where\n  x",
        "mutual\n  x\ny",
        "(f\n",
    ] {
        assert_eq!(lay(src, 0).1, 0, "{src}");
    }
    // the request's shape: the term begins in the middle of a line of another language's text
    let src = "ensures { do d ← p\n             a ← q\n             after λ _. do\n               e ← p\n               claim e a d";
    assert_eq!(
        lay(src, "ensures { ".len()).0,
        "do ⟨ d ← p ;; a ← q ;; after λ _ . do ⟨ e ← p ;; claim e a d ⟩ ⟩ $"
    );
    // …and the formatter joins it, since it fits
    let formatted = crate::fmt::format_term(
        src,
        Span {
            start: "ensures { ".len() as u32,
            end: src.len() as u32,
        },
        &[],
        &crate::plugin::Plugins::default(),
        crate::fmt::Place {
            column: 10,
            indent: 0,
        },
        antt_terms::StackBudget::UNLIMITED,
    );
    assert_eq!(
        formatted.map_err(|e| e.message).as_deref(),
        Ok("do d ← p; a ← q; after λ _. do e ← p; claim e a d")
    );
    // the same where the term stands further down in the host's text
    let place = crate::fmt::Place {
        column: 10,
        indent: 0,
    };
    let further_down = |src: &str| {
        let lower = format!("one\ntwo\n{src}");
        let at = Span::new("one\ntwo\nensures { ".len(), lower.len());
        let (none, stack) = (
            crate::plugin::Plugins::default(),
            antt_terms::StackBudget::UNLIMITED,
        );
        crate::fmt::format_term(&lower, at, &[], &none, place, stack)
            .map_err(|e| e.message.to_string())
    };
    assert_eq!(
        further_down(src).as_deref(),
        Ok("do d ← p; a ← q; after λ _. do e ← p; claim e a d")
    );
    // a block that a comment holds open is laid out from the indentation that the host names
    assert_eq!(
        further_down(&src.replace("e ← p", "e ← p -- c")).as_deref(),
        Ok("do\n  d ← p\n  a ← q\n  after λ _. do\n    e ← p  -- c\n    claim e a d")
    );
    // a refusal names a line of the host's text, and not one counted from the term
    let words = further_down("ensures { f (a").expect_err("refused");
    assert!(words.contains("3:13"), "{words}");
    // on one line, where no bracket of the host's is seen: the `;` are the blocks', and stay
    let src = "ensures { do p ← q ; v ← regain p ;  after λ r. do claim r v ; hold p";
    assert_eq!(
        lay(src, "ensures { ".len()).0,
        "do ⟨ p ← q ; v ← regain p ; after λ r . do ⟨ claim r v ; hold p ⟩ ⟩ $"
    );
    let formatted = crate::fmt::format_term(
        src,
        Span {
            start: "ensures { ".len() as u32,
            end: src.len() as u32,
        },
        &[],
        &crate::plugin::Plugins::default(),
        crate::fmt::Place {
            column: 10,
            indent: 0,
        },
        antt_terms::StackBudget::UNLIMITED,
    );
    assert_eq!(
        formatted.map_err(|e| e.message).as_deref(),
        Ok("do p ← q; v ← regain p; after λ r. do claim r v; hold p")
    );
    // left of every block there is nothing to be left of
    assert_eq!(lay("  f do\n    a\n    b\n", 2).0, "f do ⟨ a ;; b ⟩ $");
    assert_eq!(
        lay("    g (do\n  a\n  b\n) c", 4).0,
        "g ( do ⟨ a ;; b ⟩ ) c $"
    );
}

#[test]
fn errors() {
    // strictly between two block columns
    let e = lay_err("data N : T where\n    z : N\n  s : N");
    assert!(
        e.starts_with("3:3: Layout:") && e.contains("left of those items"),
        "{e}"
    );
    // left of the file's first column
    let e = lay_err("  f : A\nx : B");
    assert!(e.contains("left of the file's first declaration"), "{e}");
    // a non-closer at the block column while a bracket is open
    let e = lay_err("f = g (h\nx)");
    assert!(
        e.starts_with("2:1: Layout:") && e.contains("is still open"),
        "{e}"
    );
    // a closer left of the block column
    let e = lay_err("mutual\n  f = g (h\n)");
    assert!(e.contains("is still open"), "{e}");
    // a closer at the block column that is not the innermost group's
    let e = lay_err("f = g (h [ z ↦ k\n) ]");
    assert!(e.contains("the `[` opened at 1:10 is still open"), "{e}");
    // a system written tight: the closer is inside a name, and the note says so
    let e = lay_err("f = g [ i = 0 ↦ a]\nx = b");
    assert!(e.contains("`a]` was read as one name"), "{e}");
    // `where` inside brackets opens no block
    assert_eq!(lay("f = (x where\n  y)"), "⟨ f = ( x where y ) ⟩ $");
}

/// A `mod _ (…)` header without its `where`: the members indented under it would be read as
/// continuation lines of the header and a LATER line reported as misplaced
/// (with a member carrying its own `where` block, the error landed on the member after that
/// block). The first such line is reported instead, naming the header and the missing `where` —
/// while a header whose telescope goes on over several lines, or whose `where` stands on the
/// next line, is laid out as before.
#[test]
fn a_module_header_without_where_is_reported_at_its_first_member() {
    let e =
        lay_err("mod _ (A : T)\n  f : A → A\n  f x = x where\n    go : A\n    go = x\n  k : A\n");
    assert!(
        e.starts_with(
            "2:3: Layout: this line is indented under the header at 1:1 as a member \
             would be, but that header does not end in `where`; write `mod _ (…) where` and \
             put the members under it"
        ),
        "{e}"
    );
    // no inner `where`: the same report (before, a parse error at the member)
    let e = lay_err("mod _ (A : T)\n  k : A\n");
    assert!(
        e.starts_with("2:3: Layout:") && e.contains("does not end in `where`"),
        "{e}"
    );
    // the telescope continued, and `where` on its own line: fine
    assert_eq!(
        lay("mod _ (A : T)\n  (B : T) where\n  f : A"),
        "⟨ mod _ ( A : T ) ( B : T ) where ⟨ f : A ⟩ ⟩ $"
    );
    assert_eq!(
        lay("mod _ (A : T)\n  where\n  f : A"),
        "⟨ mod _ ( A : T ) where ⟨ f : A ⟩ ⟩ $"
    );
    // and a bare `mod` whose `_ (…) where` follows on the next line
    assert_eq!(
        lay("mod\n  _ (A : T) where\n  f : A"),
        "⟨ mod _ ( A : T ) where ⟨ f : A ⟩ ⟩ $"
    );
}

/// `LineHeads::last_at` must find what a search back through the tokens finds: the nearest
/// earlier token that is first on its line and stands at the given column. Lines start at a few
/// shared columns so that "nearest" matters; mid-line tokens land on them too and must not count.
#[test]
fn line_heads_agree_with_the_backward_search() {
    let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
    let mut rnd = move |n: usize| {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((seed >> 33) as usize) % n
    };
    // (line, column) of each token so far
    let mut toks: Vec<(u32, u32)> = Vec::new();
    let mut heads = crate::layout::LineHeads::default();
    let mut line = 0u32;
    for i in 0..4000 {
        let first_on_line = i == 0 || rnd(3) == 0;
        let col = if first_on_line {
            line += u32::from(i > 0);
            [0, 2, 4, 4, 6, 9][rnd(6)]
        } else {
            toks[i - 1].1 + 1 + rnd(3) as u32
        };
        // looked up before token `i` is recorded, the order `layout` uses at a line's first token
        for c in [0, 2, 4, 6, 9, 11] {
            let search = (0..i)
                .rev()
                .find(|&k| (k == 0 || toks[k].0 > toks[k - 1].0) && toks[k].1 == c);
            assert_eq!(heads.last_at(c), search, "token {i}, column {c}");
        }
        toks.push((line, col));
        if first_on_line {
            heads.record(col, i);
        }
    }
}

/// The head a continuation line finds is the last token that STARTS a line at the block's
/// column: one anywhere in the file, not only its first token, and never a token in mid-line.
#[test]
fn the_head_of_an_item_starts_its_line() {
    // the header is not the file's first token
    let e = lay_err("x : T\nmod _ (A : T)\n  k : A\n");
    assert!(
        e.starts_with("3:3: Layout:") && e.contains("under the header at 2:1"),
        "{e}"
    );
    // `j` stands at the second `mutual` block's column but in mid-line. The lookup is by column
    // over the whole file, so the line under it is blamed on a header in a block already closed
    let e = lay_err("mutual\n       mod _ (A : T)\nmutual j = a\n         z\n");
    assert!(
        e.starts_with("4:10: Layout:") && e.contains("under the header at 2:8"),
        "{e}"
    );
    // a `where` earlier in the file than the header does not count as the header's own
    let e = lay_err("data N : T where\n  z : N\nmod _ (A : T)\n  k : A\n");
    assert!(
        e.starts_with("4:3: Layout:") && e.contains("under the header at 3:1"),
        "{e}"
    );
}

/// A declaration written over very many lines must be laid out in time linear in its length.
/// No clock is read: a layout that walked back over the earlier lines from each line would visit
/// n²/2 tokens here, which would make this test stand out as very slow.
#[test]
fn a_declaration_of_very_many_lines_is_laid_out() {
    let n = 400_000;
    let src = format!("f : N\nf = g\n{}", "  z\n".repeat(n));
    let toks = layout(&src, lex(&src).unwrap()).unwrap_or_else(|e| panic!("{}", e.render(&src)));
    // ⟨ f : N ;; f = g z … z ⟩ $
    assert_eq!(toks.toks.len(), n + 10);
    // under a `module` header whose only `where` is far away and, inside brackets, opens no block
    let src = format!(
        "mod _\n{}  ( where )\n{}",
        "  (a)\n".repeat(n),
        "  a\n".repeat(n)
    );
    assert!(layout(&src, lex(&src).unwrap()).is_ok());
}

/// Behind a body of imported syntax that ends far left, a block can open at or left of the one around it (rule (7)). Only a line that could belong to either is refused.
#[test]
fn a_line_that_could_go_on_either_of_two_blocks_is_refused() {
    let refused = |text: &str| {
        let src = format!("from M use syntax ⟦◌⟧\n\n{text}");
        let read = crate::parse_file(&src, antt_terms::StackBudget::UNLIMITED);
        read.err().map(|e| e.message.to_string())
    };
    for text in [
        "a = do\n        ⟦p\nq⟧ → do w\n        x\n",
        "a = do\n          ⟦p\nq⟧ → do w\n          x\n",
        "a = do\n          ⟦p\nq⟧ → do w\n         x\n",
        "a = do\n            ⟦p\nq⟧ → do do w\n            x\n",
        "a = do\n          ⟦p\nq⟧ → do w do\n          x\n",
        "mod _ where\n          a = ⟦p\nq⟧ where b = c\n          d = e\n",
    ] {
        let said = refused(text).unwrap_or_else(|| panic!("read: {text}"));
        assert!(
            said.contains("would be read as part of the inner block above"),
            "{text}{said}"
        );
    }
    for text in [
        "a = do\n  ⟦p\nq⟧ → do w\n  x\n",
        "a = do\n          ⟦p q⟧ → do w\n          x\n",
        "a = do\n          ⟦p\nq⟧ → (do w)\n          x\n",
        "a = do\n          (⟦p\nq⟧ → do w\n        x)\n          y\n",
        "a = do\n          ⟦p\nq⟧ → do w\n            x\n",
        "a = do\n          ⟦p\nq⟧ → do w\nb = c\n",
    ] {
        assert_eq!(refused(text), None, "{text}");
    }
    let src = "from M use syntax ⟦◌⟧\n\na = do\n          ⟦p\nq⟧ → do w\n          x\n";
    let e = crate::parse_file(src, antt_terms::StackBudget::UNLIMITED).expect_err("refused");
    assert_eq!(
        super::matter_syntax::of_a_syntax_error(&e, src).to_string(),
        r#"{"code":"line-in-a-block-opened-too-far-left","column":11,"enclosing_column":11,"items_column":9}"#
    );
    super::matter_syntax::says(
        &e,
        "this line, at column 11, would be read as part of the inner block above, which begins at column 9 behind a bracket of several lines, and not of the block around it. Begin the inner block on a line of its own, indented past column 11; a `do` block may also stand in parentheses",
    );
}
