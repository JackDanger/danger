// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Named blocks: what refusals say, and that their advice passes.

use crate::hash::Map;
use crate::session::{CheckOptions, MemoryModules, Status, check_with};

const BASE: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n";
const FILE: &str = "from lib.Base use N, z, s

pub mod X (a : N) where
  pub f : N
  f = a

  kept : N
  kept = a

  pub data D : Type 0 where
    c : D
    d : N → D

  infixl 6 ◌+◌
  pub ◌+◌ : N → N → N
  x + y = a

  mod Y where
    pub g : N
    g = a

  pub mod Z where
    pub h : N
    h = a

mod P where
  pub p : N
  p = z

";

/// The first refusal of `text` as the module `module`; empty if there is none.
fn refusal(module: &str, text: String) -> String {
    let map = Map::from_iter([
        ("lib.Base".into(), BASE.into()),
        ("lib.File".into(), FILE.into()),
    ]);
    let module = module.to_string();
    let c = antt_terms::with_large_stack(move |stack| {
        check_with(
            &text,
            &module,
            &mut MemoryModules(map),
            CheckOptions::on(stack),
        )
    });
    let refused = c.decls.iter().filter(|d| d.status != Status::Admitted);
    let mut all = (c.stopped.iter()).chain(refused.flat_map(|d| &d.errors));
    all.next().map_or(String::new(), |e| e.message.to_string())
}

/// `refused`, below the blocks, is told `said`, and each of `followed` is accepted there.
#[track_caller]
fn below(refused: &str, said: &str, followed: &[&str]) {
    let why = refusal("lib.File", format!("{FILE}{refused}\n"));
    assert!(why.contains(said), "{refused}: {why}");
    for it in followed {
        assert_eq!(refusal("lib.File", format!("{FILE}{it}\n")), "", "{it}");
    }
}

#[test]
fn a_name_that_ended_with_its_block_is_told_the_way_to_it() {
    below(
        "t : N\nt = p",
        "the block `P` has it; write `P.p`, or add the line `from P use p` below `P`",
        &["t : N\nt = P.p", "from P use p\nt : N\nt = p"],
    );
    below(
        "t : N\nt = h z",
        "`from X.Z use h` below `X` (here it takes the block's parameters first; `from X.Z t use h`",
        &[
            "from X.Z use h\nt : N\nt = h z",
            "from X.Z z use h\nt : N\nt = h",
        ],
    );
    below(
        "t : N\nt = z + z",
        "the block `X` has `◌+◌`; add the line `from X use ◌+◌` below `X` (here",
        &["from X z use ◌+◌\nt : N\nt = z + z"],
    );
    below(
        "t : N\nt = Z.h z",
        "write `X.Z`, or add the line `use X.Z` below `X`",
        &["use X.Z\nt : N\nt = Z.h z"],
    );
    below(
        "t : X.D z → N\nt X.c = z\nt (d n) = n",
        "no constructor `d` is in scope: the block `X` has it; write `X.d`, or",
        &["t : X.D z → N\nt X.c = z\nt (X.d n) = n"],
    );
    below("t : N\nt = X.Z", "`X.Z` is a module", &[]);
    let nested = "mod A where\n  data U : Type 0 where\n  mod B where\n    A : N\n    A = z\n    mod U where\n      u : N\n      u = z\n    v : ";
    below(
        &format!("{nested}U → N\n    v _ = z"),
        "write `package.lib.File.A.U` for that",
        &[&format!("{nested}package.lib.File.A.U → N\n    v _ = z")],
    );
    // (not behind a name that means something else here, nor in place of a declaration below)
    below("t : N → N\nt P = p", "`p` is not in scope", &[]);
    assert!(!refusal("lib.File", format!("{FILE}t : N → N\nt P = p\n")).contains("block"));
    below("t : N\nt = p\n\np : N\np = z", "further down", &[]);
    let app = |text: &str| {
        refusal(
            "lib.App",
            format!("from lib.Base use N, z\nuse lib.File.X\n{text}"),
        )
    };
    let why = app("\nt : N\nt = f z\n");
    assert!(
        why.contains("write `X.f`, or add the line `from X use f` (here"),
        "{why}"
    );
    assert_eq!(app("from X use f\n\nt : N\nt = f z\n"), "");
    let text = "from lib.Base use N, z\nuse lib.File\n\nt : N\nt = f z\n";
    let why = refusal("lib.App", text.into());
    assert!(
        why.contains("add the line `from lib.File.X use f`"),
        "{why}"
    );
}

#[test]
fn what_a_block_keeps_is_told_so() {
    let mark = "does not show it here; mark its declaration or `use` line `pub`, ";
    below(
        "t : N\nt = kept z",
        &format!("{mark}then write `X.kept`"),
        &[],
    );
    let on_the_way = format!("{mark}and each block on the way inside `X`, then write `X.Y.g`");
    below("t : N\nt = g z", &on_the_way, &[]);
    for refused in [
        "t : N\nt = X.kept z",
        "t : N\nt = X.Y.g z",
        "from X use kept",
        "mod Q where\n  from P use p\n  q : N\n  q = p\n\nt : N\nt = Q.p",
        "t : N\nunfolding X.kept\nt = z",
    ] {
        below(refused, "it is private to its block, or its line", &[]);
    }
    let parts =
        "mod Q where\n  q : N\n  q = z\n\nt : N\nt = Q.r\n\nmod Q where\n  pub r : N\n  r = q";
    below(parts, "declares it further down, at line", &[]);
    let after = format!("{}\n\nu : N\nu = r", parts.replace("t = Q.r", "t = z"));
    below(&after, "below `Q`'s part at line 37", &[]);
    for name in ["later", "Q.later"] {
        let text = format!("mod Q where\n  q : N\n  q = {name}\n\n  later : N\n  later = z");
        below(&text, "declares it further down, at line", &[]);
    }
    let outer =
        |it: &str| format!("o : N\no = z\n\nmod Q where\n  q : N\n  q = {it}\n\n  o : N\n  o = z");
    let said = "this block declares its own further down";
    below(&outer("o"), said, &[&outer("lib.File.o")]);
}

#[test]
fn lines_and_blocks_of_another_form_are_told_theirs() {
    const Q: &str = "mod Q where\n  pub q : N\n  q = z";
    below(
        &format!("from Q use q\n{Q}"),
        "move it below that block",
        &[&format!("{Q}\nfrom Q use q")],
    );
    let header = refusal("lib.File", format!("from P use p\n{FILE}"));
    assert!(header.contains("move it below that block"), "{header}");
    below("mod Q where\nq : N\nq = z", "this block is empty", &[Q]);
    below(
        "mod Q.R where\n  q : N\n  q = z",
        "a block has one name",
        &[],
    );
    below("mod where\n  q : N\n  q = z", "with a name that is no", &[]);
    below(
        "from Z use h",
        "the block `X` has it; write `X.Z`",
        &["from X.Z use h"],
    );
    let passes = "mod Q (b : N) where\n  pub from P use p\n  q : N\n  q = b";
    below(
        passes,
        "has parameters that `p` does not take",
        &[&passes.replace("pub ", "")],
    );
    let shut = "mod Q (b : N) where\n  q : N\n  q = b\n\nuse Q z as W";
    below(
        shut,
        "has no `pub` item",
        &[&shut.replace("  q :", "  pub q :")],
    );
    below("use P as X", "is the name of a block here", &["use P as W"]);
    let again = |it: &str| {
        format!(
            "mod Q {{l}} {{a b : N}} where\n  q : N\n  q = a\n\nmod Q {{l}} {it} where\n  r : N\n  r = b"
        )
    };
    below(&again("{a b}"), "braces of its own", &[&again("{a} {b}")]);
    let later = "mod Q (b : N) where\n  pub q : N\n  q = b\n\nuse Q z as W\n\nmod Q b where\n  r : N\n  r = b";
    below(later, "is opened again below, at line 36", &[]);
    let hidden = |it: &str| {
        format!("mod Q where\n  from {it}lib.Base use z as lib\n  from {it}lib.Base use s as t")
    };
    below(
        &hidden(""),
        "hides is written `package.lib`",
        &[&hidden("package.")],
    );
    let refused = "use X nope as W\n\nt : N\nunfolding W.f\nt = z";
    let all = format!("{FILE}{refused}\n");
    assert!(!refusal("lib.File", all).contains("an `open` line"));
    below(
        "mod Q where\n  q : Q.q\n  q = z",
        "it is being declared here",
        &[],
    );
    let above = "record R : Type 0 where\n  n : N\n\nr : R\nr = record { n = z }\n\nt : N\nt = r.n\n\nmod r where\n  u : N\n  u = z";
    below(above, "write `(r).n`", &[&above.replace("r.n", "(r).n")]);
    below("mod Q {\n  q : N\n  q = z\n}", "a block has no braces", &[]);
    below("mod W = X z", "`use a.b t as N`", &["use X z as W"]);
    below("t : N\nt = P::p", "`P.p`", &[]);
    let item =
        "mod T where\n  record T : Type 0 where\n    a : N\n  f : N\n  f = z\n  g : N\n  g = T.f";
    below(item, "of the block write `f`", &[&item.replace("T.f", "f")]);
    let hides = "data T : Type 0 where\n  e : T\n\nmod A where\n  mod T where\n    f : N\n    f = z\n  g : T\n  g = e";
    let followed = hides.replace("g : T", "g : lib.File.T");
    below(hides, "write `lib.File.T` for that", &[&followed]);
    let brought = "mod A where\n  mod N where\n    f : Type 0\n    f = Unit\n  g : N\n  g = z";
    let followed = brought.replace("g : N", "g : lib.Base.N");
    below(brought, "write `lib.Base.N` for that", &[&followed]);
    below("open P\nt : N\nt = p", "write `from X use f, g`", &[]);
    below(
        "from P z use p",
        "has no parameter that is not given",
        &["from P use p"],
    );
    below(
        &format!("{Q}\n  r : N\n  r = q q"),
        "more than `q` takes",
        &[],
    );
}
