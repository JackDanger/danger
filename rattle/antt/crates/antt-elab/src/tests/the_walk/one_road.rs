// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One path, one answer: a table of texts, each read four ways from one file. A `use` line through another module's re-export, a `use` line by the module's own path, a dotted name through
//! the re-export in a declaration, and a dotted name by the module's own path. Each family says the answer that all of its columns are to give: the verdict, the item that the name means
//! (by the normal form of the text's definition) and whether the file is warned. A family's text is its column's header, then its declaration, ending in the column's name.

use super::*;

/// What a column of a family gives.
#[derive(Clone, Copy)]
enum Want<'a> {
    /// admitted, and the definition `g` or `t` has this normal form. With a warning or not.
    Means(&'a str, bool),
    /// admitted, with nothing to read. With a warning or not.
    Admitted(bool),
    Refused,
}
use Want::{Admitted, Means, Refused};

impl Want<'_> {
    fn words(self) -> String {
        match self {
            Means(item, warned) => format!("admitted, `{item}`, warned: {warned}"),
            Admitted(warned) => format!("admitted, warned: {warned}"),
            Refused => "refused".to_string(),
        }
    }
}

/// `columns`: a `use` line through the re-export, and by the module's own path, then a dotted name through it, and by the module's own path, each as the file's header and the name behind
/// `decl`. A family with fewer columns has no term to hold beside the line.
struct Family {
    name: &'static str,
    files: &'static [(&'static str, &'static str)],
    reader: &'static str,
    decl: &'static str,
    columns: &'static [(&'static str, &'static str)],
    want: Want<'static>,
}

const X: (&str, &str) = ("src/X.antt", "pub use lib.D as DD\n");
const P_BELOW: &str =
    "pub mod K\n\nabbrev p : Type 1\np = Type 0\n\nabbrev pub y : Type 1\ny = Type 0\n";
const P_BESIDE: &str = "abbrev p : Type 1\np = Type 0\n\nabbrev pub y : Type 1\ny = Type 0\n";
const BELOW: &[(&str, &str)] = &[("src/D.antt", P_BELOW), X];
const BESIDE: &[(&str, &str)] = &[("src/D.antt", P_BESIDE), X];
const CONSTRUCTORS: &[(&str, &str)] = &[
    (
        "src/D.antt",
        "pub mod K\n\npub data A : Type 0 where\n  zero : A\n\ndata B : Type 0 where\n  zero : B\n",
    ),
    X,
];
const RECORD: (&str, &str) = (
    "src/P.antt",
    "pub record T : Type 2 where\n  pub x : Type 1\n",
);
const HAS_X: (&str, &str) = (
    "src/M.antt",
    "from lib.P use T\n\nabbrev pub x : T → Type 1\nx r = Type 0\n",
);
const Q: (&str, &str) = ("src/Q.antt", "pub use lib.R as RR\n");
const ITEM_BESIDE_MODULE: &[(&str, &str)] = &[
    RECORD,
    HAS_X,
    (
        "src/R.antt",
        "pub mod K\nfrom lib.P use T\npub use lib.M as T\n",
    ),
    Q,
];
const THE_SAME_FROM_OUTSIDE: &[(&str, &str)] = &[
    RECORD,
    HAS_X,
    ("src/R.antt", "from lib.P use T\npub use lib.M as T\n"),
    Q,
];
const ITEM_BY_A_PRIVATE_ROW: &[(&str, &str)] = &[
    RECORD,
    HAS_X,
    ("src/Hm.antt", "pub from lib.P use T\n"),
    ("src/R.antt", "pub mod K\nuse lib.Hm as H\n"),
    Q,
];
const ADVICE: &[(&str, &str)] = &[
    (
        "src/R.antt",
        "pub mod Kid\n\nabbrev hid : Type 1\nhid = Type 0\n",
    ),
    (
        "src/P.antt",
        "pub record T : Type 1 where\n  pub hid : Type 0\n",
    ),
    ("src/Q.antt", "pub use lib.R as T\npub from lib.P use T\n"),
];
const OPEN: (&str, &str) = ("src/D/Open.antt", "abbrev pub o : Type 1\no = Type 0\n");
const CHILD_BELOW: &[(&str, &str)] = &[("src/D.antt", "pub mod K\npub mod Open\n"), OPEN, X];
const PRIVATE_CHILD: &[(&str, &str)] = &[("src/D.antt", "pub mod K\nmod Open\n"), OPEN, X];
const CHILD_BESIDE: &[(&str, &str)] = &[("src/D.antt", "pub mod Open\n"), OPEN, X];
const CHILD_BY_A_ROW: &[(&str, &str)] = &[
    (
        "src/D.antt",
        "pub mod K\npub mod Open\npub use lib.D.Open\n",
    ),
    OPEN,
    X,
];
const GLOB: &[(&str, &str)] = &[
    (
        "src/D.antt",
        "pub mod K\nuse lib.D.K.Sub as LL\n\nabbrev pub y : Type 1\ny = Type 0\n",
    ),
    X,
    (
        "src/D/K/Sub.antt",
        "abbrev pub w : Type 1\nw = Type 0\n\nabbrev hw : Type 1\nhw = Type 0\n",
    ),
];
const S: (&str, &str) = (
    "src/S.antt",
    "pub data U : Type 0 where\n  u : U\n\npub record R : Type 0 where\n  pub hid : U\n",
);
const T_OF_KID: (&str, &str) = (
    "src/R/Kid/T.antt",
    "pub use lib.R as R\npub from lib.S use R\n",
);
const COVERED_PRIVATE: &[(&str, &str)] = &[
    S,
    (
        "src/R.antt",
        "pub mod Kid\n\nabbrev hid : Type 1\nhid = Type 0\n",
    ),
    T_OF_KID,
];
const COVERED_PUB: &[(&str, &str)] = &[
    S,
    (
        "src/R.antt",
        "pub mod Kid\n\nabbrev pub hid : Type 1\nhid = Type 0\n",
    ),
    T_OF_KID,
];
const SUB: (&str, &str) = ("src/M/Sub.antt", "abbrev pub z : Type 1\nz = Type 0\n");
const ALIAS_DEEP: &[(&str, &str)] = &[
    RECORD,
    (
        "src/M.antt",
        "from lib.P use T\npub mod Sub\npub use lib.M.Sub as Sb\n\nabbrev pub x : T → Type 1\nx r = Type 0\n",
    ),
    SUB,
    (
        "src/R.antt",
        "pub mod K\nfrom lib.P use T\npub use lib.M as T\n",
    ),
    Q,
];
const ALIAS_GLOB: &[(&str, &str)] = &[
    RECORD,
    (
        "src/R.antt",
        "pub mod K\nfrom lib.P use T\npub use lib.R.K.Sub as T\n",
    ),
    Q,
    (
        "src/R/K/Sub.antt",
        "from lib.P use T\n\nabbrev pub x : T → Type 1\nx r = Type 0\n",
    ),
];

const TYPE: &str = "abbrev pub g : Type 1\ng = ";
const MEMBER: &str = "abbrev pub g : lib.P.T → Type 1\ng = ";
const NO_TYPE: &str =
    "abbrev k : {T : Type 0} → T → Type 1\nk x = Type 0\n\nabbrev pub t : Type 1\nt = k ";
const GIVEN: &str = "abbrev pub t : lib.D.A\nt = ";
const K: &str = "src/D/K.antt";
const R_K: &str = "src/R/K.antt";
const OUT: &str = "src/Out.antt";
const THE_MODULES: &str = "λ r. Type 0";
const THE_FIELD: &str = "λ r. r.x";
const THE_GLOBS: &str = "pub mod T\nfrom lib.R.Kid.T use *\n\nabbrev k {ℓ} : {A : Type ℓ} → A → Type 0\nk _ = ⊥\n\nabbrev pub s : Type 0\ns = k R.hid\n";

const FAMILIES: &[Family] = &[
    Family {
        name: "a private name from below",
        files: BELOW,
        reader: K,
        decl: TYPE,
        want: Means("Type 0", false),
        columns: &[
            ("from lib.X.DD use p\n", "p"),
            ("from lib.D use p\n", "p"),
            ("", "lib.X.DD.p"),
            ("", "lib.D.p"),
        ],
    },
    Family {
        name: "a private name from outside",
        files: BESIDE,
        reader: OUT,
        decl: TYPE,
        want: Refused,
        columns: &[
            ("from lib.X.DD use p\n", "p"),
            ("from lib.D use p\n", "p"),
            ("", "lib.X.DD.p"),
            ("", "lib.D.p"),
        ],
    },
    Family {
        name: "a pub name from below",
        files: BELOW,
        reader: K,
        decl: TYPE,
        want: Means("Type 0", false),
        columns: &[
            ("from lib.X.DD use y\n", "y"),
            ("from lib.D use y\n", "y"),
            ("", "lib.X.DD.y"),
            ("", "lib.D.y"),
        ],
    },
    Family {
        name: "a pub name from outside",
        files: BESIDE,
        reader: OUT,
        decl: TYPE,
        want: Means("Type 0", false),
        columns: &[
            ("from lib.X.DD use y\n", "y"),
            ("from lib.D use y\n", "y"),
            ("", "lib.X.DD.y"),
            ("", "lib.D.y"),
        ],
    },
    Family {
        name: "a pub and a private constructor of one spelling, no type to tell",
        files: CONSTRUCTORS,
        reader: K,
        decl: NO_TYPE,
        want: Refused,
        columns: &[
            ("from lib.X.DD use zero\n", "zero"),
            ("from lib.D use zero\n", "zero"),
            ("", "lib.X.DD.zero"),
            ("", "lib.D.zero"),
        ],
    },
    Family {
        name: "the same, with the type given",
        files: CONSTRUCTORS,
        reader: K,
        decl: GIVEN,
        want: Means("lib.D.A.zero", false),
        columns: &[
            ("from lib.X.DD use zero\n", "zero"),
            ("from lib.D use zero\n", "zero"),
            ("", "lib.X.DD.zero"),
            ("", "lib.D.zero"),
        ],
    },
    Family {
        name: "pub use of a constructor that a private one shares",
        files: CONSTRUCTORS,
        reader: K,
        decl: "",
        want: Refused,
        columns: &[
            ("pub from lib.X.DD use zero\n", ""),
            ("pub from lib.D use zero\n", ""),
        ],
    },
    Family {
        name: "a private item beside a pub row for a module",
        files: ITEM_BESIDE_MODULE,
        reader: R_K,
        decl: MEMBER,
        want: Means(THE_FIELD, true),
        columns: &[
            ("from lib.Q.RR.T use x\n", "x"),
            ("from lib.R.T use x\n", "x"),
            ("", "lib.Q.RR.T.x"),
            ("", "lib.R.T.x"),
        ],
    },
    Family {
        name: "the same from outside: the module's name",
        files: THE_SAME_FROM_OUTSIDE,
        reader: OUT,
        decl: MEMBER,
        want: Means(THE_MODULES, false),
        columns: &[
            ("from lib.Q.RR.T use x\n", "x"),
            ("from lib.R.T use x\n", "x"),
            ("", "lib.Q.RR.T.x"),
            ("", "lib.R.T.x"),
        ],
    },
    Family {
        name: "a name for the module, then a line",
        files: ITEM_BESIDE_MODULE,
        reader: R_K,
        decl: MEMBER,
        want: Means(THE_MODULES, false),
        columns: &[
            ("use lib.Q.RR.T as TT\nfrom TT use x\n", "x"),
            ("use lib.R.T as TT\nfrom TT use x\n", "x"),
            ("use lib.Q.RR.T as TT\n", "TT.x"),
            ("use lib.R.T as TT\n", "TT.x"),
        ],
    },
    Family {
        name: "the line above the line that names the module",
        files: ITEM_BESIDE_MODULE,
        reader: R_K,
        decl: MEMBER,
        want: Means(THE_MODULES, false),
        columns: &[
            ("from TT use x\nuse lib.Q.RR.T as TT\n", "x"),
            ("from TT use x\nuse lib.R.T as TT\n", "x"),
            ("use lib.Q.RR.T as TT\n", "TT.x"),
            ("use lib.R.T as TT\n", "TT.x"),
        ],
    },
    Family {
        name: "the warning's advice, read back",
        files: ADVICE,
        reader: "src/R/Kid.antt",
        decl: TYPE,
        want: Means("Type 0", false),
        columns: &[
            ("use lib.Q.T as Tm\nfrom Tm use hid\n", "hid"),
            ("from package.lib.R use hid\n", "hid"),
            ("use lib.Q.T as Tm\n", "Tm.hid"),
            ("", "package.lib.R.hid"),
        ],
    },
    Family {
        name: "a child behind a row, from below",
        files: CHILD_BELOW,
        reader: K,
        decl: TYPE,
        want: Means("Type 0", false),
        columns: &[
            ("from lib.X.DD.Open use o\n", "o"),
            ("from lib.D.Open use o\n", "o"),
            ("", "lib.X.DD.Open.o"),
            ("", "lib.D.Open.o"),
        ],
    },
    Family {
        name: "a child behind a row, from outside",
        files: CHILD_BESIDE,
        reader: OUT,
        decl: TYPE,
        want: Means("Type 0", false),
        columns: &[
            ("from lib.X.DD.Open use o\n", "o"),
            ("from lib.D.Open use o\n", "o"),
            ("", "lib.X.DD.Open.o"),
            ("", "lib.D.Open.o"),
        ],
    },
    Family {
        name: "a table's row brings the child itself",
        files: CHILD_BY_A_ROW,
        reader: K,
        decl: TYPE,
        want: Means("Type 0", false),
        columns: &[
            ("from lib.X.DD.Open use o\n", "o"),
            ("from lib.D.Open use o\n", "o"),
            ("", "lib.X.DD.Open.o"),
            ("", "lib.D.Open.o"),
        ],
    },
    Family {
        name: "an item by a private row beside a module under one name",
        files: ITEM_BY_A_PRIVATE_ROW,
        reader: R_K,
        decl: MEMBER,
        want: Means(THE_FIELD, true),
        columns: &[
            ("from lib.Q.RR.H use T\nuse lib.M as T\nfrom T use x\n", "x"),
            ("from lib.R.H use T\nuse lib.M as T\nfrom T use x\n", "x"),
            ("from lib.Q.RR.H use T\nuse lib.M as T\n", "T.x"),
            ("from lib.R.H use T\nuse lib.M as T\n", "T.x"),
        ],
    },
    Family {
        name: "a glob through a private row to a module below the file",
        files: GLOB,
        reader: K,
        decl: TYPE,
        want: Means("Type 0", false),
        columns: &[
            ("pub mod Sub\nfrom lib.X.DD.LL use *\n", "w"),
            ("pub mod Sub\nfrom lib.D.LL use *\n", "w"),
            ("pub mod Sub\n", "lib.X.DD.LL.w"),
            ("pub mod Sub\n", "lib.D.LL.w"),
        ],
    },
    Family {
        name: "a glob of a module that the file stands below",
        files: GLOB,
        reader: K,
        decl: "",
        want: Refused,
        columns: &[
            ("pub mod Sub\nfrom lib.X.DD use *\n", ""),
            ("pub mod Sub\nfrom lib.D use *\n", ""),
        ],
    },
    Family {
        name: "the same beside a line that names the module",
        files: GLOB,
        reader: K,
        decl: "",
        want: Refused,
        columns: &[
            ("pub mod Sub\nfrom lib.D use y\nfrom lib.X.DD use *\n", ""),
            ("pub mod Sub\nfrom lib.D use y\nfrom lib.D use *\n", ""),
        ],
    },
    Family {
        name: "the same, a pub glob",
        files: GLOB,
        reader: K,
        decl: "",
        want: Refused,
        columns: &[
            ("pub mod Sub\npub from lib.X.DD use *\n", ""),
            ("pub mod Sub\npub from lib.D use *\n", ""),
        ],
    },
    Family {
        name: "a private name that a member covers, by a glob",
        files: COVERED_PRIVATE,
        reader: "src/R/Kid.antt",
        decl: "",
        want: Admitted(true),
        columns: &[(THE_GLOBS, "")],
    },
    Family {
        name: "the same with a pub name",
        files: COVERED_PUB,
        reader: "src/R/Kid.antt",
        decl: "",
        want: Admitted(true),
        columns: &[(THE_GLOBS, "")],
    },
    Family {
        name: "a second name for a module is refused by every road",
        files: ALIAS_DEEP,
        reader: R_K,
        decl: MEMBER,
        want: Refused,
        columns: &[
            ("use lib.Q.RR.T as TT\nuse TT as T2\nfrom T2 use x\n", "x"),
            ("use lib.R.T as TT\nuse TT as T2\nfrom T2 use x\n", "x"),
            ("use lib.Q.RR.T as TT\nuse TT as T2\n", "T2.x"),
            ("use lib.R.T as TT\nuse TT as T2\n", "T2.x"),
        ],
    },
    Family {
        name: "a name for the module, then a line two names deep",
        files: ALIAS_DEEP,
        reader: R_K,
        decl: TYPE,
        want: Means("Type 0", false),
        columns: &[
            ("use lib.Q.RR.T as TT\nfrom TT.Sb use z\n", "z"),
            ("use lib.R.T as TT\nfrom TT.Sb use z\n", "z"),
            ("use lib.Q.RR.T as TT\n", "TT.Sb.z"),
            ("use lib.R.T as TT\n", "TT.Sb.z"),
        ],
    },
    Family {
        name: "a name for the module that an item shares: the member comes first",
        files: ALIAS_DEEP,
        reader: R_K,
        decl: MEMBER,
        want: Means(THE_FIELD, true),
        columns: &[
            (
                "use lib.Q.RR.T as TT\nfrom lib.P use T as TT\nfrom TT use x\n",
                "x",
            ),
            (
                "use lib.R.T as TT\nfrom lib.P use T as TT\nfrom TT use x\n",
                "x",
            ),
            ("use lib.Q.RR.T as TT\nfrom lib.P use T as TT\n", "TT.x"),
            ("use lib.R.T as TT\nfrom lib.P use T as TT\n", "TT.x"),
        ],
    },
    Family {
        name: "pub use behind a name for the module",
        files: ALIAS_DEEP,
        reader: R_K,
        decl: "",
        want: Admitted(false),
        columns: &[
            ("use lib.Q.RR.T as TT\npub from TT use x\n", ""),
            ("use lib.R.T as TT\npub from TT use x\n", ""),
        ],
    },
    Family {
        name: "a name for a module below the file, then a glob",
        files: ALIAS_GLOB,
        reader: R_K,
        decl: MEMBER,
        want: Means(THE_MODULES, false),
        columns: &[
            ("pub mod Sub\nuse lib.Q.RR.T as TT\nfrom TT use *\n", "x"),
            ("pub mod Sub\nuse lib.R.T as TT\nfrom TT use *\n", "x"),
            ("pub mod Sub\nuse lib.Q.RR.T as TT\n", "TT.x"),
            ("pub mod Sub\nuse lib.R.T as TT\n", "TT.x"),
        ],
    },
    Family {
        name: "a name for a module by its own path",
        files: ALIAS_DEEP,
        reader: R_K,
        decl: MEMBER,
        want: Means(THE_MODULES, false),
        columns: &[
            ("use lib.M as TT\nfrom TT use x\n", "x"),
            ("use lib.M as TT\n", "TT.x"),
        ],
    },
    Family {
        name: "a name for the module, from outside",
        files: THE_SAME_FROM_OUTSIDE,
        reader: OUT,
        decl: MEMBER,
        want: Means(THE_MODULES, false),
        columns: &[
            ("use lib.Q.RR.T as TT\nfrom TT use x\n", "x"),
            ("use lib.R.T as TT\nfrom TT use x\n", "x"),
            ("use lib.Q.RR.T as TT\n", "TT.x"),
            ("use lib.R.T as TT\n", "TT.x"),
        ],
    },
    Family {
        name: "pub use of a private child",
        files: PRIVATE_CHILD,
        reader: K,
        decl: "",
        want: Refused,
        columns: &[
            ("pub use lib.X.DD.Open\n", ""),
            ("pub use lib.D.Open\n", ""),
        ],
    },
    Family {
        name: "pub use of a private child, under another name, and behind a name for its parent",
        files: PRIVATE_CHILD,
        reader: K,
        decl: "",
        want: Refused,
        columns: &[
            ("pub use lib.X.DD.Open as Oo\n", ""),
            ("pub use lib.D.Open as Oo\n", ""),
            ("use lib.X.DD as Zd\npub use Zd.Open\n", ""),
            ("use lib.D as Zd\npub use Zd.Open\n", ""),
        ],
    },
    Family {
        name: "a private child, with no pub",
        files: PRIVATE_CHILD,
        reader: K,
        decl: TYPE,
        want: Means("Type 0", false),
        columns: &[
            ("use lib.X.DD.Open\n", "Open.o"),
            ("use lib.D.Open\n", "Open.o"),
            ("", "lib.X.DD.Open.o"),
            ("", "lib.D.Open.o"),
        ],
    },
    Family {
        name: "pub use of a pub child of a private child",
        files: &[
            ("src/D.antt", "pub mod K\nmod H\n"),
            ("src/D/H.antt", "pub mod I\n"),
            ("src/D/H/I.antt", "abbrev pub o : Type 1\no = Type 0\n"),
            X,
        ],
        reader: K,
        decl: "",
        want: Admitted(false),
        columns: &[("pub use lib.X.DD.H.I\n", ""), ("pub use lib.D.H.I\n", "")],
    },
];

/// What a column gives, of the family `f`: the column `k`.
fn reads(f: &Family, k: usize) -> String {
    let (header, name) = f.columns[k];
    let text = match f.decl {
        "" => header.to_string(),
        decl => format!("{header}\n{decl}{name}\n"),
    };
    let mut files = vec![LIB];
    files.extend_from_slice(f.files);
    files.push((f.reader, &text));
    // (the modules at the top, for the library's root, and the project's own file is no module)
    let at_the_top = |file: &&(&str, &str)| {
        let name = file.0.strip_prefix("src/")?.strip_suffix(".antt")?;
        (!name.contains('/')).then(|| format!("pub mod {name}\n"))
    };
    let root: String = files.iter().filter_map(|file| at_the_top(&file)).collect();
    files.push(("src/Lib.antt", &root));
    let tree = Tree::new(
        &format!(
            "four-columns-{}-{k}",
            f.name.replace([' ', ':', '\'', '(', ')'], "-")
        ),
        &files,
    );
    let (path, has_a_body) = (tree.path(f.reader), !f.decl.is_empty());
    let probe = if f.decl.contains("abbrev pub t") {
        "t"
    } else {
        "g"
    };
    antt_terms::with_large_stack(move |stack| {
        let src = std::fs::read_to_string(&path).unwrap();
        let c = crate::session::check_path(&path, &src, opts(stack));
        if c.stopped.is_some() || c.decls.iter().any(|d| d.status != Status::Admitted) {
            return Refused.words();
        }
        let warned = !c.header_warnings.is_empty();
        match has_a_body {
            true => Means(&c.normal_form(probe).expect("it is admitted"), warned).words(),
            false => Admitted(warned).words(),
        }
    })
}

/// Every family's columns give what the family says.
#[test]
fn one_path_has_one_answer_by_every_road() {
    let mut off: Vec<String> = Vec::new();
    for f in FAMILIES {
        let said: Vec<String> = (0..f.columns.len()).map(|k| reads(f, k)).collect();
        if said.iter().any(|said| *said != f.want.words()) {
            let wanted = f.want.words();
            off.push(format!("{}: wanted {wanted:?}, said {said:?}", f.name));
        }
    }
    assert!(
        off.is_empty(),
        "{} of {} families:\n{}",
        off.len(),
        FAMILIES.len(),
        off.join("\n")
    );
}
