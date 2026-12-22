// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Libraries that are mounted at paths for the texts of a library ([`crate::project::Mount`]).

use crate::artifact::Validity;
use crate::project::{Library, Mount, Project};
use crate::session::{
    Cache, CheckOptions, CheckedFile, LibraryChecked, check_library, check_project,
};

const LIBRARIES: [(&str, &[usize]); 13] = [
    ("R", &[]),
    ("c-specs", &[0]),
    ("c-proofs", &[0, 1]),
    ("c-face", &[1, 2]),
    ("d", &[3, 0]),
    ("l_x", &[]),
    ("e", &[3, 5]),
    ("g", &[3, 1, 2]),
    ("h", &[7, 1]),
    ("k", &[7, 2]),
    ("m", &[8]),
    ("n", &[1]),
    ("f", &[0, 3, 1, 2]),
];

/// The project of `libraries`, each by its name, which is its folder's under `dir`, and its dependencies.
fn project_of(dir: &std::path::Path, libraries: &[(&str, &[usize])]) -> Project {
    let each =
        |&(name, deps): &(&str, &[usize])| Library::of_files(name, dir.join(name), deps.to_vec());
    Project {
        file: dir.join("antt-project.json"),
        libraries: libraries.iter().map(each).collect(),
        native_extensions: Vec::new(),
        axioms: Vec::new(),
        mounts: Vec::new(),
        unread: Vec::new(),
    }
}

const MOUNTS: [(&str, &str, &str); 21] = [
    ("n", "c-specs", "R.a_b.c_d"),
    ("h", "c-specs", "h.dead"),
    ("h", "g", "h.G"),
    ("k", "c-proofs", "g.Net.shut"),
    ("g", "g", "app"),
    ("g", "c-face", "app.Net.seen"),
    ("g", "c-proofs", "app.Net.shut"),
    ("g", "c-specs", "app.Net.In.hid"),
    ("e", "l_x", "Q"),
    ("c-specs", "c-specs", "R.k.a.longer.way"),
    ("c-face", "c-face", "R.c"),
    ("e", "c-face", "also"),
    ("f", "c-specs", "x"),
    ("f", "c-proofs", "x.More"),
    ("c-specs", "c-specs", "R.c.specs"),
    ("c-proofs", "c-specs", "R.c.specs"),
    ("c-proofs", "c-proofs", "R.c.proofs"),
    ("c-face", "c-specs", "own.specs"),
    ("c-face", "c-proofs", "own.proofs"),
    ("d", "c-face", "R.c"),
    ("e", "c-face", "R.c"),
];

fn names(of: &str) -> String {
    format!("abbrev pub t : Type 1\nt = {of}\n")
}

/// The files, and what becomes of each: admitted, or refused with these words.
fn laid() -> Vec<(&'static str, String, Option<&'static str>)> {
    let over = |line: &str, of: &str| format!("{line}\n\n{}", names(of));
    let mods = |all: &str| (all.split(' ').map(|m| format!("pub mod {m}\n"))).collect::<String>();
    let near = "pub data N : Type 0 where\n  z : N\n\npub a : N\na = z\n\nabbrev pub Is : Type 0\nIs = Path N a z\n\nabbrev pub t : Type 1\nt = R.Syntax.t\n\ninfixl 20 ◌⊕◌\npub ◌⊕◌ : N → N → N\nx ⊕ y = x\n\npub far : N\nfar = z\n\nabbrev pub IsFar : Type 0\nIsFar = Path N far z\n";
    let shows = |from: &str| format!("from {from} use Is, z\n\npub p : Is\np = λ i. z\n");
    vec![
        (
            "R/Lib",
            format!(
                "pub mod Syntax\n\n{}",
                names("Type 0").replace("t :", "k :").replace("t =", "k =")
            ),
            None,
        ),
        ("R/Syntax", names("Type 0"), None),
        (
            "c-specs/Lib",
            mods("Near A B C D E F G H I J K L M N O P Q S Rec Two T U V W"),
            None,
        ),
        ("c-specs/Near", near.into(), None),
        ("c-specs/A", names("R.c.specs.Near.t"), None),
        (
            "c-specs/B",
            over("from R.c.specs.Near use t as u", "u"),
            None,
        ),
        ("c-specs/C", over("use R.c.specs.Near", "Near.t"), None),
        ("c-specs/D", over("use R.c.specs", "specs.Near.t"), None),
        (
            "c-specs/E",
            over("use R.c.specs as S\nfrom S.Near use t as u", "u"),
            None,
        ),
        (
            "c-specs/F",
            over("abbrev s : Type 1\ns = Type 0", "package.R.c.specs.F.s"),
            None,
        ),
        ("c-specs/G", names("R.c.proofs.Echo.t"), Some("R.c")),
        (
            "c-specs/H",
            "use R.c.proofs.Echo\n".into(),
            Some("not found: `R.c.proofs`"),
        ),
        ("c-specs/I", names("c-specs.Near.t"), Some("c-specs")),
        (
            "c-specs/J",
            "use c-specs.Near\n".into(),
            Some("mounted here, at `R.c.specs`"),
        ),
        (
            "c-specs/K",
            shows("R.c.specs.Near"),
            Some("from R.c.specs.Near use a"),
        ),
        (
            "c-specs/L",
            "from R.c.specs.Near use none\n".into(),
            Some("module `R.c.specs.Near` has no `none`"),
        ),
        ("c-specs/M", "use R.c\n".into(), Some("not found: `R.c`")),
        ("c-proofs/Lib", "pub mod Echo\nmod Hid\n".into(), None),
        ("c-specs/P", over("from R use k", "R.k"), None),
        (
            "c-specs/Q",
            over("from R.c.specs.Near use N", "Is"),
            Some("module `R.c.specs.Near`, which"),
        ),
        (
            "c-specs/S",
            "from R.c.specs.Near use N\nuse c-specs.Near\n".into(),
            Some("mounted here, at `R.c.specs`"),
        ),
        (
            "c-specs/Rec",
            format!(
                "pub record Rec : Type 1 where\n  pub t : Type 0\n\n{}",
                names("Type 0")
            ),
            None,
        ),
        (
            "c-specs/Two",
            "pub use R.c.specs.Rec\npub from R.c.specs.Rec use Rec\n".into(),
            None,
        ),
        (
            "c-specs/T",
            "pub from R.c.specs.Two.Rec use t\n".into(),
            None,
        ),
        (
            "c-specs/U",
            over("use R.c.specs.Two", "Path _ Two.Rec.t Two.Rec.t"),
            None,
        ),
        (
            "c-specs/W",
            "from R.c.specs.Near use N\n\nf : N → N\nf x = elim x as (λ _. N) [ ]\n".into(),
            Some("`R.c.specs.Near.z ↦"),
        ),
        (
            "c-specs/V",
            "from R.c.specs.Near use N, z\n\npub v : N\nv = z ⊕ z\n".into(),
            Some("which module `R.c.specs.Near` has"),
        ),
        (
            "d/G",
            shows("R.c.specs.Near").replace("Is", "IsFar"),
            Some("‹out of reach R.c.specs.Near.far›"),
        ),
        ("c-proofs/Hid", names("Type 0"), None),
        ("c-specs/N", "use R.c.specs.O\n".into(), Some("R.c.specs.O")),
        ("c-specs/O", "use R.c.specs.N\n".into(), Some("R.c.specs.N")),
        (
            "c-face/Enters",
            names("own.proofs.Hid.t"),
            Some("private to `own.proofs`"),
        ),
        (
            "c-proofs/Echo",
            over("pub mod In\nfrom R.c.specs.Near use N", "R.c.specs.A.t"),
            None,
        ),
        ("c-face/Lib", mods("specs proofs Enters"), None),
        ("c-face/specs", mods("Near"), None),
        (
            "c-face/specs/Near",
            "pub from own.specs.Near use N, z, a, Is, IsFar, t\n".into(),
            None,
        ),
        ("c-face/proofs", "pub use own.proofs.Echo\n".into(), None),
        ("d/Lib", mods("A B C D E F G"), None),
        (
            "d/A",
            over("from R.c.specs.Near use N", "R.c.specs.Near.t"),
            None,
        ),
        ("d/B", over("use R.Syntax", "R.c.proofs.Echo.t"), None),
        (
            "d/C",
            shows("R.c.specs.Near"),
            Some("from R.c.specs.Near use a"),
        ),
        ("d/D", "use c-specs.Near\n".into(), Some("c-specs")),
        ("e/Lib", mods("A B C D"), None),
        ("l_x/Lib", names("Type 0"), None),
        ("e/D", over("use Q", "l_x.t"), Some("l_x")),
        ("e/C", over("use also.specs.Near", "R.c.specs.Near.t"), None),
        (
            "d/E",
            over("use R as Q\nfrom Q.c.specs.Near use N", "Q.c.proofs.Echo.t"),
            None,
        ),
        ("g/Lib", mods("Net A B C D Both"), Some("it has two files")),
        (
            "g/Net/Lib",
            over(
                "pub mod seen\nmod shut\npub mod In\nuse app.Net.seen\nfrom shut.Echo use t as u",
                "shut.Echo.In.t",
            ),
            None,
        ),
        (
            "g/Net/In",
            over(
                "mod hid\nuse app.Net.shut.Echo\npub use app.Net.seen as S",
                "hid.Near.t",
            ),
            None,
        ),
        (
            "g/A",
            shows("app.Net.seen.specs.Near"),
            Some("from app.Net.seen.specs.Near use a"),
        ),
        (
            "g/B",
            names("app.Net.shut.Echo.t"),
            Some("private to `app.Net`"),
        ),
        (
            "g/C",
            "use c-face.specs\n".into(),
            Some("mounted here, at `app.Net.seen`"),
        ),
        (
            "g/D",
            over("use app.Net as N", "N.seen.proofs.Echo.t"),
            None,
        ),
        (
            "h/Lib",
            over(
                "pub mod A\npub mod B\npub mod G\nfrom G.Net.seen.specs.Near use N",
                "G.Net.In.S.proofs.Echo.t",
            ),
            None,
        ),
        (
            "h/A",
            shows("h.G.Net.seen.specs.Near"),
            Some("from h.G.Net.seen.specs.Near use a"),
        ),
        (
            "h/B",
            over("use h.G.Net.seen.specs", "c-face.specs.Near.t"),
            Some("c-face"),
        ),
        ("d/F", over("use R.c.proofs.Echo", "Echo.In.t"), None),
        ("c-proofs/Echo/In", names("Type 0"), None),
        (
            "k/Lib",
            over("from g.Net.shut.Echo use t as u", "g.Net.shut.Echo.In.t"),
            None,
        ),
        (
            "m/Lib",
            shows("h.G.Net.seen.specs.Near"),
            Some("from h.G.Net.seen.specs.Near use a"),
        ),
        ("n/Lib", mods("A B C"), None),
        (
            "n/A",
            shows("R.a_b.c_d.Near"),
            Some("from R.a_b.c_d.Near use a"),
        ),
        ("n/B", names("R.a_b.c_d.Near.t"), None),
        ("n/C", over("use R.a_b.c_d", "c_d.Near.t"), None),
        ("f/Lib", mods("B C"), None),
        ("f/B", names("x.More.Echo.t"), None),
        ("f/C", names("x.A.t"), None),
        ("e/A", names("R.c.specs.Near.t"), None),
        ("e/B", "use R.none.X\n".into(), Some("module `R.none`")),
    ]
}

fn held_to_what_is_wanted(c: &LibraryChecked) -> usize {
    let mut held = 0;
    for (file, _, wanted) in laid() {
        let at = |m: &&crate::session::ModuleReport| {
            (m.path.as_ref()).is_some_and(|p| p.ends_with(format!("{file}.antt")))
        };
        let Some(m) = c.modules.iter().find(at) else {
            continue;
        };
        let errors = (m.decls.iter().flat_map(|d| &d.errors)).chain(&m.stopped);
        let warned = (m.header_warnings.iter()).map(crate::report::header_warning_text);
        let said: String = (errors.map(|e| e.words().into_owned()).chain(warned)).collect();
        let covers = ["c-specs/Two", "c-specs/T", "c-specs/U"].contains(&file);
        assert_eq!(
            covers,
            said.contains("`package.R.c.specs.Rec.t`"),
            "{file}: {said}"
        );
        // (no text is shown a name that it cannot write, but for one that it wrote, and in advice on the project file)
        let wrote = |name: &&str| m.src.contains(name) || said.contains("antt-project.json");
        let names = ["c-specs", "c-proofs", "c-face"];
        assert!(
            names.iter().all(|n| wrote(n) || !said.contains(n)),
            "{file}: {said}"
        );
        match wanted {
            None => assert!(m.accepted(), "{file}: {said}"),
            Some(words) => assert!(!m.accepted() && said.contains(words), "{file}: {said}"),
        }
        held += 1;
    }
    held
}

/// A library gains a child where another is mounted: the check is refused, whatever it has kept. So is one with a mount in the library's own tree where a file lies.
#[test]
fn nothing_stands_once_a_mount_meets_a_child() {
    let dir = std::env::temp_dir().join(format!("antt-mounts-meet-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let write = |file: &str, text: &str| {
        let at = dir.join(file);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    };
    write("X/Lib.antt", &names("x.M.t"));
    write("K/Lib.antt", &names("Type 0"));
    write("L/M.antt", "");
    let mut project = project_of(&dir, &[("X", &[1, 2]), ("K", &[]), ("L", &[])]);
    project.mounts = Vec::from([(2, "x"), (1, "x.M")].map(|(library, at)| Mount {
        by: 0,
        library,
        at: at.to_string(),
    }));
    for (l, own, file, accepted) in [
        ("", "", false, true),
        ("", "", false, true),
        ("pub mod M\n", "", false, false),
        ("", "", false, true),
        ("", "-- no line\n", false, true),
        ("", "mod Own\n", false, true),
        ("", "mod Own\n", false, true),
        ("", "mod Own\n", true, false),
    ] {
        write("L/Lib.antt", l);
        write("X/Lib.antt", &format!("{own}\n{}", names("x.M.t")));
        if !own.is_empty() && project.mounts.len() == 2 {
            let at = "X.Own".to_string();
            project.mounts.push(Mount {
                by: 0,
                library: 1,
                at,
            });
        }
        if file {
            write("X/Own/Lib.antt", "");
        }
        let (project, dir) = (project.clone(), dir.join("cache"));
        let checked = antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                session_wanted: false,
                ..CheckOptions::on(stack)
            };
            check_library(&project, 0, opts).expect("listed").accepted()
        });
        assert_eq!(checked, accepted, "{l}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A module above a mount has a `pub` name where the mount's path goes on. Beside a type or what a line brings, the check is refused even with a filled cache.
/// Beside a definition the direct path reads the mount, and a path through a row is refused once the mount exists.
#[test]
fn a_name_that_a_mount_meets_has_one_meaning() {
    let dir = std::env::temp_dir().join(format!("antt-mounts-name-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let write = |file: &str, text: &str| {
        let at = dir.join(file);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    };
    let accepted = |mounts: &[(usize, &str)]| {
        let mut project = project_of(&dir, &[("X", &[1, 2]), ("K", &[]), ("L", &[])]);
        let (by, dir) = (0, dir.join("cache"));
        project.mounts = (mounts
            .iter()
            .map(|&(library, at)| (library, at.to_string())))
        .map(|(library, at)| Mount { by, library, at })
        .collect();
        antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                session_wanted: false,
                ..CheckOptions::on(stack)
            };
            check_library(&project, 0, opts).expect("listed").accepted()
        })
    };
    let d = "pub d : record { t : Type 0 ; e : record { t : Type 0 } }\n\
             d = record { t = Unit {0} ; e = record { t = Unit {0} } }\n";
    write("K/Lib.antt", &names("Type 0"));
    write("L/Lib.antt", "pub mod M\npub mod N\n");
    write("L/N.antt", d);
    write("L/M/kid.antt", "pub mod low\npub from low use *\n");
    write("L/M/kid/low.antt", d);
    write("L/M/d.antt", "");
    write("X/Q.antt", "pub use x.M as MM\n");
    for way in ["d", "d.e"] {
        let at = format!("x.M.{way}");
        write(
            "X/Lib.antt",
            &format!("mod Q\n\n{}", names(&format!("{at}.t"))),
        );
        for (m, wanted) in [
            ("", true),
            ("pub record d : Type 1 where\n  pub t : Type 0\n", false),
            ("record d : Type 1 where\n  pub t : Type 0\n", true),
            ("mod _ where\n  pub data «d» : Type 0 where\n", false),
            (d, true),
            ("pub from L.N use d\n", false),
            ("pub use L.N as d\n", false),
            ("use L.N as d\n", true),
            ("pub mod kid\npub from kid use *\n", false),
            ("pub mod kid\nfrom kid use *\n", true),
            (&format!("pub mod d\n{d}"), way == "d.e"),
        ] {
            write("L/M.antt", m);
            assert_eq!(accepted(&[(2, "x"), (1, &at)]), wanted, "{at}: {m}");
        }
        write("L/M.antt", d);
        for (line, mm) in [
            ("", "Q.MM"),
            ("use Q.MM\n", "MM"),
            ("from Q use *\n", "MM"),
            ("use y.M as MM\n", "MM"),
        ] {
            for (field, beside_the_mount) in [
                (format!("{mm}.{way}.t"), false),
                (format!("({mm}.d).{}t", &"e."[..way.len() - 1]), true),
            ] {
                write(
                    "X/Lib.antt",
                    &format!("mod Q\n{line}\nt : Type 0\nt = {field}\n"),
                );
                assert!(accepted(&[(2, "x"), (2, "y")]), "{field}");
                let said = accepted(&[(2, "x"), (2, "y"), (1, &at)]);
                assert_eq!(said, beside_the_mount, "{at}: {line}{field}");
            }
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A reader in another library does not stand once the line of a mounted child has gone private.
#[test]
fn nothing_stands_once_a_mounted_child_is_private() {
    let dir = std::env::temp_dir().join(format!("antt-mounts-private-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let write = |file: &str, text: &str| {
        let at = dir.join(file);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    };
    write("r/Lib.antt", &names("g.seen.t"));
    write("c/Lib.antt", &names("Type 0"));
    let mut project = project_of(&dir, &[("r", &[1]), ("g", &[2]), ("c", &[])]);
    let (by, library, at) = (1, 2, "g.seen".to_string());
    project.mounts.push(Mount { by, library, at });
    for line in ["pub mod", "pub mod", "mod", "pub mod"] {
        write("g/Lib.antt", &format!("{line} seen\n"));
        let (project, dir) = (project.clone(), dir.join("cache"));
        let checked = antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                session_wanted: false,
                ..CheckOptions::on(stack)
            };
            check_library(&project, 0, opts).expect("listed").accepted()
        });
        assert_eq!(checked, line == "pub mod");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A host's resolver may say otherwise what a name means, and its project may have two libraries of one name.
#[test]
fn a_cache_wants_names_that_are_fixed() {
    use crate::session::{ModuleText, Modules, NoModules, ProjectModules, check_modules};
    struct Own;
    impl Modules for Own {
        fn read(&mut self, name: &str) -> Result<ModuleText, String> {
            NoModules.read(name)
        }
    }
    let dir = std::env::temp_dir().join(format!("antt-mounts-fixed-{}", std::process::id()));
    let mut project = project_of(&dir, &[("m", &[2]), ("p", &[]), ("q", &[])]);
    let apart = ProjectModules::new(project.clone(), 0);
    project.libraries[2].name = "p".into();
    let alike = ProjectModules::new(project, 0);
    antt_terms::with_large_stack(move |stack| {
        let opens = |resolve: &mut dyn Modules, cached: bool| {
            let (dir, threads) = (dir.join("cache"), 0);
            let cache = cached.then_some(Cache { dir, threads });
            let opts = CheckOptions {
                cache,
                ..CheckOptions::on(stack)
            };
            check_modules(&[], resolve, opts).is_ok()
        };
        let all: [Box<dyn Modules>; 3] = [Box::new(Own), Box::new(alike), Box::new(apart)];
        let said = all.map(|mut it| [false, true].map(|cached| opens(&mut *it, cached)));
        assert_eq!(said, [[true, false], [true, false], [true, true]]);
        let _ = std::fs::remove_dir_all(&dir);
    });
}

/// The same beneath another private line, which the reader may pass, however far down the two stand.
#[test]
fn nothing_stands_once_a_mounted_child_far_down_is_private() {
    for depth in [1, 63, 64] {
        let dir = std::env::temp_dir().join(format!("antt-mounts-deep-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let write = |file: String, text: &str| {
            let at = dir.join(file);
            std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
            std::fs::write(at, text).expect("written");
        };
        (0..depth).for_each(|k| write(format!("g/{}Lib.antt", "a/".repeat(k)), "pub mod a\n"));
        let (folder, at) = (
            "a/".repeat(depth),
            format!("g{}.b.seen", ".a".repeat(depth)),
        );
        write(format!("g/{folder}Lib.antt"), "mod b\npub mod r\n");
        write(format!("g/{folder}r.antt"), &names(&format!("{at}.t")));
        write("c/Lib.antt".into(), &names("Type 0"));
        let mut project = project_of(&dir, &[("g", &[1]), ("c", &[])]);
        let (by, library) = (0, 1);
        project.mounts.push(Mount { by, library, at });
        for line in ["pub mod", "pub mod", "mod", "pub mod"] {
            write(format!("g/{folder}b.antt"), &format!("{line} seen\n"));
            let (project, dir) = (project.clone(), dir.join("cache"));
            let checked = antt_terms::with_large_stack(move |stack| {
                let opts = CheckOptions {
                    cache: Some(Cache { dir, threads: 0 }),
                    session_wanted: false,
                    ..CheckOptions::on(stack)
                };
                check_library(&project, 0, opts).expect("listed").accepted()
            });
            assert_eq!(checked, line == "pub mod", "{depth}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// Behind a mount `seen.p.x` is a field of `p` while the library has no child `p`. A reader does not stand when one comes, private or not, and is admitted when it goes.
#[test]
fn a_child_that_comes_beside_a_mounted_value_is_seen() {
    let dir = std::env::temp_dir().join(format!("antt-mounts-value-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let write = |file: &str, text: &str| {
        let at = dir.join(file);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    };
    write(
        "r/Lib.antt",
        "pub t : Type 0\nt = far.seen.p.x\n\npub u : Type 0\nu = (far.seen.p).x\n",
    );
    let mut project = project_of(&dir, &[("r", &[1]), ("c", &[])]);
    let (by, library, at) = (0, 1, "far.seen".to_string());
    project.mounts.push(Mount { by, library, at });
    let value =
        "pub record P : Type 1 where\n  pub x : Type 0\n\npub p : P\np = record { x = Unit {0} }\n";
    for line in ["", "mod p\n", "", "pub mod p\n", "mod p\n", ""] {
        write("c/Lib.antt", &format!("{line}\n{value}"));
        match line.is_empty() {
            true => drop(std::fs::remove_file(dir.join("c/p.antt"))),
            false => write("c/p.antt", "abbrev pub x : Type 1\nx = Type 0\n"),
        }
        let (project, dir) = (project.clone(), dir.join("cache"));
        let checked = antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                session_wanted: false,
                ..CheckOptions::on(stack)
            };
            check_library(&project, 0, opts).expect("listed").accepted()
        });
        assert_eq!(checked, line.is_empty(), "{line}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A library gains, loses or changes a place while other mounts lie on the way to its modules. A check over the cache says what a fresh check says.
#[test]
fn nothing_stands_once_the_places_of_a_library_move() {
    let dir = std::env::temp_dir().join(format!("antt-mounts-places-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let write = |file: &str, text: &str| {
        let at = dir.join(file);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    };
    let data = "pub data N : Type 0 where\n  z : N\n\n";
    let d = "pub d : record { t : Type 0 }\nd = record { t = Unit {0} }\n";
    write(
        "K/Lib.antt",
        &format!("{data}abbrev pub t : Type 0\nt = N\n"),
    );
    write("J/Lib.antt", "abbrev pub t : Type 0\nt = Unit {0}\n");
    write("L/Lib.antt", "pub mod M\n");
    write("L/M.antt", &format!("{data}{d}"));
    let passes = "from L.M use N\npub use L.M as MM\n\npub f : N → Unit {0}\nf x = tt\n";
    write("R/Lib.antt", passes);
    let field = "t : Type 0\nt = R.MM.d.t\n";
    let below = "use y.M as A\nuse y.M.d as K1\nuse x.M.d as J1\n\nw : A.d.t\nw = K1.z\n\nk : Type 0\nk = J1.t\n";
    let goal = "from R use f\n\ng : Unit {0}\ng = f ?\n";
    for (n, (text, mounts)) in [
        (field, ["L@w J@y.M.d", "L@w J@y.M.d L@y"]),
        (field, ["K@L J@y.M.d", "K@L J@y.M.d L@y"]),
        (field, ["L@X.w J@y.M.d", "L@y J@y.M.d"]),
        (below, ["L@y K@y.M.d J@x.M.d", "L@y K@y.M.d J@x.M.d L@x"]),
        (goal, ["K@L J@y.o", "K@L J@y.o L@y"]),
    ]
    .into_iter()
    .enumerate()
    {
        write("X/Lib.antt", text);
        let said = |mounts: &str| {
            let names = ["X", "K", "L", "J", "R"];
            let mount = |(name, at): (&str, &str)| Mount {
                by: 0,
                library: names.iter().position(|it| *it == name).expect("a library"),
                at: at.to_string(),
            };
            let mounts = Vec::from_iter(mounts.split(' ').flat_map(|it| it.split_once('@')));
            let mounts = Vec::from_iter(mounts.into_iter().map(mount));
            let deps = Vec::from_iter(mounts.iter().map(|it| it.library).chain([4]));
            let no: &[usize] = &[];
            let all = [&deps[..], no, no, no, &[2]];
            let mut project = project_of(&dir, &Vec::from_iter(names.into_iter().zip(all)));
            project.mounts = mounts;
            let dir = dir.join(format!("cache-{n}"));
            let [fresh, kept] = antt_terms::with_large_stack(move |stack| {
                [None, Some(Cache { dir, threads: 0 })].map(|cache| {
                    let opts = CheckOptions {
                        cache,
                        session_wanted: false,
                        allow_holes: true,
                        ..CheckOptions::on(stack)
                    };
                    let c = check_library(&project, 0, opts).expect("listed");
                    let goals = (c.module("X").expect("checked").decls.iter()).map(|it| &it.goals);
                    let goals = Vec::from_iter(goals.filter(|it| !it.is_empty()));
                    (c.accepted(), format!("{goals:?}"))
                })
            });
            assert_eq!(kept, fresh, "{n}");
            fresh
        };
        let [before, after, again] = [0, 1, 0].map(|at| said(mounts[at]));
        assert!(before != after && before == again, "{n}: {before:?}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A goal and a refusal that the cache keeps show the path at which the library stands now.
#[test]
fn what_is_kept_shows_the_path_of_a_mount_that_moved() {
    let dir = std::env::temp_dir().join(format!("antt-mounts-moved-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let write = |file: &str, text: &str| {
        let at = dir.join(file);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    };
    write(
        "hid/Lib.antt",
        "pub data N : Type 0 where\n  z : N\n\npub data P : N → Type 0 where\n  p : P z\n",
    );
    write("b/Lib.antt", "mod A\nmod Goal\nmod No\n");
    write("b/Goal.antt", "from b.A use f\n\ng : Unit {0}\ng = f ?\n");
    write(
        "b/No.antt",
        "from b.A use f\n\nno : Unit {0}\nno = f assumption\n",
    );
    let read = project_of(&dir, &[("b", &[1]), ("hid", &[])]);
    for (at, gone) in [("R.x", "R.y"), ("R.y", "R.x"), ("R.x", "R.y")] {
        let a = "pub f : P z → Unit {0}\nf x = tt\n";
        write("b/A.antt", &format!("from {at} use P, z\n\n{a}"));
        let (mut project, dir) = (read.clone(), dir.join("cache"));
        let (by, library) = (0, 1);
        project.mounts.push(Mount {
            by,
            library,
            at: at.to_string(),
        });
        let shown = antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                session_wanted: false,
                allow_holes: true,
                ..CheckOptions::on(stack)
            };
            let c = check_library(&project, 0, opts).expect("listed");
            let first = |module| &c.module(module).expect("checked").decls[0];
            [
                format!("{:?}", first("b.Goal").goals),
                first("b.No").errors[0].words().into_owned(),
            ]
        });
        for it in shown {
            assert!(it.contains(at) && !it.contains(gone), "{at}: {it}");
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A cached goal shows `(dd).x` exactly while a dependency or mount that no `use` line names lets a path begin with `dd`. Where nothing changes, the module is not visited.
#[test]
fn what_is_kept_brackets_a_variable_that_is_named_like_a_dependency() {
    let dir = std::env::temp_dir().join(format!("antt-mounts-begun-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let text = "record Pt : Type 1 where\n  x : Type 0\n\ndata B (p : Pt) : Type 0 where\n\nf : {dd : Pt} → B dd → dd.x\nf v = ?\n";
    for (file, text) in [
        ("b/Lib.antt", "mod Goal\n"),
        ("b/Goal.antt", text),
        ("dd/Lib.antt", ""),
        ("e/Lib.antt", ""),
    ] {
        let at = dir.join(file);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    }
    let (none, dd, e): (&[usize], &[usize], &[usize]) = (&[], &[1], &[2]);
    for (deps, mount, want) in [
        (none, None, "dd.x"),
        (dd, None, "(dd).x"),
        (none, None, "dd.x"),
        (e, Some((2, "dd.Net")), "(dd).x"),
        (e, Some((2, "other")), "dd.x"),
        (dd, Some((1, "other")), "dd.x"),
        (dd, None, "(dd).x"),
    ] {
        let mut project = project_of(&dir, &[("b", deps), ("dd", &[]), ("e", &[])]);
        (project.mounts).extend(mount.map(|(library, at): (usize, &str)| Mount {
            by: 0,
            library,
            at: at.to_string(),
        }));
        let [(shown, _), _, again] = [(); 3].map(|()| {
            let (project, dir) = (project.clone(), dir.join("cache"));
            antt_terms::with_large_stack(move |stack| {
                let opts = CheckOptions {
                    cache: Some(Cache { dir, threads: 0 }),
                    session_wanted: false,
                    allow_holes: true,
                    ..CheckOptions::on(stack)
                };
                let c = check_library(&project, 0, opts).expect("listed");
                let m = c.module("b.Goal").expect("checked");
                let goal = m.decls.last().expect("f").goals[0].goal.clone();
                let file = &m.checked_file;
                let stood = matches!(file, CheckedFile::Held(Validity::StandsAsJudged));
                (goal.expect("a type").glued, stood)
            })
        });
        assert_eq!(shown, want, "{deps:?} {mount:?}");
        assert_eq!(again, (shown, true), "{deps:?} {mount:?}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A cached goal follows the levels that a module passes on to an item which is out of reach, and the mount of that module.
#[test]
fn what_is_kept_follows_a_line_that_passes_levels_on() {
    let dir = std::env::temp_dir().join(format!("antt-mounts-applies-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let write = |file: &str, text: &str| {
        let at = dir.join(file);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    };
    write("b/Lib.antt", "mod Goal\n");
    write("b/Goal.antt", "from over use t\n\nf : Type 0\nf = t ?\n");
    write(
        "home/Lib.antt",
        "mod home {l} where\n\npub data S : Type l where\n",
    );
    let over = "use face\nfrom home {2} use S\n\npub t : S → Type 0\nt _ = Unit {0}\n";
    write("over/Lib.antt", over);
    for (line, at, want) in [
        (
            "mod face {k} where\npub from home {k + 1} use S",
            "face",
            "S (face {1})",
        ),
        (
            "mod face {k} where\npub from home {k + 2} use S",
            "face",
            "S (face {0})",
        ),
        (
            "mod face {k} where\npub from home {k + 3} use S",
            "face",
            "‹out of reach home.S› {2}",
        ),
        ("pub from home {2} use S", "face", "face.S"),
        ("pub from home {2} use S", "fa", "fa.S"),
    ] {
        write("face/Lib.antt", line);
        let libraries: [(_, &[usize]); 4] = [
            ("b", &[1, 2]),
            ("over", &[2, 3]),
            ("face", &[3]),
            ("home", &[]),
        ];
        let mut project = project_of(&dir, &libraries);
        let (by, library, at) = (0, 2, at.to_string());
        project.mounts.push(Mount { by, library, at });
        for _ in 0..2 {
            let (project, dir) = (project.clone(), dir.join("cache"));
            let shown = antt_terms::with_large_stack(move |stack| {
                let opts = CheckOptions {
                    cache: Some(Cache { dir, threads: 0 }),
                    session_wanted: false,
                    allow_holes: true,
                    ..CheckOptions::on(stack)
                };
                let c = check_library(&project, 0, opts).expect("listed");
                let goal = &c.module("b.Goal").expect("checked").decls[0].goals[0];
                let lines = goal.uses.iter().map(|it| format!(" {}", it.path));
                goal.goal.clone().expect("a type").glued + &String::from_iter(lines)
            });
            assert_eq!(shown, want, "{line}");
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A variable before a dot is no path, so a checked file does not say what it would mean among the mounts.
#[test]
fn a_projection_from_a_variable_is_not_read_among_the_mounts() {
    let dir = std::env::temp_dir().join(format!("antt-mounts-variable-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let text = "pub record R : Type 1 where\n  pub f : Type 0\n\nabbrev pub t : R → Type 0\nt variable = variable.f\n";
    for (file, text) in [("g/Lib.antt", text), ("c/Lib.antt", "")] {
        let at = dir.join(file);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    }
    let mut project = project_of(&dir, &[("g", &[1]), ("c", &[])]);
    let (by, library, at) = (0, 1, "seen".to_string());
    project.mounts.push(Mount { by, library, at });
    let cache = Cache {
        dir: dir.join("cache"),
        threads: 0,
    };
    let file = cache.path_of("g");
    antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions {
            cache: Some(cache),
            ..CheckOptions::on(stack)
        };
        assert!(check_library(&project, 0, opts).expect("listed").accepted());
    });
    let file = std::fs::read(file).expect("its checked file");
    let file = String::from_utf8_lossy(&file);
    assert!(!file.contains("--@ asked "), "{file}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A variable, a label and a constructor that are spelled like a mounted library keep their names in a print.
#[test]
fn a_variable_spelled_like_a_mounted_library_keeps_its_name() {
    let dir = std::env::temp_dir().join(format!("antt-mounts-named-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let text = "data A : Type 0 where\n  a : A\n\n\
                t : (c seen : A) → record { c : A; e : Id A c seen } → Id A c seen\nt c seen r = ?\n\n\
                data B : Type 0 where\n  c : B\n\ndata D : Type 0 where\n  c : D\n\nu : Id B c c → A\nu p = ?\n";
    for (file, text) in [("g/Lib.antt", text), ("c/Lib.antt", "")] {
        let at = dir.join(file);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    }
    let mut project = project_of(&dir, &[("g", &[1]), ("c", &[])]);
    let (by, library, at) = (0, 1, "seen".to_string());
    project.mounts.push(Mount { by, library, at });
    let shown = antt_terms::with_large_stack(move |stack| {
        let c = check_library(&project, 0, CheckOptions::on(stack)).expect("listed");
        let decls = &c.module("g").expect("checked").decls;
        let goals = decls.iter().flat_map(|d| &d.goals);
        goals.map(crate::report::goal_text).collect::<String>()
    });
    for text in [
        "{c : A; e : Id A c seen}",
        "p : Id B c c",
        "seen : A\n",
        "⊢ Id A c seen",
    ] {
        assert!(shown.contains(text), "{shown}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// The unfolding help names a mounted library by a path that the reader can write, if there is one. So does a hover's label, if the reader's own project mounts the library.
#[test]
fn a_hover_and_the_unfolding_help_go_by_the_mounts() {
    let dir = std::env::temp_dir().join(format!("antt-mounts-hover-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let hid = "pub data N : Type 0 where\n  z : N\n\npub a : N\na = z\n";
    let passes_on = "pub from seen use N, z, a as b\n";
    for (file, text) in [
        ("hid/Lib.antt", hid),
        ("g/Lib.antt", &format!("{passes_on}pub mod seen\n")),
        ("q/Lib.antt", &format!("{passes_on}mod seen\n")),
    ] {
        let at = dir.join(file);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    }
    let libraries: [(&str, &[usize]); 6] = [
        ("hid", &[]),
        ("g", &[0]),
        ("n", &[0]),
        ("k", &[1]),
        ("q", &[0]),
        ("p", &[4]),
    ];
    let mut project = project_of(&dir, &libraries);
    project.mounts = Vec::from(
        [(1, "g.seen"), (2, "R.x"), (4, "q.seen")].map(|(by, at)| Mount {
            by,
            library: 0,
            at: at.to_string(),
        }),
    );
    let cache = dir.join("cache");
    antt_terms::with_large_stack(move |stack| {
        // (the second time, the modules below come from their checked files)
        for (own, at, label) in [(2, "R.x", "R.x"), (2, "R.x", "R.x"), (3, "g.seen", "hid")] {
            let opts = CheckOptions {
                cache: Some(Cache {
                    dir: cache.clone(),
                    threads: 0,
                }),
                record_info: true,
                ..CheckOptions::on(stack)
            };
            let src = format!("u : Id {at}.N {at}.a {at}.z\nu = refl\n");
            let module = format!("{}.B", project.libraries[own].name);
            let mut resolve = crate::session::ProjectModules::new(project.clone(), own);
            let c = crate::session::check_with(&src, &module, &mut resolve, opts);
            let hover = format!("({label}) a : N");
            assert!(c.signatures.sorted().any(|it| *it.1 == hover), "{hover}");
            let notes = format!("{:?}", c.decls[0].notes);
            assert!(notes.contains(&format!("`{at}.a`")), "{notes}");
            assert!(!notes.contains("hid"), "{notes}");
        }
        // (behind a variable that hides the library; and passed on under another name, which does not say where it is declared)
        for (src, said) in [
            (
                "u : (g : N) → Id N package.g.seen.a z\nu g = refl\n",
                "(`package.g.seen.a`)",
            ),
            ("u : Id N b z\nu = refl\n", "(`hid.a`)"),
        ] {
            let (to, own, module) = match src.contains("seen") {
                true => ("g", 3, "k.B"),
                false => ("q", 5, "p.B"),
            };
            let src = format!("from {to} use N, z, b\n\n{src}");
            let mut resolve = crate::session::ProjectModules::new(project.clone(), own);
            let c = crate::session::check_with(&src, module, &mut resolve, CheckOptions::on(stack));
            let notes = format!("{:?}", c.decls[0].notes);
            assert!(notes.contains(said), "{said}: {notes}");
        }
    });
    let _ = std::fs::remove_dir_all(&dir);
}

/// Of a library that is two children of one tree, messages and the unfolding help name the one that the reader can write.
#[test]
fn a_library_that_is_two_children_is_named_by_the_one_that_can_be_written() {
    let dir = std::env::temp_dir().join(format!("antt-mounts-twice-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let u = "mod P\n\npub data N : Type 0 where\n  z : N\n\nunfoldable pub a : N\na = z\n\nb : N\nb = z\n";
    std::fs::create_dir_all(dir.join("u")).expect("made");
    std::fs::create_dir_all(dir.join("r")).expect("made");
    let write = |file: &str, text: &str| std::fs::write(dir.join(file), text).expect("written");
    write("u/Lib.antt", u);
    write("u/P.antt", "");
    write("r/Lib.antt", "pub mod A\npub mod B\nmod C\n");
    let mut project = project_of(&dir, &[("r", &[1]), ("u", &[])]);
    let at = |at: &str| Mount {
        by: 0,
        library: 1,
        at: at.to_string(),
    };
    project.mounts = vec![at("r.A.v"), at("r.B.v")];
    for (a, b, open, shut) in [
        ("mod v\n", "pub mod v\n", "r.B.v", "r.A.v"),
        ("pub mod v\n", "", "r.A.v", "r.B.v"),
        ("", "pub mod v\n", "r.B.v", "r.A.v"),
    ] {
        write("r/A.antt", a);
        write("r/B.antt", b);
        for src in [
            format!("use {open}.P\n"),
            format!("from {open}.Nope use x\n"),
            format!("x : {open}.N\nx = {open}.b\n"),
            format!("x : Id {open}.N {open}.a {open}.z\nx = refl\n"),
        ] {
            let project = project.clone();
            let said = antt_terms::with_large_stack(move |stack| {
                let mut resolve = crate::session::ProjectModules::new(project, 0);
                let opts = CheckOptions::on(stack);
                let c = crate::session::check_with(&src, "r.C", &mut resolve, opts);
                let errors = c.decls.iter().flat_map(|d| &d.errors).chain(&c.stopped);
                let errors: Vec<String> = errors.map(|e| e.words().into_owned()).collect();
                let notes: Vec<_> = c.decls.iter().map(|d| &d.notes).collect();
                format!("{errors:?} {notes:?}")
            });
            assert!(said.contains(open) && !said.contains(shut), "{said}");
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// The unfolding help writes a definition by the path of a mounted library's module that passes it on from a third library. A pattern's refusal names that module by its path too. A library that
/// is also mounted at its own name keeps that name. Trying a path uses no name of the header.
#[test]
fn the_help_writes_a_line_through_a_mounted_module_that_passes_the_definition_on() {
    let dir = std::env::temp_dir().join(format!("antt-mounts-facade-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let specs = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nunfoldable pub a : N\na = z\n\nunfoldable pub b : N\nb = a\n";
    for (file, text) in [
        ("s/Lib.antt", specs),
        (
            "f/Lib.antt",
            "pub from package.s use N, z, s\nunfoldable pub from package.s use a, b\n",
        ),
        ("p/Lib.antt", "mod A\n"),
    ] {
        let at = dir.join(file);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    }
    let mut project = project_of(&dir, &[("p", &[1]), ("f", &[2]), ("s", &[])]);
    let at = |at: &str| Mount {
        by: 0,
        library: 1,
        at: at.to_string(),
    };
    let mut also_by_name = project.clone();
    (project.mounts, also_by_name.mounts) = (vec![at("R.low")], vec![at("f"), at("R")]);
    let by_name = antt_terms::with_large_stack(move |stack| {
        let src = "from f use N, z, b\n\nR : N\nR = z\n\nx : Id N b z\nunfolding b\nx = refl\n";
        let mut resolve = crate::session::ProjectModules::new(also_by_name, 0);
        let c = crate::session::check_with(src, "p.A", &mut resolve, CheckOptions::on(stack));
        c.decls[1].errors[0].words().into_owned()
    });
    assert!(by_name.contains("`unfolding b f.a`"), "{by_name}");
    let said = antt_terms::with_large_stack(move |stack| {
        let src = "from R.low use N, z, b\n\nx : Id N b z\nunfolding b\nx = refl\n\ny : N → N\ny (s n) = n\n";
        let mut resolve = crate::session::ProjectModules::new(project, 0);
        let c = crate::session::check_with(src, "p.A", &mut resolve, CheckOptions::on(stack));
        let idle = "from package.R.low use N, b, z as R\n\nx : N\nx = b\n";
        let idle = crate::session::check_with(idle, "p.A", &mut resolve, CheckOptions::on(stack));
        assert_eq!(idle.unused.len(), 1, "{:?}", idle.stopped);
        [0, 1].map(|k| c.decls[k].errors[0].words().into_owned())
    });
    let [line, pattern] = said;
    assert!(
        line.contains("write the line `unfolding b R.low.a`"),
        "{line}"
    );
    assert!(pattern.contains("(module `R.low`, which"), "{pattern}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A warning that the cache keeps names the child that the reader can write now, as a run with no cache does.
#[test]
fn a_kept_warning_names_the_child_that_can_be_written_now() {
    let dir = std::env::temp_dir().join(format!("antt-mounts-warned-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let write = |file: &str, text: &str| {
        let at = dir.join(file);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    };
    write("u/Lib.antt", "pub mod K\npub mod R\n");
    write(
        "u/K.antt",
        "pub record R : Type 2 where\n  pub f : Type 1\n",
    );
    write("u/R.antt", "pub f : Type 1\nf = Type 0\n");
    write("r/Lib.antt", "pub mod A\npub mod B\nmod D\n");
    write("r/B.antt", "pub mod v\n");
    write(
        "r/D.antt",
        "from r.B.v.K use R\nuse r.B.v.R\n\nx : Type 1\nx = Type 0\n",
    );
    let mut project = project_of(&dir, &[("r", &[1]), ("u", &[])]);
    let at = |at: &str| Mount {
        by: 0,
        library: 1,
        at: at.to_string(),
    };
    project.mounts = vec![at("r.A.v"), at("r.B.v")];
    for line in ["pub mod v\n", "mod v\n", "pub mod v\n"] {
        write("r/A.antt", line);
        let said = [true, false].map(|cached| {
            let (project, dir) = (project.clone(), dir.join("cache"));
            antt_terms::with_large_stack(move |stack| {
                let opts = CheckOptions {
                    cache: cached.then_some(Cache { dir, threads: 0 }),
                    session_wanted: false,
                    ..CheckOptions::on(stack)
                };
                let c = check_library(&project, 0, opts).expect("listed");
                format!("{:?}", c.module("r.D").expect("checked").header_warnings)
            })
        });
        assert_eq!(said[0], said[1], "kept, and with no cache, under {line:?}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// The warning at a variable that may have been meant for a `pattern abbrev` of another module names that module by its mount.
#[test]
fn a_warning_at_a_variable_names_a_module_by_its_mount() {
    let dir = std::env::temp_dir().join(format!("antt-mounts-pattern-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for (library, text) in [
        (
            "u",
            "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npattern abbrev pub one : N\none = s z\n\npattern abbrev pub two : N\ntwo = s one\n",
        ),
        (
            "r",
            "from far.b use N, one\n\nf : N → N\nf one = one\nf two = one\n",
        ),
    ] {
        std::fs::create_dir_all(dir.join(library)).expect("made");
        std::fs::write(dir.join(library).join("Lib.antt"), text).expect("written");
    }
    let mut project = project_of(&dir, &[("r", &[1]), ("u", &[])]);
    let (by, library, at) = (0, 1, "far.b".to_string());
    project.mounts.push(Mount { by, library, at });
    let said = antt_terms::with_large_stack(move |stack| {
        let c = check_library(&project, 0, CheckOptions::on(stack)).expect("listed");
        format!("{:?}", c.module("r").expect("checked").decls)
    });
    assert!(said.contains("of `far.b`"), "{said}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A line may bring the library that a child is under the child's name, and no other: also over a kept directory.
#[test]
fn nothing_stands_once_a_child_is_another_library_than_a_line_brings() {
    let dir = std::env::temp_dir().join(format!("antt-mounts-other-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for (file, text) in [
        ("g/Lib.antt", "use dd as Kid\npub mod Kid\n"),
        ("c/Lib.antt", ""),
        ("d/Lib.antt", ""),
    ] {
        let at = dir.join(file);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    }
    let read = project_of(&dir, &[("g", &[1, 2]), ("c", &[]), ("d", &[])]);
    for child in [2, 1, 2] {
        let (mut project, dir) = (read.clone(), dir.join("cache"));
        project.mounts = Vec::from([(2, "dd"), (child, "g.Kid")].map(|(library, at)| Mount {
            by: 0,
            library,
            at: at.to_string(),
        }));
        let checked = antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                session_wanted: false,
                ..CheckOptions::on(stack)
            };
            check_library(&project, 0, opts).expect("listed").accepted()
        });
        assert_eq!(checked, child == 2);
    }
    let mut project = read;
    project.mounts = Vec::from([(0, "g.Kid"), (9, "x")].map(|(by, at)| Mount {
        by,
        library: 1,
        at: at.to_string(),
    }));
    assert!((project.ill_mounted()).is_some_and(|why| why.contains("names no library")));
    project.mounts.pop();
    let mounts = crate::project::Indexed::new(project).mounts_of(0);
    let readings: Vec<String> = mounts.readings("g.Kid.t").collect();
    assert_eq!(readings, ["g.Kid.t", "c.t"]);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_text_names_a_library_by_its_mount() {
    let dir = std::env::temp_dir().join(format!("antt-mounts-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let write = |file: &str, text: &str| {
        let at = dir.join(file);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    };
    for (file, text, _) in laid() {
        write(&format!("{file}.antt"), &text);
    }
    // (a module with two files)
    for file in ["g/Both", "g/Both/Lib"] {
        write(&format!("{file}.antt"), "");
    }
    let mut project = project_of(&dir, &LIBRARIES);
    project.mounts = Vec::from(MOUNTS.map(|(by, library, at)| Mount {
        by: project.library(by).expect("listed"),
        library: project.library(library).expect("listed"),
        at: at.to_string(),
    }));
    let cache = dir.join("cache");
    antt_terms::with_large_stack(move |stack| {
        for cached in [false, true, true] {
            let opts = || CheckOptions {
                cache: cached.then(|| Cache {
                    dir: cache.clone(),
                    threads: 0,
                }),
                session_wanted: false,
                ..CheckOptions::on(stack)
            };
            let all = check_project(&project, &project.check_order(), opts());
            let all = all.expect("opens");
            assert_eq!(held_to_what_is_wanted(&all.session), laid().len());
            for library in 0..project.libraries.len() {
                let alone = check_library(&project, library, opts()).expect("listed");
                assert!(held_to_what_is_wanted(&alone) > 0);
            }
        }
        let src = "from R.a_b.c_d.Near use N, z\n\nv : N\nv = z\n";
        let own = project.library("n").expect("listed");
        let mut resolve = crate::session::ProjectModules::new(project, own);
        let checked = crate::session::check_with(src, "n.B", &mut resolve, CheckOptions::on(stack));
        let shared = (checked.normal_form_shared("v", src, stack).ok()).expect("it has one");
        assert!(
            shared.text.starts_with("from R.a_b.c_d.Near use "),
            "{}",
            shared.text
        );
    });
    let _ = std::fs::remove_dir_all(&dir);
}

/// A path goes by the longest mount with which its names begin, whatever sorts between the mounts.
#[test]
fn a_path_goes_by_whole_names_of_the_longest_mount() {
    let top = [("R.a.b", "x"), ("R.a-b", "y"), ("R.a", "z"), ("S.c", "x")];
    let mounts = antt_text::show::Mounts {
        top: (top.iter().map(|(at, it)| (at.to_string(), it.to_string()))).collect(),
        ..Default::default()
    };
    for (path, whole) in [
        ("R.a.b.f", Some(("x.f", 3))),
        ("R.«a».b.f", Some(("x.f", 3))),
        ("R.a.bc", Some(("z.bc", 2))),
        ("R.a-b", Some(("y", 2))),
        ("R.a-", None),
        ("R", None),
    ] {
        let found = mounts.whole(path);
        assert_eq!(found.as_ref().map(|it| (&*it.0, it.1)), whole, "{path}");
    }
    let below = ["R", "R.a", "R.a-b", "R.a.b", "S", "T"].map(|it| mounts.lie_below(it));
    assert_eq!(below, [true, true, false, false, true, false]);
    assert_eq!(
        ["x", "y", "w"].map(|it| mounts.hide(it)),
        [true, true, false]
    );
    assert_eq!(mounts.written("x.f"), "S.c.f");
}
