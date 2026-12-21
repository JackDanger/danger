// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An item that no module which the file reaches passes on is written through a module of another library that does.

use super::modules::{Tree, opts};
use super::supposed_lines::{glued_with_lines, normal_with_lines};
use crate::artifact::Validity;
use crate::passes::{Row, Table, table};
use crate::plugin::{
    Bracket, BuiltModule, BuiltUse, Filling, Plugin, PluginModule, Plugins, Refusal, Scope,
    WithPlugins,
};
use crate::project::{Library, Project, Source};
use crate::session::entry::LeafForm;
use crate::session::{
    Cache, CheckOptions, CheckedFile, Child, ProjectModules, check_modules, passed_on_below,
};

const MARK: &str = "‹out of reach home.Up.A.P› x";

/// `user` mounts `face`, which mounts `mid` and `home`. `user.Main` imports `face.S` alone, which does not pass `P` on.
fn tree(tag: &str, more: &[(&str, &str)]) -> Tree {
    let mut files = vec![
        ("home/antt-project.json", r#"{"name": "home", "src": "."}"#),
        (
            "mid/antt-project.json",
            r#"{"name": "mid", "src": ".", "mounts": {"home": "../home"}}"#,
        ),
        (
            "face/antt-project.json",
            r#"{"name": "face", "src": ".", "mounts": {"home": "../home", "mid": "../mid"}}"#,
        ),
        (
            "antt-project.json",
            r#"{"name": "user", "src": "user", "mounts": {"face": "face"}}"#,
        ),
        (
            "home/Up/A.antt",
            "pub data T : Type 0 where\n  t0 : T\n\nunfoldable pub P : T → Type 0\nP x = T\n",
        ),
        ("home/B.antt", "pub data U : Type 0 where\n  t0 P : U\n"),
        ("mid/M.antt", "pub from home.Up.A use P\n"),
        (
            "face/S.antt",
            "pub from home.Up.A use T\nuse home.Up.A\n\nabbrev pub Q : T → Type 0\nQ x = A.P x\n\nabbrev pub z : T\nz = A.t0\n",
        ),
        ("user/Main.antt", ""),
    ];
    files.extend_from_slice(more);
    Tree::new(tag, &files)
}

/// A library that a plug-in makes, with one module, `F`, which has one line.
struct Host(&'static str, &'static str, LeafForm);

/// `user` depends on `up`, and each of these on the one before it, the first on `home`.
const HOSTS: [Host; 3] = [
    Host("low", "home.Up.A.P", LeafForm::Item),
    Host("next", "low.F.P", LeafForm::Item),
    Host("up", "next.F", LeafForm::Module),
];

impl Plugin for Host {
    fn root(&self) -> &str {
        self.0
    }
    fn describe(&self) -> String {
        "this test".into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        Some(Child::among([&*format!("{}.F", self.0)], name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let line = BuiltUse::new(self.1, None, true, false, crate::span::Handle(0));
        let built = BuiltModule {
            uses: vec![line.of_form(self.2)],
            ..BuiltModule::default()
        };
        match name.ends_with(".F") {
            true => Ok(PluginModule::new(Some(built), Vec::new(), "")),
            false => Err("no such module".into()),
        }
    }
    fn build<'t>(
        &self,
        at: &Bracket<'_>,
        _: &mut Scope<'_, '_, 't>,
    ) -> Result<crate::build::Node, Refusal> {
        Err(Refusal::new(at.whole, "no syntax"))
    }
    fn format(
        &self,
        at: &Bracket<'_>,
        _: &mut crate::fmt::FmtScope<'_>,
    ) -> Result<String, Refusal> {
        Err(Refusal::new(at.whole, "no syntax"))
    }
    fn fill<'t>(
        &self,
        _: &str,
        _: Filling<'_, 't>,
        _: crate::names::NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        Ok(())
    }
}

/// What a check says of `u : (x : T) → ty` with the body `body`: the goal's last form with its lines, and the refusals. `tables`: the hosts whose tables the check is given.
fn said(tree: &Tree, text: (&str, &str), cache: bool, tables: &[&'static str]) -> String {
    said_and_stood(tree, text, cache, tables).0
}

/// `whole` as [`said`] has it: `P` by its last name, with the line that names the path.
fn short(whole: &str) -> String {
    match whole.strip_suffix(".P x") {
        Some(module) => format!("P x | from {module} use P"),
        None => whole.to_string(),
    }
}

/// And whether the module stood as judged. `ty` may begin with lines for the header.
fn said_and_stood(
    tree: &Tree,
    (ty, body): (&str, &str),
    cache: bool,
    tables: &[&'static str],
) -> (String, bool) {
    let line = ty
        .rsplit_once('\n')
        .filter(|it| it.0.starts_with("use ") || it.0.starts_with("from "));
    let (line, ty) = line.unwrap_or(("", ty));
    let main = format!("from face.S use T, Q, z\n{line}\n\npub u : (x : T) → {ty}\nu x = {body}\n");
    let at = tree.path("user/Main.antt");
    if std::fs::read_to_string(&at).unwrap() != main {
        std::fs::write(at, main).unwrap();
    }
    let (file, dir) = (tree.path("antt-project.json"), tree.path("cache"));
    let tables = tables.to_vec();
    antt_terms::with_large_stack(move |stack| {
        let mut project = Project::read(&file).expect("project file");
        let [user, mut below] = ["user", "home"].map(|it| project.library(it).expect("a library"));
        for host in HOSTS {
            project.libraries.push(Library {
                name: host.0.to_string(),
                source: Source::Plugin,
                deps: vec![std::mem::replace(&mut below, project.libraries.len())],
            });
        }
        project.libraries[user].deps.push(below);
        let plugins = HOSTS.map(|host| std::sync::Arc::new(host) as std::sync::Arc<dyn Plugin>);
        let plugins = Plugins::new(plugins.into()).expect("three roots");
        let files = Box::new(ProjectModules::new(project, user));
        let mut resolve = WithPlugins::new(files, plugins).expect("a resolver");
        let passes = (tables.iter())
            .map(|root| passed_on_below(root, &[root.to_string()], &mut resolve, &opts(stack)))
            .map(|rows| Table::Bytes(table(rows).into()))
            .collect();
        let opts = CheckOptions {
            passes,
            cache: cache.then_some(Cache { dir, threads: 0 }),
            allow_holes: true,
            // (so that a module may stand as judged)
            session_wanted: false,
            ..opts(stack)
        };
        let c = check_modules(&["Main".to_string()], &mut resolve, opts).expect("it opens");
        let main = c.module("user.Main").expect("the module");
        let (u, file) = (&main.decls[0], &main.checked_file);
        let goals =
            (u.goals.iter()).map(|g| normal_with_lines(g).unwrap_or_else(|| glued_with_lines(g)));
        let refusals = u.errors.iter().map(|e| e.words().into_owned());
        let line = (u.unfolding_help.iter()).filter_map(|help| help.line.clone());
        let refusals = refusals.chain(line.map(|line| format!(" LINE {line}")));
        let stood = matches!(file, CheckedFile::Held(Validity::StandsAsJudged));
        (goals.chain(refusals).collect(), stood)
    })
}

#[test]
fn an_item_is_written_through_a_module_that_the_file_does_not_reach() {
    const P: &str = "pub from home.Up.A use P\n";
    let below = |c| [("face/C.antt", c), ("face/C/In.antt", P)];
    let rows: &[(&[(&str, &str)], &str)] = &[
        (&[], MARK),
        (&[("face/C.antt", P)], "face.C.P x"),
        (&[("face/Far/C.antt", P), ("face/D.antt", P)], "face.D.P x"),
        (
            &[("face/C.antt", "pub from home.Up.A use P as R\n")],
            "face.C.R x",
        ),
        // its module, a module above that, and a module of a third library that passes it on
        (&[("face/C.antt", "pub use home.Up.A\n")], "face.C.A.P x"),
        (&[("face/C.antt", "pub use home.Up\n")], "face.C.Up.A.P x"),
        (&[("face/C.antt", "pub use mid.M\n")], "face.C.M.P x"),
        (&[("face/C.antt", "pub from mid.M use P\n")], "face.C.P x"),
        (&below("mod In\npub from In use *\n"), "face.C.P x"),
        (&below("mod In\npub from In use P\n"), "face.C.P x"),
        // a row that is not `pub`, a private module, and a name that means something else there
        (&[("face/C.antt", "from home.Up.A use P\n")], MARK),
        (&below("mod In\n"), MARK),
        (&below("mod In\nfrom In use *\n"), MARK),
        (
            &below("mod In\npub from In use *\n\npub P : Type 1\nP = Type 0\n"),
            MARK,
        ),
        (&[("face/C.antt", "pub from home.B use P\n")], MARK),
        (
            &[(
                "face/C.antt",
                "pub use home.Up.A\n\npub data A : Type 0 where\n  P : A\n",
            )],
            MARK,
        ),
        // lines that go round in a circle
        (
            &[
                (
                    "face/C.antt",
                    "pub from face.D use P\npub from face.D use *\n",
                ),
                (
                    "face/D.antt",
                    "pub from face.C use P\npub from face.C use *\n",
                ),
            ],
            MARK,
        ),
        // a line beside one that brings syntax from a module that no plug-in provides
        (
            &[(
                "face/C.antt",
                "from home.Prim use syntax ⟦◌⟧\npub from home.Prim use P\n",
            )],
            MARK,
        ),
        // such a module cannot be imported, nor can one that passes the item on from it
        (
            &[
                (
                    "face/C.antt",
                    "from Nobody.Syn use syntax ⟦◌⟧\npub from home.Up.A use P\n",
                ),
                ("face/D.antt", "pub from face.C use P\n"),
            ],
            MARK,
        ),
        // (a module of the file's own library may import the file)
        (
            &[
                ("face/C.antt", P),
                ("user/X.antt", "pub from face.C use P\nuse user.Main\n"),
            ],
            "face.C.P x",
        ),
    ];
    for (k, (more, shown)) in rows.iter().enumerate() {
        let tree = tree(&format!("afar-{k}"), more);
        let short = short(shown);
        assert_eq!(said(&tree, ("Q x", "?"), false, &[]), short, "{more:?}");
        if *shown != MARK {
            assert_eq!(said(&tree, (shown, "?"), false, &[]), short, "{more:?}");
        }
    }
    // (the run has a plug-in for `low`)
    let line = "from low.F use syntax ⟦◌⟧\npub from home.Up.A use P\n";
    let hosted = tree("afar-hosted", &[("face/C.antt", line)]);
    assert_eq!(said(&hosted, ("Q x", "?"), false, &[]), short("face.C.P x"));
}

/// A name that a line takes from a built-in module is left there, whichever library's lines lead to it.
#[test]
fn a_name_from_a_built_in_module_is_left_there() {
    for (line, module, item) in [
        ("pub from Prim use rw as x\n", "Prim", "rw"),
        ("pub from Prim.Axiom use lem as x\n", "Prim.Axiom", "lem"),
        (
            "pub from Prim.Native.Nat use ℕ as x\n",
            "Prim.Native.Nat",
            "ℕ",
        ),
        (
            "use Prim.Native.Nat\npub from Nat use ℕ as x\n",
            "Prim.Native.Nat",
            "ℕ",
        ),
    ] {
        let more = [
            ("face/C.antt", "pub from home.Up.A use P\n"),
            ("mid/N.antt", line),
            ("face/N.antt", "pub from mid.N use x\n"),
        ];
        let tree = tree("afar-built-in", &more);
        assert_eq!(said(&tree, ("Q x", "?"), false, &[]), short("face.C.P x"));
        let file = tree.path("antt-project.json");
        let rows = antt_terms::with_large_stack(move |stack| {
            let project = Project::read(&file).expect("project file");
            let face = project.library("face").expect("a library");
            let (through, mut files) = (["face", "mid"], ProjectModules::new(project, face));
            passed_on_below("face", &through.map(String::from), &mut files, &opts(stack))
        });
        let row = rows.iter().find(|row| row.holder == "face.N");
        let row = row.map(|row| (&*row.module, row.item.as_deref(), &*row.spelling));
        assert_eq!(row, Some((module, Some(item), "x")));
    }
}

/// Each module of a chain takes all below it by globs. Each is read once.
#[test]
fn a_chain_of_globs_is_read_once() {
    let path = |k: usize, by: &str| format!("face{by}C{}", format!("{by}D").repeat(k));
    let text = |k: usize| match k {
        40 => "pub from home.Up.A use P\n".to_string(),
        _ => (k + 1..=40).fold("mod D\n".to_string(), |text, below| {
            text + &format!("pub from {} use *\n", path(below, "."))
        }),
    };
    let files: Vec<_> = (0..=40)
        .map(|k| (path(k, "/") + ".antt", text(k)))
        .collect();
    let files: Vec<_> = files.iter().map(|(at, text)| (&**at, &**text)).collect();
    let tree = tree("afar-globs", &files);
    assert_eq!(said(&tree, ("Q x", "?"), false, &[]), short("face.C.P x"));
}

/// A constructor that shares its name where it is passed on is written behind its type.
#[test]
fn a_shared_name_is_no_way() {
    for (c, whole, shown) in [
        (
            "pub from home.Up.A use t0\n",
            "face.C.t0",
            "t0 | from face.C use t0",
        ),
        (
            "pub from home.Up.A use t0\npub from home.B use t0\n",
            "T.t0",
            "T.t0",
        ),
        (
            "pub from home.Up.A use t0\n\npub data V : Type 0 where\n  t0 : V\n",
            "T.t0",
            "T.t0",
        ),
    ] {
        let tree = tree("afar-shared", &[("face/C.antt", c)]);
        let goal = said(&tree, ("Path T x z", "?"), false, &[]);
        assert_eq!(goal, format!("Path T x {shown}"));
        let pasted = format!("Path T x {whole}");
        assert_eq!(said(&tree, (&pasted, "?"), false, &[]), goal);
    }
}

/// The way leads through the tables of three libraries, each made from its own lines alone. With one of them absent the mark stays.
#[test]
fn the_tables_of_a_hosts_libraries_are_read() {
    let tree = tree("afar-host", &[]);
    let with = |ty, tables| said(&tree, (ty, "?"), false, tables);
    assert_eq!(with("Q x", &["up", "low", "next"]), short("up.F.F.P x"));
    assert_eq!(with("up.F.F.P x", &[]), short("up.F.F.P x"));
    for tables in [&[][..], &["up", "next"], &["up", "low"], &["low", "next"]] {
        assert_eq!(with("Q x", tables), MARK);
    }
}

/// The tables come and go while the texts stay. Over the cache a goal and a refusal read as from scratch.
#[test]
fn the_cache_goes_by_the_tables() {
    for body in ["?", "x"] {
        let tree = tree("afar-host-cache", &[]);
        for tables in [&[][..], &["up", "low", "next"], &["up"]] {
            let fresh = said(&tree, ("Q x", body), false, tables);
            for _ in 0..3 {
                assert_eq!(said(&tree, ("Q x", body), true, tables), fresh);
            }
        }
    }
}

/// Each row is found among others, in bytes and in a stretch of a file, and a table of another form has none.
#[test]
fn a_table_is_searched_where_it_lies() {
    let row = |k: usize| Row {
        module: format!("lib.M{}", k / 3),
        item: (!k.is_multiple_of(3)).then(|| "◌+◌".to_string()),
        holder: format!("face.H{k}"),
        private_to: (!k.is_multiple_of(2)).then(|| "face".to_string()),
        unfoldable: k.is_multiple_of(5),
        gives_its_levels: k.is_multiple_of(4),
        spelling: "x".repeat(1 + k * k),
    };
    let bytes = table((0..60).rev().map(row));
    assert_eq!(bytes, table((0..60).chain(0..9).map(row)));
    let tree = Tree::new("afar-table", &[("t", "")]);
    let around = [b"lib.M0\t\ta\t\t\t\n", &bytes[..], b"lib.M9\t\ta\t\t\t\n"].concat();
    std::fs::write(tree.path("t"), around).unwrap();
    let (end, all) = (13 + bytes.len() as u64, Default::default());
    for it in [
        Table::InAFile(tree.path("t"), 13..end),
        Table::Bytes(bytes.into()),
    ] {
        assert_eq!(table(it.all()), table((0..60).map(row)));
        let tables = crate::passes::Tables::new(&[it], None);
        for m in 0..20 {
            let module = format!("lib.M{m}");
            assert_eq!(tables.rows_for((&module, None), "user", &all), [row(3 * m)]);
            let items = tables.rows_for((&module, Some("◌+◌")), "user", &all);
            assert!(items.len() == 2 && items.contains(&row(3 * m + 1)));
        }
        assert_eq!(tables.rows_for(("lib.M", None), "user", &all), []);
        assert_eq!(tables.rows_for(("lib.M9", Some("y")), "user", &all), []);
    }
    let others = [
        Table::InAFile(tree.path("t"), 0..end),
        Table::InAFile(tree.path("none"), 0..9),
    ];
    let tables = crate::passes::Tables::new(&others, None);
    assert_eq!(tables.rows_for(("lib.M3", None), "user", &all), []);
}

/// The module that passes the item on comes, changes and goes while the file stays. Over the cache a goal and a refusal read as from scratch.
#[test]
fn the_cache_keeps_no_way_that_has_gone() {
    for body in ["?", "x"] {
        let tree = tree("afar-cache", &[("face/C.antt", "")]);
        for (c, shown) in [
            ("", MARK),
            ("pub from home.Up.A use P\n", "from face.C use P"),
            ("pub from home.Up.A use P as R\n", "face.C.R x"),
            ("", MARK),
        ] {
            std::fs::write(tree.path("face/C.antt"), c).unwrap();
            let fresh = said(&tree, ("Q x", body), false, &[]);
            assert!(fresh.contains(shown), "{fresh}");
            for _ in 0..3 {
                assert_eq!(said(&tree, ("Q x", body), true, &[]), fresh);
            }
        }
    }
}

/// An alias of the module above an item gets another name, so the record of what printed the item is stale. The file of a module with a refusal is then what a check from nothing writes.
#[test]
fn a_stale_record_leaves_no_question_in_the_file() {
    let base = "from face.S use T\n\npub R : T → Type 0\nR x = T\n";
    let tree = tree("afar-stale", &[("face/K/Base.antt", base)]);
    let k = "mod Base\npub from face.K.Base use R\n";
    std::fs::write(tree.path("face/K.antt"), k).unwrap();
    let file = |alias: &str| {
        let ty = format!("from face.K use R\nuse face.K as {alias}\nR x");
        said(&tree, (&ty, "?\n\nbad : T\nbad = λ y. y"), true, &[]);
        let file = std::fs::read(tree.path("cache/user.Main.oantt")).unwrap();
        String::from_utf8_lossy(&file).into_owned()
    };
    let [_, warm] = ["A", "B"].map(file);
    std::fs::remove_dir_all(tree.path("cache")).unwrap();
    assert_eq!(warm, file("B"));
}

/// A module stands as judged over a way that a module which it reaches gives, and not over one from a file that it does not reach.
#[test]
fn only_a_way_from_afar_costs_a_visit() {
    const NEAR: &str = "pub from home.Up.A use T\npub use home.Up.A\n\nabbrev pub Q : T → Type 0\nQ x = A.P x\n\nabbrev pub z : T\nz = A.t0\n";
    for (file, shown, stands) in [
        (("face/S.antt", NEAR), "face.S.A.P x", true),
        (
            ("face/C.antt", "pub use home.Up.A\n"),
            "face.C.A.P x",
            false,
        ),
    ] {
        let tree = tree("afar-stands", &[file]);
        let runs = [(); 3].map(|()| said_and_stood(&tree, ("Q x", "?"), true, &[]));
        assert_eq!(runs[2], (short(shown), stands));
    }
}

/// The unfolding help gives a line with the path, where the row passes on the right to unfold.
#[test]
fn a_row_that_is_unfoldable_is_advised() {
    const OPEN: &str = "unfoldable pub from home.Up.A use P\n";
    for (c, below, advised) in [
        (OPEN, "", true),
        ("pub from home.Up.A use P\n", "", false),
        ("mod In\nunfoldable pub from In use *\n", OPEN, true),
        ("mod In\npub from In use *\n", OPEN, false),
        (
            "mod In\nunfoldable pub from In use *\n",
            "pub from home.Up.A use P\n",
            false,
        ),
    ] {
        let tree = tree(
            "afar-unfolds",
            &[("face/C.antt", c), ("face/C/In.antt", below)],
        );
        let said = said(&tree, ("Q x", "x"), false, &[]);
        assert_eq!(
            said.ends_with(" LINE unfolding face.C.P"),
            advised,
            "{said}"
        );
        let pasted = ("Q x\nunfolding face.C.P", "x");
        assert_eq!(self::said(&tree, pasted, false, &[]).is_empty(), advised);
    }
}

const MODULES: [&str; 5] = ["", ".A", ".B", ".A.C", ".A.C.D"];

/// Four libraries, `l0` to `l3`, each with [`MODULES`]. `deps`: which earlier ones each declares. `text`: what a module of a library has behind its `mod` lines, and whether those are `pub`.
fn four(
    tag: &str,
    deps: &[Vec<usize>],
    mut text: impl FnMut(usize, &str) -> (String, bool),
) -> Tree {
    let tree = Tree::new(tag, &[]);
    let write = |at: String, text: String| {
        std::fs::create_dir_all(tree.path(&at).parent().unwrap()).unwrap();
        std::fs::write(tree.path(&at), text).unwrap();
    };
    for (l, deps) in deps.iter().enumerate() {
        let mounts = deps.iter().map(|d| format!(r#""l{d}": "../l{d}""#));
        let mounts = Vec::from_iter(mounts).join(", ");
        let project = format!(r#"{{"name": "l{l}", "src": ".", "mounts": {{{mounts}}}}}"#);
        write(format!("l{l}/antt-project.json"), project);
        for own in MODULES {
            let (text, public) = text(l, own);
            let children = MODULES.iter().filter_map(|it| it.rsplit_once('.'));
            let mark = if public { "pub " } else { "" };
            let lines =
                (children.filter(|it| it.0 == own)).map(|it| format!("{mark}mod {}\n", it.1));
            let file = if own.is_empty() { "/Lib" } else { own };
            let file = format!("l{l}{}.antt", file.replace('.', "/"));
            write(file, lines.collect::<String>() + &text);
        }
    }
    let top = r#"{"name": "top", "mounts": {"l3": "l3", "l2": "l2", "l1": "l1", "l0": "l0"}}"#;
    write("antt-project.json".into(), top.into());
    tree
}

/// [`four`], with lines drawn from `seed`. `circles`: a line may name any module of its own library, and not only those that are drawn to stand before it.
fn drawn(seed: u64, circles: bool) -> Tree {
    let mut state = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
    let mut draw = move |n: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state >> 11) as usize % n
    };
    let deps = Vec::from_iter((0..4).map(|l| Vec::from_iter((0..l).filter(|_| draw(4) > 0))));
    let mut order = MODULES;
    (1..5).for_each(|k| order.swap(k, draw(k + 1)));
    four(&format!("afar-drawn-{seed}"), &deps, |l, own| {
        let at = order.iter().position(|it| *it == own).unwrap();
        let (near, mut text) = (&order[..=if circles { 4 } else { at }], String::new());
        for _ in 0..draw(5) {
            let (of, it) = match deps[l].get(draw(deps[l].len() + 2)) {
                Some(&dep) => (dep, MODULES[draw(5)]),
                None => (l, near[draw(near.len())]),
            };
            let [name, other] = [(); 2].map(|()| ["x", "y", "k", "N", "C"][draw(5)]);
            let line = match draw(8) {
                0..3 => format!("from l{of}{it} use {name}"),
                3 => format!("from l{of}{it} use {name} as {other}"),
                4 => format!("use l{of}{it} as {other}"),
                5 => format!("use l{of}{it}.{name} as {other}"),
                6 => format!("from l{of}{it}.{name} use {other}"),
                _ => format!("from l{of}{it} use *"),
            };
            let mark = ["pub ", "pub ", "unfoldable pub ", ""][draw(4)];
            text += &format!("{mark}{line}\n");
        }
        for name in ["x", "y", "N"].into_iter().filter(|_| draw(3) == 0) {
            text += &format!("\npub {name} : Type 1\n{name} = Type 0\n");
        }
        text += match draw(20) {
            0 => "\n)\n",
            1..6 => "\npub data T : Type 0 where\n  k : T\n",
            _ => "",
        };
        (text, draw(3) > 0)
    })
}

/// What is found of files by what it denotes is what the libraries' whole tables have, and does not go by what was asked before.
#[test]
fn the_rows_of_files_are_those_of_the_whole_tables() {
    let by_hand = |tag: &str, texts: &[(&str, &str)]| {
        let deps = [vec![], vec![0], vec![], vec![]];
        four(tag, &deps, |l, own| {
            let text = texts.iter().find(|it| it.0 == format!("l{l}{own}"));
            (text.map_or("", |it| it.1).to_string(), true)
        })
    };
    const X: (&str, &str) = ("l0.A", "\npub x : Type 1\nx = Type 0\n");
    // (a leaf that is not `pub`, seen from its own module; such a glob, seen from below; rows that go round in a circle, which `l1` enters elsewhere than `l0` does)
    let own = [X, ("l1.B", "from l0.A use x\npub from l1.B use x as y\n")];
    let glob = [
        X,
        ("l1.A", "from l1.A.C.D use *\n"),
        ("l1.A.C", "pub from l1.A use x as y\n"),
        ("l1.A.C.D", "pub from l0.A use x\n"),
    ];
    let circle = [
        ("l0.A", "pub use l0.B.y as k\npub use l0.A.C as x\n"),
        ("l0.B", "pub use l0.A.x as y\n"),
        ("l1.A", "pub use l0.A.x as N\n"),
    ];
    let by_hand = [
        (by_hand("afar-own", &own), false),
        (by_hand("afar-glob", &glob), false),
        (by_hand("afar-circle", &circle), true),
    ];
    let drawn = (0..300).map(|seed| (drawn(seed, seed % 2 == 1), seed % 2 == 1));
    let (mut of_items, mut of_modules) = (0, 0);
    for (tree, circles) in by_hand.into_iter().chain(drawn) {
        let at = tree.path("antt-project.json");
        let project = Project::read(&at).expect("project file");
        let all = Vec::from_iter(project.libraries.iter().map(|it| it.name.clone()));
        let modules = (all.iter()).flat_map(|l| MODULES.map(|m| format!("{l}{m}")));
        let items = ["", "x", "y", "k", "N", "C", "T"].map(|it| (!it.is_empty()).then_some(it));
        let keys = Vec::from_iter(modules.flat_map(|m| items.map(|item| (m.clone(), item))));
        let text = |it: Vec<u8>| String::from_utf8(it).expect("a table is text");
        let found = |keys: &mut dyn Iterator<Item = &(String, Option<&str>)>| {
            let tables = crate::passes::Tables::new(&[], Some((&project, Plugins::default())));
            let within = tables.reached_from("top", |_| true);
            let rows = keys.flat_map(|(m, item)| tables.rows_for((m, *item), "top", &within));
            text(table(rows))
        };
        let forward = found(&mut keys.iter());
        assert_eq!(forward, found(&mut keys.iter().rev()), "{at:?}");
        if !circles {
            let whole = antt_terms::with_large_stack(move |stack| {
                crate::session::tree::afar::EVERY_PATH.set(true);
                let of = |(k, root): (usize, &String)| {
                    let mut files = ProjectModules::new(project.clone(), k);
                    passed_on_below(root, &all, &mut files, &opts(stack))
                };
                Vec::from_iter(all.iter().enumerate().flat_map(of))
            });
            of_items += whole.iter().filter(|it| it.item.is_some()).count();
            of_modules += whole.iter().filter(|it| it.item.is_none()).count();
            assert_eq!(forward, text(table(whole)), "{at:?}");
        }
    }
    assert!(
        of_items > 300 && of_modules > 100,
        "{of_items} {of_modules}"
    );
}

/// Where the look at the lines' first words says no, the header has no such line.
#[test]
fn no_line_that_shows_is_missed_by_its_first_words() {
    use crate::session::tree::Header;
    let may_show_a_line = |src: &str| {
        let [child, line] = crate::token::may_show_a_line(src);
        let header = Header::scanned(src, antt_terms::StackBudget::UNLIMITED);
        assert!(
            child || !header.is_ok_and(|it| !it.mods.is_empty()),
            "{src}"
        );
        line
    };
    let shows = |src: &str| {
        let header = Header::scanned(src, antt_terms::StackBudget::UNLIMITED);
        let shown = |it: &crate::session::tree::UsePath| it.public && it.block.is_none();
        header.is_ok_and(|it| !it.mods.is_empty() || it.paths.iter().any(shown))
    };
    for src in [
        "from A use\n  x\npub use B\n",
        "from A use x\npub\n  use B\n",
        "  use A\n  unfoldable pub from B use x\n",
        "{- c -} mod A\n",
        "use A {-\nx\n-}\nmod B\n",
        "mod A -- where\n",
        "mod lib where\npub use B\n",
        "module (A : Type 0)\npub -- c\n  use B\n",
        "mod «a»\n",
        "pub mod «in»-- (a)\n",
        "mod K where\r\n",
        "mod lib (a : N)\n    (b : N) where\npub use B\n",
    ] {
        assert!(shows(src) && may_show_a_line(src), "{src}");
    }
    for src in [
        "use A\n\npub x : N\n",
        "-- mod A\nfrom A use\n  x\nmod _ (n : N) where\n",
        "mod K where\n  use A\n  pub x : N\n  x = \"\"\nmod B\n",
    ] {
        assert!(!may_show_a_line(src), "{src}");
    }
    // (each text, and the same with its last line that begins so turned)
    let turns = [
        ("use ", "pub use "),
        ("use ", "pub -- c\n  use "),
        ("use ", "unfoldable\n  pub {- c -} use "),
        ("use ", "mod\n  K\nuse "),
        ("use ", "pub from "),
        ("use ", "pub\tuse "),
        ("use ", "mod K where\npub use "),
        ("use ", "-- c\r\npub use "),
        ("mod ", "  mod "),
        ("pub ", "\u{feff}pub "),
    ];
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut todo = vec![root.join("lib"), root.join("fixtures/surface/libraries")];
    // (for a run by hand over a larger library)
    todo.extend(std::env::var_os("ANTT_HEADERS_BELOW").map(Into::into));
    while let Some(at) = todo.pop() {
        let below = std::fs::read_dir(&at).into_iter().flatten();
        todo.extend(below.map(|it| it.expect("an entry").path()));
        let of_antt = at.extension().is_some_and(|it| it == "antt");
        let Some(text) = std::fs::read_to_string(&at).ok().filter(|_| of_antt) else {
            continue;
        };
        let turned = turns.iter().filter_map(|(from, to)| {
            let at = text.rfind(&format!("\n{from}"))? + 1;
            Some([&text[..at], to, &text[at + from.len()..]].concat())
        });
        let whole = [text.replace('\n', "\r\n"), text.replace('\n', "\n  ")];
        let whole = whole
            .into_iter()
            .chain([format!("  {}", text.replace('\n', "\n  "))]);
        for it in turned.chain(whole).chain([text.clone()]) {
            assert!(may_show_a_line(&it) || !shows(&it), "{at:?}");
        }
    }
}

/// Each name that a text exports is among the words at which the look before the parse stops.
#[test]
fn no_exported_name_is_missed_by_the_words() {
    antt_terms::with_large_stack(exported_names_are_seen)
}

fn exported_names_are_seen(stack: antt_terms::StackBudget) {
    use crate::exports::{What, list};
    use crate::session::tree::afar::homes::may_export;
    let holds = |src: &str| {
        let Ok((toks, cst)) = crate::parse_file_with(src, stack, &Default::default()) else {
            return 0;
        };
        let rows = list("M", src, &toks, &cst).into_iter();
        let rows = Vec::from_iter(rows.filter(|it| !matches!(it.what, What::Field { .. })));
        for row in &rows {
            let is =
                |word: &str| antt_text::atoms::canonical(word) == antt_text::names::bare(&row.name);
            assert!(may_export(src, is), "{} in {src}", row.name);
        }
        rows.len()
    };
    for (src, names) in [
        ("abbrev\n  pub -- c\n  f : A\n", 1),
        (
            "pub\n    data D : T where\n  a b : D\n-- c\n  c\n    : D\n",
            4,
        ),
        ("mod _ (x : A) where pub data D : T where a : D\n", 2),
        ("mutual\n  pub f{l} : A\n  instance abbrev pub g : A\n", 2),
        ("pub {- c\n-} f : A\npub «a» : A\npub instance : A\n", 3),
        ("pub data D : T where\n  a : D\n{-\nc\n-}\n  b : D\n", 3),
        ("pub data D (x : A\n) : T where\n  a : D\n", 2),
        ("pub -- \"x\"\n  f : A\n", 1),
        (
            "pub «pub» : A\npub ◌«mod»◌ : A\npub data «data» : T where\n  «use» b : D\n",
            5,
        ),
        ("f =\n    (a)-- pub\npub data D : T where\n  a : D\n", 2),
        ("f =\n    \"pub\"\npub data D : T where\n  a : D\n", 2),
        ("{- c\n-- -} pub f : A\n", 1),
    ] {
        assert_eq!(holds(src), names, "{src}");
    }
    assert!(!may_export(
        "f : A\npub g : f\ng = f\ndata D : T where\n  f : D\n",
        |it| it == "f"
    ));
    assert!(!may_export(
        "pub from A use «mod» as f\npub «g» : f\n",
        |it| it == "f"
    ));
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut todo = vec![root.join("lib"), root.join("fixtures/surface/accept")];
    // (for a run by hand over a larger library)
    todo.extend(std::env::var_os("ANTT_HEADERS_BELOW").map(Into::into));
    let turns = [
        ("pub ", "pub\n        "),
        ("pub ", "pub -- c\n        "),
        ("data ", "data\n        "),
        (" : ", "\n          : "),
        (" {", "{"),
        (" where\n  ", " where "),
        ("\n", "\n  "),
        ("\n", "\n-- c\n"),
        (") ", "\n) "),
    ];
    while let Some(at) = todo.pop() {
        let below = std::fs::read_dir(&at).into_iter().flatten();
        todo.extend(below.map(|it| it.expect("an entry").path()));
        if let Ok(text) = std::fs::read_to_string(&at) {
            holds(&text);
            (turns.iter()).for_each(|(from, to)| _ = holds(&text.replace(from, to)));
        }
    }
}

/// `Z` has no `pub` line, and is where a walk of all paths enters the circle.
#[test]
fn a_circle_is_entered_where_a_walk_of_all_paths_enters_it() {
    let more = [
        (
            "face/Aaa.antt",
            "pub use face.B.W as V\npub use home.Up.A as U\n",
        ),
        ("face/B.antt", "pub use face.Aaa.U as W\n"),
        ("face/Z.antt", "use face.Aaa.V as X\n"),
    ];
    let tree = tree("afar-entered", &more);
    let lines = "pub mod S\npub mod Aaa\npub mod B\npub mod Z\n";
    std::fs::write(tree.path("face/Lib.antt"), lines).unwrap();
    let project = Project::read(&tree.path("antt-project.json")).expect("project file");
    let rows = |all: bool| {
        let project = project.clone();
        antt_terms::with_large_stack(move |stack| {
            crate::session::tree::afar::EVERY_PATH.set(all);
            let face = project.library("face").expect("a library");
            let mut files = ProjectModules::new(project, face);
            let through = ["face", "home"].map(String::from);
            table(passed_on_below("face", &through, &mut files, &opts(stack)))
        })
    };
    assert_eq!(rows(false), rows(true));
}

/// The way may lead through a library that is mounted as a child alone.
#[test]
fn a_library_that_is_a_child_is_looked_in() {
    let user = r#"{"name": "user", "src": "user", "mounts": {"user.Kid": "face"}}"#;
    let main = "from user.Kid.S use T, Q\n\npub u : (x : T) → Q x\nu x = ?\n";
    let more = [
        ("antt-project.json", user),
        ("face/C.antt", "pub from home.Up.A use P as R\n"),
        ("user/Main.antt", main),
    ];
    let tree = tree("afar-child", &more);
    std::fs::write(tree.path("user/Lib.antt"), "mod Kid\nmod Main\n").unwrap();
    let at = tree.path("user/Main.antt");
    let said = antt_terms::with_large_stack(move |stack| {
        let c = crate::session::check_path(&at, main, opts(stack));
        normal_with_lines(&c.decls[0].goals[0])
    });
    assert_eq!(said.as_deref(), Some("user.Kid.C.R x"));
}

/// A host's table may lead into a library that the host does not list among the dependencies.
#[test]
fn a_hosts_table_leads_past_what_is_declared() {
    let side = r#"{"name": "side", "src": "."}"#;
    let more = [
        ("side/antt-project.json", side),
        ("side/S.antt", "pub from home.Up.A use P as R\n"),
    ];
    let tree = tree("afar-undeclared", &more);
    let main = "from face.S use T, Q\n\npub u : (x : T) → Q x\nu x = ?\n";
    let (file, side) = (tree.path("antt-project.json"), tree.path("side"));
    let said = antt_terms::with_large_stack(move |stack| {
        let mut project = Project::read(&file).expect("project file");
        let [user, home] = ["user", "home"].map(|it| project.library(it).expect("a library"));
        let up = Library {
            name: "up".into(),
            source: Source::Plugin,
            deps: Vec::new(),
        };
        let at = project.libraries.len();
        project.libraries[user].deps.push(at);
        (project.libraries).extend([up, Library::of_files("side", side, vec![home])]);
        let row = Row {
            module: "side.S".into(),
            item: None,
            holder: "up.F".into(),
            private_to: None,
            unfoldable: false,
            gives_its_levels: false,
            spelling: "S".into(),
        };
        let opts = CheckOptions {
            passes: vec![Table::Bytes(table([row]).into())],
            ..opts(stack)
        };
        let mut files = ProjectModules::new(project, user);
        let c = crate::session::check_with(main, "user.Main", &mut files, opts);
        normal_with_lines(&c.decls[0].goals[0])
    });
    assert_eq!(said.as_deref(), Some("up.F.S.R x"));
}

/// A host's mark on a row lets the supposed line give the levels. Both prints read back. In the file that is checked each reads over the cache as from scratch.
#[test]
fn a_marked_row_gives_its_levels_by_the_line() {
    let more = [
        (
            "home/L.antt",
            "mod L {ℓ} where\n\npub c : Type 0\nc = Unit {0}\n",
        ),
        ("face/G.antt", "pub from home.L .. use c\n"),
        (
            "face/U.antt",
            "use home.L\n\nabbrev pub K : Type 0\nK = L.c {1}\n",
        ),
    ];
    let tree = tree("afar-levels", &more);
    let (file, cache) = (tree.path("antt-project.json"), tree.path("cache"));
    let goal = |header: &str, ty: &str, gives_its_levels: bool, cached: bool| {
        let main = format!("from face.U use K\n{header}\npub u : K → {ty}\nu x = ?\n");
        let (file, dir) = (file.clone(), cache.clone());
        antt_terms::with_large_stack(move |stack| {
            let project = Project::read(&file).expect("project file");
            let user = project.library("user").expect("a library");
            let row = Row {
                module: "home.L".into(),
                item: Some("c".into()),
                holder: "face.G".into(),
                private_to: None,
                unfoldable: false,
                gives_its_levels,
                spelling: "c".into(),
            };
            let opts = CheckOptions {
                passes: vec![Table::Bytes(table([row]).into())],
                cache: cached.then_some(Cache { dir, threads: 0 }),
                ..opts(stack)
            };
            let mut files = ProjectModules::new(project, user);
            let c = crate::session::check_with(&main, "user.Main", &mut files, opts);
            let goal = &c.decls[0].goals[0];
            normal_with_lines(goal).unwrap_or_else(|| glued_with_lines(goal))
        })
    };
    for (gives, text, line) in [
        (false, "c {1}", "from face.G use c"),
        (true, "c", "from face.G {1} use c"),
        (false, "c {1}", "from face.G use c"),
    ] {
        for cached in [false, true, true] {
            assert_eq!(goal("", "K", gives, cached), format!("{text} | {line}"));
        }
        assert_eq!(goal(&format!("{line}\n"), text, gives, false), text);
    }
}
