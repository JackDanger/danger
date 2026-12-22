// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A plug-in's root is a library whose modules come from code and not from a folder ([`crate::plugin`]). The host lists
//! the root in the project like any library, and for each module the plug-in states what a file would. So what holds for a
//! file's module holds for a plug-in's, by the same code: who may name it, what it may name, what its `mod` lines do, and
//! where its messages point.

use crate::build::Node;
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::plugin::{
    Bracket, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins,
};
use crate::project::{Library, Project, Source};
use crate::session::{
    Cache, CheckOptions, Child, LibraryChecked, MemoryModules, ModuleOrigin, Modules,
    ProjectModules, check_modules,
};
use std::sync::Arc;

/// What a module is made of.
#[derive(Clone, Copy)]
enum Made {
    /// nothing: a node that has children and no text
    Nothing,
    Text(&'static str),
    /// a text, and the file that it lies in
    File(&'static str, &'static str),
    /// no groups, and these imports stated
    Built(&'static [&'static str]),
    /// no groups, and these `use` lines stated. Its filling is refused, in words that list what [`Filling::imports`] lends: so a test hears of it
    Uses(&'static [&'static str]),
    /// no groups, and for each of these a line stated that passes a module on: `pub use PATH as NAME`
    Passes(&'static [(&'static str, &'static str)]),
}
use Made::{Built, File, Nothing, Passes, Text, Uses};

/// One module of a plug-in: its name; its children, each with whether it is `pub`, or `None` to have its `mod` lines read; and
/// what it is made of.
type Says = (&'static str, Option<&'static [(&'static str, bool)]>, Made);

/// A plug-in that says what it is given to say, and notes the modules that it is asked for.
struct Stated {
    root: &'static str,
    says: &'static [Says],
    asked: crate::tests::cells::RefCell<Vec<String>>,
}

impl Stated {
    fn new(root: &'static str, says: &'static [Says]) -> Arc<Stated> {
        let asked = Default::default();
        Arc::new(Stated { root, says, asked })
    }
}

impl Plugin for Stated {
    fn root(&self) -> &str {
        self.root
    }
    fn describe(&self) -> String {
        "a plug-in that states a tree".into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        let (_, children, _) = self.says.iter().find(|(module, ..)| *module == name)?;
        let child = |(name, public): &(&str, bool)| Child {
            name: name.to_string(),
            public: *public,
        };
        Some((*children)?.iter().map(child).collect())
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        self.asked.borrow_mut().push(name.to_string());
        let none = || format!("the plug-in makes no `{name}`");
        let (.., made) =
            (self.says.iter().find(|(module, ..)| *module == name)).ok_or_else(none)?;
        let built = match *made {
            Nothing => return Err(none()),
            // (the resolver behind the plug-in has it: [`holding`])
            Text(_) | File(..) => None,
            Built(imports) => Some(BuiltModule {
                stretches: Vec::new(),
                uses: Vec::new(),
                imports: (imports.iter())
                    .map(|module| crate::plugin::BuiltImport {
                        module: module.to_string(),
                        at: crate::span::Handle(1).into(),
                    })
                    .collect(),
                ..BuiltModule::default()
            }),
            Uses(paths) => Some(BuiltModule {
                stretches: Vec::new(),
                imports: Vec::new(),
                uses: (paths.iter())
                    .map(|path| crate::plugin::BuiltUse {
                        applied: Default::default(),
                        path: path.to_string(),
                        rename: None,
                        public: false,
                        unfoldable: false,
                        at: crate::span::Handle(1).into(),
                        form: None,
                    })
                    .collect(),
                ..BuiltModule::default()
            }),
            Passes(lines) => Some(BuiltModule {
                uses: (lines.iter())
                    .map(|(path, name)| crate::plugin::BuiltUse {
                        applied: Default::default(),
                        path: path.to_string(),
                        rename: Some(super::nm(name)),
                        public: true,
                        unfoldable: false,
                        at: crate::span::Handle(1).into(),
                        form: Some(crate::session::entry::LeafForm::Module),
                    })
                    .collect(),
                ..BuiltModule::default()
            }),
        };
        Ok(PluginModule {
            built,
            syntax: Vec::new(),
            identity: String::new(),
            keeps_its_imports: false,
        })
    }
    fn build(&self, _: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        unreachable!("it exports no syntax")
    }
    fn format(&self, _: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        unreachable!("it exports no syntax")
    }
    fn fill<'t>(
        &self,
        name: &str,
        mut m: Filling<'_, 't>,
        _: crate::names::NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        let tells = |(module, _, made): &Says| *module == name && matches!(made, Uses(_));
        if !self.says.iter().any(tells) {
            return Ok(());
        }
        let lent: Vec<String> = (m.imports().iter())
            .map(|(line, found)| format!("{} {}", line.module, found.is_ok()))
            .collect();
        let at = crate::span::Span::default();
        Err(Refusal::new(at, format!("lent: {}", lent.join(", "))))
    }
}

/// `inner`, with the texts that the plug-ins of `trees` have and do not build held over it.
fn holding<'r>(inner: Box<dyn Modules + 'r>, trees: &[&[Says]]) -> Box<dyn Modules + 'r> {
    let mut held = crate::session::HeldTexts::new(inner);
    for (name, _, made) in trees.iter().copied().flatten() {
        match *made {
            Text(text) => held.hold(*name, text, None),
            File(text, path) => held.hold(*name, text, Some(path.into())),
            Nothing | Built(_) | Uses(_) | Passes(_) => {}
        }
    }
    Box::new(held)
}

/// What is wrong with the module `name` of `c`: what stopped it, or else the first error of a declaration of it. Empty: nothing.
fn wrong(c: &LibraryChecked, name: &str) -> String {
    let m = (c.module(name)).unwrap_or_else(|| panic!("{name} is reported"));
    let of_a_declaration = || m.decls.iter().flat_map(|d| &d.errors).next();
    (m.stopped.as_ref().or_else(of_a_declaration)).map_or(String::new(), |e| e.message.finding())
}

/// For each of `roots`, what is wrong with it when it is checked with the plug-ins `trees`, each given by its root and what it
/// says, beside the library modules `files`, which are held in memory.
fn checked(
    trees: &'static [(&'static str, &'static [Says])],
    files: &'static [(&'static str, &'static str)],
    roots: &'static [&'static str],
) -> Vec<String> {
    checked_and_told(trees, files, roots, wrong)
}

/// [`checked`], with what `told` tells of each of `roots`.
fn checked_and_told<T: Send + 'static>(
    trees: &'static [(&'static str, &'static [Says])],
    files: &'static [(&'static str, &'static str)],
    roots: &'static [&'static str],
    told: fn(&LibraryChecked, &str) -> T,
) -> Vec<T> {
    antt_terms::with_large_stack(move |stack| {
        let plugins = (trees.iter())
            .map(|(root, says)| Stated::new(root, says) as Arc<dyn Plugin>)
            .collect();
        let files = files.iter().map(|(n, s)| (n.to_string(), s.to_string()));
        let said: Vec<&[Says]> = trees.iter().map(|(_, says)| *says).collect();
        let inner = holding(Box::new(MemoryModules(Map::from_iter(files))), &said);
        let plugins = Plugins::new(plugins).expect("one for each root");
        let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
        let names: Vec<String> = roots.iter().map(|r| r.to_string()).collect();
        let c = check_modules(&names, &mut resolve, CheckOptions::on(stack)).expect("it opens");
        roots.iter().map(|root| told(&c, root)).collect()
    })
}

const T: &str = "pub t : Type 1\nt = Type 0\n";

/// What a child of `parent` is told that it wants, where the children of `parent` are stated and there is no `mod` line to mend.
fn given(parent: &str) -> String {
    format!(
        "it must be given as a `pub` child of `{parent}`, whose children are not declared by `mod` lines: the program that embeds antt gives them (`Plugin::children`)"
    )
}

/// `P` is a node with no text. `P.Hid` is private to it, and `P.A.Inner` to `P.A`. The plug-in makes `P.Loose`, and no parent
/// states it.
const P: &[Says] = &[
    (
        "P",
        Some(&[
            ("A", true),
            ("Hid", false),
            ("Passes", true),
            ("Clash", true),
            ("States", true),
        ]),
        Nothing,
    ),
    (
        "P.A",
        Some(&[("Inner", false), ("Open", true)]),
        Text("from P.Hid use t\n\npub a : Type 1\na = t\n"),
    ),
    ("P.Hid", Some(&[]), Text(T)),
    ("P.A.Inner", Some(&[]), Text(T)),
    (
        "P.A.Open",
        Some(&[]),
        Text("from P.A.Inner use t\nuse P.Hid as H\n\npub o : Type 1\no = t\n"),
    ),
    ("P.Loose", Some(&[]), Text(T)),
    ("P.Passes", Some(&[]), Text("pub use P.Hid as H\n")),
    ("P.Clash", Some(&[("t", true)]), Text(T)),
    ("P.Clash.t", Some(&[]), Text("")),
    ("P.States", Some(&[]), Built(&["P.Hid", "P.A"])),
];

/// A row that a host's line makes is a row like any other, and a child that a host gives is a child like any other. `H.m` is built, with `pub use H.p as PP` stated as data. `H.p` has the
/// child `B` by the plug-in's word, with no `mod` line. From `PP` a path goes down to `B`, which is fetched for it, whatever else the text names. A child that is
/// given as private stops it.
#[test]
fn a_path_goes_down_from_a_module_that_a_hosts_line_passes_on() {
    const H: &[Says] = &[
        (
            "H",
            Some(&[
                ("m", true),
                ("p", true),
                ("R1", true),
                ("R2", true),
                ("R3", true),
                ("R4", true),
            ]),
            Nothing,
        ),
        ("H.m", Some(&[]), Passes(&[("H.p", "PP")])),
        ("H.p", Some(&[("B", true), ("Hid", false)]), Text("")),
        ("H.p.B", Some(&[]), Text(T)),
        ("H.p.Hid", Some(&[]), Text(T)),
        ("H.R1", Some(&[]), Text("pub r : Type 1\nr = H.m.PP.B.t\n")),
        (
            "H.R2",
            Some(&[]),
            Text("use H.m.PP as Q2\n\npub r : Type 1\nr = Q2.B.t\n"),
        ),
        (
            "H.R3",
            Some(&[]),
            Text("use H.m.PP as Q2\n\npub r : Type 1\nr = Q2.B.t\n\npub s : Type 1\ns = H.p.B.t\n"),
        ),
        (
            "H.R4",
            Some(&[]),
            Text("use H.m.PP as Q2\n\npub r : Type 1\nr = Q2.Hid.t\n"),
        ),
    ];
    let said = checked(&[("H", H)], &[], &["H.R1", "H.R2", "H.R3", "H.R4"]);
    assert_eq!(said[..3], ["", "", ""]);
    assert_eq!(
        said[3],
        format!(
            "`Q2.Hid.t`: module `H.p.Hid` is private to `H.p` and the modules below it: to be named from `H.R4` {}",
            given("H.p")
        )
    );
}

/// A path that goes through a child which is given as private is refused for that, whatever other road has the lower module at hand: here a row that a host's line makes, `pub use H.A.Hid.Deep
/// as HD` in `H.A.In`, named behind a qualifier and by a whole path.
#[test]
fn a_path_through_a_child_that_is_given_as_private_is_refused_beside_a_hosts_row_for_the_lower_module()
 {
    const H: &[Says] = &[
        (
            "H",
            Some(&[("A", true), ("R1", true), ("R2", true), ("R3", true)]),
            Nothing,
        ),
        ("H.A", Some(&[("Hid", false), ("In", true)]), Text("")),
        ("H.A.Hid", Some(&[("Deep", true)]), Text("")),
        ("H.A.Hid.Deep", Some(&[]), Text(T)),
        ("H.A.In", Some(&[]), Passes(&[("H.A.Hid.Deep", "HD")])),
        (
            "H.R1",
            Some(&[]),
            Text("pub r : Type 1\nr = H.A.Hid.Deep.t\n"),
        ),
        (
            "H.R2",
            Some(&[]),
            Text(
                "use H.A.In.HD as Q\n\npub q : Type 1\nq = Q.t\n\npub r : Type 1\nr = H.A.Hid.Deep.t\n",
            ),
        ),
        (
            "H.R3",
            Some(&[]),
            Text("pub q : Type 1\nq = H.A.In.HD.t\n\npub r : Type 1\nr = H.A.Hid.Deep.t\n"),
        ),
    ];
    // (with the advice, which has the loader's reason)
    fn in_full(c: &LibraryChecked, name: &str) -> String {
        let m = c.module(name).expect("it is reported");
        let errors = m.decls.iter().flat_map(|d| &d.errors);
        errors.map(|e| e.message.to_string()).collect()
    }
    let said = checked_and_told(&[("H", H)], &[], &["H.R1", "H.R2", "H.R3"], in_full);
    let from = |reader: &str| said[0].replace("H.R1", reader);
    assert!(
        said[0].contains("the module `H.A.Hid` cannot be had: is private to `H.A`"),
        "{}",
        said[0]
    );
    assert_eq!(said[1..], [from("H.R2"), from("H.R3")]);
}

/// (a) A module of a plug-in's can be private, by the rule that files have: a child that is not `pub` is open to its parent and
/// the modules below that, and to nobody else. A module that no parent states is none. `pub use` passes on no private
/// module. A name of a module is not spelled like a child of it.
#[test]
fn a_plug_ins_module_is_named_by_the_rule_that_files_have() {
    let said = checked(
        &[("P", P)],
        &[
            ("M1", "from P.A use a\nfrom P.A.Open use o\n"),
            ("M2", "from P.Hid use t\n"),
            ("M3", "from P.A.Inner use t\n"),
            ("M4", "from P.Loose use t\n"),
            ("M5", "from P.Nope use t\n"),
            ("M6", "from P.A.Nope use syntax ⟦◌⟧\n"),
        ],
        &[
            "M1", "P.A", "P.A.Open", "M2", "M3", "M4", "M5", "P.Loose", "P.Passes", "P.Clash", "M6",
        ],
    );
    assert_eq!(said[..3], ["", "", ""]);
    assert_eq!(
        said[3],
        format!(
            "module `P.Hid`: is private to `P` and the modules below it: to be named from `M2` {}",
            given("P")
        )
    );
    assert_eq!(
        said[4],
        format!(
            "module `P.A.Inner`: is private to `P.A` and the modules below it: to be named from `M3` {}",
            given("P.A")
        )
    );
    // (where a path leaves the tree at a node with no text: the plug-in's own words, for the name and for the node)
    let no_text = |name: &str| {
        format!("nor is `{name}` a name of module `P`, which has no text: the plug-in makes no `P`")
    };
    assert_eq!(
        said[5],
        format!(
            "module `P.Loose`: `P` has no such child; {}",
            no_text("Loose")
        )
    );
    assert_eq!(
        said[6],
        format!(
            "module `P.Nope`: the plug-in makes no `P.Nope`; {}",
            no_text("Nope")
        )
    );
    // (asked for by name, as a host asks)
    assert!(
        said[7].ends_with(&format!(
            "module `P` has no child `Loose`, so `P.Loose` is no module: {}",
            given("P")
        )),
        "{}",
        said[7]
    );
    assert!(
        said[8]
            .contains("is private to `P` and the modules below it, so `pub use` cannot pass it on"),
        "{}",
        said[8]
    );
    assert!(
        said[9].contains("a child module of that name"),
        "{}",
        said[9]
    );
    // (what stands round a leaf marked `syntax` is a module, all of it)
    assert_eq!(
        said[10],
        "module `P.A.Nope`: module `P.A` has no child `Nope`, and only a module has syntax to give"
    );
}

/// (b) The same holds for the imports that a plug-in states for a module that it fills.
#[test]
fn a_stated_import_of_a_plug_ins_module_is_held_to_the_tree() {
    const Q: &[Says] = &[
        ("Q", Some(&[("B", true), ("C", true), ("D", true)]), Nothing),
        ("Q.B", Some(&[]), Built(&["P.Hid"])),
        ("Q.C", Some(&[]), Built(&["P.Loose"])),
        ("Q.D", None, Built(&["P.A"])),
    ];
    let said = checked(
        &[("P", P), ("Q", Q)],
        &[],
        &["P.States", "Q.D", "Q.B", "Q.C"],
    );
    assert_eq!(said[..2], ["", ""]);
    assert_eq!(
        said[2],
        format!(
            "module `P.Hid`: is private to `P` and the modules below it: to be named from elsewhere {}",
            given("P")
        )
    );
    assert_eq!(
        said[3],
        format!(
            "module `P.Loose`: module `P` has no child `Loose`, so it is no module: {}",
            given("P")
        )
    );
}

/// (d) `mod` lines work in a text that a plug-in serves: where it states no children for a module, they are read off the
/// module's header, as a file's are. A line whose child the plug-in does not make is refused in the plug-in's words.
#[test]
fn the_mod_lines_of_a_plug_ins_text_declare_its_children() {
    const R: &[Says] = &[
        ("R", None, Text("pub mod Kid\nmod Own\npub mod Gone\n")),
        (
            "R.Kid",
            None,
            Text("from R.Own use t\n\npub k : Type 1\nk = t\n"),
        ),
        ("R.Own", None, Text(T)),
    ];
    const S: &[Says] = &[("S", None, Text("pub mod Kid\n")), ("S.Kid", None, Text(T))];
    let said = checked(
        &[("R", R), ("S", S)],
        &[
            ("M1", "from S.Kid use t\n"),
            ("M2", "from R.Kid use k\n"),
            ("M3", "from R.Own use t\n"),
        ],
        &["S", "S.Kid", "M1", "R.Kid", "M2", "M3", "R"],
    );
    assert_eq!(said[..5], ["", "", "", "", ""]);
    assert_eq!(
        said[5],
        "module `R.Own`: is private to `R` and the modules below it: to be named from `M3` it wants `pub mod Own` in `R`"
    );
    assert!(
        said[6].contains("the plug-in makes no `R.Gone`"),
        "{}",
        said[6]
    );
}

/// A module that its plug-in has and does not build, and for which the host's resolver has no text, is refused in words that name both,
/// wherever its text is wanted. It is not taken for a node without text, which has no names but its children. (A path to a child that the
/// plug-in states goes by that statement, and reads no text on the way.)
#[test]
fn a_module_that_is_not_built_and_has_no_text_is_refused_for_good() {
    const W: &[Says] = &[
        ("W", Some(&[("Gone", true), ("Node", true)]), Nothing),
        // (its text is wanting: the resolver below holds none for it)
        ("W.Gone", Some(&[("Kid", true)]), Text("")),
        ("W.Gone.Kid", Some(&[]), Text(T)),
        // (the control: a node, of which the plug-in says that it has no such module)
        ("W.Node", Some(&[("Kid", true)]), Nothing),
        ("W.Node.Kid", Some(&[]), Text(T)),
    ];
    let said = antt_terms::with_large_stack(move |stack| {
        let plugins = Plugins::new(vec![Stated::new("W", W)]).expect("one");
        let mut held = crate::session::HeldTexts::new(Box::new(MemoryModules(Map::default())));
        for kid in ["W.Gone.Kid", "W.Node.Kid"] {
            held.hold(kid, T, None);
        }
        let mut resolve =
            WithPlugins::new(Box::new(held), plugins).expect("each root is a library");
        assert!(resolve.read("W.Gone").is_err() && resolve.wants_its_text("W.Gone"));
        assert!(resolve.read("W.Node").is_err() && !resolve.wants_its_text("W.Node"));
        [
            "from W.Gone use x\n",
            "from W.Gone.Kid use t\n",
            "from W.Node.Kid use t\n",
        ]
        .map(|text| {
            let c = crate::session::check_with(text, "M", &mut resolve, CheckOptions::on(stack));
            (c.stopped.as_ref()).map_or(String::new(), |e| e.message.finding())
        })
    });
    let wanting = "module `W.Gone`: its plug-in (a plug-in that states a tree) does not build it, and the host's resolver has no text for it (not found (no module `W.Gone` in this library)): the host is to hold the text in the resolver inside `WithPlugins` (`session::HeldTexts`), or the plug-in is to build the module";
    assert_eq!(said[0], wanting);
    assert_eq!(said[1..], ["", ""]);
}

/// What the host's resolver answers for a module that the plug-in does not build is a text. An answer that is itself a plug-in's module
/// is refused: the text of a built one is for places, and is no source.
#[test]
fn the_text_of_a_module_that_is_not_built_is_no_other_plug_ins() {
    const OUTER: &[Says] = &[
        ("N", Some(&[("M", true)]), Nothing),
        ("N.M", Some(&[]), Text("")),
    ];
    const INNER: &[Says] = &[
        ("N", Some(&[("M", true)]), Nothing),
        ("N.M", Some(&[]), Built(&[])),
    ];
    let one = |says| Plugins::new(vec![Stated::new("N", says) as Arc<dyn Plugin>]).expect("one");
    let none = Box::new(MemoryModules(Map::default()));
    let inner = WithPlugins::new(none, one(INNER)).expect("each root is a library");
    let mut resolve =
        WithPlugins::new(Box::new(inner), one(OUTER)).expect("each root is a library");
    let why = resolve.read("N.M").expect_err("no text");
    assert!(
        why.contains("(that resolver answered with a module of a plug-in of its own)"),
        "{why}"
    );
}

/// (g) The text of a module that its plug-in does not build comes with the file that it lies in, if the host's resolver says that, and
/// then a report names the file.
#[test]
fn a_plug_ins_text_states_its_file() {
    const F: &[Says] = &[
        ("F", Some(&[("In", true), ("Out", true)]), Nothing),
        ("F.In", Some(&[]), File(T, "/no/such/folder/In.antt")),
        ("F.Out", Some(&[]), Text(T)),
    ];
    let paths = antt_terms::with_large_stack(move |stack| {
        let plugins = Plugins::new(vec![Stated::new("F", F)]).expect("one");
        let inner = holding(Box::new(MemoryModules(Map::default())), &[F]);
        let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
        let roots = ["F.In".to_string(), "F.Out".to_string()];
        let c = check_modules(&roots, &mut resolve, CheckOptions::on(stack)).expect("it opens");
        roots.map(|root| c.module(&root).expect("reported").path.clone())
    });
    assert_eq!(paths, [Some("/no/such/folder/In.antt".into()), None]);
}

/// The text of a plug-in's module is hashed with what the plug-in states of it. So where its header is read for a walk, no file is
/// held to what was read: an editor would take the file for changed at every look.
#[test]
fn the_header_of_a_plug_ins_text_is_held_to_no_file() {
    const N: &[Says] = &[
        ("N", None, File("pub mod Kid\n", "/no/such/folder/N.antt")),
        ("N.Kid", None, File(T, "/no/such/folder/N/Kid.antt")),
    ];
    let headers = antt_terms::with_large_stack(move |stack| {
        let plugins = Plugins::new(vec![Stated::new("N", N)]).expect("one");
        let inner = holding(Box::new(MemoryModules(Map::default())), &[N]);
        let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
        let opts = CheckOptions::on(stack);
        let c = crate::session::check_with("from N.Kid use t\n", "M", &mut resolve, opts);
        assert!(c.accepted(), "{:?}", c.stopped);
        c.headers
    });
    let read: Vec<_> = (headers.iter().map(|h| (h.name.as_str(), h.path.clone()))).collect();
    assert_eq!(read, [("N", None), ("N.Kid", None)]);
}

/// A plug-in is asked for a module at most once through one resolver, however often the module's text is wanted or it is
/// asked whether the module can be had; and again once what the resolver kept is emptied.
#[test]
fn a_plug_in_is_asked_for_a_module_once() {
    /// Texts in memory, and what has been seen through this resolver.
    struct Keeping(MemoryModules, crate::session::Kept);
    impl Modules for Keeping {
        fn read(&mut self, name: &str) -> Result<crate::session::ModuleText, String> {
            self.0.read(name)
        }
        fn kept(&mut self) -> Option<&mut crate::session::Kept> {
            Some(&mut self.1)
        }
    }
    let none = || MemoryModules(Map::default());
    let inners: [Box<dyn Modules>; 2] = [
        Box::new(Keeping(none(), Default::default())),
        Box::new(none()),
    ];
    for (keeps, inner) in [true, false].into_iter().zip(inners) {
        let inner = holding(inner, &[P]);
        let plugin = Stated::new("P", P);
        let plugins = Plugins::new(vec![Arc::clone(&plugin) as Arc<dyn Plugin>]).expect("one");
        let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
        for _ in 0..3 {
            assert!(resolve.read("P.Hid").is_ok() && resolve.no_module("P.Hid").is_none());
            assert!(resolve.read("P").is_err() && resolve.no_module("P").is_some());
        }
        assert_eq!(plugin.asked.take(), ["P.Hid", "P"]);
        // (what the resolver inside keeps is reached through the texts that are held over it)
        assert_eq!(resolve.kept().is_some(), keeps);
        // (a resolver that keeps nothing is handed no memo for its own modules, and has nothing to empty)
        if let Some(kept) = resolve.kept() {
            kept.forget();
            assert!(resolve.read("P.Hid").is_ok());
            assert_eq!(plugin.asked.take(), ["P.Hid"]);
        }
    }
}

// ----------------------------------------------------------------------------- beside a project

/// A project on disk, removed on drop: the libraries `app`, `other`, `base` and `far` of files.
struct OnDisk(std::path::PathBuf);

impl Drop for OnDisk {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// What the children of `Sample` are, as a rule.
const CHILDREN: &[(&str, bool)] = &[
    ("Base", true),
    ("Far", true),
    ("Back", true),
    ("Own", false),
    ("Node", true),
    ("Open", true),
    ("Passes", true),
];

/// The modules below `Sample`.
const BELOW: [Says; 9] = [
    (
        "Sample.Base",
        Some(&[]),
        Text(
            "from base.Nat use ℕ, suc, zero\nfrom Sample.Own use t\n\nabbrev pub one : ℕ\none = suc zero\n",
        ),
    ),
    ("Sample.Own", Some(&[]), Text(T)),
    ("Sample.Own.t", Some(&[]), Text("")),
    ("Sample.Far", Some(&[]), Text("use far.Away\n")),
    ("Sample.Back", Some(&[]), Built(&["app.Two"])),
    ("Sample.Node", None, Text("pub mod Kid\n")),
    ("Sample.Node.Kid", None, Text(T)),
    ("Sample.Open", Some(&[]), Text(T)),
    (
        "Sample.Passes",
        Some(&[]),
        Text("pub use Sample.Open as O\n"),
    ),
];

/// `Sample`, a node with no text that has the children `children`, and the modules below it.
const fn sample(children: &'static [(&'static str, bool)]) -> [Says; 10] {
    let [a, b, c, d, e, f, g, h, i] = BELOW;
    [
        ("Sample", Some(children), Nothing),
        a,
        b,
        c,
        d,
        e,
        f,
        g,
        h,
        i,
    ]
}

const SAMPLE: &[Says] = &sample(CHILDREN);

/// A second root, which declares `Sample` and `base`.
const SECOND: &[Says] = &[
    ("Second", Some(&[("Ok", true), ("Hid", true)]), Nothing),
    ("Second.Ok", None, Built(&["Sample.Base", "base.Nat"])),
    ("Second.Hid", None, Built(&["Sample.Own"])),
];

/// One module that a session held: its name, what is wrong with it, whether it came from the cache, and the library that
/// its report states.
type Held = (String, String, bool, Option<String>);

fn of(all: &[Held], name: &str) -> Held {
    let found = all.iter().find(|m| m.0 == name);
    found.unwrap_or_else(|| panic!("{name}: {all:?}")).clone()
}

impl OnDisk {
    fn new(tag: &str) -> OnDisk {
        let dir =
            std::env::temp_dir().join(format!("antt-plugin-tree-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let write = |rel: &str, text: &str| {
            let p = dir.join(rel);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            // (with the `mod` lines that make each file a module of its library)
            super::tree::write(&p, text).unwrap();
        };
        write(
            "antt-project.json",
            r#"{"name": "all", "mounts": {"app": "app", "other": "other", "base": "base", "far": "far"}}"#,
        );
        write("src/Lib.antt", "");
        write(
            "app/antt-project.json",
            r#"{"name": "app", "src": ".", "mounts": {"base": "../base"}}"#,
        );
        write(
            "other/antt-project.json",
            r#"{"name": "other", "src": ".", "mounts": {"base": "../base"}}"#,
        );
        write("base/antt-project.json", r#"{"name": "base", "src": "."}"#);
        write("far/antt-project.json", r#"{"name": "far", "src": "."}"#);
        write(
            "base/Nat.antt",
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n",
        );
        write("base/Uses.antt", "from Sample.Base use one\n");
        let two = "from base.Nat use ℕ, suc\nfrom Sample.Base use one\n\nabbrev pub two : ℕ\ntwo = suc one\n";
        write("app/Two.antt", two);
        write("app/Private.antt", "from Sample.Own use t\n");
        write("app/Kid.antt", "from Sample.Node.Kid use t\n");
        write("other/Two.antt", two);
        write("far/Away.antt", "");
        write("far/Uses.antt", "from Sample.Base use one\n");
        OnDisk(dir)
    }

    /// The project as the host lists it: with `Sample`, which declares `base`, and `Second`, which declares `Sample` and `base`. Each
    /// library of `declaring` declares `Sample` too.
    fn project(&self, declaring: &[&str]) -> Project {
        let mut project =
            Project::read(&self.0.join("antt-project.json")).expect("the project file");
        let at = |p: &Project, name: &str| p.library(name).expect("a library");
        let (base, sample) = (at(&project, "base"), project.libraries.len());
        for (name, deps) in [("Sample", vec![base]), ("Second", vec![sample, base])] {
            project.libraries.push(Library {
                name: name.into(),
                source: Source::Plugin,
                deps,
            });
        }
        for name in declaring {
            let library = at(&project, name);
            project.libraries[library].deps.push(sample);
        }
        project
    }

    /// The modules `roots`, as a module of the library `library` writes them, checked in a session of that library over the one
    /// cache, with `Sample` saying `says` and the libraries `declaring` declaring it: each module that the session held, and the
    /// plug-ins behind the run, each with its modules.
    fn check_under(
        &self,
        library: &'static str,
        roots: &'static [&'static str],
        says: &'static [Says],
        declaring: &[&str],
    ) -> (Vec<Held>, Vec<crate::plugin::Behind>) {
        let (project, dir) = (self.project(declaring), self.0.join("cache"));
        antt_terms::with_large_stack(move |stack| {
            let own = project.library(library).expect("a library");
            let plugins: Vec<Arc<dyn Plugin>> =
                vec![Stated::new("Sample", says), Stated::new("Second", SECOND)];
            let plugins = Plugins::new(plugins).expect("one for each root");
            let inner = holding(Box::new(ProjectModules::new(project, own)), &[says, SECOND]);
            let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
            // (in a drawn order, so that the checked files are fetched ahead)
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                places: Some(Arc::new(crate::session::Drawn(2, 1))),
                ..CheckOptions::on(stack)
            };
            let roots: Vec<String> = roots.iter().map(|r| r.to_string()).collect();
            let c = check_modules(&roots, &mut resolve, opts).expect("it opens");
            let held = (c.modules.iter())
                .map(|m| {
                    let cached = matches!(m.origin, ModuleOrigin::Artifact { .. });
                    (
                        m.name.clone(),
                        wrong(&c, &m.name),
                        cached,
                        m.library.clone(),
                    )
                })
                .collect();
            (held, c.plugins())
        })
    }

    fn check(&self, library: &'static str, roots: &'static [&'static str]) -> Vec<Held> {
        self.check_under(library, roots, SAMPLE, &["app", "other"])
            .0
    }
}

/// (c) A plug-in's root is a library of the project. A library that declares it names its modules, and one that does not
/// cannot. Its own modules name those of the libraries that it declares, and their own library's, whoever's
/// session it is. One checked file of a module of it serves the sessions of two libraries.
#[test]
fn a_plug_ins_root_is_a_library_with_dependencies() {
    let disk = OnDisk::new("deps");
    let app = disk.check("app", &["Two", "Private", "Kid"]);
    for name in ["base.Nat", "Sample.Own", "Sample.Base", "app.Two"] {
        assert_eq!(of(&app, name).1, "", "{name}");
    }
    assert_eq!(of(&app, "Sample.Base").3.as_deref(), Some("Sample"));
    // (a) the tree holds across libraries, as for files; (d) and so do the `mod` lines of a plug-in's text
    let private = of(&app, "app.Private").1;
    assert!(
        private.contains("is private to `Sample` and the modules below it"),
        "{private}"
    );
    assert_eq!(of(&app, "app.Kid").1, "");
    // (made in `app`'s session, loaded in `other`'s)
    let other = disk.check("other", &["Two"]);
    assert_eq!(of(&other, "other.Two").1, "");
    assert!(!of(&app, "Sample.Base").2 && of(&other, "Sample.Base").2);
    // a library that does not declare the root: one that the root depends on, and one apart
    let base = of(&disk.check("base", &["Uses"]), "base.Uses").1;
    assert!(
        base.contains("`Sample` is a library of this project that itself depends on `base`"),
        "{base}"
    );
    let far = of(&disk.check("far", &["Uses"]), "far.Uses").1;
    assert!(
        far.contains("`Sample` is a library of this project that library `far` does not declare as a dependency"),
        "{far}"
    );
    // the session's own library may be the plug-in's: its modules are then the session's own, and the run still rests on it
    let (own, behind) = disk.check_under(
        "Sample",
        &["Base", "Far", "Back"],
        SAMPLE,
        &["app", "other"],
    );
    assert_eq!(
        of(&own, "Sample.Base"),
        ("Sample.Base".into(), String::new(), true, None)
    );
    let [behind] = &behind[..] else {
        panic!("one plug-in: {behind:?}")
    };
    assert_eq!(behind.root, "Sample");
    assert!(
        behind.modules.contains(&"Sample.Base".to_string()),
        "{behind:?}"
    );
    // what the root does not declare, its modules cannot name: in a text, and in a stated import
    let far = of(&own, "Sample.Far").1;
    assert!(
        far.contains("`far` is no child of the module that writes it and no module that a `use` line of it brings, and it is neither this library's name nor that of a library that it declares as a dependency"),
        "{far}"
    );
    let back = of(&own, "Sample.Back").1;
    assert!(
        back.starts_with("module `app.Two`: ")
            && back.contains("`app` is no child of the module that writes it and no module that a `use` line of it brings, and it is neither this library's name nor that of a library that it declares as a dependency"),
        "{back}"
    );
}

/// (b) under a project: an import that is stated for a module of one root is held to the other root's tree, and to what its own
/// root declares.
#[test]
fn a_stated_import_is_held_to_the_tree_of_another_root() {
    let disk = OnDisk::new("stated");
    let second = disk.check("Second", &["Ok", "Hid"]);
    assert_eq!(of(&second, "Second.Ok").1, "");
    assert_eq!(
        of(&second, "Second.Hid").1,
        format!(
            "module `Sample.Own`: is private to `Sample` and the modules below it: to be named from elsewhere {}",
            given("Sample")
        )
    );
}

/// No checked file outlives what the plug-in states or what the project declares, though no text has moved: who may name what
/// is worked out anew in every run.
#[test]
fn a_checked_file_does_not_outlive_the_tree_or_the_dependencies() {
    const fn with(base: bool, open: bool) -> [(&'static str, bool); 7] {
        let mut children = [("", false); 7];
        let mut k = 0;
        while k < 7 {
            children[k] = CHILDREN[k];
            k += 1;
        }
        (children[0].1, children[5].1) = (base, open);
        children
    }
    const BASE_PRIVATE: &[Says] = &sample(&with(false, true));
    const OPEN_PRIVATE: &[Says] = &sample(&with(true, false));
    const BASE_UNSTATED: &[Says] = &sample(&[("Own", false), ("Open", true), ("Passes", true)]);
    /// (`Sample.Own`, which declares `t`, has a child `t`)
    const A_CHILD_COMES: &[Says] = &{
        let mut says = sample(CHILDREN);
        says[2].1 = Some(&[("t", true)]);
        says
    };
    let disk = OnDisk::new("outlives");
    let both: &[&str] = &["app", "other"];
    let run = |says, declaring: &[&str]| {
        let roots = &["Two", "Sample.Passes", "Sample.Base", "Sample.Own"];
        disk.check_under("app", roots, says, declaring).0
    };
    // (the first state, checked until every module comes from the cache: so each change below meets checked files that are good)
    let warm = || {
        let names = ["app.Two", "Sample.Passes", "Sample.Base", "Sample.Own"];
        for cached in [None, Some(true)] {
            let held = run(SAMPLE, both);
            for name in names {
                let (_, wrong, from_cache, _) = of(&held, name);
                assert_eq!((wrong.as_str(), name), ("", name));
                assert!(cached.is_none_or(|c| c == from_cache), "{name}: {held:?}");
            }
        }
    };
    warm();
    let why = of(&run(BASE_PRIVATE, both), "app.Two").1;
    assert!(
        why.contains("module `Sample.Base`: is private to `Sample`"),
        "{why}"
    );
    warm();
    let why = of(&run(BASE_UNSTATED, both), "app.Two").1;
    assert!(
        why.contains("module `Sample.Base`: `Sample` has no such child"),
        "{why}"
    );
    warm();
    let why = of(&run(SAMPLE, &["other"]), "app.Two").1;
    assert!(
        why.contains("library `app` does not declare as a dependency"),
        "{why}"
    );
    warm();
    let why = of(&run(OPEN_PRIVATE, both), "Sample.Passes").1;
    assert!(why.contains("so `pub use` cannot pass it on"), "{why}");
    warm();
    let why = of(&run(A_CHILD_COMES, both), "Sample.Own").1;
    assert!(why.contains("a child module of that name"), "{why}");
    warm();
}

/// A module whose children are given is loaded from the cache like any other, though it brings a child of its own in under the child's
/// own name: that row is no clash with the child ([`crate::artifact::Stated::row_spellings`]).
#[test]
fn a_module_that_passes_on_a_given_child_is_loaded_from_the_cache() {
    const HOLDS: &[Says] = &[
        ("Sample", Some(&[("Holds", true)]), Nothing),
        (
            "Sample.Holds",
            Some(&[("Kid", true)]),
            Text("pub use Sample.Holds.Kid\n"),
        ),
        ("Sample.Holds.Kid", Some(&[]), Text(T)),
    ];
    let disk = OnDisk::new("passes-on-a-child");
    for cached in [false, true] {
        let held = (disk.check_under("app", &["Sample.Holds"], HOLDS, &["app", "other"])).0;
        for name in ["Sample.Holds", "Sample.Holds.Kid"] {
            let (_, wrong, from_cache, _) = of(&held, name);
            assert_eq!(
                (wrong.as_str(), from_cache),
                ("", cached),
                "{name}: {held:?}"
            );
        }
    }
}

/// Over a project's files, a text that the host forgot to hold is told as that. The files' resolver would say that no plug-in is
/// registered for the library, which is untrue here, and is left out.
#[test]
fn a_text_that_is_not_held_over_a_project_is_told_as_that() {
    let disk = OnDisk::new("not-held");
    let project = disk.project(&["app", "other"]);
    let own = project.library("app").expect("a library");
    let plugins: Vec<Arc<dyn Plugin>> =
        vec![Stated::new("Sample", SAMPLE), Stated::new("Second", SECOND)];
    let plugins = Plugins::new(plugins).expect("one for each root");
    let inner = Box::new(ProjectModules::new(project, own));
    let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
    assert_eq!(
        resolve.read("Sample.Open").expect_err("nobody holds it"),
        "its plug-in (a plug-in that states a tree) does not build it, and the host's resolver has no text for it: the host is to hold the text in the resolver inside `WithPlugins` (`session::HeldTexts`), or the plug-in is to build the module"
    );
    assert!(resolve.wants_its_text("Sample.Open"));
}

/// What a host gets wrong when it registers a plug-in over a project, and what is said where the project lists a plug-in's
/// library and no plug-in is registered for it.
#[test]
fn a_root_that_the_project_does_not_list_is_refused() {
    let disk = OnDisk::new("listed");
    let project = || disk.project(&["app"]);
    let register = |root: &'static str| {
        let plugins = Plugins::new(vec![Stated::new(root, SAMPLE)]).expect("one");
        WithPlugins::new(Box::new(ProjectModules::new(project(), 0)), plugins).err()
    };
    assert_eq!(register("Sample"), None);
    let unlisted = register("Elsewhere").expect("refused");
    assert!(
        unlisted.contains("the project lists no library of that name"),
        "{unlisted}"
    );
    let files = register("base").expect("refused");
    assert!(
        files.contains("the project lists library `base` with the folder"),
        "{files}"
    );
    // (the files' resolver by itself)
    let app = project().library("app").expect("a library");
    let mut alone = ProjectModules::new(project(), app);
    let name = alone
        .resolve(None, "Sample.Base")
        .expect("`app` declares it");
    let why = alone.read(&name).expect_err("no plug-in");
    assert!(
        why.contains("the modules of library `Sample` are made by a plug-in, and none is registered for `Sample` here"),
        "{why}"
    );
    // a module of `app` may be spelled like the plug-in's root, as like any other library that `app` declares
    let alike = crate::project::ModuleRef {
        library: app,
        name: "Sample.Base".into(),
    };
    assert_eq!(project().usable_module(&alike), Ok(()));
    // no file is a module of such a library
    assert_eq!(project().module_of(std::path::Path::new("/X.antt")), None);
}

/// What is told of the refusal of an import that stopped a module: antt's words for what was found; the refusal as data; the report's key for it; and the lines as spelled
/// by a front end that writes only the kind and the whole path.
type Refused = (
    String,
    Option<crate::message::ImportRefused>,
    serde_json::Value,
    String,
);

fn refused(c: &LibraryChecked, name: &str) -> Refused {
    use crate::message::Part;
    let m = (c.module(name)).unwrap_or_else(|| panic!("{name} is reported"));
    let e = (m.stopped.as_ref()).unwrap_or_else(|| panic!("{name} stopped"));
    let data = e.message.found().iter().find_map(|part| match part {
        Part::ImportRefused(refused) => Some((**refused).clone()),
        _ => None,
    });
    let mut o = serde_json::json!({});
    crate::report::terms_json(&mut o, &e.message);
    let theirs = |part: &Part| match part {
        Part::ImportRefused(refused) => {
            let module = refused.why.module().unwrap_or_default();
            Some(format!("<{} {module}>", refused.why.name()))
        }
        _ => None,
    };
    assert_eq!(e.lines_spelling(0, &|_| None), e.lines(0), "{name}");
    (
        e.message.finding(),
        data,
        o["import_refused"].take(),
        e.lines_spelling(0, &theirs).join("\n"),
    )
}

/// The refusal of an import is a part of the message, as data: which kind of reason it has, with the paths whole. antt's words are what they were, the report
/// lists the data, and a front end spells the sentence its own way. Here: over modules in memory, beside the plug-in `P`.
#[test]
fn the_refusal_of_an_import_is_data() {
    use crate::message::{ImportRefused, StoppedBy, WhyNot};
    use serde_json::json;
    let said = checked_and_told(
        &[("P", P)],
        &[
            ("M2", "from P.Hid use t\n"),
            ("M5", "from P.Nope use t\n"),
            ("M4", "from P.Loose use t\n"),
            ("M6", "from P.A.Nope use syntax ⟦◌⟧\n"),
            ("M7", "pub from P.A use nothing\n"),
            ("M8", "from Q.M use syntax ⟦◌⟧\n"),
            ("M11", "from Q.M use syntax ⟦◌⟧\n\nt : Type 1\nt = ⟦ x ⟧\n"),
            ("M9", "from M2 use t\n"),
            ("M12", "from M9 use t\n"),
            ("C1", "from C2 use t\n"),
            ("C2", "from C1 use t\n"),
            ("L", "mod Hid\n"),
            ("L.Hid", T),
            ("M10", "from L.Hid use t\n"),
        ],
        &[
            "M2", "M5", "M4", "M6", "M7", "M8", "M11", "M9", "M12", "C1", "C2", "M10", "P.Passes",
        ],
        refused,
    );
    let s = str::to_string;
    let of = |written: &str, from: &str, why: WhyNot| {
        Some(ImportRefused {
            mounts: Default::default(),
            written: s(written),
            from: Some(s(from)),
            why,
        })
    };
    let private = format!(
        "module `P.Hid`: is private to `P` and the modules below it: to be named from `M2` {}",
        given("P")
    );
    // Holds row `k`'s bottom to the module `began` and to the error of row `its`.
    let bottom = |k: usize, began: &str, its: usize| {
        let Some(WhyNot::Stopped { bottom, .. }) = said[k].1.as_ref().map(|r| &r.why) else {
            panic!("no stopped import: {:?}", said[k])
        };
        assert_eq!(bottom.module(), began);
        assert_eq!(
            bottom.error().kind,
            crate::elab::error::ElabErrorKind::Scope
        );
        let its_own = said[its].1.clone().expect("it has the data");
        assert_eq!(
            bottom.error().message.found(),
            [crate::message::Part::ImportRefused(Box::new(its_own))]
        );
        std::sync::Arc::clone(bottom)
    };
    let rows = [
        // a child that the host gives and does not mark `pub`
        (
            private.clone(),
            of(
                "P.Hid",
                "M2",
                WhyNot::Private {
                    parent: s("P"),
                    child: s("Hid"),
                    named_from: Some(s("M2")),
                    children_given: true,
                },
            ),
            json!({"written": "P.Hid", "from": "M2", "why": "private", "module": "P.Hid", "parent": "P", "child": "Hid", "children_given": true}),
            s("<private P.Hid>"),
        ),
        // the plug-in's own words, apart from the sentence around them
        (
            s(
                "module `P.Nope`: the plug-in makes no `P.Nope`; nor is `Nope` a name of module `P`, which has no text: the plug-in makes no `P`",
            ),
            of(
                "P.Nope",
                "M5",
                WhyNot::NeitherChildNorName {
                    parent: s("P"),
                    child: s("Nope"),
                    of_the_child: Some(s("the plug-in makes no `P.Nope`")),
                    of_the_parent: s("the plug-in makes no `P`"),
                },
            ),
            json!({"written": "P.Nope", "from": "M5", "why": "neither-child-nor-name", "module": "P.Nope", "parent": "P", "child": "Nope", "of_the_child": "the plug-in makes no `P.Nope`", "of_the_parent": "the plug-in makes no `P`"}),
            s("<neither-child-nor-name P.Nope>"),
        ),
        // (a module that the plug-in makes and that no parent states)
        (
            s(
                "module `P.Loose`: `P` has no such child; nor is `Loose` a name of module `P`, which has no text: the plug-in makes no `P`",
            ),
            of(
                "P.Loose",
                "M4",
                WhyNot::NeitherChildNorName {
                    parent: s("P"),
                    child: s("Loose"),
                    of_the_child: None,
                    of_the_parent: s("the plug-in makes no `P`"),
                },
            ),
            json!({"written": "P.Loose", "from": "M4", "why": "neither-child-nor-name", "module": "P.Loose", "parent": "P", "child": "Loose", "of_the_parent": "the plug-in makes no `P`"}),
            s("<neither-child-nor-name P.Loose>"),
        ),
        (
            s(
                "module `P.A.Nope`: module `P.A` has no child `Nope`, and only a module has syntax to give",
            ),
            of(
                "P.A.Nope",
                "M6",
                WhyNot::NoChildToGiveSyntax {
                    parent: s("P.A"),
                    child: s("Nope"),
                },
            ),
            json!({"written": "P.A.Nope", "from": "M6", "why": "no-child-to-give-syntax", "module": "P.A.Nope", "parent": "P.A", "child": "Nope"}),
            s("<no-child-to-give-syntax P.A.Nope>"),
        ),
        (
            s("module `P.A` has no `nothing` that can be named from here"),
            of(
                "P.A",
                "M7",
                WhyNot::NoSuchName {
                    module: s("P.A"),
                    name: s("nothing"),
                },
            ),
            json!({"written": "P.A", "from": "M7", "why": "no-such-name", "module": "P.A", "name": "nothing"}),
            s("<no-such-name P.A>"),
        ),
        (
            crate::plugin::not_registered("Q.M").words(),
            of("Q.M", "M8", WhyNot::NoPlugin { root: s("Q") }),
            json!({"written": "Q.M", "from": "M8", "why": "no-plugin", "root": "Q"}),
            s("<no-plugin >"),
        ),
        // (where the text uses the syntax, the lexer refuses first, in the same words. It is not told which module it reads)
        (
            crate::plugin::not_registered("Q.M").words(),
            Some(crate::plugin::not_registered("Q.M")),
            json!({"written": "Q.M", "why": "no-plugin", "root": "Q"}),
            s("<no-plugin >"),
        ),
        // an import that was itself stopped: its own report has the error
        (
            format!("module `M2`: has errors ({private})"),
            of(
                "M2",
                "M9",
                WhyNot::Stopped {
                    module: s("M2"),
                    by: StoppedBy::Errors,
                    bottom: bottom(7, "M2", 0),
                },
            ),
            json!({"written": "M2", "from": "M9", "why": "stopped", "module": "M2", "by": "errors", "bottom": {"module": "M2", "kind": "Scope"}}),
            s("<stopped M2>"),
        ),
        // and one that stopped at such an import: it names where it began, and that error once
        (
            format!("module `M9`: rests on module `M2`, which has errors ({private})"),
            of(
                "M9",
                "M12",
                WhyNot::Stopped {
                    module: s("M9"),
                    by: StoppedBy::Errors,
                    bottom: bottom(8, "M2", 0),
                },
            ),
            json!({"written": "M9", "from": "M12", "why": "stopped", "module": "M9", "by": "errors", "bottom": {"module": "M2", "kind": "Scope"}}),
            s("<stopped M9>"),
        ),
        (
            s("module `C2`: has errors (module `C1`: import cycle: C1 → C2 → C1)"),
            of(
                "C2",
                "C1",
                WhyNot::Stopped {
                    module: s("C2"),
                    by: StoppedBy::Errors,
                    bottom: bottom(9, "C2", 10),
                },
            ),
            json!({"written": "C2", "from": "C1", "why": "stopped", "module": "C2", "by": "errors", "bottom": {"module": "C2", "kind": "Scope"}}),
            s("<stopped C2>"),
        ),
        (
            s("module `C1`: import cycle: C1 → C2 → C1"),
            of(
                "C1",
                "C2",
                WhyNot::Cycle {
                    module: s("C1"),
                    words: s("import cycle: C1 → C2 → C1"),
                    on: vec![s("C1"), s("C2")],
                    may_lack_a_mod_line: false,
                },
            ),
            json!({"written": "C1", "from": "C2", "why": "cycle", "module": "C1", "words": "import cycle: C1 → C2 → C1", "on": ["C1", "C2"]}),
            s("<cycle C1>"),
        ),
        // a `mod` line that is not marked `pub`
        (
            s(
                "module `L.Hid`: is private to `L` and the modules below it: to be named from `M10` it wants `pub mod Hid` in `L`",
            ),
            of(
                "L.Hid",
                "M10",
                WhyNot::Private {
                    parent: s("L"),
                    child: s("Hid"),
                    named_from: Some(s("M10")),
                    children_given: false,
                },
            ),
            json!({"written": "L.Hid", "from": "M10", "why": "private", "module": "L.Hid", "parent": "L", "child": "Hid", "children_given": false}),
            s("<private L.Hid>"),
        ),
        (
            s(
                "module `P.Hid` is private to `P` and the modules below it, so `pub use` cannot pass it on: it wants `pub mod Hid` in `P`, or `use` here without `pub`",
            ),
            of(
                "P.Hid",
                "P.Passes",
                WhyNot::NotPassedOn {
                    module: s("P.Hid"),
                    parent: s("P"),
                    child: s("Hid"),
                },
            ),
            json!({"written": "P.Hid", "from": "P.Passes", "why": "not-passed-on", "module": "P.Hid", "parent": "P", "child": "Hid"}),
            s("<not-passed-on P.Hid>"),
        ),
    ];
    assert_eq!(said.len(), rows.len());
    for (said, row) in said.into_iter().zip(rows) {
        assert_eq!(said, row);
    }
}

/// The modules `roots`, by their whole names, checked in a session of the library `own` of a project whose libraries are all plug-ins': each is given by its root, the roots that it
/// declares as dependencies, and what it says. With what `told` tells of each.
fn checked_over_libraries<T: Send + 'static>(
    libraries: &'static [(&'static str, &'static [&'static str], &'static [Says])],
    own: &'static str,
    roots: &'static [&'static str],
    told: fn(&LibraryChecked, &str) -> T,
) -> Vec<T> {
    antt_terms::with_large_stack(move |stack| {
        let at = |name: &str| {
            let found = libraries.iter().position(|(root, ..)| *root == name);
            found.expect("a library")
        };
        let project = Project {
            file: "/nowhere/antt-project.json".into(),
            libraries: (libraries.iter())
                .map(|(root, deps, _)| Library {
                    name: root.to_string(),
                    source: Source::Plugin,
                    deps: deps.iter().map(|dep| at(dep)).collect(),
                })
                .collect(),
            native_extensions: Vec::new(),
            axioms: Vec::new(),
            mounts: Vec::new(),
            unread: Vec::new(),
        };
        let plugins = (libraries.iter())
            .map(|(root, _, says)| Stated::new(root, says) as Arc<dyn Plugin>)
            .collect();
        let said: Vec<&[Says]> = libraries.iter().map(|(.., says)| *says).collect();
        let inner = holding(Box::new(ProjectModules::new(project, at(own))), &said);
        let plugins = Plugins::new(plugins).expect("one for each root");
        let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
        let names: Vec<String> = roots.iter().map(|r| r.to_string()).collect();
        let c = check_modules(&names, &mut resolve, CheckOptions::on(stack)).expect("it opens");
        roots.iter().map(|root| told(&c, root)).collect()
    })
}

/// [`the_refusal_of_an_import_is_data`] for what only a project's libraries draw, and for imports that a plug-in states. `Top` declares `Mid`, which declares `Low`: so `Top` reaches
/// `Low` and does not declare it.
#[test]
fn the_refusal_of_an_import_across_libraries_is_data() {
    use crate::message::WhyNot;
    const LOW: &[Says] = &[
        ("Low", Some(&[("A", true)]), Nothing),
        ("Low.A", Some(&[]), Text(T)),
    ];
    const MID: &[Says] = &[
        (
            "Mid",
            Some(&[("B", true), ("Hid", false), ("Gone", true)]),
            Nothing,
        ),
        ("Mid.B", Some(&[]), Text("from Low.A use t\n")),
        ("Mid.Hid", Some(&[]), Text(T)),
        ("Mid.Loose", Some(&[]), Text(T)),
    ];
    const TOP: &[Says] = &[
        (
            "Top",
            Some(&[
                ("Reaches", true),
                ("Nowhere", true),
                ("Gone", true),
                ("StatesHid", true),
                ("StatesLoose", true),
                ("StatesLow", true),
                ("Short", true),
                ("ShortBehindPackage", true),
                ("StatesShort", true),
                ("Covered", true),
            ]),
            Nothing,
        ),
        ("Top.Reaches", Some(&[]), Text("from Low.A use t\n")),
        ("Top.Nowhere", Some(&[]), Text("from Elsewhere.A use t\n")),
        ("Top.Gone", Some(&[]), Text("from Mid.Gone use t\n")),
        ("Top.StatesHid", Some(&[]), Built(&["Mid.Hid"])),
        ("Top.StatesLoose", Some(&[]), Built(&["Mid.Loose"])),
        ("Top.StatesLow", Some(&[]), Built(&["Low.A"])),
        ("Top.Short", Some(&[]), Text("from Gone use t\n")),
        (
            "Top.ShortBehindPackage",
            Some(&[]),
            Text("from package.Gone use t\n"),
        ),
        ("Top.StatesShort", Some(&[]), Built(&["Reaches"])),
        // (a child that is given, and spelled like the library)
        (
            "Top.Covered",
            Some(&[("Top", true)]),
            Text("from Gone use t\n"),
        ),
    ];
    let said = checked_over_libraries(
        &[
            ("Low", &[], LOW),
            ("Mid", &["Low"], MID),
            ("Top", &["Mid"], TOP),
        ],
        "Top",
        &[
            "Top.Reaches",
            "Top.Nowhere",
            "Top.Gone",
            "Top.StatesHid",
            "Top.StatesLoose",
            "Top.StatesLow",
            "Top.Short",
            "Top.ShortBehindPackage",
            "Top.StatesShort",
            "Top.Covered",
        ],
        refused,
    );
    let s = str::to_string;
    let data = |k: usize| {
        let (words, data, ..) = &said[k];
        let data = data.clone().unwrap_or_else(|| panic!("no data: {words}"));
        assert_eq!(*words, data.words());
        (data.written, data.from, data.why)
    };
    // a library that is reached and not declared is told as one that is not reached: as data, which a host puts in its own words
    let (written, from, why) = data(0);
    assert_eq!((&*written, from.as_deref()), ("Low", Some("Top.Reaches")));
    assert_eq!(
        why,
        WhyNot::NoSuchBeginning {
            first: s("Low"),
            library: s("Top"),
            children_given: true,
            behind_package: false,
        }
    );
    assert_eq!(said[0].2["why"], "no-such-beginning");
    let (written, _, why) = data(1);
    assert_eq!(written, "Elsewhere");
    assert_eq!(
        why,
        WhyNot::NoSuchBeginning {
            first: s("Elsewhere"),
            library: s("Top"),
            children_given: true,
            behind_package: false,
        }
    );
    assert_eq!(
        said[1].0,
        "module `Elsewhere`: not found: `Elsewhere` is no child of the module that writes it and no module that a `use` line of it brings, and it is neither this library's name nor that of a library that it declares as a dependency"
    );
    // a child that is stated and that the plug-in does not make: the plug-in's words, whole and alone, with the module's whole name
    let (written, _, why) = data(2);
    assert_eq!(written, "Mid.Gone");
    assert_eq!(
        why,
        WhyNot::InWords {
            module: Some(s("Mid.Gone")),
            words: s("the plug-in makes no `Mid.Gone`"),
            goes_on: false,
        }
    );
    // imports that a plug-in states: the words leave the importer out, and the data has it
    let (written, from, why) = data(3);
    assert_eq!(
        (&*written, from.as_deref()),
        ("Mid.Hid", Some("Top.StatesHid"))
    );
    assert_eq!(
        why,
        WhyNot::Private {
            parent: s("Mid"),
            child: s("Hid"),
            named_from: None,
            children_given: true,
        }
    );
    assert_eq!(
        said[3].0,
        format!(
            "module `Mid.Hid`: is private to `Mid` and the modules below it: to be named from elsewhere {}",
            given("Mid")
        )
    );
    assert_eq!(
        data(4).2,
        WhyNot::NoSuchChild {
            parent: s("Mid"),
            child: s("Loose"),
            children_given: true,
        }
    );
    assert_eq!(
        said[4].0,
        format!(
            "module `Mid.Loose`: module `Mid` has no child `Loose`, so it is no module: {}",
            given("Mid")
        )
    );
    // (stated whole, so the whole path is what was written; and told as the written line of `Top.Reaches` is)
    let (written, _, why) = data(5);
    assert_eq!(written, "Low.A");
    assert_eq!(why, WhyNot::no_such_beginning("Low", "Top", true));
    // a module at the top of the importer's own library, by a line that is written and by an import that is stated
    use crate::message::PathCame;
    let (written, from, why) = data(6);
    assert_eq!((&*written, from.as_deref()), ("Gone", Some("Top.Short")));
    assert_eq!(why, WhyNot::at_the_top("Gone", "Top", PathCame::Plain));
    assert_eq!(why.module().as_deref(), Some("Top.Gone"));
    assert_eq!(
        (
            &said[6].2["why"],
            &said[6].2["first"],
            &said[6].2["library"],
            &said[6].2["came"],
            // (the module as the line names it, as in every refusal of an import)
            &said[6].2["written"]
        ),
        (
            &"at-the-top".into(),
            &"Gone".into(),
            &"Top".into(),
            &"plain".into(),
            &"Gone".into()
        )
    );
    assert_eq!(
        said[6].0,
        "module `Gone`: `Gone` is a module at the top of the library `Top`, and is not in scope here: a path's first name is read among this module's own `mod` children and what its `use` lines bring, and then among the libraries. From here it is `Top.Gone`"
    );
    let (written, _, why) = data(7);
    assert_eq!(written, "Gone");
    assert_eq!(
        why,
        WhyNot::at_the_top("Gone", "Top", PathCame::BehindPackage)
    );
    assert_eq!(said[7].2["came"], "behind-package");
    let (written, _, why) = data(8);
    assert_eq!(written, "Reaches");
    assert_eq!(why, WhyNot::at_the_top("Reaches", "Top", PathCame::AsData));
    assert_eq!(said[8].2["came"], "as-data");
    assert_eq!(
        said[8].0,
        "module `Reaches`: a path that is handed over as data begins at the libraries, and `Reaches` is none that `Top` may name: its own name, or a library that it declares as a dependency. The module `Reaches` of `Top` itself is `Top.Reaches`"
    );
    // what it says to write is spelled for the text: a given child covers the library's name there
    let (_, _, why) = data(9);
    assert!(
        matches!(
            why,
            WhyNot::AtTheTop {
                behind_package: true,
                ..
            }
        ),
        "{why:?}"
    );
    assert_eq!(said[9].2["behind_package"], true);
    assert!(
        said[9].0.ends_with("From here it is `package.Top.Gone`"),
        "{}",
        said[9].0
    );
    assert_eq!(said[6].2["behind_package"], false);
}

/// How a reason joins a module's name ([`crate::message::WhyNot::goes_on`]) is what its first word says: "is …", "has …" and "not found …" finish a sentence that the name begins, and all else
/// stands after a colon. So the scope checker told it before the reasons were data, and so each sentence still reads. And the words are the finding and then the
/// remedy.
#[test]
fn a_reason_joins_a_modules_name_as_its_first_word_says() {
    use crate::message::{StoppedBy, WhyNot};
    let s = str::to_string;
    let in_words = |words: &str| WhyNot::in_the_words_of_a_resolver(Some("L.M"), s(words));
    let neither = |of_the_child: Option<&str>| WhyNot::NeitherChildNorName {
        parent: s("L"),
        child: s("M"),
        of_the_child: of_the_child.map(s),
        of_the_parent: s("it has no file"),
    };
    let began_in = |module: &str| {
        let (kind, at) = (
            crate::elab::error::ElabErrorKind::Parse,
            crate::span::Span::default(),
        );
        let slip = crate::elab::error::ElabError::new(kind, at, "a slip");
        std::sync::Arc::new(crate::message::Bottom::new(module, &slip))
    };
    let stopped = |by| WhyNot::Stopped {
        module: s("L.M"),
        by,
        bottom: began_in("L.M"),
    };
    let rests = |by| WhyNot::Stopped {
        module: s("L.M"),
        by,
        bottom: began_in("L.Low"),
    };
    let (parent, child) = (s("L"), s("M"));
    let rows = [
        (
            WhyNot::Private {
                parent: parent.clone(),
                child: child.clone(),
                named_from: None,
                children_given: false,
            },
            "module `L.M` is private to `L` and the modules below it: to be named from elsewhere it wants `pub mod M` in `L`",
        ),
        (
            WhyNot::NoSuchChild {
                parent: parent.clone(),
                child: child.clone(),
                children_given: false,
            },
            "module `L.M`: no `mod` line names it, so it is no module: it wants `pub mod M` in `L`",
        ),
        (
            WhyNot::NoSuchBeginning {
                first: s("L"),
                library: s("app"),
                children_given: false,
                behind_package: false,
            },
            "module `L.M` not found: `L` is no child of the module that writes it and no module that a `use` line of it brings, and it is neither this library's name nor that of a library that it declares as a dependency",
        ),
        (
            WhyNot::NotUsable { why: s("a reason") },
            "module `L.M` is not a usable module — a reason",
        ),
        (
            neither(None),
            "module `L.M`: `L` has no such child; nor is `M` a name of module `L`, which has no text: it has no file",
        ),
        (
            neither(Some("not found (nowhere)")),
            "module `L.M` not found (nowhere); nor is `M` a name of module `L`, which has no text: it has no file",
        ),
        (
            WhyNot::NoChildToGiveSyntax {
                parent: parent.clone(),
                child: child.clone(),
            },
            "module `L.M`: module `L` has no child `M`, and only a module has syntax to give",
        ),
        (
            WhyNot::Cycle {
                module: s("L.M"),
                words: s("import cycle: L.M → L.M"),
                on: vec![s("L.M")],
                may_lack_a_mod_line: true,
            },
            "module `L.M`: import cycle: L.M → L.M: the path leads back to the module that writes it. If it names a child, add that child's `mod` line to that module's header; the module's own items need no `use` line",
        ),
        (
            WhyNot::AtALimit {
                module: s("L.M"),
                limit: crate::elab::error::Limit::Stack,
                words: s("the chain is too long"),
            },
            "module `L.M`: the chain is too long",
        ),
        (
            stopped(StoppedBy::Errors),
            "module `L.M` has errors (a slip)",
        ),
        (
            stopped(StoppedBy::ALimit),
            "module `L.M`: could not be checked, because a limit was met (a slip)",
        ),
        (
            stopped(StoppedBy::ABug),
            "module `L.M`: could not be checked, because of a bug in antt (a slip)",
        ),
        (
            rests(StoppedBy::Errors),
            "module `L.M`: rests on module `L.Low`, which has errors (a slip)",
        ),
        (
            rests(StoppedBy::ALimit),
            "module `L.M`: rests on module `L.Low`, which could not be checked, because a limit was met (a slip)",
        ),
        (
            rests(StoppedBy::ABug),
            "module `L.M`: rests on module `L.Low`, which could not be checked, because of a bug in antt (a slip)",
        ),
        (
            WhyNot::NoSuchName {
                module: s("L.M"),
                name: s("x"),
            },
            "module `L.M` has no `x` that can be named from here",
        ),
        (
            WhyNot::NotPassedOn {
                module: s("L.M"),
                parent,
                child,
            },
            "module `L.M` is private to `L` and the modules below it, so `pub use` cannot pass it on: it wants `pub mod M` in `L`, or `use` here without `pub`",
        ),
        (in_words("is odd"), "module `L.M` is odd"),
        (in_words("has gone"), "module `L.M` has gone"),
        (
            in_words("not found (nowhere)"),
            "module `L.M` not found (nowhere)",
        ),
        (in_words("it has no file"), "module `L.M`: it has no file"),
        (in_words("island"), "module `L.M`: island"),
    ];
    for (why, said) in rows {
        assert_eq!(why.said_of("L.M"), said);
        let words = why.words();
        let by_the_first_word = ["is ", "has ", "not found"]
            .iter()
            .any(|verb| words.starts_with(verb));
        assert_eq!(why.goes_on(), by_the_first_word, "{words}");
        assert!(words.starts_with(&why.finding()), "{words}");
        let remedy = why.remedy().unwrap_or_default();
        assert!(words.ends_with(&remedy), "{words}");
        assert_eq!(remedy.is_empty(), words == why.finding(), "{words}");
    }
    // what stopped the module, in the report
    for (by, named) in [
        (StoppedBy::Errors, "errors"),
        (StoppedBy::ALimit, "limit"),
        (StoppedBy::ABug, "bug"),
    ] {
        let refused = crate::message::ImportRefused {
            mounts: Default::default(),
            written: s("L.M"),
            from: None,
            why: stopped(by),
        };
        let mut o = serde_json::json!({});
        crate::report::terms_json(&mut o, &refused.into());
        assert_eq!(
            o["import_refused"],
            serde_json::json!({"written": "L.M", "why": "stopped", "module": "L.M", "by": named, "bottom": {"module": "L.M", "kind": "Parse"}})
        );
    }
    // and a limit that the loader met
    let refused = crate::message::ImportRefused {
        mounts: Default::default(),
        written: s("M"),
        from: Some(s("L.App")),
        why: WhyNot::AtALimit {
            module: s("L.M"),
            limit: crate::elab::error::Limit::Stack,
            words: s("the chain is too long"),
        },
    };
    let mut o = serde_json::json!({});
    crate::report::terms_json(&mut o, &refused.into());
    assert_eq!(
        o["import_refused"],
        serde_json::json!({"written": "M", "from": "L.App", "why": "limit", "module": "L.M", "limit": "stack", "words": "the chain is too long"})
    );
    // the one remedy that stands after a semicolon
    let none = crate::plugin::not_registered("Q.M");
    assert_eq!(
        none.finding(),
        "module `Q.M`: this import brings syntax, which only a plug-in's module exports, and no plug-in is registered for `Q` here"
    );
    assert_eq!(
        none.words(),
        format!(
            "{}; check or format this file with the program that embeds antt together with that plug-in (antt's docs/surface-syntax.md, on imported syntax)",
            none.finding()
        )
    );
    assert!(!none.why.goes_on());
}

/// What a host could call before the reasons were data it calls as before, and is lent antt's words: [`Modules::resolve`], `Entry::import` and `Entry::imports`, and
/// `Scoper::with_modules` over an `Available` of words. The data comes by new methods beside them, and says the same.
#[test]
fn the_old_methods_lend_words_and_the_new_ones_the_data() {
    use crate::message::WhyNot;
    use crate::session::entry::{Entry, ImportLine};
    let s = str::to_string;
    type Line = (Result<(), String>, Option<WhyNot>);
    let lines: Vec<Line> = antt_terms::with_large_stack(move |stack| {
        let files = [
            ("L", "pub mod Open\nmod Hidden\n"),
            ("L.Open", ""),
            ("L.Hidden", ""),
            ("L.Loose", ""),
        ]
        .map(|(n, s)| (n.to_string(), s.to_string()));
        let named = ["L.Open", "L.Hidden", "L.Loose", "L.Nope"];
        let lines = named.map(|module| ImportLine {
            module: module.to_string(),
            at: crate::span::Span::default(),
        });
        let mut resolve = MemoryModules(Map::from_iter(files));
        let opened = Entry::open("Host", &lines, &mut resolve, CheckOptions::on(stack));
        let opened = opened.unwrap_or_else(|_| panic!("the session opens"));
        let all: Vec<Result<(), String>> = (opened.imports().iter())
            .map(|(_, found)| found.as_ref().map(|_| ()).map_err(String::clone))
            .collect();
        (named.iter().zip(all))
            .map(|(module, of_all)| {
                let one = opened.import(module).expect("a line");
                assert_eq!(one.as_ref().map(|_| ()).map_err(String::clone), of_all);
                (of_all, opened.refused(module).cloned())
            })
            .collect()
    });
    let hidden = WhyNot::Private {
        parent: s("L"),
        child: s("Hidden"),
        named_from: None,
        children_given: false,
    };
    let loose = WhyNot::NoSuchChild {
        parent: s("L"),
        child: s("Loose"),
        children_given: false,
    };
    let nope = WhyNot::InWords {
        module: Some(s("L.Nope")),
        words: s("not found (no module `L.Nope` in this library)"),
        goes_on: true,
    };
    assert_eq!(
        lines,
        [
            (Ok(()), None),
            (
                Err(s(
                    "is private to `L` and the modules below it: to be named from elsewhere it wants `pub mod Hidden` in `L`"
                )),
                Some(hidden)
            ),
            (
                Err(s(
                    "no `mod` line names it, so it is no module: it wants `pub mod Loose` in `L`"
                )),
                Some(loose)
            ),
            (
                Err(s("not found (no module `L.Nope` in this library)")),
                Some(nope)
            ),
        ]
    );
    for (words, why) in &lines {
        assert_eq!(words.clone().err(), why.as_ref().map(WhyNot::words));
    }
    // a resolver: one that tells its reasons apart, through two that wrap it; and one that has `resolve` alone
    let project = Project {
        file: "/nowhere/antt-project.json".into(),
        libraries: [("Low", vec![]), ("Mid", vec![0]), ("Top", vec![1])]
            .map(|(name, deps)| Library {
                name: name.into(),
                source: Source::Plugin,
                deps,
            })
            .into(),
        native_extensions: Vec::new(),
        axioms: Vec::new(),
        mounts: Vec::new(),
        unread: Vec::new(),
    };
    let says: &'static [Says] = &[];
    let plugins = ["Low", "Mid", "Top"].map(|root| Stated::new(root, says) as Arc<dyn Plugin>);
    let plugins = Plugins::new(plugins.into()).expect("one for each root");
    let inner = holding(Box::new(ProjectModules::new(project, 2)), &[]);
    let mut wrapped = WithPlugins::new(inner, plugins).expect("each root is a library");
    let why = (wrapped.resolve_or_why(Some("Top.M"), "Low.A")).expect_err("reached, not declared");
    assert_eq!(why, WhyNot::no_such_beginning("Low", "Top", false));
    assert_eq!(wrapped.resolve(Some("Top.M"), "Low.A"), Err(why.words()));
    // (Only a root of the session is read as a module at the top of the session's own library.)
    let short = wrapped.resolve_or_why(Some("Top.M"), "M");
    assert_eq!(short, Err(WhyNot::no_such_beginning("M", "Top", false)));
    assert_eq!(wrapped.resolve_or_why(None, "M"), Ok(s("Top.M")));
    assert_eq!(wrapped.resolve_or_why(None, "Top.M"), Ok(s("Top.M")));
    let mut plain = MemoryModules(Map::default());
    let words = plain.resolve(None, "a..b").expect_err("an empty segment");
    assert_eq!(
        plain.resolve_or_why(None, "a..b"),
        Err(WhyNot::InWords {
            module: None,
            words,
            goes_on: false,
        })
    );
    // words from outside join a module's name by their first word, through either of the two ways in
    struct Odd;
    impl Modules for Odd {
        fn resolve(&mut self, _: Option<&str>, _: &str) -> Result<String, String> {
            Err("is odd".to_string())
        }
        fn read(&mut self, _: &str) -> Result<crate::session::ModuleText, String> {
            unreachable!("nothing is named")
        }
    }
    let why = Odd
        .resolve_or_why(None, "L.Kid")
        .expect_err("it always refuses");
    assert_eq!(why.said_of("L.Kid"), "module `L.Kid` is odd");
    let available = crate::scope::Available::from_iter([(s("L.Kid"), Err(s("is odd")))]);
    let loaded = crate::scope::with_reasons_in_words(&available);
    let why = loaded["L.Kid"].as_ref().expect_err("it has a reason");
    assert_eq!(why.said_of("L.Kid"), "module `L.Kid` is odd");
    // the module that a plug-in's `use` line leads to joins the imports that are lent in words
    const MID: &[Says] = &[
        ("Mid", Some(&[("B", true)]), Nothing),
        ("Mid.B", Some(&[]), Text(T)),
    ];
    const TOP: &[Says] = &[
        ("Top", Some(&[("U", true)]), Nothing),
        ("Top.U", Some(&[]), Uses(&["Mid.B.t"])),
    ];
    let lent = checked_over_libraries(
        &[("Mid", &[], MID), ("Top", &["Mid"], TOP)],
        "Top",
        &["Top.U"],
        |c, name| refused(c, name).0,
    );
    assert_eq!(lent, ["lent: Mid.B true"]);
}

/// However long a chain of imports is, each importer's refusal names the module at the bottom and its error once, and all of them share that one error. Before, each quoted the refusal of
/// the one below it whole, so that what was printed and held grew as the square of the chain's length.
#[test]
fn each_importer_on_a_chain_tells_the_error_at_the_bottom_once() {
    use crate::message::{Part, WhyNot};
    const N: usize = 300;
    antt_terms::with_large_stack(move |stack| {
        let files = (0..N).map(|k| match k + 1 == N {
            true => (format!("M{k}"), "t : Type 1\nt = ( (\n".to_string()),
            false => (format!("M{k}"), format!("from M{} use t\n", k + 1)),
        });
        let mut resolve = MemoryModules(Map::from_iter(files));
        let roots = ["M0".to_string()];
        let c = check_modules(&roots, &mut resolve, CheckOptions::on(stack)).expect("it opens");
        let stopped = |k: usize| {
            let name = format!("M{k}");
            let m = c.modules.iter().find(|m| m.name == name);
            let m = m.unwrap_or_else(|| panic!("{name} is reported"));
            m.stopped
                .clone()
                .unwrap_or_else(|| panic!("{name} stopped"))
        };
        let (last, slip) = (N - 1, stopped(N - 1));
        assert_eq!(slip.kind, crate::elab::error::ElabErrorKind::Parse);
        let slip_said = slip.words();
        let began = |e: &crate::elab::error::ElabError| {
            let [Part::ImportRefused(refused)] = e.message.found() else {
                panic!("one part: {:?}", e.message)
            };
            let WhyNot::Stopped { bottom, .. } = &refused.why else {
                panic!("a stopped import: {refused:?}")
            };
            std::sync::Arc::clone(bottom)
        };
        // the importer next to the error reads as it always did
        let next = stopped(last - 1);
        assert_eq!(
            next.words(),
            format!("module `M{last}`: has errors ({slip_said})")
        );
        let bottom = began(&next);
        assert_eq!(bottom.module(), format!("M{last}"));
        assert_eq!(*bottom.error(), slip);
        // and each one above says the same of the module below it, at the top of the chain as near the bottom
        for k in 0..last - 1 {
            let e = stopped(k);
            assert_eq!(
                e.words(),
                format!(
                    "module `M{}`: rests on module `M{last}`, which has errors ({slip_said})",
                    k + 1
                )
            );
            assert!(std::sync::Arc::ptr_eq(&began(&e), &bottom), "M{k}");
        }
    });
}

/// The modules on a cycle of imports are data, each before the one that it imports: the first is the module that the refused line names, the last the module that the line stands in.
/// The words name them as before. Here: three texts by their `use` lines, and two modules that a plug-in builds, by the imports that it states. (A cycle that a
/// path in a term closes: `tests::modules::the_modules_on_a_cycle_that_a_path_closes`.)
#[test]
fn the_modules_on_a_cycle_are_data() {
    use crate::message::WhyNot;
    const R: &[Says] = &[
        ("R", Some(&[("X", true), ("Y", true)]), Nothing),
        ("R.X", Some(&[]), Built(&["R.Y"])),
        ("R.Y", Some(&[]), Built(&["R.X"])),
    ];
    let said = checked_and_told(
        &[("R", R)],
        &[
            ("K1", "from K2 use t\n"),
            ("K2", "from K3 use t\n"),
            ("K3", "from K1 use t\n"),
        ],
        &["K1", "R.X", "K3", "R.Y"],
        refused,
    );
    let s = str::to_string;
    let cycle = |k: usize| {
        let (words, data, json, _) = &said[k];
        let data = data.clone().unwrap_or_else(|| panic!("no data: {words}"));
        (words.clone(), data.from, data.why, json["on"].clone())
    };
    assert_eq!(
        cycle(2),
        (
            s("module `K1`: import cycle: K1 → K2 → K3 → K1"),
            Some(s("K3")),
            WhyNot::Cycle {
                module: s("K1"),
                words: s("import cycle: K1 → K2 → K3 → K1"),
                on: vec![s("K1"), s("K2"), s("K3")],
                may_lack_a_mod_line: false,
            },
            serde_json::json!(["K1", "K2", "K3"]),
        )
    );
    assert_eq!(
        cycle(3),
        (
            s("module `R.X`: import cycle: R.X → R.Y → R.X"),
            Some(s("R.Y")),
            WhyNot::Cycle {
                module: s("R.X"),
                words: s("import cycle: R.X → R.Y → R.X"),
                on: vec![s("R.X"), s("R.Y")],
                may_lack_a_mod_line: false,
            },
            serde_json::json!(["R.X", "R.Y"]),
        )
    );
}

/// Each maker gives what the literal gives ([`crate::message::WhyNot::private`] and those beside it).
#[test]
fn a_maker_gives_what_the_literal_gives() {
    use crate::message::{ImportRefused, WhyNot};
    let s = str::to_string;
    let (parent, child) = (s("L"), s("M"));
    let private = WhyNot::Private {
        parent: parent.clone(),
        child: child.clone(),
        named_from: Some(s("App")),
        children_given: true,
    };
    assert_eq!(WhyNot::private("L", "M", Some("App"), true), private);
    assert_eq!(
        WhyNot::no_such_beginning("L", "app", false),
        WhyNot::NoSuchBeginning {
            first: s("L"),
            library: s("app"),
            children_given: false,
            behind_package: false,
        }
    );
    assert_eq!(
        WhyNot::not_usable("a reason"),
        WhyNot::NotUsable { why: s("a reason") }
    );
    assert_eq!(
        WhyNot::no_child_to_give_syntax("L", "M"),
        WhyNot::NoChildToGiveSyntax {
            parent: parent.clone(),
            child: child.clone(),
        }
    );
    assert_eq!(WhyNot::no_plugin("Q"), WhyNot::NoPlugin { root: s("Q") });
    assert_eq!(
        WhyNot::no_such_name("L.M", "x"),
        WhyNot::NoSuchName {
            module: s("L.M"),
            name: s("x"),
        }
    );
    assert_eq!(
        WhyNot::not_passed_on("L.M", "L", "M"),
        WhyNot::NotPassedOn {
            module: s("L.M"),
            parent,
            child,
        }
    );
    assert_eq!(
        ImportRefused::new("L.M", Some("App"), private.clone()),
        ImportRefused {
            mounts: Default::default(),
            written: s("L.M"),
            from: Some(s("App")),
            why: private,
        }
    );
}

/// What stopped a module is read off the marks of the error that stopped it: a limit before a bug, and a bug before errors ([`crate::message::StoppedBy::of`]). The maker of
/// [`crate::message::WhyNot::Stopped`] reads it off the error where the stops began.
#[test]
fn what_stopped_a_module_is_read_off_its_errors_marks() {
    use crate::elab::error::{ElabError, ElabErrorKind, Limit};
    use crate::message::{Bottom, StoppedBy, WhyNot};
    let at = crate::span::Span { start: 0, end: 1 };
    for (kind, limit, by) in [
        (ElabErrorKind::Scope, None, StoppedBy::Errors),
        (ElabErrorKind::Internal, None, StoppedBy::ABug),
        (ElabErrorKind::Scope, Some(Limit::Stack), StoppedBy::ALimit),
        (
            ElabErrorKind::Internal,
            Some(Limit::Stack),
            StoppedBy::ALimit,
        ),
    ] {
        let stopped = ElabError::new(kind, at, "it stopped").limited_by(limit);
        assert_eq!(StoppedBy::of(&stopped), by, "{stopped:?}");
        let bottom = std::sync::Arc::new(Bottom::new("L.Low", &stopped));
        assert_eq!(
            WhyNot::stopped("L.M", std::sync::Arc::clone(&bottom)),
            WhyNot::Stopped {
                module: "L.M".to_string(),
                by,
                bottom,
            }
        );
    }
}

/// A caller tries to nest one [`crate::message::Bottom`] in another, each in the error of the next, by every kind of place in which an error can hold a part. Each comes out flat, and keeps its
/// kind, place, limit and words (`tools/recursion-audit/allowed.txt` rests on this).
#[test]
fn where_a_stop_began_holds_no_other_such_place() {
    use crate::elab::error::{ElabError, ElabErrorKind, Limit, Related, Sides};
    use crate::message::{Bottom, ImportRefused, Message, Part, StoppedBy, WhyNot};
    let at = crate::span::Span { start: 3, end: 7 };
    let new = |message: Message| ElabError::new(ElabErrorKind::Scope, at, message);
    // (`Debug` shows every field of all that an error holds, a field that is added later too)
    let bottoms_in = |e: &ElabError| format!("{e:?}").matches("Bottom {").count();
    let planted = |place: usize, refused: ImportRefused| {
        let part = Part::from(refused.clone());
        let mut e = new(Message::from("a cause"));
        match place {
            0 => e = new(Message::from(refused)),
            1 => e.message.advise(refused),
            2 => e = new(crate::m!["one ", part.clone(), " and another ", part].into()),
            3 => {
                e.sides = Some(Box::new(Sides {
                    expected: Some(part),
                    actual: None,
                    as_solved: false,
                    unfolded_first: None,
                    alike_as_quoted: false,
                }));
            }
            4 => e.related.push(Related::Unlike {
                sides: Box::new([("a".to_string(), part.clone()), ("b".to_string(), part)]),
                places: 1,
            }),
            5 => e = e.and_also([new(Message::from(refused))]),
            // (as a module that bars a path)
            6 => {
                e.message.advise(crate::message::NotHad {
                    mounts: Default::default(),
                    module: refused.written,
                    why: refused.why,
                    said: crate::message::SaidOfAModule::CannotBeHad,
                });
            }
            // (IN THE MESSAGE's MATTER, in a clause that is not converted yet, which holds parts. `Debug` shows nothing of a matter, on purpose, so the count above is blind to what one
            // holds: of this place the held message is asked outright, below.)
            _ => {
                use crate::matter::reason::{Clause, Reason};
                use crate::matter::{NotWritten, NotYet, Outstanding, ShownTerm};
                let unwritten = || ShownTerm::NotWritten(NotWritten::TooManySteps);
                e = ElabError::of(
                    at,
                    crate::matter::type_mismatch::Finding::OfATerm {
                        expected: unwritten(),
                        actual: unwritten(),
                        a_cube_and_lines: None,
                        reason: Reason(vec![Clause::InWords {
                            said: NotYet::of(Outstanding::HintInPlaceOfAReason, part.into()),
                        }]),
                        quoted_so_far: false,
                    },
                );
                assert!(e.message.matter().is_some());
            }
        }
        e.limited_by(Some(Limit::Stack))
    };
    let mut bottom = Bottom::new("M0", &ElabError::new(ElabErrorKind::Parse, at, "a slip"));
    for k in 0..16 {
        let refused = ImportRefused {
            mounts: Default::default(),
            written: format!("M{k}"),
            from: None,
            why: WhyNot::Stopped {
                module: format!("M{k}"),
                by: StoppedBy::Errors,
                bottom: std::sync::Arc::new(bottom),
            },
        };
        let stopped = planted(k % 8, refused);
        assert!(bottoms_in(&stopped) > 0, "{k}");
        bottom = Bottom::new(&format!("M{}", k + 1), &stopped);
        let held = bottom.error();
        assert_eq!(bottoms_in(held), 0, "{k}");
        // (a matter can hold parts, and `Debug` does not show them: the held message has none)
        assert!(held.message.matter().is_none(), "{k}");
        assert_eq!(
            (&held.kind, held.span, held.limit, held.words()),
            (&stopped.kind, stopped.span, stopped.limit, stopped.words()),
            "{k}"
        );
    }
}

/// A child that a host gives in the marks of an escape is held by its characters: the text beside it may not have that name. The tree keeps the string as it came, and
/// nothing can load such a child: "H.«a_b»" is no module's name. So a host hands a child's name plain.
#[test]
fn a_child_given_in_marks_takes_the_name_of_its_characters() {
    const L: &[(&str, &str)] = &[(
        "L",
        "abbrev pub a_b : Type 1\na_b = Type 0\n\npub t : Type 1\nt = Type 0\n",
    )];
    const BESIDE_AN_ATOM: &[Says] = &[
        (
            "H",
            Some(&[("«a_b»", true)]),
            Text("abbrev pub a_b : Type 1\na_b = Type 0\n"),
        ),
        ("H.«a_b»", Some(&[]), Text(T)),
    ];
    const BESIDE_A_MODULE: &[Says] = &[
        ("H", Some(&[("«a_b»", true)]), Text("use L as a_b\n")),
        ("H.«a_b»", Some(&[]), Text(T)),
    ];
    const BESIDE_AN_ITEM: &[Says] = &[
        ("H", Some(&[("«a_b»", true)]), Text("from L use a_b\n")),
        ("H.«a_b»", Some(&[]), Text(T)),
    ];
    const A_PATH: &[Says] = &[
        (
            "H",
            Some(&[("«a_b»", true)]),
            Text("abbrev pub x : Type 1\nx = a_b.t\n"),
        ),
        ("H.«a_b»", Some(&[]), Text(T)),
    ];
    let told = |says: &'static [(&'static str, &'static [Says])]| checked(says, L, &["H"]).join("");
    assert_eq!(
        told(&[("H", BESIDE_AN_ATOM)]),
        "`a_b` is already a name of this module (the library has a child module of that name), and a module has one thing under one name; rename this declaration or the child module"
    );
    assert_eq!(
        told(&[("H", BESIDE_A_MODULE)]),
        "`a_b` is already a name of this module (the library has a child module of that name); bring the module in under another name (`use L as …`)"
    );
    assert_eq!(
        told(&[("H", BESIDE_AN_ITEM)]),
        "`a_b` is already a name of this module (it has a child module of that name); bring this name in `as` another"
    );
    assert_eq!(
        told(&[("H", A_PATH)]),
        "`a_b.t`: the module `H.a_b` cannot be had here"
    );
    // (the module's name stands there as a text writes it: of a library called `package`)
    const A_PATH_IN_PACKAGE: &[Says] = &[
        (
            "package",
            Some(&[("«a_b»", true)]),
            Text("abbrev pub x : Type 1\nx = a_b.t\n"),
        ),
        ("package.«a_b»", Some(&[]), Text(T)),
    ];
    assert_eq!(
        checked(&[("package", A_PATH_IN_PACKAGE)], L, &["package"]).join(""),
        "`a_b.t`: the module `«package».a_b` cannot be had here"
    );
}
