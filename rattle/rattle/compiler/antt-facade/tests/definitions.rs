// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generated data types, recursion and levels, as an author's file sees them.

use antt_facade::Error;
use antt_facade::Fields;
use antt_facade::Files;
use antt_facade::Module;
use antt_facade::Path;
use antt_facade::Preorder;
use antt_facade::Project;
use antt_facade::Term;

fn path(names: &[&str]) -> Path {
    let mut path = Path::default();
    names.iter().for_each(|name| path.push(name));
    path
}

fn own(item: &str) -> Term {
    Term::global(path(&["Own"]), item)
}

fn native(item: &str) -> Term {
    Term::global(path(&["Prim", "Native", "Nat"]), item)
}

fn call<const N: usize>(function: Term, arguments: [Term; N]) -> Term {
    arguments.into_iter().fold(function, Term::apply)
}

fn arrow(domain: Term, codomain: Term) -> Term {
    Term::pi("_", domain, codomain)
}

fn fields<const N: usize>(list: [(&str, Term); N]) -> Fields {
    let mut fields = Fields::default();
    list.into_iter()
        .for_each(|(name, term)| fields.push(name, term));
    fields
}

/// Checks the definitions, each a name, a type and a body, and a file that imports them as `Own`.
fn check(definitions: Vec<(&str, Term, Term)>, file: &str) -> Result<(), Error> {
    check_in(Module::default(), definitions, file)
}

const LOGIC: &str = "mod Logic {𝓁} where

pub record Setting : Type (𝓁 + 1) where
  pub Claim : Type 𝓁

abbrev pub Holds : ⦃S : Setting⦄ → Type 𝓁
Holds ⦃S⦄ = S.Claim

abbrev pub Small : Type 0
Small = Unit
";

fn check_in(
    mut module: Module,
    definitions: Vec<(&str, Term, Term)>,
    file: &str,
) -> Result<(), Error> {
    let mut logic = Files::default();
    logic.add("Lib.antt", LOGIC, 2);

    for (name, ty, body) in definitions {
        module.define(name, ty, body, false, 0);
    }
    let mut files = Files::default();
    files.add(
        "Lib.antt",
        &format!("use Own\nfrom Prim.Native.Nat use ℕ\n{file}\n"),
        1,
    );

    let mut project = Project::default();
    project.add_files(&path(&["Logic"]), logic);
    project.add_module(&path(&["Own"]), module);
    project.add_files(&path(&["User"]), files);

    let cache = format!(
        "antt-facade-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    );
    let cache = std::env::temp_dir().join(cache);
    let report = antt_facade::check(project, cache.to_str().unwrap(), 2);
    if report.is_accepted() {
        Ok(())
    } else {
        Err(report.error(0))
    }
}

#[test]
fn data_types_may_be_mutually_recursive() {
    let of_label = |name| call(own(name), [Term::Local(0)]);
    let data = |name, constructors| {
        (
            name,
            Term::pi("T", Term::Universe(0), Term::Universe(0)),
            Term::lambda("T", Term::Data(constructors)),
        )
    };

    let node = arrow(Term::Local(0), arrow(of_label("Forest"), of_label("Tree")));
    let more = arrow(
        of_label("Tree"),
        arrow(of_label("Forest"), of_label("Forest")),
    );

    // The first cites later ones, and shares a constructor's name with one of them.
    let definitions = vec![
        data(
            "Other",
            fields([("Node", arrow(of_label("Tree"), of_label("Other")))]),
        ),
        data("Tree", fields([("Node", node)])),
        data(
            "Forest",
            fields([("Empty", of_label("Forest")), ("More", more)]),
        ),
    ];
    check(
        definitions,
        "leaves : Own.Forest ℕ\nleaves = Own.More (Own.Tree.Node 7 Own.Empty) Own.Empty",
    )
    .unwrap();
}

#[test]
fn a_snippet_cannot_name_an_unnamed_variable() {
    let body = Term::lambda("_", Term::snippet("unnamed-variable", 4, 0, ""));
    let error = check(vec![("f", arrow(native("ℕ"), native("ℕ")), body)], "").unwrap_err();
    assert!(error.message().contains("not in scope"), "{error:?}");
}

#[test]
fn a_whole_folder_must_be_readable() {
    let mut project = Project::default();
    project.add_folder("Missing", "/missing");
    project.check_whole("Missing");
    assert!(!antt_facade::check(project, "/missing", 1).is_accepted());
}

#[test]
fn recursion_must_end() {
    let falsity = || Term::pi("A", Term::Universe(0), Term::Local(0));

    for definitions in [
        vec![("first", falsity(), own("first"))],
        vec![
            ("first", falsity(), own("second")),
            ("second", falsity(), own("first")),
        ],
    ] {
        let error = check(definitions, "").unwrap_err();
        assert_eq!(error.location_id(), 0, "{error:?}");
    }
}

#[test]
fn a_definition_by_cases_may_recur_on_a_part() {
    let with_call = |argument: Term| {
        let chain = fields([
            ("End", own("Chain")),
            ("More", arrow(own("Chain"), own("Chain"))),
        ]);
        let more = Term::lambda("rest", call(own("last"), [argument]));
        let cases = fields([("End", Term::Number(0)), ("More", more)]);
        let last = Term::cases(path(&["Own"]), cases);

        let definitions = vec![
            ("Chain", Term::Universe(0), Term::Data(chain)),
            ("last", arrow(own("Chain"), native("ℕ")), last),
        ];
        check(definitions, "")
    };

    with_call(Term::Local(0)).unwrap();
    with_call(call(own("More"), [Term::Local(0)])).unwrap_err();
}

#[test]
fn a_data_type_must_be_positive() {
    let bad = fields([("Bad-new", arrow(arrow(own("Bad"), own("Bad")), own("Bad")))]);
    let error = check(vec![("Bad", Term::Universe(0), Term::Data(bad))], "").unwrap_err();
    assert!(error.message().contains("positiv"), "{error:?}");
}

#[test]
fn a_text_writes_the_level_by_its_name() {
    let mut module = Module::default();
    module.take_level();
    module.open(path(&["Logic"]));
    module.use_module(path(&["Logic"]));

    // Nothing in the type of `Small` would determine its level.
    let logic = |item| Term::global(path(&["Logic"]), item);
    let definitions = vec![
        ("Cited", Term::Universe(0), logic("Small")),
        (
            "Written",
            Term::Universe(0),
            Term::snippet("Small {l} → Logic.Small {l}", 4, 0, "l"),
        ),
        (
            "Claim",
            Term::instance_pi("S", logic("Setting"), Term::UniverseAboveLevel(0)),
            arrow(own("Cited"), logic("Holds")),
        ),
    ];

    let file = "use Logic\nlarge : ⦃S : Logic.Setting {3}⦄ → Type 3\nlarge = Own.Claim {3}";
    check_in(module, definitions, file).unwrap();
}

#[test]
fn an_opened_fields_fields_show_through() {
    let declared = |name, list| (name, Term::Universe(0), Term::Declared(list));
    let definitions = vec![
        declared("Before", fields([("count", native("ℕ"))])),
        declared("After", fields([("before", Term::opened(own("Before")))])),
    ];
    check(
        definitions,
        "count : Own.After → ℕ\ncount after = after.count",
    )
    .unwrap();
}

#[test]
fn a_variable_is_the_innermost_of_its_name() {
    let ty = arrow(native("ℕ"), arrow(native("ℕ"), native("ℕ")));
    let body = Term::lambda("x", Term::lambda("x", Term::variable("x")));
    check(
        vec![("second", ty, body)],
        "same : Path ℕ (Own.second 1 2) 2\nsame = λ _. 2",
    )
    .unwrap();
}

#[test]
fn a_fingerprint_tells_modules_apart() {
    let fingerprint = |number| {
        let mut module = Module::default();
        module.define("it", native("ℕ"), Term::Number(number), false, 0);
        [0, 1, 2, 3].map(|index| module.fingerprint().word(index))
    };

    assert_eq!(fingerprint(1), fingerprint(1));
    for (one, two) in fingerprint(1).into_iter().zip(fingerprint(2)) {
        assert_ne!(one, two);
    }
}

#[test]
fn nodes_in_preorder_make_a_term() {
    let sent = |nodes: Vec<Term>| {
        let mut preorder = Preorder::default();
        nodes.into_iter().for_each(|node| preorder.push(node));

        let ty = Term::RecordType(fields([("a", native("ℕ")), ("b", native("ℕ"))]));
        let file = "same : Path ℕ Own.it.b 2\nsame = λ _. 2";
        check(vec![("it", ty, preorder.finish())], file)
    };
    let nodes = || {
        vec![
            Term::Record(fields([("a", Term::Missing), ("b", Term::Missing)])),
            Term::Number(0),
            Term::let_in("x", Term::Missing, Term::Missing),
            native("ℕ"),
            Term::Number(2),
        ]
    };

    sent(nodes()).unwrap();
    sent(nodes().into_iter().take(4).collect()).unwrap_err();
    sent(nodes().into_iter().chain(nodes()).collect()).unwrap_err();
}

#[test]
fn a_term_that_is_too_deep_is_refused() {
    let deep = (0..400_000).fold(Term::Number(0), |body, _| {
        Term::let_in("x", native("ℕ"), body)
    });
    let error = check(vec![("it", native("ℕ"), deep)], "").unwrap_err();
    assert!(error.message().contains("deep"), "{error:?}");
}

#[test]
fn an_unnamed_instance_binds_no_variable() {
    let setting = || Term::global(path(&["Logic"]), "Setting");
    let given = |ty| Term::InstancePi(String::new(), setting().into(), Box::new(ty));

    let identity = given(Term::pi(
        "A",
        Term::Universe(0),
        arrow(Term::Local(0), Term::Local(0)),
    ));
    let sort = given(Term::pi("A", Term::Universe(0), Term::Universe(0)));
    let definitions = vec![
        (
            "identity",
            identity,
            Term::lambda("A", Term::lambda("x", Term::Local(1))),
        ),
        (
            "Holder",
            sort,
            Term::lambda("A", Term::Declared(fields([("it", Term::Local(0))]))),
        ),
    ];

    let mut module = Module::default();
    module.take_level();
    check_in(module, definitions, "").unwrap();
}

#[test]
fn a_declarations_parameters_have_one_name_each() {
    let sort = Term::pi("A", Term::Universe(0), Term::Universe(0));
    let body = Term::lambda("B", Term::Declared(fields([("it", Term::Local(0))])));

    let error = check(vec![("Holder", sort, body)], "").unwrap_err();
    assert!(error.message().contains("lacks"), "{error:?}");
}

#[test]
fn only_names_are_passed_on() {
    let passing = |item, definitions| {
        let mut module = Module::default();
        module.pass_on(path(&["Logic"]), item);
        check_in(module, definitions, "").unwrap_err()
    };

    let impostor = vec![("Holds", Term::Universe(0), native("ℕ"))];
    for error in [
        passing("Setting.Claim", Vec::new()),
        passing("Holds", impostor),
    ] {
        assert!(error.message().contains("may only pass on"), "{error:?}");
    }
}

#[test]
fn a_hash_covers_the_length() {
    // This is the SHA-256 of eight zero bytes.
    let hash = "af5570f5a1810b7af78caf4bc70a660f0df51e42baf91d4de5b2328de0e83dfc";
    assert!(antt_facade::has_hash(b"", hash));
    assert!(!antt_facade::has_hash(&[0; 8], hash));
}

#[test]
fn a_snippet_cannot_call_a_search_by_mistake() {
    let body = Term::lambda("i", Term::snippet("search i", 4, 0, ""));
    let error = check(vec![("f", arrow(native("ℕ"), native("ℕ")), body)], "").unwrap_err();
    assert!(error.message().contains("not in scope"), "{error:?}");
}

#[test]
fn nor_reach_one_by_a_path() {
    for text in ["Prim.search", "package.Prim.search", "«Prim».«search»"] {
        let body = Term::lambda("i", Term::snippet(text, 4, 0, ""));
        let error = check(vec![("f", arrow(native("ℕ"), native("ℕ")), body)], "").unwrap_err();
        assert!(error.message().contains("may not be called here"), "{error:?}");
    }
}

#[test]
fn a_global_keeps_the_level_that_it_was_exported_at() {
    let library = |text| {
        let mut files = Files::default();
        files.add("Lib.antt", text, 1);
        files
    };

    let mut module = Module::default();
    module.take_level();
    let setting = Term::global(path(&["Fixed"]), "Setting");
    module.define("It", Term::Universe(4), setting, false, 0);

    let mut project = Project::default();
    project.add_files(&path(&["Logic"]), library(LOGIC));
    project.add_files(&path(&["Fixed"]), library("pub from Logic {3} use Setting"));
    project.add_module(&path(&["Own"]), module);

    let cache = std::env::temp_dir().join(format!("antt-facade-{}-fixed", std::process::id()));
    assert!(antt_facade::check(project, cache.to_str().unwrap(), 1).is_accepted());
}

#[test]
fn a_withheld_name_means_only_a_variable() {
    let with = |body| {
        let mut module = Module::default();
        module.take_level();
        module.open(path(&["Logic"]));
        module.withhold(7, "Small");

        let other = Term::snippet("Small {l}", 4, 8, "l");
        check_in(
            module,
            vec![
                ("It", Term::Universe(0), body),
                ("Other", Term::Universe(0), other),
            ],
            "",
        )
    };

    let small = || Term::snippet("Small", 4, 7, "");
    with(Term::Let(
        "Small".to_string(),
        native("ℕ").into(),
        small().into(),
    ))
    .unwrap();

    let error = with(small()).unwrap_err();
    assert!(error.message().contains("not in scope"), "{error:?}");
}

#[test]
fn a_tactic_proves_only_what_is_true() {
    let prove = |tactic, low: u128, high: u128| {
        let claim = call(native("◌≤◌"), [Term::Number(low), Term::Number(high)]);
        let first = Term::tactic(tactic, Fields::default());
        let second = Term::tactic("grind_qf", Fields::default());
        let proof = Term::tactic("first_of", fields([("", first), ("", second)]));
        check(vec![("holds", claim, proof)], "")
    };

    prove("omega", 1, 2).unwrap();
    prove("omega", 2, 1).unwrap_err();
    assert!(prove("assume", 1, 2).unwrap_err().is_undefined());
}

#[test]
fn a_case_binds_its_constructors_arguments() {
    let own = |name| Term::global(path(&["Own"]), name);
    let both = arrow(native("ℕ"), arrow(native("ℕ"), own("Two")));
    let two = Term::Data(fields([("Neither", own("Two")), ("Both", both)]));

    let second = Term::lambda("x", Term::lambda("y", Term::Local(1)));
    let cases = fields([("Neither", Term::Number(0)), ("Both", second)]);
    let definitions = vec![
        (
            "second",
            arrow(own("Two"), native("ℕ")),
            Term::cases(path(&["Own"]), cases),
        ),
        ("Two", Term::Universe(0), two),
    ];

    let file = "same : (P : ℕ → Type 0) → P (Own.second (Own.Both 1 2)) → P 2\nsame _ it = it";
    check(definitions, file).unwrap();
}

#[test]
fn a_term_keeps_its_last_node_however_many_it_has() {
    fn last_of(numbers: std::ops::Range<u128>) -> Term {
        let middle = numbers.start.midpoint(numbers.end);
        if middle == numbers.start {
            return Term::Number(middle);
        }
        let halves = [last_of(numbers.start..middle), last_of(middle..numbers.end)];
        call(own("second"), halves)
    }

    // An application and `second` come before the numbers.
    for nodes in [256, 257, 259, 65_536, 65_537, 65_539] {
        let is_accepted = |claimed| {
            let second = Term::lambda("x", Term::lambda("y", Term::Local(1)));
            let ty = arrow(native("ℕ"), arrow(native("ℕ"), native("ℕ")));
            let definitions = vec![
                ("second", ty, second),
                ("last", native("ℕ"), last_of(0..nodes - 2)),
            ];
            let file = format!("same : (P : ℕ → Type 0) → P Own.last → P {claimed}\nsame _ it = it");
            check(definitions, &file).is_ok()
        };
        assert!(is_accepted(nodes - 3) && !is_accepted(0), "{nodes}");
    }
}
