// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which edits a session follows from its last outputs, and that it then gives a clean build's.

use driver::{KeptBodies, Session};
use engine::Mode;
use files::Memory;
use limits::{CompilationConfig, EffortConfig};
use pool::Pool;

const ROOT: &str = "src/lib.rt";

const NAMES: [&str; 3] = ["low", "mid", "top"];

/// Each crate depends on those before it.
#[derive(Drop)]
struct Chain {
    sessions: Vec<Session>,
    kept: Vec<KeptBodies>,
    output: Output,
}

/// What the sessions are asked for, after the interfaces.
#[derive(Clone, Copy)]
enum Output {
    Bodies,
    /// It may keep imports that it needs no longer.
    Object,
    ObjectWithAllImpls,
}

#[derive(Drop)]
struct Built {
    bytes: Vec<u8>,
    imports: Vec<Vec<u8>>,
}

impl Chain {
    fn new(mode: Mode, output: Output) -> Chain {
        let (limits, effort) = (CompilationConfig::default(), EffortConfig::default());
        let (mut sessions, mut kept) = (Vec::new(), Vec::new());
        for name in NAMES {
            let mut session = Session::new(mode, name, limits, effort, Vec::new(), &[]);
            // A larger batch would often rerun a stale item by luck.
            session.batch_each_item();
            if !matches!(output, Output::ObjectWithAllImpls) {
                session.omit_unused_impls();
            }
            sessions.push(session);
            kept.push(KeptBodies::new());
        }
        Chain {
            sessions,
            kept,
            output,
        }
    }

    /// All that the crates give, up to the first error.
    fn build(&mut self, texts: &[String]) -> Result<Built, String> {
        let (pool, mut imports) = (Pool::new(1), Vec::new());
        let (mut interfaces, mut units, mut bytes) = (Vec::new(), Vec::new(), Vec::new());
        for level in 0..texts.len() {
            let (session, kept) = (&mut self.sessions[level], &mut self.kept[level]);
            let mut files = Memory::new();
            files.insert(ROOT, texts[level].as_bytes().to_vec());
            session.set_interfaces(interfaces.clone());
            session.set_codegen_interfaces(&units);
            session.load(&files, ROOT, &pool).expect("it loads");

            let worded = |errors| format!("{errors:?}");
            let interface = session.interface(&pool).map_err(worded)?;
            bytes.append(&mut interface.to_bytes());
            interfaces.push(interface);
            let unit = session.codegen_interface(&pool).map_err(worded)?;
            bytes.append(&mut encoding::to_bytes(&*unit));
            units.push(unit);

            if let Output::Bodies = self.output {
                let rest = session.bodies_again(kept, &pool).map_err(worded)?.rest;
                let (functions, declarations) = kept.items();
                let all = mir_library::Bodies::new(functions, declarations, Vec::new());
                bytes.append(&mut encoding::to_bytes(&all));
                bytes.append(&mut encoding::to_bytes(&rest));
                continue;
            }

            let object = session.object(&pool).map_err(worded)?;
            for batch in object.batches() {
                for definition in batch.definitions() {
                    bytes.append(&mut encoding::to_bytes(definition));
                }
            }
            imports.extend(object.imports().iter().map(|it| encoding::to_bytes(it)));
        }
        Ok(Built { bytes, imports })
    }

    /// Also checks that the sessions give a clean build's results.
    fn compiles(&mut self, texts: &[String]) -> bool {
        match (
            Chain::new(Mode::OneShot, self.output).build(texts),
            self.build(texts),
        ) {
            (Ok(clean), Ok(ours)) => {
                assert!(ours.bytes == clean.bytes, "{texts:?}");
                assert!(clean.imports.iter().all(|it| ours.imports.contains(it)));
                assert!(matches!(self.output, Output::Object) || ours.imports == clean.imports);
                true
            }
            (clean, ours) => {
                assert!(clean.err() == ours.err(), "{texts:?}");
                false
            }
        }
    }
}

/// A crate, a text in it, and what takes its place.
type Edit = (usize, &'static str, &'static str);

const LOW: &str = "
    pub struct Pair { pub first: u8, pub second: u8 }
    pub trait Size { fn size(&self) -> u8; }
    impl Size for Pair { fn size(&self) -> u8 { 2 } }
    pub struct Unit;
    impl Size for Unit { fn size(&self) -> u8 { 0 } }
    pub fn one() -> u8 { 1 }
    pub fn unused() -> u8 { 9 }
    // The end of low.";

const MID: &str = "
    pub struct Wrap { pub pair: low::Pair }
    pub fn same<T>(it: T) -> T { it }
    pub fn first(it: &Wrap) -> u8 { it.pair.first }
    // The end of mid.";

const TOP: &str = "
    struct Own { small: u8 }
    const POINTED: fn(u8) -> u8 = pointed;
    fn pointed(x: u8) -> u8 { x }
    fn called(x: u8) -> u8 { x ^ 1 }
    fn alone(x: u8) -> u8 { x ^ 2 }
    fn returned() -> u8 { 3 }
    fn generic<T>(it: &T) -> u8 { 5 }
    fn ignores(x: u8) { let _it = returned(); let _other = generic(&x); }
    fn hidden() -> impl low::Size { low::Pair { first: 1, second: 2 } }
    fn reads(it: &Own) -> u8 { it.small }
    pub fn caller(x: u8) -> u8 { called(x) ^ low::one() ^ mid::same(x) ^ POINTED(x) }
    pub fn wrapped(it: &mid::Wrap) -> u8 { mid::first(it) }
    // The end of top.";

fn start() -> Vec<String> {
    vec![String::from(LOW), String::from(MID), String::from(TOP)]
}

/// Makes the edit, or undoes it if it has been made.
fn toggle(texts: &mut [String], (level, old, new): Edit) {
    let text = &texts[level];
    let edited = if text.contains(new) {
        text.replace(new, old)
    } else {
        text.replace(old, new)
    };
    texts[level] = edited;
}

/// Whether the top crate's output was made from the one before.
fn is_followed(edit: Edit, output: Output) -> bool {
    let (mut chain, mut texts) = (Chain::new(Mode::Incremental, output), start());
    assert!(chain.compiles(&texts));
    toggle(&mut texts, edit);
    assert!(texts != start() && chain.compiles(&texts));
    chain.sessions[2].output_updates() == 1
}

const OUTPUTS: [Output; 3] = [Output::Bodies, Output::Object, Output::ObjectWithAllImpls];

/// Each edit, with how many of `OUTPUTS` follow it.
const ROADS: [(Edit, usize); 16] = [
    // Plain functions, and what the top crate doesn't use.
    ((2, "x ^ 2", "x ^ 3"), 3),
    ((2, "x ^ 1", "x ^ 4"), 3),
    ((2, "returned() -> u8", "returned() -> u64"), 3),
    ((0, "{ 9 }", "{ 8 }"), 3),
    // What adds an item or an import, or changes one that isn't used.
    ((0, "unused() -> u8", "unused() -> u16"), 2),
    ((2, "// The end of top.", "fn added() {}"), 2),
    ((2, "// The end of top.", "struct Added { it: u64 }"), 2),
    (
        (
            2,
            "// The end of top.",
            "struct New; impl low::Size for New { fn size(&self) -> u8 { 1 } }",
        ),
        2,
    ),
    ((2, "x ^ 2", "low::unused()"), 2),
    // A header that code has read.
    ((2, "(it: &T) -> u8", "(it: &T) -> u64"), 1),
    // A function that returns a hidden type, and then another.
    ((2, "first: 1", "first: 7"), 0),
    ((2, "low::Pair { first: 1, second: 2 }", "low::Unit"), 0),
    // A layout, a constant, and what the top crate uses of another.
    ((2, "small: u8", "wide: u64, small: u8"), 0),
    ((2, "= pointed;", "= alone;"), 0),
    ((0, "pub second: u8", "pub second: u64"), 0),
    ((0, "pub fn one", "pub extern \"C\" fn one"), 1),
];

/// These may not compile, alone or after others.
const OTHERS: [Edit; 11] = [
    (
        2,
        "// The end of top.",
        "impl low::Size for Own { fn size(&self) -> u8 { 1 } }",
    ),
    (0, "pub fn one() -> u8 { 1 }", "// one is gone"),
    (0, "{ 2 }", "{ self.second }"),
    (
        0,
        "// The end of low.",
        "impl Size for u8 { fn size(&self) -> u8 { 1 } }",
    ),
    (1, "{ it }", "{ let kept = it; kept }"),
    (1, "it.pair.first", "low::Size::size(&it.pair)"),
    (1, "// The end of mid.", "pub fn one() -> u8 { 11 }"),
    (2, "low::one()", "mid::one()"),
    (2, "mid::same(x)", "low::Size::size(&x)"),
    (2, "fn called(x: u8) -> u8 { x ^ 1 }", "// called is gone"),
    (
        2,
        "fn pointed(x: u8) -> u8 { x }",
        "fn pointed(x: u16) -> u8 { 0 }",
    ),
];

#[test]
fn an_output_follows_just_the_edits_that_it_may() {
    for (edit, count) in ROADS {
        for index in 0..OUTPUTS.len() {
            assert_eq!(is_followed(edit, OUTPUTS[index]), index < count, "{edit:?}");
        }
    }
}

#[test]
fn an_output_outlasts_an_error_in_a_body() {
    for output in OUTPUTS {
        let (mut chain, mut texts) = (Chain::new(Mode::Incremental, output), start());
        for compiles in [true, false, true] {
            assert_eq!(chain.compiles(&texts), compiles);
            toggle(&mut texts, (2, "x ^ 2", "x ^ true"));
        }
        assert_eq!(chain.sessions[2].output_updates(), 1);
    }
}

/// As much of a library as an `async fn` needs.
const LIBRARY: &str = "
    #[lang = \"prelude\"] pub mod prelude { pub use crate::{Copy, Drop, Send}; }
    #[lang = \"copy\"] pub trait Copy {}
    #[lang = \"send\"] pub unsafe trait Send {}
    #[lang = \"drop\"] pub trait Drop { fn drop(&mut self); }
    #[lang = \"drop_for_copy\"] impl<T: Copy> Drop for T { fn drop(&mut self); }
    #[lang = \"poll\"] pub enum Poll<T> { Pending, Ready(T) }
    #[lang = \"overlap\"] pub enum Overlap<A, B> { First(A), Second(B) }
    #[lang = \"phantom_data\"] pub struct PhantomData<T>;
    impl<T> Copy for PhantomData<T> {}
    #[lang = \"context\"] pub struct Context<'a>(&'a u8);
    #[lang = \"future\"] pub trait Future {
        type Output;
        fn poll(&pin mut self, context: &mut Context<'_>) -> Poll<Self::Output>;
        fn finish(pin self);
    }";

/// No layout and no MIR of the top crate changes.
#[test]
fn a_future_follows_what_it_holds_of_another_crate() {
    let loses_a_marker = (
        "pub struct Held(u8); pub fn held() -> &'static mut Held { loop {} }",
        "async fn tick() {}
         async fn holds() { let it = mid::held(); tick().await; let _it = it; }
         fn needs<T: Send>(it: T) -> T { it }
         fn assumes() { let _it = needs(holds()); }",
        (1, "(u8)", "(*const u8)"),
    );
    let holds_itself = (
        "#[derive(Drop)] enum Far<T> { It(low::PhantomData<T>) }
         #[derive(Drop)] pub struct Wrap<T>(Far<T>, Far<T>);
         pub fn wrap<T>(it: T) -> Wrap<T> { loop {} }",
        "async fn tick() {}
         async fn holds<T: Copy>(it: T) { let _it = mid::wrap(holds(it)); tick().await; }",
        (1, "(Far<T>,", "(T,"),
    );
    for (mid, top, edit) in [loses_a_marker, holds_itself] {
        for output in OUTPUTS {
            let mut chain = Chain::new(Mode::Incremental, output);
            let mut texts = vec![String::from(LIBRARY), String::from(mid), String::from(top)];
            for compiles in [true, false, true] {
                assert_eq!(chain.compiles(&texts), compiles);
                toggle(&mut texts, edit);
            }
        }
    }
}

#[test]
fn edits_in_any_order_agree_with_clean_builds() {
    let edits: Vec<Edit> = ROADS.iter().map(|it| it.0).chain(OTHERS).collect();
    for output in OUTPUTS {
        let (mut chain, mut texts) = (Chain::new(Mode::Incremental, output), start());
        // The edits since the crates last compiled.
        let (mut state, mut suspects, mut compiled) = (1u64, Vec::new(), 0u32);
        for _ in 0..300 {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            if state >> 62 != 0
                && let Some(edit) = suspects.pop()
            {
                toggle(&mut texts, edit);
            } else {
                let edit = edits[(state >> 33) as usize % edits.len()];
                toggle(&mut texts, edit);
                suspects.push(edit);
            }
            if chain.compiles(&texts) {
                suspects.clear();
                compiled = compiled.wrapping_add(1);
            }
        }
        assert!(compiled > 100);
    }
}
