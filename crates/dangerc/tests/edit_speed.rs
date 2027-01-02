//! Holds an edit of a large package, in Rust or with `.dg` modules, to the time that Danger promises.
//!
//! It needs a Rattle toolchain and a quiet machine, so it runs only when asked:
//! `cargo test --release --test edit_speed -- --ignored --nocapture`.

#[path = "support/start.rs"]
mod start;

use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

/// From starting `danger fast` to its end.
const PROMISED: Duration = Duration::from_millis(100);
const EDITS: u32 = 15;

const RUST: &str = r#"//! One of many modules that are alike.

use std::collections::HashMap;

macro_rules! doubled {
    ($e:expr) => {
        $e.wrapping_add($e)
    };
}

const fn table() -> [u32; 256] {
    let (mut all, mut i) = ([0u32; 256], 0);
    while i < 256 {
        let (mut c, mut k) = (i as u32 ^ @N@, 0);
        while k < 8 {
            c = if c & 1 == 1 { 0xEDB8_8320 ^ (c >> 1) } else { c >> 1 };
            k += 1;
        }
        all[i] = c;
        i += 1;
    }
    all
}

pub static TABLE: [u32; 256] = table();
const SCALE: u64 = 3;

#[derive(Clone, Debug, PartialEq)]
pub enum Shape {
    Empty,
    Circle { radius: u32 },
    Boxed(Box<Shape>, u32),
}

#[derive(Debug)]
pub struct Store<T> {
    items: Vec<T>,
    names: HashMap<String, usize>,
}

pub trait Measure {
    fn size(&self) -> u64;
    fn larger(&self, other: &Self) -> bool {
        self.size() > other.size()
    }
}

impl Measure for Shape {
    fn size(&self) -> u64 {
        match self {
            Shape::Empty => 0,
            Shape::Circle { radius } => u64::from(*radius) * 3,
            Shape::Boxed(inner, extra) => inner.size() + u64::from(*extra),
        }
    }
}

impl<T: Measure + Clone> Store<T> {
    pub fn new() -> Self {
        Store { items: Vec::new(), names: HashMap::new() }
    }

    pub fn add(&mut self, name: &str, item: T) -> usize {
        let at = self.items.len();
        self.items.push(item);
        self.names.insert(name.to_string(), at);
        at
    }

    pub fn find(&self, name: &str) -> Option<&T> {
        self.items.get(*self.names.get(name)?)
    }

    pub fn largest(&self) -> Option<T> {
        let mut best: Option<&T> = None;
        for item in &self.items {
            if best.map_or(true, |found| item.larger(found)) {
                best = Some(item);
            }
        }
        best.cloned()
    }
}

/// An error with where it happened.
#[derive(Debug)]
pub enum Failure {
    Short { at: usize },
    Mismatch(u32, u32),
}

impl std::fmt::Display for Failure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Failure::Short { at } => write!(f, "the input ends at {at}"),
            Failure::Mismatch(a, b) => write!(f, "expected {a:08x}, found {b:08x}"),
        }
    }
}

pub fn checksum(bytes: &[u8]) -> u32 {
    let mut c = !0u32;
    for &byte in bytes {
        c = TABLE[((c ^ u32::from(byte)) & 0xFF) as usize] ^ (c >> 8);
    }
    !c
}

pub fn read_u32(bytes: &[u8], at: usize) -> Result<u32, Failure> {
    let end = at + 4;
    if end > bytes.len() {
        return Err(Failure::Short { at: bytes.len() });
    }
    let mut value = 0;
    for &byte in &bytes[at..end] {
        value = value << 8 | u32::from(byte);
    }
    Ok(value)
}

pub fn verify(bytes: &[u8], expected: u32) -> Result<(), Failure> {
    let found = checksum(bytes);
    if found == expected { Ok(()) } else { Err(Failure::Mismatch(expected, found)) }
}

pub fn plain(seed: u64) -> u64 {
    let mut store = Store::new();
    for i in 0..4u32 {
        let shape = if i % 2 == 0 { Shape::Circle { radius: i } } else { Shape::Boxed(Box::new(Shape::Empty), i) };
        store.add(&format!("shape {i}"), shape);
    }
    let found = store.largest().map_or(0, |shape| shape.size());
    doubled!(found).wrapping_mul(31).wrapping_add(seed).wrapping_add(1000)
}

pub fn nested(bytes: &[u8]) -> u64 {
    const LIMIT: usize = 16;
    fn step(sum: u64, byte: u8) -> u64 {
        sum.rotate_left(5) ^ u64::from(byte)
    }
    let mut sum = 2000;
    for &byte in bytes.iter().take(LIMIT) {
        sum = step(sum, byte);
    }
    sum
}

pub fn run(seed: u64) -> u64 {
    let bytes = seed.to_le_bytes();
    let first = read_u32(&bytes, 0).map_or(0, u64::from);
    let is_right = verify(&bytes, checksum(&bytes)).is_ok();
    plain(first).wrapping_add(nested(&bytes)).wrapping_add(u64::from(is_right)).wrapping_add(SCALE * u64::from(checksum(&bytes)))
}
"#;

const DANGER: &str = r#"// Counts work that some threads hand in and others finish.

variant finish_early;
param ITEMS: u64 = 2;

shared submitted: u64 = 0;
shared completed: u64 = 0;

pub fn submit(n: u64) {
    let mut left = n;
    while left > 0 {
        let _ = fetch submitted += 1;
        left -= 1;
    }
}

pub fn complete(n: u64) {
    let mut left = n;
    while left > 0 {
        let cur = load completed;
        if !finish_early {
            let _ = load submitted until |s| s > cur;
        }
        let _ = fetch completed += 1;
        left -= 1;
    }
}

pub fn run(seed: u64) -> u64 {
    submit(3);
    complete(2);
    let left = load submitted - load completed;
    left.wrapping_mul(7).wrapping_add(seed).wrapping_add(1000)
}

invariant conservation: completed <= submitted;

proc Producer {
    submit(ITEMS);
}

proc Consumer {
    complete(ITEMS);
}

expect [] => pass;
expect [finish_early] => violates conservation;
"#;

const FAR: &str = "
pub struct Far;
impl crate::m316::Measure for Far {
    fn size(&self) -> u64 {
        3
    }
}
";

const HEADER_CONST: &str = "
pub const BUF_LEN: usize = 4;
pub struct SizedBuf {
    pub data: [u8; BUF_LEN],
}
pub fn buf_len(buf: &SizedBuf) -> usize {
    buf.data.len()
}
";

struct Package {
    dir: PathBuf,
}

impl Package {
    /// The modules in Rust are `m0`, `m1` and so on, and those in Danger `d0`, `d1` and so on.
    fn new(name: &str, rust: usize, danger: usize) -> Self {
        let dir = std::env::temp_dir().join(format!("speed-{name}-{}", std::process::id()));
        fs::create_dir_all(dir.join("src")).unwrap();
        fs::write(dir.join("Cargo.toml"), format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2021\"\n")).unwrap();
        // A crate with a build script is copied before it is built, as most large ones are.
        fs::write(dir.join("build.rs"), "fn main() { println!(\"cargo:rerun-if-changed=build.rs\"); }\n").unwrap();
        let write = |file: String, text: String| fs::write(dir.join("src").join(file), text).unwrap();
        let mut names = Vec::new();
        for n in 0..rust {
            // A few files also implement a trait of another one.
            let extra = if (320..323).contains(&n) {
                FAR
            } else if n == 333 {
                HEADER_CONST
            } else {
                ""
            };
            write(format!("m{n}.rs"), RUST.replace("@N@", &n.to_string()) + extra);
            names.push(format!("m{n}"));
        }
        for n in 0..danger {
            write(format!("d{n}.dg"), DANGER.into());
            names.push(format!("d{n}"));
        }
        let modules: String = names.iter().map(|name| format!("mod {name};\n")).collect();
        let runs: String = names.iter().map(|name| format!("    {name}::run,\n")).collect();
        let count = names.len();
        write(
            "main.rs".into(),
            format!("{modules}\nstatic RUNS: [fn(u64) -> u64; {count}] = [\n{runs}];\n\nfn main() {{\n    let mut sum = 1u64;\n    for run in RUNS {{\n        sum = run(sum);\n    }}\n    println!(\"{{sum}}\");\n}}\n"),
        );
        Self { dir }
    }

    fn lines(&self) -> usize {
        fs::read_dir(self.dir.join("src")).unwrap().flatten().map(|file| fs::read_to_string(file.path()).unwrap().lines().count()).sum()
    }

    fn danger(&self, args: &[&str]) -> (Duration, String) {
        let mut command = start::with_toolchain();
        command.args(args).current_dir(&self.dir).env("DANGER_TARGET_DIR", self.dir.join("target")).env("MIR_CACHE", Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target/mir"));
        let started = Instant::now();
        let out = command.output().unwrap();
        let taken = started.elapsed();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        (taken, String::from_utf8_lossy(&out.stdout).trim().to_owned())
    }

    fn build(&self) -> (Duration, String) {
        let (taken, program) = self.danger(&["fast"]);
        let out = std::process::Command::new(program.lines().last().unwrap()).output().unwrap();
        (taken, String::from_utf8_lossy(&out.stdout).trim().to_owned())
    }

    /// The middle one of many edits, each of which has to change what the program prints.
    fn edit(&self, file: &str, old: &str, new: impl Fn(u32) -> String) -> Duration {
        self.edit_all(file, &[old], |_, n| new(n))
    }

    /// The same for an edit in several places.
    fn edit_all(&self, file: &str, old: &[&str], new: impl Fn(usize, u32) -> String) -> Duration {
        let path = self.dir.join("src").join(file);
        let text = fs::read_to_string(&path).unwrap();
        for old in old {
            assert_eq!(text.matches(old).count(), 1, "{old}");
        }
        let (mut last, mut times) = (self.build().1, Vec::new());
        for n in 1..=EDITS {
            let edited = old.iter().enumerate().fold(text.clone(), |text, (index, old)| text.replace(old, &new(index, n)));
            fs::write(&path, edited).unwrap();
            let (taken, printed) = self.build();
            assert_ne!(printed, last, "{file}: an edit was missed");
            last = printed;
            times.push(taken);
        }
        fs::write(&path, &text).unwrap();
        times.sort();
        times[times.len() / 2]
    }

    /// The median for giving a type of one file another name there and in a file that uses it.
    fn rename_across(&self, own: &str, user: &str) -> Duration {
        let paths = [own, user].map(|file| self.dir.join("src").join(file));
        let texts = paths.clone().map(|path| fs::read_to_string(path).unwrap());
        let module = own.trim_end_matches(".rs");
        let (mut last, mut times) = (String::new(), Vec::new());
        for n in 0..=EDITS {
            let made = format!("\n#[derive(Clone, Debug)]\npub struct Moved{n} {{\n    pub a: u64,\n}}\n");
            let used = format!("\nuse crate::{module}::Moved{n};\npub fn moved() -> Moved{n} {{\n    Moved{n} {{ a: {n} }}\n}}\n");
            let run = "pub fn run(seed: u64) -> u64 {";
            assert_eq!(texts[1].matches(run).count(), 1);
            fs::write(&paths[0], format!("{}{made}", texts[0])).unwrap();
            fs::write(&paths[1], texts[1].replace(run, &format!("{run}\n    let seed = seed ^ moved().a;")) + &used).unwrap();
            let (taken, printed) = self.build();
            assert_ne!(printed, last, "{own}: an edit was missed");
            last = printed;
            // The first adds the type.
            if n > 0 {
                times.push(taken);
            }
        }
        for (path, text) in paths.iter().zip(&texts) {
            fs::write(path, text).unwrap();
        }
        times.sort();
        times[times.len() / 2]
    }

    /// The median for a file that gets another name, which another one uses.
    fn rename_file(&self, user: &str) -> Duration {
        let source = self.dir.join("src");
        let (main, user) = (source.join("main.rs"), source.join(user));
        let texts = [&main, &user].map(|path| fs::read_to_string(path).unwrap());
        let mut times = Vec::new();
        let mut last = self.build().1;
        for n in 0..=EDITS {
            let _ = fs::remove_file(source.join(format!("named{}.rs", n.wrapping_sub(1))));
            let code = format!("pub fn named(x: u64) -> u64 {{\n    assert!(x != 77);\n    x ^ {}\n}}\n", n + 1);
            fs::write(source.join(format!("named{n}.rs")), code).unwrap();
            fs::write(&main, format!("mod named{n};\n{}", texts[0])).unwrap();
            let run = "pub fn run(seed: u64) -> u64 {";
            let used = format!("{run}\n    let seed = crate::named{n}::named(seed % 50);");
            fs::write(&user, texts[1].replace(run, &used)).unwrap();
            let (taken, printed) = self.build();
            assert_ne!(printed, last, "another name for a file was missed");
            last = printed;
            // The first adds the file.
            if n > 0 {
                times.push(taken);
            }
        }
        fs::write(&main, &texts[0]).unwrap();
        fs::write(&user, &texts[1]).unwrap();
        fs::remove_file(source.join(format!("named{EDITS}.rs"))).unwrap();
        times.sort();
        times[times.len() / 2]
    }

    /// The median for one more file, which another one uses.
    fn add_files(&self, user: &str) -> Duration {
        let source = self.dir.join("src");
        let (main, user) = (source.join("main.rs"), source.join(user));
        let texts = [&main, &user].map(|path| fs::read_to_string(path).unwrap());
        let (mut modules, mut last, mut times) = (String::new(), self.build().1, Vec::new());
        for n in 1..=EDITS {
            let text = format!("use std::fmt;\n\npub struct Extra(pub u64);\n\nimpl fmt::Display for Extra {{\n    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {{\n        write!(f, \"{{}}\", self.0)\n    }}\n}}\n\npub fn extra() -> u64 {{\n    Extra({n}).0\n}}\n");
            fs::write(source.join(format!("extra{n}.rs")), text).unwrap();
            modules += &format!("mod extra{n};\n");
            fs::write(&main, format!("{modules}{}", texts[0])).unwrap();
            let run = "pub fn run(seed: u64) -> u64 {";
            fs::write(&user, texts[1].replace(run, &format!("{run}\n    let seed = seed ^ crate::extra{n}::extra();"))).unwrap();
            let (taken, printed) = self.build();
            assert_ne!(printed, last, "a new file was missed");
            last = printed;
            times.push(taken);
        }
        fs::write(&main, &texts[0]).unwrap();
        fs::write(&user, &texts[1]).unwrap();
        times.sort();
        times[times.len() / 2]
    }
}

impl Drop for Package {
    fn drop(&mut self) {
        let _ = start::with_toolchain().args(["daemon", "stop"]).current_dir(&self.dir).env("DANGER_TARGET_DIR", self.dir.join("target")).output();
        let _ = fs::remove_dir_all(&self.dir);
    }
}

#[test]
#[ignore = "needs a Rattle toolchain and a quiet machine"]
fn an_edit_of_a_large_package_is_quick() {
    let mut slow = Vec::new();
    let rust = Package::new("large", 600, 0);
    let danger = Package::new("mixed", 200, 100);
    for (package, name, edits) in [
        (
            &rust,
            "Rust",
            &[
                ("a function", "m300.rs", "wrapping_add(1000)", "wrapping_add(@)"),
                ("a function with items in its body", "m301.rs", "let mut sum = 2000;", "let mut sum = @;"),
                ("a function in the root", "main.rs", "let mut sum = 1u64;", "let mut sum = @u64;"),
                ("a constant", "m302.rs", "const SCALE: u64 = 3;", "const SCALE: u64 = @;"),
                ("a static", "m303.rs", "TABLE: [u32; 256] = table();", "TABLE: [u32; 256] = [@; 256];"),
                ("a `const fn`", "m304.rs", "0xEDB8_8320 ^", "0xEDB8_@ ^"),
                ("a constant in a function's body", "m305.rs", "const LIMIT: usize = 16;", "const LIMIT: usize = @ % 7 + 1;"),
                ("a function in a function's body", "m306.rs", "sum.rotate_left(5) ^", "sum.rotate_left(5) ^ @ ^"),
                (
                    "a new function",
                    "m307.rs",
                    "pub fn run(seed: u64) -> u64 {",
                    "fn added@(x: u64) -> u64 { x ^ @ }\npub fn run(seed: u64) -> u64 {\n    let seed = added@(seed);",
                ),
            ][..],
        ),
        (
            &danger,
            "Rust with Danger",
            &[
                ("a function in Danger", "d50.dg", "wrapping_add(1000)", "wrapping_add(@)"),
                ("a function in Rust", "m100.rs", "wrapping_add(1000)", "wrapping_add(@)"),
            ][..],
        ),
    ] {
        println!("{name}, {} lines: built in {:.1?}", package.lines(), package.build().0);
        for (what, file, old, new) in edits {
            let taken = package.edit(file, old, |n| new.replace('@', &(3000 + n).to_string()));
            println!("  {what}: {taken:.1?}");
            if taken > PROMISED {
                slow.push(format!("{name}, {what}: {taken:.1?}"));
            }
        }
    }
    let run = "pub fn run(seed: u64) -> u64 {";
    // Each edit keeps what the ones before it added. `@` is its number.
    for (what, file, added, used) in [
        (
            "one more type with a `new`, and its use",
            "m308.rs",
            "pub struct Added@(u64);\nimpl Added@ {\n    pub fn new() -> Self {\n        Added@(@)\n    }\n}\n",
            "Added@::new().0",
        ),
        (
            "one more type that derives `Debug`, and its use",
            "m312.rs",
            "#[derive(Clone, Debug)]\npub struct Shown@ {\n    at: u64,\n}\n",
            "(@ + format!(\"{:?}\", Shown@ { at: @ }.clone()).len() as u64)",
        ),
        ("one more constant, and its use", "m309.rs", "pub const ADDED@: u64 = 5 + @;\n", "ADDED@"),
        ("one more `type`, and its use", "m310.rs", "pub type Added@ = u64;\n", "(@ as Added@)"),
        (
            "one more impl of a type, and its use",
            "m311.rs",
            "impl Shape {\n    pub fn added@(&self) -> u64 {\n        @\n    }\n}\n",
            "Shape::Empty.added@()",
        ),
    ] {
        let taken = rust.edit(file, run, |n| {
            let items: String = (1..=n).map(|n| added.replace('@', &n.to_string())).collect();
            format!("{items}{run}\n    let seed = seed ^ {};", used.replace('@', &n.to_string()))
        });
        println!("  {what}: {taken:.1?}");
        if taken > PROMISED {
            slow.push(format!("{what}: {taken:.1?}"));
        }
    }
    // Each of these changes an item of a file that has a macro, computed constants and derives.
    let named = "    names: HashMap<String, usize>,\n}";
    let made = "names: HashMap::new() }";
    let store = "impl<T: Measure + Clone> Store<T> {";
    for (what, file, old, new) in [
        (
            "a field of a type that derives `Debug`",
            "m313.rs",
            [named, made],
            ["    names: HashMap<String, usize>,\n    more: [u64; @],\n}", "names: HashMap::new(), more: [1; @] }"],
        ),
        (
            "a variant of a type that derives `Debug`",
            "m314.rs",
            ["    Mismatch(u32, u32),", "            Failure::Mismatch(a, b)"],
            ["    Mismatch(u32, u32),\n    Other@,", "            Failure::Other@ => write!(f, \"other\"),\n            Failure::Mismatch(a, b)"],
        ),
        (
            "an impl before one like it",
            "m315.rs",
            [store, made],
            ["impl<T> Store<T> {\n    pub fn before(&self) -> u64 {\n        @\n    }\n}\n\nimpl<T: Measure + Clone> Store<T> {", "names: HashMap::new() }"],
        ),
        (
            "another name for a type that derives `Debug`",
            "m317.rs",
            [store, made],
            ["#[derive(Clone, Debug)]\npub struct Named@ {\n    pub a: u64,\n}\n\npub fn named() -> Named@ {\n    Named@ { a: @ }\n}\n\nimpl<T: Measure + Clone> Store<T> {", "names: HashMap::new() }"],
        ),
        (
            "a method of a trait that other files implement",
            "m316.rs",
            ["    fn larger(&self, other: &Self) -> bool {", made],
            ["    fn added@(&self) -> u64 {\n        @\n    }\n    fn larger(&self, other: &Self) -> bool {", "names: HashMap::new() }"],
        ),
        (
            "another name for a constant",
            "m318.rs",
            [store, made],
            ["pub const RENAMED_@: u64 = 5 + @;\n\npub fn uses_const() -> u64 {\n    RENAMED_@\n}\n\nimpl<T: Measure + Clone> Store<T> {", "names: HashMap::new() }"],
        ),
        (
            "another name for a type alias",
            "m319.rs",
            [store, made],
            ["pub type RenamedAlias@ = u64;\n\npub fn uses_alias(x: RenamedAlias@) -> u64 {\n    x ^ @\n}\n\nimpl<T: Measure + Clone> Store<T> {", "names: HashMap::new() }"],
        ),
        (
            "another name for a trait",
            "m324.rs",
            [store, made],
            ["pub trait RenamedTrait@ {\n    fn tag(&self) -> u64;\n}\n\nimpl RenamedTrait@ for Shape {\n    fn tag(&self) -> u64 {\n        @\n    }\n}\n\npub fn uses_trait() -> u64 {\n    Shape::Empty.tag()\n}\n\nimpl<T: Measure + Clone> Store<T> {", "names: HashMap::new() }"],
        ),
        (
            "another name for a `pub use`",
            "m325.rs",
            [store, made],
            ["pub use crate::m324::Shape as ExportedShape@;\n\npub fn uses_export() -> ExportedShape@ {\n    ExportedShape@::Circle { radius: @ }\n}\n\nimpl<T: Measure + Clone> Store<T> {", "names: HashMap::new() }"],
        ),
        (
            "another name for a type with an associated constant",
            "m326.rs",
            [store, made],
            ["pub struct WithConst@(u64);\n\nimpl WithConst@ {\n    pub const FACTOR: u64 = 5 + @;\n}\n\npub fn uses_with_const() -> u64 {\n    WithConst@::FACTOR\n}\n\nimpl<T: Measure + Clone> Store<T> {", "names: HashMap::new() }"],
        ),
        (
            "another name for a trait with an associated constant",
            "m327.rs",
            [store, made],
            ["pub trait TraitWithConst@ {\n    const TAG: u64;\n    const DEFAULT: u64 = 1 + @;\n    fn tag(&self) -> u64;\n}\n\nimpl TraitWithConst@ for Shape {\n    const TAG: u64 = @;\n    fn tag(&self) -> u64 {\n        Self::TAG ^ Self::DEFAULT\n    }\n}\n\npub fn uses_trait_const() -> u64 {\n    Shape::Empty.tag()\n}\n\nimpl<T: Measure + Clone> Store<T> {", "names: HashMap::new() }"],
        ),
        (
            "the header of a function in a function's body",
            "m328.rs",
            ["    fn step(sum: u64, byte: u8) -> u64 {\n        sum.rotate_left(5) ^ u64::from(byte)\n    }\n    let mut sum = 2000;\n    for &byte in bytes.iter().take(LIMIT) {\n        sum = step(sum, byte);", made],
            ["    fn step@(sum: u64, byte: u8, extra: u64) -> u64 {\n        sum.rotate_left(5) ^ u64::from(byte) ^ extra\n    }\n    let mut sum = 2000;\n    for &byte in bytes.iter().take(LIMIT) {\n        sum = step@(sum, byte, @);", "names: HashMap::new() }"],
        ),
        (
            "the header of a constant in a function's body",
            "m329.rs",
            ["    const LIMIT: usize = 16;\n    fn step(sum: u64, byte: u8) -> u64 {\n        sum.rotate_left(5) ^ u64::from(byte)\n    }\n    let mut sum = 2000;\n    for &byte in bytes.iter().take(LIMIT) {", made],
            ["    const LIMIT@: usize = 8 + (@ % 7);\n    fn step(sum: u64, byte: u8) -> u64 {\n        sum.rotate_left(5) ^ u64::from(byte)\n    }\n    let mut sum = 2000;\n    for &byte in bytes.iter().take(LIMIT@) {", "names: HashMap::new() }"],
        ),
        (
            "a trait's associated type and constant",
            "m332.rs",
            [store, made],
            ["pub trait LocalSpec {\n    type Out@;\n    const TAG@: u64 = 1 + @;\n    fn spec(&self) -> Self::Out@;\n}\n\nimpl LocalSpec for Shape {\n    type Out@ = u64;\n    fn spec(&self) -> u64 {\n        Self::TAG@\n    }\n}\n\npub fn uses_spec() -> u64 {\n    Shape::Empty.spec()\n}\n\nimpl<T: Measure + Clone> Store<T> {", "names: HashMap::new() }"],
        ),
        (
            "another bound of a generic impl",
            "m334.rs",
            [store, made],
            ["impl<T: Measure + Clone> Store<T>\nwhere\n    [u8; @]: Copy,\n{", made],
        ),
        (
            "another name for a trait that every type has",
            "m337.rs",
            [store, made],
            ["pub trait Every@ {\n    fn every(&self) -> u64;\n}\n\nimpl<T> Every@ for T {\n    fn every(&self) -> u64 {\n        @\n    }\n}\n\npub fn uses_every() -> u64 {\n    Shape::Empty.every()\n}\n\nimpl<T: Measure + Clone> Store<T> {", made],
        ),
        (
            "another name for a static",
            "m338.rs",
            [store, made],
            ["pub static COUNT_@: u64 = 5 + @;\n\npub fn uses_static() -> u64 {\n    COUNT_@\n}\n\nimpl<T: Measure + Clone> Store<T> {", made],
        ),
        (
            "another name for an async function",
            "m339.rs",
            [store, made],
            ["async fn later_@(x: u64) -> u64 {\n    x + @\n}\n\npub fn size_later() -> usize {\n    std::mem::size_of_val(&later_@(3)).min(1)\n}\n\nimpl<T: Measure + Clone> Store<T> {", made],
        ),
        (
            "another bound of a trait's impl",
            "m340.rs",
            [store, made],
            ["pub trait Bound@ {}\n\nimpl Bound@ for u8 {}\n\npub trait Extra {\n    fn extra(&self) -> u64;\n}\n\nimpl<T: Bound@> Extra for T {\n    fn extra(&self) -> u64 {\n        @\n    }\n}\n\npub fn uses_extra() -> u64 {\n    5u8.extra()\n}\n\nimpl<T: Measure + Clone> Store<T> {", made],
        ),
        (
            "a comment on a type, and a lint",
            "m335.rs",
            [store, "pub enum Shape {"],
            [store, "/// It is number @.\n#[allow(dead_code, reason = \"@\")]\npub enum Shape {"],
        ),
        (
            "a constant that a header reads",
            "m333.rs",
            ["pub const BUF_LEN: usize = 4;", made],
            ["pub const BUF_LEN: usize = 4 + @;", "names: HashMap::new() }"],
        ),
    ] {
        let text = [old[0], old[1], run];
        let taken = rust.edit_all(file, &text, |index, n| match index {
            2 => format!("{run}\n    let seed = seed ^ {n};"),
            _ => new[index].replace('@', &n.to_string()),
        });
        println!("  {what}: {taken:.1?}");
        if taken > PROMISED {
            slow.push(format!("{what}: {taken:.1?}"));
        }
    }
    let traits = ["Binary", "LowerExp", "LowerHex", "Octal", "Pointer", "UpperExp", "UpperHex", "Write"];
    let taken = rust.edit_all("m336.rs", &[store, run], |index, n| {
        if index == 1 {
            return format!("{run}\n    let seed = seed ^ {n};");
        }
        let one = |name: &&str| match *name {
            "Write" => "impl std::fmt::Write for Shape {\n    fn write_str(&mut self, _: &str) -> std::fmt::Result {\n        Ok(())\n    }\n}\n\n".to_owned(),
            name => format!("impl std::fmt::{name} for Shape {{\n    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {{\n        f.write_str(\"{name}\")\n    }}\n}}\n\n"),
        };
        traits.iter().take(n as usize).map(one).collect::<String>() + store
    });
    println!("  one more trait of the library for a type: {taken:.1?}");
    if taken > PROMISED {
        slow.push(format!("one more trait of the library for a type: {taken:.1?}"));
    }
    let taken = rust.rename_across("m330.rs", "m331.rs");
    println!("  another name for a type that two files use: {taken:.1?}");
    if taken > PROMISED {
        slow.push(format!("another name for a type that two files use: {taken:.1?}"));
    }
    let taken = rust.add_files("m341.rs");
    println!("  one more file, and its use: {taken:.1?}");
    if taken > PROMISED {
        slow.push(format!("one more file, and its use: {taken:.1?}"));
    }
    let derived = "#[derive(Debug)]\npub enum Failure";
    let taken = rust.edit_all("m305.rs", &[derived, run], |index, n| match index {
        0 if n % 2 == 1 => "#[derive(Debug, Clone, PartialEq)]\npub enum Failure".to_owned(),
        0 => "#[derive(Debug, Clone)]\npub enum Failure".to_owned(),
        _ => format!("{run}\n    let seed = seed ^ {n};"),
    });
    println!("  a derive that comes and goes: {taken:.1?}");
    if taken > PROMISED {
        slow.push(format!("a derive that comes and goes: {taken:.1?}"));
    }
    let taken = rust.rename_file("m342.rs");
    println!("  another name for a file, and its use: {taken:.1?}");
    if taken > PROMISED {
        slow.push(format!("another name for a file, and its use: {taken:.1?}"));
    }
    let taken = rust.edit("m303.rs", run, |n| {
        format!("const MIX{n}: u64 = mix{n}({n});\n\nconst fn mix{n}(it: u64) -> u64 {{\n    it * 3 + 1\n}}\n\n{run}\n    let seed = seed ^ MIX{n} ^ mix{n}(5);")
    });
    println!("  a new `const fn`, and its use: {taken:.1?}");
    if taken > PROMISED {
        slow.push(format!("a new `const fn`, and its use: {taken:.1?}"));
    }
    let taken = rust.edit("m304.rs", run, |n| {
        format!("macro_rules! mixed {{\n    ($e:expr) => {{\n        $e ^ {n}\n    }};\n}}\n\n{run}\n    let seed = mixed!(seed);")
    });
    println!("  a macro's rules: {taken:.1?}");
    if taken > PROMISED {
        slow.push(format!("a macro's rules: {taken:.1?}"));
    }
    // Such a script has to run after each edit.
    fs::write(rust.dir.join("build.rs"), "fn main() { println!(\"cargo:rustc-cfg=told\"); }\n").unwrap();
    let taken = rust.edit("m302.rs", run, |n| format!("{run}\n    let seed = seed ^ {n};"));
    println!("  a function beside a build script that names no input: {taken:.1?}");
    if taken > PROMISED {
        slow.push(format!("a function beside a build script that names no input: {taken:.1?}"));
    }
    assert!(slow.is_empty(), "slower than {PROMISED:?}: {slow:#?}");
}
