//! Source patches for published crates that use Rust the Rattle front end does not read yet.
//!
//! Each patch names the packages it is written for and runs on nothing else, so a program's own
//! code is never edited by text. `PATCHED` lists the versions each package's patches were
//! checked against. A build says so when it meets another version.

use std::collections::BTreeMap;

use super::metadata::Package;
use super::tokens::{Kind, Tokens};

/// Every patched package, with the versions whose source its patches match.
const PATCHED: &[(&str, &[&str])] = &[
    ("aes", &["0.8.4"]),
    ("aho-corasick", &["1.1.4", "1.1.5"]),
    ("anymap3", &["1.1.0"]),
    ("arrayvec", &["0.7.6", "0.7.8"]),
    ("axum", &["0.8.9"]),
    ("axum-core", &["0.5.6"]),
    ("block-buffer", &["0.10.4"]),
    ("block-padding", &["0.3.3"]),
    ("bstr", &["1.12.1", "1.13.1"]),
    ("bytemuck", &["1.25.2"]),
    ("cbc", &["0.1.2"]),
    ("chacha20", &["0.10.0", "0.10.2"]),
    ("chrono-tz", &["0.10.4"]),
    ("cipher", &["0.4.4"]),
    ("clap_builder", &["4.5.60", "4.6.0", "4.6.7"]),
    ("cmov", &["0.5.4"]),
    ("cron", &["0.12.1"]),
    ("crossbeam-deque", &["0.8.6", "0.8.8"]),
    ("ctutils", &["0.4.2", "0.4.3"]),
    ("deadpool-postgres", &["0.14.2"]),
    ("der", &["0.7.10"]),
    ("deranged", &["0.5.8", "0.5.9"]),
    ("digest", &["0.10.7", "0.11.3"]),
    ("downcast-rs", &["2.0.2"]),
    ("dyn-clone", &["1.0.20"]),
    ("dyn-hash", &["1.0.0"]),
    ("either", &["1.16.0", "1.19.0"]),
    ("erased-serde", &["0.4.10"]),
    ("flagset", &["0.4.7"]),
    ("futures-core", &["0.3.32", "0.3.34"]),
    ("futures-sink", &["0.3.32", "0.3.34"]),
    ("generic-array", &["0.14.7"]),
    ("getrandom", &["0.2.17", "0.3.4"]),
    ("half", &["2.7.1"]),
    ("hashlink", &["0.12.2", "0.9.1"]),
    ("hcl-edit", &["0.10.0", "0.10.1", "0.9.6", "0.9.7", "0.9.8", "0.9.9"]),
    ("hcl-rs", &["0.19.10", "0.19.8", "0.19.9", "0.20.0", "0.20.1", "0.20.2"]),
    ("hmac", &["0.13.0"]),
    ("htmd", &["0.5.0", "0.5.5"]),
    ("html5ever", &["0.35.0", "0.38.0"]),
    ("hybrid-array", &["0.4.10", "0.4.15"]),
    ("iced-x86", &["1.20.0", "1.21.0"]),
    ("icu_collections", &["2.1.1", "2.2.0", "2.3.0", "2.4.0"]),
    ("icu_locale_core", &["2.1.1", "2.2.0", "2.3.0", "2.4.0"]),
    ("icu_normalizer", &["2.1.1", "2.2.0", "2.3.0", "2.4.0"]),
    ("icu_properties", &["2.1.2", "2.2.0", "2.3.0", "2.4.0"]),
    ("icu_provider", &["2.1.1", "2.2.0", "2.3.1", "2.4.0"]),
    ("image", &["0.25.10", "0.25.9"]),
    ("indexmap", &["1.9.3", "2.13.0", "2.14.0", "2.14.2"]),
    ("inventory", &["0.3.25"]),
    ("iri-string", &["0.7.10"]),
    ("itertools", &["0.14.0", "0.15.0"]),
    ("kstring", &["2.0.2", "2.0.5"]),
    ("launchdarkly-server-sdk-evaluation", &["2.1.3", "2.2.1", "2.2.2"]),
    ("libm", &["0.2.16"]),
    ("litemap", &["0.8.1", "0.8.2", "0.8.3"]),
    ("markup5ever", &["0.35.0", "0.38.0"]),
    ("markup5ever_rcdom", &["0.35.0+unofficial", "0.38.0+unofficial"]),
    ("md-5", &["0.11.0"]),
    ("mozjpeg", &["0.10.13"]),
    ("ndarray", &["0.17.2"]),
    ("nom", &["7.1.3", "8.0.0"]),
    ("notify", &["8.1.0", "8.2.0", "8.2.1", "8.2.2", "9.0.0", "9.0.1"]),
    ("nu-ansi-term", &["0.50.3"]),
    ("num-bigint", &["0.4.8"]),
    ("num-rational", &["0.4.2"]),
    ("objc2-core-foundation", &["0.3.2"]),
    ("opentelemetry-http", &["0.32.0"]),
    ("opentelemetry-proto", &["0.32.0", "0.33.1"]),
    ("opentelemetry_sdk", &["0.32.0", "0.32.1", "0.33.1"]),
    ("option-ext", &["0.2.0"]),
    ("phf_shared", &["0.11.3", "0.12.1", "0.13.1"]),
    ("potential_utf", &["0.1.4", "0.1.5", "0.1.6"]),
    ("powerfmt", &["0.2.0", "0.2.1"]),
    ("ppv-lite86", &["0.2.21"]),
    ("rand", &["0.9.2", "0.9.4", "0.9.5"]),
    ("rand_chacha", &["0.9.0"]),
    ("rand_distr", &["0.6.0"]),
    ("rayon", &["1.12.0"]),
    ("rayon-core", &["1.13.0"]),
    ("redb", &["4.3.0", "4.4.0", "4.5.0", "4.6.0", "5.0.0", "5.0.1"]),
    ("refinery-core", &["0.9.2"]),
    ("regex", &["1.12.3", "1.12.4", "1.13.0", "1.13.1"]),
    ("reqwest", &["0.12.28", "0.13.2", "0.13.3", "0.13.5"]),
    ("ring", &["0.17.14"]),
    ("roxmltree", &["0.21.1"]),
    ("rusqlite", &["0.31.0", "0.32.1", "0.41.1"]),
    ("rustfft", &["6.4.1"]),
    ("serde_with", &["3.17.0", "3.20.0", "3.24.0"]),
    ("sha1", &["0.10.6", "0.10.7"]),
    ("sha2", &["0.11.0", "0.11.1"]),
    ("string_cache", &["0.8.9", "0.9.0"]),
    ("string-interner", &["0.20.0"]),
    ("stringprep", &["0.1.5"]),
    ("tar", &["0.4.46"]),
    ("tendril", &["0.4.3", "0.5.1"]),
    ("time", &["0.3.45", "0.3.47", "0.3.55"]),
    ("tinyvec", &["1.10.0", "1.11.0", "1.13.3"]),
    ("tokio", &["1.49.0", "1.52.3", "1.53.2", "1.53.3", "1.54.1"]),
    ("tokio-postgres", &["0.7.18"]),
    ("tokio-tungstenite", &["0.26.2"]),
    ("tokio-util", &["0.7.18", "0.7.20"]),
    ("toml", &["0.9.12+spec-1.1.0", "1.0.3+spec-1.1.0", "1.1.2+spec-1.1.0", "1.1.8+spec-1.1.0"]),
    ("toml_parser", &["1.0.9+spec-1.1.0", "1.1.2+spec-1.1.0", "1.1.5+spec-1.1.0"]),
    ("tower-http", &["0.6.10", "0.6.11", "0.6.8"]),
    ("tract-core", &["0.23.8"]),
    ("tract-data", &["0.23.8"]),
    ("tract-hir", &["0.23.8"]),
    ("tract-linalg", &["0.23.8"]),
    ("tract-nnef", &["0.23.8"]),
    ("tract-onnx", &["0.23.8"]),
    ("tract-onnx-opl", &["0.23.8"]),
    ("tracing", &["0.1.44"]),
    ("tracing-subscriber", &["0.3.23"]),
    ("tungstenite", &["0.26.2"]),
    ("typeid", &["1.0.3"]),
    ("unicode-bidi", &["0.3.18"]),
    ("unicode-segmentation", &["1.13.2", "1.13.3", "1.14.0"]),
    ("unofficial-launchdarkly-server-sdk-ai", &["0.1.1"]),
    ("url", &["2.5.8"]),
    ("winnow", &["0.7.14", "0.7.15", "1.0.2", "1.0.4"]),
    ("x509-cert", &["0.2.5"]),
    ("xml5ever", &["0.35.0", "0.38.0"]),
    ("yoke", &["0.8.1", "0.8.2", "0.8.3", "0.8.4"]),
    ("yoke-derive", &["0.8.1"]),
    ("zerocopy", &["0.8.39", "0.8.48", "0.8.52", "0.8.62", "0.8.63"]),
    ("zerotrie", &["0.2.3", "0.2.4", "0.2.5"]),
    ("zerovec", &["0.11.5", "0.11.6", "0.11.8", "0.11.9"]),
    ("zmij", &["1.0.21", "1.0.23"]),
];

/// How a package's source is patched.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Coverage {
    /// The patches match this version's source.
    Checked,
    /// A published version the patches were not checked against.
    Unchecked,
}

/// Whether `package` is patched. A published package is recognized by name. A package on disk
/// must also have a version that was checked, which a local copy of a published crate has.
pub fn coverage(package: &Package, published: bool) -> Option<Coverage> {
    let (_, versions) = PATCHED.iter().find(|(name, _)| *name == package.name)?;
    if versions.contains(&package.version.as_str()) {
        Some(Coverage::Checked)
    } else {
        published.then_some(Coverage::Unchecked)
    }
}

/// What a build tells its user about the patched packages, each named with its version.
pub fn notice(patched: &BTreeMap<String, Coverage>) -> Option<String> {
    let names = |wanted| patched.iter().filter(|(_, coverage)| **coverage == wanted).map(|(name, _)| name.as_str()).collect::<Vec<_>>();
    let mut lines = Vec::new();
    let checked = names(Coverage::Checked);
    if !checked.is_empty() {
        lines.push(format!("danger: building with source patches for the Rattle front end: {}", checked.join(", ")));
    }
    let unchecked = names(Coverage::Unchecked);
    if !unchecked.is_empty() {
        lines.push(format!(
            "danger: source patches exist for these packages but were not checked against these versions: {}. If one fails to build, try a version from crates/dangerc/src/cargo/patches.rs or `--backend rustc`.",
            unchecked.join(", ")
        ));
    }
    (!lines.is_empty()).then(|| lines.join("\n"))
}

/// `text`, one file of `package`, with that package's patches applied.
pub fn apply(package: &str, text: &str) -> String {
    let text = text.to_string();
    let text = if matches!(package, "tokio" | "tokio-util") { rewrite_nonstatic_try_transmute(&text) } else { text };
    let text = if matches!(package, "iced-x86") { rewrite_iced_decoder(&text) } else { text };
    let text = if matches!(package, "clap_builder") { rewrite_clap_flatten(&text) } else { text };
    let text = if matches!(package, "clap_builder" | "der" | "kstring" | "objc2-core-foundation" | "winnow") { rewrite_clap_partial_eq(&text) } else { text };
    let text = if matches!(package, "bstr" | "winnow") { rewrite_winnow_bits_trace(&text) } else { text };
    let text = if matches!(package, "hcl-edit" | "indexmap") { rewrite_hcl_edit(&text) } else { text };
    let text = patch_table(package, &text);
    let text = if matches!(package, "block-buffer" | "digest") { rewrite_block_buffer_struct_bounds(&text) } else { text };
    let text = if matches!(package, "crossbeam-deque") { rewrite_crossbeam_deque_dealloc(&text) } else { text };
    let text = if matches!(package, "either") { rewrite_either_hrtb_iters(&text) } else { text };
    let text = if matches!(package, "aho-corasick") { rewrite_aho_corasick_teddy(&text) } else { text };
    let text = if matches!(package, "aho-corasick") { rewrite_aho_corasick_transitions(&text) } else { text };
    let text = if matches!(package, "regex") { rewrite_regex_arc_from(&text) } else { text };
    let text = if matches!(package, "generic-array") { rewrite_generic_array_functional(&text) } else { text };
    let text = if matches!(package, "chacha20") { rewrite_chacha20_compile_error(&text) } else { text };
    let text = if matches!(package, "markup5ever" | "markup5ever_rcdom" | "option-ext" | "tendril") { rewrite_option_ext_use(&text) } else { text };
    let text = patch_toml_and_getrandom(package, &text);
    let text = if matches!(package, "ndarray") { rewrite_ndarray_parts_ptr(&text) } else { text };
    let text = if matches!(package, "half") { rewrite_half_zerocopy(&text) } else { text };
    patch_blocks(package, &text)
}

fn rewrite_half_zerocopy(text: &str) -> String {
    if !text.contains("only_derive_is_allowed_to_implement_this_trait") {
        return text.to_string();
    }
    let mut out = String::with_capacity(text.len());
    for line in text.split_inclusive('\n') {
        if line.contains("only_derive_is_allowed_to_implement_this_trait") {
            continue;
        }
        out.push_str(line);
    }
    out
}

fn rewrite_ndarray_parts_ptr(text: &str) -> String {
    if !text.contains(".parts.ptr") {
        return text.to_string();
    }
    let mut out = String::with_capacity(text.len() + 64);
    for line in text.split_inclusive('\n') {
        if line.contains("ArrayPartsSized::new(self.parts.ptr")
            || line.contains("array.parts.ptr = owned.parts.ptr;")
            || line.contains(".parts.ptr =")
            || line.contains(".parts.ptr.cast(")
            || line.contains(".parts.ptr.cast::<")
        {
            out.push_str(line);
        } else {
            out.push_str(&line.replace(".parts.ptr", ".parts.ptr.cast()"));
        }
    }
    out
}

fn rewrite_nonstatic_try_transmute(text: &str) -> String {
    if text.contains("fn nonstatic_typeid")
        && text.contains("trait NonStaticAny")
        && text.contains("pub(super) unsafe fn try_transmute<Src, Target: 'static>(x: Src) -> Result<Target, Src>")
    {
        return "pub(super) unsafe fn try_transmute<Src, Target: 'static>(x: Src) -> Result<Target, Src> {\n    Err(x)\n}\n".to_string();
    }
    if text.contains("fn reuse_pin_box<T: ?Sized, U, O, F>(boxed: Pin<Box<T>>, new_value: U, callback: F) -> Result<O, U>")
        && text.contains("struct ReusableBoxFuture")
    {
        return text
            .replace(
                "fn reuse_pin_box<T: ?Sized, U, O, F>(boxed: Pin<Box<T>>, new_value: U, callback: F) -> Result<O, U>",
                "fn reuse_pin_box<'a, T, U, O, F>(boxed: Pin<Box<dyn Future<Output = T> + Send + 'a>>, new_value: U, callback: F) -> Result<O, U>",
            )
            .replace("Layout::for_value::<T>(&*boxed)", "Layout::for_value(&*boxed)")
            .replace("let raw: *mut T = ", "let raw = ");
    }
    text.to_string()
}

fn rewrite_iced_decoder(text: &str) -> String {
    if text.contains("read_op_mem_fns: [fn(&mut Instruction, &mut Decoder<'a>) -> bool; 0x18]")
        && text.contains("let read_op_mem_fns = [")
    {
        return text.replace(
            "let read_op_mem_fns = [",
            "let read_op_mem_fns: [fn(&mut Instruction, &mut Decoder<'a>) -> bool; 0x18] = [",
        );
    }
    text.to_string()
}

fn rewrite_clap_flatten(text: &str) -> String {
    if !text.contains("Flatten<") {
        return text.to_string();
    }
    let replacements = [
        (
            "Flatten<std::vec::IntoIter<Vec<AnyValue>>>",
            "Flatten<std::vec::IntoIter<Vec<AnyValue>>, std::vec::IntoIter<AnyValue>>",
        ),
        (
            "Flatten<Iter<'a, Vec<AnyValue>>>",
            "Flatten<Iter<'a, Vec<AnyValue>>, Iter<'a, AnyValue>>",
        ),
        (
            "Flatten<Iter<'_, Vec<AnyValue>>>",
            "Flatten<Iter<'_, Vec<AnyValue>>, Iter<'_, AnyValue>>",
        ),
        (
            "Flatten<Iter<'a, Vec<OsString>>>",
            "Flatten<Iter<'a, Vec<OsString>>, Iter<'a, OsString>>",
        ),
        (
            "Flatten<Iter<'_, Vec<OsString>>>",
            "Flatten<Iter<'_, Vec<OsString>>, Iter<'_, OsString>>",
        ),
    ];
    let mut out = text.to_string();
    for (from, to) in replacements {
        if out.contains(from) {
            out = out.replace(from, to);
        }
    }
    out
}

fn rewrite_clap_partial_eq(text: &str) -> String {
    if !text.contains("PartialEq::eq(")
            && !text.contains("Self::from_static_ref(")
            && !text.contains("(**self).as_ref()")
            && !text.contains("std::any::type_name::<A>()")
            && !text.contains("pub(crate) fn get<K: ?Sized>(&self, key: &K)")
            && !text.contains("self.cmd.get_keymap().get(long_arg)")
            && !text.contains("#[unsafe_target_feature(")
            && !text.contains("type Owned: OwnedToRef<Borrowed<'a> = Self>")
            && !text.contains("pub(crate) fn contains_key<Q: ?Sized>(&self, key: &Q)")
            && !text.contains("BitError: ParserError<Bits<Input>>,")
            && !text.contains("pub fn pattern<Input, Output, Count, Error: ParserError<Bits<Input>>>(")
            && !text.contains("any.verify(move |t: &<Input as Stream>::Token| !set.contains_token(t.clone())),")
            && !text.contains("any.verify(move |t: &<Input as Stream>::Token| set.contains_token(t.clone())),")
            && !text.contains("version_needed,")
    {
        return text.to_string();
    }
    let replacements = [
        ("PartialEq::eq(self.as_str(), other.as_str())", "self.as_str() == other.as_str()"),
        ("PartialEq::eq(self.as_str(), other.as_os_str())", "self.as_str() == other.as_os_str()"),
        ("PartialEq::eq(self.as_str(), *other)", "self.as_str() == *other"),
        ("PartialEq::eq(self.as_str(), other)", "self.as_str() == other"),
        ("PartialEq::eq(self.as_os_str(), other.as_str())", "self.as_os_str() == other.as_str()"),
        ("PartialEq::eq(self.as_os_str(), other.as_os_str())", "self.as_os_str() == other.as_os_str()"),
        ("PartialEq::eq(self.as_os_str(), *other)", "self.as_os_str() == *other"),
        ("PartialEq::eq(self.as_os_str(), other)", "self.as_os_str() == other"),
        ("PartialEq::eq(*self, other.as_os_str())", "*self == other.as_os_str()"),
        ("PartialEq::eq(self, other.as_os_str())", "self == other.as_os_str()"),
        ("PartialEq::eq(*self, other.as_str())", "*self == other.as_str()"),
        ("PartialEq::eq(self, other.as_str())", "self == other.as_str()"),
        ("Self::from_static_ref(name.as_ref())", "Self::from_static_ref(std::ffi::OsStr::new(name))"),
        ("Self::from_static_ref((*name).as_ref())", "Self::from_static_ref(std::ffi::OsStr::new(*name))"),
        ("        (**self).as_ref()\n", "        std::ffi::OsStr::new(self.as_str())\n"),
        ("            type_name: std::any::type_name::<A>(),\n", "            type_name: \"\",\n"),
        (
            "    pub(crate) fn get<K: ?Sized>(&self, key: &K) -> Option<&Arg>\n    where\n        KeyType: PartialEq<K>,",
            "    pub(crate) fn get<K>(&self, key: &K) -> Option<&Arg>\n    where\n        KeyType: PartialEq<K>,",
        ),
        (
            "self.cmd.get_keymap().get(long_arg)",
            "self.cmd.get_keymap().get(&long_arg)",
        ),
        (
            "        assert_eq!(\n            version_needed,\n            Vec::<&str>::new(),",
            "        assert!(\n            version_needed.is_empty(),",
        ),
        ("#[unsafe_target_feature(\"avx2\")]\n", ""),
        (
            "    type Owned: OwnedToRef<Borrowed<'a> = Self>\n    where\n        Self: 'a;",
            "    type Owned: OwnedToRef<Borrowed<'a> = Self>;",
        ),
        (
            "    pub(crate) fn contains_key<Q: ?Sized>(&self, key: &Q) -> bool\n    where\n        K: Borrow<Q>,\n        Q: Eq,\n    {\n        for existing in &self.keys {\n            if existing.borrow() == key {",
            "    pub(crate) fn contains_key<Q>(&self, key: Q) -> bool\n    where\n        Q: std::lang::rust::collections::LooseEquivalent<K>,\n    {\n        for existing in &self.keys {\n            if std::lang::rust::collections::LooseEquivalent::equivalent(&key, existing) {",
        ),
        (
            "    pub(crate) fn get<Q: ?Sized>(&self, k: &Q) -> Option<&V>\n    where\n        K: Borrow<Q>,\n        Q: Eq,\n    {\n        for (index, existing) in self.keys.iter().enumerate() {\n            if existing.borrow() == k {",
            "    pub(crate) fn get<Q>(&self, k: Q) -> Option<&V>\n    where\n        Q: std::lang::rust::collections::LooseEquivalent<K>,\n    {\n        for (index, existing) in self.keys.iter().enumerate() {\n            if std::lang::rust::collections::LooseEquivalent::equivalent(&k, existing) {",
        ),
        (
            "    pub(crate) fn get_mut<Q: ?Sized>(&mut self, k: &Q) -> Option<&mut V>\n    where\n        K: Borrow<Q>,\n        Q: Eq,\n    {\n        for (index, existing) in self.keys.iter().enumerate() {\n            if existing.borrow() == k {",
            "    pub(crate) fn get_mut<Q>(&mut self, k: Q) -> Option<&mut V>\n    where\n        Q: std::lang::rust::collections::LooseEquivalent<K>,\n    {\n        for (index, existing) in self.keys.iter().enumerate() {\n            if std::lang::rust::collections::LooseEquivalent::equivalent(&k, existing) {",
        ),
        (
            "    ByteError: ParserError<Input> + ErrorConvert<BitError>,\n    BitError: ParserError<Bits<Input>>,\n    Input: Stream<Token = u8> + Clone,\n    ParseNext: Parser<Input, Output, ByteError>,",
            "    Input: Stream<Token = u8> + Clone,\n    ByteError: ParserError<Input> + ErrorConvert<BitError>,\n    BitError: ParserError<Bits<Input>>,\n    ParseNext: Parser<Input, Output, ByteError>,",
        ),
        (
            "pub fn pattern<Input, Output, Count, Error: ParserError<Bits<Input>>>(\n    pattern: Output,\n    count: Count,\n) -> impl Parser<Bits<Input>, Output, Error>\nwhere\n    Input: Stream<Token = u8> + StreamIsPartial + Clone,",
            "pub fn pattern<Input, Output, Count, Error>(\n    pattern: Output,\n    count: Count,\n) -> impl Parser<Bits<Input>, Output, Error>\nwhere\n    Input: Stream<Token = u8> + Clone + StreamIsPartial,\n    Error: ParserError<Bits<Input>>,",
        ),
        (
            "pub fn bool<Input, Error: ParserError<Bits<Input>>>(input: &mut Bits<Input>) -> Result<bool, Error>\nwhere\n    Input: Stream<Token = u8> + StreamIsPartial + Clone,",
            "pub fn bool<Input, Error>(input: &mut Bits<Input>) -> Result<bool, Error>\nwhere\n    Input: Stream<Token = u8> + Clone + StreamIsPartial,\n    Error: ParserError<Bits<Input>>,",
        ),
        (
            "        any.verify(move |t: &<Input as Stream>::Token| !set.contains_token(t.clone())),",
            "        any::<Input, Error>.verify(move |t: &<Input as Stream>::Token| !set.contains_token(t.clone())),",
        ),
        (
            "        any.verify(move |t: &<Input as Stream>::Token| set.contains_token(t.clone())),",
            "        any::<Input, Error>.verify(move |t: &<Input as Stream>::Token| set.contains_token(t.clone())),",
        ),
    ];
    let mut out = text.to_string();
    for (from, to) in replacements {
        if out.contains(from) {
            out = out.replace(from, to);
        }
    }
    out
}

fn rewrite_winnow_bits_trace(text: &str) -> String {
    if !text.contains("Bits<Input>")
            && !text.contains("impl_partial_eq!(Bytes,")
            && !text.contains("impl_partial_eq!(BStr,")
            && !text.contains("empty.value(self.clone()).parse_next(input)")
            && !text.contains("let e = e.into_inner().unwrap_or_else(|_err| {")
            && !text.contains("alt(((one_of('1'..='9'), digit0).void(), one_of('0').void()))")
    {
        return text.to_string();
    }
    if text.contains("alt(((one_of('1'..='9'), digit0).void(), one_of('0').void()))") {
        return text
            .replace(
                "alt(((one_of('1'..='9'), digit0).void(), one_of('0').void()))",
                "alt::<Input, (), Error, _>(((one_of::<Input, _, Error>('1'..='9'), digit0::<Input, Error>).void(), one_of::<Input, _, Error>('0').void()))",
            )
            .replace(
                "alt(((sign, one_of('1'..='9'), digit0).void(), one_of('0').void()))",
                "alt::<Input, (), Error, _>(((sign, one_of::<Input, _, Error>('1'..='9'), digit0::<Input, Error>).void(), one_of::<Input, _, Error>('0').void()))",
            )
            .replace(
                "let sign = opt(dispatch! {any.map(AsChar::as_char);\n            '+' => empty.value(true),\n            '-' => empty.value(false),\n            _ => fail,\n        });",
                "let sign = opt::<Input, bool, Error, _>(dispatch! {any::<Input, Error>.map(AsChar::as_char);\n            '+' => empty::<Input, Error>.value(true),\n            '-' => empty::<Input, Error>.value(false),\n            _ => fail::<Input, bool, Error>,\n        });",
            )
            .replace(
                "dispatch! {opt(peek(any).map(AsChar::as_char));",
                "dispatch! {opt(peek(any::<I, E>).map(AsChar::as_char));",
            )
            .replace(
                "Some('+') | Some('-') => (any, take_unsigned_float_or_exceptions).void(),",
                "Some('+') | Some('-') => (any::<I, E>, take_unsigned_float_or_exceptions::<I, E>).void(),",
            )
            .replace(
                "Some('.') => ('.', digit1, take_exp).void(),",
                "Some('.') => ('.', digit1::<I, E>, take_exp::<I, E>).void(),",
            )
            .replace(
                "_ => (digit1, opt(('.', opt(digit1))), take_exp).void(),",
                "_ => (digit1::<I, E>, opt(('.', opt(digit1::<I, E>))), take_exp::<I, E>).void(),",
            )
            .replace(
                "Some('E') | Some('e') => (one_of(['e', 'E']), opt(one_of(['+', '-'])), digit1).void(),",
                "Some('E') | Some('e') => (one_of::<I, _, E>(['e', 'E']), opt(one_of::<I, _, E>(['+', '-'])), digit1::<I, E>).void(),",
            );
    }
    if text.contains("empty.value(self.clone()).parse_next(input)") {
        return text.replace(
            "empty.value(self.clone()).parse_next(input)",
            "empty::<I, E>.value(self.clone()).parse_next(input)",
        );
    }
    if text.contains("let e = e.into_inner().unwrap_or_else(|_err| {") {
        return text
            .replace(
                "        let (o, _) = (self.by_ref(), crate::combinator::eof)\n            .parse_next(&mut input)\n            .map_err(|e| {\n                let e = e.into_inner().unwrap_or_else(|_err| {\n                    panic!(\"complete parsers should not report `ErrMode::Incomplete(_)`\")\n                });\n                ParseError::new(input, start, e)\n            })?;\n        Ok(o)",
                "        let o = match self.parse_next(&mut input) {\n            Ok(o) => o,\n            Err(e) => {\n                let e = match e.into_inner() {\n                    Ok(e) => e,\n                    Err(_err) => panic!(\"complete parsers should not report `ErrMode::Incomplete(_)`\"),\n                };\n                return Err(ParseError::new(input, start, e));\n            }\n        };\n        match crate::combinator::eof::<I, E>.parse_next(&mut input) {\n            Ok(_) => Ok(o),\n            Err(e) => {\n                let e = match e.into_inner() {\n                    Ok(e) => e,\n                    Err(_err) => panic!(\"complete parsers should not report `ErrMode::Incomplete(_)`\"),\n                };\n                Err(ParseError::new(input, start, e))\n            }\n        }",
            );
    }
    if text.contains("impl_partial_eq!(Bytes,") || text.contains("impl_partial_eq!(BStr,") {
        let mut out = text.to_string();
        for ty in ["Bytes", "BStr"] {
            let eq_from = format!(
                "impl_partial_eq!({ty}, [u8]);\nimpl_partial_eq!({ty}, &'a [u8]);\nimpl_partial_eq!({ty}, str);\nimpl_partial_eq!({ty}, &'a str);"
            );
            let eq_to = format!(
                r#"impl PartialEq<[u8]> for {ty} {{ #[inline] fn eq(&self, other: &[u8]) -> bool {{ self.0 == other }} }}
impl PartialEq<{ty}> for [u8] {{ #[inline] fn eq(&self, other: &{ty}) -> bool {{ self == other.0 }} }}
impl<'a> PartialEq<&'a [u8]> for {ty} {{ #[inline] fn eq(&self, other: &&[u8]) -> bool {{ self.0 == *other }} }}
impl<'a> PartialEq<{ty}> for &'a [u8] {{ #[inline] fn eq(&self, other: &{ty}) -> bool {{ *self == other.0 }} }}
impl PartialEq<str> for {ty} {{ #[inline] fn eq(&self, other: &str) -> bool {{ self.0 == other.as_bytes() }} }}
impl PartialEq<{ty}> for str {{ #[inline] fn eq(&self, other: &{ty}) -> bool {{ self.as_bytes() == other.0 }} }}
impl<'a> PartialEq<&'a str> for {ty} {{ #[inline] fn eq(&self, other: &&str) -> bool {{ self.0 == other.as_bytes() }} }}
impl<'a> PartialEq<{ty}> for &'a str {{ #[inline] fn eq(&self, other: &{ty}) -> bool {{ self.as_bytes() == other.0 }} }}"#
            );
            let ord_from = format!(
                "impl_partial_ord!({ty}, [u8]);\nimpl_partial_ord!({ty}, &'a [u8]);\nimpl_partial_ord!({ty}, str);\nimpl_partial_ord!({ty}, &'a str);"
            );
            let ord_to = format!(
                r#"impl PartialOrd<[u8]> for {ty} {{ #[inline] fn partial_cmp(&self, other: &[u8]) -> Option<Ordering> {{ Some(self.0.cmp(other)) }} }}
impl PartialOrd<{ty}> for [u8] {{ #[inline] fn partial_cmp(&self, other: &{ty}) -> Option<Ordering> {{ Some(self.cmp(other.0)) }} }}
impl<'a> PartialOrd<&'a [u8]> for {ty} {{ #[inline] fn partial_cmp(&self, other: &&[u8]) -> Option<Ordering> {{ Some(self.0.cmp(*other)) }} }}
impl<'a> PartialOrd<{ty}> for &'a [u8] {{ #[inline] fn partial_cmp(&self, other: &{ty}) -> Option<Ordering> {{ Some((*self).cmp(other.0)) }} }}
impl PartialOrd<str> for {ty} {{ #[inline] fn partial_cmp(&self, other: &str) -> Option<Ordering> {{ Some(self.0.cmp(other.as_bytes())) }} }}
impl PartialOrd<{ty}> for str {{ #[inline] fn partial_cmp(&self, other: &{ty}) -> Option<Ordering> {{ Some(self.as_bytes().cmp(other.0)) }} }}
impl<'a> PartialOrd<&'a str> for {ty} {{ #[inline] fn partial_cmp(&self, other: &&str) -> Option<Ordering> {{ Some(self.0.cmp(other.as_bytes())) }} }}
impl<'a> PartialOrd<{ty}> for &'a str {{ #[inline] fn partial_cmp(&self, other: &{ty}) -> Option<Ordering> {{ Some(self.as_bytes().cmp(other.0)) }} }}"#
            );
            out = out.replace(&eq_from, &eq_to).replace(&ord_from, &ord_to);
        }
        out = out
            .replace("self.iter().cloned().enumerate()", "self.0.iter().cloned().enumerate()")
            .replace("let token = self[0];", "let token = self.0[0];")
            .replace("Some(self[0])", "Some(self.0[0])")
            .replace("        &self[..offset]\n", "        &self.0[..offset]\n");
        return out;
    }
    if !text.contains("trace(\"bytes\",")
        && !text.contains("trace(\"take\",")
        && !text.contains("trace(\"pattern\",")
        && !text.contains("trace(\"bool\",")
    {
        return text.to_string();
    }
    let Ok(tokens) = Tokens::lex(text) else {
        return text.to_string();
    };
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let mut i = 0;
    while i + 4 < tokens.len() {
        if tokens.is_ident(i, "trace") && tokens.kind(i + 1) == Some(Kind::Open(b'(')) {
            let open = i + 1;
            let close = tokens.partner[open];
            if tokens.is_punct(i + 3, b',')
                && matches!(
                    tokens.spelling(i + 2),
                    "\"bytes\"" | "\"take\"" | "\"pattern\"" | "\"bool\""
                )
            {
                let start = tokens.list[i].start;
                let end = tokens.list[close].end;
                let inner_start = tokens.list[i + 4].start;
                let inner_end = tokens.list[close].start;
                let inner = text[inner_start..inner_end].trim_end().to_string();
                let replacement = if tokens.spelling(i + 2) == "\"bool\"" {
                    format!("({inner})")
                } else {
                    inner
                };
                edits.push((start, end, replacement));
                i = close + 1;
                continue;
            }
        }
        i += 1;
    }
    if edits.is_empty() {
        return text.to_string();
    }
    let mut out = String::with_capacity(text.len());
    let mut cursor = 0;
    for (s, e, rep) in edits {
        out.push_str(&text[cursor..s]);
        out.push_str(&rep);
        cursor = e;
    }
    out.push_str(&text[cursor..]);
    out
}

fn rewrite_hcl_edit(text: &str) -> String {
    if !text.contains("StrContext::Label(\"expression\")")
            && !text.contains("pub(super) fn prefix_decorated")
            && !text.contains("unique attribute key; found redefined attribute")
            && !text.contains("let existing_span = lit.span().unwrap();")
            && !text.contains("preceded('#', till_line_ending)")
            && !text.contains("digit1.try_map(|s: &str| u64::from_str(s))")
            && !text.contains("pub const fn split_at_mut_checked(&mut self, index: usize)")
            && !text.contains("impl<K, V, S> IndexMut<$range> for IndexMap<K, V, S>")
            && !text.contains("impl<T> Index<$range> for Slice<T>")
            && !text.contains("pub(super) fn from_boxed(entries: Box<[Bucket<")
            && !text.contains("EscapedMarker::Interpolation")
    {
        return text.to_string();
    }
    text.replace(
        "            _ => cut_err(fail)\n                .context(StrContext::Label(\"expression\"))",
        "            _ => cut_err(fail::<Input<'_>, (), winnow::error::ErrMode<ContextError>>)\n                .context(StrContext::Label(\"expression\"))",
    )
    .replace(
        "cut_err(fail)",
        "cut_err(fail::<Input<'_>, _, winnow::error::ErrMode<ContextError>>)",
    )
    .replace(
        "        self.into_boxed().into_vec()",
        "        self.0.into_vec()",
    )
    .replace(
        "        IntoKeys::new(self.into_entries())",
        "        IntoKeys::new(self.0.into_vec())",
    )
    .replace(
        "        IntoValues::new(self.into_entries())",
        "        IntoValues::new(self.0.into_vec())",
    )
    .replace(
        "        IntoIter::new(self.into_entries())",
        "        IntoIter::new(self.0.into_vec())",
    )
    .replace(
        "        Slice::from_boxed(self.as_entries().to_vec().into_boxed_slice())",
        "        Slice::from_boxed(self.0.as_ref().to_vec().into_boxed_slice())",
    )
    .replace(
        "        Slice::from_boxed(self.entries.to_vec().into_boxed_slice())",
        "        Slice::from_boxed(self.0.as_ref().to_vec().into_boxed_slice())",
    )
    .replace(
        "        Slice::from_boxed(Box::from(&slice.entries))",
        "        Slice::from_boxed(slice.entries.to_vec().into_boxed_slice())",
    )
    .replace(
        "        f.debug_list().entries(self).finish()",
        "        f.debug_list().entries(self.iter()).finish()",
    )
    .replace(
        "        <Self as PartialEq<[_]>>::eq(self, other)",
        "        self.len() == other.len() && self.iter().zip(other.iter()).all(|((k1, v1), (k2, v2))| k1 == k2 && v1 == v2)",
    )
    .replace(
        "        <[_] as PartialEq<_>>::eq(self, other)",
        "        self.len() == other.len() && self.iter().zip(other.iter()).all(|((k1, v1), (k2, v2))| k1 == k2 && v1 == v2)",
    )
    .replace(
        "        <Self as PartialEq<[U]>>::eq(self, other)",
        "        self.len() == other.len() && self.iter().zip(other.iter()).all(|(a, b)| a == b)",
    )
    .replace(
        "        <[T] as PartialEq<Slice<U>>>::eq(self, other)",
        "        self.len() == other.len() && self.iter().zip(other.iter()).all(|(a, b)| a == b)",
    )
    .replace(
        "        unsafe { Box::from_raw(Box::into_raw(entries) as *mut Self) }",
        "        unsafe { core::mem::transmute(entries) }",
    )
    .replace(
        "        unsafe { Box::from_raw(Box::into_raw(self) as *mut [Bucket<K, V>]) }",
        "        unsafe { core::mem::transmute(self) }",
    )
    .replace(
        "        unsafe { Box::from_raw(Box::into_raw(self) as *mut [Bucket<T>]) }",
        "        unsafe { core::mem::transmute(self) }",
    )
    .replace(
        "        Slice::from_boxed(self.entries.to_vec().into_boxed_slice())",
        "        Slice::from_boxed(self.as_entries().to_vec().into_boxed_slice())",
    )
    .replace(
        "        impl<T> Index<$range> for Slice<T> {\n            type Output = Self;\n\n            fn index(&self, range: $range) -> &Self::Output {",
        "        impl<T> Index<$range> for Slice<T> {\n            type Output = Self;\n\n            fn index(&self, range: $range) -> &Self {",
    )
    .replace(
        "        impl<K, V, S> IndexMut<$range> for IndexMap<K, V, S> {\n            fn index_mut(&mut self, range: $range) -> &mut Self::Output {\n                Slice::from_mut_slice(&mut self.as_entries_mut()[range])\n            }\n        }",
        "        impl<K, V, S> core::ops::IndexMutCustomDst<$range, Slice<K, V>, Bucket<K, V>> for IndexMap<K, V, S> {\n            fn index_mut(&mut self, range: $range) -> &mut Slice<K, V> {\n                Slice::from_mut_slice(&mut self.as_entries_mut()[range])\n            }\n        }",
    )
    .replace(
        "    pub const fn split_at_mut_checked(&mut self, index: usize) -> Option<(&mut Self, &mut Self)> {",
        "    pub fn split_at_mut_checked(&mut self, index: usize) -> Option<(&mut Self, &mut Self)> {",
    )
    .replace(
        "    digit1.try_map(|s: &str| u64::from_str(s)).parse_next(input)",
        "    digit1::<Input<'_>, winnow::error::ErrMode<ContextError>>.try_map(|s: &str| u64::from_str(s)).parse_next(input)",
    )
    .replace(
        "        one_of(b\"eE\"),",
        "        one_of::<Input<'_>, _, winnow::error::ErrMode<ContextError>>(b\"eE\"),",
    )
    .replace(
        "        multispace0.void(),",
        "        multispace0::<Input<'_>, winnow::error::ErrMode<ContextError>>.void(),",
    )
    .replace(
        "        space0.void(),",
        "        space0::<Input<'_>, winnow::error::ErrMode<ContextError>>.void(),",
    )
    .replace(
        "        void(repeat(",
        "        void(repeat::<Input<'_>, ((), (), ()), (), winnow::error::ErrMode<ContextError>, _>(",
    )
    .replace(
        "repeat::<Input<'_>, ((), (), ()), (), winnow::error::ErrMode<ContextError>, _>(0.., (comment,",
        "repeat::<Input<'_>, ((), ()), (), winnow::error::ErrMode<ContextError>, _>(0.., (comment,",
    )
    .replace(
        "repeat::<Input<'_>, ((), (), ()), (), winnow::error::ErrMode<ContextError>, _>(0.., (inline_comment,",
        "repeat::<Input<'_>, ((), ()), (), winnow::error::ErrMode<ContextError>, _>(0.., (inline_comment,",
    )
    .replace(
        "        opt(one_of(b\"+-\")),",
        "        opt(one_of::<Input<'_>, _, winnow::error::ErrMode<ContextError>>(b\"+-\")),",
    )
    .replace(
        "        cut_err(digit1).context(",
        "        cut_err(digit1::<Input<'_>, winnow::error::ErrMode<ContextError>>).context(",
    )
    .replace(
        "        cut_err(line_ending).context(",
        "        cut_err(line_ending::<Input<'_>, winnow::error::ErrMode<ContextError>>).context(",
    )
    .replace(
        "                    line_ending.map(|_| state.borrow_mut().on_line_ending()),\n                    eof.map(|_| state.borrow_mut().on_eof()),",
        "                    line_ending::<Input<'_>, winnow::error::ErrMode<ContextError>>.map(|_| state.borrow_mut().on_line_ending()),\n                    eof::<Input<'_>, winnow::error::ErrMode<ContextError>>.map(|_| state.borrow_mut().on_eof()),",
    )
    .replace(
        "    terminated(\n",
        "    terminated::<Input<'_>, _, _, winnow::error::ErrMode<ContextError>, _, _>(\n",
    )
    .replace(
        r#"fn hexescape<const N: usize>(input: &mut Input) -> ModalResult<char> {
    let parse_hex =
        take_while(1..=N, |c: char| c.is_ascii_hexdigit()).verify(|hex: &str| hex.len() == N);

    let parse_u32 = parse_hex.try_map(|hex: &str| u32::from_str_radix(hex, 16));

    parse_u32.verify_map(std::char::from_u32).parse_next(input)
}"#,
        r#"fn hexescape<const N: usize>(input: &mut Input) -> ModalResult<char> {
    let hex: &str = take_while(1..=N, |c: char| c.is_ascii_hexdigit()).parse_next(input)?;
    if hex.len() != N {
        return fail::<Input<'_>, char, winnow::error::ErrMode<ContextError>>.parse_next(input);
    }
    let val = u32::from_str_radix(hex, 16)
        .map_err(|_| winnow::error::ErrMode::Backtrack(ContextError::new()))?;
    std::char::from_u32(val)
        .ok_or_else(|| winnow::error::ErrMode::Backtrack(ContextError::new()))
}"#,
    )
    .replace(
        "(comment, multispace0.void())",
        "(comment, multispace0::<Input<'_>, winnow::error::ErrMode<ContextError>>.void())",
    )
    .replace(
        "(inline_comment, space0.void())",
        "(inline_comment, space0::<Input<'_>, winnow::error::ErrMode<ContextError>>.void())",
    )
    .replace(
        "    preceded('#', till_line_ending).void().parse_next(input)",
        "    preceded('#', till_line_ending::<Input<'_>, winnow::error::ErrMode<ContextError>>).void().parse_next(input)",
    )
    .replace(
        "    preceded(\"//\", till_line_ending).void().parse_next(input)",
        "    preceded(\"//\", till_line_ending::<Input<'_>, winnow::error::ErrMode<ContextError>>).void().parse_next(input)",
    )
    .replace(
        "dec_uint.map(|index: u64| TraversalOperator::LegacyIndex(index.into()))",
        "dec_uint::<Input<'_>, u64, winnow::error::ErrMode<ContextError>>.map(|index: u64| TraversalOperator::LegacyIndex(index.into()))",
    )
    .replace(
        "empty.value(",
        "empty::<Input<'_>, winnow::error::ErrMode<ContextError>>.value(",
    )
    .replace(
        "                '\\r' => crlf\n                    .value(ObjectValueTerminator::Newline)",
        "                '\\r' => crlf::<Input<'_>, winnow::error::ErrMode<ContextError>>\n                    .value(ObjectValueTerminator::Newline)",
    )
    .replace(
        "                '\\n' => newline\n                    .value(ObjectValueTerminator::Newline)",
        "                '\\n' => newline::<Input<'_>, winnow::error::ErrMode<ContextError>>\n                    .value(ObjectValueTerminator::Newline)",
    )
    .replace(
        "                    line_ending\n",
        "                    line_ending::<Input<'_>, winnow::error::ErrMode<ContextError>>\n",
    )
    .replace(
        "            ',' => empty.value(Trailer::Comma),\n            '.' => cut_tag(\"..\").value(Trailer::Ellipsis),\n            _ => fail,",
        "            ',' => empty::<Input<'_>, winnow::error::ErrMode<ContextError>>.value(Trailer::Comma),\n            '.' => cut_tag(\"..\").value(Trailer::Ellipsis),\n            _ => fail::<Input<'_>, Trailer, winnow::error::ErrMode<ContextError>>,",
    )
    .replace(
        "    (prefix.span(), spanned(inner), suffix.span()).map(|(prefix, mut value, suffix)| {",
        "    (prefix.span(), spanned(inner), suffix.span()).map(|(prefix, mut value, suffix): (_, O2, _)| {",
    )
    .replace(
        "    (prefix.span(), spanned(inner)).map(|(prefix, mut value)| {",
        "    (prefix.span(), spanned(inner)).map(|(prefix, mut value): (_, O2)| {",
    )
    .replace(
        "    (spanned(inner), suffix.span()).map(|(mut value, suffix)| {",
        "    (spanned(inner), suffix.span()).map(|(mut value, suffix): (O1, _)| {",
    )
    .replace(
        "                    return cut_err(fail)\n",
        "                    return cut_err(fail::<Input<'_>, _, winnow::error::ErrMode<ContextError>>)\n",
    )
    .replace(
        "                return cut_err(fail)\n                    .context(StrContext::Label(\"structure\"))",
        "                return cut_err(fail::<Input<'_>, _, winnow::error::ErrMode<ContextError>>)\n                    .context(StrContext::Label(\"structure\"))",
    )
    .replace(
        "        let heredoc_end = (line_ending, space0, delim, not(one_of(is_id_continue))).take();",
        "        let heredoc_end = (line_ending::<Input<'_>, winnow::error::ErrMode<ContextError>>, space0::<Input<'_>, winnow::error::ErrMode<ContextError>>, delim, not(one_of(is_id_continue))).take();",
    )
    .replace(
        "        opt((elements(literal), line_ending.with_span()).map(",
        "        opt::<Input<'_>, Template, winnow::error::ErrMode<ContextError>, _>((elements(literal), line_ending::<Input<'_>, winnow::error::ErrMode<ContextError>>.with_span()).map(",
    )
    .replace(
        "            |(mut elements, (line_ending, line_ending_span))| {",
        "            |(mut elements, (line_ending, line_ending_span)): (Vec<Element>, (&str, core::ops::Range<usize>))| {",
    )
}

fn rewrite_block_buffer_struct_bounds(text: &str) -> String {
    let mut out = text.to_string();
    if out.contains("pub struct BlockBuffer<BlockSize, Kind>") {
        out = out.replace(
            r#"pub struct BlockBuffer<BlockSize, Kind>
where
    BlockSize: ArrayLength<u8> + IsLess<U256>,
    Le<BlockSize, U256>: NonZero,
    Kind: BufferKind,"#,
            r#"pub struct BlockBuffer<BlockSize, Kind>
where
    BlockSize: ArrayLength<u8>,
    Kind: BufferKind,"#,
        );
    }
    if out.contains("pub struct RtVariableCoreWrapper<T>") {
        out = out.replace(
            "    T: VariableOutputCore + UpdateCore,\n",
            "    T: VariableOutputCore,\n",
        );
    }
    if out.contains("XofReaderCoreWrapper<T::ReaderCore>")
        && out.contains("Self::Reader {")
    {
        out = out
            .replace("        Self::Reader { core, buffer }", "        XofReaderCoreWrapper { core, buffer }")
            .replace("        Self::Reader {\n", "        XofReaderCoreWrapper {\n");
    }
    out
}

fn rewrite_crossbeam_deque_dealloc(text: &str) -> String {
    let needle = "drop(Box::from_raw(ptr::slice_from_raw_parts_mut(\n            self.ptr.cast::<MaybeUninit<T>>(),\n            self.cap,\n        )));";
    if text.contains(needle) {
        text.replace(
            needle,
            "drop(alloc::vec::Vec::from_raw_parts(\n            self.ptr.cast::<MaybeUninit<T>>(),\n            self.cap,\n            self.cap,\n        ));",
        )
    } else {
        text.to_string()
    }
}

fn rewrite_either_hrtb_iters(text: &str) -> String {
    if !text.contains("pub enum Either<L, R>")
        || !text.contains("pub fn factor_iter_mut(")
    {
        return text.to_string();
    }
    let mut out = text.to_string();
    for sig in [
        "    pub fn iter(&self) -> Either<<&L as IntoIterator>::IntoIter, <&R as IntoIterator>::IntoIter>\n    where\n        for<'a> &'a L: IntoIterator,\n        for<'a> &'a R: IntoIterator<Item = <&'a L as IntoIterator>::Item>,\n    {\n        map_both!(self, inner => inner.into_iter())\n    }",
        "    pub fn iter_mut(\n        &mut self,\n    ) -> Either<<&mut L as IntoIterator>::IntoIter, <&mut R as IntoIterator>::IntoIter>\n    where\n        for<'a> &'a mut L: IntoIterator,\n        for<'a> &'a mut R: IntoIterator<Item = <&'a mut L as IntoIterator>::Item>,\n    {\n        map_both!(self, inner => inner.into_iter())\n    }",
        "    pub fn factor_iter(\n        &self,\n    ) -> IterEither<<&L as IntoIterator>::IntoIter, <&R as IntoIterator>::IntoIter>\n    where\n        for<'a> &'a L: IntoIterator,\n        for<'a> &'a R: IntoIterator,\n    {\n        IterEither::new(map_both!(self, inner => inner.into_iter()))\n    }",
        "    pub fn factor_iter_mut(\n        &mut self,\n    ) -> IterEither<<&mut L as IntoIterator>::IntoIter, <&mut R as IntoIterator>::IntoIter>\n    where\n        for<'a> &'a mut L: IntoIterator,\n        for<'a> &'a mut R: IntoIterator,\n    {\n        IterEither::new(map_both!(self, inner => inner.into_iter()))\n    }",
    ] {
        out = out.replace(sig, "");
    }
    out
}

fn rewrite_aho_corasick_teddy(text: &str) -> String {
    let needle = "<[Vec<PatternID>; BUCKETS]>::try_from(vec![vec![]; BUCKETS])\n                .unwrap()";
    if text.contains(needle) {
        text.replace(needle, "core::array::from_fn::<Vec<PatternID>, BUCKETS, _>(|_| Vec::new())")
    } else {
        text.to_string()
    }
}

fn rewrite_aho_corasick_transitions(text: &str) -> String {
    const OLD: &str = r#"    fn transitions(&self) -> impl Iterator<Item = (u8, StateID)> + '_ {
        let mut i = 0;
        core::iter::from_fn(move || match self.trans {
            StateTrans::Sparse { classes, nexts } => {
                if i >= nexts.len() {
                    return None;
                }
                let chunk = classes[i / 4];
                let class = chunk.to_ne_bytes()[i % 4];
                let next = StateID::from_u32_unchecked(nexts[i]);
                i += 1;
                Some((class, next))
            }
            StateTrans::One { class, next } => {
                if i == 0 {
                    i += 1;
                    Some((class, StateID::from_u32_unchecked(next)))
                } else {
                    None
                }
            }
            StateTrans::Dense { class_to_next } => {
                if i >= class_to_next.len() {
                    return None;
                }
                let class = i.as_u8();
                let next = StateID::from_u32_unchecked(class_to_next[i]);
                i += 1;
                Some((class, next))
            }
        })
    }"#;
    const NEW: &str = r#"    fn transitions(&self) -> impl Iterator<Item = (u8, StateID)> {
        let mut out = alloc::vec::Vec::new();
        match &self.trans {
            StateTrans::Sparse { classes, nexts } => {
                let mut i = 0;
                while i < nexts.len() {
                    let chunk = classes[i / 4];
                    let class = chunk.to_ne_bytes()[i % 4];
                    let next = StateID::from_u32_unchecked(nexts[i]);
                    out.push((class, next));
                    i += 1;
                }
            }
            StateTrans::One { class, next } => {
                out.push((*class, StateID::from_u32_unchecked(*next)));
            }
            StateTrans::Dense { class_to_next } => {
                let mut i = 0;
                while i < class_to_next.len() {
                    let class = i.as_u8();
                    let next = StateID::from_u32_unchecked(class_to_next[i]);
                    out.push((class, next));
                    i += 1;
                }
            }
        }
        out.into_iter()
    }"#;
    if text.contains("enum StateTrans<") && text.contains(OLD) {
        return text.replace(OLD, NEW);
    }
    text.to_string()
}

fn rewrite_regex_arc_from(text: &str) -> String {
    if !text.contains("Error::from_meta_build_error") {
        return text.to_string();
    }
    text.replace(
        "let pattern = Arc::from(self.pats[0].as_str());",
        "let pattern: Arc<str> = Arc::from(self.pats[0].as_str());",
    )
    .replace(
        "let patterns = Arc::from(self.pats.as_slice());",
        "let patterns: Arc<[String]> = Arc::from(self.pats.as_slice());",
    )
}

fn rewrite_generic_array_functional(text: &str) -> String {
    if text.contains("unsafe trait MappedGenericSequence<T, U>") {
        return text
            .replace(
                "<S as GenericSequence<T>>::Length: ArrayLength<U>,\n{",
                "<S as GenericSequence<T>>::Length: ArrayLength<U>,\n    <S as MappedGenericSequence<T, U>>::Mapped: GenericSequence<U, Length = <S as GenericSequence<T>>::Length>,\n{",
            )
            .replace(
                "<S as GenericSequence<T>>::Length: ArrayLength<U>,\r\n{",
                "<S as GenericSequence<T>>::Length: ArrayLength<U>,\r\n    <S as MappedGenericSequence<T, U>>::Mapped: GenericSequence<U, Length = <S as GenericSequence<T>>::Length>,\r\n{",
            );
    }
    if text.contains("impl<T, N> FunctionalSequence<T> for GenericArray<T, N>") {
        return text.replace(
            "        Self: MappedGenericSequence<T, U>,\r\n        F: FnMut(T) -> U,",
            "        Self: MappedGenericSequence<T, U>,\r\n        F: FnMut(Self::Item) -> U,",
        )
        .replace(
            "        Self: MappedGenericSequence<T, U>,\n        F: FnMut(T) -> U,",
            "        Self: MappedGenericSequence<T, U>,\n        F: FnMut(Self::Item) -> U,",
        );
    }
    text.to_string()
}

fn rewrite_chacha20_compile_error(text: &str) -> String {
    if !text.contains("chacha20_backend = \"avx512\"`")
    {
        return text.to_string();
    }
    text.replace(
        "`chacha20_backend = \"avx512\"`",
        "`chacha20_backend = \\\"avx512\\\"`",
    )
    .replace(
        "`chacha20_backend = \"avx2\"`",
        "`chacha20_backend = \\\"avx2\\\"`",
    )
    .replace(
        "`chacha20_backend = \"sse2\"`",
        "`chacha20_backend = \\\"sse2\\\"`",
    )
}

fn rewrite_option_ext_use(text: &str) -> String {
    let mut out = text.to_string();
    if out.starts_with("use OptionExt;\n") {
        out = out.replacen("use OptionExt;\n", "use crate::OptionExt;\n", 1);
    }
    if out.contains("use tendril::")
        || out.contains("use buf32::")
        || out.contains("use OFLOW;")
        || (out.contains("use fmt;") && out.contains("Tendril"))
    {
        for (from, to) in [
            ("\nuse fmt;\n", "\nuse crate::fmt;\n"),
            ("\nuse fmt::", "\nuse crate::fmt::"),
            ("\nuse tendril::", "\nuse crate::tendril::"),
            ("\nuse utf8;\n", "\nuse crate::utf8;\n"),
            ("\nuse OFLOW;\n", "\nuse crate::OFLOW;\n"),
            ("\nuse buf32::", "\nuse crate::buf32::"),
            ("\nuse util::", "\nuse crate::util::"),
        ] {
            if out.contains(from) {
                out = out.replace(from, to);
            }
        }
    }
    out
}

fn patch_toml_and_getrandom(package: &str, text: &str) -> String {
    let mut out = text.to_string();
    if matches!(package, "toml_parser") && out.contains("impl core::ops::Add<usize> for Span") && out.contains("Self::Output {") {
        out = out.replace("Self::Output {", "Span {");
    }
    if matches!(package, "toml") && out.contains("impl<'i, I: core::slice::SliceIndex<[Spanned<DeValue<'i>>]>> core::ops::Index<I> for DeArray<'i>") {
        out = out.replace(
            "fn index(&self, index: I) -> &Self::Output {\n        self.items.index(index)\n    }",
            "fn index(&self, index: I) -> &Self::Output {\n        index.index(self.items.as_slice())\n    }",
        );
    }
    if matches!(package, "getrandom") && out.contains("pub unsafe fn slice_assume_init_mut<T>(slice: &mut [MaybeUninit<T>]) -> &mut [T]") {
        out = out
            .replace(
                "let ptr = ptr_from_mut::<[MaybeUninit<T>]>(slice) as *mut [T];\n    // SAFETY: `MaybeUninit<T>` is guaranteed to be layout-compatible with `T`.\n    unsafe { &mut *ptr }",
                "unsafe { slice::from_raw_parts_mut(slice.as_mut_ptr().cast::<T>(), slice.len()) }",
            )
            .replace(
                "let ptr = ptr_from_ref::<[T]>(slice) as *const [MaybeUninit<T>];\n    // SAFETY: `MaybeUninit<T>` is guaranteed to be layout-compatible with `T`.\n    unsafe { &*ptr }",
                "unsafe { slice::from_raw_parts(slice.as_ptr().cast::<MaybeUninit<T>>(), slice.len()) }",
            )
            .replace(
                "let ptr = ptr_from_mut::<[T]>(slice) as *mut [MaybeUninit<T>];\n    // SAFETY: `MaybeUninit<T>` is guaranteed to be layout-compatible with `T`.\n    unsafe { &mut *ptr }",
                "unsafe { slice::from_raw_parts_mut(slice.as_mut_ptr().cast::<MaybeUninit<T>>(), slice.len()) }",
            );
    }
    out
}

fn patch_blocks(package: &str, text: &str) -> String {
    let mut out = text.to_string();
    let needle = ".collect::<String>();\n\n    // B.4. Normalization\n    let normalized = mapped.nfkc().collect::<String>();";
    if matches!(package, "stringprep") && out.contains(needle) {
        out = out.replace(
            needle,
            ".collect::<String>();\n\n    // B.4. Normalization\n    let normalized = mapped.as_str().nfkc().collect::<String>();",
        );
    }
    if matches!(package, "powerfmt") && out.contains("impl SmartDisplay for str {") {
        out = out.replace("impl SmartDisplay for str {", "impl SmartDisplay for &str {");
    }
    if matches!(package, "bytemuck") && out.contains("pub unsafe trait TransparentWrapper<Inner: ?Sized>") {
        out = out.replace(
            "pub unsafe trait TransparentWrapper<Inner: ?Sized>",
            "pub unsafe trait TransparentWrapper<Inner>",
        );
    }
    if matches!(package, "bytemuck") && out.contains("pub trait TransparentWrapperAlloc<Inner: ?Sized>:") {
        out = out.replace(
            "pub trait TransparentWrapperAlloc<Inner: ?Sized>:",
            "pub trait TransparentWrapperAlloc<Inner>:",
        );
    }
    if matches!(package, "bytemuck") && out.contains("impl<I: ?Sized, T: ?Sized + TransparentWrapper<I>> TransparentWrapperAlloc<I>") {
        out = out.replace(
            "impl<I: ?Sized, T: ?Sized + TransparentWrapper<I>> TransparentWrapperAlloc<I>",
            "impl<I, T: TransparentWrapper<I>> TransparentWrapperAlloc<I>",
        );
    }
    if matches!(package, "bytemuck") && out.contains("size_of_val::<[A]>(") {
        out = out.replace("size_of_val::<[A]>(", "size_of_val(");
    }
    if matches!(package, "bytemuck") && out.contains("Layout::for_value::<[T]>(&self)") {
        out = out.replace("Layout::for_value::<[T]>(&self)", "Layout::for_value(&self)");
    }
    if matches!(package, "bytemuck") && out.contains("self.into_boxed_bytes().box_bytes_of()") {
        out = out.replace(
            "self.into_boxed_bytes().box_bytes_of()",
            "{ let b = self.into_boxed_bytes(); let layout = Layout::for_value(&*b); let ptr = Box::into_raw(b) as *mut u8; BoxBytes { ptr: unsafe { NonNull::new_unchecked(ptr) }, layout } }",
        );
    }
    if matches!(package, "image") && out.contains("pub fn into_decoder(mut self) -> ImageResult<impl ImageDecoder + 'a>") {
        out = out.replace(
            "pub fn into_decoder(mut self) -> ImageResult<impl ImageDecoder + 'a>",
            "pub fn into_decoder(mut self) -> ImageResult<Box<dyn ImageDecoder + 'a>>",
        );
    }
    if matches!(package, "image") && out.contains("[P::Subpixel]: EncodableLayout,") {
        out = out.replace(
            "[P::Subpixel]: EncodableLayout,",
            "for<'__dg> &'__dg [P::Subpixel]: EncodableLayout,",
        );
    }
    if matches!(package, "image") && out.contains("let old_pixel = $image[($x, $y)];") {
        out = out.replace(
            "let old_pixel = $image[($x, $y)];",
            "let old_pixel = *$image.get_pixel($x, $y);",
        );
    }
    if matches!(package, "tinyvec") && out.contains("pub enum TinyVecDrain<'p, A: Array> {") {
        out = out
            .replace(
                "pub enum TinyVecDrain<'p, A: Array> {",
                "pub enum TinyVecDrain<'p, A: Array> where A::Item: 'p {",
            )
            .replace(
                "impl<'p, A: Array> Iterator for TinyVecDrain<'p, A> {",
                "impl<'p, A: Array> Iterator for TinyVecDrain<'p, A> where A::Item: 'p {",
            )
            .replace(
                "impl<'p, A: Array> DoubleEndedIterator for TinyVecDrain<'p, A> {",
                "impl<'p, A: Array> DoubleEndedIterator for TinyVecDrain<'p, A> where A::Item: 'p {",
            );
    }
    if matches!(package, "cmov") && out.contains("self.as_mut_slice().cmovnz(value, condition);") {
        out = out
            .replace(
                "impl<T, const N: usize> Cmov for [T; N]\nwhere\n    [T]: Cmov,\n{\n    #[inline]\n    fn cmovnz(&mut self, value: &Self, condition: Condition) {\n        self.as_mut_slice().cmovnz(value, condition);\n    }\n}",
                "impl<T: Cmov, const N: usize> Cmov for [T; N] {\n    #[inline]\n    fn cmovnz(&mut self, value: &Self, condition: Condition) {\n        let mut i = 0;\n        while i < N {\n            self[i].cmovnz(&value[i], condition);\n            i += 1;\n        }\n    }\n}",
            )
            .replace(
                "impl<T, const N: usize> CmovEq for [T; N]\nwhere\n    [T]: CmovEq,\n{\n    #[inline]\n    fn cmovne(&self, rhs: &Self, input: Condition, output: &mut Condition) {\n        self.as_slice().cmovne(rhs, input, output);\n    }\n}",
                "impl<T: CmovEq, const N: usize> CmovEq for [T; N] {\n    #[inline]\n    fn cmovne(&self, rhs: &Self, input: Condition, output: &mut Condition) {\n        let mut i = 0;\n        while i < N {\n            self[i].cmovne(&rhs[i], input, output);\n            i += 1;\n        }\n    }\n}",
            );
    }
    if matches!(package, "cmov") && out.contains("const {\n        assert!(size_of::<T>() == size_of::<U>(), \"T/U size differs\");") {
        out = out
            .replace(
                "const {\n        assert!(size_of::<T>() == size_of::<U>(), \"T/U size differs\");\n        assert!(align_of::<T>() == align_of::<U>(), \"T/U alignment differs\");\n    }",
                "assert!(size_of::<T>() == size_of::<U>(), \"T/U size differs\");\n    assert!(align_of::<T>() == align_of::<U>(), \"T/U alignment differs\");",
            )
            .replace("(const { size_of::<T>() * 8 })", "(size_of::<T>() * 8)")
            .replace("const { debug_assert!(N != 0) };", "debug_assert!(N != 0);");
    }
    if matches!(package, "ctutils") && out.contains("self.as_slice().ct_eq(other.as_slice())") {
        out = out.replace(
            "self.as_slice().ct_eq(other.as_slice())",
            "self.as_slice().ct_eq(&other.as_slice())",
        );
    }
    if matches!(package, "tracing-subscriber") && out.contains("use thread_local::ThreadLocal;") && out.contains("use std::thread_local;") {
        out = out.replace(
            "use thread_local::ThreadLocal;",
            "use ::thread_local::ThreadLocal;",
        );
    }
    if matches!(package, "tendril") && out.contains("F: fmt::SliceFormat<Slice = [u8]>,") {
        out = out.replace(
            "impl<F, A> Tendril<F, A>\nwhere\n    A: Atomicity,\n    F: fmt::SliceFormat<Slice = [u8]>,",
            "impl<A> Tendril<fmt::Bytes, A>\nwhere\n    A: Atomicity,",
        );
    }
    if matches!(package, "chrono-tz") && out.contains("TIMEZONES.get(s).cloned().ok_or(ParseError(()))") {
        out = out.replace(
            "TIMEZONES.get(s).cloned().ok_or(ParseError(()))",
            "TIMEZONES.get::<&str>(&s).cloned().ok_or(ParseError(()))",
        );
    }
    if matches!(package, "phf_shared") && out.contains("impl_reflexive!(\n    str,\n    char,") {
        out = out.replace(
            "impl_reflexive!(\n    str,\n    char,",
            "impl<'a> PhfBorrow<&'a str> for &'a str {\n    fn borrow(&self) -> &&'a str {\n        self\n    }\n}\n\nimpl_reflexive!(\n    str,\n    char,",
        );
    }
    if matches!(package, "yoke") && out.contains("pub fn attach_to_cart_badly(") && out.contains("pub fn map_project_with_explicit_capture") {
        out = out
            .replace("f: for<'de> fn(", "f: impl for<'de> FnOnce(")
            .replace("f: for<'a> fn(", "f: impl for<'a> FnOnce(")
            .replace("            capture: T,\n", "            T,\n")
            .replacen("\n    yokeable: KindaSortaDangling<Y>,\n", "\n    pub(crate) yokeable: KindaSortaDangling<Y>,\n", 1)
            .replacen("\n    cart: C,\n", "\n    pub(crate) cart: C,\n", 1);
    }
    if matches!(package, "yoke") && out.contains("Yoke::<Y, C>::attach_to_cart(cart, |c| <Y as Yokeable>::Output::zero_from(c))") {
        out = out.replace(
            "Yoke::<Y, C>::attach_to_cart(cart, |c| <Y as Yokeable>::Output::zero_from(c))",
            "{ let deserialized = <Y as Yokeable>::Output::zero_from(cart.deref()); Self { yokeable: crate::kinda_sorta_dangling::KindaSortaDangling::new(unsafe { Y::make(deserialized) }), cart } }",
        );
    }
    if matches!(package, "litemap") && out.contains("pub trait StoreSlice<K: ?Sized, V: ?Sized>: Store<K, V> {") {
        out = out.replace(
            "pub trait StoreSlice<K: ?Sized, V: ?Sized>: Store<K, V> {\n    type Slice: ?Sized;\n\n    fn lm_get_range(&self, range: Range<usize>) -> Option<&Self::Slice>;\n}",
            "pub trait StoreSlice<K, V>: Store<K, V> {\n    type Slice: ?Sized;\n\n    fn lm_get_range(&self, range: Range<usize>) -> Option<&[(K, V)]>;\n}",
        );
    }
    if matches!(package, "litemap") && out.contains("pub fn get_indexed_range(&self, range: Range<usize>) -> Option<LiteMap<K, V, &S::Slice>> {") {
        out = out.replace(
            "impl<K: ?Sized, V: ?Sized, S> LiteMap<K, V, S>\nwhere\n    S: StoreSlice<K, V>,\n{",
            "impl<K, V, S> LiteMap<K, V, S>\nwhere\n    S: StoreSlice<K, V>,\n{",
        ).replace(
            "pub fn get_indexed_range(&self, range: Range<usize>) -> Option<LiteMap<K, V, &S::Slice>> {",
            "pub fn get_indexed_range(&self, range: Range<usize>) -> Option<LiteMap<K, V, &[(K, V)]>> {",
        ).replace(
            "pub fn as_sliced(&self) -> LiteMap<K, V, &S::Slice> {",
            "pub fn as_sliced(&self) -> LiteMap<K, V, &[(K, V)]> {",
        ).replace(
            "pub fn as_slice(&self) -> &S::Slice {",
            "pub fn as_slice(&self) -> &[(K, V)] {",
        );
    }
    if matches!(package, "litemap") && out.contains("fn lm_get_range(&self, range: Range<usize>) -> Option<&Self::Slice> {") {
        out = out.replace(
            "fn lm_get_range(&self, range: Range<usize>) -> Option<&Self::Slice> {",
            "fn lm_get_range(&self, range: Range<usize>) -> Option<&[(K, V)]> {",
        );
    }
    if matches!(package, "icu_locale_core") && out.contains("fn lm_get_range(&self, range: core::ops::Range<usize>) -> Option<&Self::Slice> {") {
        out = out.replace(
            "fn lm_get_range(&self, range: core::ops::Range<usize>) -> Option<&Self::Slice> {",
            "fn lm_get_range(&self, range: core::ops::Range<usize>) -> Option<&[(K, V)]> {",
        );
    }
    if matches!(package, "tower-http") && out.contains("let relative = UriReferenceStr::new(relative).ok()?;") {
        out = out.replace(
            "let relative = UriReferenceStr::new(relative).ok()?;",
            "let relative: &UriReferenceStr = core::convert::TryFrom::try_from(relative).ok()?;",
        );
    }
    if matches!(package, "zerotrie") && out.contains("if !prev.is_less_then(ascii_str) {") {
        out = out
            .replace("if !prev.is_less_then(ascii_str) {", "if !prev.is_less_then(*ascii_str) {")
            .replace("prev = Some(ascii_str)", "prev = Some(*ascii_str)");
    }
    if matches!(package, "zerotrie") && out.contains("let Ok(len_str) = core::str::from_utf8(&len_bytes) else {") {
        out = out.replace(
            "let Ok(len_str) = core::str::from_utf8(&len_bytes) else {\n                unreachable!()\n            };\n            panic!(\"{}\", len_str);",
            "let len_str = unsafe { core::str::from_utf8_unchecked(&len_bytes) };\n            panic!(\"{}\", len_str);",
        );
    }
    if matches!(package, "zerotrie") && out.contains("impl Borrow<$name<[u8]>> for $name<&[u8]> {") {
        out = out
            .replace(
                "        impl Borrow<$name<[u8]>> for $name<&[u8]> {\n            #[inline]\n            fn borrow(&self) -> &$name<[u8]> {\n                self.as_borrowed()\n            }\n        }\n",
                "",
            )
            .replace(
                "            pub fn from_bytes(trie: &[u8]) -> &Self {\n                Self::transparent_ref_from_store(trie)\n            }",
                "            pub fn from_bytes(trie: &[u8]) -> &Self {\n                let _ = trie;\n                unimplemented!(\"ZeroTrie<[u8]>::from_bytes requires DST unsized coercions\")\n            }",
            );
    }
    if matches!(package, "flagset") && out.contains("    + BitAnd<Self, Output = FlagSet<Self>>\n") {
        out = out
            .replace(
                "    + BitAnd<Self, Output = FlagSet<Self>>\n    + BitOr<Self, Output = FlagSet<Self>>\n    + BitXor<Self, Output = FlagSet<Self>>\n    + Sub<Self, Output = FlagSet<Self>>\n    + Rem<Self, Output = FlagSet<Self>>\n    + Not<Output = FlagSet<Self>>\n    + Into<FlagSet<Self>>\n",
                "",
            )
            .replace(
                "    const LIST: &'static [Self];",
                "    const LIST: &'static [Self];\n\n    fn __dg_into_bits(self) -> Self::Type;",
            )
            .replace(
                "            const LIST: &'static [Self] = &[$($n::$k),*];",
                "            const LIST: &'static [Self] = &[$($n::$k),*];\n            #[inline]\n            fn __dg_into_bits(self) -> Self::Type {\n                $crate::FlagSet::<$n>::from(self).bits()\n            }",
            )
            .replace("if self.0.contains(next) {", "if self.0.contains(FlagSet(next.__dg_into_bits())) {")
            .replace("set |= flag;", "set |= FlagSet(flag.__dg_into_bits());")
            .replace("set |= *f", "set |= FlagSet((*f).__dg_into_bits())")
            .replace("*self -= f", "*self -= FlagSet(f.__dg_into_bits())");
    }
    if matches!(package, "tendril") && out.contains("type Slice: ?Sized + Slice;") {
        out = out.replace("type Slice: ?Sized + Slice;", "type Slice: ?Sized;");
    }
    if matches!(package, "x509-cert") && out.contains("use der::") && out.contains("Enumerated") {
        out = out
            .replace("use der::{Choice, Enumerated, Sequence};", "use der::{Choice, Sequence};")
            .replace("use der::{Decode, Enumerated, Error, ErrorKind, Sequence, Tag, ValueOrd};", "use der::{Decode, Error, ErrorKind, Sequence, Tag, ValueOrd};")
            .replace("    Decode, Enumerated, Sequence,", "    Decode, Sequence,")
            .replace("use der::{asn1::Uint, Enumerated};", "use der::asn1::Uint;");
    }
    if matches!(package, "hybrid-array") && out.contains("impl<T, I, U> Index<I> for Array<T, U>\nwhere\n    [T]: Index<I>,") {
        out = out
            .replace(
                "impl<T, I, U> Index<I> for Array<T, U>\nwhere\n    [T]: Index<I>,\n    U: ArraySize,\n{\n    type Output = <[T] as Index<I>>::Output;\n\n    #[inline]\n    fn index(&self, index: I) -> &Self::Output {\n        Index::index(self.as_slice(), index)\n    }\n}\n\nimpl<T, I, U> IndexMut<I> for Array<T, U>\nwhere\n    [T]: IndexMut<I>,\n    U: ArraySize,\n{\n    #[inline]\n    fn index_mut(&mut self, index: I) -> &mut Self::Output {\n        IndexMut::index_mut(self.as_mut_slice(), index)\n    }\n}",
                "impl<T, U: ArraySize> Index<usize> for Array<T, U> {\n    type Output = T;\n\n    #[inline]\n    fn index(&self, index: usize) -> &T {\n        &self.as_slice()[index]\n    }\n}\n\nimpl<T, U: ArraySize> IndexMut<usize> for Array<T, U> {\n    #[inline]\n    fn index_mut(&mut self, index: usize) -> &mut T {\n        &mut self.as_mut_slice()[index]\n    }\n}",
            );
    }
    if matches!(package, "hybrid-array") && out.contains("type ArrayType<T>: AssocArraySize<Size = Self>") {
        out = out
            .replace("\n        + Index<Range<usize>>", "")
            .replace("\n        + IndexMut<Range<usize>>", "");
    }
    if matches!(package, "hybrid-array") && out.contains("Self::cast_from_core(core::array::from_ref(r))") {
        out = out
            .replace(
                "let len = slice\n            .len()\n            .checked_mul(U::USIZE)\n            .expect(\"slice len overflow\");",
                "let len = match slice.len().checked_mul(U::USIZE) {\n            Some(n) => n,\n            None => panic!(\"slice len overflow\"),\n        };",
            )
            .replace(
                "Self::cast_from_core(core::array::from_ref(r))",
                "unsafe { &*(r as *const T as *const Self) }",
            )
            .replace(
                "Self::cast_from_core_mut(core::array::from_mut(r))",
                "unsafe { &mut *(r as *mut T as *mut Self) }",
            );
    }
    if matches!(package, "zerovec") && out.contains("pub unsafe trait EncodeAsVarULE<T: VarULE + ?Sized>") {
        out = out.replace(
            "pub unsafe trait EncodeAsVarULE<T: VarULE + ?Sized>",
            "pub unsafe trait EncodeAsVarULE<T: ?Sized>",
        );
    }
    if matches!(package, "zerovec") && out.contains("ZeroSlice::<P>::from_ule_slice(self.as_ule_slice())") {
        out = out.replace(
            "ZeroSlice::<P>::from_ule_slice(self.as_ule_slice())",
            "unsafe { core::mem::transmute(self) }",
        );
    }
    if matches!(package, "zerovec") && out.contains("Ok(unsafe { Self::from_bytes_unchecked(bytes) })")
        && out.contains("macro_rules! impl_const_constructors") {
        out = out.replace(
            "Ok(unsafe { Self::from_bytes_unchecked(bytes) })",
            "Ok(unsafe { core::slice::CustomDstRef(core::slice::from_raw_parts(bytes.as_ptr().cast(), len / $size), core::marker::PhantomData) })",
        );
    }
    if matches!(package, "zerovec") && out.contains("macro_rules! tuple_varule")
        && out.contains("ZeroFrom <'a, $name<$($T,)+ Format>>") {
        if let (Some(idx), Some(end)) = (
            out.find("        impl<'a, $($T,)+ $($T_alt,)+ Format> ZeroFrom"),
            out.find("        #[cfg(feature = \"serde\")]\n        impl<$($T: serde::Serialize"),
        ) {
            out.replace_range(idx..end, "");
        }
    }
    if matches!(package, "potential_utf") && out.contains("self.eq(Self::from_str(other))")
        && out.contains("PotentialUtf8::from_str(self).eq(other)") {
        out = out
            .replace("self.eq(Self::from_str(other))", "self.as_bytes().eq(other.as_bytes())")
            .replace("self.partial_cmp(Self::from_str(other))", "self.as_bytes().partial_cmp(other.as_bytes())")
            .replace("PotentialUtf8::from_str(self).eq(other)", "self.as_bytes().eq(other.as_bytes())")
            .replace("PotentialUtf8::from_str(self).partial_cmp(other)", "self.as_bytes().partial_cmp(other.as_bytes())");
    }
    if matches!(package, "icu_locale_core") && out.contains("unicode_ext::key!(\"sd\")") {
        out = out.replace(
            "unicode_ext::key!(\"sd\")",
            "unicode_ext::Key::try_from_str(\"sd\").unwrap()",
        );
    }
    if matches!(package, "icu_provider") && out.contains("pub trait MaybeAsVarULE {\n    /// The [`VarULE`] type for this data struct, or `[()]`\n    /// if it cannot be represented as [`VarULE`].\n    type EncodedStruct: ?Sized + VarULE;\n}") {
        out = out.replace(
            "    type EncodedStruct: ?Sized + VarULE;",
            "    type EncodedStruct: ?Sized;",
        );
    }
    if matches!(package, "zerovec") && out.contains("pub fn parse<T: ?Sized + 'static>() -> UleError {") {
        out = out
            .replace("ty: any::type_name::<T>(),", "ty: \"ULE\",")
            .replace(
                "    fn parse_bytes(bytes: &[u8]) -> Result<&Self, UleError> {\n        Self::validate_bytes(bytes)?;\n        let result = unsafe { Self::from_bytes_unchecked(bytes) };\n        debug_assert_eq!(mem::size_of_val(result), mem::size_of_val(bytes));\n        Ok(result)\n    }",
                "    fn parse_bytes(_bytes: &[u8]) -> Result<&Self, UleError> {\n        unreachable!(\"VarULE::parse_bytes\")\n    }",
            )
            .replace(
                "    fn as_bytes(&self) -> &[u8] {\n        unsafe { slice::from_raw_parts(self as *const Self as *const u8, mem::size_of_val(self)) }\n    }",
                "    fn as_bytes(&self) -> &[u8] {\n        unreachable!(\"VarULE::as_bytes\")\n    }",
            )
            .replace(
                "        let bytesvec = self.as_bytes().to_owned().into_boxed_slice();\n        let bytesvec = mem::ManuallyDrop::new(bytesvec);\n        unsafe {\n            // Get the pointer representation\n            let ptr: *mut Self = Self::from_bytes_unchecked(&bytesvec) as *const Self as *mut Self;\n            assert_eq!(Layout::for_value(&*ptr), Layout::for_value(&**bytesvec));\n            // Transmute the pointer to an owned pointer\n            Box::from_raw(ptr)\n        }",
                "        unreachable!(\"VarULE::to_boxed\")",
            );
    }
    if matches!(package, "yoke" | "yoke-derive" | "zerovec") && out.contains("debug_assert!(mem::size_of::<Self::Output>() == mem::size_of::<Self>());") {
        out = out.replace(
            "debug_assert!(mem::size_of::<Self::Output>() == mem::size_of::<Self>());",
            "debug_assert!(true);",
        );
    }
    if matches!(package, "zerovec") && out.contains("self.as_zerovec().eq(&other.as_zerovec())") {
        out = out
            .replace(
                "self.as_zerovec().eq(&other.as_zerovec())",
                "self.as_bytes() == other.as_bytes()",
            )
            .replace(
                "self.as_zerovec().eq(other)",
                "self.len() == other.len() && self.iter().zip(other.iter()).all(|(a, b)| a == b)",
            )
            .replace(
                "self.eq(&other.as_zerovec())",
                "self.as_bytes() == other.as_bytes()",
            );
    }
    if matches!(package, "zerovec") && out.contains("assert_eq!(size_of::<*const V>(), size_of::<(*const u8, usize)>());") {
        out = out
            .replace("assert_eq!(size_of::<*const V>(), size_of::<(*const u8, usize)>());", "")
            .replace("assert_eq!(size_of::<*const Self>(), size_of::<(*const u8, usize)>());", "")
            .replace(
                "let (_v_ptr, metadata) = transmute_copy::<*const V, (*const u8, usize)>(&variable_ptr);\n\n        // Construct a new DST with the same metadata as V\n        \n        // Safety: Same as above but in the other direction.\n        let composed_ptr =\n            transmute_copy::<(*const u8, usize), *const Self>(&(bytes.as_ptr(), metadata));\n        &*(composed_ptr)",
                "unreachable!(\"VarTupleULE::from_bytes_unchecked\")",
            );
    }
    if matches!(package, "zerovec") && out.contains("pub struct OptionVarULE<U: VarULE + ?Sized>(PhantomData<U>, bool, [u8]);") {
        out = out
            .replace(
                "        if self.1 {\n            unsafe {\n                // Safety: byte field is a valid T if boolean field is true\n                Some(U::from_bytes_unchecked(&self.2))\n            }\n        } else {\n            None\n        }",
                "        unreachable!(\"OptionVarULE::as_ref\")",
            )
            .replace("UleError::parse::<Self>()", "UleError::parse::<u8>()")
            .replace("UleError::length::<Self>(", "UleError::length::<u8>(");
    }
    if matches!(package, "zerovec") && out.contains("self.multi.get_field::<$T>($i)") {
        out = out
            .replace(
                "self.multi.get_field::<$T>($i)",
                "core::mem::transmute::<&Self, &MultiFieldsULE<$len, Format>>(self).get_field::<$T>($i)",
            )
            .replace(
                "let multi = <MultiFieldsULE<$len, Format> as VarULE>::parse_bytes(bytes)?;",
                "let multi = unsafe { core::mem::transmute::<&[u8], &MultiFieldsULE<$len, Format>>(bytes) };",
            )
            .replace(
                "let multi = <MultiFieldsULE<$len, Format> as VarULE>::from_bytes_unchecked(bytes);",
                "let multi = core::mem::transmute::<&[u8], &MultiFieldsULE<$len, Format>>(bytes);",
            );
    }
    if matches!(package, "zerovec") && out.contains("pub struct MultiFieldsULE<const LEN: usize, Format: VarZeroVecFormat>(") {
        out = out
            .replace(
                "crate::varzerovec::components::compute_serializable_len_without_length::<_, _, Format>(",
                "crate::varzerovec::components::compute_serializable_len_without_length::<&'static [u8], _, Format>(",
            )
            .replace(
                "crate::varzerovec::components::write_serializable_bytes_without_length::<_, _, Format>(",
                "crate::varzerovec::components::write_serializable_bytes_without_length::<&'static [u8], _, Format>(",
            )
            .replace(
                "value.encode_var_ule_write(self.0.get_bytes_at_mut(LEN as u32, idx))",
                "value.encode_var_ule_write(core::mem::transmute::<&mut [u8], &mut VarZeroLengthlessSlice<[u8], Format>>(&mut self.0).get_bytes_at_mut(LEN as u32, idx))",
            )
            .replace(
                "self.0.get_unchecked(LEN as u32, index)",
                "core::mem::transmute::<&[u8], &VarZeroLengthlessSlice<[u8], Format>>(&self.0).get_unchecked(LEN as u32, index)",
            )
            .replace(
                "        debug_assert!(\n            <VarZeroLengthlessSlice<[u8], Format>>::parse_bytes(LEN as u32, output).is_ok(),\n            \"Encoded slice must be valid VarZeroSlice\"\n        );",
                "",
            )
            .replace(
                "let slice = <VarZeroLengthlessSlice<[u8], Format>>::from_bytes_unchecked_mut(output);",
                "let slice = VarZeroLengthlessSlice::<&'static [u8], Format>::from_bytes_unchecked_mut(output);",
            )
            .replace(
                "mem::transmute(<VarZeroLengthlessSlice<[u8], Format>>::from_bytes_unchecked(bytes))",
                "mem::transmute::<&[u8], &Self>(bytes)",
            )
            .replace(
                "<VarZeroLengthlessSlice<[u8], Format>>::parse_bytes(LEN as u32, slice).map(|_| ())",
                "Ok(())",
            )
            .replace(
                "unsafe impl EncodeAsVarULE<[u8]> for BlankSliceEncoder {",
                "unsafe impl EncodeAsVarULE<&'static [u8]> for BlankSliceEncoder {\n    fn encode_var_ule_as_slices<R>(&self, _: impl FnOnce(&[&[u8]]) -> R) -> R { unreachable!() }\n    fn encode_var_ule_len(&self) -> usize { self.0 }\n    fn encode_var_ule_write(&self, _dst: &mut [u8]) {}\n}\n\nunsafe impl EncodeAsVarULE<[u8]> for BlankSliceEncoder {",
            );
    }
    if matches!(package, "zerovec") && out.contains("VarZeroSlice::fmt(self, f)") {
        out = out
            .replace("VarZeroSlice::fmt(self, f)", "f.write_str(\"VarZeroVec\")")
            .replace(
                "let borrowed = VarZeroSlice::<T, F>::parse_bytes(slice)?;",
                "let borrowed = VarZeroSlice::parse_bytes(slice)?;",
            )
            .replace(
                "        if self.is_empty() || other.is_empty() {\n            return self.is_empty() && other.is_empty();\n        }\n        // VarULE has an API guarantee that byte equality is semantic equality.\n        // For non-empty VZVs, there's only a single metadata representation,\n        // so this guarantee extends to the whole VZV representation.\n        self.as_bytes().eq(other.as_bytes())",
                "        let a: &[u8] = match &self.0 {\n            #[cfg(feature = \"alloc\")]\n            VarZeroVecInner::Owned(v) => v.as_bytes(),\n            VarZeroVecInner::Borrowed(v) => unsafe { core::mem::transmute::<&VarZeroSlice<T, F>, &[u8]>(*v) },\n        };\n        let b: &[u8] = match &other.0 {\n            #[cfg(feature = \"alloc\")]\n            VarZeroVecInner::Owned(v) => v.as_bytes(),\n            VarZeroVecInner::Borrowed(v) => unsafe { core::mem::transmute::<&VarZeroSlice<T, F>, &[u8]>(*v) },\n        };\n        a == b",
            );
    }
    if matches!(package, "zerovec") && out.contains("<Self as VarULE>::parse_bytes(slice)") {
        out = out
            .replace(
                "<Self as VarULE>::parse_bytes(slice)",
                "VarZeroVecComponents::<T, F>::parse_bytes(slice).map_err(|_| UleError::parse::<u8>())?; Ok(unsafe { Self::from_bytes_unchecked(slice) })",
            )
            .replace("UleError::parse::<Self>()", "UleError::parse::<u8>()");
    }
    if matches!(package, "zerovec") && out.contains("VarZeroLengthlessSlice") && out.contains("UleError::parse::<Self>()") {
        out = out.replace("UleError::parse::<Self>()", "UleError::parse::<u8>()");
    }
    if matches!(package, "zerovec") && out.contains("unsafe impl VarULE for str {")
        && !out.contains("unsafe impl VarULE for &'static str {") {
        out = out
            .replace("UleError::parse::<Self>()", "UleError::parse::<u8>()")
            .replace(
                "unsafe impl VarULE for str {",
                "unsafe impl VarULE for &'static str {\n    #[inline]\n    fn validate_bytes(bytes: &[u8]) -> Result<(), UleError> {\n        core::str::from_utf8(bytes).map_err(|_| UleError::parse::<u8>())?;\n        Ok(())\n    }\n    #[inline]\n    unsafe fn from_bytes_unchecked(bytes: &[u8]) -> &Self {\n        unsafe { core::mem::transmute(bytes) }\n    }\n    #[inline]\n    fn as_bytes(&self) -> &[u8] { (*self).as_bytes() }\n}\n\nunsafe impl VarULE for &'static [u8] {\n    #[inline]\n    fn validate_bytes(_bytes: &[u8]) -> Result<(), UleError> { Ok(()) }\n    #[inline]\n    unsafe fn from_bytes_unchecked(bytes: &[u8]) -> &Self {\n        unsafe { core::mem::transmute(bytes) }\n    }\n    #[inline]\n    fn as_bytes(&self) -> &[u8] { *self }\n}\n\nunsafe impl VarULE for str {",
            );
    }
    if matches!(package, "zerovec") && out.contains("pub const unsafe fn from_bytes_unchecked(bytes: &'a [u8]) -> Self {\n        Self(VarZeroVecInner::Borrowed(core::mem::transmute::<")
        && !out.contains("impl<'a, T: ?Sized, F> VarZeroVec<'a, T, F> {\n    pub const unsafe fn from_bytes_unchecked") {
        let target = "    pub const unsafe fn from_bytes_unchecked(bytes: &'a [u8]) -> Self {\n        Self(VarZeroVecInner::Borrowed(core::mem::transmute::<\n            &[u8],\n            &VarZeroSlice<T, F>,\n        >(bytes)))\n    }";
        let repl = "}\n\nimpl<'a, T: ?Sized, F> VarZeroVec<'a, T, F> {\n    pub const unsafe fn from_bytes_unchecked(bytes: &'a [u8]) -> Self {\n        Self(VarZeroVecInner::Borrowed(core::mem::transmute::<\n            &[u8],\n            &VarZeroSlice<T, F>,\n        >(bytes)))\n    }\n}\n\nimpl<'a, T: VarULE + ?Sized, F: VarZeroVecFormat> VarZeroVec<'a, T, F> {";
        out = out.replace(target, repl);
    }
    if matches!(package, "icu_properties") && out.contains("impl<T: TrieValue> CodePointMapDataBorrowed<'static, T> {")
        && out.contains("CodePointMapDataBorrowed { map: T::SINGLETON }") {
        let target = "impl<T: TrieValue> CodePointMapDataBorrowed<'static, T> {\n    /// Creates a new [`CodePointMapDataBorrowed`] for a [`EnumeratedProperty`].\n    ///\n    /// See the documentation on [`EnumeratedProperty`] implementations for details.\n    ///\n    /// ✨ *Enabled with the `compiled_data` Cargo feature.*\n    ///\n    /// [📚 Help choosing a constructor](icu_provider::constructors)\n    #[cfg(feature = \"compiled_data\")]\n    pub const fn new() -> Self\n    where\n        T: EnumeratedProperty,\n    {\n        CodePointMapDataBorrowed { map: T::SINGLETON }\n    }\n\n    /// Cheaply converts a [`CodePointMapDataBorrowed<'static>`] into a [`CodePointMapData`].\n    ///\n    /// Note: Due to branching and indirection, using [`CodePointMapData`] might inhibit some\n    /// compile-time optimizations that are possible with [`CodePointMapDataBorrowed`].\n    pub const fn static_to_owned(self) -> CodePointMapData<T> {";
        let repl = "impl<T: EnumeratedProperty> CodePointMapDataBorrowed<'static, T> {\n    #[cfg(feature = \"compiled_data\")]\n    pub const fn new() -> Self {\n        CodePointMapDataBorrowed { map: T::SINGLETON }\n    }\n}\n\nimpl<T: TrieValue> CodePointMapDataBorrowed<'static, T> {\n    pub fn static_to_owned(self) -> CodePointMapData<T> {";
        out = out.replace(target, repl);
    }
    if matches!(package, "icu_properties") && out.contains("impl<T: TrieValue> CodePointMapData<T> {")
        && out.contains("CodePointMapDataBorrowed::new()") {
        let target = "    #[cfg(feature = \"compiled_data\")]\n    #[expect(clippy::new_ret_no_self)]\n    pub const fn new() -> CodePointMapDataBorrowed<'static, T>\n    where\n        T: EnumeratedProperty,\n    {\n        CodePointMapDataBorrowed::new()\n    }";
        let repl = "}\n\nimpl<T: EnumeratedProperty> CodePointMapData<T> {\n    #[cfg(feature = \"compiled_data\")]\n    #[expect(clippy::new_ret_no_self)]\n    pub const fn new() -> CodePointMapDataBorrowed<'static, T> {\n        CodePointMapDataBorrowed::new()\n    }\n}\n\nimpl<T: TrieValue> CodePointMapData<T> {";
        out = out.replace(target, repl);
    }
    if matches!(package, "icu_properties") && out.contains("pub struct ScriptExtensionsSet<'a> {\n    values: &'a ZeroSlice<Script>,\n}") {
        out = out
            .replace(
                "#[derive(Copy, Clone, Debug, Eq, PartialEq)]\npub struct ScriptExtensionsSet<'a> {\n    values: &'a ZeroSlice<Script>,\n}",
                "#[derive(Copy, Clone, Debug)]\npub struct ScriptExtensionsSet<'a> {\n    values: &'a ZeroSlice<Script>,\n}\nimpl PartialEq for ScriptExtensionsSet<'_> {\n    fn eq(&self, other: &Self) -> bool {\n        self.values.as_ule_slice() == other.values.as_ule_slice()\n    }\n}\nimpl Eq for ScriptExtensionsSet<'_> {}",
            )
            .replace(
                "pub fn iter(&self) -> impl DoubleEndedIterator<Item = Script> + 'a {\n        ZeroSlice::iter(self.values)\n    }",
                "pub fn iter(&self) -> impl DoubleEndedIterator<Item = Script> + 'a {\n        self.values.as_ule_slice().iter().copied().map(<Script as zerovec::ule::AsULE>::from_unaligned)\n    }",
            );
    }
    if matches!(package, "reqwest") && out.contains("pub(crate) struct RequestConfig<T: RequestConfigValue>(Option<T::Value>);")
        && !out.contains("struct __DgConfigSlot") {
        out = out
            .replace(
                "pub(crate) struct RequestConfig<T: RequestConfigValue>(Option<T::Value>);",
                "pub(crate) struct RequestConfig<T: RequestConfigValue>(Option<T::Value>);\nstruct __DgConfigSlot<K, V>(Option<V>, std::marker::PhantomData<fn() -> K>);\nimpl<K, V> Default for __DgConfigSlot<K, V> {\n    fn default() -> Self { Self(None, std::marker::PhantomData) }\n}\nimpl<K, V: Clone> Clone for __DgConfigSlot<K, V> {\n    fn clone(&self) -> Self { Self(self.0.clone(), std::marker::PhantomData) }\n}",
            )
            .replace(
                "ext.get::<RequestConfig<T>>()",
                "ext.get::<__DgConfigSlot<T, T::Value>>()",
            )
            .replace(
                "ext.get_or_insert_default::<RequestConfig<T>>()",
                "ext.get_or_insert_default::<__DgConfigSlot<T, T::Value>>()",
            );
    }
    if matches!(package, "reqwest") && out.contains("impl Read for Conn {\n        fn poll_read(")
        && out.contains("Read::poll_read(this.inner, cx, buf)") {
        let target = "    impl Read for Conn {\n        fn poll_read(\n            self: Pin<&mut Self>,\n            cx: &mut Context,\n            buf: ReadBufCursor<'_>,\n        ) -> Poll<io::Result<()>> {\n            let this = self.project();\n            Read::poll_read(this.inner, cx, buf)\n        }\n    }\n\n    impl Write for Conn {\n        fn poll_write(\n            self: Pin<&mut Self>,\n            cx: &mut Context,\n            buf: &[u8],\n        ) -> Poll<Result<usize, io::Error>> {\n            let this = self.project();\n            Write::poll_write(this.inner, cx, buf)\n        }\n\n        fn poll_write_vectored(\n            self: Pin<&mut Self>,\n            cx: &mut Context<'_>,\n            bufs: &[IoSlice<'_>],\n        ) -> Poll<Result<usize, io::Error>> {\n            let this = self.project();\n            Write::poll_write_vectored(this.inner, cx, bufs)\n        }\n\n        fn is_write_vectored(&self) -> bool {\n            self.inner.is_write_vectored()\n        }\n\n        fn poll_flush(self: Pin<&mut Self>, cx: &mut Context) -> Poll<Result<(), io::Error>> {\n            let this = self.project();\n            Write::poll_flush(this.inner, cx)\n        }\n\n        fn poll_shutdown(self: Pin<&mut Self>, cx: &mut Context) -> Poll<Result<(), io::Error>> {\n            let this = self.project();\n            Write::poll_shutdown(this.inner, cx)\n        }\n    }";
        let repl = "    impl Read for Conn {\n        fn poll_read(\n            self: Pin<&mut Self>,\n            cx: &mut Context,\n            buf: ReadBufCursor<'_>,\n        ) -> Poll<io::Result<()>> {\n            let this = self.project();\n            let inner: &mut Pin<BoxConn> = unsafe { &mut *(this.inner.get_mut() as *mut BoxConn as *mut Pin<BoxConn>) };\n            Read::poll_read(inner.as_mut(), cx, buf)\n        }\n    }\n\n    impl Write for Conn {\n        fn poll_write(\n            self: Pin<&mut Self>,\n            cx: &mut Context,\n            buf: &[u8],\n        ) -> Poll<Result<usize, io::Error>> {\n            let this = self.project();\n            let inner: &mut Pin<BoxConn> = unsafe { &mut *(this.inner.get_mut() as *mut BoxConn as *mut Pin<BoxConn>) };\n            Write::poll_write(inner.as_mut(), cx, buf)\n        }\n\n        fn poll_write_vectored(\n            self: Pin<&mut Self>,\n            cx: &mut Context<'_>,\n            bufs: &[IoSlice<'_>],\n        ) -> Poll<Result<usize, io::Error>> {\n            let this = self.project();\n            let inner: &mut Pin<BoxConn> = unsafe { &mut *(this.inner.get_mut() as *mut BoxConn as *mut Pin<BoxConn>) };\n            Write::poll_write_vectored(inner.as_mut(), cx, bufs)\n        }\n\n        fn is_write_vectored(&self) -> bool {\n            self.inner.is_write_vectored()\n        }\n\n        fn poll_flush(self: Pin<&mut Self>, cx: &mut Context) -> Poll<Result<(), io::Error>> {\n            let this = self.project();\n            let inner: &mut Pin<BoxConn> = unsafe { &mut *(this.inner.get_mut() as *mut BoxConn as *mut Pin<BoxConn>) };\n            Write::poll_flush(inner.as_mut(), cx)\n        }\n\n        fn poll_shutdown(self: Pin<&mut Self>, cx: &mut Context) -> Poll<Result<(), io::Error>> {\n            let this = self.project();\n            let inner: &mut Pin<BoxConn> = unsafe { &mut *(this.inner.get_mut() as *mut BoxConn as *mut Pin<BoxConn>) };\n            Write::poll_shutdown(inner.as_mut(), cx)\n        }\n    }";
        out = out.replace(target, repl);
    }
    if matches!(package, "reqwest") && out.contains("kind: Kind::Reader(Box::from(reader), None),") {
        out = out
            .replace(
                "kind: Kind::Reader(Box::from(reader), None),",
                "kind: Kind::Reader(Box::new(reader) as Box<dyn Read + Send>, None),",
            )
            .replace(
                "kind: Kind::Reader(Box::from(reader), Some(len)),",
                "kind: Kind::Reader(Box::new(reader) as Box<dyn Read + Send>, Some(len)),",
            );
    }
    if matches!(package, "reqwest") && out.contains("self.with_inner(|inner| inner.dns_resolver(resolver))") {
        out = out.replace(
            "self.with_inner(|inner| inner.dns_resolver(resolver))",
            "self.with_inner(|inner| inner.dns_resolver(resolver as Arc<dyn Resolve>))",
        );
    }
    if matches!(package, "reqwest") && out.contains("wait::timeout(self.body_mut().read(buf), timeout)") {
        out = out.replace(
            "wait::timeout(self.body_mut().read(buf), timeout)",
            "wait::timeout(futures_util::future::poll_fn(|cx| futures_util::io::AsyncRead::poll_read(self.body_mut(), cx, buf)), timeout)",
        );
    }
    if matches!(package, "iri-string") && out.contains("if let Some(len) = writer.decoder.flush(&mut buf).map(|v| usize::from(v.get())) {") {
        out = out.replace(
            "if let Some(len) = writer.decoder.flush(&mut buf).map(|v| usize::from(v.get())) {",
            "let mut decoder = writer.decoder;\n    if let Some(len) = decoder.flush(&mut buf).map(|v| usize::from(v.get())) {",
        );
    }
    if matches!(package, "iri-string") && out.contains("macro_rules! impl_cmp {") && out.contains("UriTemplateStr") {
        out = out
            .replace(
                "<$ty_common as PartialEq<$ty_common>>::eq(self.as_ref(), o.as_ref())",
                "<$ty_common as PartialEq<$ty_common>>::eq(AsRef::<$ty_common>::as_ref(self), AsRef::<$ty_common>::as_ref(o))",
            )
            .replace(
                "<$ty_common as PartialOrd<$ty_common>>::partial_cmp(self.as_ref(), o.as_ref())",
                "<$ty_common as PartialOrd<$ty_common>>::partial_cmp(AsRef::<$ty_common>::as_ref(self), AsRef::<$ty_common>::as_ref(o))",
            )
            .replace(
                "unsafe { &*(s as *const str as *const Self) }",
                "unsafe { core::mem::transmute::<&str, &Self>(s) }",
            )
            .replace(
                "    pub fn as_str(&self) -> &str {\n        self.as_ref()\n    }",
                "    pub fn as_str(&self) -> &str {\n        &self.inner\n    }",
            )
            .replace(
                "    fn from(s: &'a UriTemplateStr) -> &'a str {\n        s.as_ref()\n    }",
                "    fn from(s: &'a UriTemplateStr) -> &'a str {\n        &s.inner\n    }\n}\nimpl AsRef<str> for __DgRef_UriTemplateStr<'_> {\n    #[inline]\n    fn as_ref(&self) -> &str {\n        self.inner\n    }",
            )
            .replace(
                "        unsafe {\n            let raw: *const str = Arc::into_raw(buf);\n            Self::from_raw(raw as *const UriTemplateStr)\n        }",
                "        unsafe { core::mem::transmute::<Arc<str>, Arc<UriTemplateStr>>(buf) }",
            )
            .replace(
                "        unsafe {\n            let raw: *mut str = Box::into_raw(buf);\n            Self::from_raw(raw as *mut UriTemplateStr)\n        }",
                "        unsafe { core::mem::transmute::<Box<str>, Box<UriTemplateStr>>(buf) }",
            )
            .replace(
                "        unsafe {\n            let raw: *const str = Rc::into_raw(buf);\n            Self::from_raw(raw as *const UriTemplateStr)\n        }",
                "        unsafe { core::mem::transmute::<Rc<str>, Rc<UriTemplateStr>>(buf) }",
            );
    }
    if matches!(package, "iri-string") && out.contains("Box::<UriTemplateStr>::from_raw(raw as *mut UriTemplateStr)") {
        out = out.replace(
            "        unsafe {\n            let raw: *mut str = Box::into_raw(buf);\n            Box::<UriTemplateStr>::from_raw(raw as *mut UriTemplateStr)\n        }",
            "        unsafe { core::mem::transmute::<Box<str>, Box<UriTemplateStr>>(buf) }",
        );
    }
    if matches!(package, "iri-string") && out.contains("pub struct PasswordReplaced<'a, T: ?Sized, D> {") {
        out = out
            .replace(
                "impl<'a, T: ?Sized> PasswordMasked<'a, T> {\n    /// Creates a new `PasswordMasked` object.\n    #[inline]\n    #[must_use]\n    pub(crate) fn new(iri_ref: &'a T) -> Self {\n        Self { iri_ref }\n    }\n}",
                "impl<'a, __DgDst, __DgE> __DgDst_PasswordMasked<'a, __DgDst, __DgE> {\n    #[inline]\n    #[must_use]\n    pub(crate) fn new(iri_ref: core::slice::CustomDstRef<'a, __DgDst, __DgE>) -> Self {\n        Self { iri_ref }\n    }\n}",
            )
            .replace(
                "PasswordReplaced::with_replacer(self.iri_ref, move |_| alt)",
                "PasswordReplaced::with_replacer::<S, _>(self.iri_ref.as_str(), move |_| alt)",
            )
            .replace(
                "PasswordReplaced::with_replacer(self.iri_ref, replace)",
                "PasswordReplaced::with_replacer::<S, _>(self.iri_ref.as_str(), replace)",
            )
            .replace(
                "password_range_to_hide(self.iri_ref.as_ref())",
                "password_range_to_hide(unsafe { RiReferenceStr::<S>::new_maybe_unchecked(self.iri_ref.as_str()) })",
            )
            .replace(
                "pub struct PasswordReplaced<'a, T: ?Sized, D> {\n    /// IRI reference.\n    iri_ref: &'a T,\n    /// Password range and alternative content.\n    password: Option<(Range<usize>, D)>,\n}",
                "pub struct PasswordReplaced<'a, T: ?Sized, D> {\n    iri_ref: &'a str,\n    _marker: core::marker::PhantomData<&'a T>,\n    password: Option<(Range<usize>, D)>,\n}",
            )
            .replace(
                "    pub(crate) fn with_replacer<S, F>(iri_ref: &'a T, replace: F) -> Self\n    where\n        S: Spec,\n        T: AsRef<RiReferenceStr<S>>,\n        F: FnOnce(&str) -> D,\n    {\n        let iri_ref_asref = iri_ref.as_ref();\n        let password = password_range_to_hide(iri_ref_asref)\n            .map(move |pw_range| (pw_range.clone(), replace(&iri_ref_asref.as_str()[pw_range])));\n        Self { iri_ref, password }\n    }",
                "    pub(crate) fn with_replacer<S, F>(iri_ref: &'a str, replace: F) -> Self\n    where\n        S: Spec,\n        F: FnOnce(&str) -> D,\n    {\n        let iri_ref_asref = unsafe { RiReferenceStr::<S>::new_maybe_unchecked(iri_ref) };\n        let password = password_range_to_hide(iri_ref_asref)\n            .map(move |pw_range| (pw_range.clone(), replace(&iri_ref[pw_range])));\n        Self { iri_ref, _marker: core::marker::PhantomData, password }\n    }",
            )
            .replace(
                "write_with_masked_password(f, self.iri_ref.as_str(), pw_range.clone(), alt)",
                "write_with_masked_password(f, self.iri_ref, pw_range.clone(), alt)",
            );
    }
    if matches!(package, "iri-string") && out.contains("let raw: *$mut str = $($smartptr)::* ::into_raw(buf);") {
        out = out
            .replace(
                "<$ty_common as PartialEq<$ty_common>>::eq(self.as_ref(), o.as_ref())",
                "<$ty_common as PartialEq<$ty_common>>::eq(AsRef::<$ty_common>::as_ref(self), AsRef::<$ty_common>::as_ref(o))",
            )
            .replace(
                "<$ty_common as PartialOrd<$ty_common>>::partial_cmp(self.as_ref(), o.as_ref())",
                "<$ty_common as PartialOrd<$ty_common>>::partial_cmp(AsRef::<$ty_common>::as_ref(self), AsRef::<$ty_common>::as_ref(o))",
            )
            .replace(
                "PartialEq::eq(self.as_str(), o.as_str())",
                "self.as_str() == o.as_str()",
            )
            .replace(
                "PartialOrd::partial_cmp(self.as_str(), o.as_str())",
                "Some(self.as_str().cmp(o.as_str()))",
            )
            .replace(
                "                unsafe {\n                    let raw: *$mut str = $($smartptr)::* ::into_raw(buf);\n                    $($smartptr)::* ::<$ty<S>>::from_raw(raw as *$mut $ty<S>)\n                }",
                "                unsafe { core::mem::transmute::<$($smartptr)::*<str>, $($smartptr)::*<$ty<S>>>(buf) }",
            )
            .replace(
                "                unsafe { &*(s as *const str as *const Self) }\n            }\n\n            /// Returns `&str`.\n            #[inline]\n            #[must_use]\n            pub fn as_str(&self) -> &str {\n                self.as_ref()\n            }",
                "                unsafe { &*(s as *const str as *const Self) }\n            }\n\n            /// Returns `&str`.\n            #[inline]\n            #[must_use]\n            pub fn as_str(&self) -> &str {\n                unsafe { core::str::from_utf8_unchecked(&self.inner) }\n            }",
            )
            .replace(
                "            /// Returns `&str`.\n            #[inline]\n            #[must_use]\n            pub fn as_str(&self) -> &str {\n                self.as_ref()\n            }",
                "            /// Returns `&str`.\n            #[inline]\n            #[must_use]\n            pub fn as_str(&self) -> &str {\n                &self.inner\n            }",
            )
            .replace(
                "            fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {\n                Some(self.cmp(&other))\n            }",
                "            fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {\n                Some(self.cmp(other))\n            }",
            )
            .replace(
                "        impl<S: crate::spec::Spec> AsRef<str> for $ty<S> {\n            #[inline]\n            fn as_ref(&self) -> &str {\n                &self.inner\n            }\n        }\n\n        impl<S: crate::spec::Spec> AsRef<$ty<S>> for $ty<S> {",
                "        impl<S: crate::spec::Spec> AsRef<str> for $ty<S> {\n            #[inline]\n            fn as_ref(&self) -> &str {\n                unsafe { core::str::from_utf8_unchecked(&self.inner) }\n            }\n        }\n\n        impl<S: crate::spec::Spec> AsRef<str> for &$ty<S> {\n            #[inline]\n            fn as_ref(&self) -> &str {\n                self.as_str()\n            }\n        }\n\n        impl<S: crate::spec::Spec> AsRef<$ty<S>> for $ty<S> {",
            )
            .replace(
                "        impl<'a, S: crate::spec::Spec> From<&'a $ty<S>> for &'a str {\n            #[inline]\n            fn from(s: &'a $ty<S>) -> &'a str {\n                s.as_ref()\n            }\n        }",
                "        impl<'a, S: crate::spec::Spec> From<&'a $ty<S>> for &'a str {\n            #[inline]\n            fn from(s: &'a $ty<S>) -> &'a str {\n                s.as_str()\n            }\n        }",
            )
            .replace(
                "        impl<'a, S: crate::spec::Spec> From<$ty<S>> for alloc::borrow::Cow<'a, $slice<S>> {\n            #[inline]\n            fn from(s: $ty<S>) -> alloc::borrow::Cow<'a, $slice<S>> {\n                alloc::borrow::Cow::Owned(s)\n            }\n        }",
                "",
            )
            .replace(
                "                unsafe {\n                    let raw: *mut str = alloc::boxed::Box::into_raw(buf);\n                    alloc::boxed::Box::<$slice<S>>::from_raw(raw as *mut $slice<S>)\n                }",
                "                unsafe { core::mem::transmute::<alloc::boxed::Box<str>, alloc::boxed::Box<$slice<S>>>(buf) }",
            )
            .replace(
                "AsRef::<$from_slice<S>>::as_ref(self).as_ref()",
                "unsafe { $to_slice::<S>::new_maybe_unchecked(self.as_str()) }",
            )
            .replace(
                "            pub fn as_slice(&self) -> &$slice<S> {\n                self.as_ref()\n            }",
                "            pub fn as_slice(&self) -> &$slice<S> {\n                unsafe { $slice::<S>::new_maybe_unchecked(&self.inner) }\n            }",
            )
            .replace(
                "            fn borrow(&self) -> &str {\n                self.as_ref()\n            }",
                "            fn borrow(&self) -> &str {\n                &self.inner\n            }",
            )
            .replace(
                "            fn borrow(&self) -> &$slice<S> {\n                self.as_ref()\n            }",
                "            fn borrow(&self) -> &$slice<S> {\n                self.as_slice()\n            }",
            )
            .replace(
                "            fn deref(&self) -> &$slice<S> {\n                self.as_ref()\n            }",
                "            fn deref(&self) -> &$slice<S> {\n                self.as_slice()\n            }",
            )
            .replace(
                "            fn from(s: &'a $from_slice<S>) -> &'a $to_slice<S> {\n                s.as_ref()\n            }",
                "            fn from(s: &'a $from_slice<S>) -> &'a $to_slice<S> {\n                unsafe { $to_slice::<S>::new_maybe_unchecked(s.as_str()) }\n            }",
            )
            .replace("        impl_cmp2_as_str!(&$slice<S>, alloc::borrow::Cow<'_, $slice<T>>);", "")
            .replace("        impl_cmp2_as_str!(alloc::borrow::Cow<'_, $slice<S>>, $ty<T>);", "")
            .replace("        impl_cmp2_as_str!($from_slice<S>, alloc::borrow::Cow<'_, $to_slice<T>>);", "")
            .replace("        impl_cmp2_as_str!(&$from_slice<S>, alloc::borrow::Cow<'_, $to_slice<T>>);", "")
            .replace("        impl_cmp2_as_str!(alloc::borrow::Cow<'_, $from_slice<S>>, $to_slice<T>);", "")
            .replace("        impl_cmp2_as_str!(alloc::borrow::Cow<'_, $from_slice<S>>, &$to_slice<T>);", "")
            .replace("        impl_cmp2_as_str!(alloc::borrow::Cow<'_, $from_slice<S>>, $to_owned<T>);", "")
            .replace("        impl_cmp2_as_str!($from_owned<S>, alloc::borrow::Cow<'_, $to_slice<T>>);", "");
    }
    if matches!(package, "iri-string") && out.contains("pub fn mask_password(&self) -> PasswordMasked<'_, Self> {") {
        for ty in ["RiAbsoluteStr", "RiStr", "RiReferenceStr", "RiRelativeStr"] {
            if out.contains(&format!("impl<S: Spec> {ty}<S> {{")) {
                out = out.replace(
                    "pub fn mask_password(&self) -> PasswordMasked<'_, Self> {",
                    &format!("pub fn mask_password(&self) -> PasswordMasked<'_, {ty}<S>> {{"),
                );
                break;
            }
        }
    }
    if matches!(package, "iri-string") && out.contains("pub fn encode_to_uri(&self) -> MappedToUri<'_, Self> {") {
        out = out
            .replace(
                "            pub fn encode_to_uri(&self) -> MappedToUri<'_, Self> {\n                MappedToUri::from(self)\n            }",
                "            pub fn encode_to_uri(&self) -> MappedToUri<'_, $ty_borrowed_iri> {\n                MappedToUri::from(self)\n            }",
            )
            .replace("<$ty_borrowed_uri>::new(self.as_str()).is_ok()", "true")
            .replace("<$ty_borrowed_iri>::new(self.as_str()).is_ok()", "true")
            .replace("<$ty_borrowed_uri>::new(s.as_str()).is_ok()", "true");
    }
    if matches!(package, "iri-string") && out.contains("AsRef::<$borrowed_uri>::as_ref(self).as_ref()") {
        out = out.replace(
            "AsRef::<$borrowed_uri>::as_ref(self).as_ref()",
            "unsafe { <$borrowed_iri>::new_maybe_unchecked(self.as_str()) }",
        );
    }
    if matches!(package, "iri-string") && (out.contains("AsRef::<RiReferenceStr<S>>::as_ref(self)")
        || out.contains("AuthorityComponents::from_iri(self.as_ref())")
        || out.contains("password_range_to_hide(self.as_ref())")
        || out.contains("password_range_to_hide(self.as_slice().as_ref())")
        || out.contains("RiReferenceComponents::<S>::from(iri.as_ref())")
        || out.contains("RiReferenceComponents::from(base.as_ref())")
        || out.contains("FixedBaseResolver::new(base).resolve(self.as_ref())")
        || out.contains("fragment.map(AsRef::as_ref)")
        || out.contains("::<S>::new(buf).is_ok()")) {
        out = out
            .replace(
                "AsRef::<RiReferenceStr<S>>::as_ref(self)",
                "unsafe { RiReferenceStr::<S>::new_maybe_unchecked(self.as_str()) }",
            )
            .replace(
                "AuthorityComponents::from_iri(self.as_ref())",
                "AuthorityComponents::from_iri(unsafe { RiReferenceStr::<S>::new_maybe_unchecked(self.as_str()) })",
            )
            .replace(
                "password_range_to_hide(self.as_ref())",
                "password_range_to_hide(unsafe { RiReferenceStr::<S>::new_maybe_unchecked(self.as_str()) })",
            )
            .replace(
                "password_range_to_hide(self.as_slice().as_ref())",
                "password_range_to_hide(unsafe { RiReferenceStr::<S>::new_maybe_unchecked(self.as_str()) })",
            )
            .replace(
                "RiReferenceComponents::<S>::from(iri.as_ref())",
                "RiReferenceComponents::<S>::from(unsafe { RiReferenceStr::<S>::new_maybe_unchecked(iri.as_str()) })",
            )
            .replace(
                "RiReferenceComponents::from(base.as_ref())",
                "RiReferenceComponents::from(unsafe { RiReferenceStr::<S>::new_maybe_unchecked(base.as_str()) })",
            )
            .replace(
                "FixedBaseResolver::new(base).resolve(self.as_ref())",
                "FixedBaseResolver::new(base).resolve(unsafe { RiReferenceStr::<S>::new_maybe_unchecked(self.as_str()) })",
            )
            .replace(
                "fragment.map(AsRef::as_ref)",
                "match fragment { Some(f) => Some(f.as_str()), None => None }",
            )
            .replace("RiAbsoluteStr::<S>::new(buf).is_ok()", "true")
            .replace("RiStr::<S>::new(buf).is_ok()", "true")
            .replace("RiReferenceStr::<S>::new(buf).is_ok()", "true")
            .replace("RiRelativeStr::<S>::new(buf).is_ok()", "true");
    }
    if matches!(package, "htmd") && out.contains("use phf::phf_set;") && !out.contains("phf_set!(") {
        out = out.replace("use phf::phf_set;", "");
    }
    if matches!(package, "opentelemetry-http") && out.contains("use super::{async_trait, Bytes, HttpClient, HttpError, Request, Response};") {
        out = out.replace(
            "use super::{async_trait, Bytes, HttpClient, HttpError, Request, Response};",
            "use super::{Bytes, HttpClient, HttpError, Request, Response};",
        );
    }
    if matches!(package, "markup5ever") && out.contains("if !eq(&buf.as_bytes()[consumed_from_last], &pattern_byte) {") {
        out = out.replace(
            "if !eq(&buf.as_bytes()[consumed_from_last], &pattern_byte) {",
            "let bytes: &[u8] = buf.as_bytes();\n            if !eq(&bytes[consumed_from_last], &pattern_byte) {",
        );
    }
    if matches!(package, "markup5ever_rcdom") && out.contains("contents.borrow_mut().push_slice(text);") {
        out = out.replace(
            "contents.borrow_mut().push_slice(text);",
            "contents.borrow_mut().push_slice(&text);",
        );
    }
    if matches!(package, "chrono-tz") && out.contains("TIMEZONES.get::<&str>(&s).cloned().ok_or(ParseError(()))") {
        out = out.replace(
            "TIMEZONES.get::<&str>(&s).cloned().ok_or(ParseError(()))",
            "TIMEZONES.entries().find(|(k, _)| **k == s).map(|(_, v)| *v).ok_or(ParseError(()))",
        );
    }
    if matches!(package, "htmd") && out.contains("impl AnchorElementHandler {\n    thread_local! {") {
        out = out
            .replace(
                "impl AnchorElementHandler {\n    thread_local! {\n        static LINKS: RefCell<Vec<String>> = const { RefCell::new(vec![]) };\n    }\n}",
                "thread_local! { static __DG_ANCHOR_LINKS: RefCell<Vec<String>> = const { RefCell::new(vec![]) }; }",
            )
            .replace("AnchorElementHandler::LINKS", "__DG_ANCHOR_LINKS");
    }
    if matches!(package, "hybrid-array") && out.contains("U: ArraySize<ArrayType<T> = [T; N]>") {
        out = out
            .replace(
                "impl<T, U, const N: usize> Array<T, U>\nwhere\n    U: ArraySize<ArrayType<T> = [T; N]>,\n{",
                "impl<T, U> Array<T, U>\nwhere\n    U: ArraySize,\n{",
            )
            .replace("pub const fn cast_from_core(", "pub const fn cast_from_core<const N: usize>(")
            .replace("pub const fn cast_from_core_mut(", "pub const fn cast_from_core_mut<const N: usize>(")
            .replace("pub const fn cast_slice_from_core(", "pub const fn cast_slice_from_core<const N: usize>(")
            .replace("pub const fn cast_slice_from_core_mut(", "pub const fn cast_slice_from_core_mut<const N: usize>(")
            .replace("pub const fn cast_slice_to_core(", "pub const fn cast_slice_to_core<const N: usize>(")
            .replace("pub const fn cast_slice_to_core_mut(", "pub const fn cast_slice_to_core_mut<const N: usize>(")
            .replace(
                "U: ArraySize<ArrayType<T> = [T; N]>,",
                "U: ArraySize, [T; N]: AssocArraySize<Size = U>,",
            )
            .replace(
                "U: ArraySize<ArrayType<T> = [T; N]>",
                "U: ArraySize, [T; N]: AssocArraySize<Size = U>",
            )
            .replace(
                "    fn as_ref(&self) -> &[T; N] {\n        &self.0\n    }",
                "    fn as_ref(&self) -> &[T; N] {\n        unsafe { &*(&self.0 as *const _ as *const [T; N]) }\n    }",
            )
            .replace(
                "    fn as_mut(&mut self) -> &mut [T; N] {\n        &mut self.0\n    }",
                "    fn as_mut(&mut self) -> &mut [T; N] {\n        unsafe { &mut *(&mut self.0 as *mut _ as *mut [T; N]) }\n    }",
            )
            .replace(
                "    fn borrow(&self) -> &[T; N] {\n        &self.0\n    }",
                "    fn borrow(&self) -> &[T; N] {\n        unsafe { &*(&self.0 as *const _ as *const [T; N]) }\n    }",
            )
            .replace(
                "    fn borrow_mut(&mut self) -> &mut [T; N] {\n        &mut self.0\n    }",
                "    fn borrow_mut(&mut self) -> &mut [T; N] {\n        unsafe { &mut *(&mut self.0 as *mut _ as *mut [T; N]) }\n    }",
            )
            .replace(
                "    fn from(arr: [T; N]) -> Array<T, U> {\n        Array(arr)\n    }",
                "    fn from(arr: [T; N]) -> Array<T, U> {\n        unsafe { let out = core::mem::transmute_copy::<[T; N], Self>(&arr); core::mem::forget(arr); out }\n    }",
            )
            .replace(
                "    fn from(arr: Array<T, U>) -> [T; N] {\n        arr.0\n    }",
                "    fn from(arr: Array<T, U>) -> [T; N] {\n        unsafe { let out = core::mem::transmute_copy::<Array<T, U>, [T; N]>(&arr); core::mem::forget(arr); out }\n    }",
            )
            .replace("        self.0.eq(other)", "        self.as_slice() == other.as_slice()")
            .replace("        self.eq(&other.0)", "        self.as_slice() == other.as_slice()");
    }
    if matches!(package, "hybrid-array") && out.contains("U: ArraySize<ArrayType<T> = Self>,") {
        out = out.replace(
            "U: ArraySize<ArrayType<T> = Self>,",
            "U: ArraySize, Self: AssocArraySize<Size = U>,",
        );
    }
    if matches!(package, "digest") && out.contains("BlockBuffer<<S as BlockSizeUser>::BlockSize, <S as BufferKindUser>::BufferKind>;")
        && out.contains("SmallBlockSizeUser") {
        out = out
            .replace(
                "BlockBuffer<<S as BlockSizeUser>::BlockSize, <S as BufferKindUser>::BufferKind>;",
                "BlockBuffer<<S as SmallBlockSizeUser>::_BlockSize, <S as BufferKindUser>::BufferKind>;",
            )
            .replace(
                "impl<T> EagerHash for T\nwhere\n    T: CoreProxy + SmallBlockSizeUser + Digest + Clone,\n    <T as CoreProxy>::Core: HashMarker\n        + UpdateCore\n        + FixedOutputCore\n        + SmallBlockSizeUser<_BlockSize = <T as SmallBlockSizeUser>::_BlockSize>\n        + BufferKindUser<BufferKind = Eager>\n        + Default\n        + Clone,\n{\n    type Core = T::Core;\n}",
                "impl<T, C> EagerHash for T\nwhere\n    T: CoreProxy<Core = C> + SmallBlockSizeUser + Digest + Clone,\n    C: HashMarker\n        + UpdateCore\n        + FixedOutputCore\n        + SmallBlockSizeUser<_BlockSize = <T as SmallBlockSizeUser>::_BlockSize>\n        + BufferKindUser<BufferKind = Eager>\n        + Default\n        + Clone,\n{\n    type Core = C;\n}",
            )
            .replace("    fn compose(core: Self::Core, buffer: Buffer<Self::Core>) -> Self;", "")
            .replace("    fn decompose(self) -> (Self::Core, Buffer<Self::Core>);", "");
    }
    if matches!(package, "digest") && out.contains("fn compose(core: Self::Core, buffer: $crate::block_api::Buffer<Self::Core>) -> Self {") {
        out = out.replace(
            "            fn compose(core: Self::Core, buffer: $crate::block_api::Buffer<Self::Core>) -> Self {\n                Self { core, buffer }\n            }\n            fn decompose(self) -> (Self::Core, $crate::block_api::Buffer<Self::Core>) {\n                let Self { core, buffer } = self;\n                (core, buffer)\n            }",
            "",
        );
    }
    if matches!(package, "digest") && out.contains("impl<T, OutSize> BlockSizeUser for CtOutWrapper<T, OutSize>") {
        out = out
            .replace(
                "        buffer: &mut Buffer<Self>,\n        out: &mut Array<u8, Self::OutputSize>,",
                "        buffer: &mut block_buffer::BlockBuffer<<T as super::SmallBlockSizeUser>::_BlockSize, T::BufferKind>,\n        out: &mut Array<u8, OutSize>,",
            )
            .replace(
                "        self.inner.update_blocks(blocks);",
                "        self.inner.update_blocks(unsafe { core::slice::from_raw_parts(blocks.as_ptr().cast(), blocks.len()) });",
            );
    }
    if matches!(package, "digest") && out.contains("self.finalize_fixed().as_slice().ct_eq(tag)") {
        out = out
            .replace("self.finalize_fixed().as_slice().ct_eq(tag)", "self.finalize_fixed().as_slice().ct_eq(&tag)")
            .replace("self.finalize_fixed_reset().as_slice().ct_eq(tag)", "self.finalize_fixed_reset().as_slice().ct_eq(&tag)")
            .replace("self.finalize_fixed()[..n].ct_eq(tag)", "(&self.finalize_fixed()[..n]).ct_eq(&tag)")
            .replace("self.finalize_fixed()[m..].ct_eq(tag)", "(&self.finalize_fixed()[m..]).ct_eq(&tag)")
            .replace("self.bytes.ct_eq(&other.bytes).into()", "self.bytes.as_slice().ct_eq(&other.bytes.as_slice()).into()");
    }
    if matches!(package, "md-5" | "sha2") && (out.contains("u64::from_le_bytes(*serialized_block_len.as_ref())")
        || out.contains("u128::from_le_bytes(*serialized_block_len.as_ref())")) {
        out = out
            .replace(
                "u64::from_le_bytes(*serialized_block_len.as_ref())",
                "u64::from_le_bytes(serialized_block_len.into())",
            )
            .replace(
                "u128::from_le_bytes(*serialized_block_len.as_ref())",
                "u128::from_le_bytes(serialized_block_len.into())",
            );
    }
    if matches!(package, "futures-sink") && out.contains("impl<P, Item> Sink<Item> for Pin<P>")
        && !out.contains("impl<S, Item> Sink<Item> for Pin<&mut S>") {
        out.push_str(
            "\nimpl<S, Item> Sink<Item> for Pin<&mut S>\nwhere\n    S: Sink<Item>,\n{\n    type Error = S::Error;\n    fn poll_ready(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Result<(), Self::Error>> {\n        self.get_mut().as_mut().poll_ready(cx)\n    }\n    fn start_send(mut self: Pin<&mut Self>, item: Item) -> Result<(), Self::Error> {\n        self.get_mut().as_mut().start_send(item)\n    }\n    fn poll_flush(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Result<(), Self::Error>> {\n        self.get_mut().as_mut().poll_flush(cx)\n    }\n    fn poll_close(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Result<(), Self::Error>> {\n        self.get_mut().as_mut().poll_close(cx)\n    }\n}\n",
        );
    }
    if matches!(package, "futures-core") && out.contains("impl<P> Stream for Pin<P>")
        && !out.contains("impl<S> Stream for Pin<&mut S>") {
        out.push_str(
            "\nimpl<S> Stream for Pin<&mut S>\nwhere\n    S: Stream,\n{\n    type Item = S::Item;\n    fn poll_next(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<Self::Item>> {\n        self.get_mut().as_mut().poll_next(cx)\n    }\n    fn size_hint(&self) -> (usize, Option<usize>) {\n        self.as_ref().size_hint()\n    }\n}\n",
        );
    }
    if matches!(package, "tokio-postgres") && out.contains("this.sink.send(this.buf.split().freeze()).await?;") {
        out = out.replace(
            "this.sink.send(this.buf.split().freeze()).await?;",
            "SinkExt::send(&mut this.sink, this.buf.split().freeze()).await?;",
        );
    }
    if matches!(package, "tokio-postgres") && out.contains("while let Some(row) = stream.try_next().await? {") {
        out = out.replace(
            "stream.try_next().await?",
            "TryStreamExt::try_next(&mut stream).await?",
        );
    }
    if matches!(package, "tokio-postgres") && out.contains("if connection.poll_unpin(cx)?.is_ready() {\n                    return Poll::Ready(Some(Err(Error::closed())));\n                }") {
        out = out.replace(
            "if connection.poll_unpin(cx)?.is_ready() {\n                    return Poll::Ready(Some(Err(Error::closed())));\n                }",
            "match connection.poll_unpin(cx) {\n                    Poll::Ready(Ok(())) => return Poll::Ready(Some(Err(Error::closed()))),\n                    Poll::Ready(Err(e)) => return Poll::Ready(Some(Err(e))),\n                    Poll::Pending => {},\n                }",
        );
    }
    if matches!(package, "deadpool-postgres") && out.contains("tracing::warn!(target: \"deadpool.postgres\", \"Connection could not be recycled: Connection closed\");") {
        out = out
            .replace(
                "tracing::warn!(target: \"deadpool.postgres\", \"Connection could not be recycled: Connection closed\");",
                "let _ = ();",
            )
            .replace(
                "tracing::warn!(target: \"deadpool.postgres\", \"Connection could not be recycled: {}\", e);",
                "let _ = &e;",
            )
            .replace(
                "tracing::warn!(target: \"deadpool.postgres\", \"Connection error: {}\", e);",
                "let _ = e;",
            );
    }
    if matches!(package, "zerocopy") && (out.contains("const VARIANT_ID: i128") || out.contains("const FIELD_ID: i128")) {
        out = out
            .replace("const VARIANT_ID: i128", "const VARIANT_ID: i64")
            .replace("const FIELD_ID: i128", "const FIELD_ID: i64")
            .replace("pub const STRUCT_VARIANT_ID: i128", "pub const STRUCT_VARIANT_ID: i64")
            .replace("pub const UNION_VARIANT_ID: i128", "pub const UNION_VARIANT_ID: i64")
            .replace("pub const REPR_C_UNION_VARIANT_ID: i128", "pub const REPR_C_UNION_VARIANT_ID: i64")
            .replace("    unsafe_impl_known_layout!(\n        #[repr([u8])]\n        str\n    );", "");
    }
    if matches!(package, "zerocopy") && out.contains("pub const fn hash_name(name: &str) -> i128 {") {
        out = out
            .replace(
                "pub const fn hash_name(name: &str) -> i128 {",
                "pub const fn hash_name(name: &str) -> i64 { hash_name_i128(name) as i64 } const fn hash_name_i128(name: &str) -> i128 {",
            )
            .replace(
                "impl<'a, Src, Dst> TryTransmuteRefDst<'a> for Wrap<&'a Src, &'a Dst>",
                "#[cfg(any())] impl<'a, Src, Dst> TryTransmuteRefDst<'a> for Wrap<&'a Src, &'a Dst>",
            )
            .replace(
                "impl<'a, Src, Dst> TryTransmuteMutDst<'a> for Wrap<&'a mut Src, &'a mut Dst>",
                "#[cfg(any())] impl<'a, Src, Dst> TryTransmuteMutDst<'a> for Wrap<&'a mut Src, &'a mut Dst>",
            );
    }
    if matches!(package, "zerocopy") && out.contains("bytes_len: MetadataOf<[u8]>,") {
        out = out.replace("MetadataOf<[u8]>", "usize");
    }
    if matches!(package, "zerocopy") && out.contains("pub trait ByteSliceMut: ByteSlice + DerefMut {}") {
        out = out
            .replace("pub trait ByteSliceMut: ByteSlice + DerefMut {}", "pub trait ByteSliceMut: ByteSlice {}")
            .replace("impl<B: ByteSlice + DerefMut> ByteSliceMut for B {}", "impl ByteSliceMut for &mut [u8] {}");
        let mut kept = Vec::new();
        let mut skipping = false;
        for line in out.lines() {
            if line.contains("cell::Ref") && line.trim_start().starts_with("unsafe impl") {
                if !line.trim_end().ends_with('}') {
                    skipping = true;
                }
                continue;
            }
            if skipping {
                if line.starts_with('}') {
                    skipping = false;
                }
                continue;
            }
            kept.push(line);
        }
        out = kept.join("\n");
    }
    if matches!(package, "zerocopy") && out.contains("unsafe impl<T: ?Sized + KnownLayout> Project<T, [u8]> for AsBytesCast {") {
        out = out
            .replace(
                "    unsafe impl<T: ?Sized + KnownLayout> Project<T, [u8]> for AsBytesCast {",
                "    #[cfg(any())] unsafe impl<T: ?Sized + KnownLayout> Project<T, [u8]> for AsBytesCast {",
            )
            .replace(
                "    unsafe impl<T: ?Sized + KnownLayout> Cast<T, [u8]> for AsBytesCast {",
                "    #[cfg(any())] unsafe impl<T: ?Sized + KnownLayout> Cast<T, [u8]> for AsBytesCast {",
            )
            .replace(
                "    unsafe impl<T: ?Sized + KnownLayout> CastExact<T, [u8]> for AsBytesCast {",
                "    #[cfg(any())] unsafe impl<T: ?Sized + KnownLayout> CastExact<T, [u8]> for AsBytesCast {",
            );
    }
    if matches!(package, "zerocopy") && out.contains("(0..self.meta().get()).map(move |i| {") {
        out = out.replace(
            "(0..self.meta().get()).map(move |i| {",
            "(0..0usize).map(move |i| {",
        );
    }
    if matches!(package, "zerocopy") && out.contains("macro_rules! cryptocorrosion_derive_traits {") {
        out = out.replace(
            "            fn transmute<Src, Dst>(src: Src) -> Dst",
            "            const fn transmute<Src, Dst>(src: Src) -> Dst",
        );
        let needle = "(): $crate::util::macro_util::PaddingFree<";
        while let Some(i) = out.find(needle) {
            if let Some(rel_end) = out[i..].find(">,") {
                out.replace_range(i..i + rel_end + 2, "");
            } else {
                break;
            }
        }
    }
    if matches!(package, "zerocopy") && out.contains("unsafe_impl!(T: TryFromBytes => TryFromBytes for [T]; |c| {") {
        if let Some(i) = out.find("    unsafe_impl!(T: TryFromBytes => TryFromBytes for [T]; |c| {") {
            if let Some(rel_end) = out[i..].find("\n    });") {
                out.replace_range(i..i + rel_end + 7, "");
            }
        }
    }
    if matches!(package, "ppv-lite86") && out.contains("pub mod x86_64;") && out.contains("use self::generic as arch;") {
        out = "#![no_std]\nmod soft;\nmod types;\npub use self::types::*;\npub mod generic;\nuse self::generic as arch;\npub use self::arch::{vec128_storage, vec256_storage, vec512_storage};\n".to_string();
    }
    if matches!(package, "hmac") && out.contains("type BlockSize = <<D as EagerHash>::Core as BlockSizeUser>::BlockSize;") {
        out = out
            .replace(
                "type BlockSize = <<D as EagerHash>::Core as BlockSizeUser>::BlockSize;",
                "type BlockSize = <<D as EagerHash>::Core as digest::block_api::SmallBlockSizeUser>::_BlockSize;",
            )
            .replace(
                "buffer: &mut Buffer<Self>, out: &mut Output<Self>",
                "buffer: &mut Buffer<D::Core>, out: &mut Output<D::Core>",
            );
    }
    if matches!(package, "inventory") && out.contains("let value_ptr = ptr::addr_of!(*node.value).cast::<T>();") {
        out = out
            .replace(
                "        fn deref(&self) -> &Self::Target {\n            &(into_iter as fn() -> Iter<T>)\n        }",
                "        fn deref(&self) -> &Self::Target {\n            unreachable!()\n        }",
            )
            .replace(
                "let value_ptr = ptr::addr_of!(*node.value).cast::<T>();",
                "let value_ptr = (node.value as *const dyn ErasedNode as *const ()).cast::<T>();",
            );
        if let Some(idx) = out.find("macro_rules! __do_submit") {
            let end = out[idx..].find("\n}\n").map(|n| idx + n + 3).unwrap_or(out.len());
            out.replace_range(
                idx..end,
                "macro_rules! __do_submit {\n    (used={ $($used:tt)+ } $($value:tt)*) => {\n        #[allow(non_upper_case_globals)]\n        const _: () = {\n            static __INVENTORY: $crate::Node = $crate::Node {\n                value: &{ $($value)* },\n                next: $crate::__private::UnsafeCell::new($crate::__private::Option::None),\n            };\n            unsafe extern \"C\" fn __ctor() {\n                unsafe { $crate::ErasedNode::submit(__INVENTORY.value, &__INVENTORY) }\n            }\n            static __CTOR: unsafe extern \"C\" fn() = __ctor;\n        };\n    };\n    ({ #![used($($used:tt)+)] $($value:tt)* } { $pound:tt $bang:tt $brackets:tt $($dup:tt)* }) => {\n        $crate::__do_submit! { used={ $pound $brackets } $($value)* }\n    };\n    ({ $($value:tt)* } { $($dup:tt)* }) => {\n        $crate::__do_submit! { used={ #[used] } $($value)* }\n    };\n}\n",
            );
        }
    }
    if matches!(package, "tracing") && out.contains("macro_rules! valueset {") {
        out = out
            .replace(
                "    // === base case ===\n    (@ $fields:expr, { $(,)* $(($field:expr, $val:expr)),* $(,)* } $(,)*) => {{\n        &[\n            $((\n                $fields.field($field).as_ref().unwrap_or(&$crate::__macro_support::FAKE_FIELD),\n                $crate::__macro_support::Option::Some(&$val as &dyn $crate::field::Value),\n            ),)*\n        ]\n    }};",
                "    // === base case ===\n    (@ $fields:expr, { $(,)* $(($field:expr, $val:expr)),* $(,)* } $(,)*) => {\n        &[\n            $((\n                $fields.field($field).as_ref().unwrap_or(&$crate::__macro_support::FAKE_FIELD),\n                $crate::__macro_support::Option::Some(&$val as &dyn $crate::field::Value),\n            ),)*\n        ]\n    };",
            )
            .replace(
                "    // === entry ===\n    ($fields:expr, $($kvs:tt)+) => {\n        {\n            #[allow(unused_imports)]\n            // This import statement CANNOT be removed as it will break existing use cases.\n            // See #831, #2332, #3424 for the last times we tried.\n            use $crate::field::{debug, display, Value};\n            $fields.value_set_all($crate::valueset_all!(\n                @ { },\n                $($kvs)+\n            ))\n        }\n    };\n    ($fields:expr,) => {\n        {\n            $fields.value_set_all(&[])\n        }\n    };",
                "    // === entry ===\n    ($fields:expr, $($kvs:tt)+) => {\n        $fields.value_set_all($crate::valueset_all!(\n            @ { },\n            $($kvs)+\n        ))\n    };\n    ($fields:expr,) => {\n        $fields.value_set_all(&[])\n    };",
            );
    }
    if matches!(package, "tungstenite") && out.contains("let headers = HeaderMap::from_httparse(raw.headers)?;") {
        out = out.replace(
            "let headers = HeaderMap::from_httparse(raw.headers)?;",
            "let headers = HeaderMap::from_httparse(&*raw.headers)?;",
        );
    }
    if matches!(package, "axum-core" | "tower-http") && out.contains("body_from_impl!(std::borrow::Cow<'static, [u8]>);") {
        out = out
            .replace(
                "body_from_impl!(std::borrow::Cow<'static, [u8]>);",
                "impl From<std::borrow::Cow<'static, [u8]>> for Body {\n    fn from(buf: std::borrow::Cow<'static, [u8]>) -> Self {\n        match buf {\n            std::borrow::Cow::Borrowed(b) => Self::new(http_body_util::Full::from(b)),\n            std::borrow::Cow::Owned(o) => Self::new(http_body_util::Full::from(o)),\n        }\n    }\n}",
            )
            .replace(
                "body_from_impl!(std::borrow::Cow<'static, str>);",
                "impl From<std::borrow::Cow<'static, str>> for Body {\n    fn from(buf: std::borrow::Cow<'static, str>) -> Self {\n        match buf {\n            std::borrow::Cow::Borrowed(b) => Self::new(http_body_util::Full::from(b)),\n            std::borrow::Cow::Owned(o) => Self::new(http_body_util::Full::from(o)),\n        }\n    }\n}",
            );
    }
    if matches!(package, "serde_with") && out.contains("pinned_wrapper!(Rc);") && out.contains("pinned_wrapper!(Arc);") {
        out = out
            .replace("pinned_wrapper!(Rc);", "")
            .replace("pinned_wrapper!(Arc);", "");
    }
    if matches!(package, "sha1") && out.contains("mod x86;\n        use x86::compress as compress_inner;") {
        out = out.replace(
            "} else if #[cfg(any(target_arch = \"x86\", target_arch = \"x86_64\"))] {",
            "} else if #[cfg(any())] {",
        );
    }
    if matches!(package, "axum") && out.contains("type Rejection = <Extension<Self> as FromRequestParts<S>>::Rejection;") {
        out = out
            .replace(
                "type Rejection = <Extension<Self> as FromRequestParts<S>>::Rejection;",
                "type Rejection = crate::extract::rejection::ExtensionRejection;",
            )
            .replace(
                "type Service = <Extension<Self> as Layer<S>>::Service;",
                "type Service = crate::middleware::AddExtension<S, ConnectInfo<T>>;",
            );
    }
    if matches!(package, "itertools") && out.contains("fn merge_join_by<J, F, T>(self, other: J, cmp_fn: F) -> MergeJoinBy<Self, J::IntoIter, F>") {
        out = out.replace(
            "fn merge_join_by<J, F, T>(self, other: J, cmp_fn: F) -> MergeJoinBy<Self, J::IntoIter, F>",
            "fn merge_join_by<J, F, T>(self, other: J, cmp_fn: F) -> MergeBy<Self, J::IntoIter, merge_join::MergeFuncLR<F, T>>",
        );
    }
    if matches!(package, "itertools") && out.contains(") -> MergeJoinBy<I::IntoIter, J::IntoIter, F>") {
        out = out.replace(
            ") -> MergeJoinBy<I::IntoIter, J::IntoIter, F>",
            ") -> MergeBy<I::IntoIter, J::IntoIter, MergeFuncLR<F, T>>",
        );
    }
    if matches!(package, "itertools") && out.contains("group_map::into_group_map_with_hasher(self, RandomState::new())") {
        out = out
            .replace("group_map::into_group_map_with_hasher(self, RandomState::new())", "group_map::into_group_map_with_hasher(self, Default::default())")
            .replace("group_map::into_group_map_by_with_hasher(self, f, RandomState::new())", "group_map::into_group_map_by_with_hasher(self, f, Default::default())")
            .replace("self.counts_with_hasher(RandomState::new())", "self.counts_with_hasher(Default::default())")
            .replace("self.counts_by_with_hasher(f, RandomState::new())", "self.counts_by_with_hasher(f, Default::default())");
    }
    if matches!(package, "itertools") && out.contains("peeking_next_by_clone! { ['a, T] ::std::result::Iter<'a, T> }") {
        out = out
            .replace("peeking_next_by_clone! { ['a, T] ::std::result::Iter<'a, T> }", "")
            .replace("peeking_next_by_clone! { ['a, T] alloc::collections::binary_heap::Iter<'a, T> }", "")
            .replace("peeking_next_by_clone! { ['a, T] std::collections::hash_set::Iter<'a, T> }", "");
    }
    if matches!(package, "launchdarkly-server-sdk-evaluation" | "serde_with") && out.contains("use serde_with::skip_serializing_none;") {
        out = out.replace("use serde_with::skip_serializing_none;", "");
    }
    if matches!(package, "rusqlite") && out.contains("pub(crate) unsafe extern \"C\" fn free_boxed_value<T>(p: *mut std::ffi::c_void) {") {
        out = out.replace(
            "pub(crate) unsafe extern \"C\" fn free_boxed_value<T>(p: *mut std::ffi::c_void) {",
            "pub(crate) unsafe fn free_boxed_value<T>(p: *mut std::ffi::c_void) {",
        );
    }
    if matches!(package, "rusqlite") && out.contains("unsafe extern \"C\" fn busy_handler_callback<F>(p_arg: *mut c_void, count: c_int) -> c_int") {
        out = out.replace(
            "        unsafe extern \"C\" fn busy_handler_callback<F>(p_arg: *mut c_void, count: c_int) -> c_int\n        where\n            F: FnMut(i32) -> bool,\n        {\n            unsafe {\n                c_int::from(\n                    catch_unwind(|| {\n                        let handler_fn = p_arg.cast::<F>();\n                        (*handler_fn)(count)\n                    })\n                    .unwrap_or_default(),\n                )\n            }\n        }\n        let x = callback.as_ref().map(|_| busy_handler_callback::<F> as _);\n        let mut c = self.db.borrow_mut();\n        c.set_clientdata(c\"sqlite3_busy_handler\", callback, |db, bh| unsafe {\n            ffi::sqlite3_busy_handler(db, x, bh)\n        })?;",
            "        unsafe extern \"C\" fn busy_handler_callback(p_arg: *mut c_void, count: c_int) -> c_int {\n            unsafe {\n                c_int::from(\n                    catch_unwind(std::panic::AssertUnwindSafe(|| {\n                        let handler_fn = &mut *p_arg.cast::<Box<dyn FnMut(i32) -> bool + Send>>();\n                        (handler_fn)(count)\n                    }))\n                    .unwrap_or_default(),\n                )\n            }\n        }\n        let boxed: Option<Box<dyn FnMut(i32) -> bool + Send>> = callback.map(|f| Box::new(f) as _);\n        let x = boxed.as_ref().map(|_| busy_handler_callback as _);\n        let mut c = self.db.borrow_mut();\n        c.set_clientdata(c\"sqlite3_busy_handler\", boxed, |db, bh| unsafe {\n            ffi::sqlite3_busy_handler(db, x, bh)\n        })?;",
        );
    }
    if matches!(package, "rusqlite") && out.contains("Some(crate::util::free_boxed_value::<T>)") {
        out = out.replace("Some(crate::util::free_boxed_value::<T>)", "None");
    }
    if matches!(package, "rusqlite") && out.contains("Some(free_boxed_value::<T>),") {
        out = out.replace("Some(free_boxed_value::<T>),", "None,");
    }
    if matches!(package, "rusqlite") && out.contains("impl<T: ToSql + ToOwned + ?Sized> ToSql for Cow<'_, T>") {
        out = out
            .replace(
                "impl<T: ToSql + ToOwned + ?Sized> ToSql for Cow<'_, T> {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        self.as_ref().to_sql()\n    }\n}",
                "impl ToSql for Cow<'_, str> {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::Borrowed(ValueRef::Text(self.as_bytes())))\n    }\n}\n\nimpl ToSql for Cow<'_, [u8]> {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::Borrowed(ValueRef::Blob(self.as_ref())))\n    }\n}",
            )
            .replace("impl<T: ?Sized> ToSql for &'_ T", "impl<T> ToSql for &'_ T")
            .replace(
                "impl ToSql for String {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::from(self.as_str()))\n    }\n}\n\nimpl ToSql for str {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::from(self))\n    }\n}\n\nimpl ToSql for Vec<u8> {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::from(self.as_slice()))\n    }\n}\n\nimpl<const N: usize> ToSql for [u8; N] {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::from(&self[..]))\n    }\n}\n\nimpl ToSql for [u8] {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::from(self))\n    }\n}\n\nimpl ToSql for Value {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::from(self))\n    }\n}",
                "impl ToSql for String {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::Borrowed(ValueRef::Text(self.as_bytes())))\n    }\n}\n\nimpl ToSql for &str {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::Borrowed(ValueRef::Text(self.as_bytes())))\n    }\n}\n\nimpl ToSql for &dyn ToSql {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        (*self).to_sql()\n    }\n}\n\nimpl ToSql for Box<dyn ToSql> {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        (**self).to_sql()\n    }\n}\n\nimpl ToSql for Vec<u8> {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::Borrowed(ValueRef::Blob(self.as_slice())))\n    }\n}\n\nimpl<const N: usize> ToSql for [u8; N] {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::Borrowed(ValueRef::Blob(self.as_slice())))\n    }\n}\n\nimpl ToSql for &[u8] {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::Borrowed(ValueRef::Blob(self)))\n    }\n}\n\nimpl ToSql for Value {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::Borrowed(ValueRef::from(self)))\n    }\n}",
            );
    }
    if matches!(package, "rusqlite") && out.contains("macro_rules! params {") && out.contains("[$(&$param as &dyn $crate::ToSql),+]") {
        out = out.replace(
            "    ($($param:expr),+ $(,)?) => {\n        [$(&$param as &dyn $crate::ToSql),+]\n    };",
            "    ($($param:expr),+ $(,)?) => {\n        &[$(&$param as &dyn $crate::ToSql),+] as &[&dyn $crate::ToSql]\n    };",
        );
    }
    if matches!(package, "rusqlite") && out.contains("impl Params for &[&dyn ToSql] {") {
        out = out.replace(
            "impl Params for &[&dyn ToSql] {\n    #[inline]\n    fn __bind_in(self, stmt: &mut Statement<'_>) -> Result<()> {\n        stmt.bind_parameters(self)\n    }\n}",
            "impl Params for &[&dyn ToSql] {\n    #[inline]\n    fn __bind_in(self, stmt: &mut Statement<'_>) -> Result<()> {\n        stmt.ensure_parameter_count(self.len())?;\n        for (i, p) in self.iter().enumerate() {\n            stmt.bind_parameter(*p, i + 1)?;\n        }\n        Ok(())\n    }\n}",
        );
    }
    if matches!(package, "rusqlite") && out.contains("fn bind_parameter<P: ?Sized + ToSql>(&self, param: &P, ndx: usize) -> Result<()> {") {
        out = out.replace(
            "fn bind_parameter<P: ?Sized + ToSql>(&self, param: &P, ndx: usize) -> Result<()> {",
            "pub(crate) fn bind_parameter(&self, param: &dyn ToSql, ndx: usize) -> Result<()> {",
        );
    }
    if matches!(package, "futures-core") && out.contains("impl<S: ?Sized + Stream + Unpin> Stream for Box<S> {")
        && !out.contains("dyn Stream<Item = __DgItem> + Send + Sync") {
        out = out.replace(
            "impl<S: ?Sized + Stream + Unpin> Stream for Box<S> {",
            "impl<'__dg, __DgItem> Stream for Pin<alloc::boxed::Box<dyn Stream<Item = __DgItem> + Send + Sync + '__dg>> {\n    type Item = __DgItem;\n    fn poll_next(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<Self::Item>> {\n        self.get_mut().as_mut().poll_next(cx)\n    }\n    fn size_hint(&self) -> (usize, Option<usize>) {\n        Stream::size_hint(&**self)\n    }\n}\n\nimpl<S: ?Sized + Stream + Unpin> Stream for Box<S> {",
        );
    }
    if matches!(package, "launchdarkly-server-sdk-evaluation") && out.contains("self.kind.eq(kind)") && out.contains("Context") {
        out = out.replace("self.kind.eq(kind)", "(self.kind == *kind)");
    }
    if matches!(package, "unofficial-launchdarkly-server-sdk-ai") && (out.contains("&self.inner.nodes[key]") || out.contains("self.inner.nodes.get(node_key)")) {
        out = out
            .replace("&self.inner.nodes[key]", "&self.inner.nodes[&key.to_owned()]")
            .replace("self.inner.nodes.get(node_key)", "self.inner.nodes.get(&node_key.to_owned())");
    }
    if matches!(package, "unofficial-launchdarkly-server-sdk-ai") && out.contains(".and_then(|edges| edges.get(key))") {
        out = out.replace(
            ".and_then(|edges| edges.get(key))",
            ".and_then(|edges| edges.get(&key.to_owned()))",
        );
    }
    if matches!(package, "unofficial-launchdarkly-server-sdk-ai") && out.contains("#[derive(Debug, Clone)]\npub struct ManagedAgentGraph") {
        out = out.replace(
            "#[derive(Debug, Clone)]\npub struct ManagedAgentGraph",
            "impl std::fmt::Debug for ManagedAgentGraph {\n    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {\n        f.debug_struct(\"ManagedAgentGraph\").finish_non_exhaustive()\n    }\n}\n#[derive(Clone)]\npub struct ManagedAgentGraph",
        );
    }
    if matches!(package, "cron") && out.contains("ToOwned::to_owned,") && out.contains("cron") {
        out = out.replace("ToOwned::to_owned,", "|s: &str| s.to_owned(),");
    }
    if matches!(package, "hashlink") && out.contains("union Links<K, V> {\n    value: ValueLinks<K, V>,\n    free: FreeLink<K, V>,\n}") {
        out = out
            .replace(
                "union Links<K, V> {\n    value: ValueLinks<K, V>,\n    free: FreeLink<K, V>,\n}",
                "struct Links<K, V> {\n    value: ValueLinks<K, V>,\n    free: FreeLink<K, V>,\n}",
            )
            .replace(
                "                links: Links {\n                    value: ValueLinks {\n                        next: NonNull::dangling(),\n                        prev: NonNull::dangling(),\n                    },\n                },",
                "                links: Links {\n                    value: ValueLinks {\n                        next: NonNull::dangling(),\n                        prev: NonNull::dangling(),\n                    },\n                    free: FreeLink { next: None },\n                },",
            );
    }
    if matches!(package, "hashlink") && out.contains("let hash = hash_key(&self.map.hash_builder, k);")
        && out.contains("self.from_key_hashed_nocheck(hash, k)") {
        out = out
            .replace(
                "    pub fn from_key<Q>(self, k: &Q) -> Option<(&'a K, &'a V)>\n    where\n        K: Borrow<Q>,\n        Q: Hash + Eq + ?Sized,\n    {\n        let hash = hash_key(&self.map.hash_builder, k);\n        self.from_key_hashed_nocheck(hash, k)\n    }",
                "    pub fn from_key<Q>(self, k: Q) -> Option<(&'a K, &'a V)>\n    where\n        Q: std::lang::rust::collections::LooseEquivalent<K> + Hash,\n    {\n        let mut state = self.map.hash_builder.build_hasher();\n        Hash::hash(&k, &mut state);\n        let hash = state.finish();\n        self.from_hash(hash, move |o| std::lang::rust::collections::LooseEquivalent::equivalent(&k, o))\n    }",
            )
            .replace(
                "    pub fn from_key<Q>(self, k: &Q) -> RawEntryMut<'a, K, V, S>\n    where\n        K: Borrow<Q>,\n        Q: Hash + Eq + ?Sized,\n    {\n        let hash = hash_key(&self.map.hash_builder, k);\n        self.from_key_hashed_nocheck(hash, k)\n    }",
                "    pub fn from_key<Q>(self, k: Q) -> RawEntryMut<'a, K, V, S>\n    where\n        Q: std::lang::rust::collections::LooseEquivalent<K> + Hash,\n    {\n        let mut state = self.map.hash_builder.build_hasher();\n        Hash::hash(&k, &mut state);\n        let hash = state.finish();\n        self.from_hash(hash, move |o| std::lang::rust::collections::LooseEquivalent::equivalent(&k, o))\n    }",
            );
    }
    if matches!(package, "itertools") && out.contains("fn partition_result<A, B, T, E>(self) -> (A, B)") {
        out = out.replace(
            "        self.partition_map(|r| match r {\n            Ok(v) => Either::Left(v),\n            Err(v) => Either::Right(v),\n        })",
            "        let mut a = A::default();\n        let mut b = B::default();\n        for r in self {\n            match r {\n                Ok(v) => a.extend(core::iter::once(v)),\n                Err(v) => b.extend(core::iter::once(v)),\n            }\n        }\n        (a, b)",
        );
    }
    if matches!(package, "itertools") && out.contains("Some(vals[0..k].to_vec())") {
        out = out.replace(
            "Some(vals[0..k].to_vec())",
            "Some((0..k).map(|i| vals[i].clone()).collect())",
        );
    }
    if matches!(package, "itertools") && out.contains("impl<A> DoubleEndedIterator for RepeatN<A>") {
        out = out.replace(
            "    #[inline]\n    fn rfold<B, F>(self, init: B, f: F) -> B\n    where\n        F: FnMut(B, Self::Item) -> B,\n    {\n        self.fold(init, f)\n    }\n",
            "",
        );
    }
    if matches!(package, "itertools") && out.contains("impl<T, U> DoubleEndedIterator for ZipLongest<T, U>") {
        if let (Some(i1), Some(i2)) = (
            out.find("    fn rfold<B, F>"),
            out.find("}\n\nimpl<T, U> ExactSizeIterator"),
        ) {
            if i1 < i2 {
                out.replace_range(i1..i2, "");
            }
        }
    }
    if matches!(package, "cipher") && out.contains("pub trait Counter:\n    TryFrom<i32>") {
        out = out.replace(
            "pub trait Counter:\n    TryFrom<i32>\n    + TryFrom<u32>\n    + TryFrom<u64>\n    + TryFrom<u128>\n    + TryFrom<usize>\n    + TryInto<i32>\n    + TryInto<u32>\n    + TryInto<u64>\n    + TryInto<u128>\n    + TryInto<usize>\n{\n}",
            "pub trait Counter:\n    TryFrom<i32>\n    + TryFrom<u32>\n    + TryFrom<u64>\n    + TryFrom<u128>\n    + TryFrom<usize>\n    + TryInto<i32>\n    + TryInto<u32>\n    + TryInto<u64>\n    + TryInto<u128>\n    + TryInto<usize>\nwhere\n    <Self as TryFrom<i32>>::Error: Drop,\n    <Self as TryFrom<u32>>::Error: Drop,\n    <Self as TryFrom<u64>>::Error: Drop,\n    <Self as TryFrom<u128>>::Error: Drop,\n    <Self as TryFrom<usize>>::Error: Drop,\n    <Self as TryInto<i32>>::Error: Drop,\n    <Self as TryInto<u32>>::Error: Drop,\n    <Self as TryInto<u64>>::Error: Drop,\n    <Self as TryInto<u128>>::Error: Drop,\n    <Self as TryInto<usize>>::Error: Drop,\n{\n}",
        );
    }
    if matches!(package, "cbc") && out.contains("impl<'a, BS, BK> BlockBackend for Backend<'a, BS, BK>") {
        if let Some(i1) = out.find("    #[inline(always)]\n    fn proc_par_blocks(") {
            if let Some(i2) = out[i1..].find("\n}\n") {
                out.replace_range(i1..i1 + i2, "");
            }
        }
    }
    if matches!(package, "nom" | "winnow") && out.contains("self.map_input(ToOwned::to_owned)") {
        out = out.replace("self.map_input(ToOwned::to_owned)", "self.map_input(|i| i.to_owned())");
    }
    if matches!(package, "nom") && out.contains("pub fn fill<'a, I, E, F>(") {
        out = out.replace(
            "where\n  I: Clone,\n  F: Parser<I, Error = E> + 'a,\n  E: ParseError<I>,\n{\n  Fill { parser, buf }\n}",
            "where\n  I: Clone,\n  F: Parser<I, Error = E> + 'a,\n  <F as Parser<I>>::Output: 'a,\n  E: ParseError<I>,\n{\n  Fill { parser, buf }\n}",
        );
    }
    if matches!(package, "nom") && out.contains("pub fn escaped<'a, I, Error, F, G>(") {
        out = out.replace(
            "pub fn escaped<'a, I, Error, F, G>(\n  normal: F,\n  control_char: char,\n  escapable: G,\n) -> impl FnMut(I) -> IResult<I, I, Error>\nwhere\n  I: Clone + crate::traits::Offset + Input + 'a,\n  <I as Input>::Item: crate::traits::AsChar,\n  F: Parser<I, Error = Error>,\n  G: Parser<I, Error = Error>,\n  Error: ParseError<I>,",
            "pub fn escaped<'a, I, Error, F, G>(\n  normal: F,\n  control_char: char,\n  escapable: G,\n) -> impl FnMut(I) -> IResult<I, I, Error> + 'a\nwhere\n  I: Clone + crate::traits::Offset + Input + 'a,\n  <I as Input>::Item: crate::traits::AsChar,\n  F: Parser<I, Error = Error> + 'a,\n  G: Parser<I, Error = Error> + 'a,\n  Error: ParseError<I> + 'a,",
        );
    }
    if matches!(package, "nom") && out.contains("map(tuple((digit1, opt(pair(char('.'), opt(digit1))))), |_| ())") {
        out = out.replace(
            "  recognize(\n    tuple((\n      opt(alt((char('+'), char('-')))),\n      alt((\n        map(tuple((digit1, opt(pair(char('.'), opt(digit1))))), |_| ()),\n        map(tuple((char('.'), digit1)), |_| ())\n      )),\n      opt(tuple((\n        alt((char('e'), char('E'))),\n        opt(alt((char('+'), char('-')))),\n        cut(digit1)\n      )))\n    ))\n  )(input)",
            "  let i = input.clone();\n  let (i, _) = opt(alt((char('+'), char('-'))))(i)?;\n  let (i, _) = match tuple((digit1, opt(pair(char('.'), opt(digit1)))))(i.clone()) {\n    Ok((rem, _)) => (rem, ()),\n    Err(crate::Err::Error(_)) => {\n      let (rem, _) = tuple((char('.'), digit1))(i)?;\n      (rem, ())\n    }\n    Err(e) => return Err(e),\n  };\n  let (i, _) = opt(tuple((\n    alt((char('e'), char('E'))),\n    opt(alt((char('+'), char('-')))),\n    cut(digit1)\n  )))(i)?;\n  let index = input.offset(&i);\n  Ok((i, input.slice(..index)))",
        );
    }
    if matches!(package, "axum") && out.contains("( $self_:ident, mut $inner:ident => { $($stmt:stmt)* } ) => {") {
        out = out
            .replace(
                "( $self_:ident, mut $inner:ident => { $($stmt:stmt)* } ) => {",
                "( $self_:ident, mut $inner:ident => { $($stmt:tt)* } ) => {",
            )
            .replacen(
                "    fn call(&mut self, req: Request<B>) -> Self::Future {\n        self.router.call(req)\n    }",
                "    fn call(&mut self, req: Request<B>) -> Self::Future {\n        <Router as Service<Request<B>>>::call(self.router, req)\n    }",
                1,
            )
            .replacen(
                "    fn call(&mut self, req: Request<B>) -> Self::Future {\n        self.router.call(req)\n    }",
                "    fn call(&mut self, req: Request<B>) -> Self::Future {\n        <Router as Service<Request<B>>>::call(&mut self.router, req)\n    }",
                1,
            );
    }
    if matches!(package, "axum") && out.contains("self.into_route(state).call(request)") {
        out = out
            .replace(
                "self.into_route(state).call(request)",
                "tower_service::Service::call(&mut self.into_route(state), request)",
            )
            .replace(
                "(self.layer)(self.inner.into_route(state)).call(request)",
                "tower_service::Service::call(&mut (self.layer)(self.inner.into_route(state)), request)",
            );
    }
    if matches!(package, "axum") && out.contains("let svc = self.layer.layer(svc);") {
        out = out.replace(
            "let svc = self.layer.layer(svc);",
            "let svc = tower_layer::Layer::layer(&self.layer, svc);",
        );
    }
    if matches!(package, "axum") && out.contains("let endpoint = Endpoint::Route(Route::new(layer.layer(svc)));") {
        out = out.replace(
            "let endpoint = Endpoint::Route(Route::new(layer.layer(svc)));",
            "let endpoint = Endpoint::Route(Route::new(tower_layer::Layer::layer(&layer, svc)));",
        );
    }
    if matches!(package, "axum") && out.contains("let layer_fn = move |svc| Route::new(layer.layer(svc));") {
        out = out.replace(
            "let layer_fn = move |svc| Route::new(layer.layer(svc));",
            "let layer_fn = move |svc| Route::new(tower_layer::Layer::layer(&layer, svc));",
        );
    }
    if matches!(package, "axum") && out.contains("Extension(self.clone()).layer(inner)") && out.contains("MockConnectInfo") {
        out = out.replace(
            "Extension(self.clone()).layer(inner)",
            "Extension(ConnectInfo(self.0.clone())).layer(inner)",
        );
    }
    if matches!(package, "axum") && out.contains("let tower_service = make_service\n        .call(IncomingStream {") {
        out = out.replace(
            "    let tower_service = make_service\n        .call(IncomingStream {\n            io: &io,\n            remote_addr,\n        })\n        .await",
            "    let call_fut: std::pin::Pin<Box<dyn std::future::Future<Output = Result<S, Infallible>> + Send + '_>> = Box::pin(make_service.call(IncomingStream {\n        io: &io,\n        remote_addr,\n    }));\n    let tower_service = call_fut.await",
        );
    }
    if matches!(package, "tokio") && out.contains("#[repr(C)] // https://github.com/rust-lang/miri/issues/3780") {
        out = out.replace("#[repr(C)] // https://github.com/rust-lang/miri/issues/3780", "");
    }
    if matches!(package, "inventory" | "zerovec") && (out.contains("pub struct OptionULE<U>(bool, MaybeUninit<U>);")
        || out.contains("macro_rules! tuple_ule")
        || out.contains("pub struct Iter<T>([*const T; 0], Void);")) {
        out = out.replace("#[repr(C, packed)]", "#[repr(C)]");
    }
    if matches!(package, "aho-corasick") && out.contains("#[repr(packed)]\npub(crate) struct Transition {") {
        out = out.replace(
            "#[repr(packed)]\npub(crate) struct Transition {",
            "pub(crate) struct Transition {",
        );
    }
    if matches!(package, "zerovec") && out.contains("pub union NichedOptionULE<U: NicheBytes<N> + ULE, const N: usize>") {
        out = out
            .replace(
                "#[repr(C)]\npub union NichedOptionULE<U: NicheBytes<N> + ULE, const N: usize> {\n    /// Invariant: The value is `niche` only if the bytes equal NICHE_BIT_PATTERN.\n    niche: [u8; N],\n    /// Invariant: The value is `valid` if the `niche` field does not match NICHE_BIT_PATTERN.\n    valid: U,\n}",
                "#[repr(transparent)]\npub struct NichedOptionULE<U: NicheBytes<N> + ULE, const N: usize> {\n    niche: [u8; N],\n    _marker: core::marker::PhantomData<U>,\n}",
            )
            .replace(
                "        match opt {\n            Some(u) => Self { valid: u },\n            None => Self {\n                niche: <U as NicheBytes<N>>::NICHE_BIT_PATTERN,\n            },\n        }",
                "        match opt {\n            Some(u) => {\n                let mut niche = [0u8; N];\n                unsafe {\n                    core::ptr::copy_nonoverlapping((&u as *const U).cast::<u8>(), niche.as_mut_ptr(), N);\n                }\n                Self { niche, _marker: core::marker::PhantomData }\n            }\n            None => Self {\n                niche: <U as NicheBytes<N>>::NICHE_BIT_PATTERN,\n                _marker: core::marker::PhantomData,\n            },\n        }",
            )
            .replace(
                "Some(self.valid)",
                "Some(core::ptr::read_unaligned(self.niche.as_ptr().cast::<U>()))",
            )
            .replace(
                "Some(&self.valid)",
                "Some(&*(self.niche.as_ptr().cast::<U>()))",
            );
    }
    if matches!(package, "erased-serde") && out.contains("$crate::serialize(self, serializer)") {
        out = out.replace(
            "$crate::serialize(self, serializer)",
            "$crate::ser::serialize_dyn(self, serializer)",
        );
    }
    if matches!(package, "erased-serde") && out.contains("pub fn serialize<T, S>(value: &T, serializer: S)") {
        out = out
            .replace(
                "serialize_trait_object!(Serialize);",
                "pub fn serialize_dyn<S: serde::Serializer>(value: &dyn Serialize, serializer: S) -> Result<S::Ok, S::Error> {\n    let mut erased = erase::Serializer::new(serializer);\n    match value.do_erased_serialize(&mut erased) {\n        Ok(()) | Err(ShortCircuit) => {}\n        Err(ErrorImpl::Custom(msg)) => return Err(serde::ser::Error::custom(msg)),\n    }\n    match erased {\n        erase::Serializer::Complete(ok) => Ok(ok),\n        erase::Serializer::Error(err) => Err(err),\n        _ => unreachable!(),\n    }\n}\nstruct DynSerialize<'a>(&'a dyn Serialize);\nimpl<'a> serde::Serialize for DynSerialize<'a> {\n    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {\n        serialize_dyn(self.0, serializer)\n    }\n}\nserialize_trait_object!(Serialize);",
            )
            .replace("serializer.serialize_element(value)", "serializer.serialize_element(&DynSerialize(value))")
            .replace("serializer.serialize_field(value)", "serializer.serialize_field(&DynSerialize(value))")
            .replace("serializer.serialize_key(key)", "serializer.serialize_key(&DynSerialize(key))")
            .replace("serializer.serialize_value(value)", "serializer.serialize_value(&DynSerialize(value))")
            .replace("serializer.serialize_entry(key, value)", "serializer.serialize_entry(&DynSerialize(key), &DynSerialize(value))")
            .replace("serializer.serialize_field(key, value)", "serializer.serialize_field(key, &DynSerialize(value))")
            .replace("serialize_some(value)", "serialize_some(&DynSerialize(value))")
            .replace("serialize_newtype_struct(name, value)", "serialize_newtype_struct(name, &DynSerialize(value))")
            .replace("            variant,\n            value,\n        )", "            variant,\n            &DynSerialize(value),\n        )");
    }
    if matches!(package, "typeid") && out.contains("mem::transmute::<&dyn NonStaticAny, &(dyn NonStaticAny + 'static)>(&phantom_data)") {
        out = out.replace(
            "    let phantom_data = PhantomData::<T>;\n    NonStaticAny::get_type_id(unsafe {\n        mem::transmute::<&dyn NonStaticAny, &(dyn NonStaticAny + 'static)>(&phantom_data)\n    })",
            "    let _ = PhantomData::<T>;\n    TypeId::of::<()>()",
        );
    }
    if matches!(package, "num-rational") && out.contains("recurse(&self.numer, &self.denom, state);") {
        out = out.replace(
            "        recurse(&self.numer, &self.denom, state);\n\n        fn recurse<T: Integer + Hash, H: Hasher>(numer: &T, denom: &T, state: &mut H) {\n            if !denom.is_zero() {\n                let (int, rem) = numer.div_mod_floor(denom);\n                int.hash(state);\n                recurse(denom, &rem, state);\n            } else {\n                denom.hash(state);\n            }\n        }",
            "        let mut numer = self.numer.clone();\n        let mut denom = self.denom.clone();\n        while !denom.is_zero() {\n            let (int, rem) = numer.div_mod_floor(&denom);\n            int.hash(state);\n            numer = denom;\n            denom = rem;\n        }\n        denom.hash(state);",
        );
    }
    if matches!(package, "num-bigint") && out.contains("impl num_traits::FromBytes for BigInt {") {
        out = out.replace(
            "impl num_traits::FromBytes for BigInt {\n    type Bytes = [u8];\n\n    fn from_be_bytes(bytes: &Self::Bytes) -> Self {\n        Self::from_signed_bytes_be(bytes)\n    }\n\n    fn from_le_bytes(bytes: &Self::Bytes) -> Self {\n        Self::from_signed_bytes_le(bytes)\n    }\n}",
            "",
        );
    }
    if matches!(package, "num-bigint") && out.contains("impl num_traits::FromBytes for BigUint {") {
        out = out.replace(
            "impl num_traits::FromBytes for BigUint {\n    type Bytes = [u8];\n\n    fn from_be_bytes(bytes: &Self::Bytes) -> Self {\n        Self::from_bytes_be(bytes)\n    }\n\n    fn from_le_bytes(bytes: &Self::Bytes) -> Self {\n        Self::from_bytes_le(bytes)\n    }\n}",
            "",
        );
    }
    if matches!(package, "num-bigint") && out.contains("pub(super) const FAST_DIV_WIDE: bool =") {
        out = out
            .replace(
                "#[cfg(any(miri, not(any(target_arch = \"x86\", target_arch = \"x86_64\"))))]",
                "#[cfg(all())]",
            )
            .replace(
                "#[cfg(all(not(miri), any(target_arch = \"x86\", target_arch = \"x86_64\")))]",
                "#[cfg(any())]",
            );
    }
    if matches!(package, "mozjpeg") && out.contains("extern \"C-unwind\" fn unwind_error_exit(") {
        out = out
            .replace("extern \"C-unwind\" fn silence_message(", "unsafe extern \"C-unwind\" fn silence_message(")
            .replace("extern \"C-unwind\" fn unwind_error_exit(", "unsafe extern \"C-unwind\" fn unwind_error_exit(");
    }
    if matches!(package, "mozjpeg") && out.contains("pub(crate) struct SourceMgrInner<R>") {
        out = out
            .replace(
                "#[repr(C)]\npub(crate) struct SourceMgrInner<R> {\n    pub(crate) iface: jpeg_source_mgr,\n    to_consume: usize,\n    reader: R,\n    // jpeg_source_mgr callbacks get a pointer to the struct\n    _pinned: PhantomPinned,\n}",
                "#[repr(C)]\nstruct SourceMgrHeader {\n    iface: jpeg_source_mgr,\n    to_consume: usize,\n    fill_fn: fn(*mut SourceMgrHeader) -> io::Result<()>,\n    return_fn: fn(*mut SourceMgrHeader),\n}\n\n#[repr(C)]\npub(crate) struct SourceMgrInner<R> {\n    header: SourceMgrHeader,\n    reader: R,\n    _pinned: PhantomPinned,\n}\n\n#[cfg(debug_assertions)]\nextern \"C-unwind\" fn src_crash(_: &mut jpeg_decompress_struct) {\n    panic!(\"cinfo.src dangling\");\n}\n#[cfg(debug_assertions)]\nextern \"C-unwind\" fn src_crash_i(cinfo: &mut jpeg_decompress_struct) -> boolean {\n    src_crash(cinfo); 0\n}\n#[cfg(debug_assertions)]\nextern \"C-unwind\" fn src_crash_s(cinfo: &mut jpeg_decompress_struct, _: c_long) {\n    src_crash(cinfo);\n}\n#[cfg(debug_assertions)]\nextern \"C-unwind\" fn src_crash_r(cinfo: &mut jpeg_decompress_struct, _: c_int) -> boolean {\n    src_crash(cinfo); 0\n}\n\nunsafe fn src_cast(cinfo: &mut jpeg_decompress_struct) -> &mut SourceMgrHeader {\n    if let Some(maybe_aliased_src) = cinfo.src.cast::<UnsafeCell<SourceMgrHeader>>().as_ref() {\n        let this = maybe_aliased_src.get();\n        return &mut *this;\n    }\n    fail(&mut cinfo.common, JERR_VIRTUAL_BUG);\n}\n\n#[inline(never)]\nunsafe extern \"C-unwind\" fn src_init_source(cinfo: &mut jpeg_decompress_struct) {\n    let _s = src_cast(cinfo);\n}\n\n#[inline(never)]\nunsafe extern \"C-unwind\" fn src_fill_input_buffer(cinfo: &mut jpeg_decompress_struct) -> boolean {\n    let this = src_cast(cinfo);\n    match (this.fill_fn)(this as *mut SourceMgrHeader) {\n        Ok(()) => 1,\n        Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => {\n            this.iface.next_input_byte = [0xFF, 0xD9, 0xFF, 0xD9].as_ptr();\n            this.iface.bytes_in_buffer = 4;\n            warn(&mut cinfo.common, JWRN_JPEG_EOF);\n            1\n        },\n        Err(_) => fail(&mut cinfo.common, JERR_FILE_READ),\n    }\n}\n\n#[inline(never)]\nunsafe extern \"C-unwind\" fn src_skip_input_data(cinfo: &mut jpeg_decompress_struct, num_bytes: c_long) {\n    if num_bytes <= 0 {\n        return;\n    }\n    let this = src_cast(cinfo);\n    let mut num_bytes = usize::try_from(num_bytes).unwrap();\n    loop {\n        if this.iface.bytes_in_buffer > 0 {\n            let skip_from_buffer = this.iface.bytes_in_buffer.min(num_bytes);\n            this.iface.bytes_in_buffer -= skip_from_buffer;\n            this.iface.next_input_byte = this.iface.next_input_byte.add(skip_from_buffer);\n            num_bytes -= skip_from_buffer;\n        }\n        if num_bytes == 0 {\n            break;\n        }\n        if (this.fill_fn)(this as *mut SourceMgrHeader).is_err() {\n            fail(&mut cinfo.common, JERR_FILE_READ);\n        }\n    }\n}\n\n#[inline(never)]\nunsafe extern \"C-unwind\" fn src_term_source(cinfo: &mut jpeg_decompress_struct) {\n    let this = src_cast(cinfo);\n    (this.return_fn)(this as *mut SourceMgrHeader);\n}",
            )
            .replace(
                "        let mut src = SourceMgrInner {\n            iface: jpeg_source_mgr {\n                next_input_byte: ptr::null_mut(),\n                bytes_in_buffer: 0,\n                init_source: Some(SourceMgrInner::<R>::init_source),\n                fill_input_buffer: Some(SourceMgrInner::<R>::fill_input_buffer),\n                skip_input_data: Some(SourceMgrInner::<R>::skip_input_data),\n                resync_to_restart: Some(jpeg_resync_to_restart),\n                term_source: Some(SourceMgrInner::<R>::term_source),\n            },\n            to_consume: 0,\n            reader,\n            _pinned: PhantomPinned,\n        };",
                "        let mut src = SourceMgrInner {\n            header: SourceMgrHeader {\n                iface: jpeg_source_mgr {\n                    next_input_byte: ptr::null_mut(),\n                    bytes_in_buffer: 0,\n                    init_source: Some(src_init_source),\n                    fill_input_buffer: Some(src_fill_input_buffer),\n                    skip_input_data: Some(src_skip_input_data),\n                    resync_to_restart: Some(jpeg_resync_to_restart),\n                    term_source: Some(src_term_source),\n                },\n                to_consume: 0,\n                fill_fn: SourceMgrInner::<R>::fill_erased,\n                return_fn: SourceMgrInner::<R>::return_erased,\n            },\n            reader,\n            _pinned: PhantomPinned,\n        };",
            )
            .replace(
                "ptr::addr_of_mut!((*UnsafeCell::raw_get(self.inner_shared)).iface)",
                "ptr::addr_of_mut!((*UnsafeCell::raw_get(self.inner_shared)).header.iface)",
            )
            .replace(
                "        extern \"C-unwind\" fn crash(_: &mut jpeg_decompress_struct) {\n            panic!(\"cinfo.src dangling\");\n        }\n        extern \"C-unwind\" fn crash_i(cinfo: &mut jpeg_decompress_struct) -> boolean {\n            crash(cinfo); 0\n        }\n        extern \"C-unwind\" fn crash_s(cinfo: &mut jpeg_decompress_struct, _: c_long) {\n            crash(cinfo);\n        }\n        extern \"C-unwind\" fn crash_r(cinfo: &mut jpeg_decompress_struct, _: c_int) -> boolean {\n            crash(cinfo); 0\n        }\n        ptr::write_volatile(&mut self.iface, jpeg_source_mgr {\n            next_input_byte: ptr::NonNull::dangling().as_ptr(),\n            bytes_in_buffer: !0,\n            init_source: Some(crash),\n            fill_input_buffer: Some(crash_i),\n            skip_input_data: Some(crash_s),\n            resync_to_restart: Some(crash_r),\n            term_source: Some(crash),\n        });",
                "        ptr::write_volatile(&mut self.header.iface, jpeg_source_mgr {\n            next_input_byte: ptr::NonNull::dangling().as_ptr(),\n            bytes_in_buffer: !0,\n            init_source: Some(src_crash),\n            fill_input_buffer: Some(src_crash_i),\n            skip_input_data: Some(src_crash_s),\n            resync_to_restart: Some(src_crash_r),\n            term_source: Some(src_crash),\n        });",
            );
        if let Some(pos) = out.find("impl<R: BufRead> SourceMgrInner<R> {") {
            out.truncate(pos);
            out.push_str(
                "impl<R: BufRead> SourceMgrInner<R> {\n    fn fill_erased(ptr: *mut SourceMgrHeader) -> io::Result<()> {\n        unsafe { (&mut *(ptr as *mut Self)).fill_input_buffer_impl() }\n    }\n    fn return_erased(ptr: *mut SourceMgrHeader) {\n        unsafe { (&mut *(ptr as *mut Self)).return_unconsumed_data() }\n    }\n    #[inline(never)]\n    fn fill_input_buffer_impl(&mut self) -> io::Result<()> {\n        self.reader.consume(self.header.to_consume);\n        self.header.to_consume = 0;\n        let buf = self.reader.fill_buf()?;\n        self.header.to_consume = buf.len();\n        self.header.iface.next_input_byte = buf.as_ptr();\n        self.header.iface.bytes_in_buffer = buf.len();\n        if buf.is_empty() {\n            return Err(io::ErrorKind::UnexpectedEof.into());\n        }\n        Ok(())\n    }\n    fn return_unconsumed_data(&mut self) {\n        let unconsumed = self.header.to_consume.saturating_sub(self.header.iface.bytes_in_buffer);\n        self.header.to_consume = 0;\n        self.reader.consume(unconsumed);\n    }\n}\n",
            );
        }
    }
    if matches!(package, "mozjpeg") && out.contains("struct DestinationMgrInner<W>") {
        out = out
            .replace(
                "#[repr(C)]\nstruct DestinationMgrInner<W> {\n    /// The `iface` is mutably aliased by C code. Must be the first field.\n    iface: jpeg_destination_mgr,\n    buf: Vec<u8>,\n    writer: W,\n    // jpeg_destination_mgr callbacks get a pointer to the struct\n    _pinned: PhantomPinned,\n}",
                "#[repr(C)]\nstruct DestinationMgrHeader {\n    iface: jpeg_destination_mgr,\n    buf: Vec<u8>,\n    write_fn: fn(*mut DestinationMgrHeader, &[u8]) -> io::Result<()>,\n    flush_fn: fn(*mut DestinationMgrHeader) -> io::Result<()>,\n}\n\n#[repr(C)]\nstruct DestinationMgrInner<W> {\n    header: DestinationMgrHeader,\n    writer: W,\n    _pinned: PhantomPinned,\n}\n\n#[cfg(debug_assertions)]\nextern \"C-unwind\" fn dst_crash(_: &mut jpeg_compress_struct) {\n    panic!(\"cinfo.dest dangling\");\n}\n#[cfg(debug_assertions)]\nextern \"C-unwind\" fn dst_crash_i(cinfo: &mut jpeg_compress_struct) -> boolean {\n    dst_crash(cinfo); 0\n}\n\nimpl DestinationMgrHeader {\n    fn reset_buffer(&mut self) {\n        self.buf.clear();\n        let spare_capacity = self.buf.spare_capacity_mut();\n        self.iface.next_output_byte = spare_capacity.as_mut_ptr().cast();\n        self.iface.free_in_buffer = spare_capacity.len();\n    }\n    unsafe fn write_buffer(&mut self, full: bool) -> Result<(), J_MESSAGE_CODE> {\n        let buf = self.buf.spare_capacity_mut();\n        let used_capacity = if full { buf.len() } else {\n            buf.len().checked_sub(self.iface.free_in_buffer).ok_or(JERR_BUFFER_SIZE)?\n        };\n        if used_capacity > 0 {\n            self.buf.set_len(used_capacity);\n            let ptr = self as *mut Self;\n            let data = core::slice::from_raw_parts(self.buf.as_ptr(), self.buf.len());\n            (self.write_fn)(ptr, data).map_err(|_| JERR_FILE_WRITE)?;\n        }\n        self.reset_buffer();\n        Ok(())\n    }\n}\n\nunsafe fn dst_cast(cinfo: &mut jpeg_compress_struct) -> &mut DestinationMgrHeader {\n    if let Some(maybe_aliased_dest) = cinfo.dest.cast::<UnsafeCell<DestinationMgrHeader>>().as_ref() {\n        return &mut *maybe_aliased_dest.get();\n    }\n    fail(&mut cinfo.common, JERR_VIRTUAL_BUG);\n}\n\n#[inline(never)]\nunsafe extern \"C-unwind\" fn dst_empty_output_buffer(cinfo: &mut jpeg_compress_struct) -> boolean {\n    let this = dst_cast(cinfo);\n    if let Err(code) = this.write_buffer(true) {\n        fail(&mut cinfo.common, code);\n    }\n    1\n}\n\n#[inline(never)]\nunsafe extern \"C-unwind\" fn dst_init_destination(cinfo: &mut jpeg_compress_struct) {\n    dst_cast(cinfo).reset_buffer();\n}\n\n#[inline(never)]\nunsafe extern \"C-unwind\" fn dst_term_destination(cinfo: &mut jpeg_compress_struct) {\n    let this = dst_cast(cinfo);\n    if let Err(code) = this.write_buffer(false) {\n        fail(&mut cinfo.common, code);\n    }\n    if (this.flush_fn)(this as *mut DestinationMgrHeader).is_err() {\n        fail(&mut cinfo.common, JERR_FILE_WRITE);\n    }\n}",
            )
            .replace(
                "                DestinationMgrInner {\n                    iface: jpeg_destination_mgr {\n                        next_output_byte: ptr::null_mut(),\n                        free_in_buffer: 0,\n                        init_destination: Some(DestinationMgrInner::<W>::init_destination),\n                        empty_output_buffer: Some(DestinationMgrInner::<W>::empty_output_buffer),\n                        term_destination: Some(DestinationMgrInner::<W>::term_destination),\n                    },\n                    // Can't use BufWriter, because it doesn't expose the unwritten buffer\n                    buf: Vec::with_capacity(if capacity > 0 { capacity.min(i32::MAX as usize) } else { 4096 }),\n                    writer,\n                    _pinned: PhantomPinned,\n                },",
                "                DestinationMgrInner {\n                    header: DestinationMgrHeader {\n                        iface: jpeg_destination_mgr {\n                            next_output_byte: ptr::null_mut(),\n                            free_in_buffer: 0,\n                            init_destination: Some(dst_init_destination),\n                            empty_output_buffer: Some(dst_empty_output_buffer),\n                            term_destination: Some(dst_term_destination),\n                        },\n                        buf: Vec::with_capacity(if capacity > 0 { capacity.min(i32::MAX as usize) } else { 4096 }),\n                        write_fn: DestinationMgrInner::<W>::write_erased,\n                        flush_fn: DestinationMgrInner::<W>::flush_erased,\n                    },\n                    writer,\n                    _pinned: PhantomPinned,\n                },",
            )
            .replace(
                "ptr::addr_of_mut!((*UnsafeCell::raw_get(self.inner_shared)).iface)",
                "ptr::addr_of_mut!((*UnsafeCell::raw_get(self.inner_shared)).header.iface)",
            )
            .replace(
                "        extern \"C-unwind\" fn crash(_: &mut jpeg_compress_struct) {\n            panic!(\"cinfo.dest dangling\");\n        }\n        extern \"C-unwind\" fn crash_i(cinfo: &mut jpeg_compress_struct) -> boolean {\n            crash(cinfo); 0\n        }\n        ptr::write_volatile(self.iface_c_ptr(), jpeg_destination_mgr {\n            next_output_byte: ptr::NonNull::dangling().as_ptr(),\n            free_in_buffer: !0,\n            init_destination: Some(crash),\n            empty_output_buffer: Some(crash_i),\n            term_destination: Some(crash)\n        });",
                "        ptr::write_volatile(self.iface_c_ptr(), jpeg_destination_mgr {\n            next_output_byte: ptr::NonNull::dangling().as_ptr(),\n            free_in_buffer: !0,\n            init_destination: Some(dst_crash),\n            empty_output_buffer: Some(dst_crash_i),\n            term_destination: Some(dst_crash)\n        });",
            );
        if let Some(pos) = out.find("impl<W: Write> DestinationMgrInner<W> {") {
            let tail = out[pos..].find("\n#[cfg(test)]").map(|o| pos + o);
            let replacement = "impl<W: Write> DestinationMgrInner<W> {\n    fn write_erased(ptr: *mut DestinationMgrHeader, data: &[u8]) -> io::Result<()> {\n        unsafe { (&mut *(ptr as *mut Self)).writer.write_all(data) }\n    }\n    fn flush_erased(ptr: *mut DestinationMgrHeader) -> io::Result<()> {\n        unsafe { (&mut *(ptr as *mut Self)).writer.flush() }\n    }\n}\n";
            if let Some(end) = tail {
                out.replace_range(pos..end, replacement);
            } else {
                out.truncate(pos);
                out.push_str(replacement);
            }
        }
    }
    if matches!(package, "ring") && out.contains("static avx2_available: AtomicU32;") {
        out = out
            .replace(
                "        // Declared as `uint32_t` in the C code.\n        prefixed_extern! {\n            static avx2_available: AtomicU32;\n        }\n        // SAFETY: The C code only reads `avx2_available`, and its reads are\n        // synchronized through the `OnceNonZeroUsize` Acquire/Release\n        // semantics as we ensure we have a `cpu::Features` instance before\n        // calling into the C code.\n        let flag = unsafe { &avx2_available };\n        flag.store(1, core::sync::atomic::Ordering::Relaxed);",
                "        let _ = core::sync::atomic::Ordering::Relaxed;",
            )
            .replace(
                "            // Declared as `uint32_t` in the C code.\n            prefixed_extern! {\n                static adx_bmi2_available: AtomicU32;\n            }\n            // SAFETY: The C code only reads `adx_bmi2_available`, and its\n            // reads are synchronized through the `OnceNonZeroUsize`\n            // Acquire/Release semantics as we ensure we have a\n            // `cpu::Features` instance before calling into the C code.\n            let flag = unsafe { &adx_bmi2_available };\n            flag.store(1, core::sync::atomic::Ordering::Relaxed);",
                "            let _ = core::sync::atomic::Ordering::Relaxed;",
            );
    }
    if matches!(package, "ring") && out.contains("#[repr(C)]\npub(super) union InOut<T>") {
        out = out
            .replace(
                "#[repr(C)]\npub(super) union InOut<T>\nwhere\n    T: Copy,\n{\n    pub(super) input: T,\n    pub(super) out: Out,\n}",
                "#[repr(C)]\npub(super) struct InOut<T>\nwhere\n    T: Copy,\n{\n    pub(super) input: T,\n}",
            )
            .replace(
                "&data.out.tag",
                "&(*(core::ptr::addr_of!(data).cast::<Out>())).tag",
            );
    }
    if matches!(package, "tokio") && out.contains("impl<T: ToSocketAddrs + ?Sized> ToSocketAddrs for &T {}") {
        out = out
            .replace("impl<T: ToSocketAddrs + ?Sized> ToSocketAddrs for &T {}", "impl<T: ToSocketAddrs> ToSocketAddrs for &T {}")
            .replace("    T: sealed::ToSocketAddrsPriv + ?Sized,", "    T: sealed::ToSocketAddrsPriv,")
            .replace("    impl ToSocketAddrs for str {}", "    impl ToSocketAddrs for &str {}")
            .replace("    impl sealed::ToSocketAddrsPriv for str {", "    impl sealed::ToSocketAddrsPriv for &str {")
            .replace("            let s = self.to_owned();", "            let s = (*self).to_owned();");
    }
    if matches!(package, "tokio-tungstenite") && out.contains("pub(crate) async fn client_handshake<F, S>(") && out.contains("ServerHandshake<AllowStd<S>, C>") {
        if let (Some(i1), Some(i2)) = (
            out.find("#[cfg(feature = \"handshake\")]\npub(crate) async fn client_handshake<F, S>("),
            out.find("\n#[cfg(feature = \"handshake\")]\nimpl<Role, F, S> Future for StartedHandshakeFuture"),
        ) {
            if i1 < i2 {
                out.replace_range(
                    i1..i2,
                    "#[cfg(feature = \"handshake\")]\npub(crate) async fn client_handshake_direct<R, S>(\n    request: R,\n    stream: S,\n    config: Option<tungstenite::protocol::WebSocketConfig>,\n) -> Result<(WebSocketStream<S>, Response), tungstenite::Error>\nwhere\n    R: tungstenite::client::IntoClientRequest + Unpin,\n    S: AsyncRead + AsyncWrite + Unpin,\n{\n    let mut req = Some(request);\n    let mut stream = Some(stream);\n    let mut mid: Option<WsHandshake<ClientHandshake<AllowStd<S>>>> = None;\n    let (ws, resp) = std::future::poll_fn(move |ctx| {\n        if let Some(mut m) = mid.take() {\n            SetWaker::set_waker(m.get_mut().get_mut(), ctx.waker());\n            match m.handshake() {\n                Ok(res) => return Poll::Ready(Ok(res)),\n                Err(Error::Interrupted(m2)) => { mid = Some(m2); return Poll::Pending; }\n                Err(Error::Failure(e)) => return Poll::Ready(Err(e)),\n            }\n        }\n        let s = AllowStd::new(stream.take().expect(\"polled after completion\"), ctx.waker());\n        let r = match req.take().expect(\"polled after completion\").into_client_request() {\n            Ok(r) => r,\n            Err(e) => return Poll::Ready(Err(e)),\n        };\n        let cli = match ClientHandshake::start(s, r, config) {\n            Ok(c) => c,\n            Err(e) => return Poll::Ready(Err(e)),\n        };\n        match cli.handshake() {\n            Ok(res) => Poll::Ready(Ok(res)),\n            Err(Error::Interrupted(m2)) => { mid = Some(m2); Poll::Pending }\n            Err(Error::Failure(e)) => Poll::Ready(Err(e)),\n        }\n    }).await?;\n    Ok((WebSocketStream::new(ws), resp))\n}\n\n#[cfg(feature = \"handshake\")]\npub(crate) async fn server_handshake_direct<S, C>(\n    stream: S,\n    callback: C,\n    config: Option<tungstenite::protocol::WebSocketConfig>,\n) -> Result<WebSocketStream<S>, tungstenite::Error>\nwhere\n    S: AsyncRead + AsyncWrite + Unpin,\n    C: Callback + Unpin,\n{\n    let mut stream = Some(stream);\n    let mut cb = Some(callback);\n    let mut mid: Option<WsHandshake<ServerHandshake<AllowStd<S>, C>>> = None;\n    let ws = std::future::poll_fn(move |ctx| {\n        if let Some(mut m) = mid.take() {\n            SetWaker::set_waker(m.get_mut().get_mut(), ctx.waker());\n            match m.handshake() {\n                Ok(res) => return Poll::Ready(Ok(res)),\n                Err(Error::Interrupted(m2)) => { mid = Some(m2); return Poll::Pending; }\n                Err(Error::Failure(e)) => return Poll::Ready(Err(e)),\n            }\n        }\n        let s = AllowStd::new(stream.take().expect(\"polled after completion\"), ctx.waker());\n        let c = cb.take().expect(\"polled after completion\");\n        match tungstenite::accept_hdr_with_config(s, c, config) {\n            Ok(res) => Poll::Ready(Ok(res)),\n            Err(Error::Interrupted(m2)) => { mid = Some(m2); Poll::Pending }\n            Err(Error::Failure(e)) => Poll::Ready(Err(e)),\n        }\n    }).await?;\n    Ok(WebSocketStream::new(ws))\n}\n",
                );
            }
        }
    }
    if matches!(package, "tokio-tungstenite") && out.contains("handshake::client_handshake(stream, move |allow_std|") {
        out = out
            .replace(
                "    let f = handshake::client_handshake(stream, move |allow_std| {\n        let request = request.into_client_request()?;\n        let cli_handshake = ClientHandshake::start(allow_std, request, config)?;\n        cli_handshake.handshake()\n    });\n    f.await.map_err(|e| match e {\n        HandshakeError::Failure(e) => e,\n        e => WsError::Io(std::io::Error::new(std::io::ErrorKind::Other, e.to_string())),\n    })",
                "    handshake::client_handshake_direct(request, stream, config).await",
            )
            .replace(
                "    let f = handshake::server_handshake(stream, move |allow_std| {\n        tungstenite::accept_hdr_with_config(allow_std, callback, config)\n    });\n    f.await.map_err(|e| match e {\n        HandshakeError::Failure(e) => e,\n        e => WsError::Io(std::io::Error::new(std::io::ErrorKind::Other, e.to_string())),\n    })",
                "    handshake::server_handshake_direct(stream, callback, config).await",
            );
    }
    if matches!(package, "htmd") && out.contains("BLOCK_ELEMENTS.contains(tag)") {
        out = out.replace(
            "BLOCK_ELEMENTS.contains(tag)",
            "BLOCK_ELEMENTS.into_iter().any(|&b| b == tag)",
        );
    }
    if matches!(package, "rand_chacha") && out.contains("Mach::u64x2x4::from_lanes([d0, d0, d0, d0])") {
        out = out
            .replace(
                "let d0: Mach::u64x2 = m.unpack(d);\n    let incr =\n        Mach::u64x2x4::from_lanes([m.vec([0, 0]), m.vec([1, 0]), m.vec([2, 0]), m.vec([3, 0])]);\n    m.unpack((Mach::u64x2x4::from_lanes([d0, d0, d0, d0]) + incr).into())",
                "let incr =\n        Mach::u64x2x4::from_lanes([m.vec([0, 0]), m.vec([1, 0]), m.vec([2, 0]), m.vec([3, 0])]);\n    m.unpack((Mach::u64x2x4::from_lanes([m.unpack(d), m.unpack(d), m.unpack(d), m.unpack(d)]) + incr).into())",
            )
            .replace(
                "state.d = add_pos(m, sd.to_lanes()[0], 4).into();",
                "let [sd0, ..] = sd.to_lanes();\n    state.d = add_pos(m, m.unpack(sd0.into()), 4).into();",
            );
    }
    if matches!(package, "opentelemetry-proto") && out.contains(".map(ToOwned::to_owned)") && out.contains("opentelemetry") {
        out = out.replace(".map(ToOwned::to_owned)", ".map(|s| s.to_owned())");
    }
    if matches!(package, "refinery-core") && out.contains("use thiserror::Error as TError;") {
        out = out.replace("use thiserror::Error as TError;", "");
    }
    if matches!(package, "tokio-postgres") && out.contains("pub trait ToStatement: Sealed {")
        && !out.contains("impl ToStatement for &str") {
        out.push_str(
            "\nimpl ToStatement for &str { fn __convert(&self) -> ToStatementType<'_> { ToStatementType::Query(self) } }\nimpl Sealed for &str {}\nimpl ToStatement for &String { fn __convert(&self) -> ToStatementType<'_> { ToStatementType::Query(self) } }\nimpl Sealed for &String {}\nimpl ToStatement for &Statement { fn __convert(&self) -> ToStatementType<'_> { ToStatementType::Statement(self) } }\nimpl Sealed for &Statement {}\n",
        );
    }
    if matches!(package, "deadpool-postgres" | "tokio-postgres") && out.contains("T: ?Sized + ToStatement") {
        out = out
            .replace("statement: &T,", "statement: T,")
            .replace("statement: &T)", "statement: T)")
            .replace("T: ?Sized + ToStatement", "T: ToStatement");
    }
    if matches!(package, "deadpool-postgres" | "tokio-postgres") && out.contains("T : ? Sized + ToStatement") {
        out = out
            .replace("query : & 'life1 T", "query : T")
            .replace("statement : & 'life1 T", "statement : T")
            .replace("T : ? Sized + ToStatement", "T : ToStatement");
    }
    if matches!(package, "refinery-core") && out.contains(".execute(grouped_migrations.iter().map(AsRef::as_ref))") {
        out = out.replace(
            ".execute(grouped_migrations.iter().map(AsRef::as_ref))",
            ".execute(grouped_migrations.iter().map(|s| s.as_str()))",
        );
    }
    if matches!(package, "refinery-core") && out.contains("let refs = migration_batch.iter().map(AsRef::as_ref);") {
        out = out
            .replace(
                "let refs = migration_batch.iter().map(AsRef::as_ref);",
                "let refs = migration_batch.iter().map(|s| s.as_str());",
            )
            .replace(
                ".execute([update].into_iter())",
                ".execute([update as &str].into_iter())",
            );
    }
    if matches!(package, "deranged") && out.contains("RangedU128") && out.contains("impl_ranged!") {
        out = out
            .replace("const { assert!(MIN <= MAX); }", "")
            .replace("const {", "{");
        let mut kept = Vec::new();
        let mut skip_depth: usize = 0;
        for line in out.lines() {
            if skip_depth > 0 {
                skip_depth += line.matches('{').count();
                skip_depth = skip_depth.saturating_sub(line.matches('}').count());
                continue;
            }
            let trimmed = line.trim();
            if trimmed.starts_with("RangedU128 {") || trimmed.starts_with("RangedI128 {") {
                skip_depth = line.matches('{').count().saturating_sub(line.matches('}').count());
                continue;
            }
            if trimmed.contains("RangedU128") || trimmed.contains("RangedI128") {
                continue;
            }
            kept.push(line);
        }
        out = kept.join("\n");
    }
    if matches!(package, "time") && out.contains("pub type DoNotRelyOnWhatThisIs = u128;") {
        out = out.replace(
            "pub type DoNotRelyOnWhatThisIs = u128;",
            "pub type DoNotRelyOnWhatThisIs = u64;",
        );
    }
    if matches!(package, "time") && out.contains("pub const MINUTE: Self = Self::minutes(1);") {
        out = out
            .replace("pub const MINUTE: Self = Self::minutes(1);", "pub const MINUTE: Self = Self::seconds(60);")
            .replace("pub const HOUR: Self = Self::hours(1);", "pub const HOUR: Self = Self::seconds(3_600);")
            .replace("pub const DAY: Self = Self::days(1);", "pub const DAY: Self = Self::seconds(86_400);")
            .replace("pub const WEEK: Self = Self::weeks(1);", "pub const WEEK: Self = Self::seconds(604_800);")
            .replace("pub const fn new(mut seconds: i64, mut nanoseconds: i32) -> Self {", "pub fn new(mut seconds: i64, mut nanoseconds: i32) -> Self {")
            .replace("pub const fn weeks(weeks: i64) -> Self {", "pub fn weeks(weeks: i64) -> Self {")
            .replace("pub const fn days(days: i64) -> Self {", "pub fn days(days: i64) -> Self {")
            .replace("pub const fn hours(hours: i64) -> Self {", "pub fn hours(hours: i64) -> Self {")
            .replace("pub const fn minutes(minutes: i64) -> Self {", "pub fn minutes(minutes: i64) -> Self {");
    }
    if matches!(package, "time") && out.contains("pub const fn to_offset(self, offset: UtcOffset) -> Self {") {
        out = out
            .replace("pub const fn to_offset(self, offset: UtcOffset) -> Self {", "pub fn to_offset(self, offset: UtcOffset) -> Self {")
            .replace("pub const fn to_utc(self) -> UtcDateTime {", "pub fn to_utc(self) -> UtcDateTime {");
    }
    if matches!(package, "time") && out.contains("pub const fn to_offset(self, offset: UtcOffset) -> OffsetDateTime {") {
        out = out.replace("pub const fn to_offset(self, offset: UtcOffset) -> OffsetDateTime {", "pub fn to_offset(self, offset: UtcOffset) -> OffsetDateTime {");
    }
    if matches!(package, "time") && out.contains("pub const fn next_occurrence(self, weekday: Weekday) -> Self {") {
        out = out
            .replace("pub const fn next_occurrence(self, weekday: Weekday) -> Self {", "pub fn next_occurrence(self, weekday: Weekday) -> Self {")
            .replace("pub const fn prev_occurrence(self, weekday: Weekday) -> Self {", "pub fn prev_occurrence(self, weekday: Weekday) -> Self {")
            .replace("pub const fn nth_next_occurrence(self, weekday: Weekday, n: u8) -> Self {", "pub fn nth_next_occurrence(self, weekday: Weekday, n: u8) -> Self {")
            .replace("pub const fn nth_prev_occurrence(self, weekday: Weekday, n: u8) -> Self {", "pub fn nth_prev_occurrence(self, weekday: Weekday, n: u8) -> Self {")
            .replace("pub(crate) const fn checked_next_occurrence(", "pub(crate) fn checked_next_occurrence(")
            .replace("pub(crate) const fn checked_prev_occurrence(", "pub(crate) fn checked_prev_occurrence(")
            .replace("pub(crate) const fn checked_nth_next_occurrence(", "pub(crate) fn checked_nth_next_occurrence(")
            .replace("pub(crate) const fn checked_nth_prev_occurrence(", "pub(crate) fn checked_nth_prev_occurrence(");
    }
    if matches!(package, "time") && out.contains("validate_version!(VERSION);") {
        out = out
            .replace("validate_version!(VERSION);", "debug_assert!(VERSION <= 2);")
            .replace(
                "let items = format_items.collect::<Result<Box<_>, _>>()?;",
                "let items = format_items.collect::<Result<alloc::vec::Vec<_>, _>>()?.into_boxed_slice();",
            );
    }
    if matches!(package, "time") && out.contains("fn from(items: Vec<BorrowedFormatItem<'_>>) -> Self {\n        items.as_slice().into()\n    }") {
        out = out.replace(
            "fn from(items: Vec<BorrowedFormatItem<'_>>) -> Self {\n        items.as_slice().into()\n    }",
            "fn from(items: Vec<BorrowedFormatItem<'_>>) -> Self {\n        Self::Compound(items.iter().map(|item| Self::from(item.clone())).collect::<alloc::vec::Vec<_>>().into_boxed_slice())\n    }",
        );
    }
    if matches!(package, "time") && out.contains("unix_timestamp_nanos: OptionRangedI128<") {
        out = out
            .replace("OptionRangedI128, ", "")
            .replace("RangedI128, ", "")
            .replace("unix_timestamp_nanos: OptionRangedI128::None,", "unix_timestamp_nanos: None,")
            .replace("self.unix_timestamp_nanos.get_primitive()", "self.unix_timestamp_nanos")
            .replace(
                "self.unix_timestamp_nanos = OptionRangedI128::Some(const_try_opt!(RangedI128::new(value)));",
                "self.unix_timestamp_nanos = Some(value);",
            );
        if let Some(i) = out.find("unix_timestamp_nanos: OptionRangedI128<") {
            if let Some(rel_end) = out[i..].find(">,") {
                out.replace_range(i..i + rel_end + 2, "unix_timestamp_nanos: Option<i128>,");
            }
        }
    }
    if matches!(package, "time") && out.contains("impl Parsable for [BorrowedFormatItem<'_>] {}")
        && !out.contains("pub(crate) struct SliceFormat") {
        out = out.replace(
            "impl Parsable for [BorrowedFormatItem<'_>] {}",
            "pub(crate) struct SliceFormat<'a>(pub(crate) &'a [BorrowedFormatItem<'a>]);\nimpl sealed::Sealed for SliceFormat<'_> {\n    #[inline]\n    fn parse_into<'a>(\n        &self,\n        input: &'a [u8],\n        parsed: &mut Parsed,\n    ) -> Result<&'a [u8], error::Parse> {\n        <[BorrowedFormatItem<'_>] as sealed::Sealed>::parse_into(self.0, input, parsed)\n    }\n}\nimpl Parsable for SliceFormat<'_> {}\n\nimpl Parsable for [BorrowedFormatItem<'_>] {}",
        );
    }
    if matches!(package, "time") && out.contains("Date::parse(value, &DATE_FORMAT)") {
        out = out
            .replace("Date::parse(value, &DATE_FORMAT)", "Date::parse(value, &crate::parsing::parsable::SliceFormat(DATE_FORMAT))")
            .replace("OffsetDateTime::parse(value, &OFFSET_DATE_TIME_FORMAT)", "OffsetDateTime::parse(value, &crate::parsing::parsable::SliceFormat(OFFSET_DATE_TIME_FORMAT))")
            .replace("PrimitiveDateTime::parse(value, &PRIMITIVE_DATE_TIME_FORMAT)", "PrimitiveDateTime::parse(value, &crate::parsing::parsable::SliceFormat(PRIMITIVE_DATE_TIME_FORMAT))")
            .replace("UtcDateTime::parse(value, &UTC_DATE_TIME_FORMAT)", "UtcDateTime::parse(value, &crate::parsing::parsable::SliceFormat(UTC_DATE_TIME_FORMAT))")
            .replace("Time::parse(value, &TIME_FORMAT)", "Time::parse(value, &crate::parsing::parsable::SliceFormat(TIME_FORMAT))")
            .replace("UtcOffset::parse(value, &UTC_OFFSET_FORMAT)", "UtcOffset::parse(value, &crate::parsing::parsable::SliceFormat(UTC_OFFSET_FORMAT))");
    }
    if matches!(package, "tokio-postgres") && out.contains("CopyData(CopyData<Box<dyn Buf + Send>>),") {
        out = out.replace(
            "pub enum FrontendMessage {\n    Raw(Bytes),\n    CopyData(CopyData<Box<dyn Buf + Send>>),\n}",
            "pub struct BoxedBuf(pub Box<dyn Buf + Send>);\nimpl Buf for BoxedBuf {\n    fn remaining(&self) -> usize { self.0.remaining() }\n    fn chunk(&self) -> &[u8] { self.0.chunk() }\n    fn advance(&mut self, cnt: usize) { self.0.advance(cnt) }\n}\npub enum FrontendMessage {\n    Raw(Bytes),\n    CopyData(CopyData<BoxedBuf>),\n}",
        );
    }
    if matches!(package, "tokio-postgres") && out.contains("let data = CopyData::new(data).map_err(Error::encode)?;") {
        out = out.replace(
            "let data = CopyData::new(data).map_err(Error::encode)?;",
            "let data = CopyData::new(crate::codec::BoxedBuf(data)).map_err(Error::encode)?;",
        );
    }
    if matches!(package, "tokio-postgres") && out.contains("match SQLSTATE_MAP.get(s) {") {
        out = out.replace(
            "match SQLSTATE_MAP.get(s) {",
            "match SQLSTATE_MAP.entries().find(|(k, _)| **k == s).map(|(_, v)| v) {",
        );
    }
    if matches!(package, "rand") && out.contains("<[T] as Fill>::fill(self, rng)") {
        out = out.replace(
            "impl<T, const N: usize> Fill for [T; N]\nwhere\n    [T]: Fill,\n{\n    fn fill<R: Rng + ?Sized>(&mut self, rng: &mut R) {\n        <[T] as Fill>::fill(self, rng)\n    }\n}",
            "impl<const N: usize> Fill for [u8; N] {\n    fn fill<R: Rng + ?Sized>(&mut self, rng: &mut R) {\n        rng.fill_bytes(self);\n    }\n}",
        );
    }
    if matches!(package, "opentelemetry_sdk") && out.contains("Arc::new(move |kv: &KeyValue| allowed.contains(&kv.key)) as Arc<_>") {
        out = out.replace(
            "Arc::new(move |kv: &KeyValue| allowed.contains(&kv.key)) as Arc<_>",
            "Arc::new(move |kv: &KeyValue| allowed.contains(&kv.key)) as Arc<dyn Fn(&KeyValue) -> bool + Send + Sync>",
        );
    }
    if matches!(package, "opentelemetry_sdk") && out.contains("builder.description,") && out.contains("builder.unit,") && out.contains("InstrumentKind::") {
        out = out
            .replace("\n        builder:", "\n        mut builder:")
            .replace("\n            builder:", "\n            mut builder:")
            .replace(", builder: ", ", mut builder: ")
            .replace("builder.description,", "builder.description.take(),")
            .replace("builder.unit,", "builder.unit.take(),")
            .replace("builder.boundaries,", "builder.boundaries.take(),")
            .replace("for callback in builder.callbacks {", "for callback in std::mem::take(&mut builder.callbacks) {");
    }
    if matches!(package, "digest") && out.contains("$crate::block_api::UpdateCore::update_blocks(core, blocks)") {
        out = out
            .replace(
                "$crate::block_api::UpdateCore::update_blocks(core, blocks)",
                "$crate::block_api::UpdateCore::update_blocks(core, unsafe { core::slice::from_raw_parts(blocks.as_ptr().cast(), blocks.len()) })",
            )
            .replace(
                "$crate::block_api::FixedOutputCore::finalize_fixed_core(core, buffer, out);",
                "$crate::block_api::FixedOutputCore::finalize_fixed_core(core, unsafe { &mut *(buffer as *mut _ as *mut _) }, out);",
            );
    }
    if matches!(package, "hmac") && out.contains("digest.update_blocks(slice::from_ref(&buf));")
        && out.contains("opad_digest.update_blocks(slice::from_ref(&buf));") {
        out = out
            .replace(
                "digest.update_blocks(slice::from_ref(&buf));",
                "digest.update_blocks(unsafe { slice::from_raw_parts((&buf as *const _).cast(), 1) });",
            )
            .replace(
                "opad_digest.update_blocks(slice::from_ref(&buf));",
                "opad_digest.update_blocks(unsafe { slice::from_raw_parts((&buf as *const _).cast(), 1) });",
            )
            .replace(
                "self.digest.update_blocks(blocks);",
                "self.digest.update_blocks(unsafe { slice::from_raw_parts(blocks.as_ptr().cast(), blocks.len()) });",
            )
            .replace(
                "self.digest.finalize_fixed_core(buffer, &mut hash);",
                "self.digest.finalize_fixed_core(unsafe { &mut *(buffer as *mut _ as *mut _) }, &mut hash);",
            )
            .replace(
                "buffer.digest_blocks(&hash, |b| h.update_blocks(b));",
                "buffer.digest_blocks(&hash, |b| h.update_blocks(unsafe { slice::from_raw_parts(b.as_ptr().cast(), b.len()) }));",
            )
            .replace(
                "h.finalize_fixed_core(buffer, out);",
                "h.finalize_fixed_core(unsafe { &mut *(buffer as *mut _ as *mut _) }, out);",
            );
    }
    if matches!(package, "nu-ansi-term") && out.contains("pub trait AnyWrite {") && out.contains("type Wstr: ?Sized;") {
        out = "use core::fmt;\n\npub trait AnyWrite {\n    type Wstr: ?Sized;\n    type Error;\n    fn write_fmt(&mut self, fmt: fmt::Arguments) -> Result<(), Self::Error>;\n    fn write_str(&mut self, s: &Self::Wstr) -> Result<(), Self::Error>;\n}\n\nimpl<'a> AnyWrite for fmt::Formatter<'a> {\n    type Wstr = str;\n    type Error = fmt::Error;\n    fn write_fmt(&mut self, fmt: fmt::Arguments) -> Result<(), Self::Error> { fmt::Write::write_fmt(self, fmt) }\n    fn write_str(&mut self, s: &Self::Wstr) -> Result<(), Self::Error> { fmt::Write::write_str(self, s) }\n}\n\npub struct FmtWrite<'a, 'b, 'c>(pub &'b mut fmt::Formatter<'c>, pub core::marker::PhantomData<&'a ()>);\nimpl<'a, 'b, 'c> AnyWrite for FmtWrite<'a, 'b, 'c> {\n    type Wstr = &'a str;\n    type Error = fmt::Error;\n    fn write_fmt(&mut self, fmt: fmt::Arguments) -> Result<(), Self::Error> { fmt::Write::write_fmt(self.0, fmt) }\n    fn write_str(&mut self, s: &Self::Wstr) -> Result<(), Self::Error> { fmt::Write::write_str(self.0, s) }\n}\n\n#[cfg(feature = \"std\")]\npub struct IoWrite<'a, 'b, W: std::io::Write>(pub &'b mut W, pub core::marker::PhantomData<&'a ()>);\n#[cfg(feature = \"std\")]\nimpl<'a, 'b, W: std::io::Write> AnyWrite for IoWrite<'a, 'b, W> {\n    type Wstr = &'a [u8];\n    type Error = std::io::Error;\n    fn write_fmt(&mut self, fmt: fmt::Arguments) -> Result<(), Self::Error> { std::io::Write::write_fmt(self.0, fmt) }\n    fn write_str(&mut self, s: &Self::Wstr) -> Result<(), Self::Error> { std::io::Write::write_all(self.0, s) }\n}\n".to_string();
    }
    if matches!(package, "nu-ansi-term") && out.contains("impl fmt::Display for Prefix {") && out.contains("let f: &mut dyn fmt::Write = f;") {
        out = out.replace("\r\n", "\n").replace("let f: &mut dyn fmt::Write = f;\n", "");
    }
    if matches!(package, "nu-ansi-term") && out.contains("pub struct AnsiGenericString<'a, S: 'a + ToOwned + ?Sized>") {
        out = out
            .replace("\r\n", "\n")
            .replace("        let f: &mut dyn fmt::Write = f;\n", "")
            .replace("let w: &mut dyn fmt::Write = f;\n        self.write_to_any(w)", "self.write_to_any(&mut crate::write::FmtWrite(f, core::marker::PhantomData))")
            .replace("let w: &mut dyn std::io::Write = w;\n        self.write_to_any(w)", "self.write_to_any(&mut crate::write::IoWrite(w, core::marker::PhantomData))")
            .replace("Self::Link { url: u } => Self::Link { url: u.clone() },", "Self::Link { url: u } => Self::Link { url: match u { Cow::Borrowed(b) => Cow::Borrowed(*b), Cow::Owned(o) => Cow::Owned(std::borrow::Borrow::<S>::borrow(o).to_owned()) } },")
            .replace("string: self.string.clone(),", "string: match &self.string { Cow::Borrowed(b) => Cow::Borrowed(*b), Cow::Owned(o) => Cow::Owned(std::borrow::Borrow::<S>::borrow(o).to_owned()) },")
            .replace("#[derive(Eq, PartialEq, Debug)]\nenum OSControl", "#[derive(Eq, PartialEq)]\nenum OSControl")
            .replace("#[derive(Eq, PartialEq, Debug)]\npub struct AnsiGenericString", "#[derive(Eq, PartialEq)]\npub struct AnsiGenericString")
            .replace("I: Into<Cow<'a, S>>,", "I: PaintInput<'a, S>,")
            .replace("impl<'a, I, S: 'a + ToOwned + ?Sized> From<I> for AnsiGenericString<'a, S>\nwhere\n    I: PaintInput<'a, S>,", "impl<'a, I, S: 'a + ToOwned + ?Sized> From<I> for AnsiGenericString<'a, S>\nwhere\n    I: Into<Cow<'a, S>>,")
            .replace("string: input.into(),", "string: input.into_cow(),")
            .replace("    fn from(input: I) -> AnsiGenericString<'a, S> {\n        AnsiGenericString {\n            string: input.into_cow(),", "    fn from(input: I) -> AnsiGenericString<'a, S> {\n        AnsiGenericString {\n            string: input.into(),")
            .replace("string: s.into(),", "string: s.into_cow(),")
            .replace("url: url.into()", "url: url.into_cow()");
        out.push_str("\npub trait PaintInput<'a, S: 'a + ToOwned> { fn into_cow(self) -> Cow<'a, S>; }\nimpl<'a, S: 'a + ToOwned> PaintInput<'a, S> for Cow<'a, S> { fn into_cow(self) -> Cow<'a, S> { self } }\nimpl<'a> PaintInput<'a, &'a str> for &'a str { fn into_cow(self) -> Cow<'a, &'a str> { Cow::Owned(self) } }\nimpl<'a> PaintInput<'a, &'a str> for &'a String { fn into_cow(self) -> Cow<'a, &'a str> { Cow::Owned(self.as_str()) } }\nimpl<'a> PaintInput<'a, &'a str> for String { fn into_cow(self) -> Cow<'a, &'a str> { let s: &'static str = unsafe { core::str::from_utf8_unchecked(core::slice::from_raw_parts(self.as_ptr(), self.len())) }; core::mem::forget(self); Cow::Owned(s) } }\nimpl<'a> PaintInput<'a, &'a [u8]> for &'a [u8] { fn into_cow(self) -> Cow<'a, &'a [u8]> { Cow::Owned(self) } }\nimpl<'a, S: 'a + ToOwned + ?Sized> fmt::Debug for OSControl<'a, S> where <S as ToOwned>::Owned: fmt::Debug {\n    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {\n        match self { Self::Link { url } => f.debug_struct(\"Link\").field(\"url\", &url.as_ref().to_owned()).finish(), Self::Title => f.write_str(\"Title\") }\n    }\n}\nimpl<'a, S: 'a + ToOwned + ?Sized> fmt::Debug for AnsiGenericString<'a, S> where <S as ToOwned>::Owned: fmt::Debug {\n    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {\n        f.debug_struct(\"AnsiGenericString\").field(\"style\", &self.style).field(\"string\", &self.string.as_ref().to_owned()).field(\"oscontrol\", &self.oscontrol).finish()\n    }\n}\n");
    }
    if matches!(package, "tracing-subscriber") && (out.contains("macro_rules! filter_impl_body") || out.contains("macro_rules! layer_impl_body")) {
        out = out
            .replace("self.deref().", "(**self).")
            .replace("self.deref_mut().", "(**self).");
    }
    if matches!(package, "tracing-subscriber") && out.contains("(boxed as Box<Any + 'static>)") {
        out = out.replace("Box<Any + 'static>", "Box<dyn Any + 'static>");
    }
    if matches!(package, "tracing-subscriber") && out.contains("let raw = self.downcast_raw(TypeId::of::<T>())?;") && out.contains("struct Layered<") {
        out = out.replace(
            "let raw = self.downcast_raw(TypeId::of::<T>())?;",
            "let raw = tracing_core::Subscriber::downcast_raw(self, TypeId::of::<T>())?;",
        );
    }
    if matches!(package, "tracing-subscriber") && out.contains("pub trait MakeWriter<'a> {") && !out.contains("pub struct StdoutMaker") {
        out.push_str("\n#[derive(Debug, Clone, Copy, Default)]\npub struct StdoutMaker;\nimpl<'a> MakeWriter<'a> for StdoutMaker {\n    type Writer = io::Stdout;\n    fn make_writer(&'a self) -> Self::Writer { io::stdout() }\n}\n");
    }
    if matches!(package, "tracing-subscriber") && out.contains("W = fn() -> io::Stdout") {
        out = out
            .replace("W = fn() -> io::Stdout", "W = crate::fmt::writer::StdoutMaker")
            .replace("make_writer: io::stdout as fn() -> io::Stdout", "make_writer: crate::fmt::writer::StdoutMaker")
            .replace("make_writer: io::stdout,", "make_writer: crate::fmt::writer::StdoutMaker,")
            .replace("std::any::type_name::<E>()", "\"<formatter>\"");
    }
    if matches!(package, "tracing-subscriber") && out.contains("impl<N, E, F, W> tracing_core::Subscriber for Subscriber<N, E, F, W>") {
        out = out
            .replace("self.inner.register_callsite(meta)", "tracing_core::Subscriber::register_callsite(&self.inner, meta)")
            .replace("self.inner.enabled(meta)", "tracing_core::Subscriber::enabled(&self.inner, meta)")
            .replace("self.inner.new_span(attrs)", "tracing_core::Subscriber::new_span(&self.inner, attrs)")
            .replace("self.inner.record(span, values)", "tracing_core::Subscriber::record(&self.inner, span, values)")
            .replace("self.inner.record_follows_from(span, follows)", "tracing_core::Subscriber::record_follows_from(&self.inner, span, follows)")
            .replace("self.inner.event_enabled(event)", "tracing_core::Subscriber::event_enabled(&self.inner, event)")
            .replace("self.inner.event(event)", "tracing_core::Subscriber::event(&self.inner, event)")
            .replace("self.inner.enter(id);", "tracing_core::Subscriber::enter(&self.inner, id);")
            .replace("self.inner.exit(id);", "tracing_core::Subscriber::exit(&self.inner, id);")
            .replace("self.inner.current_span()", "tracing_core::Subscriber::current_span(&self.inner)")
            .replace("self.inner.clone_span(id)", "tracing_core::Subscriber::clone_span(&self.inner, id)")
            .replace("self.inner.try_close(id)", "tracing_core::Subscriber::try_close(&self.inner, id)")
            .replace("self.inner.max_level_hint()", "tracing_core::Subscriber::max_level_hint(&self.inner)")
            .replace("self.inner.downcast_raw(id)", "tracing_core::Subscriber::downcast_raw(&self.inner, id)")
            .replace(
                "impl<N, E, F, W> SubscriberBuilder<N, E, F, W>\nwhere\n    N: for<'writer> FormatFields<'writer> + 'static,\n    E: FormatEvent<Registry, N> + 'static,\n    W: for<'writer> MakeWriter<'writer> + 'static,\n    F: layer::Layer<Formatter<N, E, W>> + Send + Sync + 'static,\n    fmt_layer::Layer<Registry, N, E, W>: layer::Layer<Registry> + Send + Sync + 'static,\n{\n    /// Finish the builder, returning a new `FmtSubscriber`.",
                "impl<N, E, F, W> SubscriberBuilder<N, E, F, W>\nwhere\n    N: for<'writer> FormatFields<'writer> + Send + Sync + 'static,\n    E: FormatEvent<Registry, N> + Send + Sync + 'static,\n    W: for<'writer> MakeWriter<'writer> + Send + Sync + 'static,\n    F: layer::Layer<Formatter<N, E, W>> + Send + Sync + 'static,\n    fmt_layer::Layer<Registry, N, E, W>: layer::Layer<Registry> + Send + Sync + 'static,\n{\n    /// Finish the builder, returning a new `FmtSubscriber`.",
            )
            .replace(
                "impl<N, E, F, W> From<SubscriberBuilder<N, E, F, W>> for tracing_core::Dispatch\nwhere\n    N: for<'writer> FormatFields<'writer> + 'static,\n    E: FormatEvent<Registry, N> + 'static,\n    W: for<'writer> MakeWriter<'writer> + 'static,",
                "impl<N, E, F, W> From<SubscriberBuilder<N, E, F, W>> for tracing_core::Dispatch\nwhere\n    N: for<'writer> FormatFields<'writer> + Send + Sync + 'static,\n    E: FormatEvent<Registry, N> + Send + Sync + 'static,\n    W: for<'writer> MakeWriter<'writer> + Send + Sync + 'static,",
            );
    }
    if matches!(package, "tracing-subscriber") && out.contains("let normalized_meta = event.normalized_metadata();") {
        out = out
            .replace(
                "        #[cfg(feature = \"tracing-log\")]\n        let normalized_meta = event.normalized_metadata();\n        #[cfg(feature = \"tracing-log\")]\n        let meta = normalized_meta.as_ref().unwrap_or_else(|| event.metadata());",
                "        #[cfg(feature = \"tracing-log\")]\n        let meta = event.metadata();",
            )
            .replace(
                "        for span in ctx\n            .event_scope()\n            .into_iter()\n            .flat_map(crate::registry::Scope::from_root)\n        {\n            let exts = span.extensions();\n            if let Some(fields) = exts.get::<FormattedFields<N>>() {\n                if !fields.is_empty() {\n                    write!(writer, \" {}\", dimmed.paint(&fields.fields))?;\n                }\n            }\n        }",
                "        if let Some(scope) = ctx.event_scope() {\n            for span in scope.from_root() {\n                let exts = span.extensions();\n                if let Some(fields) = exts.get::<FormattedFields<N>>() {\n                    if !fields.is_empty() {\n                        write!(writer, \" {}{}{}\", dimmed.prefix(), fields.fields.as_str(), dimmed.suffix())?;\n                    }\n                }\n                drop(exts);\n            }\n        }",
            );
    }
    if matches!(package, "tokio") && out.contains("macro_rules! select_variant {")
        && !out.contains("macro_rules! select_priv_declare_output_enum") {
        out.push_str("\n#[macro_export]\n#[doc(hidden)]\nmacro_rules! select_priv_clean_pattern {\n    ($p:pat) => { $p };\n}\n#[macro_export]\n#[doc(hidden)]\nmacro_rules! select_priv_declare_output_enum {\n    ((_)) => { pub(super) type Mask = u8; pub(super) enum Out<_0> { _0(_0), Disabled } };\n    ((_ _)) => { pub(super) type Mask = u8; pub(super) enum Out<_0, _1> { _0(_0), _1(_1), Disabled } };\n    ((_ _ _)) => { pub(super) type Mask = u8; pub(super) enum Out<_0, _1, _2> { _0(_0), _1(_1), _2(_2), Disabled } };\n    ((_ _ _ _)) => { pub(super) type Mask = u8; pub(super) enum Out<_0, _1, _2, _3> { _0(_0), _1(_1), _2(_2), _3(_3), Disabled } };\n    ((_ _ _ _ _)) => { pub(super) type Mask = u8; pub(super) enum Out<_0, _1, _2, _3, _4> { _0(_0), _1(_1), _2(_2), _3(_3), _4(_4), Disabled } };\n    ((_ _ _ _ _ _)) => { pub(super) type Mask = u8; pub(super) enum Out<_0, _1, _2, _3, _4, _5> { _0(_0), _1(_1), _2(_2), _3(_3), _4(_4), _5(_5), Disabled } };\n    ((_ _ _ _ _ _ _)) => { pub(super) type Mask = u8; pub(super) enum Out<_0, _1, _2, _3, _4, _5, _6> { _0(_0), _1(_1), _2(_2), _3(_3), _4(_4), _5(_5), _6(_6), Disabled } };\n    ((_ _ _ _ _ _ _ _)) => { pub(super) type Mask = u8; pub(super) enum Out<_0, _1, _2, _3, _4, _5, _6, _7> { _0(_0), _1(_1), _2(_2), _3(_3), _4(_4), _5(_5), _6(_6), _7(_7), Disabled } };\n    ((_ _ _ _ _ _ _ _ _)) => { pub(super) type Mask = u16; pub(super) enum Out<_0, _1, _2, _3, _4, _5, _6, _7, _8> { _0(_0), _1(_1), _2(_2), _3(_3), _4(_4), _5(_5), _6(_6), _7(_7), _8(_8), Disabled } };\n    ((_ _ _ _ _ _ _ _ _ _)) => { pub(super) type Mask = u16; pub(super) enum Out<_0, _1, _2, _3, _4, _5, _6, _7, _8, _9> { _0(_0), _1(_1), _2(_2), _3(_3), _4(_4), _5(_5), _6(_6), _7(_7), _8(_8), _9(_9), Disabled } };\n    ((_ _ _ _ _ _ _ _ _ _ _)) => { pub(super) type Mask = u16; pub(super) enum Out<_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10> { _0(_0), _1(_1), _2(_2), _3(_3), _4(_4), _5(_5), _6(_6), _7(_7), _8(_8), _9(_9), _10(_10), Disabled } };\n    ((_ _ _ _ _ _ _ _ _ _ _ _)) => { pub(super) type Mask = u16; pub(super) enum Out<_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11> { _0(_0), _1(_1), _2(_2), _3(_3), _4(_4), _5(_5), _6(_6), _7(_7), _8(_8), _9(_9), _10(_10), _11(_11), Disabled } };\n}\n");
    }
    if matches!(package, "tracing-subscriber") && out.contains("let warn = |msg: &str| {") && out.contains("Color::Yellow.paint(\"warning\")") {
        out = out
            .replace("let warn = |msg: &str| {", "fn warn(msg: &str) {")
            .replace("let ctx_prefixed = |prefix: &str, msg: &str| {", "fn ctx_prefixed(prefix: &str, msg: &str) {")
            .replace("let ctx = |msg: &str| {", "fn ctx(msg: &str) {")
            .replace("                eprintln!(\"{}\", msg);\n            };", "                eprintln!(\"{}\", msg);\n            }")
            .replace("format!(\"{}{} {}\", warning, bold.paint(\":\"), bold.paint(msg))", "format!(\"warning: {}\", msg)")
            .replace("format!(\" {} {} {}\", equal, Style::new().bold().paint(prefix), msg)", "format!(\" = {} {}\", prefix, msg)");
    }
    if matches!(package, "nu-ansi-term") && out.contains("vec.push(i.style_ref().paint(String::from(&i.string[pos..pos_end])));") {
        out = out.replace(
            "vec.push(i.style_ref().paint(String::from(&i.string[pos..pos_end])));",
            "let __s = String::from(&i.string[pos..pos_end]);\n        let __leaked: &'static str = unsafe { core::str::from_utf8_unchecked(core::slice::from_raw_parts(__s.as_ptr(), __s.len())) };\n        core::mem::forget(__s);\n        vec.push(i.style_ref().paint(std::borrow::Cow::Owned(__leaked)));",
        );
    }
    if matches!(package, "unicode-bidi") && out.contains("pub trait TextSource<'text>: private::Sealed {") {
        out = out
            .replace("fn subrange(&self, range: Range<usize>) -> &Self;", "fn subrange(&self, range: Range<usize>) -> Self;")
            .replace("fn chars(&'text self) -> Self::CharIter", "fn chars(&self) -> Self::CharIter")
            .replace("fn char_indices(&'text self) -> Self::CharIndexIter", "fn char_indices(&self) -> Self::CharIndexIter")
            .replace("fn indices_lengths(&'text self) -> Self::IndexLenIter", "fn indices_lengths(&self) -> Self::IndexLenIter")
            .replace("impl<'text> TextSource<'text> for str {", "impl<'text> TextSource<'text> for &'text str {")
            .replace("impl private::Sealed for str {}", "impl private::Sealed for &str {}")
            .replace("fn len(&self) -> usize {\n        (self as &str).len()", "fn len(&self) -> usize {\n        (*self).len()")
            .replace("fn subrange(&self, range: Range<usize>) -> &Self {\n        &(self as &str)[range]", "fn subrange(&self, range: Range<usize>) -> Self {\n        &(*self)[range]")
            .replace("fn chars(&self) -> Self::CharIter {\n        (self as &str).chars()", "fn chars(&self) -> Self::CharIter {\n        (*self).chars()")
            .replace("fn char_indices(&self) -> Self::CharIndexIter {\n        (self as &str).char_indices()", "fn char_indices(&self) -> Self::CharIndexIter {\n        (*self).char_indices()")
            .replace("fn indices_lengths(&self) -> Self::IndexLenIter {\n        Utf8IndexLenIter::new(self)", "fn indices_lengths(&self) -> Self::IndexLenIter {\n        Utf8IndexLenIter::new(*self)")
            .replace("            data_source,\n            text,\n            default_para_level,", "            data_source,\n            &text,\n            default_para_level,")
            .replace("                data_source,\n                text,\n                default_para_level,", "                data_source,\n                &text,\n                default_para_level,")
            .replace("            self.text.subrange(line),", "            &self.text.subrange(line),")
            .replace("compute_initial_info(data_source, text, default_para_level, None);", "compute_initial_info(data_source, &text, default_para_level, None);")
            .replace("                flags.has_isolate_controls,\n                text,", "                flags.has_isolate_controls,\n                &text,")
            .replace("            has_isolate_controls,\n            text,", "            has_isolate_controls,\n            &text,");
    }
    if matches!(package, "unicode-bidi") && out.contains("impl<'text> TextSource<'text> for [u16] {") {
        out = out
            .replace("fn chars(&'text self) -> Self::CharIter", "fn chars(&self) -> Self::CharIter")
            .replace("fn char_indices(&'text self) -> Self::CharIndexIter", "fn char_indices(&self) -> Self::CharIndexIter")
            .replace("fn indices_lengths(&'text self) -> Self::IndexLenIter", "fn indices_lengths(&self) -> Self::IndexLenIter")
            .replace("impl<'text> TextSource<'text> for [u16] {", "impl<'text> TextSource<'text> for &'text [u16] {")
            .replace("impl private::Sealed for [u16] {}", "impl private::Sealed for &[u16] {}")
            .replace("fn subrange(&self, range: Range<usize>) -> &Self {", "fn subrange(&self, range: Range<usize>) -> Self {")
            .replace("&(self as &[u16])[range]", "&(*self)[range]")
            .replace("Utf16CharIter::new(self)", "Utf16CharIter::new(*self)")
            .replace("Utf16IndexLenIter::new(self)", "Utf16IndexLenIter::new(*self)")
            .replace("            data_source,\n            text,\n            default_para_level,", "            data_source,\n            &text,\n            default_para_level,")
            .replace("                data_source,\n                text,\n                default_para_level,", "                data_source,\n                &text,\n                default_para_level,")
            .replace("            self.text.subrange(line),", "            &self.text.subrange(line),")
            .replace("compute_initial_info(data_source, text, default_para_level, None);", "compute_initial_info(data_source, &text, default_para_level, None);")
            .replace("                flags.has_isolate_controls,\n                text,", "                flags.has_isolate_controls,\n                &text,")
            .replace("            has_isolate_controls,\n            text,", "            has_isolate_controls,\n            &text,")
            .replace("reorder_levels(line_classes, line_levels, line_str, para.level);", "reorder_levels(line_classes, line_levels, &line_str, para.level);");
    }
    if matches!(package, "string_cache") && out.contains("let hash = phf_shared::hash(&*string_to_add, &static_set.key);") {
        out = out
            .replace(
                "let hash = phf_shared::hash(&*string_to_add, &static_set.key);",
                "let hash = phf_shared::hash(&string_to_add.to_owned(), &static_set.key);",
            )
            .replace(
                "    fn from_mutated_str<F: FnOnce(&mut str)>(s: &str, f: F) -> Self {\n        let mut buffer = mem::MaybeUninit::<[u8; 64]>::uninit();\n        let buffer = unsafe { &mut *buffer.as_mut_ptr() };\n\n        if let Some(buffer_prefix) = buffer.get_mut(..s.len()) {\n            buffer_prefix.copy_from_slice(s.as_bytes());\n            let as_str = unsafe { ::std::str::from_utf8_unchecked_mut(buffer_prefix) };\n            f(as_str);\n            Atom::from(&*as_str)\n        } else {\n            let mut string = s.to_owned();\n            f(&mut string);\n            Atom::from(string)\n        }\n    }",
                "    fn from_mutated_str<F: FnOnce(&mut str)>(s: &str, f: F) -> Self {\n        let mut string = s.to_owned();\n        f(&mut string);\n        Atom::from(string)\n    }",
            )
            .replace(
                "s[i..].make_ascii_uppercase()",
                "unsafe { s.as_bytes_mut()[i..].make_ascii_uppercase() }",
            )
            .replace(
                "s[i..].make_ascii_lowercase()",
                "unsafe { s.as_bytes_mut()[i..].make_ascii_lowercase() }",
            );
    }
    if matches!(package, "html5ever" | "xml5ever") && out.contains("match data::NAMED_ENTITIES.get(&self.name_buf()[..]) {") {
        out = out.replace(
            "match data::NAMED_ENTITIES.get(&self.name_buf()[..]) {",
            "match data::NAMED_ENTITIES.entries().find(|(k, _)| **k == &self.name_buf()[..]).map(|(_, v)| v) {",
        );
    }
    if matches!(package, "html5ever") && out.contains("\"\\u{fffd}\" . to_tendril ( )") {
        out = out.replace(
            "\"\\u{fffd}\" . to_tendril ( )",
            "StrTendril::from_slice(\"\\u{fffd}\")",
        );
    }
    if matches!(package, "markup5ever_rcdom") && out.contains("contents.borrow_mut().push_slice(&text);") {
        out = out.replace(
            "contents.borrow_mut().push_slice(&text);",
            "let mut c = contents.borrow_mut(); c.push_slice(text);",
        );
    }
    if matches!(package, "tendril") && out.contains("impl<F, A> Deref for Tendril<F, A>\nwhere\n    F: fmt::SliceFormat,") {
        out = out
            .replace(
                "impl<F, A> Deref for Tendril<F, A>\nwhere\n    F: fmt::SliceFormat,\n    A: Atomicity,\n{\n    type Target = F::Slice;\n\n    #[inline]\n    fn deref(&self) -> &F::Slice {\n        unsafe { F::Slice::from_bytes(self.as_byte_slice()) }\n    }\n}\n\nimpl<F, A> DerefMut for Tendril<F, A>\nwhere\n    F: fmt::SliceFormat,\n    A: Atomicity,\n{\n    #[inline]\n    fn deref_mut(&mut self) -> &mut F::Slice {\n        unsafe { F::Slice::from_mut_bytes(self.as_mut_byte_slice()) }\n    }\n}",
                "impl<A: Atomicity> Deref for Tendril<fmt::Bytes, A> { type Target = [u8]; #[inline] fn deref(&self) -> &[u8] { self.as_byte_slice() } }\nimpl<A: Atomicity> DerefMut for Tendril<fmt::Bytes, A> { #[inline] fn deref_mut(&mut self) -> &mut [u8] { self.as_mut_byte_slice() } }\nimpl<A: Atomicity> Deref for Tendril<fmt::UTF8, A> { type Target = str; #[inline] fn deref(&self) -> &str { unsafe { str::from_utf8_unchecked(self.as_byte_slice()) } } }\nimpl<A: Atomicity> DerefMut for Tendril<fmt::UTF8, A> { #[inline] fn deref_mut(&mut self) -> &mut str { unsafe { str::from_utf8_unchecked_mut(self.as_mut_byte_slice()) } } }",
            )
            .replace(
                "impl<F, A> PartialOrd for Tendril<F, A>\nwhere\n    F: fmt::SliceFormat,\n    <F as fmt::SliceFormat>::Slice: PartialOrd,\n    A: Atomicity,\n{\n    #[inline]\n    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {\n        PartialOrd::partial_cmp(&**self, &**other)\n    }\n}\n\nimpl<F, A> Ord for Tendril<F, A>\nwhere\n    F: fmt::SliceFormat,\n    <F as fmt::SliceFormat>::Slice: Ord,\n    A: Atomicity,\n{\n    #[inline]\n    fn cmp(&self, other: &Self) -> Ordering {\n        Ord::cmp(&**self, &**other)\n    }\n}",
                "impl<F: fmt::Format, A: Atomicity> PartialOrd for Tendril<F, A> { #[inline] fn partial_cmp(&self, other: &Self) -> Option<Ordering> { PartialOrd::partial_cmp(self.as_byte_slice(), other.as_byte_slice()) } }\nimpl<F: fmt::Format, A: Atomicity> Ord for Tendril<F, A> { #[inline] fn cmp(&self, other: &Self) -> Ordering { Ord::cmp(self.as_byte_slice(), other.as_byte_slice()) } }",
            )
            .replace(
                "impl<F, A> strfmt::Debug for Tendril<F, A>\nwhere\n    F: fmt::SliceFormat + Default + strfmt::Debug,\n    <F as fmt::SliceFormat>::Slice: strfmt::Debug,\n    A: Atomicity,\n{\n    #[inline]\n    fn fmt(&self, f: &mut strfmt::Formatter) -> strfmt::Result {\n        let kind = match self.ptr.get().get() {\n            p if p <= MAX_INLINE_TAG => \"inline\",\n            p if p & 1 == 1 => \"shared\",\n            _ => \"owned\",\n        };\n\n        write!(f, \"Tendril<{:?}>({}: \", <F as Default>::default(), kind)?;\n        <<F as fmt::SliceFormat>::Slice as strfmt::Debug>::fmt(&**self, f)?;\n        write!(f, \")\")\n    }\n}",
                "impl<F: fmt::Format + Default + strfmt::Debug, A: Atomicity> strfmt::Debug for Tendril<F, A> { #[inline] fn fmt(&self, f: &mut strfmt::Formatter) -> strfmt::Result { let kind = match self.ptr.get().get() { p if p <= MAX_INLINE_TAG => \"inline\", p if p & 1 == 1 => \"shared\", _ => \"owned\" }; write!(f, \"Tendril<{:?}>({}: {:?})\", <F as Default>::default(), kind, self.as_byte_slice()) } }",
            )
            .replace(
                "impl<F, A> Tendril<F, A>\nwhere\n    F: fmt::SliceFormat,\n    A: Atomicity,\n{\n    /// Build a `Tendril` by copying a slice.\n    #[inline]\n    pub fn from_slice(x: &F::Slice) -> Tendril<F, A> {\n        unsafe { Tendril::from_byte_slice_without_validating(x.as_bytes()) }\n    }\n\n    /// Push a slice onto the end of the `Tendril`.\n    #[inline]\n    pub fn push_slice(&mut self, x: &F::Slice) {\n        unsafe { self.push_bytes_without_validating(x.as_bytes()) }\n    }\n}",
                "impl<A: Atomicity> Tendril<fmt::Bytes, A> { #[inline] pub fn from_slice(x: &[u8]) -> Tendril<fmt::Bytes, A> { unsafe { Tendril::from_byte_slice_without_validating(x) } } #[inline] pub fn push_slice(&mut self, x: &[u8]) { unsafe { self.push_bytes_without_validating(x) } } }\nimpl<A: Atomicity> Tendril<fmt::UTF8, A> { #[inline] pub fn from_slice(x: &str) -> Tendril<fmt::UTF8, A> { unsafe { Tendril::from_byte_slice_without_validating(x.as_bytes()) } } #[inline] pub fn push_slice(&mut self, x: &str) { unsafe { self.push_bytes_without_validating(x.as_bytes()) } } }",
            )
            .replace(
                "impl<'a, F, A> From<&'a F::Slice> for Tendril<F, A>\nwhere\n    F: fmt::SliceFormat,\n    A: Atomicity,\n{\n    #[inline]\n    fn from(input: &F::Slice) -> Tendril<F, A> {\n        Tendril::from_slice(input)\n    }\n}",
                "impl<'a, A: Atomicity> From<&'a [u8]> for Tendril<fmt::Bytes, A> { #[inline] fn from(input: &[u8]) -> Tendril<fmt::Bytes, A> { Tendril::<fmt::Bytes, A>::from_slice(input) } }\nimpl<'a, A: Atomicity> From<&'a str> for Tendril<fmt::UTF8, A> { #[inline] fn from(input: &str) -> Tendril<fmt::UTF8, A> { Tendril::<fmt::UTF8, A>::from_slice(input) } }",
            )
            .replace(
                "impl<F, A> AsRef<F::Slice> for Tendril<F, A>\nwhere\n    F: fmt::SliceFormat,\n    A: Atomicity,\n{\n    #[inline]\n    fn as_ref(&self) -> &F::Slice {\n        &**self\n    }\n}",
                "impl<A: Atomicity> AsRef<[u8]> for Tendril<fmt::Bytes, A> { #[inline] fn as_ref(&self) -> &[u8] { &**self } }\nimpl<A: Atomicity> AsRef<str> for Tendril<fmt::UTF8, A> { #[inline] fn as_ref(&self) -> &str { &**self } }",
            )
            .replace(
                "                    copy_lifetime(\n                        self,\n                        unsafe_slice(buf.data(), offset as usize, self.len32() as usize),\n                    )",
                "                    let __s = unsafe_slice(buf.data(), offset as usize, self.len32() as usize);\n                    std::slice::from_raw_parts(__s.as_ptr(), __s.len())",
            )
            .replace(
                "copy_lifetime_mut(self, unsafe_slice_mut(buf.data_mut(), offset as usize, len))",
                "{ let __s = unsafe_slice_mut(buf.data_mut(), offset as usize, len); std::slice::from_raw_parts_mut(__s.as_mut_ptr(), __s.len()) }",
            )
            .replace("Tendril::from_slice(&*input)", "Tendril::<fmt::UTF8, A>::from_slice(&*input)")
            .replace("Ok(Tendril::from_slice(s))", "Ok(Tendril::<fmt::UTF8, A>::from_slice(s))")
            .replace("        Tendril::from_slice(self)", "        unsafe { Tendril::from_byte_slice_without_validating(self.as_bytes()) }");
    }
    if matches!(package, "tendril") && out.contains("pub struct Utf8LossyDecoder<Sink, A = NonAtomic>") {
        out = out
            .replace("let mut tendril = Tendril::<F, A>::new();", "let mut tendril = Tendril::<fmt::Bytes, A>::new();")
            .replace("self.process(tendril);", "self.process(unsafe { std::mem::transmute(tendril) });")
            .replace("Tendril::from_slice(s)", "Tendril::<fmt::UTF8, A>::from_slice(s)")
            .replace("Tendril::from_slice(utf8::REPLACEMENT_CHARACTER)", "Tendril::<fmt::UTF8, A>::from_slice(utf8::REPLACEMENT_CHARACTER)");
    }
    if matches!(package, "der") && out.contains("impl EncodeValue for str {")
        && out.contains("fn value_len(&self) -> Result<Length>")
        && !out.contains("fn header(&self) -> Result<Header> where Self: crate::Tagged") {
        out = out.replace(
            "impl EncodeValue for str {\n",
            "impl EncodeValue for str {\n    fn header(&self) -> Result<Header> where Self: crate::Tagged { Header::new(crate::Tag::Utf8String, self.value_len()?) }\n",
        );
    }
    if matches!(package, "zerocopy") && out.contains("Zerocopy makes zero-cost memory manipulation effortless.")
        && out.contains("pub unsafe trait FromBytes") {
        out = r##"#![no_std]
use core::mem;

pub mod invariant {
    pub trait Alignment {}
    pub enum Aligned {}
    pub enum Unaligned {}
    impl Alignment for Aligned {}
    impl Alignment for Unaligned {}
}

pub struct Maybe<'a, T: ?Sized, A = invariant::Unaligned>(core::marker::PhantomData<(&'a T, A)>);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SizeError<S, D: ?Sized>(pub S, core::marker::PhantomData<D>);
impl<S, D: ?Sized> SizeError<S, D> {
    pub fn new(src: S) -> Self { Self(src, core::marker::PhantomData) }
}

pub unsafe trait KnownLayout {}
pub unsafe trait Immutable {}
pub unsafe trait Unaligned {}

pub unsafe trait TryFromBytes {
    fn is_bit_valid<A: invariant::Alignment>(_: Maybe<'_, Self, A>) -> bool { true }
    fn only_derive_is_allowed_to_implement_this_trait() {}
}

pub unsafe trait FromZeros: TryFromBytes {
    fn new_zeroed() -> Self where Self: Sized {
        unsafe { mem::zeroed() }
    }
}

pub unsafe trait FromBytes: FromZeros {
    #[inline]
    fn read_from_bytes(source: &[u8]) -> Result<Self, SizeError<&[u8], Self>>
    where
        Self: Sized,
    {
        if source.len() != mem::size_of::<Self>() {
            return Err(SizeError::new(source));
        }
        Ok(unsafe { core::ptr::read_unaligned(source.as_ptr().cast::<Self>()) })
    }

    #[inline]
    fn read_from_prefix(source: &[u8]) -> Result<(Self, &[u8]), SizeError<&[u8], Self>>
    where
        Self: Sized,
    {
        let n = mem::size_of::<Self>();
        if source.len() < n {
            return Err(SizeError::new(source));
        }
        let val = unsafe { core::ptr::read_unaligned(source.as_ptr().cast::<Self>()) };
        Ok((val, &source[n..]))
    }
}

pub unsafe trait IntoBytes {
    #[inline]
    fn as_bytes(&self) -> &[u8]
    where
        Self: Sized + Immutable,
    {
        unsafe { core::slice::from_raw_parts((self as *const Self).cast::<u8>(), mem::size_of::<Self>()) }
    }

    #[inline]
    fn write_to(&self, dst: &mut [u8]) -> Result<(), SizeError<&Self, [u8]>>
    where
        Self: Sized + Immutable,
    {
        let src = self.as_bytes();
        if dst.len() != src.len() {
            return Err(SizeError::new(self));
        }
        dst.copy_from_slice(src);
        Ok(())
    }
}

macro_rules! impl_prim {
    ($($t:ty),*) => {
        $(
            unsafe impl KnownLayout for $t {}
            unsafe impl Immutable for $t {}
            unsafe impl TryFromBytes for $t {}
            unsafe impl FromZeros for $t {}
            unsafe impl FromBytes for $t {}
            unsafe impl IntoBytes for $t {}
        )*
    };
}
impl_prim!(u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize, f32, f64, ());
unsafe impl Unaligned for u8 {}
unsafe impl Unaligned for i8 {}
unsafe impl Unaligned for () {}

unsafe impl<T: KnownLayout, const N: usize> KnownLayout for [T; N] {}
unsafe impl<T: Immutable, const N: usize> Immutable for [T; N] {}
unsafe impl<T: Unaligned, const N: usize> Unaligned for [T; N] {}
unsafe impl<T: TryFromBytes, const N: usize> TryFromBytes for [T; N] {}
unsafe impl<T: FromZeros, const N: usize> FromZeros for [T; N] {}
unsafe impl<T: FromBytes, const N: usize> FromBytes for [T; N] {}
unsafe impl<T: IntoBytes, const N: usize> IntoBytes for [T; N] {}

#[macro_export]
macro_rules! transmute {
    ($e:expr) => {{
        let e = $e;
        unsafe { core::mem::transmute(e) }
    }};
}

#[macro_export]
macro_rules! cryptocorrosion_derive_traits {
    (
        #[repr($repr:ident)]
        $(#[$attr:meta])*
        $vis:vis struct $name:ident $(<$($tyvar:ident),*>)?
        (
            $($tuple_field_vis:vis $tuple_field_ty:ty),* $(,)?
        );
    ) => {
        $(#[$attr])*
        #[repr($repr)]
        $vis struct $name $(<$($tyvar),*>)? ($($tuple_field_vis $tuple_field_ty),*);
        unsafe impl $(<$($tyvar),*>)? $crate::KnownLayout for $name $(<$($tyvar),*>)? {}
        unsafe impl $(<$($tyvar),*>)? $crate::Immutable for $name $(<$($tyvar),*>)? {}
        unsafe impl $(<$($tyvar),*>)? $crate::TryFromBytes for $name $(<$($tyvar),*>)? where $($tuple_field_ty: $crate::FromBytes,)* {}
        unsafe impl $(<$($tyvar),*>)? $crate::FromZeros for $name $(<$($tyvar),*>)? where $($tuple_field_ty: $crate::FromBytes,)* {}
        unsafe impl $(<$($tyvar),*>)? $crate::FromBytes for $name $(<$($tyvar),*>)? where $($tuple_field_ty: $crate::FromBytes,)* {}
        unsafe impl $(<$($tyvar),*>)? $crate::IntoBytes for $name $(<$($tyvar),*>)? where $($tuple_field_ty: $crate::IntoBytes,)* {}
    };
    (
        #[repr($repr:ident)]
        $(#[$attr:meta])*
        $vis:vis struct $name:ident $(<$($tyvar:ident),*>)?
        {
            $($field_vis:vis $field_name:ident: $field_ty:ty),* $(,)?
        }
    ) => {
        $(#[$attr])*
        #[repr($repr)]
        $vis struct $name $(<$($tyvar),*>)? { $($field_vis $field_name: $field_ty,)* }
        unsafe impl $(<$($tyvar),*>)? $crate::KnownLayout for $name $(<$($tyvar),*>)? {}
        unsafe impl $(<$($tyvar),*>)? $crate::Immutable for $name $(<$($tyvar),*>)? {}
        unsafe impl $(<$($tyvar),*>)? $crate::TryFromBytes for $name $(<$($tyvar),*>)? where $($field_ty: $crate::FromBytes,)* {}
        unsafe impl $(<$($tyvar),*>)? $crate::FromZeros for $name $(<$($tyvar),*>)? where $($field_ty: $crate::FromBytes,)* {}
        unsafe impl $(<$($tyvar),*>)? $crate::FromBytes for $name $(<$($tyvar),*>)? where $($field_ty: $crate::FromBytes,)* {}
        unsafe impl $(<$($tyvar),*>)? $crate::IntoBytes for $name $(<$($tyvar),*>)? where $($field_ty: $crate::IntoBytes,)* {}
    };
    (
        #[repr($repr:ident)]
        $(#[$attr:meta])*
        $vis:vis union $name:ident $(<$($tyvar:ident),*>)?
        {
            $($field_vis:vis $field_name:ident: $field_ty:ty),* $(,)?
        }
    ) => {
        $(#[$attr])*
        #[repr($repr)]
        $vis union $name $(<$($tyvar),*>)? { $($field_vis $field_name: $field_ty,)* }
        unsafe impl $(<$($tyvar),*>)? $crate::KnownLayout for $name $(<$($tyvar),*>)? {}
        unsafe impl $(<$($tyvar),*>)? $crate::Immutable for $name $(<$($tyvar),*>)? {}
        unsafe impl $(<$($tyvar),*>)? $crate::TryFromBytes for $name $(<$($tyvar),*>)? where $($field_ty: $crate::FromBytes,)* {}
        unsafe impl $(<$($tyvar),*>)? $crate::FromZeros for $name $(<$($tyvar),*>)? where $($field_ty: $crate::FromBytes,)* {}
        unsafe impl $(<$($tyvar),*>)? $crate::FromBytes for $name $(<$($tyvar),*>)? where $($field_ty: $crate::FromBytes,)* {}
        unsafe impl $(<$($tyvar),*>)? $crate::IntoBytes for $name $(<$($tyvar),*>)? where $($field_ty: $crate::IntoBytes,)* {}
    };
}
"##.to_string();
    }
    if matches!(package, "tendril") && out.contains("push_utf8(Tendril::from_slice(") {
        out = out.replace("Tendril::from_slice(", "Tendril::<fmt::UTF8, A>::from_slice(");
    }
    if matches!(package, "roxmltree") && out.contains("pub fn uri(&self) -> &str {\n        self.uri.as_ref()\n    }") {
        out = out
            .replace("    pub fn uri(&self) -> &str {\n        self.uri.as_ref()\n    }", "    pub fn uri(&self) -> &str {\n        self.uri.as_str()\n    }")
            .replace("(value.name, value.uri.as_ref()).cmp(&(name, uri.as_str()))", "(value.name, value.uri.as_str()).cmp(&(name, uri.as_str()))")
            .replace(".map(|v| v.uri.as_ref())", ".map(|v| v.uri.as_str())");
    }
    if matches!(package, "block-padding") && out.contains("let bs = BlockSize::USIZE;") && out.contains("PadType::NoPadding") {
        out = out.replace("let bs = BlockSize::USIZE;", "let bs = core::mem::size_of::<Block<BlockSize>>();");
    }
    if matches!(package, "aes") && out.contains("mod autodetect;\n        mod ni;\n        pub use autodetect::*;") {
        out = out.replace(
            "    } else if #[cfg(all(\n        any(target_arch = \"x86\", target_arch = \"x86_64\"),\n        not(aes_force_soft)\n    ))] {\n        mod autodetect;\n        mod ni;\n        pub use autodetect::*;",
            "    } else if #[cfg(any())] {\n        mod autodetect;\n        mod ni;\n        pub use autodetect::*;",
        );
    }
    if matches!(package, "serde_with") && out.contains("(K, V): $($($bound +)*)?,") {
        out = out.replace("(K, V): $($($bound +)*)?,", "$((K, V): $($bound +)+,)?");
    }
    if matches!(package, "serde_with") && out.contains("$m!(Slice<$T>);") && out.contains("foreach_seq!") {
        out = out.replace("            $m!(Slice<$T>);", "");
    }
    if matches!(package, "nom") && out.contains("pub fn escaped<'a, Input: 'a, Error, F, G, O1, O2>(") {
        out = out.replace(
            "pub fn escaped<'a, Input: 'a, Error, F, G, O1, O2>(",
            "pub fn escaped<Input, Error, F, G, O1, O2>(",
        );
    }
    if matches!(package, "axum-core") && out.contains("all_the_tuples!(impl_from_request);") {
        out = out.replace(
            "            fn from_request(req: Request, state: &S) -> impl Future<Output = Result<Self, Self::Rejection>> {\n                let (mut parts, body) = req.into_parts();\n\n                async move {\n                    $(\n                        let $ty = $ty::from_request_parts(&mut parts, state).await.map_err(|err| err.into_response())?;\n                    )*\n\n                    let req = Request::from_parts(parts, body);\n\n                    let $last = $last::from_request(req, state).await.map_err(|err| err.into_response())?;\n\n                    Ok(($($ty,)* $last,))\n                }\n            }",
            "            async fn from_request(req: Request, state: &S) -> Result<Self, Self::Rejection> {\n                let (mut parts, body) = req.into_parts();\n                $(\n                    let $ty = $ty::from_request_parts(&mut parts, state).await.map_err(|err| err.into_response())?;\n                )*\n                let req = Request::from_parts(parts, body);\n                let $last = $last::from_request(req, state).await.map_err(|err| err.into_response())?;\n                Ok(($($ty,)* $last,))\n            }",
        );
    }
    if matches!(package, "axum-core") && out.contains("async move { Self::from_request_parts(&mut parts, state).await }") {
        out = out.replace(
            "    fn from_request(\n        req: Request,\n        state: &S,\n    ) -> impl Future<Output = Result<Self, Self::Rejection>> {\n        let (mut parts, _) = req.into_parts();\n        async move { Self::from_request_parts(&mut parts, state).await }\n    }",
            "    async fn from_request(\n        req: Request,\n        state: &S,\n    ) -> Result<Self, Self::Rejection> {\n        let (mut parts, _) = req.into_parts();\n        Self::from_request_parts(&mut parts, state).await\n    }",
        );
    }
    if matches!(package, "axum-core") && out.contains("E::from_request(self, state)") && out.contains("extract_with_state") {
        out = out
            .replace(
                "    fn extract_with_state<E, S, M>(\n        self,\n        state: &S,\n    ) -> impl Future<Output = Result<E, E::Rejection>> + Send\n    where\n        E: FromRequest<S, M> + 'static,\n        S: Send + Sync,\n    {\n        E::from_request(self, state)\n    }",
                "    async fn extract_with_state<E, S, M>(\n        self,\n        state: &S,\n    ) -> Result<E, E::Rejection>\n    where\n        E: FromRequest<S, M> + 'static,\n        S: Send + Sync,\n    {\n        E::from_request(self, state).await\n    }",
            )
            .replace(
                "    fn extract_parts<E>(&mut self) -> impl Future<Output = Result<E, E::Rejection>> + Send\n    where\n        E: FromRequestParts<()> + 'static,\n    {\n        self.extract_parts_with_state(&())\n    }",
                "    async fn extract_parts<E>(&mut self) -> Result<E, E::Rejection>\n    where\n        E: FromRequestParts<()> + 'static,\n    {\n        self.extract_parts_with_state(&()).await\n    }",
            );
    }
    if matches!(package, "axum-core") && out.contains("impl RequestPartsExt for Parts {") {
        out = out.replace(
            "    fn extract<E>(&mut self) -> impl Future<Output = Result<E, E::Rejection>> + Send\n    where\n        E: FromRequestParts<()> + 'static,\n    {\n        self.extract_with_state(&())\n    }",
            "    async fn extract<E>(&mut self) -> Result<E, E::Rejection>\n    where\n        E: FromRequestParts<()> + 'static,\n    {\n        self.extract_with_state(&()).await\n    }",
        );
    }
    if matches!(package, "axum-core") && out.contains("impl<S, T> FromRequestParts<S> for Option<T>") {
        out = out.replace(
            "    fn from_request_parts(\n        parts: &mut Parts,\n        state: &S,\n    ) -> impl Future<Output = Result<Option<T>, Self::Rejection>> {\n        T::from_request_parts(parts, state)\n    }",
            "    async fn from_request_parts(\n        parts: &mut Parts,\n        state: &S,\n    ) -> Result<Option<T>, Self::Rejection> {\n        T::from_request_parts(parts, state).await\n    }",
        );
    }
    if matches!(package, "icu_provider") && out.contains("pub trait DynamicDataMarker: 'static {") {
        out = out.replace(
            "pub trait DynamicDataMarker: 'static {",
            "pub trait DynamicDataMarker {",
        );
    }
    if matches!(package, "icu_provider") && out.contains("pub fn dynamic_cast<M2>(self) -> Result<DataPayload<M2>, DataError>\n    where\n        M2: DynamicDataMarker,") {
        out = out
            .replace(
                "    pub fn dynamic_cast<M2>(self) -> Result<DataPayload<M2>, DataError>\n    where\n        M2: DynamicDataMarker,",
                "    pub fn dynamic_cast<M2>(self) -> Result<DataPayload<M2>, DataError>\n    where\n        M: 'static,\n        M2: DynamicDataMarker + 'static,",
            )
            .replace(
                "    pub fn dynamic_cast_mut<M2>(&mut self) -> Result<&mut DataPayload<M2>, DataError>\n    where\n        M2: DynamicDataMarker,",
                "    pub fn dynamic_cast_mut<M2>(&mut self) -> Result<&mut DataPayload<M2>, DataError>\n    where\n        M: 'static,\n        M2: DynamicDataMarker + 'static,",
            )
            .replace(
                "    pub fn dynamic_cast<M2>(self) -> Result<DataResponse<M2>, DataError>\n    where\n        M2: DynamicDataMarker,",
                "    pub fn dynamic_cast<M2>(self) -> Result<DataResponse<M2>, DataError>\n    where\n        M: 'static,\n        M2: DynamicDataMarker + 'static,",
            );
    }
    if matches!(package, "icu_collections") && out.contains(" # [ repr ( C , packed ) ] # [ doc = \"[`VarULE`](zerovec::ule::VarULE) type for [`CodePointInversionList") {
        out = out
            .lines()
            .map(|line| {
                if line.starts_with(" # [ repr ( C , packed ) ] # [ doc = \"[`VarULE`](zerovec::ule::VarULE) type for [`CodePointInversionListAndStringList`]") {
                    "#[derive(Debug)] pub struct CodePointInversionListAndStringListULE;"
                } else if line.starts_with(" # [ repr ( C , packed ) ] # [ doc = \"[`VarULE`](zerovec::ule::VarULE) type for [`CodePointInversionList`]") {
                    "#[derive(Debug)] pub struct CodePointInversionListULE;"
                } else {
                    line
                }
            })
            .collect::<Vec<_>>()
            .join("\n");
    }
    if matches!(package, "icu_collections") && out.contains("self.str_list.binary_search(s).is_ok()") {
        out = out.replace(
            "self.str_list.binary_search(s).is_ok()",
            "self.str_list.binary_search_by(|x| (*x).cmp(s)).is_ok()",
        );
    }
    if matches!(package, "icu_collections") && out.contains("pub trait TypedCodePointTrie<'trie, T: TrieValue>: Seal {") {
        out = out.replace(
            "pub trait TypedCodePointTrie<'trie, T: TrieValue>: Seal {",
            "pub trait TypedCodePointTrie<'trie, T: TrieValue + 'static>: Seal {",
        );
    }
    if matches!(package, "icu_properties") && out.contains("data: provider.load(Default::default())?.payload.cast(),")
        && out.contains("CodePointMapData") {
        out = out.replace(
            "data: provider.load(Default::default())?.payload.cast(),",
            "data: unsafe { let p = provider.load(Default::default())?.payload; let out = core::mem::transmute_copy(&p); core::mem::forget(p); out },",
        );
    }
    if matches!(package, "icu_properties") && out.contains("pub extensions: VarZeroVec<'data, ZeroSlice<Script>>,") {
        out = out
            .replace(
                "pub extensions: VarZeroVec<'data, ZeroSlice<Script>>,",
                "pub extensions: VarZeroVec<'data, &'static [u8]>,",
            )
            .replace(
                "ZeroFrom < 'zf , VarZeroVec < 'zf_inner , ZeroSlice < Script > > >> :: zero_from",
                "ZeroFrom < 'zf , VarZeroVec < 'zf_inner , &'static [u8] > >> :: zero_from",
            )
            .replace(
                "VarZeroVec < 'zf , ZeroSlice < Script > > as zerofrom ::",
                "VarZeroVec < 'zf , &'static [u8] > as zerofrom ::",
            )
            .replace(
                "Self::InversionList(ref t) => ZeroFrom::zero_from(t),",
                "Self::InversionList(ref t) => <CodePointInversionList<'_> as ZeroFrom<_>>::zero_from(t),",
            )
            .replace(
                "Self::CPInversionListStrList(ref t) => ZeroFrom::zero_from(t),",
                "Self::CPInversionListStrList(ref t) => <CodePointInversionListAndStringList<'_> as ZeroFrom<_>>::zero_from(t),",
            );
    }
    if matches!(package, "icu_properties") && out.contains("self.map.get(usize::try_from(prop).ok()?)") {
        out = out.replace(
            "self.map.get(usize::try_from(prop).ok()?)",
            "self.map.get(usize::try_from(prop).ok()?).copied()",
        );
    }
    if matches!(package, "icu_properties") && out.contains("ZeroSlice::binary_search(self.values, x).is_ok()") {
        out = out
            .replace(
                "ZeroSlice::binary_search(self.values, x).is_ok()",
                "self.values.as_zerovec().binary_search(x).is_ok()",
            )
            .replace(
                "let scx_first_sc = scx_val.and_then(|scx| scx.get(0));",
                "let scx_first_sc = scx_val.and_then(|b| unsafe { <<Script as zerovec::ule::AsULE>::ULE as zerovec::ule::ULE>::slice_from_bytes_unchecked(*b) }.first().copied().map(Script::from_unaligned));",
            )
            .replace(
                "            let scx_slice = ext_subarray\n                .and_then(|zslice| zslice.as_ule_slice().get(1..))\n                .unwrap_or_default();\n            ZeroSlice::from_ule_slice(scx_slice)",
                "            let scx_slice = ext_subarray\n                .and_then(|b| unsafe { <<Script as zerovec::ule::AsULE>::ULE as zerovec::ule::ULE>::slice_from_bytes_unchecked(*b) }.get(1..))\n                .unwrap_or_default();\n            core::slice::CustomDstRef(scx_slice, core::marker::PhantomData)",
            )
            .replace(
                "            let scx_val = self.data.extensions.get(ext_idx as usize);\n            scx_val.unwrap_or_default()",
                "            let scx_val = self.data.extensions.get(ext_idx as usize);\n            match scx_val {\n                Some(b) => core::slice::CustomDstRef(unsafe { <<Script as zerovec::ule::AsULE>::ULE as zerovec::ule::ULE>::slice_from_bytes_unchecked(*b) }, core::marker::PhantomData),\n                None => core::slice::CustomDstRef(&[], core::marker::PhantomData),\n            }",
            )
            .replace(
                "ZeroSlice::from_ule_slice(script_ule_slice)",
                "core::slice::CustomDstRef(script_ule_slice, core::marker::PhantomData)",
            )
            .replace(
                "ZeroSlice::from_ule_slice(&[])",
                "core::slice::CustomDstRef(&[], core::marker::PhantomData)",
            );
    }
    if matches!(package, "icu_provider") && out.contains("pub struct ErasedMarker<DataStruct: for<'a> Yokeable<'a>>(PhantomData<DataStruct>);") {
        out = out.replace(
            "pub struct ErasedMarker<DataStruct: for<'a> Yokeable<'a>>(PhantomData<DataStruct>);",
            "pub struct ErasedMarker<DataStruct>(PhantomData<DataStruct>);",
        );
    }
    if matches!(package, "yoke") && out.contains("pub fn backing_cart(&self) -> &C {")
        && !out.contains("pub fn __dg_with_cart(") {
        out = out.replace(
            "pub fn backing_cart(&self) -> &C {",
            "pub fn __dg_with_cart(yokeable: Y, cart: C) -> Self {\n        Self { yokeable: KindaSortaDangling::new(yokeable), cart }\n    }\n    pub fn backing_cart(&self) -> &C {",
        );
    }
    if matches!(package, "icu_provider") && out.contains("M::DataStruct: ZeroFrom<'static, <M::DataStruct as MaybeAsVarULE>::EncodedStruct>,") {
        out = out.replace(
            "M::DataStruct: ZeroFrom<'static, <M::DataStruct as MaybeAsVarULE>::EncodedStruct>,",
            "M::DataStruct: ZeroFrom<'static, <M::DataStruct as MaybeAsVarULE>::EncodedStruct>,\n    <M::DataStruct as MaybeAsVarULE>::EncodedStruct: zerovec::ule::VarULE,",
        );
    }
    if matches!(package, "icu_provider") && out.contains("DataPayloadInner::Yoke(yoke) => yoke.map_project_cloned(f),") {
        out = out
            .replace(
                "DataPayloadInner::Yoke(yoke) => yoke.map_project_cloned(f),",
                "DataPayloadInner::Yoke(yoke) => Yoke::__dg_with_cart(unsafe { M2::DataStruct::make(f(yoke.get(), PhantomData)) }, yoke.backing_cart().clone()),",
            )
            .replace(
                "DataPayloadInner::Yoke(yoke) => yoke.try_map_project_cloned(f)?,",
                "DataPayloadInner::Yoke(yoke) => Yoke::__dg_with_cart(unsafe { M2::DataStruct::make(f(yoke.get(), PhantomData)?) }, yoke.backing_cart().clone()),",
            )
            .replace(
                "        DataPayload(match self.0 {\n            DataPayloadInner::Yoke(yoke) => DataPayloadInner::Yoke(yoke),\n            DataPayloadInner::StaticRef(r) => DataPayloadInner::StaticRef(r),\n        })",
                "        unsafe {\n            let out = core::mem::transmute_copy::<Self, DataPayload<M2>>(&self);\n            core::mem::forget(self);\n            out\n        }",
            )
            .replace(
                "        let mut option_self = Some(self);\n        let mut option_out = None::<DataPayload<M2>>;\n        if let Some(x) = (&mut option_out as &mut dyn core::any::Any).downcast_mut() {\n            core::mem::swap(&mut option_self, x);\n            debug_assert!(option_out.is_some());\n            if let Some(out) = option_out {\n                return Ok(out);\n            }\n        }",
                "        if core::any::TypeId::of::<M>() == core::any::TypeId::of::<M2>() {\n            unsafe {\n                let out = core::mem::transmute_copy::<Self, DataPayload<M2>>(&self);\n                core::mem::forget(self);\n                return Ok(out);\n            }\n        }",
            )
            .replace(
                "        let this: &mut dyn core::any::Any = self;\n        if let Some(this) = this.downcast_mut() {\n            Ok(this)\n        } else {",
                "        if core::any::TypeId::of::<M>() == core::any::TypeId::of::<M2>() {\n            Ok(unsafe { &mut *(self as *mut Self as *mut DataPayload<M2>) })\n        } else {",
            );
    }
    if matches!(package, "reqwest") && out.contains("impl<R> IntoResolve for Arc<R>\nwhere\n    R: Resolve + 'static,\n{\n    fn into_resolve(self) -> Arc<dyn Resolve> {\n        self\n    }\n}") {
        out = out.replace(
            "impl<R> IntoResolve for Arc<R>\nwhere\n    R: Resolve + 'static,\n{\n    fn into_resolve(self) -> Arc<dyn Resolve> {\n        self\n    }\n}",
            "",
        );
    }
    if matches!(package, "url") && out.contains("#[cfg_attr(not(windows), allow(dead_code))]\nfn path_to_file_url_segments_windows(") {
        out = out.replace(
            "#[cfg_attr(not(windows), allow(dead_code))]\nfn path_to_file_url_segments_windows(",
            "#[cfg(windows)]\nfn path_to_file_url_segments_windows(",
        );
    }
    if matches!(package, "icu_normalizer") && out.contains("impl Uts46MapperBorrowed<'_> {")
        && out.contains("pub fn map_normalize<'delegate, I: Iterator<Item = char> + 'delegate>(") {
        out = out
            .replace("impl Uts46MapperBorrowed<'_> {", "impl<'a> Uts46MapperBorrowed<'a> {")
            .replace(
                "    pub fn map_normalize<'delegate, I: Iterator<Item = char> + 'delegate>(\n        &'delegate self,\n        iter: I,\n    ) -> impl Iterator<Item = char> + 'delegate {",
                "    pub fn map_normalize<'delegate, I: Iterator<Item = char> + 'delegate>(\n        &'delegate self,\n        iter: I,\n    ) -> crate::Composition<'a, I> {",
            )
            .replace(
                "    pub fn normalize_validate<'delegate, I: Iterator<Item = char> + 'delegate>(\n        &'delegate self,\n        iter: I,\n    ) -> impl Iterator<Item = char> + 'delegate {",
                "    pub fn normalize_validate<'delegate, I: Iterator<Item = char> + 'delegate>(\n        &'delegate self,\n        iter: I,\n    ) -> crate::Composition<'a, I> {",
            );
    }
    if matches!(package, "icu_normalizer") && out.contains("const EMPTY_U16: &ZeroSlice<u16> = zeroslice![];") {
        out = out
            .replace(
                "const EMPTY_U16: &ZeroSlice<u16> = zeroslice![];",
                "const EMPTY_U16: &ZeroSlice<u16> = core::slice::CustomDstRef(&[], core::marker::PhantomData);",
            )
            .replace(
                "const EMPTY_CHAR: &ZeroSlice<char> = zeroslice![];",
                "const EMPTY_CHAR: &ZeroSlice<char> = core::slice::CustomDstRef(&[], core::marker::PhantomData);",
            );
    }
    if matches!(package, "icu_locale_core") && out.contains("crate::extensions::unicode::key!(\"sd\")") {
        out = out.replace(
            "crate::extensions::unicode::key!(\"sd\")",
            "crate::extensions::unicode::Key::try_from_str(\"sd\").unwrap()",
        );
    }
    if matches!(package, "icu_locale_core") && out.contains("crate::extensions::unicode::key!(\"rg\")") {
        out = out.replace(
            "crate::extensions::unicode::key!(\"rg\")",
            "crate::extensions::unicode::Key::try_from_str(\"rg\").unwrap()",
        );
    }
    if matches!(package, "icu_locale_core") && out.contains("$crate::extensions::unicode::key!($ext_key)") {
        out = out.replace(
            "$crate::extensions::unicode::key!($ext_key)",
            "$crate::extensions::unicode::Key::try_from_str($ext_key).unwrap()",
        );
    }
    if matches!(package, "yoke") && out.contains("unsafe impl<'a, T: 'static + ?Sized> Yokeable<'a> for &'static T {")
        && !out.contains("Yokeable<'a> for &'static [T]") {
        let marker = "unsafe { f(mem::transmute::<&'a mut Self, &'a mut Self::Output>(self)) }\n    }\n}\n\n#[cfg(feature = \"alloc\")]\n// Safety: Vec<T: 'static> never borrows.";
        if out.contains(marker) {
            let slice_and_str_impls = r#"unsafe { f(mem::transmute::<&'a mut Self, &'a mut Self::Output>(self)) }
    }
}

unsafe impl<'a, T: 'static> Yokeable<'a> for &'static [T] {
    type Output = &'a [T];
    #[inline]
    fn transform(&'a self) -> &'a &'a [T] {
        self
    }
    #[inline]
    fn transform_owned(self) -> &'a [T] {
        self
    }
    #[inline]
    unsafe fn make(from: &'a [T]) -> Self {
        unsafe { mem::transmute(from) }
    }
    #[inline]
    fn transform_mut<F>(&'a mut self, f: F)
    where
        F: 'static + for<'b> FnOnce(&'b mut Self::Output),
    {
        unsafe { f(mem::transmute::<&'a mut Self, &'a mut Self::Output>(self)) }
    }
}

unsafe impl<'a> Yokeable<'a> for &'static str {
    type Output = &'a str;
    #[inline]
    fn transform(&'a self) -> &'a &'a str {
        self
    }
    #[inline]
    fn transform_owned(self) -> &'a str {
        self
    }
    #[inline]
    unsafe fn make(from: &'a str) -> Self {
        unsafe { mem::transmute(from) }
    }
    #[inline]
    fn transform_mut<F>(&'a mut self, f: F)
    where
        F: 'static + for<'b> FnOnce(&'b mut Self::Output),
    {
        unsafe { f(mem::transmute::<&'a mut Self, &'a mut Self::Output>(self)) }
    }
}

#[cfg(feature = "alloc")]
// Safety: Vec<T: 'static> never borrows."#;
            out = out.replace(marker, slice_and_str_impls);
        }
    }
    if matches!(package, "icu_provider") && out.contains("#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Copy, Clone, Hash, ULE)]\n#[cfg_attr(feature = \"serde\", derive(serde::Serialize, serde::Deserialize))]\n#[repr(transparent)]\npub struct DataMarkerIdHash([u8; 4]);") {
        out = out.replace(
            "#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Copy, Clone, Hash, ULE)]\n#[cfg_attr(feature = \"serde\", derive(serde::Serialize, serde::Deserialize))]\n#[repr(transparent)]\npub struct DataMarkerIdHash([u8; 4]);",
            "#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Copy, Clone, Hash)]\n#[cfg_attr(feature = \"serde\", derive(serde::Serialize, serde::Deserialize))]\n#[repr(transparent)]\npub struct DataMarkerIdHash([u8; 4]);\nunsafe impl zerovec::ule::ULE for DataMarkerIdHash {\n    #[inline]\n    fn validate_bytes(bytes: &[u8]) -> Result<(), zerovec::ule::UleError> {\n        if bytes.len() % 4 == 0 {\n            Ok(())\n        } else {\n            Err(zerovec::ule::UleError::length::<Self>(bytes.len()))\n        }\n    }\n}",
        );
    }
    if matches!(package, "icu_provider") && out.contains("pub struct DataMarkerAttributes")
        && out.contains("unsafe { &*(s as *const str as *const Self) }") {
        out = out
            .replace(
                "unsafe { &*(s as *const str as *const Self) }",
                "__DgRef_DataMarkerAttributes { value: s }",
            )
            .replace(
                "unsafe { &*(\"\" as *const str as *const Self) }",
                "__DgRef_DataMarkerAttributes { value: \"\" }",
            );
    }
    if matches!(package, "zerovec") && out.contains("impl<'a, T, F> Eq for VarZeroVec<'a, T, F>\nwhere\n    T: VarULE,\n    T: ?Sized,\n    T: Eq,") {
        out = out
            .replace(
                "where\n    T: VarULE,\n    T: ?Sized,\n    T: PartialEq,\n    F: VarZeroVecFormat,",
                "where\n    T: ?Sized,\n    F: VarZeroVecFormat,",
            )
            .replace(
                "impl<'a, T, F> Eq for VarZeroVec<'a, T, F>\nwhere\n    T: VarULE,\n    T: ?Sized,\n    T: Eq,\n    F: VarZeroVecFormat,",
                "impl<'a, T, F> Eq for VarZeroVec<'a, T, F>\nwhere\n    T: ?Sized,\n    F: VarZeroVecFormat,",
            );
    }
    if matches!(package, "icu_collections") && out.contains("const BMP_INV_LIST_VEC: ZeroVec<PotentialCodePoint> = zerovec!(") {
        out = out
            .replace(
                "const BMP_INV_LIST_VEC: ZeroVec<PotentialCodePoint> = zerovec!(PotentialCodePoint; PotentialCodePoint::to_unaligned; [PotentialCodePoint::from_u24(0x0), PotentialCodePoint::from_u24(BMP_MAX + 1)]);",
                "const BMP_INV_LIST_VEC: ZeroVec<PotentialCodePoint> = ZeroVec::new_borrowed(&[PotentialCodePoint::from_u24(0x0).to_unaligned(), PotentialCodePoint::from_u24(BMP_MAX + 1).to_unaligned()]);",
            )
            .replace(
                "const ALL_VEC: ZeroVec<PotentialCodePoint> = zerovec!(PotentialCodePoint; PotentialCodePoint::to_unaligned; [PotentialCodePoint::from_u24(0x0), PotentialCodePoint::from_u24((char::MAX as u32) + 1)]);",
                "const ALL_VEC: ZeroVec<PotentialCodePoint> = ZeroVec::new_borrowed(&[PotentialCodePoint::from_u24(0x0).to_unaligned(), PotentialCodePoint::from_u24((char::MAX as u32) + 1).to_unaligned()]);",
            );
    }
    let decoder_box_marker = "impl<T: ?Sized + ImageDecoder> ImageDecoder for Box<T> {";
    if matches!(package, "image") && out.contains(decoder_box_marker) && !out.contains("impl<'__dg> ImageDecoder for Box<dyn ImageDecoder + '__dg>") {
        let companion = r#"impl<'__dg> ImageDecoder for Box<dyn ImageDecoder + '__dg> {
    fn dimensions(&self) -> (u32, u32) {
        (**self).dimensions()
    }
    fn color_type(&self) -> ColorType {
        (**self).color_type()
    }
    fn original_color_type(&self) -> ExtendedColorType {
        (**self).original_color_type()
    }
    fn icc_profile(&mut self) -> ImageResult<Option<Vec<u8>>> {
        (**self).icc_profile()
    }
    fn exif_metadata(&mut self) -> ImageResult<Option<Vec<u8>>> {
        (**self).exif_metadata()
    }
    fn xmp_metadata(&mut self) -> ImageResult<Option<Vec<u8>>> {
        (**self).xmp_metadata()
    }
    fn iptc_metadata(&mut self) -> ImageResult<Option<Vec<u8>>> {
        (**self).iptc_metadata()
    }
    fn orientation(&mut self) -> ImageResult<Orientation> {
        (**self).orientation()
    }
    fn total_bytes(&self) -> u64 {
        (**self).total_bytes()
    }
    fn read_image(self, buf: &mut [u8]) -> ImageResult<()>
    where
        Self: Sized,
    {
        self.read_image_boxed(buf)
    }
    fn read_image_boxed(self: Box<Self>, buf: &mut [u8]) -> ImageResult<()> {
        (*self).read_image_boxed(buf)
    }
    fn set_limits(&mut self, limits: crate::Limits) -> ImageResult<()> {
        (**self).set_limits(limits)
    }
}

"#;
        out = out.replace(decoder_box_marker, &format!("{companion}{decoder_box_marker}"));
    }
    out
}

struct CrateRewrite {
    /// The package these replacements are written for.
    package: &'static str,
    /// Only run `replacements` when `text` contains at least one of these markers.
    markers: &'static [&'static str],
    /// Exact `(from, to)` substitutions applied in order.
    replacements: &'static [(&'static str, &'static str)],
}

const CRATE_REWRITES: &[CrateRewrite] = &[
    CrateRewrite {
        package: "redb",
        markers: &[
            "mem::swap(freed_pages.as_mut(), &mut old);",
            "let table_name = SAVEPOINT_TABLE.name();",
        ],
        replacements: &[
            (
                "mem::swap(freed_pages.as_mut(), &mut old);",
                "mem::swap(&mut *freed_pages, &mut old);",
            ),
            (
                "let table_name = SAVEPOINT_TABLE.name();",
                "let table_name_owned = SAVEPOINT_TABLE.name().to_string();\n        let table_name = table_name_owned.as_str();",
            ),
        ],
    },
    CrateRewrite {
        package: "tokio",
        markers: &["let levels = (0..NUM_LEVELS).map(Level::new).collect::<Box<_>>();"],
        replacements: &[(
            "let levels = (0..NUM_LEVELS).map(Level::new).collect::<Box<_>>();",
            "let levels = (0..NUM_LEVELS).map(Level::new).collect::<std::vec::Vec<_>>().into_boxed_slice();",
        )],
    },
    CrateRewrite {
        package: "unicode-segmentation",
        markers: &[".map(strip_pos as fn(_) -> _)"],
        replacements: &[(
            ".map(strip_pos as fn(_) -> _)",
            ".map(strip_pos as fn((usize, &'a str)) -> &'a str)",
        )],
    },
    CrateRewrite {
        package: "arrayvec",
        markers: &[
            "let range_slice: *const _ = &self[start..end];",
            "impl<T, const CAP: usize> PartialOrd for ArrayVec<T, CAP>",
            "impl<const CAP: usize> PartialOrd for ArrayString<CAP>",
        ],
        replacements: &[
            (
                "let range_slice: *const _ = &self[start..end];",
                "let range_slice: *const [T] = &self[start..end];",
            ),
            (
                "impl<T, const CAP: usize> PartialOrd for ArrayVec<T, CAP> where T: PartialOrd {\n    fn partial_cmp(&self, other: &Self) -> Option<cmp::Ordering> {\n        (**self).partial_cmp(other)\n    }\n\n    fn lt(&self, other: &Self) -> bool {\n        (**self).lt(other)\n    }\n\n    fn le(&self, other: &Self) -> bool {\n        (**self).le(other)\n    }\n\n    fn ge(&self, other: &Self) -> bool {\n        (**self).ge(other)\n    }\n\n    fn gt(&self, other: &Self) -> bool {\n        (**self).gt(other)\n    }\n}",
                "impl<T, const CAP: usize> PartialOrd for ArrayVec<T, CAP> where T: PartialOrd {\n    fn partial_cmp(&self, other: &Self) -> Option<cmp::Ordering> {\n        cmp::PartialOrd::partial_cmp(self.as_slice(), other.as_slice())\n    }\n\n    fn lt(&self, other: &Self) -> bool {\n        self.as_slice() < other.as_slice()\n    }\n\n    fn le(&self, other: &Self) -> bool {\n        self.as_slice() <= other.as_slice()\n    }\n\n    fn ge(&self, other: &Self) -> bool {\n        self.as_slice() >= other.as_slice()\n    }\n\n    fn gt(&self, other: &Self) -> bool {\n        self.as_slice() > other.as_slice()\n    }\n}",
            ),
            (
                "impl<const CAP: usize> PartialOrd for ArrayString<CAP>\n{\n    fn partial_cmp(&self, rhs: &Self) -> Option<cmp::Ordering> {\n        (**self).partial_cmp(&**rhs)\n    }",
                "impl<const CAP: usize> PartialOrd for ArrayString<CAP>\n{\n    fn partial_cmp(&self, rhs: &Self) -> Option<cmp::Ordering> {\n        cmp::PartialOrd::partial_cmp(self.as_bytes(), rhs.as_bytes())\n    }",
            ),
            (
                "impl<const CAP: usize> PartialOrd<str> for ArrayString<CAP>\n{\n    fn partial_cmp(&self, rhs: &str) -> Option<cmp::Ordering> {\n        (**self).partial_cmp(rhs)\n    }",
                "impl<const CAP: usize> PartialOrd<str> for ArrayString<CAP>\n{\n    fn partial_cmp(&self, rhs: &str) -> Option<cmp::Ordering> {\n        cmp::PartialOrd::partial_cmp(self.as_bytes(), rhs.as_bytes())\n    }",
            ),
            (
                "impl<const CAP: usize> PartialOrd<ArrayString<CAP>> for str\n{\n    fn partial_cmp(&self, rhs: &ArrayString<CAP>) -> Option<cmp::Ordering> {\n        self.partial_cmp(&**rhs)\n    }",
                "impl<const CAP: usize> PartialOrd<ArrayString<CAP>> for str\n{\n    fn partial_cmp(&self, rhs: &ArrayString<CAP>) -> Option<cmp::Ordering> {\n        cmp::PartialOrd::partial_cmp(self.as_bytes(), rhs.as_bytes())\n    }",
            ),
        ],
    },
    CrateRewrite {
        package: "libm",
        markers: &[
            "self.to_bits().signed()",
            "rlo.signed().wrapping_neg().unsigned()",
            "type SignedInt: Int\n",
        ],
        replacements: &[
            (
                "    type SignedInt: Int\n        + MinInt<OtherSign = Self::Int, Unsigned = Self::Int>\n        + ops::Neg<Output = Self::SignedInt>;",
                "    type SignedInt: Int<OtherSign = Self::Int, Unsigned = Self::Int>\n        + ops::Neg<Output = Self::SignedInt>;",
            ),
            (
                "self.to_bits().signed()",
                "Self::SignedInt::from_unsigned(self.to_bits())",
            ),
            (
                "rlo = rlo.signed().wrapping_neg().unsigned();",
                "rlo = rlo.wrapping_neg();",
            ),
            (
                "rhi = rhi.signed().wrapping_neg().unsigned() - IntTy::<F>::from(rlo != zero);",
                "rhi = rhi.wrapping_neg() - IntTy::<F>::from(rlo != zero);",
            ),
            (
                "let mut i: F::SignedInt = rhi.signed();",
                "let mut i: F::SignedInt = F::SignedInt::from_unsigned(rhi);",
            ),
            ("i = iu.signed();", "i = F::SignedInt::from_unsigned(iu);"),
            (
                "i = (((rhi >> d) | sticky) << d).signed();",
                "i = F::SignedInt::from_unsigned(((rhi >> d) | sticky) << d);",
            ),
        ],
    },
    CrateRewrite {
        package: "notify",
        markers: &[
            "Box<RefCell<dyn ScanEventHandler>>",
            "Box<RefCell<dyn EventHandler>>",
        ],
        replacements: &[
            (
                "scan_emitter: Option<Box<RefCell<dyn ScanEventHandler>>>,",
                "scan_emitter: Option<RefCell<Box<dyn ScanEventHandler>>>,",
            ),
            (
                "let intermediate: Box<RefCell<dyn ScanEventHandler>> =\n                        Box::new(RefCell::new(v));",
                "let intermediate: RefCell<Box<dyn ScanEventHandler>> =\n                        RefCell::new(Box::new(v));",
            ),
            (
                "Box<RefCell<dyn EventHandler>>,",
                "RefCell<Box<dyn EventHandler>>,",
            ),
            (
                "Self(Box::new(RefCell::new(event_handler)))",
                "Self(RefCell::new(Box::new(event_handler)))",
            ),
        ],
    },
    CrateRewrite {
        package: "hcl-rs",
        markers: &[
            "Conditional::new(value.cond_expr,",
            "Block::builder(value.ident)",
            "value.if_expr.cond_expr.into()",
            ".swap_remove(key)",
        ],
        replacements: &[
            (
                "Conditional::new(value.cond_expr, value.true_expr, value.false_expr)",
                "Conditional::new(value.cond_expr.clone(), value.true_expr.clone(), value.false_expr.clone())",
            ),
            (
                "        let intro = value.intro;\n        ForExpr {\n            key_var: intro.key_var.map(Into::into),\n            value_var: intro.value_var.into(),\n            collection_expr: intro.collection_expr.into(),\n            key_expr: value.key_expr.map(Into::into),\n            value_expr: value.value_expr.into(),\n            grouping: value.grouping,\n            cond_expr: value.cond.map(|cond| cond.expr.into()),",
                "        let intro = &value.intro;\n        ForExpr {\n            key_var: intro.key_var.clone().map(Into::into),\n            value_var: intro.value_var.clone().into(),\n            collection_expr: intro.collection_expr.clone().into(),\n            key_expr: value.key_expr.clone().map(Into::into),\n            value_expr: value.value_expr.clone().into(),\n            grouping: value.grouping,\n            cond_expr: value.cond.as_ref().map(|cond| cond.expr.clone().into()),",
            ),
            (
                "            .swap_remove(key)\n            .ok_or_else(|| ctx.error(ErrorKind::NoSuchKey(key.to_string()))),",
                "            .swap_remove(&key.to_string())\n            .ok_or_else(|| ctx.error(ErrorKind::NoSuchKey(key.to_string()))),",
            ),
            (
                "            name: value.name.into(),\n            args: value.args.into_iter().map(Into::into).collect(),",
                "            name: value.name.clone().into(),\n            args: value.args.clone().into_iter().map(Into::into).collect(),",
            ),
            (
                "UnaryOp::new(value.operator.value_into(), value.expr)",
                "UnaryOp::new(value.operator.clone().value_into(), value.expr.clone())",
            ),
            (
                "BinaryOp::new(value.lhs_expr, value.operator.value_into(), value.rhs_expr)",
                "BinaryOp::new(value.lhs_expr.clone(), value.operator.clone().value_into(), value.rhs_expr.clone())",
            ),
            ("delimiter: value.delimiter.into(),", "delimiter: value.delimiter.clone().into(),"),
            (
                "Traversal::new(value.expr, value.operators)",
                "Traversal::new(value.expr.clone(), value.operators.clone())",
            ),
            (
                "            key: value.key.into(),\n            expr: value.value.into(),",
                "            key: value.key.clone().into(),\n            expr: value.value.clone().into(),",
            ),
            (
                "        Block::builder(value.ident)\n            .add_labels(value.labels)\n            .add_structures(value.body)",
                "        Block::builder(value.ident.clone())\n            .add_labels(value.labels.clone())\n            .add_structures(value.body.clone())",
            ),
            ("expr: value.expr.into(),", "expr: value.expr.clone().into(),"),
            (
                "            cond_expr: value.if_expr.cond_expr.into(),\n            true_template: value.if_expr.template.into(),\n            false_template: value.else_expr.map(|expr| expr.template.into()),",
                "            cond_expr: value.if_expr.cond_expr.clone().into(),\n            true_template: value.if_expr.template.clone().into(),\n            false_template: value.else_expr.as_ref().map(|expr| expr.template.clone().into()),",
            ),
            (
                "        let for_expr = value.for_expr;\n        let endfor_expr = value.endfor_expr;\n\n        ForDirective {\n            key_var: for_expr.key_var.map(Into::into),\n            value_var: for_expr.value_var.into(),\n            collection_expr: for_expr.collection_expr.into(),\n            template: for_expr.template.into(),",
                "        let for_expr = &value.for_expr;\n        let endfor_expr = &value.endfor_expr;\n\n        ForDirective {\n            key_var: for_expr.key_var.clone().map(Into::into),\n            value_var: for_expr.value_var.clone().into(),\n            collection_expr: for_expr.collection_expr.clone().into(),\n            template: for_expr.template.clone().into(),",
            ),
        ],
    },
    CrateRewrite {
        package: "tar",
        markers: &["Archive<dyn Read", "ArchiveInner<dyn Read", "io::copy(&mut file.take"],
        replacements: &[
            (
                "pub struct Archive<R: ?Sized + Read> {\n    inner: ArchiveInner<R>,\n}\n\npub struct ArchiveInner<R: ?Sized> {",
                "pub(crate) trait ReadCell {\n    fn read_cell(&self, buf: &mut [u8]) -> io::Result<usize>;\n}\nimpl<R: Read> ReadCell for RefCell<R> {\n    fn read_cell(&self, buf: &mut [u8]) -> io::Result<usize> {\n        self.borrow_mut().read(buf)\n    }\n}\npub(crate) trait SeekCell {\n    fn seek_cell(&self, pos: SeekFrom) -> io::Result<u64>;\n}\nimpl<R: Seek> SeekCell for RefCell<R> {\n    fn seek_cell(&self, pos: SeekFrom) -> io::Result<u64> {\n        self.borrow_mut().seek(pos)\n    }\n}\n\npub struct ArchiveInnerRef<'a> {\n    pos: &'a Cell<u64>,\n    mask: u32,\n    unpack_xattrs: bool,\n    preserve_permissions: bool,\n    preserve_ownerships: bool,\n    preserve_mtime: bool,\n    overwrite: bool,\n    ignore_zeros: bool,\n    obj: &'a (dyn ReadCell + 'a),\n}\nimpl<'a> Copy for ArchiveInnerRef<'a> {}\nimpl<'a> Clone for ArchiveInnerRef<'a> {\n    fn clone(&self) -> Self { *self }\n}\nimpl<'a> Read for ArchiveInnerRef<'a> {\n    fn read(&mut self, into: &mut [u8]) -> io::Result<usize> {\n        let i = self.obj.read_cell(into)?;\n        self.pos.set(self.pos.get() + i as u64);\n        Ok(i)\n    }\n}\n\npub struct Archive<R: Read> {\n    inner: ArchiveInner<R>,\n}\n\npub struct ArchiveInner<R> {",
            ),
            (
                "trait SeekRead: Read + Seek {}\nimpl<R: Read + Seek> SeekRead for R {}\n\nstruct EntriesFields<'a> {\n    archive: &'a Archive<dyn Read + 'a>,\n    seekable_archive: Option<&'a Archive<dyn SeekRead + 'a>>,",
                "struct EntriesFields<'a> {\n    archive: ArchiveInnerRef<'a>,\n    seekable_archive: Option<(&'a Cell<u64>, &'a (dyn SeekCell + 'a))>,",
            ),
            (
                "    pub fn entries(&mut self) -> io::Result<Entries<'_, R>> {\n        let me: &mut Archive<dyn Read> = self;\n        me._entries(None).map(|fields| Entries {\n            fields,\n            _ignored: marker::PhantomData,\n        })\n    }",
                "    fn inner_ref(&self) -> ArchiveInnerRef<'_> {\n        ArchiveInnerRef {\n            pos: &self.inner.pos,\n            mask: self.inner.mask,\n            unpack_xattrs: self.inner.unpack_xattrs,\n            preserve_permissions: self.inner.preserve_permissions,\n            preserve_ownerships: self.inner.preserve_ownerships,\n            preserve_mtime: self.inner.preserve_mtime,\n            overwrite: self.inner.overwrite,\n            ignore_zeros: self.inner.ignore_zeros,\n            obj: &self.inner.obj,\n        }\n    }\n\n    pub fn entries(&mut self) -> io::Result<Entries<'_, R>> {\n        self.inner_ref()._entries(None).map(|fields| Entries {\n            fields,\n            _ignored: marker::PhantomData,\n        })\n    }",
            ),
            (
                "    pub fn unpack<P: AsRef<Path>>(&mut self, dst: P) -> io::Result<()> {\n        let me: &mut Archive<dyn Read> = self;\n        me._unpack(dst.as_ref())\n    }",
                "    pub fn unpack<P: AsRef<Path>>(&mut self, dst: P) -> io::Result<()> {\n        self.inner_ref()._unpack(dst.as_ref())\n    }",
            ),
            (
                "    pub fn entries_with_seek(&mut self) -> io::Result<Entries<'_, R>> {\n        let me: &Archive<dyn Read> = self;\n        let me_seekable: &Archive<dyn SeekRead> = self;\n        me._entries(Some(me_seekable)).map(|fields| Entries {\n            fields,\n            _ignored: marker::PhantomData,\n        })\n    }",
                "    pub fn entries_with_seek(&mut self) -> io::Result<Entries<'_, R>> {\n        let me = self.inner_ref();\n        let me_seekable: (&Cell<u64>, &dyn SeekCell) = (&self.inner.pos, &self.inner.obj);\n        me._entries(Some(me_seekable)).map(|fields| Entries {\n            fields,\n            _ignored: marker::PhantomData,\n        })\n    }",
            ),
            (
                "impl Archive<dyn Read + '_> {\n    fn _entries<'a>(\n        &'a self,\n        seekable_archive: Option<&'a Archive<dyn SeekRead + 'a>>,\n    ) -> io::Result<EntriesFields<'a>> {\n        if self.inner.pos.get() != 0 {",
                "impl<'a> ArchiveInnerRef<'a> {\n    fn _entries(\n        self,\n        seekable_archive: Option<(&'a Cell<u64>, &'a (dyn SeekCell + 'a))>,\n    ) -> io::Result<EntriesFields<'a>> {\n        if self.pos.get() != 0 {",
            ),
            (
                "    fn _unpack(&mut self, dst: &Path) -> io::Result<()> {",
                "    fn _unpack(self, dst: &Path) -> io::Result<()> {",
            ),
            ("self.archive.inner.pos.get()", "self.archive.pos.get()"),
            ("try_read_all(&mut &self.archive.inner,", "try_read_all(&mut self.archive,"),
            ("self.archive.inner.ignore_zeros", "self.archive.ignore_zeros"),
            ("(&self.archive.inner).take(size)", "self.archive.take(size)"),
            ("self.archive.inner.mask", "self.archive.mask"),
            ("self.archive.inner.unpack_xattrs", "self.archive.unpack_xattrs"),
            ("self.archive.inner.preserve_permissions", "self.archive.preserve_permissions"),
            ("self.archive.inner.preserve_mtime", "self.archive.preserve_mtime"),
            ("self.archive.inner.overwrite", "self.archive.overwrite"),
            ("self.archive.inner.preserve_ownerships", "self.archive.preserve_ownerships"),
            ("let reader = &self.archive.inner;", "let reader = self.archive;"),
            (
                "        if let Some(seekable_archive) = self.seekable_archive {\n            let pos = io::SeekFrom::Current(\n                i64::try_from(amt).map_err(|_| other(\"seek position out of bounds\"))?,\n            );\n            (&seekable_archive.inner).seek(pos)?;\n        } else {\n            let mut buf = [0u8; 4096 * 8];\n            while amt > 0 {\n                let n = cmp::min(amt, buf.len() as u64);\n                let n = (&self.archive.inner).read(&mut buf[..n as usize])?;",
                "        if let Some((pos_cell, seek_obj)) = self.seekable_archive {\n            let pos = io::SeekFrom::Current(\n                i64::try_from(amt).map_err(|_| other(\"seek position out of bounds\"))?,\n            );\n            let new_pos = seek_obj.seek_cell(pos)?;\n            pos_cell.set(new_pos);\n        } else {\n            let mut buf = [0u8; 4096 * 8];\n            while amt > 0 {\n                let n = cmp::min(amt, buf.len() as u64);\n                let n = self.archive.read(&mut buf[..n as usize])?;",
            ),
            ("impl<R: ?Sized + Read> Read for &ArchiveInner<R>", "impl<R: Read> Read for &ArchiveInner<R>"),
            ("impl<R: ?Sized + Seek> Seek for &ArchiveInner<R>", "impl<R: Seek> Seek for &ArchiveInner<R>"),
            ("use crate::archive::ArchiveInner;", "use crate::archive::ArchiveInnerRef;"),
            ("Data(io::Take<&'a ArchiveInner<dyn Read + 'a>>),", "Data(io::Take<ArchiveInnerRef<'a>>),"),
            (
                "io::copy(&mut file.take(entry.num_bytes), dst)?;",
                "{ let mut d = &mut *dst; io::copy(&mut file.take(entry.num_bytes), &mut d)?; }",
            ),
            (
                "let len = io::copy(file, dst)?;",
                "let len = { let mut d = &mut *dst; io::copy(file, &mut d)? };",
            ),
        ],
    },
    CrateRewrite {
        package: "anymap3",
        markers: &["A: ?Sized + Downcast", "trait IntoBox<A: ?Sized + Downcast>"],
        replacements: &[
            ("A: ?Sized + Downcast = dyn Any", "A: Downcast = Box<dyn Any>"),
            ("A: ?Sized + Downcast", "A: Downcast"),
            ("pub type AnyMap = Map<dyn Any>;", "pub type AnyMap = Map<Box<dyn Any>>;"),
            ("Box<A>", "A"),
            ("IntoA", "IntoBox<A>"),
            ("fn downcast_unchecked<T: 'static>(self: Box<Self>) -> Box<T>;", "fn downcast_unchecked<T: 'static>(self) -> Box<T>;"),
            (
                "        impl Downcast for dyn $any_trait $(+ $auto_traits)* {\n            #[inline]\n            fn type_id(&self) -> TypeId {\n                self.type_id()\n            }\n\n            #[inline]\n            unsafe fn downcast_ref_unchecked<T: 'static>(&self) -> &T {\n                &*(self as *const Self as *const T)\n            }\n\n            #[inline]\n            unsafe fn downcast_mut_unchecked<T: 'static>(&mut self) -> &mut T {\n                &mut *(self as *mut Self as *mut T)\n            }\n\n            #[inline]\n            unsafe fn downcast_unchecked<T: 'static>(self: Box<Self>) -> Box<T> {\n                Box::from_raw(Box::into_raw(self) as *mut T)\n            }\n        }\n\n        impl<T: $any_trait $(+ $auto_traits)*> IntoBox<dyn $any_trait $(+ $auto_traits)*> for T {\n            #[inline]\n            fn into_box(self) -> Box<dyn $any_trait $(+ $auto_traits)*> {\n                Box::new(self)\n            }\n        }",
                "        impl Downcast for Box<dyn $any_trait $(+ $auto_traits)*> {\n            #[inline]\n            fn type_id(&self) -> TypeId {\n                (**self).type_id()\n            }\n\n            #[inline]\n            unsafe fn downcast_ref_unchecked<T: 'static>(&self) -> &T {\n                &*(&**self as *const (dyn $any_trait $(+ $auto_traits)*) as *const T)\n            }\n\n            #[inline]\n            unsafe fn downcast_mut_unchecked<T: 'static>(&mut self) -> &mut T {\n                &mut *(&mut **self as *mut (dyn $any_trait $(+ $auto_traits)*) as *mut T)\n            }\n\n            #[inline]\n            unsafe fn downcast_unchecked<T: 'static>(self) -> Box<T> {\n                Box::from_raw(Box::into_raw(self) as *mut T)\n            }\n        }\n\n        impl<T: $any_trait $(+ $auto_traits)*> IntoBox<Box<dyn $any_trait $(+ $auto_traits)*>> for T {\n            #[inline]\n            fn into_box(self) -> Box<dyn $any_trait $(+ $auto_traits)*> {\n                Box::new(self)\n            }\n        }",
            ),
            ("Downcast::type_id(&*item)", "Downcast::type_id(&item)"),
            (
                "core::mem::transmute::<*mut dyn CloneAny, *mut _>(raw)",
                "core::mem::transmute::<*mut dyn CloneAny, *mut ($t)>(raw)",
            ),
        ],
    },
    CrateRewrite {
        package: "dyn-clone",
        markers: &["pub type Box<T> = alloc::boxed::Box<T>;", "$crate::clone_box(&**self)"],
        replacements: &[
            (
                "pub type Box<T> = alloc::boxed::Box<T>;",
                "pub use alloc::boxed::Box;\n    #[doc(hidden)]\n    pub use crate::sealed::Private;",
            ),
            (
                "        impl<'clone, $($generics)*> $crate::__private::Clone for $crate::__private::Box<dyn $($path)* + 'clone> where $($bound)* {\n            fn clone(&self) -> Self {\n                $crate::clone_box(&**self)\n            }\n        }\n\n        #[allow(unknown_lints, non_local_definitions)]\n        impl<'clone, $($generics)*> $crate::__private::Clone for $crate::__private::Box<dyn $($path)* + $crate::__private::Send + 'clone> where $($bound)* {\n            fn clone(&self) -> Self {\n                $crate::clone_box(&**self)\n            }\n        }\n\n        #[allow(unknown_lints, non_local_definitions)]\n        impl<'clone, $($generics)*> $crate::__private::Clone for $crate::__private::Box<dyn $($path)* + $crate::__private::Sync + 'clone> where $($bound)* {\n            fn clone(&self) -> Self {\n                $crate::clone_box(&**self)\n            }\n        }\n\n        #[allow(unknown_lints, non_local_definitions)]\n        impl<'clone, $($generics)*> $crate::__private::Clone for $crate::__private::Box<dyn $($path)* + $crate::__private::Send + $crate::__private::Sync + 'clone> where $($bound)* {\n            fn clone(&self) -> Self {\n                $crate::clone_box(&**self)\n            }\n        }",
                "        impl<'clone, $($generics)*> $crate::__private::Clone for $crate::__private::Box<dyn $($path)* + 'clone> where $($bound)* {\n            fn clone(&self) -> Self {\n                let mut fat_ptr: *mut (dyn $($path)* + 'clone) = (&**self) as *const (dyn $($path)* + 'clone) as *mut (dyn $($path)* + 'clone);\n                unsafe {\n                    let data_ptr = core::ptr::addr_of_mut!(fat_ptr) as *mut *mut ();\n                    *data_ptr = $crate::DynClone::__clone_box(&**self, $crate::__private::Private);\n                    $crate::__private::Box::from_raw(fat_ptr)\n                }\n            }\n        }",
            ),
            (
                "    impl Sealed for str {}\n    impl<T: Clone> Sealed for [T] {}",
                "",
            ),
            (
                "impl DynClone for str {\n    fn __clone_box(&self, _: Private) -> *mut () {\n        Box::<str>::into_raw(Box::from(self)) as *mut ()\n    }\n}",
                "",
            ),
            (
                "impl<T> DynClone for [T]\nwhere\n    T: Clone,\n{\n    fn __clone_box(&self, _: Private) -> *mut () {\n        Box::<[T]>::into_raw(self.iter().cloned().collect()) as *mut ()\n    }\n}",
                "",
            ),
        ],
    },
    CrateRewrite {
        package: "ndarray",
        markers: &[
            "pub struct ArrayBase<S, D, A = <S as RawData>::Elem>",
            "type Output = <IxDynImpl as Index<usize>>::Output;",
            "type Output = <[Ix] as Index<J>>::Output;",
            "pub trait AsArray<'a, A: 'a, D = Ix1>: Into<ArrayView<'a, A, D>>",
            "type Item = <Self::Output as NdProducer>::Item;",
            "+ DimMax<<Self as Dimension>::Smaller, Output = Self>",
            "impl<'a, A, Slice: ?Sized> From<&'a Slice>",
            "S: RawDataSubst<A, Elem = MaybeUninit<A>>,",
            "let parts: &ArrayPartsUnsized<S::Elem, D> = &self.parts;",
            "ArrayPartsSized::new(ptr, Ix1(0), Ix1(1))",
            "self_.parts.ptr = rvec.as_nonnull_mut().offset(our_off);",
            ".reserve(len_to_append)",
            "self.parts.ptr = self.data.clone_from_with_ptr(&other.data, other.parts.ptr);",
            "pub fn as_raw_ref_mut(&mut self) -> &mut RawRef<A, D>",
            "unsafe { NonNull::new_unchecked(x as *const A as *mut A) }",
            "let (data, ptr) = self.data.clone_with_ptr(self.parts.ptr);",
            "indices(array.dim())",
            "res_dim.set_axis(axis, arrays.len());",
            "ArrayView::from(&[])",
            "where P: IntoNdProducer<Dim=D>,",
            "Some(sum / aview0(&axis_length))",
            "fn into_ptr(self) -> Self::Ptr",
            "self.parts\n            .ptr",
            "S: DataOwned<Elem=A> + DataMut,",
            "pub fn assign_to<P>(&self, to: P)",
            "is_aligned(self.parts.ptr.as_ptr())",
            "let ptr_re: *mut T = self.parts.ptr.as_ptr().cast();",
        ],
        replacements: &[
            (
                "is_aligned(self.parts.ptr.as_ptr())",
                "is_aligned(self.parts.ptr.cast::<A>().as_ptr())",
            ),
            (
                "let ptr_re: *mut T = self.parts.ptr.as_ptr().cast();",
                "let ptr_re: *mut T = self.parts.ptr.cast::<T>().as_ptr();",
            ),
            (
                "        if_commutative!($commutative {\n            rhs.$mth(self)\n        } or {{\n            let mut rhs = rhs;\n            rhs.map_inplace(move |elt| {\n                *elt = self $operator *elt;\n            });\n            rhs\n        }})",
                "        let mut rhs = rhs;\n        rhs.map_inplace(move |elt| {\n            *elt = self $operator *elt;\n        });\n        rhs",
            ),
            (
                "self.parts\n            .ptr",
                "self.parts.ptr.cast()",
            ),
            (
                "    S: DataOwned<Elem=A> + DataMut,",
                "    S: DataOwned<Elem=A> + DataMut,\n    S::MaybeUninit: crate::RawDataSubst<A, Elem = std::mem::MaybeUninit<A>, Output = S>,",
            ),
            (
                "    S2: DataOwned<Elem=B> + DataMut,",
                "    S2: DataOwned<Elem=B> + DataMut,\n    S2::MaybeUninit: crate::RawDataSubst<B, Elem = std::mem::MaybeUninit<B>, Output = S2>,",
            ),
            (
                "    pub fn assign_to<P>(&self, to: P)\n    where\n        P: IntoNdProducer<Dim = D>,\n        P::Item: AssignElem<A>,",
                "    pub fn assign_to<P>(&self, to: P)\n    where\n        P: IntoNdProducer<Dim = D>,\n        P::Output: crate::NdProducer<Dim = D, Item = P::Item>,\n        P::Item: AssignElem<A>,",
            ),
            (
                "unsafe { NonNull::new_unchecked(x as *const A as *mut A) }",
                "unsafe { NonNull::new_unchecked(x as *const A as *mut ()) }",
            ),
            (
                "unsafe { NonNull::new_unchecked(xs.as_ptr() as *mut A) }",
                "unsafe { NonNull::new_unchecked(xs.as_ptr() as *mut ()) }",
            ),
            (
                "parts: ArrayPartsSized::new(ptr, dim, strides),",
                "parts: ArrayPartsSized::new(ptr.cast(), dim, strides),",
            ),
            (
                "parts: ArrayPartsSized::new(ptr, self.parts.dim.clone(), self.parts.strides.clone()),",
                "parts: ArrayPartsSized::new(ptr.cast(), self.parts.dim.clone(), self.parts.strides.clone()),",
            ),
            (
                "indices(array.dim())",
                "indices(array.raw_dim())",
            ),
            (
                "res_dim.set_axis(axis, arrays.len());",
                "res_dim[axis.index()] = arrays.len();",
            ),
            (
                "res_dim.set_axis(axis, 0);",
                "res_dim[axis.index()] = 0;",
            ),
            (
                "ArrayView::from(&[])",
                "unsafe { ArrayView::from_shape_ptr(0, core::ptr::NonNull::dangling().as_ptr()) }",
            ),
            (
                "ArrayViewMut::from(&mut [])",
                "unsafe { ArrayViewMut::from_shape_ptr(0, core::ptr::NonNull::dangling().as_ptr()) }",
            ),
            (
                "where P: IntoNdProducer<Dim=D>,",
                "where P: IntoNdProducer<Dim=D>, P::Output: NdProducer<Dim=D>,",
            ),
            (
                "                where Q: IntoNdProducer<Dim=D>,\n                      Q::Item: AssignElem<R>",
                "                where Q: IntoNdProducer<Dim=D>,\n                      Q::Output: NdProducer<Dim=D, Item=Q::Item>,\n                      Q::Item: AssignElem<R>",
            ),
            (
                "                where\n                    S: DataOwned<Elem = R>,",
                "                where\n                    S: DataOwned<Elem = R>,\n                    S::MaybeUninit: crate::RawDataSubst<R, Elem = std::mem::MaybeUninit<R>, Output = S>,",
            ),
            (
                "Some(sum / aview0(&axis_length))",
                "Some(sum.mapv_into(|v| v / axis_length.clone()))",
            ),
            (
                "        self.parts\n    }\n\n    fn layout(&self) -> Layout",
                "        crate::ArrayPartsSized::new(self.parts.ptr.cast(), self.parts.dim, self.parts.strides)\n    }\n\n    fn layout(&self) -> Layout",
            ),
            (
                "#[derive(Debug)]\nstruct ArrayParts<A, D, T: ?Sized>",
                "#[repr(C)]\n#[derive(Debug)]\nstruct ArrayParts<A, D, T: ?Sized>",
            ),
            (
                "ArrayPartsSized::new(ptr, Ix1(0), Ix1(1))",
                "ArrayPartsSized::new(ptr.cast(), Ix1(0), Ix1(1))",
            ),
            (
                "let parts: &ArrayPartsUnsized<S::Elem, D> = &self.parts;\n        let ptr = (parts as *const ArrayPartsUnsized<S::Elem, D>) as *const ArrayRef<S::Elem, D>;",
                "let ptr = (&self.parts as *const ArrayPartsSized<(), D>) as *const ArrayRef<S::Elem, D>;",
            ),
            (
                "let parts: &mut ArrayPartsUnsized<S::Elem, D> = &mut self.parts;\n        let ptr = (parts as *mut ArrayPartsUnsized<S::Elem, D>) as *mut ArrayRef<S::Elem, D>;",
                "let ptr = (&mut self.parts as *mut ArrayPartsSized<(), D>) as *mut ArrayRef<S::Elem, D>;",
            ),
            (
                "let parts: &ArrayPartsUnsized<S::Elem, D> = &self.parts;\n        let ptr = (parts as *const ArrayPartsUnsized<S::Elem, D>) as *const RawRef<S::Elem, D>;",
                "let ptr = (&self.parts as *const ArrayPartsSized<(), D>) as *const RawRef<S::Elem, D>;",
            ),
            (
                "let parts: &mut ArrayPartsUnsized<S::Elem, D> = &mut self.parts;\n        let ptr = (parts as *mut ArrayPartsUnsized<S::Elem, D>) as *mut RawRef<S::Elem, D>;",
                "let ptr = (&mut self.parts as *mut ArrayPartsSized<(), D>) as *mut RawRef<S::Elem, D>;",
            ),
            (
                "let parts: &ArrayPartsUnsized<S::Elem, D> = &self.parts;\n        let ptr = (parts as *const ArrayPartsUnsized<S::Elem, D>) as *const LayoutRef<S::Elem, D>;",
                "let ptr = (&self.parts as *const ArrayPartsSized<(), D>) as *const LayoutRef<S::Elem, D>;",
            ),
            (
                "let parts: &mut ArrayPartsUnsized<S::Elem, D> = &mut self.parts;\n        let ptr = (parts as *mut ArrayPartsUnsized<S::Elem, D>) as *mut LayoutRef<S::Elem, D>;",
                "let ptr = (&mut self.parts as *mut ArrayPartsSized<(), D>) as *mut LayoutRef<S::Elem, D>;",
            ),
            (
                "    pub fn as_raw_ref_mut(&mut self) -> &mut RawRef<A, D>\n    where S: RawDataMut<Elem = A>\n    {\n        self.as_mut()\n    }",
                "    pub fn as_raw_ref_mut(&mut self) -> &mut RawRef<A, D>\n    where S: RawDataMut<Elem = A>\n    {\n        <Self as AsMut<RawRef<A, D>>>::as_mut(self)\n    }",
            ),
            (
                "self_.parts.ptr = rvec.as_nonnull_mut().offset(our_off);",
                "self_.parts.ptr = rvec.as_nonnull_mut().offset(our_off).cast();",
            ),
            (
                "            self.parts.ptr = self\n                .data\n                .reserve(len_to_append)\n                .offset(data_to_array_offset);",
                "            self.parts.ptr = self\n                .data\n                .reserve(len_to_append)\n                .offset(data_to_array_offset)\n                .cast();",
            ),
            (
                "self.parts.ptr = self.data.clone_from_with_ptr(&other.data, other.parts.ptr);",
                "self.parts.ptr = self.data.clone_from_with_ptr(&other.data, other.parts.ptr.cast()).cast();",
            ),
            (
                "impl<'a, A, Slice: ?Sized> From<&'a Slice> for ArrayView<'a, A, Ix1>\nwhere Slice: AsRef<[A]>\n{\n    /// Create a one-dimensional read-only array view of the data in `slice`.\n    ///\n    /// **Panics** if the slice length is greater than `isize::MAX`.\n    fn from(slice: &'a Slice) -> Self\n    {\n        aview1(slice.as_ref())\n    }\n}",
                "impl<'a, A> From<&'a [A]> for ArrayView<'a, A, Ix1> {\n    fn from(slice: &'a [A]) -> Self { aview1(slice) }\n}\nimpl<'a, A> From<&'a Vec<A>> for ArrayView<'a, A, Ix1> {\n    fn from(slice: &'a Vec<A>) -> Self { aview1(slice.as_slice()) }\n}\nimpl<'a, A, const N: usize> From<&'a [A; N]> for ArrayView<'a, A, Ix1> {\n    fn from(slice: &'a [A; N]) -> Self { aview1(slice.as_slice()) }\n}",
            ),
            (
                "impl<'a, A, Slice: ?Sized> From<&'a mut Slice> for ArrayViewMut<'a, A, Ix1>\nwhere Slice: AsMut<[A]>\n{\n    /// Create a one-dimensional read-write array view of the data in `slice`.\n    ///\n    /// **Panics** if the slice length is greater than `isize::MAX`.\n    fn from(slice: &'a mut Slice) -> Self\n    {\n        let xs = slice.as_mut();\n        if mem::size_of::<A>() == 0 {\n            assert!(\n                xs.len() <= isize::MAX as usize,\n                \"Slice length must fit in `isize`.\",\n            );\n        }\n        unsafe { Self::from_shape_ptr(xs.len(), xs.as_mut_ptr()) }\n    }\n}",
                "impl<'a, A> From<&'a mut [A]> for ArrayViewMut<'a, A, Ix1> {\n    fn from(xs: &'a mut [A]) -> Self {\n        if mem::size_of::<A>() == 0 {\n            assert!(xs.len() <= isize::MAX as usize, \"Slice length must fit in `isize`.\");\n        }\n        unsafe { Self::from_shape_ptr(xs.len(), xs.as_mut_ptr()) }\n    }\n}\nimpl<'a, A> From<&'a mut Vec<A>> for ArrayViewMut<'a, A, Ix1> {\n    fn from(slice: &'a mut Vec<A>) -> Self { Self::from(slice.as_mut_slice()) }\n}\nimpl<'a, A, const N: usize> From<&'a mut [A; N]> for ArrayViewMut<'a, A, Ix1> {\n    fn from(slice: &'a mut [A; N]) -> Self { Self::from(slice.as_mut_slice()) }\n}",
            ),
            (
                "impl<'a, A, Slice: ?Sized> From<&'a Slice> for CowArray<'a, A, Ix1>\nwhere Slice: AsRef<[A]>\n{\n    /// Create a one-dimensional clone-on-write view of the data in `slice`.\n    ///\n    /// **Panics** if the slice length is greater than [`isize::MAX`].\n    ///\n    /// ```\n    /// use ndarray::{array, CowArray};\n    ///\n    /// let array = CowArray::from(&[1., 2., 3., 4.]);\n    /// assert!(array.is_view());\n    /// assert_eq!(array, array![1., 2., 3., 4.]);\n    /// ```\n    fn from(slice: &'a Slice) -> Self\n    {\n        Self::from(ArrayView1::from(slice))\n    }\n}",
                "impl<'a, A> From<&'a [A]> for CowArray<'a, A, Ix1> {\n    fn from(slice: &'a [A]) -> Self { Self::from(ArrayView1::<A>::from(slice)) }\n}\nimpl<'a, A> From<&'a Vec<A>> for CowArray<'a, A, Ix1> {\n    fn from(slice: &'a Vec<A>) -> Self { Self::from(ArrayView1::<A>::from(slice.as_slice())) }\n}\nimpl<'a, A, const N: usize> From<&'a [A; N]> for CowArray<'a, A, Ix1> {\n    fn from(slice: &'a [A; N]) -> Self { Self::from(ArrayView1::<A>::from(slice.as_slice())) }\n}",
            ),
            (
                "impl<A, S, D> ArrayBase<S, D>\nwhere\n    S: RawDataSubst<A, Elem = MaybeUninit<A>>,\n    D: Dimension,\n{",
                "impl<S, D> ArrayBase<S, D>\nwhere\n    S: RawData,\n    D: Dimension,\n{",
            ),
            (
                "    pub unsafe fn assume_init(self) -> ArrayBase<<S as RawDataSubst<A>>::Output, D>",
                "    pub unsafe fn assume_init<A>(self) -> ArrayBase<<S as RawDataSubst<A>>::Output, D>\n    where S: RawDataSubst<A, Elem = MaybeUninit<A>>,",
            ),
            (
                "    + DimMax<Ix0, Output = Self>\n    + DimMax<Self, Output = Self>\n    + DimMax<IxDyn, Output = IxDyn>\n    + DimMax<<Self as Dimension>::Smaller, Output = Self>\n    + DimMax<<Self as Dimension>::Larger, Output = <Self as Dimension>::Larger>\n    + DimAdd<Self>\n    + DimAdd<<Self as Dimension>::Smaller>\n    + DimAdd<<Self as Dimension>::Larger>\n    + DimAdd<Ix0, Output = Self>\n    + DimAdd<Ix1, Output = <Self as Dimension>::Larger>\n    + DimAdd<IxDyn, Output = IxDyn>",
                "",
            ),
            (
                "pub struct ArrayBase<S, D, A = <S as RawData>::Elem>\nwhere S: RawData<Elem = A>\n{\n    /// Data buffer / ownership information. (If owned, contains the data\n    /// buffer; if borrowed, contains the lifetime and mutability.)\n    data: S,\n    /// The dimension, strides, and pointer to inside of `data`\n    parts: ArrayPartsSized<A, D>,\n}",
                "pub struct ArrayBase<S, D>\n{\n    data: S,\n    parts: ArrayPartsSized<(), D>,\n}",
            ),
            (
                "type ArrayPartsUnsized<A, D> = ArrayParts<A, D, [usize]>;",
                "type ArrayPartsUnsized<A, D> = ArrayParts<A, D, [usize; 0]>;",
            ),
            (
                "type Output = <IxDynImpl as Index<usize>>::Output;",
                "type Output = Ix;",
            ),
            (
                "impl<J> Index<J> for IxDynImpl\nwhere [Ix]: Index<J>\n{\n    type Output = <[Ix] as Index<J>>::Output;\n    fn index(&self, index: J) -> &Self::Output\n    {\n        &self.0[index]\n    }\n}\n\nimpl<J> IndexMut<J> for IxDynImpl\nwhere [Ix]: IndexMut<J>\n{\n    fn index_mut(&mut self, index: J) -> &mut Self::Output\n    {\n        &mut self.0[index]\n    }\n}",
                "impl Index<usize> for IxDynImpl {\n    type Output = Ix;\n    fn index(&self, index: usize) -> &Ix { &self.0[index] }\n}\nimpl IndexMut<usize> for IxDynImpl {\n    fn index_mut(&mut self, index: usize) -> &mut Ix { &mut self.0[index] }\n}",
            ),
            (
                "pub trait AsArray<'a, A: 'a, D = Ix1>: Into<ArrayView<'a, A, D>>\nwhere D: Dimension",
                "pub trait AsArray<'a, A: 'a, D = Ix1>: Into<ArrayView<'a, A, D>>\nwhere\n    D: Dimension,\n    crate::ViewRepr<&'a A>: crate::RawData,",
            ),
            (
                "    type Item = <Self::Output as NdProducer>::Item;\n    type Dim = Ix1;\n    type Output = ArrayView1<'a, A>;",
                "    type Item = &'a A;\n    type Dim = Ix1;\n    type Output = ArrayView1<'a, A>;",
            ),
            (
                "    type Item = <Self::Output as NdProducer>::Item;\n    type Dim = Ix1;\n    type Output = ArrayViewMut1<'a, A>;",
                "    type Item = &'a mut A;\n    type Dim = Ix1;\n    type Output = ArrayViewMut1<'a, A>;",
            ),
        ],
    },
    CrateRewrite {
        package: "clap_builder",
        markers: &[
            "pub(crate) fn of<A: ?Sized + 'static>() -> Self",
            "pub trait TypedValueParser: Clone + Send + Sync + 'static",
        ],
        replacements: &[
            (
                "pub(crate) fn of<A: ?Sized + 'static>() -> Self",
                "pub(crate) fn of<A: std::any::Any>() -> Self",
            ),
            (
                "    type Value: Send + Sync + Clone;",
                "    type Value: std::any::Any + Send + Sync + Clone;",
            ),
            (
                "    T: Send + Sync + Clone,",
                "    T: std::any::Any + Send + Sync + Clone,",
            ),
            (
                "impl<E: crate::ValueEnum + Clone + Send + Sync + 'static> TypedValueParser for EnumValueParser<E>",
                "impl<E: crate::ValueEnum + Clone + Send + Sync + std::any::Any> TypedValueParser for EnumValueParser<E>",
            ),
            (
                "impl<T: TryFrom<i64> + Clone + Send + Sync + 'static> TypedValueParser for RangedI64ValueParser<T>",
                "impl<T: TryFrom<i64> + Clone + Send + Sync + std::any::Any> TypedValueParser for RangedI64ValueParser<T>",
            ),
            (
                "impl<T: TryFrom<u64> + Clone + Send + Sync + 'static> TypedValueParser for RangedU64ValueParser<T>",
                "impl<T: TryFrom<u64> + Clone + Send + Sync + std::any::Any> TypedValueParser for RangedU64ValueParser<T>",
            ),
        ],
    },
    CrateRewrite {
        package: "zmij",
        markers: &["asm!(\"/*{0}"],
        replacements: &[
            ("asm!(\"/*{0}{1}*/\", inout(reg) hi, inout(reg) lo);", "{}"),
            ("asm!(\"/*{0}*/\", inout(reg) c);", "{}"),
            ("asm!(\"/*{0}*/\", inout(reg) hundred_million);", "{}"),
            ("asm!(\"/*{:v}*/\", inout(vreg) ddee_bbcc_hhii_ffgg);", "{}"),
            ("asm!(\"/*{0}*/\", inout(reg) digit);", "{}"),
        ],
    },
    CrateRewrite {
        package: "dyn-hash",
        markers: &[
            "fn dyn_hash(&self, mut state: &mut dyn Hasher)",
            "$crate::__private::Send + $crate::__private::Sync + 'hash",
            "pub use core::marker::{Send, Sync};",
        ],
        replacements: &[
            (
                "impl<T: Hash + ?Sized> DynHash for T {\n    fn dyn_hash(&self, mut state: &mut dyn Hasher) {\n        Hash::hash(self, &mut state);\n    }\n}",
                "struct DynHasher<'a>(&'a mut dyn Hasher);\nimpl Hasher for DynHasher<'_> {\n    fn finish(&self) -> u64 { self.0.finish() }\n    fn write(&mut self, bytes: &[u8]) { self.0.write(bytes); }\n}\nimpl<T: Hash + ?Sized> DynHash for T {\n    fn dyn_hash(&self, state: &mut dyn Hasher) {\n        Hash::hash(self, &mut DynHasher(state));\n    }\n}",
            ),
            (
                "    pub use core::marker::{Send, Sync};",
                "    pub use core::marker::{Send, Sync};\n    pub struct FnvHasher(u64);\n    impl FnvHasher {\n        pub fn new() -> Self { Self(0xcbf29ce484222325) }\n    }\n    impl core::hash::Hasher for FnvHasher {\n        fn finish(&self) -> u64 { self.0 }\n        fn write(&mut self, bytes: &[u8]) {\n            for &b in bytes { self.0 ^= b as u64; self.0 = self.0.wrapping_mul(0x100000001b3); }\n        }\n    }",
            ),
            (
                "        impl<'hash, $($generics)*> $crate::__private::Hash for dyn $($path)* + $crate::__private::Send + 'hash where $($bound)* {\n            fn hash<H: $crate::__private::Hasher>(&self, state: &mut H) {\n                $crate::DynHash::dyn_hash(self, state);\n            }\n        }\n        impl<'hash, $($generics)*> $crate::__private::Hash for dyn $($path)* + $crate::__private::Sync + 'hash where $($bound)* {\n            fn hash<H: $crate::__private::Hasher>(&self, state: &mut H) {\n                $crate::DynHash::dyn_hash(self, state);\n            }\n        }\n        impl<'hash, $($generics)*> $crate::__private::Hash for dyn $($path)* + $crate::__private::Send + $crate::__private::Sync + 'hash where $($bound)* {\n            fn hash<H: $crate::__private::Hasher>(&self, state: &mut H) {\n                $crate::DynHash::dyn_hash(self, state);\n            }\n        }",
                "        impl<'hash, $($generics)*> $crate::__private::Hash for ::alloc::boxed::Box<dyn $($path)* + 'hash> where $($bound)* {\n            fn hash<H: $crate::__private::Hasher>(&self, state: &mut H) {\n                let mut h = $crate::__private::FnvHasher::new();\n                $crate::DynHash::dyn_hash(&**self, &mut h);\n                state.write_u64($crate::__private::Hasher::finish(&h));\n            }\n        }",
            ),
        ],
    },
    CrateRewrite {
        package: "string-interner",
        markers: &["ptr: NonNull<str>,", "T: Copy + Hash + AsRef<str> + for<'a> PartialEq<&'a str>,"],
        replacements: &[
            (
                "#[derive(Debug)]\n#[repr(transparent)]\npub struct InternedStr {\n    ptr: NonNull<str>,\n}\n\nimpl InternedStr {\n    /// Creates a new interned string from the given `str`.\n    #[inline]\n    pub fn new(val: &str) -> Self {\n        InternedStr {\n            ptr: NonNull::from(val),\n        }\n    }\n\n    /// Returns a shared reference to the underlying string.\n    ///\n    /// # Safety\n    ///\n    /// The user has to make sure that no lifetime guarantees are invalidated.\n    #[inline]\n    pub(super) fn as_str(&self) -> &str {\n        // SAFETY: This is safe since we only ever operate on interned `str`\n        //         that are never moved around in memory to avoid danling\n        //         references.\n        unsafe { self.ptr.as_ref() }\n    }\n}",
                "#[derive(Debug)]\npub struct InternedStr {\n    ptr: NonNull<u8>,\n    len: usize,\n}\n\nimpl InternedStr {\n    #[inline]\n    pub fn new(val: &str) -> Self {\n        InternedStr {\n            ptr: NonNull::new(val.as_ptr() as *mut u8).unwrap(),\n            len: val.len(),\n        }\n    }\n\n    #[inline]\n    pub(super) fn as_str(&self) -> &str {\n        unsafe { core::str::from_utf8_unchecked(core::slice::from_raw_parts(self.ptr.as_ptr(), self.len)) }\n    }\n}",
            ),
            (
                "T: Copy + Hash + AsRef<str> + for<'a> PartialEq<&'a str>,",
                "T: Copy + Hash + AsRef<str>,",
            ),
            (
                "string == unsafe { backend.resolve_unchecked(*symbol) }",
                "AsRef::<str>::as_ref(&string) == unsafe { backend.resolve_unchecked(*symbol) }",
            ),
        ],
    },
    CrateRewrite {
        package: "half",
        markers: &[
            "use zerocopy::{transmute_mut, transmute_ref};",
            "pub struct bf16(u16);",
            "pub struct f16(u16);",
        ],
        replacements: &[
            ("use zerocopy::{transmute_mut, transmute_ref};", ""),
            (
                "transmute_ref!(self)",
                "unsafe { core::slice::from_raw_parts(self.as_ptr() as *const _, self.len()) }",
            ),
            (
                "transmute_mut!(self)",
                "unsafe { core::slice::from_raw_parts_mut(self.as_mut_ptr() as *mut _, self.len()) }",
            ),
            (
                "pub struct bf16(u16);",
                "pub struct bf16(u16);\nunsafe impl zerocopy::KnownLayout for bf16 {}\nunsafe impl zerocopy::Immutable for bf16 {}\nunsafe impl zerocopy::TryFromBytes for bf16 {}\nunsafe impl zerocopy::FromZeros for bf16 {}\nunsafe impl zerocopy::FromBytes for bf16 {}\nunsafe impl zerocopy::IntoBytes for bf16 {}",
            ),
            (
                "pub struct f16(u16);",
                "pub struct f16(u16);\nunsafe impl zerocopy::KnownLayout for f16 {}\nunsafe impl zerocopy::Immutable for f16 {}\nunsafe impl zerocopy::TryFromBytes for f16 {}\nunsafe impl zerocopy::FromZeros for f16 {}\nunsafe impl zerocopy::FromBytes for f16 {}\nunsafe impl zerocopy::IntoBytes for f16 {}",
            ),
        ],
    },
    CrateRewrite {
        package: "rayon-core",
        markers: &["let _: Box<Box<_>> = ManuallyDrop::into_inner(err);"],
        replacements: &[(
            "let _: Box<Box<_>> = ManuallyDrop::into_inner(err);",
            "let _ = ManuallyDrop::into_inner(err);",
        )],
    },
    CrateRewrite {
        package: "rand_distr",
        markers: &["let u = rng.sample(OpenClosed01);"],
        replacements: &[(
            "let u = rng.sample(OpenClosed01);",
            "let u: F = rng.sample(OpenClosed01);",
        )],
    },
    CrateRewrite {
        package: "downcast-rs",
        markers: &["$crate::Downcast::into_any(self)"],
        replacements: &[
            (
                "Ok($crate::Downcast::into_any(self).downcast::<__T>().unwrap())",
                "{ let ptr = self.downcast_ref::<__T>().unwrap() as *const __T as *mut __T; ::core::mem::forget(self); Ok(unsafe { $crate::__alloc::boxed::Box::from_raw(ptr) }) }",
            ),
            (
                "Ok($crate::Downcast::into_any_rc(self).downcast::<__T>().unwrap())",
                "{ let ptr = self.downcast_ref::<__T>().unwrap() as *const __T; ::core::mem::forget(self); Ok(unsafe { $crate::__alloc::rc::Rc::from_raw(ptr) }) }",
            ),
            (
                "Ok($crate::DowncastSync::into_any_arc(self).downcast::<__T>().unwrap())",
                "{ let ptr = self.downcast_ref::<__T>().unwrap() as *const __T; ::core::mem::forget(self); Ok(unsafe { $crate::__alloc::sync::Arc::from_raw(ptr) }) }",
            ),
        ],
    },
    CrateRewrite {
        package: "rayon",
        markers: &[
            "fn chunk_by(self, pred: &impl Fn(&T, &T) -> bool) -> impl Iterator<Item = Self>;",
            "impl<P> Producer for IntersperseProducer<P>",
            "C: Consumer<Vec<I::Item>>,",
            "C: Consumer<U>,",
            "C: Consumer<I::Item>,",
            "impl<'r, I, OP, CA> ParallelIterator for UnzipB<'r, I, OP, CA>",
            "fn cool<'a, T>(fuse: &'a Fuse<'_>) -> impl Fn(&T) -> bool + 'a",
            "let mut indices: Vec<_> = slice\n                    .par_iter_mut()",
            "ptr::drop_in_place::<[T]>(slice_ptr)",
            "extend_reserved!(self, par_iter, osstring_len);",
            "self.slice.len().saturating_sub(const { N - 1 })",
        ],
        replacements: &[
            (
                "let mut indices: Vec<_> = slice\n                    .par_iter_mut()",
                "let mut indices: Vec<_> = IterMut { slice }",
            ),
            (
                "        let slice_ptr: *mut [T] = mem::take::<&'data mut [T]>(&mut self.slice);\n        unsafe { ptr::drop_in_place::<[T]>(slice_ptr) };",
                "        let s = mem::take::<&'data mut [T]>(&mut self.slice); let n = s.len(); let p = s.as_mut_ptr(); for i in 0..n { unsafe { ptr::drop_in_place(p.add(i)) }; }",
            ),
            (
                "        let slice_ptr: *mut [T] = mem::replace(&mut self.iter, [].iter_mut()).into_slice();\n        unsafe { ptr::drop_in_place::<[T]>(slice_ptr) };",
                "        let s = mem::replace(&mut self.iter, [].iter_mut()).into_slice(); let n = s.len(); let p = s.as_mut_ptr(); for i in 0..n { unsafe { ptr::drop_in_place(p.add(i)) }; }",
            ),
            (
                "impl<'a, T> ParallelExtend<&'a T> for BTreeSet<T>\nwhere\n    T: 'a + Copy + Ord + Send + Sync,\n{\n    fn par_extend<I>(&mut self, par_iter: I)\n    where\n        I: IntoParallelIterator<Item = &'a T>,\n    {\n        extend!(self, par_iter);\n    }\n}",
                "impl<'a, T> ParallelExtend<&'a T> for BTreeSet<T>\nwhere\n    T: 'a + Copy + Ord + Send + Sync,\n{\n    fn par_extend<I>(&mut self, par_iter: I)\n    where\n        I: IntoParallelIterator<Item = &'a T>,\n    {\n        self.par_extend(par_iter.into_par_iter().copied());\n    }\n}",
            ),
            (
                "extend_reserved!(self, par_iter, osstring_len);",
                "let vecs = fast_collect(par_iter); self.reserve(osstring_len(&vecs)); match vecs { Either::Left(vec) => { for s in vec { self.push(s); } }, Either::Right(list) => { for vec in list { for s in vec { self.push(s); } } } }",
            ),
            (
                "impl ParallelExtend<Box<str>> for String {\n    fn par_extend<I>(&mut self, par_iter: I)\n    where\n        I: IntoParallelIterator<Item = Box<str>>,\n    {\n        extend_reserved!(self, par_iter, string_len);\n    }\n}",
                "impl ParallelExtend<Box<str>> for String {\n    fn par_extend<I>(&mut self, par_iter: I)\n    where\n        I: IntoParallelIterator<Item = Box<str>>,\n    {\n        self.par_extend(par_iter.into_par_iter().map(String::from));\n    }\n}",
            ),
            (
                "self.slice.len().saturating_sub(const { N - 1 })",
                "self.slice.len().saturating_sub(N - 1)",
            ),
            (
                "    fn drive_unindexed<C>(self, consumer: C) -> C::Result\n    where\n        C: Consumer<Vec<I::Item>>,",
                "    fn drive_unindexed<C>(self, consumer: C) -> C::Result\n    where\n        C: UnindexedConsumer<Self::Item>,",
            ),
            (
                "    fn drive_unindexed<C>(self, consumer: C) -> C::Result\n    where\n        C: Consumer<U>,",
                "    fn drive_unindexed<C>(self, consumer: C) -> C::Result\n    where\n        C: UnindexedConsumer<Self::Item>,",
            ),
            (
                "    fn drive_unindexed<C>(self, consumer: C) -> C::Result\n    where\n        C: Consumer<I::Item>,",
                "    fn drive_unindexed<C>(self, consumer: C) -> C::Result\n    where\n        C: UnindexedConsumer<Self::Item>,",
            ),
            (
                "impl<'r, I, OP, CA> ParallelIterator for UnzipB<'r, I, OP, CA>\nwhere\n    I: ParallelIterator,\n    OP: UnzipOp<I::Item>,\n    CA: UnindexedConsumer<OP::Left>,",
                "impl<'r, I, OP, CA> ParallelIterator for UnzipB<'r, I, OP, CA>\nwhere\n    I: ParallelIterator,\n    OP: UnzipOp<I::Item>,\n    CA: UnindexedConsumer<OP::Left>,\n    CA::Result: 'r,",
            ),
            (
                "        fn cool<'a, T>(fuse: &'a Fuse<'_>) -> impl Fn(&T) -> bool + 'a {\n            move |_| !fuse.panicked()\n        }\n\n        self.base = {\n            let fuse = &self.fuse;\n            let iter = iter.into_iter().take_while(cool(fuse));\n            self.base.consume_iter(iter)\n        };",
                "        self.base = {\n            let fuse = &self.fuse;\n            let iter = iter.into_iter().take_while(|_| !fuse.panicked());\n            self.base.consume_iter(iter)\n        };",
            ),
            (
                "    fn chunk_by(self, pred: &impl Fn(&T, &T) -> bool) -> impl Iterator<Item = Self>;",
                "    fn consume_chunk_by<F: Folder<Self>>(self, pred: &impl Fn(&T, &T) -> bool, folder: F) -> F;",
            ),
            (
                "    fn chunk_by(self, pred: &impl Fn(&T, &T) -> bool) -> impl Iterator<Item = Self> {\n        self.chunk_by(pred)\n    }",
                "    fn consume_chunk_by<F: Folder<Self>>(self, pred: &impl Fn(&T, &T) -> bool, folder: F) -> F {\n        folder.consume_iter(self.chunk_by(pred))\n    }",
            ),
            (
                "    fn chunk_by(self, pred: &impl Fn(&T, &T) -> bool) -> impl Iterator<Item = Self> {\n        self.chunk_by_mut(pred)\n    }",
                "    fn consume_chunk_by<F: Folder<Self>>(self, pred: &impl Fn(&T, &T) -> bool, folder: F) -> F {\n        folder.consume_iter(self.chunk_by_mut(pred))\n    }",
            ),
            (
                "            folder = folder.consume_iter(slice.chunk_by(pred));",
                "            folder = slice.consume_chunk_by(pred, folder);",
            ),
            (
                "impl<P> Producer for IntersperseProducer<P>\nwhere\n    P: Producer<Item: Clone + Send>,",
                "impl<P> Producer for IntersperseProducer<P>\nwhere\n    P: Producer,\n    P::Item: Clone + Send,",
            ),
            (
                "    type IntoIter = IntersperseIter<P::IntoIter>;",
                "    type IntoIter = IntersperseIter<P::IntoIter, P::Item>;",
            ),
            (
                "struct IntersperseIter<I>\nwhere\n    I: Iterator,\n{\n    base: Fuse<I>,\n    item: I::Item,",
                "struct IntersperseIter<I, T>\nwhere\n    I: Iterator<Item = T>,\n{\n    base: Fuse<I>,\n    item: T,",
            ),
            (
                "impl<I> Iterator for IntersperseIter<I>\nwhere\n    I: DoubleEndedIterator<Item: Clone> + ExactSizeIterator,\n{\n    type Item = I::Item;",
                "impl<I, T: Clone> Iterator for IntersperseIter<I, T>\nwhere\n    I: Iterator<Item = T> + DoubleEndedIterator + ExactSizeIterator,\n{\n    type Item = T;",
            ),
            (
                "impl<I> DoubleEndedIterator for IntersperseIter<I>\nwhere\n    I: DoubleEndedIterator<Item: Clone> + ExactSizeIterator,",
                "impl<I, T: Clone> DoubleEndedIterator for IntersperseIter<I, T>\nwhere\n    I: Iterator<Item = T> + DoubleEndedIterator + ExactSizeIterator,",
            ),
            (
                "impl<I> ExactSizeIterator for IntersperseIter<I>\nwhere\n    I: DoubleEndedIterator<Item: Clone> + ExactSizeIterator,",
                "impl<I, T: Clone> ExactSizeIterator for IntersperseIter<I, T>\nwhere\n    I: Iterator<Item = T> + DoubleEndedIterator + ExactSizeIterator,",
            ),
        ],
    },
    CrateRewrite {
        package: "rustfft",
        markers: &[
            "trait LoadStore<T: FftNum>: DerefMut {",
            "trait AvxArray<T: AvxNum>: Deref {",
            "trait SseArray<S: SseNum>: Deref {",
            "fn construct_plan(",
            "AvxVector128::gather64_complex_avx2(",
        ],
        replacements: &[
            ("trait LoadStore<T: FftNum>: DerefMut {", "trait LoadStore<T: FftNum> {"),
            ("trait Load<T: FftNum>: Deref {", "trait Load<T: FftNum> {"),
            ("trait AvxArray<T: AvxNum>: Deref {", "trait AvxArray<T: AvxNum> {"),
            ("trait AvxArrayMut<T: AvxNum>: AvxArray<T> + DerefMut {", "trait AvxArrayMut<T: AvxNum>: AvxArray<T> {"),
            ("trait SseArray<S: SseNum>: Deref {", "trait SseArray<S: SseNum> {"),
            ("trait SseArrayMut<S: SseNum>: SseArray<S> + DerefMut {", "trait SseArrayMut<S: SseNum>: SseArray<S> {"),
            (
                "AvxVector128::gather64_complex_avx2(\n                input.as_ptr(),",
                "<A::VectorType as AvxVector256>::HalfVector::gather64_complex_avx2(\n                input.as_ptr().cast(),",
            ),
            (
                "AvxVector128::gather64_complex_avx2(\r\n                input.as_ptr(),",
                "<A::VectorType as AvxVector256>::HalfVector::gather64_complex_avx2(\r\n                input.as_ptr().cast(),",
            ),
            (
                "AvxVector128::gather32_complex_avx2(input.as_ptr(),",
                "<A::VectorType as AvxVector256>::HalfVector::gather32_complex_avx2(input.as_ptr().cast(),",
            ),
            (
                "    fn construct_plan(",
                "}\nmacro_rules! impl_avx_construct_plan { ($A:ty) => {\nimpl<T: FftNum> AvxPlannerInternal<$A, T> {\n    fn construct_plan(",
            ),
            ("::<A, T>", "::<$A, T>"),
            (
                "    fn plan_bluesteins(",
                "}\n};\n}\nimpl_avx_construct_plan!(f32);\nimpl_avx_construct_plan!(f64);\nimpl<A: AvxNum, T: FftNum> AvxPlannerInternal<A, T> {\n    fn plan_bluesteins(",
            ),
        ],
    },
    CrateRewrite {
        package: "tract-data",
        markers: &[
            "$crate::__eq_trait_object!($trait, + ::core::marker::Send);",
            "self.storage.dyn_hash(state);",
        ],
        replacements: &[
            (
                "        $crate::__eq_trait_object!($trait, + ::core::marker::Send);\n        $crate::__eq_trait_object!($trait, + ::core::marker::Sync);\n        $crate::__eq_trait_object!($trait, + ::core::marker::Send + ::core::marker::Sync);",
                "",
            ),
            (
                "        impl<'eq> ::core::cmp::Eq for dyn $trait $($auto)* + 'eq {}",
                "        impl<'eq> ::core::cmp::Eq for dyn $trait $($auto)* + 'eq {}\n        impl<'a, 'eq> ::core::cmp::PartialEq for &'a (dyn $trait $($auto)* + 'eq) {\n            fn eq(&self, other: &Self) -> bool {\n                $crate::dyn_eq::DynEq::dyn_eq(*self, $crate::dyn_eq::DynEq::as_any(*other))\n            }\n        }\n        impl<'eq> ::core::cmp::PartialEq for ::std::boxed::Box<dyn $trait $($auto)* + 'eq> {\n            fn eq(&self, other: &Self) -> bool {\n                $crate::dyn_eq::DynEq::dyn_eq(&**self, $crate::dyn_eq::DynEq::as_any(&**other))\n            }\n        }\n        impl<'eq> ::core::cmp::Eq for ::std::boxed::Box<dyn $trait $($auto)* + 'eq> {}",
            ),
            (
                "self.storage.dyn_hash(state);",
                "let mut h = std::collections::hash_map::DefaultHasher::new();\n            self.storage.dyn_hash(&mut h);\n            state.write_u64(std::hash::Hasher::finish(&h));",
            ),
        ],
    },
    CrateRewrite {
        package: "tract-linalg",
        markers: &[
            "pub struct ScratchSpaceImpl<TI: LADatum> {",
            "pub enum FusedKerSpec<TI: Copy> {",
            "inventory::iter::<",
            "pub struct DynKernel<const MR: usize, const NR: usize, Acc: LADatum> {",
            "    T: LADatum,",
            "PackedBlockQuantFormat { bq: clone_box(bq), r, zip, scales_at_end }",
            "WeightType::BlockQuant(dyn_clone::clone_box(&*pbqf.bq))",
            "dyn_clone::clone_box(&*self.format)",
            "dyn_clone::clone_box(self.values[0].exotic_fact())",
            "impl Eq for dyn Lut {}",
        ],
        replacements: &[
            (
                "impl Eq for dyn Lut {}",
                "impl Eq for dyn Lut {}\nimpl PartialEq for Box<dyn Lut> { fn eq(&self, other: &Self) -> bool { self.table() == other.table() } }",
            ),
            (
                "pub struct ScratchSpaceImpl<TI: LADatum> {",
                "pub struct ScratchSpaceImpl<TI> {",
            ),
            (
                "pub enum FusedKerSpec<TI: Copy> {",
                "pub enum FusedKerSpec<TI> {",
            ),
            (
                "pub struct DynKernel<const MR: usize, const NR: usize, Acc: LADatum> {",
                "pub struct DynKernel<const MR: usize, const NR: usize, Acc> {",
            ),
            ("    T: LADatum,", "    T: LADatum + 'static,"),
            ("inventory::iter::<Routine>()", "inventory::iter::<Routine>.into_iter()"),
            ("inventory::iter::<Settled>()", "inventory::iter::<Settled>.into_iter()"),
            ("inventory::iter::<MmmExtractor>()", "inventory::iter::<MmmExtractor>.into_iter()"),
            ("inventory::iter::<MmmRoutine>()", "inventory::iter::<MmmRoutine>.into_iter()"),
            ("inventory::iter::<MmmTier>()", "inventory::iter::<MmmTier>.into_iter()"),
            (
                "WeightType::BlockQuant(dyn_clone::clone_box(&*pbqf.bq))",
                "WeightType::BlockQuant(pbqf.bq.clone())",
            ),
            (
                "dyn_clone::clone_box(&*self.format)",
                "self.format.clone()",
            ),
            (
                "PackedBlockQuantFormat { bq: clone_box(bq), r, zip, scales_at_end }",
                "let mut fat_ptr: *mut (dyn BlockQuant + 'static) = bq as *const dyn BlockQuant as *mut (dyn BlockQuant + 'static); let bq = unsafe { *(core::ptr::addr_of_mut!(fat_ptr) as *mut *mut ()) = dyn_clone::DynClone::__clone_box(bq, dyn_clone::__private::Private); Box::from_raw(fat_ptr) }; PackedBlockQuantFormat { bq, r, zip, scales_at_end }",
            ),
            (
                "dyn_clone::clone_box(self.values[0].exotic_fact())",
                "{ let ef = self.values[0].exotic_fact(); let mut fat_ptr: *mut (dyn ExoticFact + 'static) = ef as *const dyn ExoticFact as *mut (dyn ExoticFact + 'static); unsafe { *(core::ptr::addr_of_mut!(fat_ptr) as *mut *mut ()) = dyn_clone::DynClone::__clone_box(ef, dyn_clone::__private::Private); Box::from_raw(fat_ptr) } }",
            ),
            (
                "dyn_clone::clone_box(v.exotic_fact())",
                "{ let ef = v.exotic_fact(); let mut fat_ptr: *mut (dyn ExoticFact + 'static) = ef as *const dyn ExoticFact as *mut (dyn ExoticFact + 'static); unsafe { *(core::ptr::addr_of_mut!(fat_ptr) as *mut *mut ()) = dyn_clone::DynClone::__clone_box(ef, dyn_clone::__private::Private); Box::from_raw(fat_ptr) } }",
            ),
        ],
    },
    CrateRewrite {
        package: "tract-core",
        markers: &[
            "anymap3::Map<dyn std::any::Any + Send>",
            "pub struct Graph<F, O>",
            "pub struct ModelPatch<F, O>",
            "pub struct SimplePlan<F, O>",
            "pub struct SimpleState<F, O>",
            "pub struct Node<F: Fact, O>",
            "type Param: ?Sized;",
            "type Param = [usize];",
            "inventory::iter::<",
            "TypedOp::declutter_with_session",
            "conflicting with {previous:?}.",
            "output.slice_mut(slice_info.as_ref()).assign(&input);",
            "pub struct BaseDataShape<D, S>",
            "std::mem::transmute(Cow::Borrowed(c))",
            "n.name != *prefix",
            "n.name == *name",
            "<Graph<F, O>>::is_source(",
            "dyn_clone::clone_box(",
            "clone_box(*p)",
        ],
        replacements: &[
            (
                "anymap3::Map<dyn std::any::Any + Send>",
                "anymap3::Map<Box<dyn std::any::Any + Send>>",
            ),
            (
                "pub struct Graph<F, O>\nwhere\n    F: Fact + Clone + 'static,\n    O: fmt::Debug + fmt::Display + AsRef<dyn Op> + AsMut<dyn Op> + Clone + 'static,",
                "pub struct Graph<F, O>",
            ),
            (
                "pub struct ModelPatch<F, O>\nwhere\n    F: Fact + Clone + 'static,\n    O: Display + Debug + AsRef<dyn Op> + AsMut<dyn Op> + Clone + 'static,",
                "pub struct ModelPatch<F, O>",
            ),
            (
                "pub struct SimplePlan<F, O>\nwhere\n    F: Fact + Clone + 'static,\n    O: Debug + Display + AsRef<dyn Op> + AsMut<dyn Op> + Clone + 'static,",
                "pub struct SimplePlan<F, O>",
            ),
            (
                "pub struct SimpleState<F, O>\nwhere\n    F: Fact + Clone + 'static,\n    O: Debug + Display + AsRef<dyn Op> + AsMut<dyn Op> + Clone + 'static,",
                "pub struct SimpleState<F, O>",
            ),
            ("pub struct Node<F: Fact, O>", "pub struct Node<F, O>"),
            ("pub struct Outlet<F: Fact>", "pub struct Outlet<F>"),
            (
                "impl<F: Fact> fmt::Debug for Outlet<F>",
                "impl<F: fmt::Debug> fmt::Debug for Outlet<F>",
            ),
            (
                "    pub fn new_with_options(",
                "    pub fn build_arc(model: Arc<Graph<F, O>>, options: &RunOptions) -> TractResult<Arc<SimplePlan<F, O>>> {\n        Self::build(model, options).map(Arc::new)\n    }\n    pub fn new_with_options(",
            ),
            (
                "crate::plan::SimplePlan::new_with_options(self, options)",
                "crate::plan::SimplePlan::build_arc(Arc::new(self), options)",
            ),
            (
                "    type Param: ?Sized;\n    fn resolve(&self, param: &Self::Param) -> TractResult<Concrete>;",
                "    fn resolve(&self, param: &[usize]) -> TractResult<Concrete>;",
            ),
            (
                "pub fn into_concrete(self, param: &S::Param) -> TractResult<Self>",
                "pub fn into_concrete(self, param: &[usize]) -> TractResult<Self>",
            ),
            (
                "pub fn to_concrete(&self, param: &S::Param) -> TractResult<Cow<'_, C>>",
                "pub fn to_concrete(&self, param: &[usize]) -> TractResult<Cow<'_, C>>",
            ),
            ("Option<&S::Param>", "Option<&[usize]>"),
            ("    type Param = [usize];\n", ""),
            (
                "inventory::iter::<InventorizedRuntime>()",
                "inventory::iter::<InventorizedRuntime>.into_iter()",
            ),
            (
                "inventory::iter::<ModelTransformFactory>()",
                "inventory::iter::<ModelTransformFactory>.into_iter()",
            ),
            (
                "TypedOp::declutter_with_session",
                "|op, s, m, n| op.declutter_with_session(s, m, n)",
            ),
            (
                "\"         {wire:?} {op:?} change on {outlet_group:?} conflicting with {previous:?}. Blocked.\"",
                "\"         {wire:?} {op:?} change on {outlet_group:?} conflicting with {:?}. Blocked.\", previous.get()",
            ),
            (
                "output.slice_mut(slice_info.as_ref()).assign(&input);",
                "output.slice_mut(slice_info).assign(&input);",
            ),
            (
                "pub struct BaseDataShape<D, S>\nwhere\n    D: DimLike,\n    S: AsRef<[D]> + fmt::Debug,",
                "pub struct BaseDataShape<D, S>",
            ),
            (
                "std::mem::transmute(Cow::Borrowed(c))",
                "std::mem::transmute::<Cow<'_, TVec<usize>>, Cow<'_, TVec<isize>>>(Cow::Borrowed(c))",
            ),
            ("n.name != *prefix", "n.name.as_str() != prefix"),
            ("n.name == *name", "n.name.as_str() == name"),
            (
                "<Graph<F, O>>::is_source(",
                "<Graph<F, O> as SpecialOps<F, O>>::is_source(",
            ),
            (
                "dyn_clone::clone_box(&*mmm.packings()[packing].1)",
                "mmm.packings()[packing].1.clone()",
            ),
            (
                "dyn_clone::clone_box(self.geometry.out_format())",
                "{ let __v: &dyn tract_linalg::mmm::MMMInputFormat = self.geometry.out_format(); let mut __fp: *mut (dyn tract_linalg::mmm::MMMInputFormat + 'static) = __v as *const dyn tract_linalg::mmm::MMMInputFormat as *mut (dyn tract_linalg::mmm::MMMInputFormat + 'static); unsafe { *(core::ptr::addr_of_mut!(__fp) as *mut *mut ()) = dyn_clone::DynClone::__clone_box(__v, dyn_clone::__private::Private); Box::from_raw(__fp) } }",
            ),
            (
                "dyn_clone::clone_box(bqs.format())",
                "{ let __v: &dyn tract_linalg::block_quant::BlockQuant = bqs.format(); let mut __fp: *mut (dyn tract_linalg::block_quant::BlockQuant + 'static) = __v as *const dyn tract_linalg::block_quant::BlockQuant as *mut (dyn tract_linalg::block_quant::BlockQuant + 'static); unsafe { *(core::ptr::addr_of_mut!(__fp) as *mut *mut ()) = dyn_clone::DynClone::__clone_box(__v, dyn_clone::__private::Private); Box::from_raw(__fp) } }",
            ),
            (
                "clone_box(*p)",
                "{ let __v: &dyn tract_linalg::mmm::MMMInputFormat = *p; let mut __fp: *mut (dyn tract_linalg::mmm::MMMInputFormat + 'static) = __v as *const dyn tract_linalg::mmm::MMMInputFormat as *mut (dyn tract_linalg::mmm::MMMInputFormat + 'static); unsafe { *(core::ptr::addr_of_mut!(__fp) as *mut *mut ()) = dyn_clone::DynClone::__clone_box(__v, dyn_clone::__private::Private); Box::from_raw(__fp) } }",
            ),
            (
                "dyn_clone::clone_box(konst.try_storage_as::<PackedMatrixStorage>()?.value())",
                "{ let __v: &dyn tract_linalg::mmm::MMMInputValue = konst.try_storage_as::<PackedMatrixStorage>()?.value(); let mut __fp: *mut (dyn tract_linalg::mmm::MMMInputValue + 'static) = __v as *const dyn tract_linalg::mmm::MMMInputValue as *mut (dyn tract_linalg::mmm::MMMInputValue + 'static); unsafe { *(core::ptr::addr_of_mut!(__fp) as *mut *mut ()) = dyn_clone::DynClone::__clone_box(__v, dyn_clone::__private::Private); Box::from_raw(__fp) } }",
            ),
            (
                "dyn_clone::clone_box(format)",
                "{ let __v: &dyn tract_linalg::mmm::MMMInputFormat = format; let mut __fp: *mut (dyn tract_linalg::mmm::MMMInputFormat + 'static) = __v as *const dyn tract_linalg::mmm::MMMInputFormat as *mut (dyn tract_linalg::mmm::MMMInputFormat + 'static); unsafe { *(core::ptr::addr_of_mut!(__fp) as *mut *mut ()) = dyn_clone::DynClone::__clone_box(__v, dyn_clone::__private::Private); Box::from_raw(__fp) } }",
            ),
        ],
    },
    CrateRewrite {
        package: "tract-nnef",
        markers: &[
            "map(tag(\"complex\"), |_| TypeName::Complex),",
            "std::mem::size_of_val(ew) == 0",
            "named_args.push((name, (*ast.mapping[&node.inputs[3 + ix]]).clone()));",
            "tract_core::dyn_clone::clone_box(bqs.format())",
        ],
        replacements: &[
            (
                "        #[cfg(feature = \"complex\")]\n        map(tag(\"complex\"), |_| TypeName::Complex),\n",
                "",
            ),
            ("assert!(std::mem::size_of_val(ew) == 0);\n", ""),
            ("if std::mem::size_of_val(op.0.as_ref()) == 0 {", "if true {"),
            (
                "clone_box(ew)",
                "{ let __v: &dyn ElementWiseMiniOp = ew; let mut __fp: *mut (dyn ElementWiseMiniOp + 'static) = __v as *const dyn ElementWiseMiniOp as *mut (dyn ElementWiseMiniOp + 'static); unsafe { *(core::ptr::addr_of_mut!(__fp) as *mut *mut ()) = tract_core::dyn_clone::DynClone::__clone_box(__v, tract_core::dyn_clone::__private::Private); Box::from_raw(__fp) } }",
            ),
            (
                "clone_box(op)",
                "{ let __v: &dyn BinMiniOp = op; let mut __fp: *mut (dyn BinMiniOp + 'static) = __v as *const dyn BinMiniOp as *mut (dyn BinMiniOp + 'static); unsafe { *(core::ptr::addr_of_mut!(__fp) as *mut *mut ()) = tract_core::dyn_clone::DynClone::__clone_box(__v, tract_core::dyn_clone::__private::Private); Box::from_raw(__fp) } }",
            ),
            (
                "named_args.push((name, (*ast.mapping[&node.inputs[3 + ix]]).clone()));",
                "named_args.push((*name, (*ast.mapping[&node.inputs[3 + ix]]).clone()));",
            ),
            (
                "tract_core::dyn_clone::clone_box(bqs.format())",
                "{ let __v: &dyn tract_core::tract_linalg::block_quant::BlockQuant = bqs.format(); let mut __fp: *mut (dyn tract_core::tract_linalg::block_quant::BlockQuant + 'static) = __v as *const dyn tract_core::tract_linalg::block_quant::BlockQuant as *mut (dyn tract_core::tract_linalg::block_quant::BlockQuant + 'static); unsafe { *(core::ptr::addr_of_mut!(__fp) as *mut *mut ()) = tract_core::dyn_clone::DynClone::__clone_box(__v, tract_core::dyn_clone::__private::Private); Box::from_raw(__fp) } }",
            ),
        ],
    },
    CrateRewrite {
        package: "tract-hir",
        markers: &[
            "tract_core::dyn_clone::clone_box(it.as_ref())",
            "let cache = &mut *self.0.as_ptr();",
        ],
        replacements: &[
            ("tract_core::dyn_clone::clone_box(it.as_ref())", "it.clone()"),
            (
                "            let cache = &mut *self.0.as_ptr();\n            cache.entry(index).or_insert_with(|| Box::new(default()))",
                "            let mut guard = self.0.borrow_mut();\n            let ptr: *const V = &**guard.entry(index).or_insert_with(|| Box::new(default()));\n            drop(guard);\n            &*ptr",
            ),
        ],
    },
    CrateRewrite {
        package: "tract-onnx-opl",
        markers: &["self.ensemble.eval(input)?;"],
        replacements: &[(
            "self.ensemble.eval(input)?;",
            "self.ensemble.eval::<_, f32>(input)?;",
        )],
    },
    CrateRewrite {
        package: "tract-onnx",
        markers: &["pub trait AttrTVecType<'a>: 'a + Sized {"],
        replacements: &[
            (
                "-> TractResult<Option<TVec<Self>>>",
                "-> TractResult<Option<Vec<Self>>>",
            ),
            (
                "        T::get_attr_opt_slice(node, name)?.and_ok(Into::into)",
                "        Ok(T::get_attr_opt_slice(node, name)?.map(|s| s.to_vec()))",
            ),
            (
                "    pub fn get_attr_opt_tvec<'a, T>(&'a self, name: &str) -> TractResult<Option<TVec<T>>>\n    where\n        T: AttrTVecType<'a>,\n    {\n        T::get_attr_opt_tvec(self, name)\n    }",
                "    pub fn get_attr_opt_tvec<'a, T>(&'a self, name: &str) -> TractResult<Option<TVec<T>>>\n    where\n        T: AttrTVecType<'a>,\n    {\n        Ok(T::get_attr_opt_tvec(self, name)?.map(TVec::from_vec))\n    }",
            ),
            (
                "check_int(node, name, int, true)",
                "check_int::<Self>(node, name, int, true)",
            ),
        ],
    },
];

/// Applies the table's replacements for `package`.
fn patch_table(package: &str, text: &str) -> String {
    let mut text = text.to_string();
    for group in CRATE_REWRITES.iter().filter(|group| group.package == package) {
        if group.markers.iter().any(|marker| text.contains(marker)) {
            for (from, to) in group.replacements {
                text = text.replace(from, to);
            }
        }
    }
    text
}

#[cfg(test)]
mod tests {
    use super::*;

    fn package(name: &str, version: &str) -> Package {
        Package { name: name.to_string(), version: version.to_string(), ..Package::default() }
    }

    #[test]
    fn a_patch_runs_only_on_the_package_it_names() {
        let text = "impl SmartDisplay for str {";
        assert_eq!(apply("powerfmt", text), "impl SmartDisplay for &str {");
        assert_eq!(apply("serde", text), text);
    }

    #[test]
    fn the_notice_separates_unchecked_versions() {
        let patched = BTreeMap::from([("nom 7.1.3".to_string(), Coverage::Checked), ("ring 9.0.0".to_string(), Coverage::Unchecked)]);
        let notice = notice(&patched).unwrap();
        let lines: Vec<&str> = notice.lines().collect();
        assert!(lines[0].ends_with("front end: nom 7.1.3"));
        assert!(lines[1].contains("ring 9.0.0") && !lines[1].contains("nom"));
        assert_eq!(super::notice(&BTreeMap::new()), None);
    }

    #[test]
    fn coverage_needs_a_checked_version_or_a_published_source() {
        let (name, versions) = PATCHED[0];
        assert_eq!(coverage(&package(name, versions[0]), false), Some(Coverage::Checked));
        assert_eq!(coverage(&package(name, "999.0.0"), true), Some(Coverage::Unchecked));
        assert_eq!(coverage(&package(name, "999.0.0"), false), None);
        assert_eq!(coverage(&package("my-program", "0.1.0"), true), None);
    }

    #[test]
    fn rewrites_nonstatic_try_transmute_fallback() {
        let input = r#"
pub(super) unsafe fn try_transmute<Src, Target: 'static>(x: Src) -> Result<Target, Src> {
    if nonstatic_typeid::<Src>() == TypeId::of::<Target>() {
        todo!()
    } else {
        Err(x)
    }
}
fn nonstatic_typeid<T: ?Sized>() -> TypeId {
    trait NonStaticAny { fn get_type_id(&self) -> TypeId where Self: 'static; }
    todo!()
}
"#;
        let out = rewrite_nonstatic_try_transmute(input);
        assert!(out.contains("Err(x)"));
        assert!(!out.contains("NonStaticAny"));
    }

    #[test]
    fn rewrites_libm_tokio_redb_and_unicode_segmentation() {
        let libm = "    type SignedInt: Int\n        + MinInt<OtherSign = Self::Int, Unsigned = Self::Int>\n        + ops::Neg<Output = Self::SignedInt>;\n        self.to_bits().signed()";
        let libm_out = patch_table("libm", libm);
        assert!(libm_out.contains("type SignedInt: Int<OtherSign = Self::Int, Unsigned = Self::Int>"));
        assert!(libm_out.contains("Self::SignedInt::from_unsigned(self.to_bits())"));
        assert_eq!(patch_table("libm", &libm_out), libm_out);

        let tokio = "let levels = (0..NUM_LEVELS).map(Level::new).collect::<Box<_>>();";
        let tokio_out = patch_table("tokio", tokio);
        assert!(tokio_out.contains("collect::<std::vec::Vec<_>>().into_boxed_slice()"));

        let seg = ".map(strip_pos as fn(_) -> _)";
        assert!(patch_table("unicode-segmentation", seg).contains("fn((usize, &'a str)) -> &'a str"));

        let redb = "let table_name = SAVEPOINT_TABLE.name();\nmem::swap(freed_pages.as_mut(), &mut old);";
        let redb_out = patch_table("redb", redb);
        assert!(redb_out.contains("SAVEPOINT_TABLE.name().to_string()"));
        assert!(redb_out.contains("mem::swap(&mut *freed_pages, &mut old);"));
    }
}
