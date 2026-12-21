# Corpus: the top crates on crates.io, compiled by Danger's Rust dialect

`scripts/corpus.sh` writes this page; do not edit it by hand. Each crate is compiled as a library,
unproved, with its dependencies from `corpus/crates.lock`, its default features and Cargo's
unified features, and no build script or procedural macro run.
Compiler: the fork's dev compiler 8f727489220da140.

**86 of 200 crates compile (43.0%).** Counting the 38 versions that are only dependencies: 101 of 238.
Leaving out the 15 procedural macro crates, which run at build time and never compile with Danger: 86 of 185 (46.5%). A crate's build script never runs, so the `cfg`s it would print are off.
Before: 71 of 200 (35.5%).
Newly compiling: aho-corasick, const-oid, futures-channel, futures-core, futures-io, futures-sink, heck, memchr, regex, regex-automata, rustls-pki-types, smallvec, sync_wrapper, tinyvec, zeroize.

## First causes

A crate's first cause is the first error its own compile gave. A crate whose dependency failed
is counted under "dependency" here, and under its dependencies' causes in the next table.

| Cause | Tier | Crates | Examples |
|---|---|---|---|
| dependency |  | 67 | syn, hashbrown, rand, thiserror, quote |
| proc macro | large | 16 | thiserror-impl, proc-macro2, serde_derive, rustversion, yoke-derive |
| other | other | 11 | winnow, rustix, bytes, mio, futures-task |
| unsized types (`str`, `[T]`, `dyn` as types) | large | 5 | socket2, anyhow, lock_api, litemap, phf_shared |
| std gap: missing API | large | 4 | cc, parking_lot_core, uuid, webpki-roots |
| const generics wider than 64 bits | medium | 3 | zerocopy, time-core, deranged |
| build script output (`OUT_DIR`) | large | 2 | cpufeatures, serde_core |
| trait resolution gaps | large | 2 | tracing-core, stable_deref_trait |
| module behind a macro or `#[path]` | medium | 1 | getrandom |
| `Drop` and linearity rules | medium | 1 | writeable |
| `repr(packed)` | medium | 1 | r-efi |
| unsupported syntax | medium | 1 | num-bigint |

## What would unlock the most crates

A crate's blockers are its own first cause and every first cause of a failed crate below it.
"Blocks" counts the crates that have the cause among their blockers. "Unlocks alone" counts those
for which it is the only blocker, so fixing it leaves them with none known; each may still stop at a
cause its first error hid. "Greedy" fixes causes in the order that unlocks the most crates at each
step, and gives the running total of crates that compile.

| Cause | Tier | Blocks | Unlocks alone | Greedy total | Greedy % |
|---|---|---|---|---|---|
| proc macro | large | 49 | 24 | 110 | 55.0% |
| other | other | 33 | 19 | 131 | 65.5% |
| unsized types (`str`, `[T]`, `dyn` as types) | large | 31 | 8 | 142 | 71.0% |
| trait resolution gaps | large | 21 | 2 | 152 | 76.0% |
| `Drop` and linearity rules | medium | 11 | 1 | 162 | 81.0% |
| build script output (`OUT_DIR`) | large | 13 | 6 | 171 | 85.5% |
| unsupported syntax | medium | 9 | 3 | 179 | 89.5% |
| const generics wider than 64 bits | medium | 7 | 5 | 186 | 93.0% |
| module behind a macro or `#[path]` | medium | 8 | 3 | 192 | 96.0% |
| std gap: missing API | large | 7 | 4 | 199 | 99.5% |
| `repr(packed)` | medium | 1 | 1 | 200 | 100.0% |

## Unsupported features named in the source

A text scan of each crate's `.rs` files outside `tests/`, `benches/` and `examples/`. It counts code
behind any `cfg`, so it is an upper bound on what a compile would hit.

| Feature | Crates |
|---|---|
| repr(C) enum | 23 |
| core::arch | 20 |
| union | 16 |
| catch_unwind | 16 |
| extern "C" | 14 |
| repr(packed) | 14 |
| include! | 13 |
| static mut | 10 |
| include_bytes! | 10 |
| asm! | 8 |

## Every crate

| Rank | Crate | Version | Result | First error |
|---|---|---|---|---|
| 1 | syn | 3.0.10 | dependency | needs proc-macro2, quote |
| 2 | hashbrown | 0.17.2 | dependency | needs allocator-api2 |
| 3 | getrandom | 0.4.4 | module behind a macro or `#[path]` | no file was read for this module; if a macro leads to it, see docs/MACROS.md |
| 4 | rand_core | 0.10.1 | compiles |  |
| 5 | rand | 0.10.5 | dependency | needs chacha20, getrandom |
| 6 | bitflags | 2.13.2 | compiles |  |
| 7 | base64 | 0.23.1 | compiles |  |
| 8 | thiserror | 2.0.21 | dependency | needs thiserror-impl |
| 9 | thiserror-impl | 2.0.21 | proc macro |  |
| 10 | windows-sys | 0.101.0 | compiles |  |
| 11 | cpufeatures | 0.3.2 | build script output (`OUT_DIR`) | no macro named `include` is in scope |
| 12 | quote | 1.0.47 | dependency | needs proc-macro2 |
| 13 | libc | 0.2.192 | compiles |  |
| 14 | indexmap | 2.15.0 | dependency | needs hashbrown |
| 15 | proc-macro2 | 1.0.107 | proc macro | nothing named `proc_macro` is in scope |
| 16 | unicode-ident | 1.0.27 | compiles |  |
| 17 | memchr | 2.8.4 | compiles |  |
| 18 | cfg-if | 1.0.5 | compiles |  |
| 19 | itertools | 0.16.0 | dependency | needs either |
| 20 | digest | 0.11.3 | dependency | needs block-buffer, crypto-common, ctutils |
| 21 | serde_json | 1.0.157 | dependency | needs serde_core |
| 22 | block-buffer | 0.12.3 | dependency | needs hybrid-array |
| 23 | itoa | 1.0.19 | compiles |  |
| 24 | serde | 1.0.230 | dependency | needs serde_core |
| 25 | crypto-common | 0.2.2 | dependency | needs hybrid-array |
| 26 | serde_derive | 1.0.230 | proc macro |  |
| 27 | sha2 | 0.11.3 | dependency | needs cpufeatures, digest |
| 28 | serde_core | 1.0.230 | build script output (`OUT_DIR`) | no macro named `include` is in scope |
| 29 | log | 0.4.35 | compiles |  |
| 30 | cc | 1.15.0 | std gap: missing API | `BoxOsStr` doesn't implement `Borrow<RefOsStr>` |
| 31 | rand_chacha | 0.10.1 | dependency | needs ppv-lite86 |
| 32 | once_cell | 1.21.4 | compiles |  |
| 33 | smallvec | 1.16.7 | compiles |  |
| 34 | shlex | 2.0.1 | compiles |  |
| 35 | winnow | 1.0.5 | other | this needs a type annotation |
| 36 | autocfg | 1.5.2 | compiles |  |
| 37 | regex-syntax | 0.8.12 | compiles |  |
| 38 | rustix | 1.1.6 | other | can't read /home/builder/corpus/runs/84gGSr/src/rustix-1.1.6/rustix-1.1.6/src/backend.rt: No such file or dire |
| 39 | heck | 0.5.0 | compiles |  |
| 40 | socket2 | 0.6.7 | unsized types (`str`, `[T]`, `dyn` as types) | this has no size, so it has to be behind a reference, or in a type such as `Box` |
| 41 | zmij | 1.0.23 | compiles |  |
| 42 | foldhash | 0.2.0 | compiles |  |
| 43 | regex-automata | 0.4.19 | compiles |  |
| 44 | toml_datetime | 1.1.3+spec-1.1.0 | dependency | needs serde_core |
| 45 | linux-raw-sys | 0.12.1 | compiles |  |
| 46 | aho-corasick | 1.1.5 | compiles |  |
| 47 | equivalent | 1.0.3 | compiles |  |
| 48 | find-msvc-tools | 0.1.18 | compiles |  |
| 49 | pin-project-lite | 0.2.19 | compiles |  |
| 50 | bytes | 1.12.2 | other | this member's type isn't that of `std::fmt::Write::write_fmt` |
| 51 | http | 1.6.0 | dependency | needs bytes |
| 52 | zerocopy | 0.8.66 | const generics wider than 64 bits | not supported yet: const parameters other than `bool`, `char` and integers of up to 64 bits |
| 53 | regex | 1.13.2 | compiles |  |
| 54 | typenum | 1.20.1 | compiles |  |
| 55 | num-traits | 0.2.19 | compiles |  |
| 56 | mio | 1.2.6 | other | this type or trait has no member `last_os_error` |
| 57 | miniz_oxide | 0.9.1 | compiles |  |
| 58 | synstructure | 0.14.0 | dependency | needs proc-macro2, quote, syn |
| 59 | futures-core | 0.3.34 | compiles |  |
| 60 | toml | 1.2.3+spec-1.1.0 | dependency | needs serde_core, serde_spanned, toml_datetime, toml_parser, winnow |
| 61 | futures-util | 0.3.34 | dependency | needs futures-macro, futures-task |
| 62 | rustc-hash | 2.1.5 | compiles |  |
| 63 | futures-task | 0.3.34 | other | a borrowed value doesn't live long enough |
| 64 | errno | 0.3.15 | compiles |  |
| 65 | version_check | 0.9.5 | compiles |  |
| 66 | either | 1.19.0 | other | this member's type isn't that of `std::io::output::Write::write_fmt` |
| 67 | tokio | 1.54.2 | dependency | needs bytes, mio, socket2 |
| 68 | slab | 0.4.12 | compiles |  |
| 69 | fastrand | 2.5.0 | compiles |  |
| 70 | anyhow | 1.0.105 | unsized types (`str`, `[T]`, `dyn` as types) | this has no size, so it has to be behind a reference, or in a type such as `Box` |
| 71 | percent-encoding | 2.3.2 | compiles |  |
| 72 | semver | 1.0.28 | compiles |  |
| 73 | parking_lot_core | 0.10.0 | std gap: missing API | `Atomic<*mut ThreadData>` has no method `fetch_byte_sub` in scope |
| 74 | rustversion | 1.0.23 | proc macro |  |
| 75 | http-body | 1.1.0 | dependency | needs bytes, http |
| 76 | generic-array | 1.4.5 | dependency | needs rustversion |
| 77 | ryu | 1.0.23 | compiles |  |
| 78 | toml_edit | 0.25.22+spec-1.1.0 | dependency | needs indexmap, toml_datetime, toml_parser, winnow |
| 79 | hyper | 1.13.1 | dependency | needs bytes, h2, http-body, http, tokio |
| 80 | parking_lot | 0.13.0 | dependency | needs lock_api, parking_lot_core |
| 81 | tinystr | 0.8.5 | dependency | needs displaydoc, zerovec |
| 82 | lock_api | 0.5.0 | unsized types (`str`, `[T]`, `dyn` as types) | the address, the size and the type's name of a `?Sized` value aren't supported yet |
| 83 | zerovec | 0.11.9 | dependency | needs yoke, zerofrom, zerovec-derive |
| 84 | rustls | 0.23.49 | dependency | needs aws-lc-rs, rustls-webpki |
| 85 | icu_provider | 2.4.0 | dependency | needs displaydoc, icu_locale_core, writeable, yoke, zerofrom, zerotrie, zerovec |
| 86 | untrusted | 0.9.0 | compiles |  |
| 87 | yoke | 0.8.4 | dependency | needs stable_deref_trait, yoke-derive, zerofrom |
| 88 | yoke-derive | 0.8.4 | proc macro |  |
| 89 | tracing | 0.1.45 | dependency | needs tracing-attributes, tracing-core |
| 90 | icu_collections | 2.4.0 | dependency | needs displaydoc, potential_utf, yoke, zerofrom, zerovec |
| 91 | tracing-core | 0.1.37 | trait resolution gaps | `Self` doesn't implement `Any`, since `Self` doesn't implement `Spelled` |
| 92 | zerovec-derive | 0.11.7 | proc macro |  |
| 93 | futures-channel | 0.3.34 | compiles |  |
| 94 | crossbeam-utils | 0.8.23 | other | this type has a written `Drop`, so a field can't be moved by itself; if `drop` has no body, use a pattern that |
| 95 | futures-sink | 0.3.34 | compiles |  |
| 96 | icu_properties_data | 2.4.0 | compiles |  |
| 97 | icu_properties | 2.4.0 | dependency | needs displaydoc, icu_collections, icu_locale_core, icu_provider, zerotrie, zerovec |
| 98 | litemap | 0.8.3 | unsized types (`str`, `[T]`, `dyn` as types) | this has no size, so it has to be behind a reference, or in a type such as `Box` |
| 99 | writeable | 0.6.4 | `Drop` and linearity rules | a supertrait, or the bound of an associated type, needs an impl of `Drop` |
| 100 | displaydoc | 0.2.7 | proc macro |  |
| 101 | scopeguard | 1.2.0 | compiles |  |
| 102 | icu_normalizer | 2.4.0 | dependency | needs icu_collections, icu_provider, zerovec |
| 103 | icu_normalizer_data | 2.4.0 | compiles |  |
| 104 | rustls-webpki | 0.103.17 | dependency | needs aws-lc-rs |
| 105 | idna | 1.1.0 | dependency | needs idna_adapter |
| 106 | zeroize | 1.9.2 | compiles |  |
| 107 | stable_deref_trait | 1.2.1 | trait resolution gaps | a supertrait, or the bound of an associated type, needs an impl of `Deref` |
| 108 | zerofrom-derive | 0.1.8 | proc macro |  |
| 109 | url | 2.5.9 | dependency | needs idna |
| 110 | strsim | 0.11.1 | compiles |  |
| 111 | clap | 4.6.10 | dependency | needs clap_builder |
| 112 | form_urlencoded | 1.2.3 | compiles |  |
| 113 | pkg-config | 0.3.34 | compiles |  |
| 114 | lazy_static | 1.5.1 | compiles |  |
| 115 | zerofrom | 0.1.8 | dependency | needs zerofrom-derive |
| 116 | windows_x86_64_msvc | 0.53.1 | compiles |  |
| 117 | const-oid | 0.10.3 | compiles |  |
| 118 | windows-targets | 0.53.5 | compiles |  |
| 119 | reqwest | 0.13.5 | dependency | needs bytes, encoding_rs, h2, http-body-util, http-body, http, hyper-rustls, hyper-util, hyper, mime, rustls-platform-verifier, rustls, tokio-rustls, tokio, tower-http, tower, url |
| 120 | icu_locale_core | 2.4.0 | dependency | needs displaydoc, litemap, tinystr, writeable, zerovec |
| 121 | darling_core | 0.24.1 | dependency | needs proc-macro2, quote, syn |
| 122 | darling | 0.24.1 | dependency | needs darling_core, darling_macro |
| 123 | uuid | 1.29.3 | std gap: missing API | `()` doesn't implement `Declaration<C>` |
| 124 | darling_macro | 0.24.1 | proc macro |  |
| 125 | futures-io | 0.3.34 | compiles |  |
| 126 | idna_adapter | 1.2.2 | dependency | needs icu_normalizer, icu_properties |
| 127 | zerotrie | 0.2.5 | dependency | needs displaydoc, yoke, zerofrom |
| 128 | tokio-macros | 2.7.2 | proc macro |  |
| 129 | potential_utf | 0.1.6 | dependency | needs writeable, zerovec |
| 130 | crc32fast | 1.5.6 | compiles |  |
| 131 | webpki-roots | 1.0.12 | std gap: missing API | nothing named `pki_types` is in scope |
| 132 | windows_x86_64_gnu | 0.53.1 | compiles |  |
| 133 | tempfile | 3.27.0 | dependency | needs getrandom, rustix |
| 134 | serde_spanned | 1.1.3 | dependency | needs serde_core |
| 135 | phf_shared | 0.14.0 | unsized types (`str`, `[T]`, `dyn` as types) | not supported yet: `str`, a slice or a `dyn` as an argument of this trait |
| 136 | utf8_iter | 1.1.0 | compiles |  |
| 137 | windows_aarch64_msvc | 0.53.1 | compiles |  |
| 138 | windows_i686_msvc | 0.53.1 | compiles |  |
| 139 | windows_i686_gnu | 0.53.1 | compiles |  |
| 140 | tinyvec | 1.13.3 | compiles |  |
| 141 | schemars | 1.2.3 | dependency | needs dyn-clone, ref-cast, schemars_derive, serde, serde_json |
| 142 | subtle | 2.6.1 | compiles |  |
| 143 | nix | 0.32.0 | other | this macro's arguments or its expansion have a syntax error: expected an item |
| 144 | httparse | 1.10.1 | compiles |  |
| 145 | cfg_aliases | 0.2.2 | compiles |  |
| 146 | windows_x86_64_gnullvm | 0.53.1 | compiles |  |
| 147 | windows_aarch64_gnullvm | 0.53.1 | compiles |  |
| 148 | phf | 0.14.0 | dependency | needs phf_shared |
| 149 | ppv-lite86 | 0.2.21 | dependency | needs zerocopy |
| 150 | futures-macro | 0.3.34 | proc macro |  |
| 151 | time | 0.3.55 | dependency | needs deranged, powerfmt, time-core |
| 152 | hmac | 0.13.0 | dependency | needs digest |
| 153 | tower | 0.5.3 | dependency | needs futures-util, tokio |
| 154 | tracing-attributes | 0.1.32 | proc macro |  |
| 155 | clap_lex | 1.1.2 | compiles |  |
| 156 | rustls-pki-types | 1.16.0 | compiles |  |
| 157 | flate2 | 1.1.11 | compiles |  |
| 158 | tokio-util | 0.7.20 | dependency | needs bytes, tokio |
| 159 | clap_builder | 4.6.10 | dependency | needs anstream |
| 160 | tokio-rustls | 0.26.6 | dependency | needs rustls, tokio |
| 161 | nom | 8.0.0 | other | a generic type may not live long enough |
| 162 | anstyle | 1.0.15 | compiles |  |
| 163 | ring | 0.17.14 | dependency | needs getrandom |
| 164 | chrono | 0.4.46 | compiles |  |
| 165 | signal-hook-registry | 1.4.9 | other | this type or trait has no member `last_os_error` |
| 166 | sha1 | 0.11.0 | dependency | needs cpufeatures, digest |
| 167 | rustc_version | 0.4.1 | compiles |  |
| 168 | fnv | 1.0.7 | compiles |  |
| 169 | r-efi | 7.2.0 | `repr(packed)` | reference to packed field is unaligned |
| 170 | chacha20 | 0.10.2 | dependency | needs cipher, cpufeatures |
| 171 | num-bigint | 0.5.1 | unsupported syntax | this `asm!` or `global_asm!` is malformed, or uses what isn't supported yet: a `sym` operand, a `const` that i |
| 172 | sync_wrapper | 1.0.3 | compiles |  |
| 173 | unicode-width | 0.2.3 | compiles |  |
| 174 | zerocopy-derive | 0.8.66 | proc macro |  |
| 175 | num-integer | 0.1.47 | compiles |  |
| 176 | adler2 | 2.0.1 | compiles |  |
| 177 | hyper-util | 0.1.22 | dependency | needs bytes, futures-util, http-body, http, hyper, socket2, tokio, tracing |
| 178 | tower-http | 0.7.1 | dependency | needs bytes, http |
| 179 | atomic-waker | 1.1.2 | compiles |  |
| 180 | time-core | 0.1.9 | const generics wider than 64 bits | not supported yet: const parameters other than `bool`, `char` and integers of up to 64 bits |
| 181 | http-body-util | 0.1.5 | dependency | needs bytes, http-body, http |
| 182 | hyper-rustls | 0.27.11 | dependency | needs http, hyper-util, hyper, rustls-native-certs, rustls, tokio-rustls, tokio |
| 183 | deranged | 0.5.9 | const generics wider than 64 bits | not supported yet: const parameters other than `bool`, `char` and integers of up to 64 bits |
| 184 | tower-service | 0.3.3 | compiles |  |
| 185 | num-conv | 0.2.2 | compiles |  |
| 186 | futures-executor | 0.3.34 | dependency | needs futures-task, futures-util |
| 187 | h2 | 0.4.21 | dependency | needs bytes, http, indexmap, tokio-util, tokio, tracing |
| 188 | bit-vec | 0.10.2 | compiles |  |
| 189 | time-macros | 0.2.32 | proc macro |  |
| 190 | want | 0.3.2 | compiles |  |
| 191 | powerfmt | 0.2.1 | dependency | needs powerfmt-macros |
| 192 | simd-adler32 | 0.3.10 | compiles |  |
| 193 | clap_derive | 4.6.9 | proc macro |  |
| 194 | ipnet | 2.12.3 | compiles |  |
| 195 | hex | 0.4.3 | compiles |  |
| 196 | tower-layer | 0.3.3 | compiles |  |
| 197 | async-trait | 0.1.92 | proc macro |  |
| 198 | anstream | 1.0.1 | other | this member's type isn't that of `std::io::output::Write::write_fmt` |
| 199 | anstyle-parse | 1.0.1 | compiles |  |
| 200 | try-lock | 0.2.5 | compiles |  |
