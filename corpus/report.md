# Corpus: the top crates on crates.io, compiled by Danger's Rust dialect

`scripts/corpus.sh` writes this page; do not edit it by hand. Each crate is compiled as a library,
unproved, with its dependencies from `corpus/crates.lock`, its default features and Cargo's
unified features, and no build script or procedural macro run.
Compiler: the fork's dev compiler a399548c9c9c7d50.

**32 of 200 crates compile (16.0%).** Counting the 38 versions that are only dependencies: 42 of 238.
Leaving out the 15 procedural macro crates, which run at build time and never compile with Danger: 32 of 185 (17.3%). A crate's build script never runs, so the `cfg`s it would print are off.
Before: 32 of 200 (16.0%).

## First causes

A crate's first cause is the first error its own compile gave. A crate whose dependency failed
is counted under "dependency" here, and under its dependencies' causes in the next table.

| Cause | Tier | Crates | Examples |
|---|---|---|---|
| dependency |  | 92 | syn, hashbrown, getrandom, rand, thiserror |
| proc macro | large | 16 | thiserror-impl, proc-macro2, serde_derive, rustversion, yoke-derive |
| unsized types (`str`, `[T]`, `dyn` as types) | large | 13 | winnow, heck, bytes, futures-task, either |
| std gap: missing API | large | 9 | shlex, regex-syntax, foldhash, find-msvc-tools, version_check |
| trait resolution gaps | large | 7 | rand_core, futures-core, futures-sink, stable_deref_trait, uuid |
| `union` | medium | 6 | memchr, smallvec, linux-raw-sys, zerocopy, crossbeam-utils |
| std methods Rattle makes `final` | medium | 4 | once_cell, slab, bit-vec, ipnet |
| `include!` | small | 3 | windows-sys, icu_properties_data, icu_normalizer_data |
| constants that depend on generic parameters | large | 3 | typenum, num-traits, lock_api |
| `#[target_feature]` | small | 2 | base64, simd-adler32 |
| type checking differences | large | 2 | itoa, log |
| unsupported syntax | medium | 2 | autocfg, tracing-core |
| `Drop` and linearity rules | medium | 2 | pin-project-lite, writeable |
| const generics wider than 64 bits | medium | 2 | time-core, deranged |
| build script output (`OUT_DIR`) | large | 1 | cpufeatures |
| C variadic functions (`...`) | medium | 1 | libc |
| module behind a macro or `#[path]` | medium | 1 | serde_core |
| `asm!` | small | 1 | zmij |
| `core::arch` intrinsics | small | 1 | zeroize |

## What would unlock the most crates

A crate's blockers are its own first cause and every first cause of a failed crate below it.
"Blocks" counts the crates that have the cause among their blockers. "Unlocks alone" counts those
for which it is the only blocker, so fixing it leaves them with none known; each may still stop at a
cause its first error hid. "Greedy" fixes causes in the order that unlocks the most crates at each
step, and gives the running total of crates that compile.

| Cause | Tier | Blocks | Unlocks alone | Greedy total | Greedy % |
|---|---|---|---|---|---|
| proc macro | large | 49 | 19 | 51 | 25.5% |
| unsized types (`str`, `[T]`, `dyn` as types) | large | 48 | 18 | 70 | 35.0% |
| std gap: missing API | large | 27 | 14 | 87 | 43.5% |
| trait resolution gaps | large | 38 | 10 | 101 | 50.5% |
| `union` | medium | 26 | 10 | 114 | 57.0% |
| constants that depend on generic parameters | large | 16 | 8 | 123 | 61.5% |
| C variadic functions (`...`) | medium | 18 | 6 | 131 | 65.5% |
| `Drop` and linearity rules | medium | 25 | 2 | 137 | 68.5% |
| type checking differences | large | 19 | 2 | 146 | 73.0% |
| std methods Rattle makes `final` | medium | 15 | 4 | 154 | 77.0% |
| `include!` | small | 9 | 3 | 162 | 81.0% |
| module behind a macro or `#[path]` | medium | 13 | 4 | 168 | 84.0% |
| `core::arch` intrinsics | small | 8 | 3 | 174 | 87.0% |
| unsupported syntax | medium | 8 | 2 | 179 | 89.5% |
| `#[target_feature]` | small | 7 | 4 | 186 | 93.0% |
| `asm!` | small | 7 | 1 | 191 | 95.5% |
| build script output (`OUT_DIR`) | large | 5 | 1 | 196 | 98.0% |
| const generics wider than 64 bits | medium | 4 | 2 | 200 | 100.0% |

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
| 2 | hashbrown | 0.17.2 | dependency | needs allocator-api2, foldhash |
| 3 | getrandom | 0.4.4 | dependency | needs rand_core |
| 4 | rand_core | 0.10.1 | trait resolution gaps | no bound in scope and no impl shows what this type needs |
| 5 | rand | 0.10.5 | dependency | needs chacha20, getrandom, rand_core |
| 6 | bitflags | 2.13.2 | compiles |  |
| 7 | base64 | 0.23.1 | `#[target_feature]` | unknown attribute |
| 8 | thiserror | 2.0.21 | dependency | needs thiserror-impl |
| 9 | thiserror-impl | 2.0.21 | proc macro |  |
| 10 | windows-sys | 0.101.0 | `include!` | no macro named `include` is in scope |
| 11 | cpufeatures | 0.3.2 | build script output (`OUT_DIR`) | no macro named `include` is in scope |
| 12 | quote | 1.0.47 | dependency | needs proc-macro2 |
| 13 | libc | 0.2.192 | C variadic functions (`...`) | `...` isn't supported, in a variadic function or in a range |
| 14 | indexmap | 2.15.0 | dependency | needs hashbrown |
| 15 | proc-macro2 | 1.0.107 | proc macro | nothing named `proc_macro` is in scope |
| 16 | unicode-ident | 1.0.27 | compiles |  |
| 17 | memchr | 2.8.4 | `union` | unions aren't supported yet |
| 18 | cfg-if | 1.0.5 | compiles |  |
| 19 | itertools | 0.16.0 | dependency | needs either |
| 20 | digest | 0.11.3 | dependency | needs block-buffer, crypto-common, const-oid, ctutils |
| 21 | serde_json | 1.0.157 | dependency | needs itoa, memchr, serde_core, zmij |
| 22 | block-buffer | 0.12.3 | dependency | needs hybrid-array |
| 23 | itoa | 1.0.19 | type checking differences | expected `&[u8]`, found `&_` |
| 24 | serde | 1.0.230 | dependency | needs serde_core |
| 25 | crypto-common | 0.2.2 | dependency | needs hybrid-array |
| 26 | serde_derive | 1.0.230 | proc macro |  |
| 27 | sha2 | 0.11.3 | dependency | needs cpufeatures, digest |
| 28 | serde_core | 1.0.230 | module behind a macro or `#[path]` | no file was read for this module; if a macro leads to it, see docs/MACROS.md |
| 29 | log | 0.4.35 | type checking differences | expected `&Location`, found `Location` |
| 30 | cc | 1.15.0 | dependency | needs find-msvc-tools, shlex |
| 31 | rand_chacha | 0.10.1 | dependency | needs ppv-lite86, rand_core |
| 32 | once_cell | 1.21.4 | std methods Rattle makes `final` | delete this override: the trait's method is `final`, as is any provided one that is `async` or returns `impl T |
| 33 | smallvec | 1.16.7 | `union` | unions aren't supported yet |
| 34 | shlex | 2.0.1 | std gap: missing API | `Vec<Cow<&[u8], Vec<u8, Global>>, Global>` has no method `join` in scope |
| 35 | winnow | 1.0.5 | unsized types (`str`, `[T]`, `dyn` as types) | not supported yet: an impl for `str` or a slice, of another crate's trait or with an associated type |
| 36 | autocfg | 1.5.2 | unsupported syntax | this keyword isn't supported yet |
| 37 | regex-syntax | 0.8.12 | std gap: missing API | `char` doesn't implement `TryFrom<u8>` |
| 38 | rustix | 1.1.6 | dependency | needs linux-raw-sys |
| 39 | heck | 0.5.0 | unsized types (`str`, `[T]`, `dyn` as types) | this has no size, so it has to be behind a reference, or in a type such as `Box` |
| 40 | socket2 | 0.6.7 | dependency | needs libc |
| 41 | zmij | 1.0.23 | `asm!` | nothing named `arch` is in scope |
| 42 | foldhash | 0.2.0 | std gap: missing API | nothing named `Cell` is in scope |
| 43 | regex-automata | 0.4.19 | dependency | needs aho-corasick, memchr, regex-syntax |
| 44 | toml_datetime | 1.1.3+spec-1.1.0 | dependency | needs serde_core |
| 45 | linux-raw-sys | 0.12.1 | `union` | unions aren't supported yet |
| 46 | aho-corasick | 1.1.5 | dependency | needs memchr |
| 47 | equivalent | 1.0.3 | compiles |  |
| 48 | find-msvc-tools | 0.1.18 | std gap: missing API | nothing named `Command` is in scope |
| 49 | pin-project-lite | 0.2.19 | `Drop` and linearity rules | in this dialect every type is `Drop`, so an impl can't have this bound |
| 50 | bytes | 1.12.2 | unsized types (`str`, `[T]`, `dyn` as types) | not supported yet: `str`, a slice or a `dyn` as an argument of this trait |
| 51 | http | 1.6.0 | dependency | needs bytes, itoa |
| 52 | zerocopy | 0.8.66 | `union` | unions aren't supported yet |
| 53 | regex | 1.13.2 | dependency | needs aho-corasick, memchr, regex-automata, regex-syntax |
| 54 | typenum | 1.20.1 | constants that depend on generic parameters | a constant can't depend on a generic parameter, except to forward a bound's constant, or its impl's const para |
| 55 | num-traits | 0.2.19 | constants that depend on generic parameters | a constant can't depend on a generic parameter, except to forward a bound's constant, or its impl's const para |
| 56 | mio | 1.2.6 | dependency | needs libc, log |
| 57 | miniz_oxide | 0.9.1 | dependency | needs simd-adler32 |
| 58 | synstructure | 0.14.0 | dependency | needs proc-macro2, quote, syn |
| 59 | futures-core | 0.3.34 | trait resolution gaps | no bound in scope and no impl shows what this type needs |
| 60 | toml | 1.2.3+spec-1.1.0 | dependency | needs serde_core, serde_spanned, toml_datetime, toml_parser, winnow |
| 61 | futures-util | 0.3.34 | dependency | needs futures-core, futures-macro, futures-task, pin-project-lite, slab |
| 62 | rustc-hash | 2.1.5 | compiles |  |
| 63 | futures-task | 0.3.34 | unsized types (`str`, `[T]`, `dyn` as types) | this has no size, so it has to be behind a reference, or in a type such as `Box` |
| 64 | errno | 0.3.15 | dependency | needs libc |
| 65 | version_check | 0.9.5 | std gap: missing API | nothing named `Command` is in scope |
| 66 | either | 1.19.0 | unsized types (`str`, `[T]`, `dyn` as types) | this has no size, so it has to be behind a reference, or in a type such as `Box` |
| 67 | tokio | 1.54.2 | dependency | needs bytes, libc, mio, pin-project-lite, socket2 |
| 68 | slab | 0.4.12 | std methods Rattle makes `final` | delete this override: the trait's method is `final`, as is any provided one that is `async` or returns `impl T |
| 69 | fastrand | 2.5.0 | compiles |  |
| 70 | anyhow | 1.0.105 | unsized types (`str`, `[T]`, `dyn` as types) | this has no size, so it has to be behind a reference, or in a type such as `Box` |
| 71 | percent-encoding | 2.3.2 | unsized types (`str`, `[T]`, `dyn` as types) | this has no size, so it has to be behind a reference, or in a type such as `Box` |
| 72 | semver | 1.0.28 | compiles |  |
| 73 | parking_lot_core | 0.10.0 | dependency | needs libc, smallvec |
| 74 | rustversion | 1.0.23 | proc macro |  |
| 75 | http-body | 1.1.0 | dependency | needs bytes, http |
| 76 | generic-array | 1.4.5 | dependency | needs rustversion, typenum |
| 77 | ryu | 1.0.23 | compiles |  |
| 78 | toml_edit | 0.25.22+spec-1.1.0 | dependency | needs indexmap, toml_datetime, toml_parser, winnow |
| 79 | hyper | 1.13.1 | dependency | needs bytes, futures-channel, futures-core, h2, http-body, http, httparse, itoa, pin-project-lite, smallvec, tokio |
| 80 | parking_lot | 0.13.0 | dependency | needs lock_api, parking_lot_core |
| 81 | tinystr | 0.8.5 | dependency | needs displaydoc, zerovec |
| 82 | lock_api | 0.5.0 | constants that depend on generic parameters | a constant can't depend on a generic parameter, except to forward a bound's constant, or its impl's const para |
| 83 | zerovec | 0.11.9 | dependency | needs yoke, zerofrom, zerovec-derive |
| 84 | rustls | 0.23.49 | dependency | needs aws-lc-rs, log, once_cell, rustls-pki-types, subtle, rustls-webpki, zeroize |
| 85 | icu_provider | 2.4.0 | dependency | needs displaydoc, icu_locale_core, writeable, yoke, zerofrom, zerotrie, zerovec |
| 86 | untrusted | 0.9.0 | compiles |  |
| 87 | yoke | 0.8.4 | dependency | needs stable_deref_trait, yoke-derive, zerofrom |
| 88 | yoke-derive | 0.8.4 | proc macro |  |
| 89 | tracing | 0.1.45 | dependency | needs pin-project-lite, tracing-attributes, tracing-core |
| 90 | icu_collections | 2.4.0 | dependency | needs displaydoc, potential_utf, yoke, zerofrom, zerovec |
| 91 | tracing-core | 0.1.37 | unsupported syntax | not supported yet: an impl of a trait for a `dyn`; write it for a pointer, such as `&dyn A` or `Box<dyn A>` |
| 92 | zerovec-derive | 0.11.7 | proc macro |  |
| 93 | futures-channel | 0.3.34 | dependency | needs futures-core |
| 94 | crossbeam-utils | 0.8.23 | `union` | unions aren't supported yet |
| 95 | futures-sink | 0.3.34 | trait resolution gaps | no bound in scope and no impl shows what this type needs |
| 96 | icu_properties_data | 2.4.0 | `include!` | no macro named `include` is in scope |
| 97 | icu_properties | 2.4.0 | dependency | needs displaydoc, icu_collections, icu_locale_core, icu_properties_data, icu_provider, zerotrie, zerovec |
| 98 | litemap | 0.8.3 | unsized types (`str`, `[T]`, `dyn` as types) | this has no size, so it has to be behind a reference, or in a type such as `Box` |
| 99 | writeable | 0.6.4 | `Drop` and linearity rules | a supertrait, or the bound of an associated type, needs an impl of `Drop` |
| 100 | displaydoc | 0.2.7 | proc macro |  |
| 101 | scopeguard | 1.2.0 | compiles |  |
| 102 | icu_normalizer | 2.4.0 | dependency | needs icu_collections, icu_normalizer_data, icu_provider, smallvec, zerovec |
| 103 | icu_normalizer_data | 2.4.0 | `include!` | no macro named `include` is in scope |
| 104 | rustls-webpki | 0.103.17 | dependency | needs aws-lc-rs, rustls-pki-types |
| 105 | idna | 1.1.0 | dependency | needs idna_adapter, smallvec |
| 106 | zeroize | 1.9.2 | `core::arch` intrinsics | nothing named `arch` is in scope |
| 107 | stable_deref_trait | 1.2.1 | trait resolution gaps | a supertrait, or the bound of an associated type, needs an impl of `Deref` |
| 108 | zerofrom-derive | 0.1.8 | proc macro |  |
| 109 | url | 2.5.9 | dependency | needs form_urlencoded, idna, percent-encoding |
| 110 | strsim | 0.11.1 | compiles |  |
| 111 | clap | 4.6.10 | dependency | needs clap_builder |
| 112 | form_urlencoded | 1.2.3 | dependency | needs percent-encoding |
| 113 | pkg-config | 0.3.34 | std gap: missing API | nothing named `Command` is in scope |
| 114 | lazy_static | 1.5.1 | std gap: missing API | nothing named `ONCE_INIT` is in scope |
| 115 | zerofrom | 0.1.8 | dependency | needs zerofrom-derive |
| 116 | windows_x86_64_msvc | 0.53.1 | compiles |  |
| 117 | const-oid | 0.10.3 | unsized types (`str`, `[T]`, `dyn` as types) | this has no size, so it has to be behind a reference, or in a type such as `Box` |
| 118 | windows-targets | 0.53.5 | compiles |  |
| 119 | reqwest | 0.13.5 | dependency | needs base64, bytes, encoding_rs, futures-core, h2, http-body-util, http-body, http, hyper-rustls, hyper-util, hyper, log, mime, percent-encoding, pin-project-lite, rustls-pki-types, rustls-platform-verifier, rustls, sync_wrapper, tokio-rustls, tokio, tower-http, tower, url |
| 120 | icu_locale_core | 2.4.0 | dependency | needs displaydoc, litemap, tinystr, writeable, zerovec |
| 121 | darling_core | 0.24.1 | dependency | needs ident_case, proc-macro2, quote, syn |
| 122 | darling | 0.24.1 | dependency | needs darling_core, darling_macro |
| 123 | uuid | 1.29.3 | trait resolution gaps | these generic arguments don't fit |
| 124 | darling_macro | 0.24.1 | proc macro |  |
| 125 | futures-io | 0.3.34 | trait resolution gaps | no bound in scope and no impl shows what this type needs |
| 126 | idna_adapter | 1.2.2 | dependency | needs icu_normalizer, icu_properties |
| 127 | zerotrie | 0.2.5 | dependency | needs displaydoc, yoke, zerofrom |
| 128 | tokio-macros | 2.7.2 | proc macro |  |
| 129 | potential_utf | 0.1.6 | dependency | needs writeable, zerovec |
| 130 | crc32fast | 1.5.6 | compiles |  |
| 131 | webpki-roots | 1.0.12 | dependency | needs rustls-pki-types |
| 132 | windows_x86_64_gnu | 0.53.1 | compiles |  |
| 133 | tempfile | 3.27.0 | dependency | needs getrandom, once_cell, rustix |
| 134 | serde_spanned | 1.1.3 | dependency | needs serde_core |
| 135 | phf_shared | 0.14.0 | dependency | needs siphasher |
| 136 | utf8_iter | 1.1.0 | compiles |  |
| 137 | windows_aarch64_msvc | 0.53.1 | compiles |  |
| 138 | windows_i686_msvc | 0.53.1 | compiles |  |
| 139 | windows_i686_gnu | 0.53.1 | compiles |  |
| 140 | tinyvec | 1.13.3 | unsized types (`str`, `[T]`, `dyn` as types) | this has no size, so it has to be behind a reference, or in a type such as `Box` |
| 141 | schemars | 1.2.3 | dependency | needs dyn-clone, ref-cast, schemars_derive, serde, serde_json |
| 142 | subtle | 2.6.1 | std gap: missing API | nothing named `read_volatile` is in scope |
| 143 | nix | 0.32.0 | dependency | needs libc |
| 144 | httparse | 1.10.1 | unsized types (`str`, `[T]`, `dyn` as types) | this has no size, so it has to be behind a reference, or in a type such as `Box` |
| 145 | cfg_aliases | 0.2.2 | compiles |  |
| 146 | windows_x86_64_gnullvm | 0.53.1 | compiles |  |
| 147 | windows_aarch64_gnullvm | 0.53.1 | compiles |  |
| 148 | phf | 0.14.0 | dependency | needs phf_shared |
| 149 | ppv-lite86 | 0.2.21 | dependency | needs zerocopy |
| 150 | futures-macro | 0.3.34 | proc macro |  |
| 151 | time | 0.3.55 | dependency | needs deranged, powerfmt, time-core |
| 152 | hmac | 0.13.0 | dependency | needs digest |
| 153 | tower | 0.5.3 | dependency | needs futures-core, futures-util, pin-project-lite, sync_wrapper, tokio, tower-layer |
| 154 | tracing-attributes | 0.1.32 | proc macro |  |
| 155 | clap_lex | 1.1.2 | unsized types (`str`, `[T]`, `dyn` as types) | this has no size, so it has to be behind a reference, or in a type such as `Box` |
| 156 | rustls-pki-types | 1.16.0 | dependency | needs zeroize |
| 157 | flate2 | 1.1.11 | dependency | needs miniz_oxide |
| 158 | tokio-util | 0.7.20 | dependency | needs bytes, futures-core, futures-sink, libc, pin-project-lite, tokio |
| 159 | clap_builder | 4.6.10 | dependency | needs anstream, clap_lex |
| 160 | tokio-rustls | 0.26.6 | dependency | needs rustls, tokio |
| 161 | nom | 8.0.0 | dependency | needs memchr |
| 162 | anstyle | 1.0.15 | compiles |  |
| 163 | ring | 0.17.14 | dependency | needs getrandom |
| 164 | chrono | 0.4.46 | dependency | needs num-traits |
| 165 | signal-hook-registry | 1.4.9 | dependency | needs errno, libc |
| 166 | sha1 | 0.11.0 | dependency | needs cpufeatures, digest |
| 167 | rustc_version | 0.4.1 | std gap: missing API | nothing named `Command` is in scope |
| 168 | fnv | 1.0.7 | compiles |  |
| 169 | r-efi | 7.2.0 | `union` | unions aren't supported yet |
| 170 | chacha20 | 0.10.2 | dependency | needs cipher, cpufeatures, rand_core |
| 171 | num-bigint | 0.5.1 | dependency | needs num-integer, num-traits |
| 172 | sync_wrapper | 1.0.3 | dependency | needs futures-core |
| 173 | unicode-width | 0.2.3 | compiles |  |
| 174 | zerocopy-derive | 0.8.66 | proc macro |  |
| 175 | num-integer | 0.1.47 | dependency | needs num-traits |
| 176 | adler2 | 2.0.1 | compiles |  |
| 177 | hyper-util | 0.1.22 | dependency | needs base64, bytes, futures-channel, futures-util, http-body, http, httparse, hyper, ipnet, libc, percent-encoding, pin-project-lite, socket2, sync_wrapper, tokio, tracing |
| 178 | tower-http | 0.7.1 | dependency | needs bytes, http, percent-encoding, pin-project-lite, tower-layer |
| 179 | atomic-waker | 1.1.2 | compiles |  |
| 180 | time-core | 0.1.9 | const generics wider than 64 bits | not supported yet: const parameters other than `bool`, `char` and integers of up to 64 bits |
| 181 | http-body-util | 0.1.5 | dependency | needs bytes, futures-core, http-body, http, pin-project-lite |
| 182 | hyper-rustls | 0.27.11 | dependency | needs http, hyper-util, hyper, log, rustls-native-certs, rustls, tokio-rustls, tokio |
| 183 | deranged | 0.5.9 | const generics wider than 64 bits | not supported yet: const parameters other than `bool`, `char` and integers of up to 64 bits |
| 184 | tower-service | 0.3.3 | compiles |  |
| 185 | num-conv | 0.2.2 | compiles |  |
| 186 | futures-executor | 0.3.34 | dependency | needs futures-core, futures-task, futures-util |
| 187 | h2 | 0.4.21 | dependency | needs bytes, futures-core, futures-sink, http, indexmap, slab, tokio-util, tokio, tracing |
| 188 | bit-vec | 0.10.2 | std methods Rattle makes `final` | delete this override: the trait's method is `final`, as is any provided one that is `async` or returns `impl T |
| 189 | time-macros | 0.2.32 | proc macro |  |
| 190 | want | 0.3.2 | compiles |  |
| 191 | powerfmt | 0.2.1 | dependency | needs powerfmt-macros |
| 192 | simd-adler32 | 0.3.10 | `#[target_feature]` | unknown attribute |
| 193 | clap_derive | 4.6.9 | proc macro |  |
| 194 | ipnet | 2.12.3 | std methods Rattle makes `final` | delete this override: the trait's method is `final`, as is any provided one that is `async` or returns `impl T |
| 195 | hex | 0.4.3 | compiles |  |
| 196 | tower-layer | 0.3.3 | trait resolution gaps | `F` doesn't implement `Any`, since `F` doesn't implement `Spelled` |
| 197 | async-trait | 0.1.92 | proc macro |  |
| 198 | anstream | 1.0.1 | dependency | needs anstyle-parse |
| 199 | anstyle-parse | 1.0.1 | unsized types (`str`, `[T]`, `dyn` as types) | this has no size, so it has to be behind a reference, or in a type such as `Box` |
| 200 | try-lock | 0.2.5 | compiles |  |
