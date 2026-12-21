# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

diff --git a/compiler/backend/codegen/optimizing/pipeline/BUILD.bazel b/compiler/backend/codegen/optimizing/pipeline/BUILD.bazel
index 063e70ab4..56fbbc214 100644
--- a/compiler/backend/codegen/optimizing/pipeline/BUILD.bazel
+++ b/compiler/backend/codegen/optimizing/pipeline/BUILD.bazel
@@ -13,2 +13,3 @@ rattle_library(
         "//compiler/backend/codegen/optimizing/passes:o3_passes",
+        "//compiler/backend/codegen/optimizing/x86/assemble:x64_assemble",
         "//compiler/backend/codegen/optimizing/x86/layout:x64_layout",
diff --git a/compiler/backend/codegen/optimizing/pipeline/src/lib.rt b/compiler/backend/codegen/optimizing/pipeline/src/lib.rt
index bd07cb228..59c61366c 100644
--- a/compiler/backend/codegen/optimizing/pipeline/src/lib.rt
+++ b/compiler/backend/codegen/optimizing/pipeline/src/lib.rt
@@ -68,2 +68,6 @@ where
     tables.emitter.layout.take_counts(&counts);
+    tables.emitter.places.shape = o3_passes::counts::shape(&tables.passes.back);
+    let marks = o3_passes::counts::marks(&tables.passes.back, graph);
+    tables.emitter.places.marks[..marks.len()].copy_from_slice(&marks);
+    tables.emitter.places.marked = tables.passes.back.selected.nblocks;
     let emitted = o3_emit::emit(
diff --git a/compiler/backend/codegen/optimizing/x86/assemble/src/lib.rt b/compiler/backend/codegen/optimizing/x86/assemble/src/lib.rt
index 26eaff1a1..d4b1217b8 100644
--- a/compiler/backend/codegen/optimizing/x86/assemble/src/lib.rt
+++ b/compiler/backend/codegen/optimizing/x86/assemble/src/lib.rt
@@ -101,2 +101,12 @@ fn item(p: &Places, item: &Item, short: bool, end: u32, bytes: &mut [u8], at: us
         Item::Here { label } => {
+            // A long no-op names the block, or for the first one the shape. The link makes it a counter.
+            if (label.id as usize) < p.marked {
+                let is_first = label.id == 0;
+                bytes[at..at + 34].fill(0x90);
+                bytes[at..at + 4].copy_from_slice(&[0x66, 0x0f, 0x1f, 0x84]);
+                bytes[at + 4] = if is_first { 0x09 } else { 0x11 };
+                put32(bytes, at + 5, if is_first { p.shape } else { 0x7f00_0000 + label.id });
+                put32(bytes, at + 9, p.marks[label.id as usize] as u32);
+                return Wrote::Until { end: at + 34 };
+            }
             if distance(p, end, *label) != 0 {
diff --git a/compiler/backend/codegen/optimizing/x86/assemble/src/places.rt b/compiler/backend/codegen/optimizing/x86/assemble/src/places.rt
index 11aa6907f..236765c11 100644
--- a/compiler/backend/codegen/optimizing/x86/assemble/src/places.rt
+++ b/compiler/backend/codegen/optimizing/x86/assemble/src/places.rt
@@ -30,2 +30,5 @@ pub struct Places {
     pub len: u32,
+    pub shape: u32,
+    pub marked: usize,
+    pub marks: [u16; 1 << 19],
 }
@@ -92,3 +95,6 @@ fn measure(code: &Code, p: &mut Places)
         p.sizes[k] = ItemSize {
-            len: near_len(&code.items[k]) as u8,
+            len: match code.items[k] {
+                Item::Here { label } if (label.id as usize) < p.marked => 34,
+                _ => near_len(&code.items[k]) as u8,
+            },
             short: false,
diff --git a/compiler/backend/codegen/optimizing/x86/layout/src/jumps.rt b/compiler/backend/codegen/optimizing/x86/layout/src/jumps.rt
index 333fe2fe1..429614e7d 100644
--- a/compiler/backend/codegen/optimizing/x86/layout/src/jumps.rt
+++ b/compiler/backend/codegen/optimizing/x86/layout/src/jumps.rt
@@ -223,3 +223,3 @@ fn body_and_copies(cx: &LayoutCx, block: Label, next: Link, out: &mut Code)
 {
-    let (mut at, mut copies) = (block, duplication_depth(cx, block));
+    let (mut at, mut copies) = (block, 0 * duplication_depth(cx, block));
     while let Some(to) = body(cx, at, next, out) {
diff --git a/compiler/backend/link/src/counting.rt b/compiler/backend/link/src/counting.rt
new file mode 100644
index 000000000..3ff7d3ba5
--- /dev/null
+++ b/compiler/backend/link/src/counting.rt
@@ -0,0 +1,93 @@
+//! Turns O3's marks into counters, in a program that has `base::counts`.
+
+use base::{ItemId, Name};
+use object::{Code, Contents, Data, Declaration, Definition, Field, Object, Relocation, Symbol};
+
+/// Adds one through `rax`, which waits below the red zone. Flags may be live, so they stay.
+const COUNT: [u8; 34] = [
+    0x48, 0x89, 0x84, 0x24, 0x78, 0xff, 0xff, 0xff, 0x48, 0x8b, 5, 0, 0, 0, 0, 0x48, 0x8d, 0x40, 1,
+    0x48, 0x89, 5, 0, 0, 0, 0, 0x48, 0x8b, 0x84, 0x24, 0x78, 0xff, 0xff, 0xff,
+];
+
+const DIGITS: &[u8; 36] = b"0123456789abcdefghijklmnopqrstuvwxyz";
+
+fn counter(index: u64) -> Symbol {
+    Symbol::Static(ItemId::from_bits((1 << 40) + index))
+}
+
+pub fn with_counters(objects: &[Object]) -> Option<Vec<Object>> {
+    let (mut all, mut imports, mut first, mut table) = (Vec::new(), Vec::new(), None, None);
+    let (mut blocks, mut text) = (0u64, String::new());
+    for object in objects {
+        for batch in object.batches() {
+            for it in batch.definitions() {
+                match (it.symbol(), it.contents(), it.declaration().name().as_str()) {
+                    (Symbol::Static(_), _, "base::counts::FIRST") => first = Some(it.declaration().clone()),
+                    (Symbol::Static(_), _, "base::counts::TABLE") => table = Some(it.declaration().clone()),
+                    (Symbol::Function(id), Contents::Code(code), name) => {
+                        let code = counting(id, name, code, &mut blocks, &mut text);
+                        all.push(Definition::new(it.declaration().clone(), Contents::Code(code)));
+                    }
+                    _ => all.push(it.clone()),
+                }
+            }
+        }
+        imports.extend(object.imports().iter().map(|it| it.clone()));
+    }
+
+    text.push('\0');
+    let bytes = Data::new(text.into_bytes(), Vec::new(), 1);
+    all.push(Definition::new(table?, Contents::Variable(bytes)));
+    all.push(Definition::new(first?, Contents::Zeroed(16, 1)));
+    let plain = Declaration::new(counter(0), Name::new("counter"), vec![1]);
+    for index in 0..blocks {
+        all.push(Definition::new(plain.with_symbol(counter(index)), Contents::Zeroed(16, 1)));
+    }
+    all.push(Definition::new(plain.with_symbol(counter(blocks)), Contents::Zeroed(64 << 20, 1)));
+    Some(vec![Object::new(all, imports)])
+}
+
+fn counting(id: ItemId, name: &str, code: &Code, blocks: &mut u64, text: &mut String) -> Code {
+    let (mut bytes, mut relocations) = (code.bytes().to_vec(), code.relocations().to_vec());
+    let (mut at, mut count, mut shape, mut marks) = (0usize, 0u64, 0u32, Vec::new());
+    let mut kinds = Vec::new();
+    while at + COUNT.len() <= bytes.len() {
+        let is_first = bytes[at + 4] == 0x09;
+        let is_other = bytes[at + 4] == 0x11 && bytes[at + 8] == 0x7f;
+        if bytes[at..at + 4] != [0x66, 0x0f, 0x1f, 0x84] || !(is_first || is_other) {
+            at += 1;
+            continue;
+        }
+        let word = u32::from_le_bytes([bytes[at + 5], bytes[at + 6], bytes[at + 7], bytes[at + 8]]);
+        let label = if is_first { 0 } else { (word - 0x7f00_0000) as u64 };
+        shape = if is_first { word } else { shape };
+        count = count.max(label + 1);
+        marks.push((at as u32, *blocks + label));
+        kinds.resize(count as usize, 0usize);
+        kinds[label as usize] = bytes[at + 9] as usize + 256 * bytes[at + 10] as usize;
+        bytes[at..at + COUNT.len()].copy_from_slice(&COUNT);
+        relocations.push(Relocation::new(at as u32 + 11, Field::Near, counter(*blocks + label)));
+        relocations.push(Relocation::new(at as u32 + 22, Field::Near, counter(*blocks + label)));
+        at += COUNT.len();
+    }
+    if count > 0 {
+        text.push_str(&format!("f {:016x} {shape:08x} {count} {name} ", id.to_bits()));
+        for kind in kinds {
+            text.push(DIGITS[kind / 10] as char);
+            text.push(DIGITS[kind % 10] as char);
+        }
+        text.push('\n');
+    }
+    for call in code.relocations() {
+        let before = marks.partition_point(|it| it.0 < call.offset());
+        if let Symbol::Function(callee) = call.target()
+            && before > 0
+            && matches!(bytes[call.offset() as usize - 1], 0xe8 | 0xe9)
+        {
+            let (caller, block) = (id.to_bits(), marks[before - 1].1);
+            text.push_str(&format!("c {caller:016x} {:016x} {block}\n", callee.to_bits()));
+        }
+    }
+    *blocks += count;
+    Code::new(bytes, relocations)
+}
diff --git a/compiler/backend/link/src/lib.rt b/compiler/backend/link/src/lib.rt
index 46accd84b..141454079 100644
--- a/compiler/backend/link/src/lib.rt
+++ b/compiler/backend/link/src/lib.rt
@@ -20,2 +20,3 @@ mod align;
 mod contents;
+mod counting;
 mod elf;
@@ -74,2 +75,5 @@ pub fn link(objects: &[Object], pool: &Pool) -> Result<Rope, Error>
 {
+    if let Some(counted) = counting::with_counters(objects) {
+        return write(&counted, &Layout::new_in(&counted, pool)?, pool);
+    }
     let layout = Layout::new_in(objects, pool)?;
diff --git a/compiler/base/src/counts.rt b/compiler/base/src/counts.rt
new file mode 100644
index 000000000..2b9272c55
--- /dev/null
+++ b/compiler/base/src/counts.rt
@@ -0,0 +1,106 @@
+//! How often each block ran. The link lays the counters out after `FIRST`, and writes `TABLE`.
+
+use std::collections::HashMap;
+use std::sync::atomic::{AtomicU8, AtomicU64, Ordering};
+
+const MOST_BLOCKS: usize = 4_000_000;
+
+/// The calls that get a line make up this share of all, in percent, or are this many.
+const HOT_PERCENT: u64 = 70;
+const MOST_CALLS: usize = 1500;
+
+/// The functions whose lines have a name and marks make up this share of all runs, in percent.
+const MARKED: u64 = 98;
+
+const ZERO: AtomicU64 = AtomicU64::new(0);
+const END: AtomicU8 = AtomicU8::new(0);
+static FIRST: [AtomicU64; 2 * MOST_BLOCKS + 2] = [ZERO; 2 * MOST_BLOCKS + 2];
+
+/// Lines `f ID SHAPE BLOCKS NAME` with `MARKS`, in the counters' order, and `c CALLER CALLEE COUNTER`.
+static TABLE: [AtomicU8; 32_000_000] = [END; 32_000_000];
+
+/// Those of this process, and those in the file.
+pub fn with_earlier(path: &str, has_own: bool) -> Vec<u64> {
+    let mut counts = vec![0u64; MOST_BLOCKS];
+    if has_own {
+        for block in 0..MOST_BLOCKS {
+            counts[block] = FIRST[2 * block + 2].load(Ordering::Relaxed);
+        }
+    }
+    let earlier = std::fs::read(path).unwrap_or(Vec::new());
+    for block in 0..earlier.len() / 8 {
+        for byte in 0..8 {
+            counts[block] += (earlier[8 * block + byte] as u64) << (8 * byte);
+        }
+    }
+    counts
+}
+
+pub fn keep(path: &str, counts: &[u64]) {
+    let len = counts.iter().rposition(|it| *it > 0).map_or(0, |last| last + 1);
+    let mut bytes = Vec::with_capacity(8 * len);
+    for count in &counts[..len] {
+        bytes.extend_from_slice(&count.to_le_bytes());
+    }
+    let _ = std::fs::write(path, bytes);
+}
+
+fn table() -> String {
+    let mut bytes = Vec::new();
+    while TABLE[bytes.len()].load(Ordering::Relaxed) != 0 {
+        bytes.push(TABLE[bytes.len()].load(Ordering::Relaxed));
+    }
+    String::from_utf8(bytes).unwrap_or(String::new())
+}
+
+/// The functions that ran, hottest first, each with how many blocks it ran.
+pub fn functions(counts: &[u64]) -> Vec<(u64, String)> {
+    let (table, mut first, mut lines) = (table(), 0usize, Vec::new());
+    for line in table.lines().filter(|it| it.starts_with("f ")) {
+        let words: Vec<&str> = line.split(" ").collect();
+        let own = &counts[first..first + words[3].parse::<usize>().unwrap_or(0)];
+        first += own.len();
+        if own[0] == 0 || words[4].starts_with("base::counts::") {
+            continue;
+        }
+        let mut digits = String::new();
+        for count in &own[..own.iter().rposition(|it| *it > 0).unwrap_or(0) + 1] {
+            let bits = (64 - count.leading_zeros()).min(35) as usize;
+            digits.push(b"0123456789abcdefghijklmnopqrstuvwxyz"[bits] as char);
+        }
+        let marks = &words[5][..2 * digits.len()];
+        let line = format!("f {} {} {digits}\t {} {marks}", words[1], words[2], words[4]);
+        lines.push((own.iter().sum::<u64>(), line));
+    }
+    let (all, mut sum, mut kept) = (lines.iter().map(|it| it.0).sum::<u64>() / 100, 0u64, Vec::new());
+    for (runs, line) in hottest_first(lines) {
+        let (counts, marks) = line.split_once("\t").unwrap_or(("", ""));
+        kept.push((runs, format!("{counts}{}", if sum < all * MARKED { marks } else { "" })));
+        sum += runs;
+    }
+    kept
+}
+
+/// The calls that ran most often.
+pub fn calls(counts: &[u64]) -> Vec<(u64, String)> {
+    let (table, mut sums, mut all) = (table(), HashMap::new(), 0u64);
+    for line in table.lines().filter(|it| it.starts_with("c ")) {
+        let (pair, counter) = line.rsplit_once(" ").unwrap_or(("", ""));
+        let count = counts[counter.parse::<usize>().unwrap_or(0)];
+        *sums.entry(String::from(pair)).or_insert(0u64) += count;
+        all += count;
+    }
+    let mut lines = hottest_first(sums.into_iter().map(|(pair, sum)| (sum, pair)).collect());
+    let (mut taken, mut sum) = (0usize, 0u64);
+    while taken < lines.len().min(MOST_CALLS) && sum * 100 < all * HOT_PERCENT {
+        sum += lines[taken].0;
+        taken += 1;
+    }
+    lines.truncate(taken);
+    lines
+}
+
+fn hottest_first(mut lines: Vec<(u64, String)>) -> Vec<(u64, String)> {
+    lines.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
+    lines
+}
diff --git a/compiler/base/src/lib.rt b/compiler/base/src/lib.rt
index da9cf2f62..d8dfd907d 100644
--- a/compiler/base/src/lib.rt
+++ b/compiler/base/src/lib.rt
@@ -8,2 +8,3 @@ mod buckets;
 pub mod checked;
+pub mod counts;
 mod diagnostics;
diff --git a/compiler/cli/rattle/src/main.rt b/compiler/cli/rattle/src/main.rt
index f444e945b..448bf41b6 100644
--- a/compiler/cli/rattle/src/main.rt
+++ b/compiler/cli/rattle/src/main.rt
@@ -62,2 +62,33 @@ fn run() -> Result<(), String>
     let words: Vec<String> = words.skip(1).collect();
+    counted(words)
+}
+
+/// `rattle calls --output FILE` and `rattle functions --output FILE` write those lines of a profile.
+/// All add to, or read, the file after a last `--counts`.
+#[unconfined]
+fn counted(mut words: Vec<String>) -> Result<(), String> {
+    if words.len() < 3 || words[words.len() - 2] != "--counts" {
+        return run_with(words);
+    }
+    let path = words[words.len() - 1].clone();
+    words.truncate(words.len() - 2);
+    let lines = match words[0].as_str() {
+        "calls" => base::counts::calls(&base::counts::with_earlier(&path, false)),
+        "functions" => base::counts::functions(&base::counts::with_earlier(&path, false)),
+        _ => {
+            let outcome = run_with(words.clone());
+            base::counts::keep(&path, &base::counts::with_earlier(&path, true));
+            return outcome;
+        }
+    };
+    let mut text = String::new();
+    for (_, line) in lines {
+        text.push_str(&line);
+        text.push('\n');
+    }
+    std::fs::write(words[2].as_str(), text).map_err(|_| String::from("error: can't write the profile"))
+}
+
+#[unconfined]
+fn run_with(words: Vec<String>) -> Result<(), String> {
     if asks_for_help(&words) {
