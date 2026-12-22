#!/usr/bin/env bun
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Times every codec, and writes results/timings.csv.
import { ok, throws } from "assert";
import { $, Glob } from "bun";
import fs from "fs";
import zlib from "zlib";
import { CODECS, EXPERIMENTS, run, shuffled, size } from "./codecs.js";

const { CORES, CORPUS, FILES, REPEATS } = process.env;
const cores = (CORES || "1").split(",");
const BATCH = 64 << 20;

const paths = [...new Glob(`${CORPUS || "corpus"}/*/*`).scanSync()].sort();
const files = paths.filter(it => it.match(FILES)).sort((a, b) => size(b) - size(a));
ok(files.length > 1, "FILES has to match two files, since one batch warms up on another");
ok(fs.readFileSync("/sys/kernel/mm/transparent_hugepage/enabled").includes("[madvise]"), "see README.md on huge pages");

// Deals the files like cards, the largest first, so that the batches are alike.
function batches(seed) {
  let total = 0;
  for (const file of files) total += size(file);
  const count = Math.min(1 + Math.ceil(total / BATCH), files.length);
  const hands = Array.from({ length: count }, () => []);
  for (let at = 0; at < files.length; at += hands.length) {
    const round = shuffled(files.slice(at, at + hands.length), seed);
    for (const [hand, file] of round.entries()) hands[hand].push(file);
  }
  return hands.map(hand => shuffled(hand, "order" + seed));
}

// Each core takes the next job when it is free. A job's collector mustn't run beside a driver.
process.env.BUN_JSC_useConcurrentGC = "0";
async function onCores(script, jobs) {
  async function work(core) {
    while (jobs.length) {
      console.log(script, jobs.length, "left");
      const job = JSON.stringify(jobs.shift());
      const rows = await $`taskset -c ${core} ${import.meta.dir}/${script} ${core} ${job}`.text();
      fs.appendFileSync("results/timings.csv", rows);
    }
  }
  await Promise.all(cores.map(work));
}

await $`rm -rf streams; mkdir streams`;
const columns = "repeat,core,process,format,action,codec,build,setting,file,size,coded,nanoseconds";
fs.writeFileSync("results/timings.csv", columns + "\n");

// A decoder that skipped the checksum would be faster.
const wrong = zlib.deflateSync(fs.readFileSync(files[0]));
wrong[wrong.length - 1] ^= 1;
fs.writeFileSync("streams/wrong", wrong);
for (const codec in CODECS) {
  for (const build of CODECS[codec].builds) {
    throws(() => run(codec + build, "decompress-zlib", 0, [files[0]], () => "streams/wrong"));
  }
}

await onCores("make-streams.js", batches(0));

const jobs = [];
for (let repeat = 1; repeat <= (REPEATS || 5); repeat++) {
  const dealt = batches(repeat);
  for (const [at, batch] of dealt.entries()) {
    const other = dealt.at(at - 1);
    for (const [kind, format] of EXPERIMENTS) jobs.push({ repeat, kind, format, batch, other });
  }
}
await onCores("time-batch.js", jobs);
