#!/usr/bin/env bun
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// time-batch.js CORE JOB times every codec on a batch of files, and prints rows of timings.csv.
import { ok } from "assert";
import fs from "fs";
import zlib from "zlib";
import { CODECS, STREAMS, run, shuffled, size, streamOf } from "./codecs.js";

const core = process.argv[2];
const { repeat, kind, format, batch, other } = JSON.parse(process.argv[3]);
const inflate = format == "zlib" ? zlib.inflateSync : zlib.inflateRawSync;
const originals = {};
for (const file of batch) originals[file] = fs.readFileSync(file);

// A warm process first codes another batch's files, except the long ones.
const warmUp = kind == "warm" ? other.filter(file => size(file) < 12 << 20) : [];

const tasks = [];
for (const [codec, { builds, first, last }] of Object.entries(CODECS)) {
  for (const build of builds) {
    for (let level = first; level <= last; level++) tasks.push(["compress", codec, build, level]);
    for (const stream of STREAMS) tasks.push(["decompress", codec, build, stream]);
  }
}

for (const task of shuffled(tasks, repeat + batch[0])) {
  const [action, codec, build, setting] = task;
  const isCompressing = action == "compress";
  const level = isCompressing ? setting : 0;
  const inputOf = file => (isCompressing ? file : streamOf(file, setting, format));
  const times = {};

  // A task runs up to three times, if it is quick.
  const deadline = performance.now() + 1000;
  for (let turn = 0; turn < 3 && performance.now() < deadline; turn++) {
    const processes = kind == "fresh" ? batch.map(file => [file]) : [shuffled(batch, turn)];
    for (const files of processes) {
      const calls = run(codec + build, `${action}-${format}`, level, [...warmUp, ...files], inputOf);
      for (const { file, time, output } of calls.slice(warmUp.length)) {
        const decoded = isCompressing ? inflate(output) : output;
        ok(decoded.equals(originals[file]), `wrong output: ${task} ${file}`);
        const coded = isCompressing ? output.length : size(inputOf(file));
        const row = [repeat, core, kind, format, ...task, file, size(file), coded].join();
        (times[row] ??= []).push(time);
      }
    }
  }
  for (const row in times) console.log(`${row},${times[row].join(" ")}`);
}
