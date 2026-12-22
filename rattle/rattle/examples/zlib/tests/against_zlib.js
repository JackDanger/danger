#!/usr/bin/env bun
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// against_zlib.js FOLDER SAMPLE [SKIPPED].. tests the programs against the system's zlib.
// FOLDER has each executable as NAME/NAME, as Bazel lays them out.
// SAMPLE is any file of a few megabytes. SKIPPED is the name of a test to leave out.
import { deepStrictEqual as same, ok } from "assert";
import { dlopen, ptr } from "bun:ffi";
import fs from "fs";

const [folder, samplePath, ...skipped] = process.argv.slice(2);
const SAMPLE = fs.readFileSync(samplePath);
const [DONE, CALL_FAILED, INVALID, TOO_SMALL] = [0, 1, 2, 3];
const REFUSED = [INVALID, Buffer.alloc(0)];

const join = (...parts) => Buffer.concat(parts.map(it => Buffer.from(it)));
const upTo = (end, step = 1) => Array.from({ length: Math.ceil(end / step) }, (_, i) => i * step);

let seed = 1;
const below = n => ((seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0) / 2 ** 32 * n) | 0;
const choice = list => list[below(list.length)];
const noise = size => Buffer.alloc(size).map(() => below(256));

// ---- zlib

const returning = (returns, ...args) => ({ returns, args });
const [installed] = String(Bun.spawnSync(["/sbin/ldconfig", "-p"]).stdout).match(/\/\S*\/libz\.so\.1$/m);
const libz = dlopen(installed, {
  adler32: returning("u64", "u64", "ptr", "u32"),
  deflateInit2_: returning("int", "ptr", "int", "int", "int", "int", "int", "ptr", "int"),
  deflate: returning("int", "ptr", "int"),
  deflateEnd: returning("int", "ptr"),
  inflateInit2_: returning("int", "ptr", "int", "ptr", "int"),
  inflate: returning("int", "ptr", "int"),
  inflateEnd: returning("int", "ptr"),
}).symbols;
const [SYNC_FLUSH, FINISH, STREAM_END, RAW] = [2, 4, 1, -15];
const VERSION = Buffer.from("1\0");
const room = Buffer.alloc(2 * SAMPLE.length + (1 << 24));

// A z_stream's words begin with next_in, avail_in, total_in, next_out, avail_out and total_out.
function code(input, start, step, end) {
  const [state, held] = [new BigUint64Array(14), join(input, [0])];
  same(start(state), 0);
  state.set([ptr(held), input.length, 0, ptr(room), room.length, 0].map(BigInt));
  const status = step(state);
  end(state);
  return { status, out: join(room.subarray(0, Number(state[5]))), taken: held.subarray(0, Number(state[2])) };
}

function deflate(data, { level = 6, bits = 15, strategy = 0, flush = FINISH } = {}) {
  const start = it => libz.deflateInit2_(it, level, 8, bits, 8, strategy, VERSION, it.byteLength);
  return code(data, start, it => libz.deflate(it, flush), libz.deflateEnd).out;
}

// The output and the bytes that it took, if the input starts with a stream.
function inflate(stream, bits = 15) {
  const start = it => libz.inflateInit2_(it, bits, VERSION, it.byteLength);
  const done = code(stream, start, it => libz.inflate(it, FINISH), libz.inflateEnd);
  return done.status == STREAM_END ? done : null;
}

function wrapped(body, data) {
  const trailer = Buffer.alloc(4);
  trailer.writeUInt32BE(Number(libz.adler32(1, join(data, [0]), data.length)));
  return join([0x78, 0x9c], body, trailer);
}

// ---- The programs

function run(program, stdin, words = [], stdout = "pipe") {
  const done = Bun.spawnSync([`${folder}/${program}/${program}`, ...words.map(String)], { stdin, stdout });
  return [done.exitCode, done.stdout];
}

function compress(data, ...level) {
  const [status, stream] = run("compress", data, level);
  same(status, DONE);
  same(inflate(stream), { status: STREAM_END, out: data, taken: stream });
  return stream;
}

// Its checksum is mended, so that the damage decides.
function damagedStream() {
  const start = below(SAMPLE.length);
  const data = SAMPLE.subarray(start, start + choice([0, 1, 5, 40, 300, 2000]));
  const body = deflate(data, { level: below(10), bits: RAW, strategy: below(5) });
  for (const _ of upTo(below(4))) body[below(Math.min(body.length, choice([3, 20, 80, 2000])))] ^= 1 << below(8);
  const { out, taken } = inflate(body, RAW) ?? { out: data, taken: body };
  return wrapped(taken, out);
}

const HELLO = join("hello world".repeat(1000));

const tests = {
  round_trips() {
    for (const data of [join(""), join("a"), HELLO, noise(300000), SAMPLE]) {
      for (const level of [[], [0], [1], [6], [9], [10]]) {
        const stream = compress(data, ...level);
        same(run("decompress", stream), [DONE, data]);
        same(run("decompress", join(stream, "x")), REFUSED);
        same(run("decompress", stream.subarray(0, -1)), REFUSED);
      }
    }
    same(run("round_trip", join(""), ["hello hello hello"]), [DONE, join("")]);
  },

  no_room_to_spare() {
    for (const size of [0, 1, 2, 100, 322, 400, 5000, 70000]) {
      for (const [data, level] of [[SAMPLE, 0], [SAMPLE, 6], [HELLO, 6]]) {
        const part = data.subarray(0, size);
        const stream = deflate(part, { level });
        same(run("sized", stream, [part.length]), [DONE, part]);
        if (size > 0) same(run("sized", stream, [part.length - 1]), [TOO_SMALL, join("")]);
      }
    }
    const zeros = Buffer.alloc(300 << 20);
    ok(run("decompress", run("compress", zeros, [1])[1])[1].equals(zeros));
  },

  kinds_of_blocks() {
    const part = at => deflate(SAMPLE.subarray(at, at + 5000), { bits: RAW, strategy: below(5), flush: SYNC_FLUSH });
    const body = join(...upTo(SAMPLE.length, 5000).map(part), deflate(join(""), { bits: RAW }));
    same(run("decompress", wrapped(body, SAMPLE)), [DONE, SAMPLE]);
  },

  headers_and_trailers() {
    for (let bits = 9; bits <= 15; bits++) same(run("decompress", deflate(HELLO, { bits })), [DONE, HELLO]);
    const stream = deflate(HELLO);
    for (const end of upTo(stream.length)) same(run("decompress", stream.subarray(0, end)), REFUSED);
    for (const wrong of [[0x77, 0x09], [0x88, 0x1c], [0x78, 0x9d], [0x78, 0x20]]) {
      same(run("decompress", join(wrong, stream.subarray(2))), REFUSED);
    }
    same(run("decompress", join(stream.subarray(0, -1), [0])), REFUSED);
    for (const level of upTo(10)) same(compress(join("x"), level)[1], deflate(join("x"), { level })[1]);
  },

  reference() {
    const framed = data => join(new Uint32Array([data.length]).buffer, data);
    const short = deflate(join("hi"));
    const streams = [
      [deflate(SAMPLE), join(short, "x"), join(short.subarray(0, -1), [0])],
      upTo(short.length).map(end => short.subarray(0, end)),
      upTo(1 << 16).map(header => join([header >> 8, header & 255], short.subarray(2))),
      upTo(50000).map(damagedStream),
    ].flat();
    const answers = streams.map(stream => {
      const done = inflate(stream);
      return done?.taken.length == stream.length ? framed(done.out) : join([255, 255, 255, 255]);
    });
    same(run("reference", Buffer.concat(streams.map(framed))), [DONE, Buffer.concat(answers)]);
  },

  sizes() {
    for (const size of [0, 1, 5, 100, 32768, 65534, 65535, 65536, 131070, 300000]) {
      const data = noise(size);
      for (const level of upTo(11)) ok(compress(data, level).length <= 6 + size + 5 * (Math.floor(size / 65535) + 1));
    }
    const data = noise(3000000);
    for (const level of upTo(11)) same(compress(data, level).subarray(2), compress(data, 0).subarray(2));
  },

  repetitive_words() {
    let [before, fibonacci, thueMorse] = [join("a"), join("ab"), join("b")];
    while (fibonacci.length < 1 << 20) [before, fibonacci] = [fibonacci, join(fibonacci, before)];
    while (thueMorse.length < 1 << 20) thueMorse = join(thueMorse, thueMorse.map(it => it ^ 1));
    for (const word of [fibonacci, thueMorse]) {
      for (let level = 4; level <= 10; level++) ok(compress(word, level).length <= deflate(word).length);
    }
  },

  repeated_noise() {
    for (const size of upTo(8).map(it => 20000 + it)) {
      const data = join(noise(2048), ...Array(20).fill(noise(size)));
      for (const level of [1, 2, 3]) ok(compress(data, level).length <= 1.05 * deflate(data, { level }).length);
    }
  },

  wrong_levels() {
    const data = SAMPLE.subarray(0, 100000);
    for (const wrong of ["zlib", "11", "20", "100", "-1", "06", ""]) same(compress(data, wrong), compress(data, 6));
  },

  kinds_of_files() {
    const readFrom = source => inflate(run("compress", source)[1]).out;
    for (const path of [samplePath, "/proc/sys/kernel/pid_max"]) {
      same(readFrom(fs.openSync(path)), fs.readFileSync(path));
    }

    const libc = dlopen("libc.so.6", {
      pipe2: returning("int", "ptr", "int"),
      socketpair: returning("int", "int", "int", "int", "ptr"),
    }).symbols;
    const [UNIX, SEQPACKET, ends] = [1, 5, new Int32Array(2)];
    const inPackets = (...packets) => {
      for (const packet of packets) fs.writeSync(ends[1], packet);
      fs.closeSync(ends[1]);
      same(readFrom(ends[0]), join(...packets));
    };
    same(libc.pipe2(ends, fs.constants.O_DIRECT), 0);
    inPackets(SAMPLE.subarray(0, 8192));
    same(libc.socketpair(UNIX, SEQPACKET, 0, ends), 0);
    inPackets(SAMPLE.subarray(0, 100000), SAMPLE.subarray(0, 100));

    const full = fs.openSync("/dev/full", "w");
    same(run("compress", join("x"), [], full)[0], CALL_FAILED);
    same(run("compress", full), [CALL_FAILED, join("")]);
  },
};

for (const [name, test] of Object.entries(tests)) {
  if (skipped.includes(name)) continue;
  test();
  console.log(name, "passed");
}
