#!/usr/bin/env bun
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// make-streams.js CORE JOB compresses the job's files for the decoders.
import { CODECS, STREAMS, run, streamOf } from "./codecs.js";

const files = JSON.parse(process.argv[3]);
for (const stream of STREAMS) {
  const [codec, level] = stream.split(":");
  const program = codec + CODECS[codec].builds[0];
  for (const { file, output } of run(program, "compress-zlib", level, files, file => file)) {
    await Bun.write(streamOf(file, stream, "zlib"), output);
    await Bun.write(streamOf(file, stream, "raw"), output.subarray(2, -4));
  }
}
