"""Compare complete gzippy executables on the same input, including stdout writes."""
import argparse
import csv
import gzip
import hashlib
import io
from pathlib import Path
import random
import re
import statistics
import subprocess
import tempfile
import time


def digest(stream):
    result = hashlib.sha256()
    for block in iter(lambda: stream.read(1024 * 1024), b""):
        result.update(block)
    return result.hexdigest()


def sha(path):
    with path.open("rb") as source:
        return digest(source)


def executables(binaries):
    """Identical executables get a single observation, even through different paths."""
    result, seen = {}, set()
    for spec in binaries:
        name, sep, filename = spec.partition("=")
        if not sep or not re.fullmatch(r"[A-Za-z0-9_-]+", name) or name in seen:
            raise ValueError(f"expected a unique NAME=PATH, got {spec!r}")
        seen.add(name)
        path = Path(filename).resolve(strict=True)
        if not path.is_file():
            raise ValueError(f"expected an executable file at {path}")
        names, _ = result.setdefault(sha(path), ([], path))
        names.append(name)
    return result


def order(keys, rounds, seed):
    """Rotate all positions once before choosing a new random permutation."""
    rng = random.Random(seed)
    keys = list(keys)
    for i in range(rounds):
        if i % len(keys) == 0:
            rng.shuffle(keys)
        yield keys[:]
        keys.append(keys.pop(0))


def run(binary, args, timeout, original, expected):
    with tempfile.TemporaryFile() as output:
        start = time.perf_counter_ns()
        # A timed wait with no pipes can poll in 50 ms steps. Keep stderr
        # connected so communicate() can observe process exit immediately.
        process = subprocess.run([binary, *args], stdout=output, stderr=subprocess.PIPE, timeout=timeout)
        elapsed = time.perf_counter_ns() - start
        if process.returncode:
            raise RuntimeError(f"{binary} exited {process.returncode}: {process.stderr.decode(errors='replace')}")
        length = output.tell()
        output.seek(0)
        actual = digest(output)
        if expected is None:
            # Decode the first warmup independently. Every later run, including
            # all measured samples, must match those compressed bytes exactly.
            output.seek(0)
            with gzip.GzipFile(fileobj=output, mode="rb") as reader:
                if not length or digest(reader) != original:
                    raise ValueError(f"round trip failed for {binary}")
        elif actual != expected:
            raise ValueError(f"output mismatch for {binary} {args} ({actual} vs {expected})")
        return elapsed, length, actual


def report(case, samples, candidate, against):
    # Keep integer nanoseconds until after comparison. No loss on one worker
    # count or input can be cancelled by a speedup on another.
    medians = {name: statistics.median(times) for name, times in samples.items()}
    passed = all(medians[candidate] <= medians[name] for name in against)
    print("PASS" if passed else "FAIL", case,
          *(f"{name}={ns / 1e6:.6f}ms" for name, ns in medians.items()), flush=True)
    return passed


def measure(args, builds, writer, folder):
    original = sha(args.source)
    compressed = folder / "reference.gz"
    if "d" in args.levels:
        with compressed.open("wb") as target:
            subprocess.run(["gzip", "-6", "-n", "-c", args.source], stdout=target, check=True)
        reference = sha(compressed)
    writer.writerow(["workload", "workers", "round", "position", "build", "wall_ms",
                     "bytes", "validated_sha256", "input_sha256", "executable_sha256"])
    passed = True
    for workers in args.workers:
        for level in args.levels:
            decode = level == "d"
            case = "decompress" if decode else f"compress-{level}"
            flags = ["-d", compressed] if decode else ["--level", level, args.source]
            command = ["-n", "-c", "-p", str(workers), *flags]
            expected = original if decode else None
            samples = {}
            for names, binary in builds.values():
                times = []
                for name in names:
                    samples[name] = times
                _, _, expected = run(binary, command, args.timeout, original, expected)
            for rnd, sequence in enumerate(order(builds, args.rounds, args.seed), 1):
                for pos, key in enumerate(sequence, 1):
                    names, binary = builds[key]
                    ns, size, actual = run(binary, command, args.timeout, original, expected)
                    samples[names[0]].append(ns)
                    writer.writerow([case, workers, rnd, pos, "+".join(names), f"{ns / 1e6:.6f}",
                                     size, actual, reference if decode else original, key])
            passed &= report(f"{case} p{workers}", samples, args.candidate, args.against)
    if original != sha(args.source) or executables(args.binary) != builds:
        raise ValueError("the source or an executable changed during measurement")
    return passed


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True, help="uncompressed input")
    parser.add_argument("--binary", action="append", required=True, metavar="NAME=PATH")
    parser.add_argument("--csv", type=Path, required=True, help="new file for verified samples")
    parser.add_argument("--candidate", default="danger")
    parser.add_argument("--against", default="cargo,rattle", help="comma-separated baseline names")
    parser.add_argument("--workers", default="1,4,8", help="comma-separated worker counts")
    parser.add_argument("--levels", default="1,6,d", help="gzip levels 0 through 12, d for decode")
    parser.add_argument("--rounds", type=int, default=12)
    parser.add_argument("--timeout", type=int, default=180, help="seconds per invocation")
    parser.add_argument("--seed", type=int, default=71)
    args = parser.parse_args(argv)
    args.source = args.source.resolve(strict=True)
    args.levels = args.levels.split(",")
    args.against = args.against.split(",")
    try:
        args.workers = [int(n) for n in args.workers.split(",")]
        builds = executables(args.binary)
    except (ValueError, OSError) as error:
        parser.error(str(error))
    names = {name for group, _ in builds.values() for name in group}
    if not {args.candidate, *args.against} <= names or args.candidate in args.against:
        parser.error("supply a separate --binary for the candidate and each baseline")
    if min(*args.workers, args.rounds, args.timeout) <= 0:
        parser.error("workers, rounds and timeout must be positive")
    if any(level not in {"d", *map(str, range(13))} for level in args.levels):
        parser.error("use levels 0 through 12 or d")
    if any(len(keys) != len(set(keys)) for keys in (args.levels, args.workers, args.against)):
        parser.error("each level, worker count and baseline must be listed once")
    if args.csv.exists():
        parser.error(f"choose a new output file, {args.csv} exists")
    # Publish only complete, validated results. Failed comparisons are still data.
    out = io.StringIO()
    with tempfile.TemporaryDirectory() as folder:
        passed = measure(args, builds, csv.writer(out, lineterminator="\n"), Path(folder))
    with args.csv.open("x", newline="") as target:
        target.write(out.getvalue())
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
