import csv
import gzip
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import gzippy


class Gzippy(unittest.TestCase):
    def test_each_position_once_per_cycle(self):
        for size in range(1, 6):
            orders = list(gzippy.order(range(size), 2 * size, 71))
            self.assertEqual(orders, list(gzippy.order(range(size), 2 * size, 71)))
            for start in [0, size]:
                for column in zip(*orders[start:start + size]):
                    self.assertEqual(sorted(column), list(range(size)))

    def test_one_nanosecond_regression_against_either_baseline_fails(self):
        for slow in ("cargo", "rattle"):
            samples = {"danger": [99, 100, 1000], "cargo": [100], "rattle": [100]}
            self.assertTrue(gzippy.report("compress-6", samples, "danger", ["cargo", "rattle"]))
            samples[slow] = [99]
            self.assertFalse(gzippy.report("compress-6", samples, "danger", ["cargo", "rattle"]))

    def test_identical_builds_share_measurements_and_bad_bytes_abort(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            data = root / "input"
            data.write_bytes(b"rust and danger")
            args = ["--source", str(data), "--workers", "1", "--levels", "1", "--rounds", "3"]
            for name, content in [("cargo", b"a"), ("danger", b"a"), ("rattle", b"b")]:
                (root / name).write_bytes(content)
                args += ["--binary", f"{name}={root / name}"]
            result = root / "results.csv"
            args += ["--csv", str(result)]
            good = gzip.compress(data.read_bytes(), mtime=0)

            def emit(command, stdout, **kwargs):
                stdout.write(good)
                return gzippy.subprocess.CompletedProcess(command, 0)

            with patch("gzippy.subprocess.run", side_effect=emit) as invoke:
                gzippy.main(args)
                self.assertEqual(invoke.call_count, 8)  # two warmups and six samples
            with result.open() as stream:
                rows = list(csv.DictReader(stream))
            self.assertEqual(len(rows), 6)
            self.assertEqual({row["build"] for row in rows}, {"cargo+danger", "rattle"})
            result.unlink()
            with patch("gzippy.subprocess.run", side_effect=emit) as invoke:
                original = good
                good = gzip.compress(b"wrong", mtime=0)
                with self.assertRaisesRegex(ValueError, "round trip failed"):
                    gzippy.main(args)
                self.assertFalse(result.exists())

                def corrupt_last(command, stdout, **kwargs):
                    stdout.write(good if invoke.call_count == 8 else original)
                    return gzippy.subprocess.CompletedProcess(command, 0)

                invoke.reset_mock()
                invoke.side_effect = corrupt_last
                with self.assertRaisesRegex(ValueError, "output mismatch"):
                    gzippy.main(args)
                self.assertFalse(result.exists())
