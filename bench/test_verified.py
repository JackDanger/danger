import csv
import tempfile
import unittest
from pathlib import Path

from verified import BUILDS, report


class Verified(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)
        self.out = self.work / "out"
        self.out.mkdir()
        (self.out / "sample.provenance").write_text("axioms none\n")
        for i in range(1, 4):
            for build in BUILDS:
                base = self.out / f"sample.{build}.{i}"
                Path(f"{base}.status").write_text("0\n")
                Path(f"{base}.out").write_bytes(b"ok\n")
                Path(f"{base}.err").write_text("sample: finished in 1ms\n")

    def test_compare_unrounded_medians(self):
        self.out.joinpath("sample.llvm-verified.1.err").write_text("finished in 1s\n")
        self.out.joinpath("sample.llvm-verified.2.err").write_text("finished in 1000µs\n")
        self.assertTrue(report(self.work, 3, ["sample"]))
        with (self.work / "times.csv").open() as f:
            rows = list(csv.DictReader(f))
        self.assertEqual([float(row["verified_ms"]) for row in rows], [1000, 1, 1])
        self.out.joinpath("sample.llvm-verified.3.err").write_text("finished in 1000001ns\n")
        self.assertFalse(report(self.work, 3, ["sample"]))

    def test_incomplete_results(self):
        with self.assertRaises(FileNotFoundError):
            report(self.work, 4, ["sample"])
        self.assertFalse((self.work / "times.csv").exists())

    def test_refuse_missing_or_nonempty_axiom_records(self):
        for value in ("", "axioms listed in axioms", "axioms none\naxioms listed in axioms"):
            with self.subTest(value=value):
                (self.out / "sample.provenance").write_text(value)
                with self.assertRaises(ValueError):
                    report(self.work, 3, ["sample"])

    def test_bad_results(self):
        for extension, value in [
            ("err", "missing timing"),
            ("err", "finished in 0ms"),
            ("err", "finished in 1ms\nfinished in 1ms"),
            ("status", "1"),
            ("out", "different result"),
            ("out", ""),
        ]:
            with self.subTest(extension=extension, value=value):
                f = self.out / f"sample.rustc.3.{extension}"
                old = f.read_bytes()
                f.write_text(value)
                with self.assertRaises(ValueError):
                    report(self.work, 3, ["sample"])
                f.write_bytes(old)
        self.assertFalse((self.work / "times.csv").exists())


if __name__ == "__main__":
    unittest.main()
