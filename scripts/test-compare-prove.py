#!/usr/bin/env python3
"""Tests scripts/compare-prove.py with small scripts in place of `danger`, so it takes a second and builds nothing."""

import importlib.util
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent / "compare-prove.py"
spec = importlib.util.spec_from_file_location("compare_prove", SCRIPT)
tool = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tool)

LEMMA = "pass: line 5: lemma `a`: proved for runs of every length and every CAP, N where CAP >= 2, up to the first integer overflow, which it does not rule out at lines 4, 52; the aux code at line 9 is only explored (z3)"
CLAIM = "pass: line 7: `b`: proved for runs of every length, for every value of the params where CAP >= 2, whatever value a read weaker than `seqcst` returns"
OPEN = "warning: line 8: `panic` is not proved: a step may panic"
BROKEN = "error: line 7: `b` is broken: a run reaches a state that violates it"


class Claims(unittest.TestCase):
    def weaker(self, old, new):
        return tool.compare_claims(old, new)[0]

    def test_the_same_is_not_weaker(self):
        for said in (LEMMA, CLAIM, OPEN, BROKEN, "\n".join([LEMMA, CLAIM, OPEN])):
            self.assertEqual(tool.compare_claims(said, said), ([], []))

    def test_each_loss_is_weaker(self):
        losses = [
            (LEMMA, LEMMA.replace(" and every CAP, N where", " and every CAP, only with N = 3, where")),
            (LEMMA, LEMMA.replace("CAP >= 2", "CAP >= 2 and N >= 1")),
            (LEMMA, LEMMA.replace("4, 52", "4, 44, 52")),
            (LEMMA, LEMMA.replace("line 9 is", "lines 9, 10 is")),
            (LEMMA, LEMMA.replace("every CAP, N", "every CAP")),
            (CLAIM, CLAIM + ", up to the first integer overflow"),
            (CLAIM, CLAIM + ", up to the first panic"),
            (CLAIM, CLAIM.split(", whatever")[0]),
            (CLAIM, CLAIM + ", on Tuesdays"),
            (CLAIM, OPEN),
            (CLAIM, "warning: line 7: `b` is not proved: z3 gave up on it"),
            (BROKEN, "warning: line 7: `b` is not proved: z3 gave up on it"),
            (CLAIM, BROKEN),
            (BROKEN, CLAIM),
        ]
        for old, new in losses:
            self.assertEqual(len(self.weaker(old, new)), 1, f"{old}\n{new}")

    def test_a_gain_is_not_weaker_and_is_told(self):
        for old, new in [
            (LEMMA.replace("4, 52", "4, 44, 52"), LEMMA),
            (CLAIM + ", up to the first integer overflow", CLAIM),
            ("warning: line 7: `b` is not proved: z3 gave up on it", CLAIM),
            ("warning: line 7: `b` is not proved: z3 gave up on it", "warning: line 7: `b` is not proved: it is not inductive"),
        ]:
            weaker, other = tool.compare_claims(old, new)
            self.assertEqual((weaker, len(other)), ([], 1), f"{old}\n{new}")


class Runs(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = Path(folder.name)

    def danger(self, name, said, code=0, check=0, proof="proof"):
        """A `danger` that says this, and notes each run."""
        file = self.folder / name
        file.write_text(f"#!/bin/sh\necho run >> {self.folder}/{name}.runs\ncat <<'END'\n{said}\nEND\n[ $3 = --check ] && exit {check}\nprintf '{proof}' > ${{2%.dg}}.proof\n{f'exit {code}' if isinstance(code, int) else code}\n")
        file.chmod(0o755)
        return file

    def compare(self, old, new):
        done = subprocess.run([sys.executable, SCRIPT, old, new, "--models", "peterson", "--results", self.folder / "kept"], capture_output=True, text=True)
        return done.returncode, done.stdout + done.stderr

    def test_exit_codes(self):
        old = self.danger("old", CLAIM)
        for new, code, says in [
            (self.danger("same", CLAIM), 0, "no verdict got weaker"),
            (self.danger("longer", CLAIM, proof="a longer proof"), 0, "5 -> 14 bytes"),
            (self.danger("open", OPEN, code=2), 1, "WEAKER: peterson"),
            (self.danger("gives-up", "cannot prove: no work left", code=2), 1, "nothing is said now of its 1 claims: cannot prove"),
            (self.danger("refuses", CLAIM, check=2), 1, "check of the saved proof: exit 0 is 2 now"),
            (self.danger("homeless", "", code=4, check=4), 2, "CANNOT COMPARE: peterson"),
            (self.danger("killed", CLAIM, code=137), 2, "CANNOT COMPARE: peterson"),
            (self.danger("hungry", CLAIM, code="kill -9 $$"), 2, "killed by signal 9"),
            (self.danger("late", f"undecided: {tool.OUT_OF_TIME} after 15 minutes", code=2), 2, "CANNOT COMPARE: peterson"),
        ]:
            got, said = self.compare(old, new)
            self.assertEqual(got, code, said)
            self.assertIn(says, said)

    def test_a_baseline_that_says_nothing_is_no_baseline(self):
        got, said = self.compare(self.danger("silent", ""), self.danger("new", CLAIM))
        self.assertEqual(got, 2, said)

    def test_results_are_kept_by_contents_and_never_for_a_script(self):
        script = self.danger("script", CLAIM)
        kept = self.folder / "kept"
        tool.results(script, None, "peterson", kept, False)
        self.assertFalse(kept.exists())
        runs = []
        say = lambda *_: runs.append(1) or {"code": 0, "said": CLAIM, "errors": "", "cpu": 0.0}
        real, tool.run = tool.run, say
        self.addCleanup(setattr, tool, "run", real)
        binary, other = self.folder / "binary", self.folder / "other"
        binary.write_bytes(b"\x7fELF one")
        other.write_bytes(b"\x7fELF two")
        self.assertEqual([tool.results(b, None, "peterson", kept, again)[1] for b, again in ((binary, False), (binary, False), (other, False), (binary, True))], [False, True, False, False])
        before = len(runs)
        for file in kept.iterdir():
            self.assertEqual(json.loads(file.read_text())["runs"]["find"]["said"], CLAIM)
        tool.run = lambda *_: {"code": None, "said": "", "errors": "no answer", "cpu": 0.0}
        other.write_bytes(b"\x7fELF three")
        tool.results(other, None, "peterson", kept, False)
        self.assertEqual(len(list(kept.iterdir())), 2)
        self.assertEqual(before, 6)


if __name__ == "__main__":
    unittest.main()
