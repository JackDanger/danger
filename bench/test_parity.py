import io
import unittest

from parity import check


class Parity(unittest.TestCase):
    def result(self, rows):
        return check(io.StringIO("a-danger,a-rattle,a-rustc\n" + rows))

    def test_tie_and_median(self):
        self.assertTrue(self.result("1,1,1\n2,2,3\n99,3,4\n"))

    def test_either_loss_fails_without_rounding(self):
        self.assertFalse(self.result("1.000001,1,2\n"))
        self.assertFalse(self.result("1.000001,2,1\n"))

    def test_incomplete_or_invalid(self):
        for rows in ("", "1,2\n", "nan,1,1\n", "0,1,1\n"):
            with self.assertRaises(ValueError):
                self.result(rows)

    def test_both_danger_backends_must_pass_if_present(self):
        header = "a-danger,a-rattle,a-rustc,a-dgo3\n"
        self.assertTrue(check(io.StringIO(header + "1,2,2,2\n")))
        self.assertFalse(check(io.StringIO(header + "1,2,2,3\n")))
        self.assertFalse(check(io.StringIO(header + "3,2,2,1\n")))
