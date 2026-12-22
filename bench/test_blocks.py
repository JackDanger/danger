import unittest

from compare import valid


class Blocks(unittest.TestCase):
    def test_checks_work_and_final_reduction(self):
        total = 522_814_382_048
        rows = [f"worker {i} blocks 128 sum {total // 8} observed {(i + 1) * (total // 8)}"
                for i in range(8)]
        self.assertTrue(valid("blocks", rows[::-1]))
        for old, new in [("worker 7", "worker 6"), ("blocks 128", "blocks 127"),
                         ("sum 65351797756", "sum 1"), (f"observed {total}", "observed 0")]:
            self.assertFalse(valid("blocks", rows[:-1] + [rows[-1].replace(old, new)]))
