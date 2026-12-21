import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from compare import stage


class Staging(unittest.TestCase):
    def test_uses_the_returned_directory_and_ships_the_rattle_helper(self):
        with tempfile.TemporaryDirectory() as place:
            emitted = Path(place, "other cache", "counter-abcd")
            emitted.mkdir(parents=True)
            (emitted / "counter.rs").write_text("fn main() {}")
            out = Path(place, "comparison")
            with patch("compare.subprocess.run") as run, \
                    patch("compare.subprocess.check_output", return_value=f"{emitted}\n") as emit:
                stage(out, ["counter"], "my-danger")
            self.assertEqual(run.call_args.args[0][:2], ["my-danger", "test"])
            self.assertEqual(emit.call_args.args[0][:2], ["my-danger", "emit"])
            self.assertEqual((out / "counter_danger.rs").read_text(), "fn main() {}")
            self.assertTrue((out / "rattle-library.sh").is_file())
