import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from compare import ROOT, build, stage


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
            self.assertEqual((out / "counter.dg").read_bytes(),
                             (ROOT / "bench/agent/counter/counter.dg").read_bytes())
            self.assertTrue((out / "rattle-library.sh").is_file())

    @patch("compare.platform.machine", return_value="x86_64")
    @patch("compare.platform.system", return_value="Linux")
    def test_build_uses_stock_cli_and_distinct_backend_inputs(self, *_):
        with tempfile.TemporaryDirectory() as place, \
                patch("compare.shutil.which", return_value="./bin/danger") as which, \
                patch("compare.subprocess.run") as run:
            run.return_value.returncode = 0
            folder = Path(place)
            build(folder, ["counter"], ("danger", "rustc", "rattle", "dgo3"), "./bin/danger")
            which.assert_called_once_with("./bin/danger")
            _, stock, rustc, rattle, dgo3 = run.call_args_list
            self.assertEqual(stock.kwargs["cwd"], folder)
            self.assertEqual(stock.args[0], [Path.cwd() / "bin/danger", "build", "--release",
                                             "counter.dg", "-o", "counter-danger"])
            self.assertEqual(rustc.args[0][-3:], ["counter.rs", "-o", "counter-rustc"])
            self.assertEqual(rattle.args[0][-2:], ["counter.rs", "counter-rattle"])
            self.assertEqual(dgo3.args[0][-2:], ["counter_danger.rs", "counter-dgo3"])

    @patch("compare.platform.machine", return_value="x86_64")
    @patch("compare.platform.system", return_value="Linux")
    def test_missing_cli_never_falls_back_to_rustc(self, *_):
        with patch("compare.shutil.which", return_value=None), \
                patch("compare.subprocess.run") as run, self.assertRaisesRegex(SystemExit, "--cli"):
            build(Path("."), ["counter"])
        run.assert_not_called()
