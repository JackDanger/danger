import json
from pathlib import Path
import unittest

import compute


class ComputeBenchTest(unittest.TestCase):
    def test_all_kernel_sources_exist_and_are_valid_utf8(self):
        self.assertEqual(len(compute.KERNELS), 6)
        self.assertEqual(len(compute.RELEASE_BENCHMARKS), 7)
        for name in compute.ALL_KERNELS:
            path = compute.kernel_source(name)
            self.assertTrue(path.is_file(), f"missing kernel {path}")
            text = path.read_text(encoding="utf-8")
            self.assertIn("fn main()", text)

    def test_strip_contracts_removes_only_contract_attributes(self):
        src = (
            "#[cfg(target_arch = \"aarch64\")]\n"
            "#[requires(x < 100)]\n"
            "#[ensures(|r| r <= 100)]\n"
            "fn f(x: u32) -> u32 { x + 1 }\n"
        )
        self.assertTrue(compute.has_contracts(src))
        stripped = compute.strip_contracts(src)
        self.assertFalse(compute.has_contracts(stripped))
        self.assertIn('#[cfg(target_arch = "aarch64")]', stripped)
        self.assertNotIn("#[requires", stripped)
        self.assertNotIn("#[ensures", stripped)
        self.assertEqual(len(src.splitlines()), len(stripped.splitlines()))

    def test_summarize_checks_differential_parity_and_ratios(self):
        sample = {
            "quant_gemm": {
                "danger_output": "quant_gemm deadbeef00000001",
                "rustc_output": "quant_gemm deadbeef00000001",
                "danger_ms": [20.0, 21.0, 19.0],
                "rustc_ms": [25.0, 24.0, 26.0],
                "opt_report": None,
            },
            "dot_norm": {
                "danger_output": "dot_norm aaaa bbbb",
                "rustc_output": "dot_norm aaaa bbbb",
                "danger_ms": [10.0, 10.0, 10.0],
                "rustc_ms": [10.0, 10.0, 10.0],
                "opt_report": {"proved_fns": 3, "elided": 6, "kept": 1},
            },
        }
        rows, ok = compute.summarize(sample)
        self.assertTrue(ok)
        self.assertEqual(rows[0]["danger_ms"], 20.0)
        self.assertEqual(rows[0]["rustc_ms"], 25.0)
        self.assertEqual(rows[0]["ratio"], 0.8)
        # Ensure JSON serializability.
        encoded = json.dumps(rows)
        self.assertIn("quant_gemm", encoded)

    def test_summarize_flags_differential_mismatch(self):
        bad = {
            "simd_scan": {
                "danger_output": "simd_scan 0001",
                "rustc_output": "simd_scan 0002",
                "danger_ms": [5.0],
                "rustc_ms": [5.0],
                "opt_report": None,
            }
        }
        rows, ok = compute.summarize(bad)
        self.assertFalse(ok)
        self.assertFalse(rows[0]["differential_match"])


if __name__ == "__main__":
    unittest.main()
