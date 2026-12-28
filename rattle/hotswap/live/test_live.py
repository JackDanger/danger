# SPDX-License-Identifier: Apache-2.0
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import unittest

from live import LIMIT, Old, New, Store, build, forward, inverse


class Migration(unittest.TestCase):
    def test_roundtrip_and_repair(self):
        for length in range(5):
            for chars in product("a ø🙂", repeat=length):
                old = Old(LIMIT-1, "".join(chars))
                self.assertEqual(inverse(forward(old)), old)
                store = Store(None)
                store.rows["k"] = old
                store.upgrade = "v2"
                edited = store.request("k", "surname", "van der Meer")
                store.upgrade = None
                self.assertEqual(forward(store.request("k", "get")), edited)

    def test_reject_loss(self):
        for row in [New(0, "Grace", "Hopper", False), New(LIMIT, "", "", True),
                    New(0, "a b", "", True)]:
            with self.assertRaises(ValueError):
                inverse(row)

    def test_native(self):
        with TemporaryDirectory() as tmp, ThreadPoolExecutor(1) as pool:
            store = Store(build("v1", Path(tmp)))
            pending = pool.submit(build, "v2", Path(tmp))
            self.assertEqual(store.request("ada", "tick").count, 1)
            store.upgrade = pending.result()
            self.assertEqual(store.request("ada", "tick"), New(3, "Ada", "Lovelace", True))
            self.assertIsInstance(store.rows["grace"], Old)
            store.request("grace", "surname", "Hopper")
            store.rows["max"] = Old(LIMIT-1, "X")
            with self.assertRaises(ValueError):
                store.request("max", "tick")
            self.assertEqual(store.rows["max"], Old(LIMIT-1, "X"))
            store.upgrade = Path("/usr/bin/false")
            with self.assertRaises(subprocess.CalledProcessError):
                store.request("ada", "tick")
            store.upgrade = None
            self.assertEqual(store.request("grace", "get"), Old(0, "Grace Hopper"))
            self.assertEqual(store.request("ada", "tick"), Old(4, "Ada Lovelace"))


if __name__ == "__main__":
    unittest.main()
