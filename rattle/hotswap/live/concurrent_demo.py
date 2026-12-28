# SPDX-License-Identifier: Apache-2.0
"""Hold a real request across each switch. Different sessions keep making progress."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Event
import unittest

from live import New, Old, Store, build


class PausedStore(Store):
    def __init__(self, original):
        super().__init__(original)
        self.entered = Event()
        self.release = Event()

    def _apply(self, key, action, value, version):
        if action == "slow":
            self.entered.set()
            if not self.release.wait(30):
                raise TimeoutError("other session stalled")
            action = "tick"
        return super()._apply(key, action, value, version)


class ConcurrentSwap(unittest.TestCase):
    def test_switch_and_rollback(self):
        with TemporaryDirectory() as tmp, ThreadPoolExecutor(4) as pool:
            v1, v2 = [build(v, Path(tmp)) for v in ("v1", "v2")]
            store = PausedStore(v1)

            def cross(version, other_action, expected):
                store.entered.clear()
                store.release.clear()
                slow = pool.submit(store.request, "ada", "slow")
                try:
                    self.assertTrue(store.entered.wait(5))
                    store.upgrade = version
                    queued = pool.submit(store.request, "ada", "tick")
                    other = pool.submit(store.request, "grace", other_action, "Hopper")
                    self.assertEqual(other.result(timeout=15), expected)
                    self.assertFalse(queued.done())
                finally:
                    store.release.set()
                return slow.result(timeout=10), queued.result(timeout=10)

            self.assertEqual(cross(v2, "surname", New(0, "Grace", "Hopper", True)),
                             (Old(1, "Ada Lovelace"), New(3, "Ada", "Lovelace", True)))
            self.assertEqual(cross(None, "get", Old(0, "Grace Hopper")),
                             (New(5, "Ada", "Lovelace", True), Old(6, "Ada Lovelace")))
            values = list(pool.map(lambda _: store.request("ada", "tick").count, range(16)))
            self.assertEqual(sorted(values), list(range(7, 23)))


if __name__ == "__main__":
    unittest.main()
