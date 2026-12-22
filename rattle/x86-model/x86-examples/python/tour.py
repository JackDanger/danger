# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
import ctypes
import decimal
import hashlib
import json
import re
import sqlite3
import sys
import threading
import zlib

print(
    "CPython",
    sys.version.split()[0],
    "with its JIT",
    "on" if sys._jit.is_enabled() else "off",
)


def lucas_lehmer(p):
    m, s = 2**p - 1, 4
    for _ in range(p - 2):
        s = (s * s - 2) % m
    if s == 0:
        primes.append(p)


primes = []
threads = [
    threading.Thread(target=lucas_lehmer, args=[p])
    for p in (127, 257, 521, 523, 607, 613)
]
for thread in threads:
    thread.start()
for thread in threads:
    thread.join()
print("2^p - 1 is prime for p in", sorted(primes))

steps = 0
for n in range(1, 200):
    while n != 1:
        n = 3 * n + 1 if n % 2 else n // 2
        steps += 1
print("Collatz steps below 200:", steps)

decimal.getcontext().prec = 60
print("e =", decimal.Decimal(1).exp())

text = json.__doc__.encode()
print("SHA-256 of json's docstring:", hashlib.sha256(text).hexdigest())
print("zlib:", len(text), "->", len(zlib.compress(text)), "bytes")

with sqlite3.connect("work/out/words.db") as db:
    db.execute("create table words (word)")
    db.executemany(
        "insert into words values (?)", zip(re.findall("[a-z]{3,}", text.decode()))
    )
top = db.execute(
    "select word, count(*) n from words group by word order by n desc, word limit 4"
)
print("SQLite counts the docstring's words:", json.dumps(dict(top)))

numbers = (ctypes.c_int * 6)(5, 1, 8, 3, 13, 2)
pointer = ctypes.POINTER(ctypes.c_int)
compare = ctypes.CFUNCTYPE(ctypes.c_int, pointer, pointer)(lambda a, b: a[0] - b[0])
ctypes.CDLL(None).qsort(numbers, len(numbers), 4, compare)
print("C's qsort calls Python:", list(numbers))

print("Importing NumPy")
import numpy as np

t = np.linspace(0, 2 * np.pi, 256, endpoint=False)
spectrum = abs(np.fft.rfft(np.sin(12 * t) + np.sin(40 * t)))
print("NumPy", np.__version__, "finds frequencies", np.flatnonzero(spectrum > 1))
print(
    "LAPACK finds eigenvalues",
    np.linalg.eigvalsh([[2, 1, 0], [1, 2, 1], [0, 1, 2]]).round(6),
)

a, b = np.meshgrid(np.arange(-62, 16) / 30, np.arange(-16, 17) / 14)
x, y, age = a, b, 0
for _ in range(29):
    inside = x * x + y * y < 4
    x, y = np.where(inside, x * x - y * y + a, x), np.where(inside, 2 * x * y + b, y)
    age += inside
for row in np.array(list(" .':ioxXNM"))[age // 3]:
    print("".join(row).rstrip())
