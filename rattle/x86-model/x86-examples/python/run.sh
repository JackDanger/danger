#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
cd "$(dirname "$0")" || exit
. ../common.sh
prepare
usr=work/root/usr
environment="PYTHONPATH=$usr/lib/python3/dist-packages PYTHON_JIT=1
  HOME=work/out LC_ALL=C TZ=UTC0 OPENSSL_CONF=/dev/null"

# What installing the packages would do.
ln -sf blas/libblas.so.3 lapack/liblapack.so.3 $usr/lib/x86_64-linux-gnu
(NATIVE=1; run $usr/bin/python3.14 -S -m compileall -q -x /tests/ $usr/lib/python3*)

echo "Starting Python. The first line takes minutes."
status run $usr/bin/python3.14 -Su tour.py | expect
