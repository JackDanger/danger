# CPython and NumPy

    ./run.sh

CPython 3.14 runs `tour.py` on the model: threads, big integers, a loop that its JIT compiles to machine code, OpenSSL, zlib, a SQLite database on disk, a callback from C, and then NumPy with its vector code and LAPACK. The output stays the same natively without OpenSSL or NumPy's AVX code.

It takes 340 million steps, about 17 minutes. The first line appears after a fifth of that, and importing NumPy takes half of all the steps.

Not on the model: compiling the libraries to bytecode, which installing the packages would do.
