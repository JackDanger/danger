# GCC builds a ray tracer

    ./run.sh

GCC 15's compiler (`cc1 -O2`), the assembler and the linker each run on the model to build `rays.c`. The result then runs on the model too and draws a picture, with a thread for each row and AVX2 and FMA code from the vectorizer. It also prints a sum in hexadecimal, which changes if FMA or square roots round wrongly. The last line is the hash of the executable, which is the same as in a native build (`NATIVE=1 ./run.sh`).

| Program | Steps |
|---|---|
| `cc1` | 203 million |
| `as` | 4 million |
| `ld` | 24 million |
| `rays` | 2 million |

It takes about 14 minutes.

Not on the model: `sha256sum`. `run.sh` starts the three tools in place of the `gcc` driver.
