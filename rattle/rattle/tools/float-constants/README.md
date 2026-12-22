# Float constants

This prints the tables and fitted coefficients of [core's elementary functions](../../library/core/src/num/elementary), under the name of each one's file. To retune a function, change its line here and copy what is printed.

```sh
bazel run //tools/float-constants:float_constants
```

It computes with 384 bits after the point, from series. A polynomial is a least squares fit at Chebyshev's nodes, weighted by Lawson's rule until its largest error is nearly the least possible. Its coefficients are then rounded one at a time, and the rest are fitted again.

Nothing trusts it, since core's proofs check every constant against the real function. So it is only proved safe. Its test checks that each row and number that it prints is in that file, but not their order or a lone number's sign.
