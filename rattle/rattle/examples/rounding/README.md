# Correctly rounded `f32` functions

Seventeen functions here are proved to return the `f32` nearest to the real value, for every argument: the exponentials, the logarithms, the hyperbolic functions and their inverses, the arcs, and the cube root. So are `sin`, `cos` and `tan`, for angles up to 6.5 in size. [`specs/Lib.antt`](specs/Lib.antt) has the claim. Core's `sin_almost_nearest`, `cos_almost_nearest` and `tan_almost_nearest` take any angle, with a slightly weaker claim.

Core's methods round a number that is within a part in 2^52 of the value. So they can miss only where the value is that near a tie, and they do at 31 arguments in this range. [`src/lib.rt`](src/lib.rt) mends those. The work is to prove that there are no others, and AnTT does it by searching as it checks the proof. No list of hard cases is trusted.

## The search

A float and a tie both have at most 25 digits. So one search, for the points of 25 digits that lie near a curve, serves a function and its inverse.

| In `proofs/` | What it does |
|---|---|
| `Ties` | Shows that a miss needs a tie near the value. |
| `Ends` | Rules out tiny and huge arguments. |
| `Balls`, `Expansions`, `Curves` | Enclose a piece of a curve in a polynomial. |
| `Search`, `Chords` | Cut the curve into pieces, and cover each with thin bands around its chords. |
| `Lines` | Finds the points in a band by Euclid's algorithm, without visiting the others. |
| `Settle` | Runs core's model at each point that is found, and checks which way it rounds. |
| `Parts`, `Runs`, `Cube` | Run the searches, which take two or three minutes of processor time. |
| `Misses`, `Functions` | List the 31 misses, and turn each curve's search into the claims of its functions. |

A change to one of core's `f64` models reruns the searches, and may change the misses. `runs`, in `Parts`, has to name each definition of those models. The searches are too long for AnTT's old kernel. Larger angles would need about one step for each float, since their sines don't lie along chords.
