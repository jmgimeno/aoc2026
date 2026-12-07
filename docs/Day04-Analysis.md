# Day 4: shortest periods with unknown positions

Each line is a barcode of colors, with `?` where the color cannot be read. The printer
repeats a list of instructions until the barcode is long enough. Part 1 asks for the
fewest instructions that reprint each barcode, summed. Part 2 joins all the lines into one
long barcode.

`docs/Day04-FFT.md` explores a different algorithm for part 2. This note covers how the
solution was found and made fast.

## From instructions to residues

Repeating `d` instructions produces a barcode whose position `i` has the color of
instruction `i mod d`. So `d` instructions are enough exactly when:

> positions with the same remainder modulo `d` never hold two different colors.

The answer is the smallest such `d`. Three details of that condition are worth spelling
out:

- **A color may have several remainders.** A first version required each color to sit on a
  single remainder. That fails as soon as the instructions repeat a color, as `ovyvo` does.
  What matters is the other direction: each remainder may hold at most one color.
- **A remainder with no color is free.** It only has `?`, so any instruction fits. In the
  example, `o??v???y` needs 5 instructions, and two of the remainders are never constrained.
- **`???` needs no special case.** With no colors, no two colors can clash, so `d = 1`
  works. Written as "for every pair of colors…", the condition is vacuously true.

`d = length` always works, since each position then has its own remainder, so the search
from `d = 1` upwards always ends.

## Why not a binary search for `d`

A binary search would need the condition to be monotone: once some `d` works, every larger
one too. It is not. In `rgbrgbrgbr`, `d = 3` works and `d = 4` does not. What does hold is
weaker: if `d` works, so does every multiple of `d`, since its classes split the classes of
`d`. That is not enough to discard half of the range.

## The input

| | |
| --- | --- |
| Barcodes | 4017, of 2 to 8 positions, evenly spread |
| Answers: 1, 2, 3, 4 | 2202, 639, 577, 312 |
| Answers: 5, 6, 7, 8 | 148, 76, 47, 16 |
| Answer equal to the full length | 203 |
| Part 2: one barcode of | 20000 positions, 6708 with a color |

More than half of the barcodes need a single instruction: they are mostly `?` with one
color.

## Performance: from 7 s to 12 ms

Part 2 was first solved by brute force: part 1 applied to the joined barcode. It was
correct and took about 7 s. Two changes, each measured with a compiled benchmark, took it
to 12 ms without changing the algorithm.

| Version | Part 2 |
| --- | --- |
| Positions of each color recomputed for every `d` | 7.2 s |
| Positions computed once, before the loop | 60–77 ms |
| An array of the color seen at each remainder, rejecting `d` at the first clash | 12 ms |

- **Hoisting.** The positions of each color do not depend on `d`, but the first version
  computed them inside the check of each `d`, 1668 times. Lean does not cache calls to pure
  functions and does not move them out of loops.
- **Early rejection.** The second version computed every remainder and then intersected
  the sets of each color. The final one walks the known positions once with an array
  `seen[r]` of the color found at each remainder, and stops at the first conflict. Most
  values of `d` fail after a few positions.

Two other ideas were discarded with an estimate before writing any code:

- **Pairs of positions.** `d` fails exactly when it divides the distance between two
  positions with different colors. But part 2 has about 18.7 million such pairs, more work
  than the whole current loop.
- **The FFT.** It computes, for every distance at once, whether some pair of different
  colors is that far apart, in `O(n log n)`. On this input it would need about 20 million
  complex operations, so it is unlikely to beat 12 ms. See `docs/Day04-FFT.md`.

## What carries over

- **Restate the condition in the right direction.** "Each remainder has at most one color"
  is simpler and more correct than "each color has one remainder".
- **Check monotonicity before a binary search.** One counterexample is enough to rule it
  out.
- **Measure, then look for work inside loops that does not depend on the loop.** The 7 s
  were not the algorithm's fault.
- **Estimate before implementing.** Counting pairs, or operations of the FFT, discarded two
  ideas in a minute each.
