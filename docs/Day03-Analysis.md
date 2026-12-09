# Day 3: counting each square once

The input is a map of trees. Part 1 counts the squares, aligned with the grid, that have a
tree at each corner. Part 2 also counts the rotated ones.

## Counting without duplicates

A square has four corners, so a naive search finds each square four times. The solution
counts each square from one corner only: its **first corner in reading order**, top to
bottom and then left to right. Since every square has exactly one such corner, nothing
needs to be deduplicated or divided by four afterwards.

The first idea for the data structures was to index the trees both ways:

- `xsInRow[y]`: the `x` of the trees in row `y`, in increasing order;
- `ysInColumn[x]`: the `y` of the trees in column `x`.

From a tree at `(x, y)`, the possible sides `d` of an aligned square are the distances to
the trees on its right, in the same row, that also appear as distances to the trees below
it, in the same column. A side counts if the opposite corner `(x + d, y + d)` is a tree.

## Part 2: rotated squares as a shift

A square rotated by an integer amount has its corners at

```text
(x, y)   (x + d, y + s)   (x − s, y + d)   (x + d − s, y + d + s)
```

for a side `d > 0` and a shift `s`. With `s = 0` this is the aligned square of part 1. So
part 2 reuses the same search, with the row moved down by `s` and the column moved left by
`s`.

The interesting part is the range of `s`, and it is where the first guess was wrong.

- **Why `s ≥ 0`.** The corner `(x, y)` must stay first in reading order. With `s < 0` the
  right corner would be in an earlier row. With `s ≥ 0` and `d > 0`, the other three
  corners come later.
- **The upper bound.** `s ≤ x`, or the downward corner falls off the left edge, and
  `s ≤ height − 2 − y`, or the opposite corner falls off the bottom with `d ≥ 1`.

So `s` goes from `0` to `min x (height − 2 − y)`. An earlier proposal was `min x y`,
assuming that `x` and `y` play symmetric roles. They do not: the shift moves one corner
left and another one down, never up, so `y` only limits it from the bottom edge. Checking
`min x y` on the statement's examples gave wrong counts for most of them, which settled
the question before running on the input.

## The input

| | |
| --- | --- |
| Map | 141 × 141 |
| Trees | 1632, a density of about 8% |
| Squares, part 1 | 390 |
| Squares, part 2 | 2408 |

Rows and columns hold about 12 trees each, which decided two implementation details.

## Performance

- **No intermediate arrays.** The first version built the distances with `filterMap` and
  intersected them with `filter`. Each step allocates a new array: Lean does not fuse them.
  A single `countP` over the row allocates nothing, and made part 2 about 25% faster.
- **A linear search beats a binary one.** Checking whether a tree is at a position uses
  `contains` on the column. With about 12 sorted elements, `binSearchContains` was slower.
- **A grid of flags was faster, and not adopted.** A flat array of `width * height` cells
  makes the tree check constant time. It took part 2 from 7.2 ms to 4.8 ms, and building it
  cost about 30 µs. It was left out because it adds a second representation of the trees,
  and indices computed by hand, where an out-of-bounds read gives a default value silently.

The times are for part 2, compiled, on the real input, averaged over 50 runs, in a separate
benchmark that copied the search:

| Version | Time per run |
| --- | --- |
| `filterMap` and `filter`, the first version | ~9.9 ms |
| `countP`, linear `contains` | ~7.3 ms |
| `countP`, `binSearchContains` | ~8.4 ms |
| `countP`, a grid of flags | ~4.8 ms |

The whole program takes about 60 ms, nearly all of it start-up, so none of these changes is
visible from outside. The first attempt to time the grid's construction printed 0 µs,
most likely because the compiler computed it only once for the whole loop; that was not
confirmed. Building from a slightly different forest on each iteration gave a believable
figure.

## What carries over

- **Pick a canonical representative.** Counting each square from its first corner avoids
  counting it four times, and the condition `s ≥ 0` falls out of that choice.
- **Distrust symmetry until you check it.** `x` and `y` looked symmetric, and were not.
  The statement's examples caught it at once.
- **Measure before choosing a fancier structure.** For a dozen elements, a linear scan won.
- **A faster structure is not always worth it.** The grid of flags saved a third of a few
  milliseconds, and cost a second representation that could disagree with the first.
