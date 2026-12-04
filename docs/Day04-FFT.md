# Day 4 and the FFT

This note explains how the fewest-instructions problem of day 4 reduces to computing
correlations, and how the Fast Fourier Transform computes them in `O(n log n)` instead of
`O(n²)`. The solution in `Aoc2026/Day04.lean` does not use any of this: it tries each `d` in
turn, which is fast enough for the real input. The last section explains why.

## The problem, restated

A barcode is a sequence of positions `0 … n−1`, each with a color or `?`. Repeating `d`
instructions produces the barcode exactly when positions with the same remainder modulo `d`
never hold two different colors. The answer is the smallest such `d`.

Two positions `i < j` have the same remainder modulo `d` exactly when `d` divides `j − i`.
So a value of `d` fails exactly when it divides the distance between two positions with
different colors. Define

```text
D = the distances k such that some pair of positions at distance k has two different colors
```

Then:

```text
d works  ⟺  no multiple of d is in D
```

The colors themselves no longer matter, only which distances are in `D`.

## Using `D` is cheap

If `D` is stored as an array of `Bool` indexed by distance, checking one `d` means looking at
`d, 2d, 3d, …` up to `n`, which is `n / d` lookups. Checking every `d` from `1` to `n` costs

```text
n/1 + n/2 + n/3 + … + n/n  ≈  n · ln n
```

For `n = 20 000` that is about 200 000 lookups.

## Computing `D` directly is expensive

To know whether `k` is in `D`, you look at every window `[i, i + k]` and check whether both
ends have a color and the colors differ. There are about `n² / 2` windows in total: about
200 million for `n = 20 000`. Counting pairs of positions with different colors is no better:
with the color counts of the real input there are about 18.7 million pairs, and each one then
needs its divisors.

Note that `D` is not closed under multiples. In `rgrg`, distance `1` is in `D` (`r`–`g`), but
distance `2` is not: its pairs are `r`–`r` and `g`–`g`.

The rest of this note computes, for every `k` at once, the number of pairs at distance `k`
with different colors, in `O(n log n)`.

## Step 1: counting pairs as a sum of products

Start with pairs of the same color, which are easier. For a color `c`, define a vector of
zeros and ones:

```text
A_c[i] = 1 if position i has color c, 0 otherwise
```

and for each distance `k`:

```text
S_c[k] = Σ_i  A_c[i] · A_c[i + k]
```

Each term is `1` only when both `i` and `i + k` have color `c`, so `S_c[k]` is the number of
pairs of color `c` at distance `k`. Computing `S_c[k]` for every `k` is called the
*autocorrelation* of `A_c`.

To get pairs with different colors, define one more vector:

```text
K[i] = 1 if position i has a color (is not ?), 0 otherwise
```

Then:

- `T[k] = Σ_i K[i] · K[i + k]` counts all pairs at distance `k` with a color at both ends.
- `Σ_c S_c[k]` counts those whose two colors are the same.
- `T[k] − Σ_c S_c[k]` counts those whose two colors differ.

So:

```text
k ∈ D  ⟺  T[k] − Σ_c S_c[k] > 0
```

The problem is now seven correlations: one per color and one for `K`. Computed term by term,
each one still costs `n²`. The next two steps remove that cost.

### Example: `rgrg`

Here `n = 4`, `A_r = [1, 0, 1, 0]`, `A_g = [0, 1, 0, 1]` and `K = [1, 1, 1, 1]`.

| `k` | `T[k]` | `S_r[k]` | `S_g[k]` | different colors | in `D` |
| --- | --- | --- | --- | --- | --- |
| 1 | 3 | 0 | 0 | 3 | yes |
| 2 | 2 | 1 | 1 | 0 | no |
| 3 | 1 | 0 | 0 | 1 | yes |

So `D = {1, 3}`. `d = 1` divides `1`, so it fails. `d = 2` has no multiple in `D`, so the
answer is `2`, as with the instructions `rg`.

## Step 2: a correlation is a product of polynomials

Turn a vector `A` of length `n` into a polynomial, with `A[i]` as the coefficient of `xⁱ`:

```text
P(x) = Σ_i  A[i] · xⁱ
```

and build a second polynomial from the same vector reversed, with `A[j]` as the coefficient
of `x^(n−1−j)`:

```text
Q(x) = Σ_j  A[j] · x^(n−1−j)
```

When multiplying `P · Q`, the terms `A[i]·xⁱ` and `A[j]·x^(n−1−j)` contribute `A[i]·A[j]` to
the coefficient of `x^(i + n−1−j)`. Write `j = i + k`, so `k` is the distance between the two
positions. The exponent becomes

```text
i + n − 1 − (i + k) = n − 1 − k
```

and `i` cancels out: every pair at distance `k` lands in the same coefficient. Therefore

```text
coefficient of x^(n−1−k) in P·Q  =  Σ_i A[i]·A[i+k]  =  S[k]
```

One polynomial product gives the correlation for every distance at once.

### Example: `rgrg`, color `r`

- `A_r = [1, 0, 1, 0]`, so `P = 1 + x²`.
- Reversed, `[0, 1, 0, 1]`, so `Q = x + x³`.
- `P · Q = x + x³ + x³ + x⁵ = x + 2x³ + x⁵`.

With `n − 1 = 3`:

| `k` | coefficient of | value | meaning |
| --- | --- | --- | --- |
| 0 | `x³` | 2 | each `r` paired with itself: there are 2 `r`s |
| 1 | `x²` | 0 | no `r`–`r` pair at distance 1 |
| 2 | `x¹` | 1 | the pair at positions 0 and 2 |
| 3 | `x⁰` | 0 | no `r`–`r` pair at distance 3 |

Exponents above `n − 1`, like `x⁵`, belong to negative distances: the same pairs seen the
other way round. They are ignored.

Multiplying two polynomials of degree `n` term by term still costs `n²`. What changed is that
the problem is now polynomial multiplication, for which a much faster algorithm exists.

## Step 3: multiplying polynomials with the FFT

### Polynomials as values

A polynomial of degree less than `N` is determined by its values at `N` distinct points, so
it has two representations:

- by coefficients: `[a₀, a₁, …, a_{N−1}]`
- by values: `[P(x₀), P(x₁), …, P(x_{N−1})]`

By values, multiplying is trivial: `(P·Q)(xⱼ) = P(xⱼ) · Q(xⱼ)`, which is `N` products, not
`N²`. The plan is:

```text
coefficients of P, Q  →  values  →  pointwise product  →  values of P·Q  →  coefficients of P·Q
```

The cost is in the conversions. Evaluating a polynomial of `N` terms at `N` points costs `N²`,
unless the points are chosen well.

### The points: the `N`-th roots of unity

Take `N` a power of two and evaluate at the complex numbers `ωʲ`, with `ω = e^(2πi/N)` and
`j = 0 … N−1`: `N` points evenly spaced on the unit circle.

Split `P` into its even and odd coefficients:

```text
P(x) = E(x²) + x · O(x²)
E = a₀ + a₂·x + a₄·x² + …
O = a₁ + a₃·x + a₅·x² + …
```

Squaring the `N` roots of order `N` gives only `N/2` distinct values, the roots of order
`N/2`, each twice. And `ω^(j + N/2) = −ωʲ`. So:

```text
P(ωʲ)         = E(ω²ʲ) + ωʲ · O(ω²ʲ)
P(ω^(j+N/2))  = E(ω²ʲ) − ωʲ · O(ω²ʲ)
```

Evaluating `P` at `N` points takes evaluating `E` and `O`, each half the size, at `N/2`
points, plus `N` operations to combine them:

```text
T(N) = 2·T(N/2) + O(N)   ⟹   T(N) = O(N log N)
```

That is the Fast Fourier Transform. The way back, from values to coefficients, is the same
algorithm with `ω⁻¹` instead of `ω`, dividing the result by `N`.

### Applied to day 4

- **Size.** `P·Q` has degree up to `2n − 2`, so `N` must be a power of two of at least
  `2n − 1`. For `n = 20 000`, `N = 65 536` (2¹⁶).
- **One correlation** takes two forward transforms and one inverse transform, each about
  `N · log₂ N ≈ 1 million` complex operations.
- **Precision.** The computation uses floating point, so coefficients come out as
  `2.0000000001` and must be rounded. At these sizes the error is far below `0.5`, so rounding
  is safe.
- **Then** `D` is read off the rounded coefficients, and each `d` is checked against its
  multiples in about `n · ln n` lookups in total.

## Is it worth it here?

The solution in the repo tries `d = 1, 2, …`. For each `d` it takes the precomputed positions
of each color modulo `d`, and stops at the first clash. Measured on the real input (a
concatenated barcode of 20 000 positions, 6 708 of them with a color), part 2 takes about
60 ms.

The FFT approach needs seven correlations, about 21 transforms of 65 536 points: some 20
million complex operations. The current loop does about 11 million integer operations, and
most values of `d` fail after a few positions. On this input the FFT is unlikely to be faster.

It wins on larger inputs, or when the answer `d` is large. The loop then has to try many
values of `d`, each costing up to `n`, for a worst case of `O(n²)`, against `O(n log n)` for
the FFT.

Writing it in Lean would also need some groundwork. The core library has neither complex
numbers nor an FFT, so it would take a `Complex` structure over two `Float`s, the transform
itself (recursive, or iterative over an array), and the rounding back to `Nat`.
