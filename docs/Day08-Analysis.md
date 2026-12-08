# Day 8: following one letter back instead of building the string

A seed of letters grows step by step: step `N` takes the `N` letters that start at letter
`N`, and appends them to the end in reverse order. Part 1 asks for a short password at a
position in the low thousands. Part 2 asks for the same password `10^14` letters further
on.

## Part 1: build the string

Part 1 needs only a couple of thousand letters, so the solution builds them. The string is
an `Array Char` rather than a `String`: Lean's `String` is indexed by byte positions, while
an array takes plain `Nat` indices, and `extract` returns exactly the letters a step copies.

Two details were settled before writing it:

- **Positions count from 1** in the statement: "60th letter, 8 letters long" means letters
  60 to 67. So the string only has to reach `start + length − 1`.
- **Every step must have letters to copy.** Step `N` reads letters `N` to `2N − 1`, and
  after `N − 1` steps a seed of `L` letters has `L + (N − 1)N/2`. With `L ≥ 2` that is
  always enough: the tight steps are `N = 2` and `N = 3`, which need exactly `L = 2`. With a
  single letter, step 2 would read past the end. The parser rejects such seeds.

The statement shows the string after each of its eleven steps, and the guards check the
generation against it, not only the final password.

## Part 2: the string is too long

To reach letter `10^14`, the string would need about `10^14` letters, some 100 TB. The
number of steps is not the problem, about `1.4 · 10^7`, the memory is. Part 2 needs a way
to find a letter without building the string.

### Two observations that did not lead anywhere

- **The seed has no repeated letters,** in the example and in the input. The idea was to
  track each letter separately. It turned out not to be needed: once a position is traced
  back to a position in the seed, the letter is read from the seed, whether or not letters
  repeat.
- **The seed was half the length of the password** in the input. It looked significant
  until it was checked against the example, where it does not hold: a seed of 5 letters and
  a password of 8. A coincidence that the example does not share is unlikely to be part of
  the method.

### Forwards or backwards

Following each seed letter forwards, to every place it is copied, showed no pattern, and it
would have to cover `10^14` positions. Going **backwards** from each wanted position only
follows the 16 letters of the password. Every letter past the seed was written by exactly
one step, so it has exactly one origin.

### One step back

Write `s` for the length of the seed. After `n` steps the string has

```text
lengthAfter n = s + n(n + 1)/2
```

letters, since step `k` adds `k`. So step `N` writes the positions after
`lengthAfter (N − 1)`, up to `lengthAfter N`:

```text
s + (N − 1)N/2  <  p  ≤  s + N(N + 1)/2
```

A first attempt used `p − s = N(N + 1)/2`, which only holds for the last letter of each
block: with `s = 5`, letter 9 satisfies no such equation, and yet step 3 wrote it. A second
attempt used `(N − 1)(N − 2)/2` for the length before the block, which puts step 3 at
letters 7 to 9 instead of 9 to 11. Checking each formula against a small table of the
example caught both.

Once `N` is known, the rest is arithmetic:

1. **The offset in the block:** `j = p − lengthAfter (N − 1)`, from `1` to `N`.
2. **The position it was copied from:** the block holds letters `N` to `2N − 1` in reverse,
   so offset `j` holds letter `2N − j`. Offset 1 is the last letter copied, `2N − 1`, and
   offset `N` the first, `N`.

Repeat until the position is inside the seed, and read the letter there.

### Finding `N`: first a binary search, then a formula

`lengthAfter` grows strictly with `n`, so `p ≤ lengthAfter n` is monotone in `n`: once it
holds, it holds for every larger `n`. `N` is the smallest `n` where it holds. Unlike day 4,
where a binary search was ruled out by a counterexample, the condition here really is
monotone.

The first version used a binary search over `[1, p]`, about 47 rounds for `p` near `10^14`.
It was preferred to a square root because it seemed harder to get wrong, and 47 rounds
seemed to cost nothing.

A measurement showed otherwise. With `m = p − s`, the closed formula is:

- `n(n + 1)/2 ≤ m` is the same as `(2n + 1)² ≤ 8m + 1`. So the largest `n` that satisfies
  it is `n₀ = (⌊√(8m + 1)⌋ − 1)/2`, where `Nat.sqrt` is the floor square root.
- `N` is `n₀` if `n₀(n₀ + 1)/2 = m`, and `n₀ + 1` otherwise. There is no loop to adjust it.

Both versions were timed in a compiled benchmark outside the repo, on the real input, with
each piece wrapped in `IO.lazyPure`. The figures were stable over three runs:

| Measurement | Binary search | Formula | Ratio |
| --- | --- | --- | --- |
| Finding `N`, per call (200,000 calls near `10^14`) | ≈ 20 µs | ≈ 0.32 µs | ≈ 60× |
| Tracing the 16 letters back (1,000 runs) | ≈ 333 µs | ≈ 31 µs | ≈ 10.6× |
| One call of `part2` | ≈ 346 µs | ≈ 35 µs | ≈ 10× |

The two versions returned the same `N` on 200,000 positions near `10^14` and on the first
5,000 positions after the seed, and the same password.

**The search is slower than 47 rounds suggest.** 20 µs is a lot for 47 rounds of
arithmetic. The likely cause, which was not measured on its own, is the size of the
numbers. The search starts with `hi = p ≈ 10^14`, so in the early rounds `mid · (mid + 1)`
is about `10^28`. That does not fit in a machine word, so Lean computes it with big-number
arithmetic, which allocates memory. The formula only handles numbers up to about `8p`,
which fit.

**It made no difference to the answer.** The gain is about 0.3 ms, and the whole program
runs in a few milliseconds. The formula was adopted because it is shorter and does not
depend on a search bound. Two guards check its bounds at every position of the example up
to 5000, and at 5000 positions around `10^14`.

### How many steps back

The new position is at most `2N − 1`, and `N ≈ √(2p)`, so each step takes roughly the
square root of the position. The statement's example, from its part 2 start:

```text
100000000000060 → 26534397 → 12148 → 259 → 45 → 14 → 5
```

Six steps from `10^14` to the seed. On the real input, every letter of the password needs
five or six. The whole of part 2 is a few thousand operations.

## Termination, proved

The steps back are a total function, not a `partial def`, so Lean has to see that they
end. The first version also had a binary search, whose `termination_by hi − lo` Lean
proved on its own. The formula has no recursion.

The steps back recurse on the position, so Lean needs `2N − j < p`. Two theorems give it:

- `two_mul_le n : 2n ≤ (n − 1)n/2 + 3`: a block is never much longer than everything
  written before it. Small `n` are checked with `decide`. From `n = 5`, `(n − 1)n` is
  expanded to `k·k + 9k + 20`, so that `omega`, which only handles linear arithmetic, can
  treat `k·k` as an unknown.
- `back_lt`: if `p` is in the block of step `n` and the seed has at least two letters,
  the position copied from is smaller than `p`.

The seed condition is not only a technicality of the proof. With a seed of one letter,
step 3 would copy letter 5 from letter 5 itself, and the steps back would never end. It is
the same condition the parser already checked so that every step has letters to copy: the
proof found that the two requirements are one.

`back_lt` needs the bounds that `stepOf` returns. Proving them would take lemmas about
`Nat.sqrt`, so the solution checks the bounds when it runs instead:
`if h : … then … else none`, and `h` is what feeds the proof. Termination is proved for any
way of finding the step. A wrong one would give `none` instead of a loop. That also made
the switch from the search to the formula safe: no proof had to change. `#print axioms origin`
shows only `propext` and `Quot.sound`.

## Checks

- The generation of part 1 against the string of every step in the statement.
- `stepOf` against a table of the example: step 1 writes letter 6, step 2 letters
  7 and 8, step 3 letters 9 to 11, step 10 letters 51 to 60. Its bounds, at every
  position of the example up to 5000 and at 5000 positions around `10^14`.
- `letterAt`, the backwards method, against the string that part 1 builds, at each of the
  first 2000 positions of the example. That ties both parts together.
- The statement's part 2 example, `edebcaac`.

## What carries over

- **When the object is too big to build, follow only what you need.** The answer is 16
  letters of a string of `10^14`. Tracing each one back costs a handful of steps.
- **Every derived element has a unique origin.** That is what makes going backwards
  possible: each letter past the seed was written by one step, from one position.
- **Check each formula against a small table of the example.** Both mistakes in the block
  bounds showed up on the first row that did not fit.
- **Check a coincidence against the example before building on it.** The seed being half
  the password held only for the input.
- **Check monotonicity before a binary search.** Here it holds, and the proof is one line:
  the length grows with the number of steps.
- **Let a termination proof tell you what the input must satisfy.** The proof needed a seed
  of two letters, which was exactly the condition for the algorithm to make sense.
- **"It costs nothing" is a claim to measure.** The 47 rounds of the binary search took
  about 20 µs, probably because of big-number arithmetic near `10^14`. Here it did not
  matter. In a loop of millions of calls, it would.
- **Check at run time what you do not prove, and let the proof depend only on the check.**
  Replacing the binary search with the formula did not touch a single proof.
