# Day 1: the hidden property behind "the three most common"

The input is a list of IDs. Part 1 asks for the product of the three most common IDs, and
part 2 for the product of the three least common ones.

## The solution

Both parts count how often each ID appears, with a `HashMap`, and then keep the three
extreme counts. Instead of sorting all the counts, `bottomK` keeps the `k` smallest
elements in a `MaxHeap` that pops its largest whenever it holds more than `k`. `topK` is
`bottomK` under `Rev`, which reverses the order. The heap and its proofs live in
`Aoc2026/Util/MaxHeap*.lean`.

With 500 distinct IDs and `k = 3`, sorting would be just as fast. The bounded heap was a
deliberate exercise: it is the standard way to take the top `k` of a stream, and it gave a
data structure worth proving correct.

## The question the statement does not ask

"The three most common IDs" only names three IDs if there is no tie at the boundary. If the
third and fourth most common IDs appeared the same number of times, there would be two
valid answers, with different products.

The statement does not say this cannot happen. AoC inputs are generated so that the puzzle
is well defined, so the property is *hidden*: true for every input, but never stated.

On the real input:

| | Counts | Boundary |
| --- | --- | --- |
| IDs | 2017, with 500 distinct values | |
| Most common | 7, 6, 6, then 5 | the third has 6, the fourth 5 |
| Least common | 1, 1, 2, then 3 | the third has 2, the fourth 3 |

There is a gap on both sides, so both answers are well defined. Ties inside the three do
not matter: the second and third most common IDs both appear 6 times, but both are in the
answer either way.

## Proving it

`Aoc2026/Day01Verified.lean` turns this into a theorem. The property is stated as `Gap`: a
count `c` that separates exactly three IDs from the rest. The theorems say that when `Gap`
holds, `part1` and `part2` return the product of *any* set of three IDs that the statement
would accept. `hasGap` checks the property on an input, with a proof that the check is
sound, and it returns `true` on the real input.

This is the pattern the repo now uses for every hidden property: state it as a `Prop`,
prove the solution correct under it, and check it on the input with a `Bool` function
proved sound.

## What carries over

- **Read the statement for what it assumes.** "The three most common" assumed no tie. A
  hidden property is often hiding in a definite article.
- **Check hidden properties on the input.** A few lines of code tell you whether the answer
  is well defined before you trust it.
- **Choose structures for what they teach.** On this input a sort would do. The heap made
  room for a proof.
