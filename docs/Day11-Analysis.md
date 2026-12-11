# Day 11: running a program backwards, on intervals

The program has a single register, the accumulator. It has two instructions,
`acc = acc + X` and `acc = X - acc`, and each may carry a condition, `if acc < Y` or
`if acc > Y`. Part 1 runs the program from top to bottom, starting from 2026. Part 2 asks
how many starting values, of any sign, end at 2026.

Everything below was done in one session, and the numbers were measured then. Timings are
compiled code on an Apple M4. The measurements of the first idea were made with a program in
a scratch directory that required the repo. They are not in the repo.

## The input

174 lines, 94 of them with a condition. With the numbers masked, only the six forms from
the statement appear: both instructions, each with no condition, with `<`, or with `>`. Some
values of `X` are negative.

## Representation

Each line is a modifier plus an optional condition:

- `Modifier` is `add x` (`acc = acc + x`) or `subFrom x` (`acc = x - acc`).
- `Condition` is `lessThan y` or `greaterThan y`.
- `Instruction` holds a `modifier` and a `condition : Option Condition`. A line without a
  condition always runs.

Two alternatives were considered:

- **A separate unconditional instruction** would repeat the modifier in two constructors,
  and every function on instructions would handle it twice.
- **An `always` case in `Condition`** makes "does it run?" a total function. `Option` was
  chosen because it mirrors the syntax, where the `if …` suffix is optional. The cost is
  paid in one place, `Instruction.apply`, as `i.condition.all (·.holds acc)`.

The name `subFrom` was chosen over `sub` because the instruction computes `x - acc`, not
`acc - x`.

All values are `Int`. The input has negative `X`, and part 2 allows negative accumulators.

`Modifier.parse` and `Condition.parse` match the list of words directly, for example
`["acc", "=", x, "-", "acc"]`. `Instruction.parse` gives the first five words to the
modifier and the rest, if any, to the condition.

## Part 1: a fold

`Condition.holds`, `Modifier.apply` and `Instruction.apply` take the accumulator first.
That is the order `Array.foldl` passes them in, so `run1` is
`program.instructions.foldl Instruction.apply acc`, with no lambda to swap arguments.

## Part 2: running backwards

### From accumulated conditions to concrete values

The first idea was to run the program backwards from 2026 and branch on each condition.
The state would be the accumulator plus the conditions collected along the path, and the
plan was to merge those into a lower bound, an upper bound, or both.

The conditions turned out not to need collecting. Going backwards from a concrete value
`v`, an instruction `acc = f(acc) if C` has two candidate predecessors:

- `f⁻¹(v)`, if the instruction ran, kept only if `C(f⁻¹(v))` holds;
- `v` itself, if it was skipped, kept only if `C(v)` does not hold.

Both inverses are simple: `add x` undoes as `acc - x`, and `subFrom x` is its own inverse.

#### Why the values are enough

**Each condition can be checked when its branch is made.** A condition reads the
accumulator just before its own instruction: the predecessor. Going backwards, that
predecessor is the number just computed, so the condition is a test on a known value. Take
the statement's `acc = acc + 10 if acc < 100`, going back from 100:

- if it ran, the accumulator was 90, and `90 < 100` holds: keep 90;
- if it was skipped, the accumulator was 100, and `100 < 100` fails, which a skip needs:
  keep 100.

Going back from 50, the skipped branch would need `50 < 100` to fail. It holds, so
the instruction would have run, and that branch is dropped. Either way, the answer is known
when the branch is made. Nothing is left to check later.

**Once checked, a condition can be forgotten.** Instructions only read and write the
accumulator, so a run from a line onwards depends on nothing but the value at that line.
Suppose a value `p` is kept at line `k`. Then every starting value that reaches `p` at line
`k` follows the same path from there to 2026, and passes the same conditions. The
conditions below line `k` say nothing more about how `p` was reached. The value is a
complete summary of the path below it, like the state of a dynamic program. Lines further
up only need to know `p`.

**Collected conditions are needed when the state is symbolic.** The first idea would have
been right for a state that keeps the unknown start value `s` as a variable. The
accumulator at each line is then `s + c` or `c - s`, and each condition becomes a bound on
`s`. A `subFrom` reverses the bound: `c - s < y` means `s > c - y`. Bounds like these have
to be carried along and intersected. Going backwards from the concrete value 2026, nothing
is symbolic, so there is nothing to carry.

So the state is just the set of values possible at each line.

Forward execution is a function, so two paths never reach the same start value, and a list
would have been enough. A `HashSet` was used anyway, as the safe choice. The plan was to
write it, test it on the sample, and then try the real input.

### It works on the sample and explodes on the input

On the sample, the set found was exactly the 40 location IDs listed in the statement.

On the real input, the set's size was logged after each line, going up from line 174, and
the run was stopped at 60 s:

| Line reached | Values in the set | Time |
| --- | --- | --- |
| 169 | 2 | 0 ms |
| 115 | 131,072 | 30 ms |
| 100 | 1,564,356 | 0.3 s |
| 88 | 18,558,548 | 2.2 s |
| 77 | 124,982,115 | 23 s |
| 74 | 228,748,184 | 46 s |

At that point the process held about 10.9 GB, and 47 of the 73 lines still ahead had a
condition. From line 169 to line 115 the size doubled exactly at every conditional line,
so no branch was ever dropped. After that, some lines dropped a few percent of the values,
but most still doubled the set. At line 114 the set even shrank, from 131,072 to 123,465
values: there, more values had no predecessor than had two. The answer turned out to have
15 digits, so no method that stores each value one by one could finish.

### What the sets looked like

The values were not scattered. A second run counted, after each conditional line, the
maximal runs of consecutive integers in the set:

| Line reached | Values in the set | Runs of consecutive values |
| --- | --- | --- |
| 169 | 2 | 1 |
| 133 | 2,048 | 1 |
| 115 | 131,072 | 1 |
| 100 | 1,564,356 | 1 |
| 91 | 4,863,407 | 1 |

That run stopped once the set passed 3 million values, at line 91. Up to there, **every set
was a single run with no gaps**. Millions of values could be stored as two numbers.

The sample was different. Its 40 IDs form many runs (412, 415–416, 421–424, …), so it tests
gaps that the start of the real input never produces.

This is what justified intervals. It also showed why they must be merged. Going backwards
from the single value 2026, each step maps an interval of one value to intervals of one
value. Pieces longer than one value only appear when neighbouring pieces are joined.
Without merging, the list of intervals would hold exactly the values of the set, and would
grow the same way.

### Intervals

`Interval` is half-open, `lo ≤ acc < hi`, and never empty: `Interval.mk?` returns `none`
for an empty interval. Half-open intervals make the size `hi - lo` and make cuts simple.
`acc < y` keeps `[lo, y)`, and `acc > y` keeps `[y + 1, hi)`, so `Condition.keep` and
`Condition.drop` are built from two functions, `below c` and `from c`.

`subFrom x` reverses the interval: the values `x - acc` for `lo ≤ acc < hi` are
`(x - hi, x - lo]`, which is `[x - hi + 1, x - lo + 1)` in half-open form. That `+ 1` is
the easiest place for an off-by-one error.

`merge` sorts by `lo` and joins an interval with the previous one when `iv.lo ≤ last.hi`,
so intervals that only touch are joined too. `run2` merges after every line.

#### In the code

The backward step on intervals is the one described in "Why the values are enough": each
condition is checked when its branch is made. There, each branch of a single value was kept
or dropped by its own test. On intervals, the same tests become cuts.

**The same holds for intervals.** `Condition.keep` and `Condition.drop` cut each
interval at the condition's threshold, so that the condition holds for every value in the
piece, or fails for every value. Each piece has been checked as a whole, so it carries no
conditions either.

`Instruction.unapply` is the backward step for one interval `iv` of values after the line:

```lean
def Instruction.unapply (iv : Interval) (i : Instruction) : List Interval :=
  let before := i.modifier.unapply iv
  match i.condition with
  | none => [before]
  | some c => (c.keep before).toList ++ (c.drop iv).toList
```

- `before` is `f⁻¹` applied to the whole interval: `Modifier.unapply` shifts it for `add`,
  and reflects it for `subFrom`.
- `none`, a line without a condition: exactly one piece, `[before]`.
- `c.keep before` is the "ran" branch: the part of `before` where `C` holds.
- `c.drop iv` is the "skipped" branch: the part of `iv` itself where `C` fails.
- Each branch is an `Option Interval`, because `Interval.mk?` returns `none` when a cut
  leaves nothing. `Option.toList` turns it into a list of zero or one pieces. Concatenating
  the two gives 0, 1 or 2 pieces, with no `if` on each case.

`Condition.keep` and `Condition.drop` are the two tests of the point version, turned into
cuts. With half-open intervals, `acc < y` is "below `y`", and `acc > y` is "from `y + 1`":

| Condition | `keep`: `C` holds | `drop`: `C` fails |
| --- | --- | --- |
| `lessThan y` | `below y` | `from y` |
| `greaterThan y` | `from (y + 1)` | `below (y + 1)` |

Evaluated with the code, for `acc = acc + 10` with each kind of condition:

- `[95, 116)` with `acc < 100`: `before` is `[85, 106)`. `keep` gives `[85, 100)`, and
  `drop` gives `[100, 116)`. Two pieces.
- `[50, 51)`, the single value 50, with `acc < 100`: `keep` gives `[40, 41)`, and `drop`
  gives `none`. One piece.
- `[101, 111)` with `acc > 100`: `before` is `[91, 101)`, which has no value above 100, and
  `iv` has no value at or below 100. No pieces: none of those values can follow the line.

`run2` applies `Instruction.unapply` to every interval with `flatMap`, so the list grows
where intervals give two pieces and shrinks where they give none. Then `merge` joins pieces
that touch. In the first example, `[85, 100)` and `[100, 116)` become `[85, 116)`. On the
input, the set stayed one interval from line 174 up to line 63, as the next section shows.
So at every conditional line in that stretch, the two pieces touched or overlapped, or one
of them was empty. Otherwise the count would have grown.

### What the intervals did on the input

The full backward run, with the count of intervals:

| Line reached | Intervals | Values |
| --- | --- | --- |
| 101 | 1 | 782,178 |
| 71 | 1 | 422,551,417 |
| 63 | 1 | 1,607,239,854 |
| 62 | 2 | 3,214,479,708 |
| 51 | 7 | 8,256,295,131 |
| 41 | 53 | 60,908,056,998 |
| 31 | 728 | 841,883,316,684 |
| 21 | 5,116 | 5,923,159,658,037 |
| 11 | 34,918 | 40,425,026,481,114 |
| 1 | 116,298 | 15 digits |

The set stayed a single interval down to line 63. Below that it split, and the count of
intervals grew by a factor of 3 to 14 every ten lines. It ended at 116,298 intervals, which
is also the most at any line. The growth is still exponential, but much slower than the
values, and it starts from 1 at line 63 instead of 1 at line 174.

Compiled, `part2` took 265 ms, measured once, with `IO.lazyPure`.

## Checks

- **Guards on the statement's examples:** 11 → 8 → 85, and 90 → 100 → 100, one instruction
  at a time. 3545 for the sample program.
- **Parser guards:** the sample has 12 instructions, and 8 of them have a condition.
- **Part 2 on the sample:** each of the 40 listed IDs runs forward to 2026 with `run1`. The
  intervals of `run2`, expanded with `Interval.toList`, are exactly those 40 IDs. Since the
  sample's IDs form many runs, this tests the cuts, the reversal and the merging, and not
  just the count.
- **Part 2 on the input, in the scratch directory:** for each of the 116,298 final
  intervals, both ends run forward to 2026 with `run1`, and the values just outside it do
  not. This checks the off-by-ones independently of `run2`.
- Both answers were accepted, and they are in `Tests.lean`.

## Not tried

- **Running forwards on intervals:** start from all integers, split the interval at each
  condition, and transform each piece. The pieces that end at 2026 give the answer. It was
  not tried, and its piece count was not measured.
- **A plain list instead of a `HashSet`** for the point version. The argument above says it
  would have no duplicates, but this did not matter, because the point version could not
  finish anyway.

## What carries over

- **When a set of values blows up, look at its shape before replacing it.** Logging the
  size per step showed the problem. Counting the runs of consecutive values showed the
  solution: millions of values were one interval.
- **Inverting a program step by step works when each step is easy to invert.** Here each
  step is a shift or a reflection, and a condition only splits. Checking each branch on the
  values it produces avoids carrying symbolic constraints.
- **Interval methods depend on merging.** Starting from a single point, intervals without
  merging are the set of points under another name.
- **Half-open intervals keep sizes and cuts simple.** A reflection is where an off-by-one
  creeps in. Checking the ends of each interval, and the values just outside, with the
  forward program catches it independently of the backward code.
- **Measure an idea on the real input before writing more code.** The sample gave the right
  answer with a method that could never finish on the input.
