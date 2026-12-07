# Day 5: a search over a bounded state space

A microwave starts at `0` and has a few buttons: append a digit, multiply, divide, replace
a digit, write in octal, and backspace. Part 1 asks for the sum of the distinct values
reachable in at most three presses. Part 2 caps the screen at four digits and asks for the
sum of every reachable value.

This note was reconstructed from the code, the commit history and the input: the session
in which the day was solved is not available.

## A breadth-first search by layers

The values form a graph: each value has an edge to each value one press away. "Reachable
in at most `k` presses" is a breadth-first search to depth `k`, and "reachable at all" is
the full search.

The solution keeps the search as a list of **layers**: layer `k` holds the values first
reached after exactly `k` presses. Each new layer drops the values already seen. That
gives three properties at once:

- each value is expanded only once;
- the layers are disjoint, so the answer is the sum of the sums of the layers, with no
  extra set to deduplicate;
- part 1 is the first four layers, and part 2 is every layer up to the first empty one.

Both parts use the same `nextLayer`, and differ only in when they stop.

## Why part 2 ends

With the cap, the screen shows at most `9999`, so there are at most 10000 values. Each
layer before the empty one adds at least one new value, so the search stops after at most
10000 layers.

Lean cannot see that argument, so `allLayers` is a `partial def`, with the argument in its
docstring. The alternative was a fuel parameter set to 10000, which would make the bound
explicit at the cost of a value that never runs out.

## Two rules worth checking

- **The cap and part 1.** The cap is a part 2 rule, but the code applies it in both parts.
  That is safe: from `0`, each press adds at most one digit, so three presses give at most
  three digits, and the cap never applies.
- **Leading zeros.** `[1->0]` on `12` gives `02`. The screen shows a number, so the code
  reads it as `2`. The statement does not cover this case, and the input has no button
  that replaces a digit with `0`, so the choice does not affect the answer.

## The input

| | |
| --- | --- |
| Buttons | 9, with all six kinds represented |
| Values within three presses | 91 |
| Values reachable at all | 8823 of the 10000 that fit on the screen |
| Depth of the full search | 12 presses |
| Layer sizes | 1, 3, 15, 72, 353, 1201, 2543, 2833, 1390, 345, 56, 10, 1 |

The state space is small, and the search is shallow: everything reachable is reached
within 12 presses. The layers grow fast and then die out once most values have been seen.
The unreachable values start at `2918`.

## What carries over

- **When the state space is bounded, search it all.** With at most 10000 states, there is
  no need to reason about which buttons matter.
- **Layers are a cheap way to deduplicate.** Keeping each value only in the layer where it
  first appears makes the sum straightforward.
- **Check that a rule from part 2 does not change part 1.** Here the digit count settles it.
- **Note the cases the statement leaves open,** and check whether the input reaches them.
