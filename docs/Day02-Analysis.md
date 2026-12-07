# Day 2: distances on a cycle, and a greedy rearrangement

The waypoints repeat in the cycle `roygbv`, and the robot's program says which color to go
to next. Part 1 asks for the total distance. Part 2 rearranges the program so that each
move is as long as possible, and asks for the new total.

This note was reconstructed from the code, the commit history and the input: the session
in which the day was solved is not available.

## Part 1: a distance with no search

The distance from color `a` to the next waypoint of color `b` only depends on their
positions in the cycle, `0` to `5`:

```text
distance a b = (b − a + 5) mod 6 + 1
```

It is between 1 and 6, and the same color is a full cycle away. `Color` lists its
constructors in the order of the cycle, so the code uses `ctorIdx` as the position. Adding
`5` before subtracting keeps the `Nat` subtraction from truncating.

Part 1 is then a fold over the program, carrying the total and the current color.

## Part 2: the greedy rule is the statement

The statement does not ask for the best rearrangement. It prescribes one: at every move,
take the remaining instruction that goes furthest. So the solution does not need an
argument that greedy is optimal. It needs to follow the rule exactly.

Two observations make that simple:

- **Only the counts matter.** Rearranging means the order is free, so the program reduces
  to how many instructions of each color remain.
- **There are never ties.** From a given color, the six colors are at distances 1 to 6, all
  different. "The furthest remaining color" always names exactly one color.

So `rearrange` keeps six counters and, `n` times, picks the furthest color with a positive
count. That is `O(6 · n)`. Part 2 then reuses part 1 on the rearranged program, which keeps
the distance rule in one place.

## The input

| | |
| --- | --- |
| Program length | 1003 |
| `g`, `b`, `v`, `r`, `o` | 267, 244, 201, 179, 112 |
| `y` | **0** |
| Average move in part 1 | about 3.5, as for random colors |

The program has no yellow at all. The solution does not depend on it, since a color with a
zero count is never picked, but it is the kind of feature worth noticing in an input.

## What carries over

- **Reduce to what matters.** Once the order is free, a program is just six counts.
- **Look for ties before choosing a rule.** A greedy choice is only well defined if the best
  option is unique. Here the distances make it so.
- **Reuse a part.** Part 2 builds a new program and lets part 1 measure it.
