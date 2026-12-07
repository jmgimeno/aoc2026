# Day 6: reconstructing a grid from its graph

The input lists which lights are connected to which, and the lights form a square grid.
Part 1 asks for the light in the middle. Part 2 places the grid on the plane, rotated and
flipped so that three given lights land on given coordinates, and asks where light 2026
goes.

This note was reconstructed from the code, the commit history and the input: the session
in which the day was solved is not available.

## The input describes a graph, not a grid

Each line lists some of the connections of one light. A connection may be given on either
of its two lines, so the solution first builds the full symmetric graph, keeping each
connection once.

What the graph says about the grid:

| | |
| --- | --- |
| Lights | 1681, so the side is 41 |
| Connections | 3280, exactly `2 · 41 · 40` for a 41 × 41 grid |
| Connections given twice | 0 |
| Lights with 2, 3, 4 neighbours | 4 corners, 156 on the edges, 1521 inside |

The side is odd, so there is a middle light. The degrees are exactly those of a square
grid, and the input never gives a connection twice, although the solution would accept it.

## Part 1: peeling the corners

The corners of a grid are the only lights with two neighbours. Removing them leaves a
shape whose new corners are again the lights with at most two neighbours. Repeating this,
each round removes the lights at the same distance from the nearest corner, and the middle
light is the last one left.

Two details matter:

- **Remove a whole round at once.** If the corners were removed one by one, updating
  neighbour counts as they go, a light could become a corner too early.
- **Bound the loop by the number of lights.** Each round removes at least one light, so a
  `for` over the number of lights is long enough, and Lean needs no termination proof.

## Part 2: coordinates, then orientation

### Coordinates relative to a corner

The solution first gives every light coordinates with a corner at `(0, 0)`, by peeling the
grid **ring by ring**. In what remains of the grid, the ring is the lights with fewer than
four neighbours, and inside the ring every light has exactly two ring neighbours, so the
ring is a cycle. Walking around it from a corner gives each light its position.

The outer ring starts at the corner with the smallest ID. Each inner ring starts next to a
known light of the ring outside it, and in the same direction, so all rings share one
orientation.

The walk does not check anything as it goes. `isGridPlacement` checks the result once at
the end: every light placed inside the square, no two on the same point, and every
connection of length one. A single check at the end replaced several checks spread through
the walk, and catches anything that went wrong on the way.

### The eight orientations

The ring walk fixes the shape of the grid, but not how it sits on the plane: the corner it
starts from and the direction it walks were arbitrary. Any placement of a square grid on
the plane is the one from the walk, transformed by one of the **symmetries of a square**,
and then moved by a displacement.

A square has eight symmetries. The four rotations by a quarter turn, `r(x, y) = (−y, x)`
applied zero to three times, and each of them followed by a flip, `f(x, y) = (−x, y)`:

| Orientation | Image of `(x, y)` | Image of `(1, 2)` |
| --- | --- | --- |
| identity | `(x, y)` | `(1, 2)` |
| `r` | `(−y, x)` | `(−2, 1)` |
| `r²` | `(−x, −y)` | `(−1, −2)` |
| `r³` | `(y, −x)` | `(2, −1)` |
| `f` | `(−x, y)` | `(−1, 2)` |
| `f ∘ r` | `(y, x)` | `(2, 1)` |
| `f ∘ r²` | `(x, −y)` | `(1, −2)` |
| `f ∘ r³` | `(−y, −x)` | `(−2, −1)` |

The flips include the reflections in both axes and in both diagonals. The eight images of
`(1, 2)` are all different, which a `#guard` in the code checks: no two orientations are
the same map.

### Finding the right one

A placement is an orientation `o` plus a displacement `t`: light `q`, at `c(q)` after the
walk, goes to `o(c(q)) + t`. The anchors give three equations of that form, and the
solution solves them by trying each orientation:

1. **The first anchor fixes the displacement.** If light `a` must go to `A`, then
   `t = A − o(c(a))`. Every orientation has exactly one such `t`.
2. **The other anchors check it.** With that `t`, each remaining anchor must land on its
   given point.
3. **Exactly one orientation may pass.** With none, the anchors do not describe this grid.
   With two or more, the answer would depend on which one is taken. Either way the
   solution reports that there is no placement, instead of choosing.

Once the placement is known, any light goes to `o(c(q)) + t`.

### Worked example

In the statement's example, the walk must start at a corner, and the corners are the four
lights with two neighbours: 2, 3, 4 and 7. Light 1 has the smallest ID of all, but it is in
the middle of an edge, so it cannot be the start. The walk starts at the corner with the
smallest ID, light 3. Its two neighbours are 1 and 8, and it goes first towards the
smaller one, light 1. That gives these coordinates:

```text
            x = 0   x = 1   x = 2
  y = 0       3       1       4
  y = 1       8       6       9
  y = 2       7       5       2
```

The anchors are light 1 at `(11, 20)`, light 2 at `(10, 22)` and light 3 at `(12, 20)`. For
each orientation, light 1, at `(1, 0)`, fixes the displacement, and lights 2 and 3 check it:

| Orientation | Displacement | Light 2 | Light 3 | Light 7 would go to |
| --- | --- | --- | --- | --- |
| identity | `(10, 20)` | no | no | `(10, 22)` |
| `r` | `(11, 19)` | no | no | `(9, 19)` |
| `r²` | `(12, 20)` | no | **yes** | `(12, 18)` |
| `r³` | `(11, 21)` | no | no | `(13, 21)` |
| `f` | `(12, 20)` | **yes** | **yes** | `(12, 22)` |
| `f ∘ r` | `(11, 19)` | no | no | `(13, 19)` |
| `f ∘ r²` | `(10, 20)` | no | no | `(10, 18)` |
| `f ∘ r³` | `(11, 21)` | no | no | `(9, 21)` |

Only the flip `f` places all three anchors, and it puts light 7 at `(12, 22)`, the answer
the statement gives.

### How many anchors are needed

The table also shows why one extra anchor is not always enough. Lights 1 and 3 are next to
each other in a row, one step `(1, 0)` apart, and both `r²` and `f` map that step to
`(−1, 0)`. So with only those two anchors, two orientations would fit, and the answer
would be ambiguous. Light 2 is what separates them.

In general, once the first anchor fixes the displacement, a second one tells all eight
orientations apart unless the step between them, in grid coordinates, lies along a row, a
column or a diagonal. Those are the only steps that a symmetry other than the identity
leaves unchanged, so they are the only ones two orientations can agree on. That is the case
the third anchor guards against, and why the solution requires exactly one orientation to
fit instead of taking the first.

## What carries over

- **Build the full structure before solving.** The manual gives each connection once,
  from either end. Making the graph symmetric first removed that detail from everything
  after.
- **Check the input's shape against the claim.** The counts of lights, connections and
  degrees confirm that the graph really is a square grid.
- **Peel from the boundary.** Both parts use the same idea: the outside of a grid is easy
  to recognise from degrees alone.
- **Validate once, at the end.** One check of the final placement is simpler than many
  checks during its construction, and harder to get wrong.
- **Demand a unique answer.** Trying every orientation and requiring exactly one to fit
  turns a hidden assumption into a check.
