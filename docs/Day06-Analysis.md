# Day 6: reconstructing a grid from its graph

The input lists which lights are connected to which, and the lights form a square grid.
Part 1 asks for the light in the middle. Part 2 places the grid on the plane, rotated and
flipped so that three given lights land on given coordinates, and asks where light 2026
goes.

This note is based on the session in which the day was solved, the code and the input.

## The input describes a graph, not a grid

Each line lists some of the connections of one light. A connection may be given on either
of its two lines, so the solution first builds the full symmetric graph, keeping each
connection once.

The first idea was to parse straight into a map from each light to its list. The
statement's example shows why that is not the graph yet: lights 2 and 4 have no line of
their own, light 7's line lists only one of its two neighbours, and a map keyed by the
first ID would silently drop a light that started two lines. So parsing has two steps, as
on day 3: `ParsedGraph` keeps the lines exactly as read, and `Graph.ofParsed` builds the
symmetric graph and removes duplicates. The duplicates are handled in the code rather than
checked in the input, so the code does not depend on what this input happens to do.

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

### How the idea was found

The first idea was that the middle light is the one connected to all the others. The
example rules it out: light 6 has 4 neighbours, not 8, and in a grid no light has more
than 4. The number of neighbours does single out the corners, though, and that led to
peeling them.

The peeling was refined twice, each time by drawing a 5 × 5 grid and checking it in a
small simulation on grids of side 3, 5, 7 and 9:

- **What remains is not a grid.** The first version of the idea was "remove the corners and
  you have a smaller grid". Removing the corners of a 3 × 3 leaves a cross, and of a 5 × 5 a
  square with notched corners. The idea survives, but "corner" has to be defined for those
  shapes, not only for grids.
- **"Exactly two neighbours" gets stuck.** In a 5 × 5, the second round leaves the middle of
  each side with a single neighbour. Those lights never have two, so they are never
  removed, and the simulation stopped with 9 lights left. Counting lights with **one or two**
  neighbours as corners fixes it, and the simulation then ended at the middle on every size.

### The rule

The corners of a grid are the only lights with two neighbours. Removing them leaves a
shape whose new corners are again the lights with at most two neighbours. Repeating this,
each round removes the lights at the same distance from the nearest corner, and the middle
light is the last one left.

Two details matter:

- **Remove a whole round at once.** If the corners were removed one by one, updating
  neighbour counts as they go, a light could become a corner too early.
- **Bound the loop by the number of lights.** Each round removes at least one light, so a
  `for` over the number of lights is long enough, and Lean needs no termination proof.

`Solution.of` expects parts that cannot fail, so `part1` returns a `String`: the ID, or the
message "no middle light" for a grid with an even side, rather than a made-up number. Part 2
does the same.

## Part 2: coordinates, then orientation

### Coordinates relative to a corner

The solution first gives every light coordinates with a corner at `(0, 0)`, by peeling the
grid **ring by ring**.

The ring version of the peeling differs from part 1's: there, removing the corners leaves a
shape that is not a grid, but removing the whole border, every light with fewer than four
neighbours, leaves a smaller grid. The first design found the sides of each ring with
shortest paths between its corners. Inside the ring that is unnecessary, since a cycle has
only two ways round and the side is the short one, so a walk replaced it. The corners have to
be found before the ring is cut out: in the remaining grid they are the lights with two
neighbours, while inside the ring every light has two. In what remains of the grid, the ring is the lights with fewer than
four neighbours, and inside the ring every light has exactly two ring neighbours, so the
ring is a cycle. Walking around it from a corner gives each light its position.

The outer ring starts at the corner with the smallest ID. Each inner ring starts next to a
known light of the ring outside it, and in the same direction, so all rings share one
orientation.

The walk does not check anything as it goes. `isGridPlacement` checks the result once at
the end: every light placed inside the square, no two on the same point, and every
connection of length one. A single check at the end replaced several checks spread through
the walk, and catches anything that went wrong on the way.

### Checking the scale first

The model assumes that connected lights are one unit apart on the plane, so that a placement
is only a rotation, a flip and a displacement. Before writing the search, that was checked
against the input: for each pair of anchored lights, the pair `{|dx|, |dy|}` does not change
under the eight symmetries, so it must be the same in grid coordinates and between the
anchors. All three pairs matched, in the example and in the input. The step from light 1 to
light 2 also has two different non-zero components, so in this input those two anchors
alone already fix the orientation, and light 3 only confirms it.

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
smallest ID, light 2. Its two neighbours are 5 and 9, and it goes first towards the
smaller one, light 5. That gives these coordinates:

```text
            x = 0   x = 1   x = 2
  y = 0       2       5       7
  y = 1       9       6       8
  y = 2       4       1       3
```

The anchors are light 1 at `(11, 20)`, light 2 at `(10, 22)` and light 3 at `(12, 20)`. For
each orientation, light 1, at `(1, 2)`, fixes the displacement, and lights 2 and 3 check it:

| Orientation | Displacement | Light 2 | Light 3 | Light 7 would go to |
| --- | --- | --- | --- | --- |
| identity | `(10, 18)` | no | **yes** | `(12, 18)` |
| `r` | `(13, 19)` | no | no | `(13, 21)` |
| `r²` | `(12, 22)` | no | no | `(10, 22)` |
| `r³` | `(9, 21)` | no | no | `(9, 19)` |
| `f` | `(12, 18)` | no | no | `(10, 18)` |
| `f ∘ r` | `(9, 19)` | no | no | `(9, 21)` |
| `f ∘ r²` | `(10, 22)` | **yes** | **yes** | `(12, 22)` |
| `f ∘ r³` | `(13, 21)` | no | no | `(13, 19)` |

Only `f ∘ r²`, the reflection `(x, y) ↦ (x, −y)`, places all three anchors, and it puts
light 7 at `(12, 22)`, the answer the statement gives. The table was produced by running the
code's `gridCoords` and `orientations` on the example.

### How many anchors are needed

The table also shows why one extra anchor is not always enough. Lights 1 and 3 are next to
each other in a row, one step `(1, 0)` apart, and both the identity and `f ∘ r²` leave that
step unchanged. So with only those two anchors, two orientations would fit, and the answer
would be ambiguous. Light 2 is what separates them.

In general, once the first anchor fixes the displacement, a second one tells all eight
orientations apart unless the step between them, in grid coordinates, lies along a row, a
column or a diagonal. Those are the only steps that a symmetry other than the identity
leaves unchanged, so they are the only ones two orientations can agree on. That is the case
the third anchor guards against, and why the solution requires exactly one orientation to
fit instead of taking the first.

## Alternatives considered

- **Coordinates from two distances.** In a complete grid, the shortest-path distance is the
  Manhattan distance. With a corner `c₀` at `(0, 0)` and an adjacent corner `c₁` at
  `(n − 1, 0)`, a light at `(x, y)` is at `d₀ = x + y` from `c₀` and `d₁ = n − 1 − x + y`
  from `c₁`, so two breadth-first searches give every coordinate. That would replace the ring
  walk, the most delicate part, and part 1 would become a lookup of the light at
  `(n / 2, n / 2)`. It was proposed after both parts were solved and not adopted: the ring
  peeling was the owner's design, and the BFS helper is one the owner wants to write.
- **Smaller simplifications that were adopted:** `Add` and `Sub` on `Point`, so `locate`
  reads like its docstring; `Nat.sqrt` instead of searching for the side; and a single
  `isGridPlacement` check at the end instead of checks spread through the walk.

## A Lean detail

`at` is a keyword, so `fun (l, at) => …` fails with "unexpected token 'at'". The variable in
`locate` is called `pos`.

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
- **Check the scale before searching.** Distances that the symmetries do not change can be
  compared before choosing an orientation, and they confirmed the model on the input.
- **Simulate a peeling rule on small cases.** Both refinements of part 1's rule came from a
  5 × 5 drawn by hand and a simulation on a few sizes, before any Lean was written.
- **Demand a unique answer.** Trying every orientation and requiring exactly one to fit
  turns a hidden assumption into a check.
