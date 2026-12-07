# Day 7: how the input led to the solution

Day 7 gives a list of named 2D locations, each defined in one of three ways: at fixed
coordinates, as an offset from another location, or halfway between two others. Part 1 asks
for the `SHOVEL`. Part 2 only says that something is buried "under a giant X", with no
example.

This note records how the solution was found, and above all how part 2 was cracked: by
looking at the input, testing one assumption at a time, and keeping track of what each test
ruled out. The analyses were throwaway Python scripts in a scratch directory. Only the final
solution is in `Aoc2026/Day07.lean`.

## Part 1

### Design

- `Position` and `Delta` as separate types, so that only `Position + Delta` exists, and a
  `ToString Position` in the answer format `x,y`.
- `ParsedLocation`, an inductive type with one constructor per kind of line, each carrying
  the name it defines.
- Rules grouped by name, and a depth-first search backwards from `SHOVEL` that remembers the
  positions it finds. It is a `partial def`: Lean cannot see that the search ends.
- Halfway is `min a b + |a − b| / 2`, rounding towards the smaller end. Note that `/` on
  `Int` is not truncation: `(-3 : Int) / 2 = -2`, while `Int.tdiv (-3) 2 = -1`.

### Looking at the input before trusting the design

Each design decision rested on an assumption about the input, so each one was checked:

| Question | What the input said |
| --- | --- |
| Does every line match one of the three forms? | Yes: 795 lines, no blank lines |
| Are names unique, as the statement says? | **No**: 183 names are defined two or three times, with different rules |
| Are all referenced names defined? | **No**: 295 names are used but never defined |
| Are there cycles? | None, counting every rule of every name |
| Does rounding matter in "halfway"? | No sum of two ends was odd |
| What does the search from `SHOVEL` touch? | 146 names, none repeated, none undefined |

The last row settled part 1. The repeated and undefined names looked like noise, and for
part 1 they were: none of them is on the way to the `SHOVEL`. A plain depth-first search
with the first rule that works is enough.

### Two traps found on the way

- `"+17".toInt?` is `none`, while `"-17".toInt?` works. The parser drops a leading `+`.
- In `do` notation, `return` inside a `match` arm leaves the whole function, not just the
  arm. The first version of the search had one. It still gave the right answer on this
  input, so only reading the code caught it.

## Part 2

The statement adds a single sentence: the barrel is "under a giant X". There is no example
and no expected answer, so every idea had to be tested against the real input.

### Attempt 1: draw the points

The first hypothesis was visual: locate every name, plot the points, and look for an X.

A first plot in the terminal, scaled to 80 × 40 characters, showed two groups and no X.
Rounding to a grid that coarse could hide a shape, so the points were drawn again as an SVG
at their exact coordinates. Here they are shifted so that the smallest `x` and the smallest
`y` are `0`, with `y` growing downwards and a grid line every 1000 units:

![The 245 locations that can be found, at exact coordinates](Day07-points.svg)

Blue points are the 146 reached from the `SHOVEL`, green ones the other 99 that can be
located, and the red one is the `SHOVEL`. Exact coordinates showed the same thing: two
clouds, no shape.

### Attempt 2: count X formations

If the X were made of points, five of them would form one: a center and four points at
`(x ± k, y ± k)`. Among the 245 points:

| Shape looked for | Found |
| --- | --- |
| Center with four points at the same distance `k` on its diagonals | 0 |
| Center with at least one point on each diagonal, at any distance | 0 |
| Pairs of points sharing a diagonal (`\|Δx\| = \|Δy\|`) | 17 |

The 17 pairs were spread over 17 different diagonals, two points each, which is about what
chance gives for 245 points. There were no two dominant diagonals whose crossing could be
the X.

### Step back: list the assumptions

When looking at the data stops helping, it is worth writing down what the picture depends
on. Every item below was a decision taken earlier, not something the statement says:

1. The repeated names are noise.
2. Names with no position can be left out. That was 353 of the 598 defined names.
3. When a name has several rules, the first one that works wins.
4. The X is a shape drawn by the points.

### Attempt 3: why can't those names be located?

Cutting branches on cycles would not add points, because there are no cycles. The names
with no position were missing for another reason: their rules end at names that are never
defined, like `H` in the example's `G is +0,-0 from H`.

Listing the 295 undefined names was the turning point. Their lengths matched those of the
defined names, but one of them was `X` itself. Only one line of the whole input mentions it:

```text
FRJKTS is -112,-25 from X
```

`X` appears only as the base of an offset, and is never defined. So assumption 4 was wrong:
the X is not a shape but a location, and it can only be found by reading that rule
backwards: `X = FRJKTS + (112, 25)`.

### Attempt 4: use the rules in both directions

Every rule was turned into a relation that works both ways:

- `Y is d from B` gives `Y = B + d` and `B = Y − d`.
- `Z is between A and B` gives the midpoint, and also `B = 2·Z − A` when `Z` and `A` are
  known.

Starting from the fixed positions and applying any rule that determined a new name, until
nothing changed, located 316 names instead of 245, with no contradictions. But not `X`.

### Attempt 5: use two rules of the same name together

The name defined from `X` has a second rule, with the same delta, from another name:

```text
FRJKTS is -112,-25 from X
FRJKTS is -112,-25 from JCKFKF
```

Two rules for the same name relate their bases even when the name itself is unknown:
`X − 112 = JCKFKF − 112` on the x axis, and the same on the y axis, so `X` and `JCKFKF` are
at the same position. But `JCKFKF` is itself a midpoint of two names that are never
defined:

```text
JCKFKF is between BB and SDGDFD
```

So this link alone did not reach any located point.

Doing the same for every pair of offset rules of the same name gave 46 new relations, and
still no `X`. Most pairs of rules for the same name involve a `between`, which this could
not use:

| Kinds of the two rules | Pairs |
| --- | --- |
| offset and offset | 46 |
| between and between | 70 |
| between and offset | 52 |
| at and offset | 14 |
| at and between | 29 |

### Attempt 6: everything as one linear system

The pattern of attempts 4 and 5 was the same: each new way of combining rules located more
names, but each was a special case. The general form is to treat every line as a linear
equation between positions, which are 2D vectors:

| Line | Equation |
| --- | --- |
| `Y is at x,y` | `Y = (x, y)` |
| `Y is dx,dy from B` | `Y − B = (dx, dy)` |
| `Z is between A and B` | `2·Z − A − B = (0, 0)` |

With this view, direction no longer matters, a repeated name simply adds equations, and an
undefined name is an unknown like any other. Propagation fails when no single equation has
only one unknown, while several together do. Gaussian elimination finds those combinations.

#### The two systems, x and y

Each vector equation is two equations, one per coordinate, and the coordinates never mix.
Separating them gives two systems: one whose unknowns are the `x` of every name, and one for
the `y`. Each line gives one equation in each:

| Line | Equation for the xs | Equation for the ys |
| --- | --- | --- |
| `Y is at x,y` | `Y = x` | `Y = y` |
| `Y is dx,dy from B` | `Y − B = dx` | `Y − B = dy` |
| `Z is between A and B` | `2·Z − A − B = 0` | `2·Z − A − B = 0` |

The left-hand sides are the same in both columns: only the numbers on the right change. In
matrix form, both systems are `M · v = b` with the **same matrix** `M`, and only the
right-hand side differs: `b_x` holds the `x`s and `dx`s, `b_y` the `y`s and `dy`s.

That has a consequence worth knowing: whether an unknown is determined depends only on `M`.
To see why, take a solution `v` of `M · v = b`, and any `h` with `M · h = 0`. Then `v + h`
is also a solution, since `M · (v + h) = b + 0 = b`. Conversely, two solutions `v` and `v'`
differ by `h = v' − v`, which satisfies `M · h = 0`. So every solution is `v + h` for some
such `h`.

An unknown, say `X`, is therefore determined exactly when every `h` with `M · h = 0` has
`h_X = 0`. If one had `h_X ≠ 0`, then `v + h` would be another solution with a different
`X`.

A small example on one axis:

```text
Y − B = 2
```

Both `(Y, B) = (2, 0)` and `(3, 1)` are solutions. Their difference `h = (1, 1)` satisfies
`1 − 1 = 0`, and it changes both `Y` and `B`, so neither is determined. Adding a second
equation:

```text
Y − B = 2
B     = 5
```

Now `M · h = 0` means `h_Y − h_B = 0` and `h_B = 0`, so the only such `h` is `(0, 0)`.
Nothing can change `Y` or `B`, and both are determined: `B = 5` and `Y = 7`.

The vectors `h` depend only on `M`, not on the right-hand side. The right-hand side only
decides the values, and whether the system has a solution at all. So, as long as neither
system is contradictory, the system for the xs and the one for the ys determine exactly the
same names.

The elimination shows the same thing. After Gauss–Jordan, each pivot equation reads
`X + c₁·F₁ + c₂·F₂ + … = value`, where the `Fᵢ` are free unknowns. If some `cᵢ ≠ 0`,
changing that `Fᵢ` changes `X`: that change is one of the `h`. If no free unknown appears,
nothing can change `X`, and it is determined. That is the check the Lean code makes: the
pivot equation mentions only the pivot.

On the real input:

| | xs | ys |
| --- | --- | --- |
| Unknowns (names, defined or not) | 893 | 893 |
| Equations (lines) | 795 | 795 |
| Rank: independent equations | 795 | 795 |
| Contradictions | 0 | 0 |
| Free unknowns (unknowns − rank) | 98 | 98 |
| Names determined | 612 | 612 |
| Value for `X` | 13630 | 11827 |

The same 612 names are determined on both axes, as the argument above predicts, all at
integer coordinates. Every equation is independent, so none is redundant: the repeated
names add information instead of repeating it. The 98 free unknowns are the degrees of
freedom left: the 281 names that are not determined depend on them, and nothing in the
input fixes them. `X` is not one of them. As a check, the system also gives the same
`SHOVEL` as part 1.

Since the matrix is shared, one elimination solves both axes at once, carrying a pair of
right-hand sides: the vector equations of the first table, without separating them. The
Lean solution first eliminated each axis on its own, and doing it once took part 2 from
about 49 ms to about 27 ms.

#### Which lines determine `X`

The elimination can also keep track of where each row comes from: every row starts as one
line of the input, and each step adds a multiple of another row. Following those multiples
gives `X` as a combination of input lines:

```text
X = Σ λᵢ · (line i)
```

Since the 795 equations are independent, this combination is unique: no other set of lines
gives `X`. On the input it turned out to be very large:

| | |
| --- | --- |
| Lines with `λᵢ ≠ 0` | 599 of 795 |
| … of which `at` | 76 |
| … of which offset | 252 |
| … of which `between` | 271 |
| Values of `\|λᵢ\|` | `1, 1/2, 1/4, …, 1/128` |

Two of the lines are the ones found by hand in attempts 3 and 5, with opposite signs:

```text
 −1   FRJKTS is -112,-25 from X
 +1   FRJKTS is -112,-25 from JCKFKF
```

Subtracting them gives `X − JCKFKF = 0`, the equation of attempt 5. The other 597 lines
together fix `JCKFKF`. Every multiplier is a power of two, because the only divisions come
from midpoints: each level of `between` halves a contribution, and `1/128` means some
position reaches `X` through seven nested midpoints.

So `X` is not hidden behind a small trick. Most of the input is needed to place it, which
explains why no step-by-step search could get there, and why the repeated and undefined
names that looked like noise in part 1 are essential here.

#### Checking the rounding assumption

The solution treats `between` as an exact midpoint, while the statement's midpoint rounds
when the distance is odd. The two only agree when the sum of the two ends is even. Once the
system is solved, that can be checked on every `between` whose three names are determined:

| | |
| --- | --- |
| `between` lines | 341 |
| … with all three names determined | 133 |
| … with an odd sum on either axis | 0 |

On every rule where it can be checked, the exact midpoint and the rounded one are the same
point. But that is not all the rules `X` depends on:

| `between` lines in the combination for `X` | |
| --- | --- |
| All | 271 |
| With all three names determined: checked, all even | 75 |
| With some name not determined: cannot be checked | 196 |

The 196 unchecked lines mention names whose positions the input does not fix. Their
undetermined parts cancel out in the combination for `X`, but whether each of their sums is
even depends on those free positions, so the input alone cannot settle it. With the
statement's rounding, each of those lines could be off by half a unit, and in principle the
`X` would move.

So the assumption is supported, not proved: it holds on every rule where it can be tested,
and the answer it gives was accepted. A solution that took rounding into account would have
to treat every midpoint as two possible equations, which is no longer a linear system.

### Could a search have solved it?

Part 1 was a search, so it is natural to ask whether a cleverer search could avoid the
linear system. Three kinds of search were tried on the input, against the system:

| Method | How it works | Names located | `X` |
| --- | --- | --- | --- |
| Forwards (part 1) | From the bases of each rule | 245 | no |
| Both directions (attempt 4) | Any rule where only one name is unknown | 316 | no |
| Relative positions | Union-find with offsets, see below | 316 | no |
| Linear system (attempt 6) | Gauss–Jordan elimination | 612 | yes |

The relative search is the strongest of the three. It does not need absolute positions,
only distances: every name is kept as a root plus an offset in a union-find structure, and
the fixed points join a component of their own.

- `Y is dx,dy from B` joins the components of `Y` and `B`.
- `Z is between A and B` joins the third name to the component of the other two, as soon as
  two of the three are in the same component.

It ends with 372 separate components and no contradictions, but `X` is not in the component
of the fixed points.

The reason is structural. Every step of a search uses one equation, and only when that
equation leaves a single unknown, or a single unknown relative to an existing component.
Some groups of equations fix their unknowns together while none of them can be used alone:

```text
P is at 4,0     P is between A and B     →  A + B = 8
Q is at 6,0     Q is between A and C     →  A + C = 12
R is at 7,0     R is between B and C     →  B + C = 14
```

Each `between` has two unknowns, and no offset relates any two of `A`, `B` and `C`, so a
search never makes a step. Together, though, adding the first two equations and subtracting
the third gives `2·A = 6`, so `A = 3`, `B = 5` and `C = 9`. That is a combination of
equations, which is what elimination does. On the input, 612 − 316 = 296 names need some
combination like this, and `X` is one of them.

Other kinds of search do not help either:

- **Guessing values and checking them.** The system has 98 free unknowns per axis, so a
  guess would have to fix many coordinates at once.
- **Searching for combinations of equations** that cancel the unknowns works, but done
  systematically it is Gaussian elimination under another name.

In general, a search solves the systems that can be put in triangular form, where each
equation brings in a single new unknown. Part 1, and the 316 names above, are like that.
Part 2 is not, so it needs a method that combines equations.

### The solution in Lean

`Aoc2026/Day07.lean` does Gauss–Jordan elimination over `Rat`, which is in core on Lean
4.35:

- `Equation` is a sparse row: `HashMap String Rat` coefficients, and two right-hand sides,
  one per axis, so that a single elimination solves both.
- `eliminate` reduces each new equation by the existing pivots, makes its first name a new
  pivot, and removes that pivot from the other pivot equations.
- A name is determined when its pivot equation mentions no other name.
- `between` is treated as an exact midpoint. It is an assumption, written in the docstring,
  and checked as far as the input allows in "Checking the rounding assumption" above.

Since the statement has no example for part 2, the guards use a small made-up input where
`X` can only be found by combining equations, and check that the solver finds the same
`SHOVEL` as part 1 on the statement's example.

## What carries over to other puzzles

- **Check every assumption against the input.** The statement said names were unique, and
  they were not. Small scripts that count, group and list are cheap, and each answer either
  confirms a design or changes it.
- **Separate what is true for part 1 from what is true for the input.** The repeated and
  undefined names really were noise for part 1. Part 2 was built from exactly that "noise".
- **When stuck, list the assumptions.** The X was taken to be a drawing because "giant X"
  sounds like one. Writing that down as an assumption made it possible to question it.
- **Look for the odd one out in the data.** Among 295 undefined names, one had the name the
  statement used.
- **Recognise a family of special cases.** Propagating rules, equating bases, inverting
  midpoints: each was a hand-made step of solving equations. Once the rules were written as
  a linear system, one standard algorithm did all of it.
- **Exact coordinates before conclusions.** A coarse plot can hide a shape, so the plot was
  redone at full precision before ruling the shape out.
