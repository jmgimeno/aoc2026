# Day 9: deducing a circuit, first locally, then by search, then by deduction alone

The input is a sketch of a mainboard on a grid. Each tile is an obstruction (`#`), a
damaged trace whose shape is unknown (`.`), or one of six trace shapes: `|`, `-` and the
four corners `F`, `7`, `L` and `J`. Every trace connects in exactly two directions.

- **Part 1** asks for the print time of the board after deducing every damaged trace whose
  shape is forced by its neighbours.
- **Part 2** adds that all traces form a single closed loop, and asks for the print time of
  the fully repaired board.

The print time of a trace is a base time per shape (2, 3, 5, 7, 11 and 13 microseconds)
multiplied by a position factor, `1 + row + 1000 · column`, counting from 0. Obstructions
and undeduced traces add nothing.

This note follows what was done in the session, in order, including the attempts that did
not work and the measurements that decided each step. The measurements were made with
instrumented copies of the code in a scratch `lake` project, compiled, never in the
interpreter.

Part 2 was first solved with a search, described from "A depth-first search along the loop"
to "Bottlenecks one cell wide, again". Its code is in commit `65c2aa2`. Later, a claim from
the forums led to replacing it with deduction alone, described in "Part 2 without a
search". Everything before that section is kept as it was, since the search and its
measurements hold ideas worth having. The later work was measured on another computer, an
Apple M4, so its times are not directly comparable with the earlier tables.

## The input

| | |
| --- | --- |
| Size | 140 × 140, 19,600 cells |
| Obstructions | 584 |
| Cells the loop must visit | 19,016 |
| Damaged traces in the input | 13,225 |
| Damaged traces left after part 1 | 1,853 |
| Local deduction | 19 scans |

Two thirds of the cells of the loop are damaged in the input, and part 1 deduces all but
1,853 of them. Part 2 is about those.

## Representation

### From `Option Tile` to a plain `Grid Tile`

The first idea was a `Grid (Option Tile)`, with `Tile` holding the six shapes. Two problems
came up when discussing it. That discussion was not recorded, so this part is reconstructed
from the finished code; even the first commit already has the final `Tile`.

- `Option` has two cases, but a cell has three kinds: an obstruction, which the loop never
  enters; a damaged trace, which it must go through with an unknown shape; and a known
  shape. Whichever of the first two gets `none`, the other has no value left.
- `Grid.get?` already returns `none` off the board, so a read would give an
  `Option (Option Tile)`, with two different `none`s. Correct, but easy to misread.

The decision was a `Grid Tile`, with `obstruction` and `damaged` as two more constructors of
`Tile`. Every cell has exactly one value, and the only `Option` is the one from the edge of
the board.

The corner shapes are named after the directions they connect (`downRight` for `F`,
`downLeft` for `7`, `upRight` for `L`, `upLeft` for `J`), which reads better in a `match`
than the characters. `Tile.ofChar?` and `Tile.toChar` convert in both directions, and a
`ToString Tile` lets the `ToString` of `Grid` print a whole board, which the guards use to
compare boards with the statement's pictures.

### No `Board` structure, but a name

The owner wanted no wrapper type. `abbrev Board := Grid Tile` keeps the project's
convention, `Board.parse` and `instance : FromStr Board`, without one. The cost is the
pitfall recorded in `CLAUDE.md`: dot notation does not see through an `abbrev`, so
`board.foo` looks for `Grid.foo`. That is why `deduceLocal board` and `printTime board` are
plain functions, not `Board.` methods.

### A parser that can fail on top of one that cannot

`Grid.parse` takes a `Char → α`, a total function: it checks that all rows have the same
length, but it cannot report a character that is not a tile. Three options were
considered: change `Grid.parse` (shared code), map unknown characters to some tile
(quiet), or parse in two steps. The solution does the last:

```lean
let chars ← Grid.parse id input
let cells ← chars.cells.mapM fun c => …  -- Tile.ofChar?, or throw
return { chars with cells }
```

`mapM` in `Except` is Rust's `collect::<Result<Vec<_>, _>>()` or Scala's `traverse`.

A Lean pitfall showed up in a guard: `(·.width, ·.height)` is not
`fun b => (b.width, b.height)`. Each `·` is a separate argument, so it is a function of two
arguments.

## Part 1: local deduction

### The loop around the rule

The plan was fixed before the rule itself:

- **Scan the board** and try to deduce each damaged cell from its neighbours.
- **Write each deduction at once,** so later cells in the same scan already see it. This is
  sound only if every deduction is certain: then nothing deduced is ever wrong, and the
  order of the scan cannot change the final board.
- **Repeat until a scan deduces nothing.** Each productive scan turns at least one damaged
  cell into a trace, and nothing turns back, so the number of damaged cells plus one is
  enough scans. A `for` over that bound with a `break` needs no termination proof.
- **Count deductions instead of comparing boards.** Comparing the new board with the old
  one would keep the old one alive, and every `set` would copy the whole array. A counter
  per scan avoids it.

On the input, the loop stops after 19 scans, far below the bound of 13,226.

### Why four neighbours are enough

Traces only connect up, down, left and right, so whether a cell connects in a direction
depends only on the neighbour in that direction. One call of `deduce` is local. The
deduction as a whole is not: a cell learns from a damaged neighbour only once that
neighbour has been deduced, and the repeated scans carry that information further away.

Whether local deduction plus the fixpoint finds everything that can be deduced locally was
argued, not proved. The argument has three steps. The examples come from a trace of the
code on the statement's first board as given, before any scan, with positions written
(column, row), counting from 0 at the top left:

```text
...#..
......
F...F.
L..7..
......
...#..
```

**1. A damaged cell tells a damaged neighbour nothing.** `neighbourSays` answers `none` for
a damaged cell, so a damaged neighbour of the current cell knows nothing about the
connection between them, and only its other three sides filter its shapes. The cell (1,0)
has three damaged neighbours, (0,0), (2,0) and (1,1), and each of them sees its side
towards (1,0) as unknown.

**2. A neighbour's shapes agree on the shared side only when one shape is left.** The
neighbour could only rule out or force its connection to the current cell if all its
remaining shapes agreed on it. Since the six shapes are exactly the six pairs of
directions, that happens only when a single shape is left. All 27 combinations of what its
other three sides say were enumerated with a script:

| The neighbour's other sides | Combinations | Shapes left | Agree on the shared side | Example on this board |
| --- | --- | --- | --- | --- |
| nothing known | 1 | 6 | no | (1,1), below (1,0) |
| one forbidden | 3 | 3 | no | (1,0), right of (0,0): `-`, `F`, `7` |
| one required | 3 | 3 | no | (1,2), below (1,1): `-`, `7`, `J` |
| one required, one forbidden | 6 | 2 | no | (3,4), right of (2,4): `L`, `J` |
| two forbidden | 3 | 1 | yes, they connect | (0,0), left of (1,0): `F` |
| one required, two forbidden | 3 | 1 | yes, they connect | — |
| two required, the third forbidden or not | 6 | 1 | yes, they do not | — |
| all three forbidden, or all three required | 2 | 0 | the board is inconsistent | — |

In the examples:

- (1,0), seen from (0,0), only knows that up is off the board. `-` and `7` connect left, to
  (0,0), and `F` does not.
- (1,2), seen from (1,1), only knows that the `F` at (0,2) points at it. Only `J` connects
  up, to (1,1).
- (3,4), seen from (2,4), must connect up, to the `7` at (3,3), and cannot connect down,
  into the obstruction at (3,5). `J` connects left, to (2,4), and `L` does not.
- (0,0), seen from (1,0), has the edge of the board above and to its left, so only `F` is
  left, and it connects right, to (1,0). (2,0) is the same with the obstruction at (3,0):
  only `7` is left, and it connects left.

The last three rows occur on this board neither at the start nor after part 1.

**3. A single shape left means the neighbour is deduced itself, and a scan sees it.** Both
(0,0) and (2,0) are deduced in the first scan, which goes row by row: (0,0) before (1,0),
and (2,0) after it. So when the first scan reaches (1,0), it already knows the `F` on the
left, but the right side is still unknown, and `-` and `7` are left. In the second scan the
`7` on the right is known too, and (1,0) becomes `-`. A neighbour deduced earlier in
reading order is seen in the same scan, and one deduced later only in the next.

### The rule: a big `match` or an analysis

The owner proposed writing a big `match` from the examples, then filling in the cases the
input reached. It was rejected for three reasons:

- **The number of cases.** Matching on the four neighbours' tiles gives 9⁴ = 6,561 cases
  (the edge plus 8 tiles each). Reducing each neighbour to what it says about its direction
  first leaves 3⁴ = 81, but that reduction is already the analysis.
- **The input does not give answers.** It shows which cases occur, not the right shape for
  each, so every case would still have to be decided by reasoning.
- **A catch-all hides mistakes.** A `| _ => none` would make every forgotten case count as
  "not deducible", and the total would just come out lower.

The examples were kept as tests instead: the guards compare the whole deduced board with
the statement's pictures, so a wrong cell shows up directly.

### Intersecting shapes, not directions

Each neighbour says one of three things about its direction:

| Neighbour | What it says |
| --- | --- |
| Off the board | does not connect |
| Obstruction | does not connect |
| Damaged | unknown yet |
| Trace that points back | connects |
| Trace that does not point back | does not connect |

The owner's first formulation was an intersection of allowed directions. A single set of
directions only records what is forbidden, and loses what is required, which is what a
trace pointing back says. The rule works over **shapes**: start with the six, let each
neighbour that knows something keep only the shapes that agree, and deduce when exactly one
is left.

In the code, `neighbourSays` returns an `Option Bool` (connects, does not, unknown),
`candidates` folds the four directions over `shapes` with a `filter`, and `deduce` matches
`#[t]`, an array literal pattern. Two guards check that each shape connects exactly two
directions and that no two shapes connect the same pair.

An inconsistent board would leave a cell with no shape. `deduce` returns `none` for both
"no shape" and "several shapes", on the assumption that the input is consistent. It was
checked on the input: each of the 1,853 cells left after part 1 has two or more candidates.

## Part 2: one loop through every trace

### Starting from part 1

Part 2 keeps the rule "every trace connects in exactly two directions" and adds "a single
loop". Adding a rule can only rule out boards, so every deduction of part 1 is still
forced, and part 2 can start from `deduceLocal`. The owner first proposed calling `part1`,
but it returns a `Nat`, not a board. That led to renaming the function: first to
`deduceAllPart1`, then, on the owner's choice, to `deduceLocal`, which says what it does
rather than where it is used.

### The contract

`part2 board = printTime (deduceGlobal (deduceLocal board))`, with these decisions:

- `deduceGlobal` receives a board where nothing more can be deduced locally.
- The repair is assumed to be unique: the statement speaks of "the" repair. Even an
  accepted answer would not prove it, since two repairs could in principle have the same
  print time. (The deduction that later replaced the search proves it on the input: see
  "Part 2 without a search".)
- `Solution.of` needs a total `part2`, so a failure panics, as `get!` did on day 8.
  Returning an `Except` was possible, since `Except` has a `ToString`, but it would print
  the answer as `ok: 662985`.
- "Done" means no damaged trace and a single loop. Instead of trusting that by
  construction, `isSingleLoop` checks it, and `part2` panics if the check fails. Since
  `Tests.lean` runs `part2` on the input, the check also runs on the real board. The plan
  was to remove it once `deduceGlobal` was trusted, and it was removed at the end, after
  every version of the search had passed it on the input. Since then it runs in the guards:
  on fixed boards, and on what `deduceGlobal` returns for the two examples. On the real
  input, only the answer in `Tests.lean` is checked.

`isSingleLoop` checks three things: no damaged cell, every connection answered by the
neighbour on that side, and a walk from one trace that comes back after visiting every
trace. The guards include two loops side by side, a trace pointing off the board, and two
nested loops in which every connection is answered, which only the last condition rejects.

### A depth-first search along the loop

The owner's design: walk along the loop from a known trace. On a known trace, follow it. On
a damaged cell, try each possible shape, and backtrack when the walk reaches an
impossibility. Several details were settled before writing it:

- **The start.** The top-left cell is not necessarily a trace, since it can be an
  obstruction, so the walk starts at the first known trace. The loop goes through all
  traces, and it is a cycle, so either direction works.
- **The choices come from `candidates`,** the filter extracted from `deduce`. So a chosen
  shape never points off the board, into an obstruction or into a trace that does not point
  back, and it always connects to the neighbours that point at it.
- **Success** is coming back to the start after visiting every cell that is not an
  obstruction.
- **Backtracking with an undo log.** Keeping the board of each level would make it shared,
  and every `set` would copy about 19,600 cells. Instead the board is threaded through the
  calls in `StateM`. Each choice is `set`, followed, and set back to `damaged` if it fails,
  and that undo is the whole log.
- **Recursion first, an explicit stack only if needed.** The recursion is structural on a
  `fuel` argument, one unit per cell, so Lean needs no termination proof. The final
  solution nests about 19,016 calls, one per cell of the loop. That worked in compiled code
  without a stack overflow.

All the guards passed. On the input, the search had not finished after 120 s.

### Measuring why it did not finish

An instrumented copy, stopped after 3 million calls, gave:

| | |
| --- | --- |
| Calls | 3 million in 405 ms |
| Furthest cell reached | 2,365 of 19,016 |
| Undos | 65,711 |

| Cells walked past a choice before it was undone | 1–9 | 10–99 | 100–999 | 1,000–9,999 |
| --- | --- | --- | --- | --- |
| Undos | 2,884 | 30 | 62,676 | 121 |

The steps were cheap, and the stack was not the problem. Wrong choices failed hundreds of
cells after being made, so the search was exponential.

Classifying the 11,463 failures:

- **All of them** were the walk reaching a damaged cell with no candidate. None was a tile
  not pointing back, and none was the loop closing too early.
- **Every failing cell** had a neighbour on the path where a choice had been made, other
  than the cell the walk had just come from.
- **In 94% of cases** that choice had been made more than 100 steps earlier.

A first version of this measurement counted the previous cell as "the nearest choice". It
was repeated without it, and the conclusion held.

### First check: neighbours that run out of shapes

A wrong choice had already left a neighbour with no shape. The walk only noticed when it
came back to that cell. `neighboursPossible` checks, right after each choice, that every
damaged neighbour still has a candidate.

| | Without the check | With it |
| --- | --- | --- |
| Furthest cell reached in 3 million calls | 2,365 | 2,624 |
| Undos | 65,711 | 197,752 |
| Branches undone after 10–99 cells | 30 | 129,869 |
| Branches undone after 100–999 cells | 62,676 | 36,527 |
| Failures: no candidate | 11,463 | 0 |
| Failures: loop closed too early | 0 | 29,438 |

The failure it targeted disappeared, and branches became shorter, but a new kind took over.
The walk came back to the start, closing a loop with more than 100 cells visited and more
than 100 cells left outside. The probe counted in buckets, so only those lower bounds are
known. The search did not finish.

### The chain idea, measured and dropped for the walk

The owner proposed keeping, for each chain of connected known traces, its two open ends, so
that entering a chain tells at once where the walk comes out. Before writing it, the
argument was:

- Only the walk sets tiles, so the only chain that grows is the walk's own. The other
  chains are segments of known traces with nothing to choose inside.
- A jump would therefore save walking time, not branches.
- With about 15 calls per branch (3 million calls for about 200,000 undos), the gain was
  at most about 15 times.

It was measured anyway, on the same search, with both versions stopped after 1 million
choices. Building the table of 1,576 open ends took 10 ms.

| | Without jumps | With jumps |
| --- | --- | --- |
| Time | 4,335 ms | 4,166 ms |
| Calls | 20,109,451 | 13,874,937 |
| Choices and undos | identical | identical |
| Furthest cell | 2,858 | 2,858 |

Calls fell by 31%, but time only by 4%. Following a known trace is very cheap, and the cost
is in the choices: `candidates`, `neighboursPossible` and `set`.

The idea came back later, for a different purpose, and it then gave the largest gain of the
day: see "Contracting the chains" below.

### The region check

The statement's first example shows how a loop ends up closing too early. Positions are
written (column, row), counting from 0 at the top left. This is the board after part 1, as
the statement shows it:

```text
F-7#F7
L.....
F..JF.
L..7..
F.....
L-J#LJ
```

**The walk on it,** traced with the search of commit `65c2aa2`. It starts at the first
known trace, the `F` at (0,0), goes down first, and turns right at the `L` at (0,1):

1. At (1,1) it may choose `-` or `7`. With `-`, the next cell (2,1) can only be `J`, which
   goes up into the `7` at (2,0) and closes a loop of six cells at once. So `7` is tried
   next.
2. `7` leads to (1,2), which can only be `J`, then along the `F` and `L` on the left to
   (1,3).
3. At (1,3) it may choose `-` or `7`. It tries `-`. The next cell, (2,3), can only be `-`,
   since the `7` at (3,3) points at it, and that `7` takes the walk down into (3,4).

After those 9 cells, counting the start, the board is:

```text
F-7#F7
L7....
FJ.JF.
L--7..
F..@..
L-J#LJ
```

**The region in the bottom left is lost.** It holds six cells: the damaged (1,4) and (2,4),
and the chain `F`, `L`, `-`, `J` at (0,4), (0,5), (1,5) and (2,5), whose two ends point at
those two cells. The region touches the rest of the board only through the neighbours of
(1,4) and (2,4): above them, (1,3) and (2,3) are now on the path, and the `-` there does
not point down. The only opening left is `@`, at (3,4), to the right of (2,4). A loop that
contains the region must enter it and leave it, which takes two openings. So `@` has no good
shape:

- with `L`, up and right, the region is closed off, and the walk goes on without it;
- with `J`, up and left, the walk enters the region and cannot leave it.

The mistake was `-` at (1,3), two cells before.

**`neighboursPossible` cannot see it.** Every cell of the region still has a shape: (1,4)
can be `-`, and (2,4) can be `F` or `7`. Nothing is wrong locally. Without another check,
the trace with `L` at (3,4) goes on around the right side of the board, and comes back to
the start after visiting 28 of the 34 cells. The six left out are that region. On the
input, the same happened with more than 100 cells walked and more than 100 left out, as
measured above.

**From "two openings" to "one region".** The owner's rule was: after each choice, every
region must have at least two openings. In the implementation it becomes simpler. Cells on
the path already connect in both their directions, so the only ways into the rest of the
board are the two ends of the walk: the cell it enters next, and the start. In the example,
with `L` at (3,4), they are (4,4) and (0,0). The start is not on the path yet: the walk only
comes back to it at the end, through the `7` at (2,0). So "two openings" means touching both
ends. The rest of the loop is a single path from the next cell to the start, through every
cell not visited yet, so all of those cells must form one region with both ends.
`reachable` checks exactly that: a search from the next cell, through connections that are
still possible, must reach every unvisited cell and the start. In the example:

| Choice at (3,4) | Next cell | Cells reached | Cells left, `34 - 9` | Verdict |
| --- | --- | --- | --- | --- |
| `L` | (4,4) | 19 | 25 | rejected: the region is cut off |
| `J` | (2,4) | 6 | 25 | rejected: only the region is reached |

Both shapes fail, so the walk goes back to (1,3) and tries `7`, which is right.

**The check does not catch the mistake where it is made.** After `-` at (1,3), and after the
forced `-` at (2,3), the region can still be reached from the next cell, through (3,4), so
both pass. It is only cut off when (3,4) must choose. A region that hangs from a single
cell is the subject of "Bottlenecks one cell wide" below.

**Why this conclusion matters.**

- **It never rejects a right choice.** Every repair is one loop through every cell, so after
  a right choice the cells left always form one region with both ends. The check is a
  necessary condition, not a sufficient one: it can let a wrong choice through, as at
  (1,3), but never stops the right one.
- **It finds a wrong choice at the next choice that cuts a region,** with one search,
  instead of when the loop closes. In the example, the mistake is undone when the walk has
  9 cells, instead of 28. On the input, after `neighboursPossible`, loops closed too early
  were the only failures left, 29,438 in the 3 million calls measured, each with more than
  100 cells walked.
- **It made the search finish,** and moved its cost. After it, wrong choices rarely survive
  more than a few cells, and the time went into `reachable` itself, which searches the
  whole board at every choice. That is why every section after this one is about making
  `reachable` cheaper or calling it less.

The state of the search became a `Search` with the board and a `Grid Bool` of cells on the
path, marked when the walk enters a cell and unmarked when it fails from there. The start is
not marked, so the search can reach it.

A `return true` inside the `for` over candidates leaves the whole `walk`, and skips the
unmarking. That is the `return` pitfall recorded in `CLAUDE.md`, used on purpose: after a
success there is nothing to undo. A comment in the code says so.

**Result:** the search finished in about 23 s, and the answer was correct.

### Where the 23 s went

| | |
| --- | --- |
| Damaged cells entered | 3,537 |
| Shapes tried | 4,366 |
| Rejected by `neighboursPossible` | 250 |
| Rejected by `reachable` | 579 |
| Undone after walking on | 1,684 |
| Calls to `reachable` | 4,116, 10,234 cells each on average |
| One `reachable` over the whole board | about 10 ms |

The search was no longer exponential in practice. About 4,400 shapes were tried for 1,853
damaged cells. The time was in `reachable`: 86% of its calls accepted the choice, since the
cells left still formed one region.

### Making `reachable` cheaper: flat indices

`reachable` was rewritten to work on `Nat` indices into the flat arrays of the grids,
instead of on `Pos`:

- `neighbourIndex` gives the index of a neighbour, or `none` off the board. It relies on
  `Grid` storing cells row by row, which the docstring states.
- `Tile.opensTo` says whether a tile may connect in a numbered direction, with a direct
  `match` instead of searching `connections`.

| | `Pos` | `Nat` indices | Directions written out |
| --- | --- | --- | --- |
| One search over the whole board | about 10.3 ms | about 1.8 ms | about 2.2 ms |
| Day 9 | about 22 s | about 4.2 s | — |

The versions agreed on 600 calls, some with cells marked as on the path. Writing the four
directions out by hand, instead of a `for` over them, was slower, because of the
intermediate tuples, so the `for` stayed.

### Calling `reachable` less: the ring of eight cells (later removed)

If the unvisited cells form one region and a cell `c` is marked, only the neighbours of `c`
can be separated. If its open sides (N, E, S and W) stay joined through the corners between
them, `c` was not a bottleneck and nothing was split. `mayHaveSplit` checks this on the ring
of eight cells:

- It answers `false` only when the open sides form at most one group.
- With two groups or more it answers `true`. That means "it cannot tell", since a longer
  detour outside the ring may still join them.

So it never lets a split through.

`walk` carries a `pending` flag: whether any cell marked since the last check may have
split the region. `reachable` only runs when it is set. Since `pending` is an argument and
not part of the state, going back restores it with no undo. It starts as `true`, so the
first choice always runs the full search.

| | Before | After |
| --- | --- | --- |
| Calls to `reachable` | 4,116 | 2,968 |
| Checks avoided | — | 1,148 (28%) |
| Shapes tried, and rejections by region | 4,366 and 579 | the same |
| Day 9 | about 4.2 s | about 3.1 s |

It avoided fewer checks than expected. 15,698 of the 28,663 cells the walk marks (55%) get
"it cannot tell". The likely reason, not measured: most of the board is known traces, and
two neighbouring known traces are only joined if they point at each other. Connectivity
runs along the chains of traces, which meet far from the cell, outside its ring.

`mayHaveSplit` was removed after contracting the chains, as explained below.

### Bottlenecks one cell wide: measured, not adopted

A bottleneck one cell wide can already be fatal before anything is split. If removing a cell
`a` separates a part that contains neither end of the walk, the loop would have to enter
that part and leave it, both times through `a`, which it can only cross once. Such cells are
the articulation points of the graph of unvisited cells, and one depth-first search finds
them all: Tarjan's algorithm, written iteratively in the probe.

**How Tarjan's search works.** A depth-first search from `front` numbers each cell in the
order it reaches it, its discovery time `disc`. The search follows tree edges to new cells,
and finds back edges to cells it has already reached. For each cell `v` it also computes
`low v`: the smallest discovery time that the subtree below `v` can reach with one back
edge. When the search returns from `v` to its parent `p`:

- if `low v ≥ disc p`, nothing below `v` reaches above `p`, so removing `p` cuts the
  subtree of `v` off from the rest: `p` is an articulation point;
- otherwise some back edge from the subtree goes around `p`, and the subtree stays joined
  without it.

Each cell and edge is visited once, so in theory it grows like `reachable`, linearly with
the graph. In practice it keeps more state per cell, and the measurements below found it
four to eight times slower. The probe adds one thing: it records whether each subtree
contains `start`. A subtree cut off by `p` is fatal when it contains neither `start` nor
`front`, which is the root of the search and so never inside a subtree. The probe is
iterative, with an explicit stack of cells and the next edge to try, because a recursive
search would nest one call per cell.

Applied on top of the current search:

| | Current | With the rule |
| --- | --- | --- |
| Accepted choices | 3,537 | 2,006 |
| Rejected at once by a bottleneck | — | 278 |
| Undone after walking on | 1,684 | 153 |
| Calls to `walk` | 28,664 | 20,148 |

- **It is sound:** it never rejected a choice of the solution, 0 of 1,853.
- **It prunes well:** 1,531 of the 1,684 choices undone by the current search (91%) already
  had such a bottleneck when they were made.
- **Its cost is the problem.** One search over the whole board took about 7.9 ms in the
  probe, four times `reachable`. It has to run on every choice, since a bottleneck appears
  without anything being split, so `mayHaveSplit` cannot skip it. Replacing `reachable`
  with it would mean about 2,300 searches instead of 2,970. Even if it were made as cheap
  as `reachable`, the gain would be about 20% at best. That estimate was not measured.

The conclusion: with the current checks, the search almost never goes wrong. The time is in
the checks, not in the branches. The day was left at about 3.1 s, to be revisited with a
profiler.

### Profiling the search with `sample`

On macOS, `sample <pid> <seconds>` records the call stacks of a running program, and its
"top of stack" summary shows where the time goes. It was run on the compiled program while
it solved day 9. Leaving aside two runtime threads that only wait, the main thread's 1,450
or so samples split like this:

| Where | Samples | Share |
| --- | --- | --- |
| The `for` over the four directions in `reachable` | 594 | 41% |
| Allocating and freeing memory | about 400 | 28% |
| `Tile.opensTo`, called as a function | 259 | 18% |
| The `repeat` over the stack in `reachable` | 135 | 9% |

Almost everything was in `reachable`. The callers of the allocator were its two loops.

To see what they allocated, the compiler's intermediate code was printed for a copy of the
file with `set_option trace.compiler.ir.result true in` before `reachable`. A copy was
needed: compiling a new definition that imports the module reuses the loops already
compiled there, and does not print them. The IR showed:

- **The state of the `for` travels in a pair.** `seen` and `stack` both change inside the
  loop, so the compiler packs them into a `Prod`. In several branches it freed the old pair
  and built a new one, even when nothing had changed, for instance when `opensTo` said no.
  That was most of the memory traffic.
- **`Tile.opensTo` was not inlined,** so every check was a call.
- **`seen` boxed its values:** an `Array Bool` stores each `Bool` as an object, so every
  access went through `box` and `unbox`.
- **`neighbourIndex` returned no `Option` at run time.** The compiler inlined it and
  removed the `some`. That suspicion, from before the profile, was wrong.

Three changes were measured one on top of the other, on a search over the whole board. All
four versions agreed on 600 positions.

| Version | Per search |
| --- | --- |
| Before | 1.84 ms |
| **A:** `@[inline]` on `opensTo` | 1.52 ms |
| **B:** A, marking a cell as seen when it leaves the stack, not when it enters it | 1.23 ms |
| **C:** B, with `seen` in a `ByteArray` | 1.12 ms |

B is the interesting one. A cell may now be pushed more than once, and is skipped the
second time, but the inner loop only changes `stack`, so there is no pair to build. A second
profile of C showed no allocation left inside the loop, only the code of the two loops
themselves.

With C, day 9 went from about 3.1 s to about 2.0 s, with the same answers.

### Contracting the chains

The profile made each region search cheaper per cell, but each one still visited about
10,000 cells. Most of them are known traces, and the earlier measurement of the chain idea
had already found that they form 790 chains with 1,576 open ends. For the region check, a
chain behaves like a single unit: a search that enters it at one end can only leave at the
other. So the check can run on a smaller graph:

- **One node per damaged cell,** with weight 1.
- **One node per chain** of known traces that point at each other, weighted by its number
  of cells.
- **Edges** from each damaged cell to its damaged neighbours, and to every chain with an end
  that points at it. Two chains are never joined directly: two known traces that point at
  each other are in the same chain.

`reachable` adds the weights of the nodes it reaches instead of counting cells, so the
comparison with the number of cells still to visit does not change.

**The graph of the statement's example.** On the board after part 1, with the walk starting
at (0,0) and going down first, the graph has 26 nodes: the 17 damaged cells, and 9 chains.
Here each chain is shown by its letter on its cells:

```text
SSS#AA
s.....
B..CD.
B..E..
F.....
FFF#GG
```

| Chain | Cells | Weight | Joined to |
| --- | --- | --- | --- |
| `S` | (0,0), (1,0), (2,0) | 3 | (2,1) |
| `s` | (0,1) | 1 | (1,1) |
| `A` | (4,0), (5,0) | 2 | (4,1), (5,1) |
| `B` | (0,2), (0,3) | 2 | (1,2), (1,3) |
| `C` | (3,2) | 1 | (3,1), (2,2) |
| `D` | (4,2) | 1 | (5,2), (4,3) |
| `E` | (3,3) | 1 | (2,3), (3,4) |
| `F` | (0,4), (0,5), (1,5), (2,5) | 4 | (1,4), (2,4) |
| `G` | (4,5), (5,5) | 2 | (4,4), (5,4) |

The weights add up to 17 + 17 = 34, the cells of the loop. Each chain is joined to the two
damaged cells its ends point at, so a search that enters it at one end can only leave it at
the other. `S` and `s` are the two parts of the chain through the start, explained below.

In the example of "The region check", with `J` at (3,4), the search from (2,4) visits three
nodes, (2,4), `F` and (1,4), and adds 1 + 4 + 1 = 6, the six cells of the region. Over the
whole board, a search visits at most 26 nodes instead of 34 cells. On the input the ratio is
much larger: 2,643 nodes for 19,016 cells.

**Why it is correct.** The graph is built once, from the board that `deduceLocal` returns,
and never updated. Two facts make that enough:

1. **The cells that `walk` sets are on the path by then.** The graph only describes cells
   off the path, and those keep the shape they had when it was built.
2. **At every check, each chain is either entirely on the path or entirely off it.** The
   check only runs at choices, which happen on damaged cells. The walk only enters a chain
   through one of its ends, coming from a damaged cell, and follows it to the other end
   without choosing anything. So a chain is never half walked when the check runs, and the
   mark of any one of its cells, the `probeCell` of the node, tells where the whole chain
   is.

   In the example, when (3,4) chooses, the chains `s`, `B` and `E` are entirely on the
   path, and the others entirely off it. The walk entered `B` from (1,2), at the `F` end,
   and left it at the `L` end, into (1,3).

**The exception is the chain through the start.** The walk leaves the start in one
direction, so that chain would be half walked from the very first step. The graph cuts it at
the link from `start` to `start + first`, which the walk crosses first:

- the part from `start + first` on is walked before the first choice, so it is on the path
  at every check;
- the part from `start` back, with `start` itself, is only entered at the end of the loop,
  from its far end, with no choice left. `start` is never marked as on the path, so it is
  the `probeCell` of that part, which is therefore off the path at every check.

In the example, the start is the `F` at (0,0) and the walk first steps down, so the cut is
between (0,0) and (0,1). The part `s`, the `L` at (0,1), is walked first and is on the path
at every check. The part `S`, the `F-7` on the top row, contains the start, so it stays off
the path, and reaching it means reaching the start. It is joined only to (2,1), since its
other end is the cut: the rest of the loop must end by entering it from (2,1).

**The graph of the input**, built in 3 to 4 ms:

| | |
| --- | --- |
| Nodes | 2,643: 1,853 damaged cells and 790 chains |
| Adjacency entries | 7,470 |
| Sum of the weights | 19,016, exactly the cells of the loop |

The sum of the weights was the first check: every cell of the loop belongs to exactly one
node.

**Checked against the search over cells.** A probe ran the real search computing both
checks at every choice and comparing them. With `mayHaveSplit` in place, the 2,968 checks
agreed. Without it, the 4,116 checks agreed too.

**Measured** on the search of part 2 alone, without reading the input or part 1:

| Region check | Time |
| --- | --- |
| Over cells, skipping checks with `mayHaveSplit` | about 1.80 s |
| Contracted, skipping checks with `mayHaveSplit` | about 0.19 s |
| Contracted, checking at every choice | about 0.25 s |

The contraction made the search about ten times faster.

**`mayHaveSplit` was removed.** On the contracted graph it still saved about 25%, but only
about 60 ms. It cost about 40 lines, a rule that needs an argument to trust, and the
`pending` flag threaded through `walk`. Without it, `walk` lost an argument, and the only
checks left are `neighboursPossible` and `reachable`. `neighbourIndex` stayed, since the
construction of the graph uses it.

With the contracted graph, day 9 runs in about 0.37 s, for both parts and their parsing,
with the same answers.

### The times, in order

| Step | Day 9 |
| --- | --- |
| Walk with no checks | had not finished after 120 s |
| `neighboursPossible` | had not finished after 120 s |
| `reachable` over `Pos` | about 23 s |
| Flat `Nat` indices | about 4.2 s |
| `mayHaveSplit` | about 3.1 s |
| Without the pair in the loop, inlined `opensTo`, `ByteArray` | about 2.0 s |
| Contracted chains, `mayHaveSplit` removed | about 0.37 s |

The articulation rule on the contracted graph, tried after this table, made the search of
part 2 four times slower, and was not adopted.

### Bottlenecks one cell wide, again: Tarjan on the contracted graph

With the contracted graph, the articulation rule measured earlier deserved a second look:
`reachable` had become ten times cheaper, and Tarjan's search might too. One iterative
Tarjan search over the contracted graph can replace `reachable`, since it can add the
weights it reaches as well as find the fatal bottlenecks.

The rule still holds with chains as nodes. A chain has at most two neighbours, the damaged
cells its ends point at, and the loop goes through it once, from one end to the other. If
removing a chain leaves a part with neither `front` nor `start`, the loop cannot enter that
part and leave it again, as with a single cell.

Measured in a prototype outside the repo, over three runs:

| | Contracted `reachable` (the repo's) | Contracted Tarjan |
| --- | --- | --- |
| Search of part 2 | 276 to 278 ms | 1,130 to 1,187 ms |
| Accepted choices | 3,537 | 2,006 |
| Undone after walking on | 1,684 | 153 |
| One check over the whole board | about 123 µs | about 1,001 µs |

Both found the same repair. The pruning matched the earlier measurement over cells exactly:
2,006 accepted choices and 153 undone. But each check cost about eight times as much, and
there were not far fewer checks, since they still run on every shape that passes
`neighboursPossible`. The search was four times slower.

The prototype was not profiled. The suspicion is that it had the problems found earlier in
`reachable`: a `repeat` changing eight variables, a stack of pairs, and arrays of boxed
values for `disc`, `low` and `parent`. Even if it cost only 50% more than `reachable`, the
estimate was a gain of about 0.1 s at most. It was not pursued, and the day was left at
about 0.37 s.

## Part 2 without a search

### The claim

After day 9 was solved, the owner found a claim on the forums: part 2 needs no
backtracking. Part 1's approach, repeated scans with local deductions, is enough if a
disjoint set (union-find) also records which cells are already joined into one path, so
that two ends of the same path are never joined into a small loop.

That explained why the search had needed so much work. The search grows **a single path**
from one start, and can only close a loop by coming back to it, so a rule against small
loops never applies to it. The hundreds of path fragments that part 1 leaves on the board
took no active part: the region check only asked whether the cells left could still be
reached, not which fragments had to join which. The claim uses all of them at once, and
each forbidden join can force a cell, which joins fragments, which forbids more joins. It is
the "propagation after each choice" from "Not tried", with a stronger rule and no choices.

### The rules

The deduction tracks each connection between neighbouring cells: unknown, connected or not
connected. Then, for each cell with an unknown connection:

- **The local rule, over connections.** The shapes left are those that agree with every
  known connection and do not give a neighbour a third one. Every connection that all of
  them agree on is fixed, even when several shapes are left. Part 1 only fixed a cell when a
  single shape was left.
- **The loop rule.** A shape is ruled out if its new connections would join two cells that
  the union-find already has on the same path, unless that is the very last connection,
  closing a loop through every cell.

**Examples,** on the statement's boards, each checked by calling `step` on the links that
the board states, before any other deduction:

- **The local rule, as in part 1.** On the statement's first example as given, the top-left
  cell (0,0) is damaged. It has no neighbour above or to the left, so the only shape left is
  `F`, and both of its connections, right and down, are fixed. On the board after part 1,
  the local rule alone fixes nothing more.
- **The loop rule removes a shape.** On the board after part 1, shown in "The region check",
  the cell (1,1) is connected to the left, by the `L` at (0,1), and not up, since the `-` at
  (1,0) does not point down. The local rule leaves `-` and `7`. But (1,1) and (2,1) are
  already on the same path of six cells: (1,1), (0,1), (0,0), (1,0), (2,0), whose `7`
  points down, and (2,1). With `-`, (1,1) would connect to (2,1) and close that path into a
  loop of 6 cells, while the board has 34. So only `7` is left: down is fixed as connected,
  and right as not connected. That is the choice the search had to try and undo.
- **The same rule decides the region of the region check.** The cell (1,4) is connected to
  the left, to the chain `F`, `L`, `-`, `J` at the bottom left, whose other end points at
  (2,4). The local rule leaves `-` and `J`. `-` would join (1,4) and (2,4), already on the
  same path of six cells, so only `J` is left, and (1,4) connects up. The search needed a
  choice and a check to learn that. Here it is one step. The cell (4,1) works the same way:
  `L` would close the four cells at (4,0), (5,0), (4,1) and (5,1) into a loop.
- **Shapes left that agree.** On the large example after part 1, the cell (6,6) is not
  connected to the right, since the `|` at (7,6) does not point left. Rows 5 to 7:

  ```text
  F..JF-.F7|
  |F7#L..|||
  |||F...JLJ
  ```

  The local rule leaves `|`, `7` and `J`. `J` would join (6,5) and (5,6), which are on the
  same path of five cells: (6,5), the `-` at (5,5), the `F` at (4,5), the `L` at (4,6), and
  (5,6). So `J` is ruled out. `|` and `7` are both left, but both connect down, so down is
  fixed as connected. Up and left stay unknown.
- **The last connection.** With passes in reading order over the small board after part 1,
  the last connection is made at (2,3). Its only shape, `F`, joins it to (2,4), which is
  already on the same path. That would close a loop, but the path has all 34 cells and 33
  of the 34 connections are known, so it is the very last connection, and it is allowed.
  The worklist in the repo may take the cells in another order, and make another connection
  last.

Both rules hold for any repair. So every repair agrees with every deduction, and when the
deduction fixes every cell, that repair is **the only one**. That settles the uniqueness
assumption from the contract, which "Not tried" listed as unchecked. It is also a single
loop: every cell has two connections, and the only loop allowed to close is the full one.

The deduction is not complete in general: finding such a loop is NP-complete. A guard
checks that a 4 × 4 board of damaged cells, which has several repairs, makes `deduceGlobal`
give up rather than choose.

### The experiment

A first version in the scratch project, on the statement's examples and the input:

| Board | Local rule only | With the loop rule |
| --- | --- | --- |
| Statement's example | 17 damaged left, part 1's time | 0 left, a single loop, 662985 |
| Large example | 32 damaged left, part 1's time | 0 left, a single loop, 2663193 |
| Input | 1,853 damaged left, part 1's time | 0 left, a single loop, the accepted answer |

Two results:

- **Reasoning over connections adds nothing on its own.** Without the loop rule it stops at
  exactly the 1,853 cells and the time of part 1. That fits the argument in "Why four
  neighbours are enough": part 1's deduction was already complete for the local rule.
- **The loop rule is what finishes it.** With it, the deduction ends with no contradiction
  and no cell left.

### Why it is enough here

The data that explains it is the shape of what part 1 leaves undecided. The 1,853 damaged
cells form **237 pockets**, groups of damaged cells surrounded by known traces and
obstructions:

| Pocket size | Pockets |
| --- | --- |
| 4 | 119, all of them 2 × 2 squares |
| 6 to 9 | 56 |
| 10 to 19 | 50 |
| 20 to 44 | 12 |

| Path ends entering a pocket | 4 | 6 | 8 | 10 | 12 | 14 to 34 |
| --- | --- | --- | --- | --- | --- | --- |
| Pockets | 136 | 34 | 23 | 17 | 6 | 21 |

Over the whole deduction, 1,289 connections were fixed by the local rule alone, and 868 only
thanks to the loop rule. Without the worklist, it takes 10 full passes.

**The 2 × 2 pocket is the whole story in small.** Half the pockets are 2 × 2 squares with a
path entering each cell. Each cell needs one more connection, inside the square, so the
square is filled either with its two horizontal pairs or with its two vertical pairs. Every
cell has two shapes left, and the local rule can do nothing. But each pairing joins the four
path ends in a different way. Outside the pocket every cell is known, so the paths are
known, and if two of the ends belong to the same path, the pairing that joins them closes a
small loop. The union-find sees that at once, and the other pairing is forced.

The statement's boards have no 2 × 2 pocket, so this 4 × 4 board was made for the example.
An enumeration of the six loops through every cell of a 4 × 4 grid found two whose centre
square is filled by a pairing, and this is one of them. Part 1 deduces nothing on it. Its
damaged board on the left, and the repair the code finds on the right:

```text
F--7    F--7
L..J    L7FJ
F..7    FJL7
L--J    L--J
```

Positions are (column, row), from 0 at the top left. The top path, from the `L` at (0,1)
round to the `J` at (3,1), enters the square at (1,1) and (2,1). The bottom path enters it
at (1,2) and (2,2). At (1,1), the local rule leaves `-` and `7`. With `-`, (1,1) would
connect to (2,1), and the union-find already has both on one path of 8 cells: the six
known traces of the top path and the two cells they point at. That would close a loop of 8
cells on a board of 16, so `-` is ruled out, and `7` is left. The local rule does the rest
in the same pass: (2,1) becomes `F`, (1,2) `J`, and (2,2) `L`.

**The bigger pockets work the same way.** A pocket's possible fillings differ in which of
the ends entering it they join, and in how they route the paths inside it. The pockets are
thin, a few cells wide, so the routing is mostly forced by the local rule once the joins are
known. The input has a single repair, so every wrong set of joins must break the only global
rule, the single loop. A wrong join therefore makes a separate loop, and that loop is what
the union-find detects.

The statement's large example, after part 1, has two pockets: one of 23 cells with 20 path
ends, and one of 9 cells with 8 path ends, in columns 0 to 2 of rows 2 to 5:

```text
F7F-.....7
|||F..|L..
..||FJL-..
...LJF-..J
L..7#L..-7
F..JF-.F7|
|F7#L..|||
|||F...JLJ
||||..---7
LJLJL----J
```

In a trace of full passes in reading order, the loop rule decides the 9-cell pocket at
three cells, and the local rule does the rest:

- At (0,2), `L` would join (0,2) to (1,2), which are on one path of 6 cells, through the
  `F7` at the top left. So (0,2) is `|`.
- At (1,3), `|` would join (1,3) to (1,4), on one path of 10 cells. So (1,3) is `L`.
- At (2,4), `F` would join (2,4) to (2,5), on one path of 4 cells, through the `7` and the
  `J` to their right. So (2,4) is `-`.

The local rule fixes the other cells: (1,2) and (0,3) can only be `|`, (2,3) only `J`, and
(1,5) only `-`.

**The condition: some pocket can always be decided.** A wrong join is only visible if its
loop runs through cells already decided. If it runs through a second pocket that is still
undecided, it shows only after that pocket is decided. So the deduction finishes as long as,
at every moment, some pocket has wrong joins that close a loop through what is already
known. It would get stuck on a cycle: two pockets, each wrong only in combination with how
the other is filled. The 10 full passes show that decisions do depend on each other, in
waves, but on this input there is never such a cycle.

Two cells of the large example show a wrong join that only became visible through cells
decided earlier:

- **(1,3), in the same pass.** Its path of 10 cells was not on the board that part 1 left.
  It runs from (1,3) up through (1,2), round the `F7` at the top left, and down through
  (0,2) and (0,3) to the `L` at (0,4), which points at (1,4). Two of its connections, down
  from (0,2) and down from (1,2), were fixed a few cells earlier in the same pass.
- **(8,1), one pass later.** At the start, it allows `-`, `7` and `J`. `-` would join
  (7,1) and (9,1), which are then still on different paths. In the first pass, the loop
  rule at (4,1) connects it up to (4,0). In the second, the local rule fills the top row
  from there: (4,0) becomes `7`, (5,0) `F`, (6,0) `7`, (7,0) `F` and (8,0) `-`. Now (7,1)
  and (9,1) are on one path of 6 cells through the top row, `-` would close it, and
  (8,1) becomes `7`.

Both examples depend on cells of the same pocket. Neither board shows a dependency between
two pockets, or a cycle of them: on both, two passes decide everything. Of the boards the
guards give `deduceGlobal`, the only one where it gives up is the 4 × 4 board of damaged
cells, which has several repairs, so it is not an example of a cycle either.

Why the input has that property was not checked. The likely reason is that the puzzle was
generated so that this kind of deduction solves it: removing traces only while the board
stays solvable by such rules is a common way to make puzzles with a unique answer. That is
an inference, not something measured.

### Performance, measured on the M4

The first version was correct but slower than the search, and two fixes from the profile
made it about ten times faster than the search:

| Part 2 on the input | Time |
| --- | --- |
| The search, commit `65c2aa2` | about 160 ms |
| Deduction, first version | about 230 ms |
| The same, updating arrays after destructuring | about 15 ms |
| With a worklist, written with `for` loops | 0.7 to 1 s |
| With a worklist, written as recursions | about 10 ms |
| In the repo: `deduceLocal`, then `deduceGlobal` | about 26 ms, 22 of them `deduceLocal` |
| In the repo: `deduceGlobal` alone, from the input board | about 13.5 ms |
| `step` split into helpers | about 11.3 ms, against 13.6 ms in the same runs |
| `record` as a recursion | about 10.9 ms, against 11.2 ms in the same runs |

The whole program for day 9 went from between 0.16 and 0.20 s of CPU to between 0.04 and
0.06 s. To compare the two computers, the search of commit `65c2aa2` was timed again on the
M4, over 20 runs. Alone, after `deduceLocal`, it took about 135 ms, against about 0.25 s on
the other computer (see "Contracting the chains"). With parsing and both parts it took
about 180 ms, against about 0.37 s. So the M4 is roughly twice as fast. The older times
come from other runs, measured in their own way, so the factor is only a rough one.

**First fix: `{ s with … }` copied the arrays.** `sample` showed about 90% of the time in
`lean_copy_expand_array` and in freeing. The updates were written
`{ s with edge := s.edge.set! … }`. During the `set!`, `s` still holds the array, so it is
shared, and the whole array is copied. Destructuring the structure first, with
`let { edge, parent, … } := s`, and building a new one gives each array a single owner.
That alone went from 230 ms to 15 ms.

**Second fix: a `for` held a second reference.** The worklist only rechecks a cell when one
of its connections changes. Written with `for` loops, it was 70 times slower than without
it. The profile pointed at `connect` again, and the IR showed an `inc` on the state just
before each call to `step`. The loop changed the state, the stack and a counter, and had an
early `return`, so Lean carried them in a tuple, and the tuple still held the state when
`step` received it. Rewriting the loops as recursive functions, `drain`, `fullPass` and
`settle`, that take the state as an argument removed the copies.

**The worklist still needs full passes.** For the local rule, a change only affects the
cell's neighbours. The loop rule can change what a cell far away may do, when two paths
merge. So when the worklist is empty, a full pass checks every undecided cell and refills
it. On the input that takes 17,429 checks of a cell and 3 full passes. The gain over full
passes alone was smaller than expected, 15 ms to 10 ms: most of the time is now in `step`
itself.

### Splitting `step` into helpers

`step` is the function that the worklist and the full passes call on each undecided cell. It
was first written as one function of about 50 lines, with three jobs mixed in its loops:
filter the six shapes by what is known around the cell, rule out the shapes that close a
loop too early, and record the connections that the remaining shapes agree on. The owner
asked whether it could be split into functions that can be described and understood on
their own. It was split into five, each with a contract that does not mention the others:

- **`newNeighbours c l i a b : Option (Array Nat)`.** Whether the shape that connects
  directions `a` and `b` fits cell `i`, looking only at the cell and its neighbours. It
  fails if the shape wants a connection known to be absent, leaves out one known to be
  present, points off the board or into an obstruction, or gives a neighbour a third
  connection. Otherwise it returns the neighbours that the shape would newly connect, an
  empty array if all its connections are already known. It is the local rule.
- **`closesEarly c l i fresh : Bool`.** Whether connecting cell `i` to the cells in `fresh`
  would join two cells that the union-find already has on the same path, unless that is
  the very last connection, the one that closes the loop through all `total` cells. It
  only reads the union-find and the counters in `Links`, not the state of any connection.
  It is the loop rule.
- **`allowedShapes c l i : Array (Nat × Nat)`.** The shapes, as pairs of directions, that
  pass both rules. A shape with no new connection cannot close a loop, so `closesEarly` is
  only asked about the others. It is a `filterMap` over `shapeDirs`.
- **`forced options d : Option Bool`.** What the allowed shapes say about direction `d`:
  `some true` if all of them use it, `some false` if none does, `none` if they disagree. It
  does not see the board at all, only the list of shapes, so it is the easiest to test on
  its own.
- **`record c l i options : Links × Array Nat`.** For each unknown connection of cell `i`
  with a neighbour, asks `forced` and records the answer with `Links.connect` or
  `Links.disconnect`. It returns the new links and the neighbours across the connections
  it fixed.

`step` itself is now two lines: compute `allowedShapes`, fail if it is empty, otherwise
`record`. The first three helpers only read `l`, so passing it to them costs no copy. Only
`record` updates it.

**One value of the result disappeared.** The old `step` returned `Links × Bool × Array Nat`,
with a flag that said whether anything changed. Reading the code showed that the flag was set
in exactly the two places where a neighbour was pushed to `touched`, so it always equalled
`!touched.isEmpty`. `step` now returns `Option (Links × Array Nat)`, and `drain` and
`fullPass` test `touched.isEmpty`.

**The split was measured before it entered the repo,** since the first split of day 12's
`combine` had been 28% slower. A copy of the file with the new `step` was built in the
scratch project, so all the guards of day 9 ran on it. Two executables then timed one
compiled call of `part2` each on the input, the current version and the split one,
alternating over 40 runs of each, parsing excluded:

| Version | Median | Minimum | 25th to 75th percentile |
| --- | --- | --- | --- |
| One `step` | 13.6 ms | 13.1 ms | 13.4 to 14.4 ms |
| `step` split into helpers | 11.3 ms | 10.9 ms | 11.1 to 12.0 ms |

Both gave the same answer. The split version is about 17% faster, the opposite of day 12.

**Where the gain came from.** Two causes were possible: the old loop over the directions
marked a failed shape with `ok := false` and went on with the remaining directions, while
`newNeighbours` leaves with `return none` at the first failure; and the old loop carried
`ok` and `fresh` together in a pair. The IR of both, printed with `trace.compiler.ir.result`
on a copy of the whole file, rules out the second:

- **Old loop:** every failure jumps back to the top of the loop, so each shape always goes
  through the four directions.
- **`newNeighbours`:** every failure ends in a `ret`, which leaves the loop.
- **Both** build a new pair on every direction: `(ok, fresh)` in the old one, and the
  marker of the early return with `fresh` in the new one. The pairs are not the difference.

To isolate the early exit, the old `step` got a single change, a `break` after each
`ok := false`, and the three versions were timed in alternation, 40 runs each. That run was
slower overall than the one above, so only its differences are comparable:

| Version | Median | 25th to 75th percentile |
| --- | --- | --- |
| One `step` | 14.92 ms | 14.85 to 15.03 ms |
| One `step`, with `break` after each `ok := false` | 12.71 ms | 12.65 to 12.78 ms |
| `step` split into helpers | 12.60 ms | 12.51 to 12.69 ms |

The `break` alone gives 2.21 ms of the 2.32 ms. The remaining 0.11 ms is within the noise,
since the middle halves of the last two rows overlap, so `filterMap` in place of the outer
loop, and the rest of the split, cost nothing and gain nothing measurable.

A counter in copies of both versions gave the work saved on the input. Both try 104,574
shapes, 6 for each of the 17,429 checks of a cell. The old loop checks 418,296 directions,
4 per shape. With the early exit it checks 279,754, 2.68 per shape, a third fewer. How the
2.2 ms divides between the reads of the state and the lookups of neighbours that were
skipped was not measured.

**`record` as a recursion.** The first split kept `record` as a `for` that changes two `mut`
variables, `l` and `touched`. That is the pattern that once made the worklist 70 times
slower, so it was rewritten as a recursion over the four directions, which takes `d`, `l`
and `touched` as arguments, and timed the same way against the `for`:

| `record` written as | Median | Minimum | 25th to 75th percentile |
| --- | --- | --- | --- |
| `for` with `mut l` and `mut touched` | 11.17 ms | 10.90 ms | 11.08 to 11.30 ms |
| Recursion over `d` | 10.87 ms | 10.50 ms | 10.78 to 10.95 ms |

Both gave the same answer, and the middle halves of the runs do not overlap. The gain is
about 3%, far from the worklist's factor of 70. The IR of both versions, printed with
`trace.compiler.ir.result` on a copy of the whole file, shows why:

- **The `for` did not copy `l`.** It carries `l` and `touched` in a pair, but on each
  direction it checks that the pair is unique, takes `l` out of it and frees the pair before
  calling `connect`. So `connect` gets `l` with a single owner and updates its arrays in
  place. In the worklist, the `inc` came before the call, and here it does not.
- **It builds a pair for each direction.** The IR of the `for` has seven places that build
  a `Prod.mk`, one per path through the loop body. The recursion passes `l` and `touched`
  as separate arguments and builds a single pair, at the end. That is the likely source
  of the 3%, inferred from the IR, not measured on its own.

The recursion went into the repo. It costs two more arguments and a `termination_by`, and
`step` calls it as `record c i options 0 l #[]`.

### In the repo

`deduceGlobal` keeps its contract and its guards, and replaced `Search`, `RegionGraph`,
`reachable`, `walk`, `neighboursPossible` and `directionTo`. `Tile.opensTo` and
`neighbourIndex` stayed and are reused. The state is a `Links` structure: a `ByteArray` with
the state of each connection, and the union-find arrays. Two guards of our own were added:
the 4 × 4 board with several repairs, where it must give up, and a 2 × 3 board, whose only
repair is its border.

`part2` first ran `deduceLocal`, which was then most of its time. `deduceGlobal` does
everything `deduceLocal` does, so it now starts from the input board directly: part 2 went
from about 26 ms to about 13.5 ms over seven runs, the first of which, at 28 ms, included the
warm-up. `deduceLocal` is still part 1, and its guards are unchanged.

## A side question: corners in a loop

The owner asked whether the number of corners in a loop is always a multiple of four, and
whether each kind appears equally often. Neither holds, as the counts show:

| Board | `F` | `7` | `L` | `J` | Corners |
| --- | --- | --- | --- | --- | --- |
| `smallPart1` | 1 | 1 | 1 | 1 | 4 |
| `sampleRepairedPart2` | 7 | 7 | 7 | 7 | 28 |
| `largeRepairedPart2` | 12 | 13 | 13 | 12 | 50 |
| The input, repaired | 2,996 | 3,009 | 3,009 | 2,996 | 12,010 |

What is true:

- **The number of corners is even,** since horizontal and vertical runs alternate.
- **`#F = #J` and `#7 = #L`, always.**
  - Each horizontal run starts at an `F` or `L` and ends at a `7` or `J`, so
    `#F + #L = #7 + #J`.
  - Each vertical run starts at an `F` or `7` and ends at an `L` or `J`, so
    `#F + #7 = #L + #J`.
  - Subtracting gives `#L = #7`, and then `#F = #J`.

  The argument holds for any set of closed loops.
- **For a single simple loop, the turns one way minus the turns the other way is 4.** So
  there are `4 + 2 · (reflex corners)` corners. That is even, but not a multiple of 4. For
  `largeRepairedPart2`, this gives 23 reflex corners, derived from the formula, not
  counted.

None of this was used in the solution. Whether a partial version (per row or per column)
could prune the search was left as an open question.

## Checks

- **Parsing:** guards for tile conversion, round trips, sizes, unknown characters and
  ragged rows.
- **Part 1, piece by piece:** the position factor against the statement's bottom-right
  example, `printTime` alone on the three complete boards, `deduceLocal` against the two
  deduced boards of the statement, and `part1` on all examples.
- **Part 2, piece by piece:** `printTime` on the repaired boards, `isSingleLoop` on positive
  and negative boards, `deduceGlobal` against the two repaired boards of the statement,
  `isSingleLoop` on what `deduceGlobal` returns for the two examples (added when the check
  left `part2`), and `part2` on all examples, including already-complete boards.
- **On the input:** `isSingleLoop` accepted the repaired board with every version of the
  search, while `part2` ran it, and `Tests.lean` checks both answers. The check was removed
  from `part2` at the end. Removing it left the program's CPU time at 0.35 to 0.36 s, so
  its cost was below what three runs can tell apart. Now two guards apply it to what
  `deduceGlobal` returns for the examples, and the real input is only checked through its
  answer.
- **Every optimization** was checked to keep the same search: the same shapes tried and the
  same rejections, not only the same answer.

## Not tried

- **Incremental connectivity.** Each check still recomputes connectivity from scratch, now
  over at most 2,643 nodes, while only a few change between checks. A structure that keeps
  the regions between checks could remove most of what is left. The deduction that replaced
  the search keeps a union-find of the paths, updated with each connection, which is a form
  of this idea.
- **Optimizing the articulation rule on the contracted graph.** The rule pruned 91% of the
  undone choices. It was tried on the contracted graph in "Bottlenecks one cell wide,
  again", where the search was four times slower, and not adopted. Profiling and optimizing
  that prototype was not tried.
- **More compact arrays.** After the profile, the search over cells cost about 59 ns per
  cell. `onPath` is still an `Array Bool`, and the cells are boxed tiles. Moving both to
  `ByteArray`s would change `Search` and the board, and its gain was not measured, neither
  over cells nor on the contracted graph.
- **Searching from each group at once.** When `mayHaveSplit` could not tell, it knew the
  groups around the cell. Searches started from each group, advanced in turns, would stop
  at the size of the smaller part if the region was split, or as soon as two of them met.
  It lost its purpose when `mayHaveSplit` was removed.
- **Chains in `mayHaveSplit`.** Two sides of the ring on the same chain, or on chains whose
  ends meet nearby, could have counted as joined, so that it could not tell less often. It
  also lost its purpose when `mayHaveSplit` was removed.
- **Another order of choices.** The search decides cells in the order the walk meets them.
  Deciding the most constrained cell first, anywhere on the board, was not tried.
- **Propagation after each choice.** Running the local deduction after each choice, with an
  undo log for everything it sets, was not tried. Later, with the loop rule added, propagation
  turned out to need no choices at all: see "Part 2 without a search".
- **The corner counts** as a constraint during the search.
- **Checking uniqueness.** The search stops at the first repair. Continuing to look for a
  second one would confirm the assumption, at the cost of exploring the whole tree. The
  deduction that replaced the search settles it: it fixes every cell, so the repair is unique.
- **An explicit stack.** It was not needed: the recursion, about 19,016 levels deep, did
  not overflow in compiled code. The interpreter, which runs the guards, was only tested on
  the small examples.

## What carries over

- **Write the contract of each piece before the code.** What `deduce` returns and when,
  what `deduceGlobal` receives, and what "done" means. Each decision was a sentence first,
  and each sentence became a guard.
- **Keep the examples as tests of the parts, not only of the total.** Comparing whole boards
  with the statement's pictures tells which cell is wrong, not just that the total is off.
- **Prefer a rule to a table.** 6,561 cases, or even 81, are harder to get right than one
  filter over six shapes, and a catch-all hides what was forgotten.
- **Intersect the right objects.** Over directions, "required" and "forbidden" need two
  sets. Over shapes, one filter carries both.
- **When a search does not finish, measure before adding ideas.** Where failures happen,
  and how far from the choice that caused them, pointed to each check in turn. The chain
  idea was estimated before it was built, then measured, and dropped for 4%.
- **An idea that does not help one bottleneck may fit the next.** Chains saved nothing on
  the walk, where the cost was in the choices. Once the cost moved to the region check, the
  same chains made it ten times cheaper.
- **Shrink the graph before speeding up the search.** Tuning the search over cells gained
  39%. Contracting the parts with nothing to decide gained a factor of ten.
- **An invariant can justify a structure that is never updated.** The contracted graph is
  built once. It stays valid because the check only runs when every chain is entirely on or
  off the path, with one exception, the start, handled by cutting its chain.
- **Classify failures by kind.** Each check removed one kind and revealed the next.
- **Watch for state that must stay unique.** Backtracking that keeps old boards copies the
  array on every write. An undo log in `StateM` keeps one board for the whole search.
- **Know what to undo and what not.** The board and the path marks are undone by hand. The
  `pending` flag, while it existed, was an argument, so it needed no undo at all.
- **Once pruning works, the cost moves to the checks.** After the region check, the search
  barely went wrong, and all the gains came from making the check cheaper or rarer. A rule
  that prunes 91% of what is left was not worth its cost.
- **A local test can be conservative.** `mayHaveSplit` either said "certainly not" or "I
  cannot tell", and the full check decided the rest. It was never wrong, only sometimes
  useless.
- **Remove an optimization when it stops paying for itself.** After the contraction,
  `mayHaveSplit` saved 60 ms for 40 lines and an argument to trust.
- **Profile before guessing at constant factors.** The only suspect named before the profile,
  an `Option` per neighbour, was wrong. `sample` and the IR found the real causes in two
  steps.
- **A `for` that changes two variables carries them in a pair.** Rewriting the loop so that
  it changes only one removed most of its cost.
- **Use all the partial structure, not only the part being extended.** The search grew one
  path and ignored the fragments that part 1 left. A rule over all of them, "never join two
  ends of the same path", removed the need for choices.
- **Ask why a deduction is enough.** Here the undecided cells form small, thin pockets, and a
  wrong way to fill one always closes a separate loop. Measuring the pockets explained it.
- **A solver that only deduces proves uniqueness for free.** When it finishes, no other answer
  exists.
- **Splitting a function can make it faster, not only slower.** Day 12's split cost 28%;
  day 9's gained 17%. The gain came from the early exit, not from the split: a helper
  leaves with `return` as soon as it knows the answer, where a flag in a shared loop kept
  going, and a `break` in the old loop gave almost the same time. Either way, only timing
  tells, and only an experiment that changes one thing tells why.
- **A `for` with two `mut` variables does not always copy.** Its pair can cost a little,
  as in `record`, or a lot, as in the worklist. The IR tells which: an `inc` before the call
  that updates the value means a copy, and a `Prod.mk` per iteration only means an
  allocation.
- **A flag that always goes with a non-empty array is the array.** `changed` in `step` was
  `!touched.isEmpty` in disguise.
- **Check both kinds of hidden copies.** `{ s with f := s.f.set! … }` copies the array, and so
  does passing a value that a `for` loop still keeps in its tuple. `sample` shows the copies,
  and the IR shows the `inc` that causes them.
