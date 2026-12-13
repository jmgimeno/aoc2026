# Day 12: describing rooms by their doors, level by level

The workshop is built from room types. Each type has two diagrams. One is a map of room
names, used in recursive mode: the room becomes a grid of other rooms. The other is a map of
walls and empty tiles, used in mundane mode. The workshop starts as room `T` in recursive
mode. After eight recursive expansions, every room is deployed in mundane mode. The puzzle
asks for the fewest steps from the leftmost column to the rightmost one. Day 12 is the last
puzzle, and it has no part 2.

Everything below was done in one session. Timings are compiled code on an Intel i7-8700,
unless they say otherwise. Several measurements were made with Python scripts and Lean
programs in a scratch directory. They are not in the repo.

## The input

The input has 36 room types, including `T`. Every diagram is 19 × 19, both the map of
names and the map of tiles. Every name used in a map of names is defined. The example has 4
room types, of size 5 × 5.

**Every mundane room of the input has exactly one opening on each side, at its centre**
(position 9 of 0 to 18). The statement promises one opening per side. That they are all at
the centre means that two neighbouring rooms always have facing doors. The example's
openings are also at the centre, position 2 of 0 to 4.

The doors of a room are not always connected inside it. Counting, from the north door, how
many of the four doors can be reached, the north door included:

| Doors reached from the north door | Rooms in the input | Rooms in the example |
| --- | --- | --- |
| 4 | 3 | 1 |
| 3 | 9 | 0 |
| 2 | 9 | 2 |
| 1 | 15 | 1 |

These were checked with a Python script, before any Lean code was written for them.

## Representation and parser

- **`Tile`** is `wall` (`#`) or `empty` (`.`), with `ofChar?`, `toChar`, `ToString`, and
  `Tile.parse`, which fails with a message on an unknown character.
- **`Room`** is `{ name : Char, recursive : Grid Char, mundane : Grid Tile }`. The two
  fields are named after the statement's two modes.
- **`Schematic`** is `{ rooms : Std.HashMap Char Room }`. A map, because building a room
  needs to look up its children by name.

The input is a sequence of rooms. Each one is a header `Room "T":`, a map of names and a map
of tiles, separated by blank lines, so it is three groups of lines:

- `groupsOf` splits the input at blank lines. Its code is the same as day 10's grouping,
  which now exists in two places.
- `parseHeader` matches the header as a list of characters,
  `['R', 'o', 'o', 'm', ' ', '"', c, '"', ':']`, and returns `c`. This pattern match was
  simpler than cutting the string with `startsWith`, `drop` and slices.
- `parseSquare` reads a grid with `Grid.parse id`, rejects one that is not square, and
  converts the cells with `mapM` in `Except`, as on days 9 and 10.
- `Schematic.parse` reads the rooms three groups at a time. An error names the room it comes
  from. It rejects a name defined twice, a name used but not defined, and a schematic
  without room `T`.

It does not check that all rooms have the same size, or that each mundane room has one
opening per side. The statement does not promise the first. Both hold in the input, and the
code relies on the first, as explained below.

The guards check that the sample has 4 rooms, and that room `T`'s two maps print back as in
the statement. They also check that a small valid schematic is accepted, and that six
variants of it are rejected: no `T`, an undefined name, a map that is not square, an
unknown tile, a malformed header, and a room defined twice.

## Expanding the map is out of the question

Both of us took it for granted that expanding the map and then searching it could not work,
even for the example. The numbers:

- **The example:** room `T`'s map has 5 names per side. Each expansion multiplies the side
  by 5, and the mundane deployment multiplies it by 5 once more. After eight expansions the
  map is 9,765,625 × 9,765,625 tiles, about 9.5 × 10¹³ cells. That is 12 TB at one bit per
  cell, and more than a day for a single pass at a billion cells per second. The answer
  itself, 19,472,200 steps, is a path of 2 × 10⁷ tiles.
- **The input:** the side is multiplied by 19 instead of 5, so the map is 19¹⁰ ≈ 6.1 × 10¹²
  tiles per side, and about 3.8 × 10²⁵ cells.

So the answer had to come from the structure of the schematic.

## The idea: a room is its doors and the distances between them

The owner's observation was that each mundane room has one door per side. A path only
crosses a room through its doors, so for the search a room can be summarised by its doors
and the fewest steps between each pair of them. The tiles inside no longer matter.

Two facts from the input shaped it:

- **The doors face each other**, since they are all at the centre of their side.
- **Not every pair of doors is connected.** The owner chose `Option Nat` for the distances:
  `some d` if there is a path, `none` if not. Combining such distances needs an addition and
  a minimum that handle `none`, as with `Option<u64>` in Rust.

The owner's second step was the key one. A room in recursive mode, once expanded, has more
doors on each side, but it can be described the same way: by its doors and the distances
between them. Those distances can be computed from the descriptions of the rooms inside
it. That turns the eight expansions into eight levels of descriptions, each built from the
level below.

### Four questions

Four questions decided whether the idea would work:

1. **How many doors per side?** A mundane room, level 0, has one door per side. In the
   input, a room at level `k` is 19ᵏ mundane rooms per side, so it has 19ᵏ doors per side.
   The workshop is level 9, with 19⁹ ≈ 3.2 × 10¹¹ doors per side, and the number of
   distances is the square of the number of doors. (In the conversation this was first
   given as 19⁸, one level short.) The owner proposed dropping the doors that reach no
   other door of the block.

   This is safe. A path that enters a block must leave it through another of its doors,
   unless it ends there, and a path can only end at the workshop's border. So a door that
   reaches no other door can never be on a shortest path through the block. Whether it was
   enough was a question for the input.
2. **How many descriptions?** Two copies of the same room expanded the same number of times
   are identical, wherever they are in the map. The owner noted that the descriptions are
   shared: at most 36 rooms × 9 levels, 324 descriptions, each built once.
3. **How to combine.** Inside a block of 19 × 19 children, how do the distances between the
   block's border doors follow from the children's descriptions?
4. **Paths that leave a room.** A description holds distances measured inside its block.
   Could a shortest path between two of its doors go out into the neighbouring blocks and
   come back in? The owner was not sure.

Questions 3 and 4 have the same answer. Inside a block, form a graph:

- **The nodes** are the doors of all the children.
- **The edges** are the distances in each child's description, plus one step between two
  facing doors of neighbouring children.

A shortest-path search over that graph, such as Dijkstra, finds paths that go in and out of
the same child several times. So a path that leaves child `A` and comes back in is found
when `A`'s parent is built, and `A`'s description never needs to know about it. Paths that
leave the block itself are found one level up. At the top, the whole workshop, there is
nothing outside. Adding the children's distances along a fixed route would miss those
paths: the search must explore the whole graph.

The owner then asked whether that meant running Dijkstra each time a path enters a block,
instead of keeping a distance matrix. It does not. The descriptions are still distance
matrices. Dijkstra is how each matrix is built, once per room and level, from each border
door of the block. After that, a parent only reads its children's matrices, as edges of its
own graph.

### Measured first: the doors after one expansion

Before writing the combination, the doors were counted after one expansion, with a Python
script that built every room expanded once, tile by tile. In the input each such block is
361 × 361 tiles, with 76 border doors. In the example it is 25 × 25, with 20.

Doors that reach at least one other door of their block:

| Doors kept | Mundane, input | Expanded once, input | Mundane, example | Expanded once, example |
| --- | --- | --- | --- | --- |
| 0 | 3 | 3 | 1 | 1 |
| 2 | 18 | 18 | 0 | 1 |
| 3 | 12 | 12 | 0 | 0 |
| 4 | 3 | 3 | 3 | 2 |

In the input, **every room keeps, after one expansion, doors on exactly the same sides as
its mundane version**, and every door kept is at the centre of its side: position 180 of 0
to 360, the door of the middle child. Room `T` keeps 2 of its 76 doors. In the example the
doors kept are also at the centre, but only 3 of the 4 rooms keep the same sides. The
script took 4.9 s for the 36 rooms of the input.

So after one level a description needs at most 4 doors and their distances, not 76 doors.
Deeper levels could not be measured this way: level 2 is 6,859 × 6,859 tiles per room. They
were measured once the combination existed, below.

## Descriptions in the code

**Doors.** `Door` is `{ side : Side, offset : Nat }`: the side, and the position along it,
counted from the top or from the left. A tile position would also identify a door, but the
offset is what a parent needs: a child's door becomes the parent's door at offset
`child position × child size + offset`. `Door.pos` gives the tile of a door, given the
size of its block. An empty corner tile is on two sides, so it becomes two doors, 0 steps
apart. That models it with no special case. It cannot happen in the input, where all doors
are at the centre.

**The description.** `Description` is `{ size, doors, dist }`, where `dist[i][j]` is the
fewest steps from door `i` to door `j` inside the block, or `none`. `size` is kept because a
parent needs it to place its children's doors.

**Mundane rooms.** `Description.ofMundane`:

- `roomDoors` lists the empty border tiles, side by side.
- `stepsFrom` is a breadth-first search by layers from one tile, giving the steps to every
  tile. It updates a plain `Array` rather than using `Grid.set`, which updates with
  `{ g with cells := … }`, the pattern that CLAUDE.md warns copies the whole array.
- One search from each door fills the full matrix.
- `Description.prune` keeps the doors that reach at least one other door, and rebuilds the
  matrix with only those. It is shared with the combination.

The guards check two rooms of the example:

- **Room `T`** has four doors, one in the middle of each side. Its matrix was counted by
  hand on its 5 × 5 map before running the code, and the code agrees:

  | | N | E | S | W |
  | --- | --- | --- | --- | --- |
  | **N** | 0 | 4 | 6 | 8 |
  | **E** | 4 | 0 | 4 | 6 |
  | **S** | 6 | 4 | 0 | 4 |
  | **W** | 8 | 6 | 4 | 0 |

- **Room `9`** has every door closed off from the others, so it keeps none.

On the input, from a scratch copy: the doors kept per room match the Python measurement,
every door is at offset 9, every matrix is symmetric, and the largest distance in a mundane
room is 38 steps.

## Combining the children

`Description.combine names child` builds the description of a block whose children are the
rooms named in `names`, each described by `child`. It was first written as a single
function of about 45 lines. It was later split into small functions, described in "One
function per step" below. The method did not change.

**The graph:**

- **Numbering:** the doors of child `c` are the nodes `base[c]`, `base[c] + 1`, …, where
  `base` is a running sum of the children's door counts.
- **Inside a child:** an edge from door `i` to door `j` for every distance that is `some`.
- **Between children:** for the neighbours to the east and to the south, each door on the
  facing side is matched with the door at the same offset on the other side, with an edge of
  one step in both directions. The offsets match because all children have the same size.
- **The block's doors** are the doors of the border children on the outer sides, side by
  side, with offset `position × size + offset`.
- **The searches:** Dijkstra from each of the block's doors fills one row of its matrix,
  and `prune` drops the doors that reach no other door.

**Dijkstra.** Here the edges have different lengths, so a search by layers no longer works.
A bucket queue, as on day 10, would need an array as long as the distances, which reach
10¹⁵ at the top. `shortestFrom` uses `MaxHeap` from `Util`, with an entry `QueueEntry` whose
`Ord` is reversed, so the heap gives the fewest steps first. It skips stale entries, as on
day 10. The heap is moved out of its variable before `pop?`, to avoid the copy that
`heap.pop? | break` causes, measured on day 10 and recorded in CLAUDE.md.

**An assumption.** All children must have the same size. The docstring says so, and the
code does not check it. It holds in the input, where every room is 19 × 19, so every
description at a given level has the same size.

### The graph as numbers

`shortestFrom` knows nothing about rooms or doors. It works on a graph whose nodes are plain
numbers, and the `Block` functions are what translate doors into numbers and back. Its
signature first used `Nat` for three different things. The owner asked what each one was,
and the code now names the node numbers with an `abbrev`:

```lean
abbrev Node := Nat

def shortestFrom (adj : Array (Array (Node × Nat))) (source : Node) : Array (Option Nat)
```

An `abbrev` changes nothing at runtime: a `Node` is a `Nat`. It only says what the number
means. The pitfall in CLAUDE.md about dot notation through an `abbrev` does not apply,
since nothing calls a method on a `Node`. A structure `Edge` with fields `to` and `steps`
was the other option considered. It would have replaced the pairs, at the cost of one more
type.

**Nodes.** Each door of each child of the block is one node, numbered from 0. The children
are taken row by row, and the doors of each child in the order of its description. `base`
is the running sum of the children's door counts, so the doors of child `c` are the nodes
`base[c]` to `base[c] + doors − 1`, and node `base[c] + i` is door `i` of child `c`. A
child with no doors takes no numbers: its `base` equals the next child's.

**`adj`**, the adjacency lists:

- The outer index is a node: `adj[n]` holds the edges that leave node `n`.
- Each edge is a pair `(to, steps)`. `to` is the node it reaches. `steps` is either the
  child's own distance between two of its doors, or 1 for the crossing between facing doors
  of neighbouring children. Crossings are added in both directions, distances inside a
  child in every direction where they are `some`.

**`source`** is the node a search starts from. `combine` calls `shortestFrom` once for each
door on the block's border, with the node it recorded for that door.

**The result** is indexed by node, like `adj`: `best[n]` is the fewest steps from `source`
to node `n`, or `none`. `combine` reads it only at the nodes of the border doors, to fill
one row of the block's matrix.

**An example: room `T` of the sample at level 1.** Its map of names, row by row, is
`9 2 t t 9 / 2 9 2 9 t / T T t 2 T / t t t 2 9 / 9 9 t 9 t`. At level 0, rooms `T`, `t`
and `2` have four doors each, in the order north, east, south, west, and room `9` has none.
So:

- The doors per child are `0 4 4 4 0 / 4 0 4 0 4 / 4 4 4 4 4 / 4 4 4 4 0 / 0 0 4 0 4`, 68
  nodes in all.
- `base` is `0 0 4 8 12 / 12 16 16 20 20 / 24 28 32 36 40 / 44 48 52 56 60 /
  60 60 60 64 64`. The first child, a `9`, takes no numbers, so the second child, a `2`,
  has the nodes 0 to 3: 0 is its north door, 1 its east door, 2 its south door and 3 its
  west door. The third child, a `t`, has the nodes 4 to 7.
- Inside room `2`, north and west are 4 steps apart, and so are east and south. The other
  pairs are not connected. So `adj[0]` holds `(3, 4)`, and `adj[1]` holds `(2, 4)`.
- The east door of that `2` faces the west door of the `t` to its right, node 7. So `adj[1]`
  also holds `(7, 1)`, and `adj[7]` holds `(1, 1)`. Below the `2` is a `9`, with no doors,
  so there is no edge to the south.
- On the west side of the block, the third row starts with a `T`, child 10, with `base`
  24. Its west door is node 27, and it becomes the block's door at offset `2 × 5 + 2 = 12`.
  On the east side, the third row ends with another `T`, child 14, whose east door is node
  41, also at offset 12.
- After the searches and the pruning, the block keeps two doors, west 12 and east 12, and
  the distance between them is 40: the statement's answer with no expansion.

### One function per step

After the solution was committed, the owner found `combine` too big, and asked whether it
could be split into smaller functions that describe what it does. It did five things one
after the other: numbering the doors, the edges inside the children, the edges between
neighbours, the block's doors, and the searches with the pruning.

The first four need the same data: the width in children, the children's size, their
descriptions and the numbering. So that data became a structure, and each step a function
on it:

```lean
structure Block where
  width : Nat                 -- children per side
  childSize : Nat             -- tiles per side of each child
  kids : Array Description    -- row by row
  base : Array Node           -- the doors of child `c` are `base[c]`, `base[c] + 1`, …
  nodes : Nat                 -- doors of all children
```

- **`Block.of`** builds it: the children's descriptions, and `base` and `nodes` from a fold
  that carries the running total.
- **`Block.innerEdges`** gives the edges inside the children, as triples
  `(from, to, steps)`.
- **`Block.facing`** appends the crossings between a child and one neighbour, given the
  two facing sides. **`Block.crossings`** calls it for each child with its neighbour to the
  east, `(east, west)`, and to the south, `(south, north)`, so each pair of neighbours is
  visited once.
- **`Block.graph`** turns all the triples into the adjacency lists that `shortestFrom`
  takes. Building the adjacency lists is now in one place, instead of spread over two
  loops.
- **`Block.border side`** gives the block's doors on one side, each with its node.

`combine` is now the summary of the method:

```lean
def Description.combine (names : Grid Char) (child : Char → Description) : Description :=
  let b := Block.of names child
  let adj := b.graph
  let all := #[Side.north, .east, .south, .west].flatMap b.border
  let allDist := all.map fun (_, from_) =>
    let best := shortestFrom adj from_
    all.map fun (_, to) => best[to]!
  Description.prune (b.width * b.childSize) (all.map (·.1)) allDist
```

The edges are now built as a list of triples first, and turned into adjacency lists
afterwards. The edges also end up in a different order in each list, which does not change
any distance.

**The first split was 28% slower.** The edge functions were first written with nested
`flatMap` and `filterMap`, for example one `flatMap` over the children, one over the doors
`i` and a `filterMap` over the doors `j`. Part 1, timed five times each in a scratch
project:

| Version | Part 1 |
| --- | --- |
| One function, loops | 100–101 ms |
| Split, nested `flatMap` | 128–129 ms |
| Split, loops pushing into one array | 100–103 ms |

Each `flatMap` builds a small array for every element and then joins them, which matches
the CLAUDE.md pitfall that array operations do not fuse. That explanation was not checked
with the profiler. Writing `innerEdges`, `facing` and `crossings` as loops that push into a
single array brought the time back. `facing` takes the array and appends to it, so that
`crossings` does not join small arrays either. The split was kept, with the loops.

The behaviour was checked again after the split: all the guards pass, including the
comparison with `sampleDeployed` and both answers of the statement. On the input, the
level-1 descriptions of all 36 rooms still equal the directly deployed maps, and the doors
per level are unchanged.

### Checking the combination

- **Against the statement.** `sampleDeployed`, the statement's 25 × 25 map, is room `T`
  with every room of its map deployed in mundane mode. A guard checks that the description
  of `T` combined from the four mundane descriptions equals the description computed tile by
  tile from that map: the same doors, and the same matrix.
- **Against the input.** In a scratch project, for all 36 rooms, the combined level-1
  description equals the one computed directly from the 361 × 361 deployed map. That took
  2.2 s, almost all of it the direct searches.

The scratch project could not import the repo's module at first: `lake` does not build a
module whose guards fail, and the two answer guards still failed. The check used a copy of
the file without them.

### The doors at every level

With the combination in place, the doors were counted at every level:

| Level | Input: rooms with 0 / 2 / 3 / 4 doors | Example: rooms with 0 / 2 / 3 / 4 doors |
| --- | --- | --- |
| 0 (mundane) | 3 / 18 / 12 / 3 | 1 / 0 / 0 / 3 |
| 1 to 9 | 3 / 18 / 12 / 3 | 1 / 1 / 0 / 2 |

**The number of doors never grows.** At every level, each room keeps at most 4 doors. In
the input the distribution is the same at every level. In the example it changes once, from
level 0 to level 1, and then stays. So question 1 was settled for the input: pruning keeps
every description at 4 doors or fewer.

The largest graph Dijkstra explores has 629 nodes in the input, out of a possible 361 × 4 =
1,444, and 76 in the example. Each level of descriptions for all 36 rooms takes about 12 ms.

### How many searches, and why four per block

The owner summarised the cost as: the shortest paths are computed for 8 levels times the
number of room types, each from every start to every end, and at the last level only from
one side to the other. Counting the searches on the input, with the repo's code in a scratch
project, made it precise:

| Level | What runs | Searches |
| --- | --- | --- |
| 0, mundane | 36 rooms, one search from each open border tile | 144 breadth-first |
| 1 to 8 | 36 combinations per level, one per room type | 144 Dijkstra per level, 1,152 in all |
| 9, the workshop | 1 combination, room `T` only | 4 Dijkstra |

That is 144 breadth-first searches and 1,156 Dijkstra searches in all. Three details differ
from the summary:

- **Level 0 uses breadth-first search, not Dijkstra.** In a mundane room every step costs
  1.
- **There are ten levels, and the last one is different.** `fewestSteps s 8` builds levels 0
  to 8 for all 36 rooms, and then combines only `T`, which is level 9.
- **Even at the last level, every border door is a start.** `combine` does not know that it
  is building the workshop: it fills the whole matrix, and `fewestSteps` then reads only the
  entries from west to east. Of the 4 searches at level 9, 1 starts on the west side.
  Skipping the other 3 would save 3 searches of 1,156.

The starts are the block's border doors before pruning, since pruning needs the searches'
results. Each search finds the distance to every node of the graph, up to 629, but only the
entries at the border doors are kept, to fill one row of the matrix.

**Why 144 per level.** It is 36 rooms × 4 searches, and every block of the input has exactly
4 border doors before pruning:

- At level 0, every mundane room has exactly one open tile per side.
- At levels 1 to 9, measured on every block: **each side has exactly one border door, and it
  comes from the middle child**, at position 9 of 0 to 18 along the side. On the top row of
  each block, only that middle child keeps a north door at all.

**Why one, and not 19.** The owner asked why, if each mundane room has one door per side and
a side of a block holds 19 of them, a block does not have 19 doors per side. Tile by tile,
it does: in a room expanded once, 361 × 361 tiles, there are 19 open tiles on each edge.
That is the 76 border doors the Python script counted in "Measured first". But a block's
graph is built from the descriptions of its children after pruning, and in 18 of those 19
children the door facing out was already dropped:

- At level 0, a door survives pruning only if it connects, inside its room, to another door
  of the room. In 15 of the 36 rooms the north door does not: its open tile leads into a
  dead-end pocket.
- The input places such rooms along the borders of every map of names. In room `T`'s top
  row, only the child at position 9 keeps a north door. The other 18 do not, the two `T`s in
  that row included:

  ```text
  T's top row:         2 T q H T c T r G S r G c G 2 H 2 m H
  keeps a north door:  . . . . . . . . . y . . . . . . . . .
  ```

- A Python script checked every room and every side: **in all 36 maps of names, along all 4
  sides, only the middle child keeps the door facing out.**
- At higher levels the same reasoning repeats. The children at level `k` already have at
  most one door per side, at the centre, and the maps are the same at every level, so each
  block at level `k + 1` again gets one border door per side, from its middle child.

So the input is built so that every block, at every level, looks from outside like a
mundane room: one usable door per side, at the centre. Pruning is what turns 19 open tiles
into 1 door, and it is safe for the reason given earlier: a path that enters a child through
a dead-end door could only leave through the same door, so it is never part of a shortest
path. The code does not assume any of this. With more doors per side it would still work,
only more slowly. The next section checks the example in the same way.

### The same counts on the example

The same programs, run on the statement's example, show that it is built differently. Its
pruning happens one level later, and it costs more searches per block.

**Doors per side.** At level 0 the four mundane rooms have exactly one open tile per side,
at offset 2, the centre. Pruning keeps the four doors of `T`, `t` and `2`, and drops all the
doors of `9`: none of them reaches another door inside the room. So in the example, unlike
the input, the children along a border keep the door facing out. Before pruning, a block's
side has one door for each child along it that is not a `9`:

| Room | North | East | South | West |
| --- | --- | --- | --- | --- |
| `2` | 1, 2 | 1, 2, 3 | 0, 2, 3 | 1, 2, 4 |
| `t` | 0, 2, 3 | 1, 2, 3 | 1, 2, 3 | 0, 2, 3 |
| `T` | 1, 2, 3 | 1, 2, 4 | 2, 4 | 1, 2, 3 |
| `9` | 1, 2, 3 | 1, 2, 4 | 1, 2, 4 | 1, 2, 3 |

The numbers are the positions of the children along the side, 0 to 4, and every door is at
offset 2 inside its child. The table is the same at levels 1 to 9. The doors that are not
from child 2 lead into dead ends inside the block, and pruning the block drops them. After
pruning, only doors of the middle child are left, at the centre of the side:

- `2` and `t` keep their four doors.
- `T` keeps only east and west. Its north and south doors survive at level 0, but not from
  level 1 on.
- `9` keeps none, at every level.

So the end result is the same as in the input: at most one door per side, at the centre.
What differs is where the extra doors go. In the input, the children drop them when they
are pruned at level 0. In the example, they survive in the children and are dropped when
the block is pruned.

**Searches.** A block runs one search per border door before pruning, so the example pays
for the doors it drops later:

| Level | What runs | Searches |
| --- | --- | --- |
| 0, mundane | 4 rooms, one search from each open border tile | 16 breadth-first |
| 1 to 8 | 4 combinations per level: 11 for `2`, 12 for `t`, 11 for `T`, 12 for `9` | 46 Dijkstra per level, 368 in all |
| 9, the workshop | 1 combination, room `T` only | 11 Dijkstra, 3 of them from the west side |

That is 16 breadth-first searches and 379 Dijkstra searches for `fewestSteps sample 8`, the
second guard. The first guard, with no expansion, runs the 16 breadth-first searches and the
11 Dijkstra searches of `T` at level 1.

Compared with the input:

- **More searches per block, on smaller graphs.** The example runs 11 or 12 searches per
  block where the input runs 4, although its blocks have 25 children and the input's have
  361. Its graphs have 62 to 76 nodes and 90 to 128 edges. The input's go up to 629 nodes.
- **`T`'s graph shrinks after level 1.** It has 68 nodes and 128 edges at level 1, the graph
  of "The graph as numbers", and 62 nodes and 90 edges from level 2 on. Each of the three
  `T` children has lost two doors.
- **Room `9` is combined for nothing.** Its description has no doors at any level, but
  `descriptions` still combines it at every level: 12 of the 46 searches per level, 96 of
  the 368. The code does not check whether a room is still useful, and on the example that
  does not matter.

The counts come from two programs in the scratch project, run on the repo's code: one
printed the border doors of every block before and after pruning, the other counted the
searches, the nodes and the edges.

## The answer: `fewestSteps`

`Schematic.descriptions k` gives the description of every room at level `k`. Level 0 is the
mundane rooms. Level `k + 1` combines each room's map of names with its children at level
`k`. It is a recursion on `k`, and each level is computed once from the level below.

`fewestSteps schematic expansions`:

- **The workshop** is room `T` at level `expansions + 1`. With no expansion, `T`'s map
  deployed once is level 1, the statement's 25 × 25 map. So the function takes the levels up
  to `expansions` and combines `T`'s map on top.
- **The crossing** is the smallest distance from a door on the west side to a door on the
  east side. Those doors are exactly the empty tiles of the leftmost and rightmost columns.
  A door pruned because it reaches no other door cannot be on a crossing, so pruning loses
  no answer.
- It panics if there is no `T`, which the parser already rules out, or if no path crosses
  the workshop.

The guards check both answers of the statement: 40 with no expansion, and 19,472,200 after
eight. The whole file compiles in 1.3 s.

### Each description is built once

The owner asked whether the information for a block is cached. For example, if room `T`
has several rooms `2` that must be expanded seven levels down, is each of them recomputed?

No. The cache is the level itself:

- `Schematic.descriptions k` returns a `Std.HashMap Char Description` with one entry per
  room type, 36 in the input.
- Level `k + 1` is built from level `k` alone. `childLevel`, the map of level `k`, is
  computed once, and then each of the 36 rooms is combined with it. (The variable was
  first called `below`. It was renamed because "below" could also mean the room to the
  south.)
- The `child` function that `combine` receives is `childLevel[·]!`, a lookup in that map.
  If `T`'s map has twenty `2`s, the twenty lookups return the same description of `2` at
  that level. `Block.of` builds an array of 361 references to shared descriptions, not 361
  copies.
- The recursion goes from `descriptions 9` down to `descriptions 0`, calling each level once,
  so it is linear in the number of levels. It is not a tree of calls, as a naive Fibonacci
  would be.

So the whole workshop costs 36 × 10 = 360 calls of `combine` or `ofMundane`, whatever the
number of copies of each room.

**What does repeat** is inside each `combine`: every copy of a child is a separate set of
nodes in the graph, because each copy sits at a different position and connects to
different neighbours. That is necessary. But it means reading each copy's matrix, not
recomputing it, and the graph never has more than 629 nodes.

**The timings agree.** Each level takes about 12 ms for all 36 rooms, and that does not
grow with depth. If every copy were recomputed, level 9 would mean about 361⁸ ≈ 3 × 10²⁰
calls of `combine`.

Two smaller points:

- **Every room is built at every level,** even one that `T` never uses. In the input this
  costs nothing extra: all 36 rooms are reachable from `T`, as a Python script checked.
- **Nothing is kept between calls of `fewestSteps`.** Each call rebuilds every level from 0,
  as "Not tried" notes. The program calls it once.

### Reading a child, and where `childLevel` is computed

The lookups of a child were first written `childLevel.getD · default`, in
`Schematic.descriptions` and in `fewestSteps`. The owner asked whether the `default` was
needed, since the key is always there. It is never used, for two reasons:

- the parser rejects a name used in a map of names but not defined;
- every level has an entry for all 36 rooms.

So both lookups are now `childLevel[·]!`, which states the invariant, as `best[robots]!`
does on day 10. It costs the same lookup. If the invariant were broken, `!` would print a
panic and then go on with the default description, as CLAUDE.md warns: the same result as
`getD`, but loud instead of silent. `Description` already derived `Inhabited`, which `!`
needs. The docstring of `descriptions` now gives the reason the key is always found.

The owner also noticed that `fewestSteps` computed `childLevel` before the `match` on room
`T`, although only the `some` branch uses it. It was moved into that branch, just before
its use. This changes nothing at runtime, since the parser guarantees that `T` exists and the
`none` branch never runs. Whether the compiler would have moved the `let` on its own was not
checked in the IR. The change is about the code saying what it means.

After both changes all guards pass, `lake test` passes, the program gives the same answer,
part 1 still takes 99–100 ms, and on the input the level-1 descriptions still equal the
directly deployed maps.

### The crossing at each level

| Expansions | Example | Ratio | Input | Ratio |
| --- | --- | --- | --- | --- |
| 0 | 40 | | 1,228 | |
| 1 | 222 | 5.55 | 36,570 | 29.78 |
| 2 | 1,168 | 5.26 | 1,112,302 | 30.42 |
| 3 | 6,006 | 5.14 | 33,901,004 | 30.48 |
| 4 | 30,520 | 5.08 | 1,031,969,084 | 30.44 |
| 5 | 154,062 | 5.05 | 31,411,337,164 | 30.44 |
| 6 | 774,688 | 5.03 | 956,086,929,780 | 30.44 |
| 7 | 3,886,566 | 5.02 | 29,100,827,052,060 | 30.44 |
| 8 | 19,472,200 | 5.01 | 885,753,094,264,864 | 30.44 |

Each expansion multiplies the width of the map by 5 in the example, and by 19 in the input.
In the example the crossing grows by a factor that tends to 5, so the path stays about twice
the width of the map. In the input it grows by about 30.44 per expansion, faster than the
width: the final path is about 145 times the width of the map. The paths wind more at every
level. The ratio settles after three expansions.

The answer, 885,753,094,264,864, does not overflow: `Nat` is arbitrary-precision, and it
still fits in a machine word, so it stays fast. Compiled, `fewestSteps` takes 99 ms, and the
whole program 0.11 s of CPU time. The site accepted the answer.

## Part 2

Day 12 is the last puzzle, and its "Part Two" is the end of the story, with no question.
`part2` returns the string `"no part 2 on the last day"` instead of `0`, which would have
looked like an answer. `Solution.of` accepts any type with `ToString`, so nothing else
changed. `Tests.lean` checks only part 1.

## Checks

- **The parser:** guards on the sample's rooms and maps, and on six malformed schematics.
- **Mundane descriptions:** room `T`'s matrix counted by hand, and room `9` with no doors.
  On the input, the doors kept agree with the Python script.
- **The combination:** on the sample, a guard against the statement's 25 × 25 map. On the
  input, all 36 rooms at level 1 against the deployed 361 × 361 maps.
- **The answer:** guards with 40 and 19,472,200, and a `check` in `Tests.lean` with the
  accepted answer.

## Not tried

- **Checking the combination at level 2 or deeper** against something independent. Only
  level 1 was compared with a direct search. Deeper levels rest on the same code being
  applied again.
- **Floyd–Warshall instead of Dijkstra.** With 629 nodes it would cost about 2.5 × 10⁸
  steps per block, against a few Dijkstra runs from at most 76 border doors. Not measured.
- **Reusing the levels between calls.** Each call of `fewestSteps` recomputes every level
  from 0. The guards call it twice, and the program once, so it did not matter.
- **Checking in the code that all children have the same size**, and that the doors of the
  input are at the centre. Both hold, and only the first is relied on.
- **Moving `groupsOf` to `Util`.** Days 10 and 12 have the same grouping code.

## What carries over

- **When a structure repeats itself, describe each piece by its interface.** A room is its
  doors and the distances between them. Its inside never matters again.
- **Shared descriptions make depth cheap.** Eight levels of expansion cost eight levels of
  36 descriptions, not 19¹⁶ rooms.
- **A summary built from children must be computed by a search, not by adding along a
  route.** Paths can go in and out of the same child, and the search over the children's
  doors finds them. Then each level only needs distances inside its own block.
- **Prune what cannot matter, then measure whether it was enough.** Dropping doors that
  reach no other door was safe by an argument, but only the input showed that it kept every
  description at 4 doors or fewer.
- **Check a combined summary against a direct computation where one is still possible.**
  Level 1 could still be deployed tile by tile, both on the example and on the input, and it
  agreed exactly.
- **Distances of different lengths need Dijkstra, and a bucket queue only works when they
  stay small.** Here the distances reached 10¹⁵, so the queue was `MaxHeap` with a reversed
  order, avoiding the copy on `pop?` found on day 10.
