# Day 10: one search per robot, then one search for all of them

Each region is a small maze of paths and crystals, with robots and shelters. Part 1 asks
for the fewest moves that put every robot in its own shelter, moving one robot at a time.
Part 2 asks the same in broadcast mode: each instruction goes to every robot at once, and
each robot moves if it can. The answer to both parts is the product over the regions.

Everything below was done in one session, and the timings were measured then. They are
compiled code on an Intel i7-8700 unless they say otherwise.

## The input

Five regions. The table gives counts only, not the regions themselves.

| Region | Size | Open tiles | Robots | Tiles per area |
|---|---|---|---|---|
| 1 | 33 × 9 | 124 | 4 | 31 |
| 2 | 73 × 7 | 204 | 12 | 17 |
| 3 | 41 × 9 | 155 | 5 | 31 |
| 4 | 49 × 17 | 381 | 3 | 127 |
| 5 | 97 × 49 | 2302 | 2 | 1151 |

An area is a connected set of open tiles. In every region the areas have the same size, and
together they cover all the open tiles.

## Representation

The idea was to use the `Grid` from `Util`, with a type for what a cell holds. The cells are
`Tile`: `path`, `crystal` or `shelter`. A robot is not a tile, since robots move: `@` is
read as a path, and its position goes into a separate array. So a region is
`{ grid : Grid Tile, robots : Array Pos }`, and the input is an array of regions.

The parser follows day 9:

- `Grid.parse` takes a function that cannot fail, so the characters are read first.
- The robots are found among the `@` cells with `findAll`.
- `mapM` in `Except` turns the characters into tiles, and rejects unknown ones.

The regions come from grouping the lines at the blank ones. An error names the region it
comes from.

## The property everything rests on

The first plan was to run a breadth-first search from each robot and add up the distances.
That only answers the puzzle if two assumptions hold:

1. Each robot can reach only one shelter, so no two robots compete for one.
2. No robot ever blocks another.

The owner saw the first in the examples. The second follows if the first is stated as
"every area holds exactly one robot and exactly one shelter": robots in different areas
never meet. That form matters. Saying only "each robot reaches one shelter" would not by
itself exclude two robots that share an area with two shelters, and whose paths cross.

The property was checked first with a short Python script, outside the repo:

- **The examples:** 10 areas, each with one robot and one shelter.
- **The input:** 26 areas, each with one robot and one shelter.

The first run on the examples found areas with a robot and no shelter. The cause was the
script, not the puzzle: the statement page marks robots and shelters with `<em>` tags, and
those had been copied with the text. Once the tags were removed, every area had one robot
and one shelter.

### Where the check lives

The question was whether the BFS of part 1 could check the property as it ran. It cannot:
it stops at the first shelter it reaches, so it never sees a second one. The check became
its own function, `Region.oneRobotOneShelterPerArea`. It does a flood fill (`Region.area`)
from each robot, and requires three things:

- one robot in each robot's area;
- one shelter in each robot's area;
- as many shelters as robots, so that no shelter sits in an area without a robot.

The owner decided to run it only in the guards and to keep it there, so it never runs when
solving. The guards apply it to the statement's example, and to three small hand-made
regions:

- two robots in one area: rejected;
- a robot without a shelter next to a shelter without a robot: rejected;
- one robot and one shelter: accepted.

A `#guard` cannot read files, so on the input it was run from a scratch copy of the file.
It held in all five regions. Nothing in the repo checks the input.

## Part 1: one BFS per robot

The solution has three layers, as the owner described:

- `part1` is the product of `fewestInstructions` over the regions.
- `fewestInstructions` is the sum of `stepsToShelter` over the robots.
- `stepsToShelter` is a breadth-first search.

The BFS goes one layer at a time: `frontier` holds the tiles at distance `steps`. No
distance can reach the number of cells, so a `for` over `[0:cells.size]` bounds the loop,
and the function needs no `partial`. If a robot reaches no shelter, `fewestInstructions`
panics instead of adding 0, a silent wrong answer that the guard on the property rules out.

The examples gave 28, 36 and 48. The input gave 52, 124, 72, 140 and 696 for the regions,
and the site accepted the product. The general BFS helper the owner wants to write
themselves is still not in `Util`. This BFS lives in the day's file.

## Part 2: broadcast mode

### Same structure, a different state

The owner's observation: the structure of part 1 carries over, and only the state and the
transitions change. One correction came up in the discussion. The middle layer, the sum
over the robots, disappears. One instruction moves every robot, so there is one search per
region, and each of its states holds all the robots.

- **State:** the positions of all robots, as an `Array Pos` in the order of `robots`. On
  4.35, `Hashable (Array Pos)` and `BEq (Array Pos)` are found automatically (checked with
  `#synth`), so it can be a key of `HashSet` and `HashMap` with no extra code.
- **Transitions:** four, one per direction. Each robot moves unless the next tile is a
  crystal. Thanks to the property, no robot ever has to check another robot.
- **Valid transitions:** the owner's rule was that at least one robot must move. In the code
  this needs no test: if nothing moves, the new state is the same one, which is already
  in `seen`.
- **Goal:** every robot on a shelter. A robot already in its shelter keeps obeying
  instructions, and the transitions already do that.

### Plain BFS: correct, and out of memory

The owner chose to write the simplest search first, and to switch to A* only if it was too
slow. The BFS works like part 1's, over the new states. It passed the four guards (21, 16,
34 and 11424), but those guards made the file take 7.6 s to compile, because `#guard` runs
in the interpreter.

On the input, the full program printed nothing in 2 minutes. Timing each region on its own,
from a scratch executable, showed why:

| Robots | Upper bound on states | BFS |
|---|---|---|
| 4 | 31⁴ = 923,521 | 31, in 1.2 s |
| 12 | 17¹² ≈ 5.8 × 10¹⁴ | stopped after 89 s, using 8.7 GB |
| 5 | 31⁵ ≈ 2.9 × 10⁷ | not reached |
| 3 | 127³ ≈ 2.0 × 10⁶ | not reached |
| 2 | 1151² ≈ 1.3 × 10⁶ | not reached |

The bound is the product of the sizes of the areas: every combination of positions. Not all
of them can be reached, but in the region with 12 robots enough of them can to fill memory.

### Choosing a heuristic

The owner proposed A* with a lower bound on the instructions left, built from one number
per robot: the distance from the robot to the shelter of its area. The flood fill already
gives each robot's shelter, so finding it costs nothing new. The choice went through four
steps:

1. **The sum of the distances:** the owner's first proposal. It can overestimate. In
   broadcast mode one instruction moves every robot, so the sum can drop by as much as the
   number of robots. Two robots, each one step to the left of its shelter, need one
   instruction, and the sum is 2. A* with a heuristic that overestimates can return a
   wrong answer.
2. **The sum divided by the number of robots:** also the owner's. It never overestimates:
   the average drops by at most 1 per instruction.
3. **The largest distance:** the owner noted it is tighter than the average. It never
   overestimates either, since the robot furthest from its shelter needs at least that
   many instructions. It is a whole number, so there was no rounding question.
4. **Which distance:** Manhattan distance or the distance through the maze. The maze
   distance is never smaller, so it is tighter, and it still never overestimates. Per state
   both cost one lookup per robot, from a table built once per region.

The heuristic is consistent as well: one instruction changes each robot's distance by at
most 1, so it changes the largest one by at most 1. A* with a consistent heuristic finds
the fewest instructions when a state is first taken from the queue.

### Measured first, in the scratch directory

Before writing it in the repo, the owner asked for a measurement. The scratch version of A*
counted how many states it took from the queue ("expanded") and how many it gave a
distance ("stored").

Two details of that version went into the repo unchanged:

- **The distance table:** one BFS from all the shelters at once fills a single table with
  the distance from each tile to the shelter of its area. Each tile is only reached from
  its own shelter, since the areas are separate.
- **The queue:** since `steps + bound` never decreases along a path, an array of buckets
  indexed by it, taken in order, does the work of a heap. That avoided writing a min-heap,
  which `Util` does not have yet. A `HashMap` keeps the fewest steps found for each state,
  and an entry taken from a bucket with more steps is skipped.

**On the examples,** BFS and A* both gave 21, 16 and 34. The states stored:

| Region | BFS | A*, maze distance |
|---|---|---|
| 1 | 2,496 | 155 |
| 2 | 8,168 | 331 |
| 3 | 25,673 | 2,575 |

**On the input,** A* with the maze distance finished every region:

| Robots | Answer | Heuristic at the start | Expanded | Stored | Time |
|---|---|---|---|---|---|
| 4 | 31 | 16 | 9,721 | 15,706 | 22 ms |
| 12 | 28 | 16 | 37,647 | 80,692 | 239 ms |
| 5 | 32 | 16 | 12,618 | 23,085 | 30 ms |
| 3 | 72 | 60 | 25,103 | 32,586 | 43 ms |
| 2 | 475 | 380 | 121,055 | 124,474 | 188 ms |

The first region agrees with the BFS (31, with 15,706 states stored instead of up to
923,521). The other four have no second method to compare with, so they rest on the
heuristic never overestimating.

### Manhattan distance, for comparison

The owner asked for the same measurement with Manhattan distance. It gave the same answers
in every region, and was much slower:

| Robots | Heuristic at the start (Manhattan / maze) | Expanded (Manhattan / maze) | Stored (Manhattan / maze) | Time (Manhattan / maze) |
|---|---|---|---|---|
| 4 | 12 / 16 | 85,013 / 9,721 | 116,200 / 15,706 | 226 ms / 22 ms |
| 12 | 8 / 16 | 5,572,009 / 37,647 | 9,998,718 / 80,692 | 44.9 s / 0.24 s |
| 5 | 12 / 16 | 350,125 / 12,618 | 527,490 / 23,085 | 1.5 s / 30 ms |
| 3 | 28 / 60 | 710,946 / 25,103 | 765,160 / 32,586 | 1.8 s / 43 ms |
| 2 | 92 / 380 | 911,652 / 121,055 | 916,560 / 124,474 | 1.6 s / 188 ms |

On the examples, Manhattan distance expanded 952, 691 and 15,535 states, against 102, 197
and 1,580 with the maze distance.

Both cost the same per state, so the whole difference comes from how tight the bound is. In
the region with 12 robots, the Manhattan bound starts at 8, the maze bound at 16, and the
answer is 28. The maze bound expands 150 times fewer states and takes 190 times less time.
In the region with 2 robots, a Manhattan bound of 92 against a true distance of 380 shows
how much the walls lengthen the paths.

### In the repo

Part 2 has three functions:

- `Region.shelterDistances` builds the distance table. It uses an `Array Nat` with its own
  index, not `Grid.set`. `Grid.set` updates with `{ g with cells := … }`, the pattern that
  CLAUDE.md warns copies the whole array. That choice was not measured against the
  alternative.
- `Region.broadcast` is the transition.
- `Region.fewestInstructionsBroadcast` is A* with the bucket queue.

`part2` is the product over the regions, and panics if a region has no solution. The BFS
was replaced and never committed.

The full program takes 0.52 s of CPU time for both parts, and 0.81 s in total. The guards
now take 1.3 s to compile the file, against 7.6 s with the BFS. The site accepted the
answer.

## Checks

- **The property:** guards on the statement's example and on three hand-made regions. On
  the input, it was checked by Python and by the Lean function, run from a scratch copy.
- **Part 1:** guards with 28, 36, 48 and 48384, and a `check` in `Tests.lean` with the
  accepted answer.
- **Part 2:** guards with 21, 16, 34 and 11424, and a `check` in `Tests.lean` with the
  accepted answer.
- **The parser:** guards for the robot counts of the example (3, 4 and 3), and for
  rejecting an unknown character.
- **Part 2, by two methods:** on the examples and on the first input region, BFS and A*
  agree. On the input, A* with Manhattan distance and A* with the maze distance agree in
  every region.

## Not tried

- **A min-heap instead of buckets.** It would give the same answers. Buckets only work
  because `steps + bound` never decreases along a path, and a heap does not need that. The
  owner wants to write the min-heap themselves.
- **Checking the property on the input from the repo**, for example in `Tests.lean`. Today
  a different input would only be caught by running the check by hand.
- **Profiling A*** with `sample` or the IR trace. At 0.5 s there was no need. The states are
  `Array Pos`, which allocate and hash a whole array per transition. Packing a state into a
  single number would probably be faster, but that is a guess, not a measurement.
- **Tighter heuristics.** The bound ignores that all robots must be in place at the same
  time. In the region with 12 robots it starts at 16 against a true 28.

## What carries over

- **Check the assumption the solution rests on, and state it precisely.** "Each robot
  reaches one shelter" and "each area holds one robot and one shelter" sound alike. Only
  the second makes the robots independent.
- **A search that stops early cannot check a property of the whole area.** The BFS stopped
  at the first shelter, so the check needed its own flood fill.
- **Measure the size of the state space before choosing a search.** The product of the area
  sizes told at once that a plain BFS could not handle 12 robots.
- **A heuristic built from parts must not overestimate.** When one move changes every
  part, the sum of the parts can overestimate. The largest part cannot.
- **The tightness of a heuristic is worth more than its cost** when both cost the same per
  state. The maze distance needs a table built once, and made the hardest region 190 times
  faster.
- **A bucket queue replaces a heap** when the priorities are small whole numbers that never
  decrease along a path.
- **A search for a few robots is cheap to measure in a scratch executable,** one region at a
  time and with a time limit, before writing it in the repo.
