import Std.Data.HashMap
import Std.Data.HashSet
import Aoc2026.Util.Grid
import Aoc2026.Util.Parse
import Aoc2026.Util.Solution

namespace Aoc2026.Day10

/-! ## Parsing -/

/-- A tile of a region. Robots are not tiles: a robot starts on a path, so `@` is read as
a path and its position is kept apart, in `Region.robots`. -/
inductive Tile where
  | path     -- `.`, and `@` under a robot
  | crystal  -- `#`
  | shelter  -- `S`
  deriving BEq, Repr, Inhabited

/-- The tile a character stands for, or `none` if it stands for none. -/
def Tile.ofChar? : Char → Option Tile
  | '.' | '@' => some .path
  | '#' => some .crystal
  | 'S' => some .shelter
  | _ => none

/-- A region: its map, and where its robots start. -/
structure Region where
  grid : Grid Tile
  robots : Array Pos

/-- Reads one region. As on day 9, `Grid.parse` takes a function that cannot fail, so the
characters are read first and turned into tiles afterwards. -/
def Region.parse (input : String) : Except String Region := do
  let chars ← Grid.parse id input
  let robots := chars.findAll (· == '@')
  let cells ← chars.cells.mapM fun c =>
    match Tile.ofChar? c with
    | some t => pure t
    | none => throw s!"unknown tile '{c}'"
  return { grid := { chars with cells }, robots }

instance : FromStr Region := ⟨Region.parse⟩

/-- The whole input: the regions, separated by blank lines. -/
structure Puzzle where
  regions : Array Region

/-- Splits the input at the blank lines and reads each group of lines as a region. -/
def Puzzle.parse (input : String) : Except String Puzzle := do
  let groups := (linesOf input).foldl (init := #[#[]]) fun acc line =>
    if line.trimAscii.isEmpty then acc.push #[] else acc.modify (acc.size - 1) (·.push line)
  let regions ← (groups.filter (!·.isEmpty)).mapIdxM fun i lines =>
    match parseAs Region ("\n".intercalate lines.toList) with
    | .ok r => pure r
    | .error e => throw s!"region {i + 1}: {e}"
  return { regions }

instance : FromStr Puzzle := ⟨Puzzle.parse⟩

/-! ## Checking the input

The solution assumes that every area a robot can walk through holds exactly one robot and
exactly one shelter. Then no two robots can meet, and each one has a single shelter to go
to. This is only checked in the guards below, never when solving. -/

/-- The positions a robot at `start` can reach, crossing anything but crystals. -/
def Region.area (r : Region) (start : Pos) : Std.HashSet Pos := Id.run do
  let mut seen : Std.HashSet Pos := {start}
  let mut stack := #[start]
  repeat
    let some p := stack.back? | break
    stack := stack.pop
    for q in r.grid.neighbors4 p do
      if r.grid.getD q .crystal != .crystal && !seen.contains q then
        seen := seen.insert q
        stack := stack.push q
  return seen

/-- Whether each robot's area holds no other robot and exactly one shelter, and there are
as many shelters as robots, so that no shelter is left in an area without a robot. -/
def Region.oneRobotOneShelterPerArea (r : Region) : Bool :=
  r.grid.count (· == .shelter) == r.robots.size &&
  r.robots.all fun robot =>
    let area := r.area robot
    r.robots.countP area.contains == 1 &&
    area.toArray.countP (r.grid.getD · .crystal == .shelter) == 1

-- Two robots and two shelters in the same area.
#guard (Region.parse "#####\n#@.S#\n#@.S#\n#####").toOption.map
  Region.oneRobotOneShelterPerArea == some false
-- A robot without a shelter, and a shelter without a robot.
#guard (Region.parse "#####\n#@#S#\n#####").toOption.map
  Region.oneRobotOneShelterPerArea == some false
#guard (Region.parse "#####\n#@.S#\n#####").toOption.map
  Region.oneRobotOneShelterPerArea == some true
#guard (Region.parse "#X#").toOption.isNone

/-! ## Part 1 -/

/-- The fewest steps from `start` to the nearest shelter, or `none` if no shelter can be
reached. A breadth-first search, one layer at a time: `frontier` holds the positions at
distance `steps`. No position is at a distance of `cells.size` or more, so the `for` bounds
the search without `partial`. -/
def Region.stepsToShelter (r : Region) (start : Pos) : Option Nat := Id.run do
  let mut seen : Std.HashSet Pos := {start}
  let mut frontier := #[start]
  for steps in [0:r.grid.cells.size] do
    if frontier.any (r.grid.getD · .crystal == .shelter) then return some steps
    let mut next := #[]
    for p in frontier do
      for q in r.grid.neighbors4 p do
        if r.grid.getD q .crystal != .crystal && !seen.contains q then
          seen := seen.insert q
          next := next.push q
    frontier := next
  return none

/-- The fewest instructions to put every robot of the region in a shelter. Each robot is
searched for on its own: this relies on `oneRobotOneShelterPerArea`, checked in the guards,
so no robot can block another or take its shelter. -/
def Region.fewestInstructions (r : Region) : Nat :=
  r.robots.foldl (init := 0) fun total robot =>
    match r.stepsToShelter robot with
    | some steps => total + steps
    | none => panic! s!"the robot at {robot} cannot reach a shelter"

def part1 (puzzle : Puzzle) : Nat :=
  puzzle.regions.foldl (init := 1) fun product r => product * r.fewestInstructions

/-! ## Part 2

Broadcast mode: each instruction moves every robot that can move that way. The search is
over states holding the positions of all robots, in the order of `robots`. A robot only
ever meets crystals, never another robot, because each one stays in its own area
(`oneRobotOneShelterPerArea`).

A breadth-first search over these states is correct, but in a region with 12 robots it
ran out of memory: there can be as many states as the product of the sizes of the areas.
So the search is A*, guided by a lower bound on the instructions left. -/

/-- The index of `p` in a table with one entry per cell of the grid, row by row. -/
@[inline] def Region.index (r : Region) (p : Pos) : Nat :=
  p.y.toNat * r.grid.width + p.x.toNat

/-- For every tile, the fewest steps to the shelter of its area, walking around crystals.
One breadth-first search starts from all the shelters at once: the areas are separate, so
each tile is only reached from its own shelter. Crystals keep the value `cells.size`. -/
def Region.shelterDistances (r : Region) : Array Nat := Id.run do
  let shelters := r.grid.findAll (· == .shelter)
  let unreached := r.grid.cells.size
  let mut dist := Array.replicate r.grid.cells.size unreached
  for s in shelters do
    dist := dist.set! (r.index s) 0
  let mut frontier := shelters
  for d in [1:r.grid.cells.size] do
    if frontier.isEmpty then break
    let mut next := #[]
    for p in frontier do
      for q in r.grid.neighbors4 p do
        if r.grid.getD q .crystal != .crystal && dist[r.index q]! == unreached then
          dist := dist.set! (r.index q) d
          next := next.push q
    frontier := next
  return dist

/-- The positions of all robots after an instruction to move in direction `d`. -/
def Region.broadcast (r : Region) (robots : Array Pos) (d : Pos) : Array Pos :=
  robots.map fun p => if r.grid.getD (p + d) .crystal != .crystal then p + d else p

/-- The fewest broadcast instructions that put every robot in a shelter at the same time,
or `none` if there is no way to do it.

A* with `bound`, the largest distance from a robot to its shelter. It never overestimates:
the robot furthest from its shelter needs at least that many instructions, since it moves
at most one step per instruction. It is also consistent, since one instruction changes it
by at most 1, so a state taken from the queue already has its fewest instructions.

The bound only uses the distance of each robot to its own shelter, walking around the
crystals. The Manhattan distance would give the same answers, but in the region with 12
robots it took 190 times longer.

Since `steps + bound` never decreases along a path, the queue is an array of buckets
indexed by it, taken in order, instead of a heap. `best` keeps the fewest instructions
found so far for each state, and an entry taken from a bucket with more is stale. -/
def Region.fewestInstructionsBroadcast (r : Region) : Option Nat := Id.run do
  let dist := r.shelterDistances
  let bound (robots : Array Pos) : Nat :=
    robots.foldl (init := 0) fun m p => max m dist[r.index p]!
  let start := bound r.robots
  let mut best : Std.HashMap (Array Pos) Nat := {(r.robots, 0)}
  let mut buckets : Array (Array (Array Pos × Nat)) :=
    (Array.replicate (start + 1) #[]).modify start (·.push (r.robots, 0))
  let mut f := start
  while f < buckets.size do
    let some (robots, steps) := buckets[f]!.back? | f := f + 1; continue
    buckets := buckets.modify f (·.pop)
    if best.getD robots 0 < steps then continue
    if bound robots == 0 then return some steps
    for d in Pos.dirs4 do
      let next := r.broadcast robots d
      if (best.get? next).all (steps + 1 < ·) then
        best := best.insert next (steps + 1)
        let f' := steps + 1 + bound next
        while buckets.size ≤ f' do
          buckets := buckets.push #[]
        buckets := buckets.modify f' (·.push (next, steps + 1))
  return none

def part2 (puzzle : Puzzle) : Nat :=
  puzzle.regions.foldl (init := 1) fun product r =>
    match r.fewestInstructionsBroadcast with
    | some steps => product * steps
    | none => panic! "the robots of a region cannot all reach a shelter"

def solution : Solution := Solution.of Puzzle.parse part1 part2

/-! ## Examples from the statement, part 1 -/

def sampleRegion1 := "###################
#@#...#@....#@....#
#.#.#.#.###.#.#####
#...#.#.#.#.#.#...#
#.#####.#.#.#.#.#.#
#....S#...#S#...#S#
###################
"

def sampleRegion2 := "#########################
#@..#.#@....#@..#.#@....#
#.###.#.#####.#.#.#####.#
#.....#.#...#.#.#.#.#...#
#####.#.#.###.###.#.#.###
#....S#....S#....S#....S#
#########################
"

def sampleRegion3 := "#########################
#@..#...#@....#.#@......#
#.#.#.#.#.#####.#.#.#####
#.#...#.#.#.....#.#.....#
#.#######.#.###.#.#####.#
#...#...#.#...#.#.#...#.#
#.#.#.###.###.#.#.###.#.#
#.#....S#.....#S#...#..S#
#########################
"

def samplePart1 := sampleRegion1 ++ "\n" ++ sampleRegion2 ++ "\n" ++ sampleRegion3

-- The parser finds the three regions, with 3, 4 and 3 robots.
#guard (Puzzle.parse samplePart1).toOption.map (·.regions.map (·.robots.size)) == some #[3, 4, 3]

-- Every area holds one robot and one shelter.
#guard (Puzzle.parse samplePart1).toOption.map (·.regions.all (·.oneRobotOneShelterPerArea)) ==
  some true

-- One region at a time: the fewest instructions are 28, 36 and 48.
#guard (solution.part1 sampleRegion1).toOption == some "28"
#guard (solution.part1 sampleRegion2).toOption == some "36"
#guard (solution.part1 sampleRegion3).toOption == some "48"

-- The whole example: 28 * 36 * 48.
#guard (solution.part1 samplePart1).toOption == some "48384"


/-! ## Examples from the statement, part 2 -/

-- One region at a time: the fewest broadcast instructions are 21, 16 and 34.
#guard (solution.part2 sampleRegion1).toOption == some "21"
#guard (solution.part2 sampleRegion2).toOption == some "16"
#guard (solution.part2 sampleRegion3).toOption == some "34"

-- The whole example: 21 * 16 * 34.
#guard (solution.part2 samplePart1).toOption == some "11424"

end Aoc2026.Day10
