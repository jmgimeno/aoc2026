import Aoc2026.Util.Grid
import Aoc2026.Util.Parse
import Aoc2026.Util.Solution

namespace Aoc2026.Day09

/-! ## Parsing -/

/-- A tile of the mainboard: an obstruction, a damaged trace whose shape is not known, or
one of the six trace shapes, named after the directions they connect. -/
inductive Tile where
  | obstruction  -- `#`
  | damaged      -- `.`
  | vertical     -- `|`: up and down
  | horizontal   -- `-`: left and right
  | downRight    -- `F`
  | downLeft     -- `7`
  | upRight      -- `L`
  | upLeft       -- `J`
  deriving BEq, DecidableEq, Repr, Inhabited

/-- The tile a character stands for, or `none` if it stands for none. -/
def Tile.ofChar? : Char → Option Tile
  | '#' => some .obstruction
  | '.' => some .damaged
  | '|' => some .vertical
  | '-' => some .horizontal
  | 'F' => some .downRight
  | '7' => some .downLeft
  | 'L' => some .upRight
  | 'J' => some .upLeft
  | _ => none

/-- The character of a tile, the inverse of `ofChar?`. -/
def Tile.toChar : Tile → Char
  | .obstruction => '#'
  | .damaged => '.'
  | .vertical => '|'
  | .horizontal => '-'
  | .downRight => 'F'
  | .downLeft => '7'
  | .upRight => 'L'
  | .upLeft => 'J'

instance : ToString Tile := ⟨fun t => t.toChar.toString⟩

#guard "#.|-F7LJ".toList.all fun c => (Tile.ofChar? c).map Tile.toChar == some c
#guard (Tile.ofChar? 'S').isNone

/-- The mainboard. An `abbrev`, not a new type: it only gives the grid a name for `parse`
and the `FromStr` instance. Dot notation on a `Board` looks in `Grid`, not in `Board`. -/
abbrev Board := Grid Tile

/-- Reads the sketch, one row per line. `Grid.parse` checks that the rows have the same
length but takes a function that cannot fail, so the characters are read first and turned
into tiles afterwards, failing on any character that is not a tile. -/
def Board.parse (input : String) : Except String Board := do
  let chars ← Grid.parse id input
  let cells ← chars.cells.mapM fun c =>
    match Tile.ofChar? c with
    | some t => pure t
    | none => throw s!"unknown tile '{c}'"
  return { chars with cells }

instance : FromStr Board := ⟨Board.parse⟩

#guard (Board.parse "F-7\n|#|\nL-J").toOption.map toString == some "F-7\n|#|\nL-J"
#guard (Board.parse "F-7\n|#|\nL-J").toOption.map (fun b => (b.width, b.height)) == some (3, 3)
#guard (Board.parse "F-7\n|S|\nL-J").toOption.isNone
#guard (Board.parse "F-7\n|#\nL-J").toOption.isNone

/-! ## Part 1 -/

/-- The directions a tile connects to, as offsets from `Pos`. Obstructions and damaged
traces connect to nothing. -/
def Tile.connections : Tile → Array Pos
  | .obstruction | .damaged => #[]
  | .vertical => #[Pos.up, Pos.down]
  | .horizontal => #[Pos.left, Pos.right]
  | .downRight => #[Pos.down, Pos.right]
  | .downLeft => #[Pos.down, Pos.left]
  | .upRight => #[Pos.up, Pos.right]
  | .upLeft => #[Pos.up, Pos.left]

def Tile.connects (t : Tile) (d : Pos) : Bool :=
  t.connections.contains d

/-- The six shapes a damaged trace may have. -/
def shapes : Array Tile :=
  #[.vertical, .horizontal, .downRight, .downLeft, .upRight, .upLeft]

-- Each shape connects to exactly two directions, and no two shapes to the same pair.
#guard shapes.all fun t => (Pos.dirs4.filter t.connects).size == 2
#guard shapes.all fun t => (shapes.filter (·.connections.all t.connects)).size == 1

/-- The opposite direction. -/
def opposite (d : Pos) : Pos :=
  ⟨-d.x, -d.y⟩

/-- What the neighbour of `p` in direction `d` says about a connection from `p` to it:
`some true` if `p` must connect to it, `some false` if `p` cannot, and `none` if it cannot
tell yet.

- Outside the board, there is nothing to connect to.
- A damaged neighbour may still take any shape, so it tells nothing yet.
- A trace connects to `p` only if it points back, in the opposite direction. An obstruction
  points nowhere. -/
def neighbourSays (board : Board) (p d : Pos) : Option Bool :=
  match board.get? (p + d) with
  | none => some false
  | some .damaged => none
  | some t => some (t.connects (opposite d))

/-- The shapes that the damaged trace at `p` may still have, given what `board` already
knows: each neighbour keeps only the shapes that agree with what it says about its
direction. With an inconsistent board none would be left. -/
def candidates (board : Board) (p : Pos) : Array Tile :=
  Pos.dirs4.foldl (init := shapes) fun cs d =>
    match neighbourSays board p d with
    | none => cs
    | some must => cs.filter (·.connects d == must)

/-- The shape that the damaged trace at `p` must have, given what `board` already knows, or
`none` if more than one shape is still possible.

A shape is deduced when it is the only candidate left. With an inconsistent board there
would be none, which also gives `none`: the input is assumed to be consistent. -/
def deduce (board : Board) (p : Pos) : Option Tile :=
  match candidates board p with
  | #[t] => some t
  | _ => none

/-- One scan of the board, row by row. Each deduction is written at once, so the cells
after it in the same scan already see it. Returns the board and how many traces were
deduced.

`board` is not shared: `deduce` only reads it, and no other copy is kept, so `set`
updates it in place. -/
def scan (board : Board) : Board × Nat := Id.run do
  let mut board := board
  let mut deduced := 0
  for p in board.positions do
    if board.get? p == some .damaged then
      if let some t := deduce board p then
        board := board.set p t
        deduced := deduced + 1
  return (board, deduced)

/-- Every shape that the local rule can deduce: `deduce` only looks at the four neighbours,
but repeating the scans lets each deduction reach the cells further away.

Scans until a scan deduces nothing. Each scan that deduces something turns at least
one `damaged` cell into a trace, and none turns back, so the number of damaged cells plus
one is enough scans, and the `for` needs no proof that it ends. -/
def deduceLocal (board : Board) : Board := Id.run do
  let mut board := board
  for _ in [0:board.count (· == .damaged) + 1] do
    let (next, deduced) := scan board
    board := next
    if deduced == 0 then
      break
  return board

/-- The time to print one tile, before the position factor. Obstructions and damaged
traces are not printed. -/
def Tile.baseTime : Tile → Nat
  | .obstruction | .damaged => 0
  | .vertical => 2
  | .horizontal => 3
  | .downRight => 5
  | .downLeft => 7
  | .upRight => 11
  | .upLeft => 13

/-- The position factor: `1`, plus `1` per row above the tile, plus `1000` per column to
its left. -/
def positionFactor (p : Pos) : Nat :=
  1 + p.y.toNat + 1000 * p.x.toNat

/-- The time to print every trace that the board knows. -/
def printTime (board : Board) : Nat :=
  board.positions.foldl (init := 0) fun acc p =>
    acc + (board.getD p .damaged).baseTime * positionFactor p

/-- The print time, in microseconds, of the traces that can be deduced. -/
def part1 (board : Board) : Nat :=
  printTime (deduceLocal board)

/-! ## Part 2 -/

/-- Whether the board is fully repaired and its traces form a single closed loop:

- no damaged trace is left;
- every connection of every trace is answered by the neighbour on that side, so no trace
  points off the board, into an obstruction, or into a trace that does not point back;
- walking along the loop from one trace comes back to it after visiting every trace.

The walk takes at most one step per trace, so the `for` needs no proof that it ends. -/
def isSingleLoop (board : Board) : Bool := Id.run do
  let traces := board.findAll fun t => t.connections.size == 2
  let some start := traces[0]?
    | return false
  if board.count (· == .damaged) != 0 then
    return false
  let tileAt (p : Pos) : Tile := board.getD p .obstruction
  let connected := traces.all fun p =>
    (tileAt p).connections.all fun d => (tileAt (p + d)).connects (opposite d)
  if !connected then
    return false
  let mut prev := start
  let mut cur := start + (tileAt start).connections[0]!
  let mut steps := 1
  for _ in [0:traces.size] do
    if cur == start then
      break
    let next := ((tileAt cur).connections.map (cur + ·)).find? (· != prev)
    prev := cur
    cur := next.getD cur
    steps := steps + 1
  return cur == start && steps == traces.size

/-- The direction from `p` to its neighbour `q`. -/
def directionTo (p q : Pos) : Pos :=
  ⟨q.x - p.x, q.y - p.y⟩

/-- Whether every damaged neighbour of `p` still has a candidate shape. Called right after
setting the tile at `p`: a choice that leaves a neighbour with no possible shape is wrong,
and checking it here finds that at once, instead of when the walk reaches the neighbour.
Without it, most wrong choices on the input were only found more than 100 steps later. -/
def neighboursPossible (board : Board) (p : Pos) : Bool :=
  Pos.dirs4.all fun d =>
    board.get? (p + d) != some .damaged || !(candidates board (p + d)).isEmpty

/-- The state of the search: the board with the shapes chosen so far, and the cells the walk
has passed through, except `start`. -/
structure Search where
  board : Board
  onPath : Grid Bool

/-- Whether a tile may connect in direction `dir`, numbered for `reachable`: `0` up, `1`
right, `2` down, `3` left. A damaged trace may still connect anywhere, an obstruction
nowhere. A `match` on numbers instead of `connects`, which searches the `Pos` offsets in
`connections`. Inlined: as a call, it took about a fifth of the time of `reachable`. -/
@[inline] def Tile.opensTo : Tile → Nat → Bool
  | .damaged, _ => true
  | .obstruction, _ => false
  | .vertical, d => d == 0 || d == 2
  | .horizontal, d => d == 1 || d == 3
  | .downRight, d => d == 2 || d == 1
  | .downLeft, d => d == 2 || d == 3
  | .upRight, d => d == 0 || d == 1
  | .upLeft, d => d == 0 || d == 3

/-- The graph that the region check searches: the cells the rest of the loop must still
visit, with each chain of known traces contracted to a single node.

- Each damaged cell is a node of weight 1.
- Each chain of known traces that point at each other is a node weighted by its number of
  cells.
- A damaged cell is joined to its damaged neighbours, and to the chains with an end that
  points at it. Two chains are never joined directly: two known traces that point at each
  other belong to the same chain.

It is built once, from the board that `deduceLocal` returns. The cells that `walk` sets
later are on the path by then, so they never matter for the check.

A chain can stand for all its cells because, whenever the check runs, each chain is either
entirely on the path or entirely off it. The check only runs at choices, on damaged cells.
The walk only enters a chain through one of its ends, coming from a damaged cell, and
follows it to the other end without choosing anything. So the mark of any one cell of the
chain, `probeCell`, tells whether the whole chain is on the path.

The chain through `start` is the exception, and it is cut in two at the link from `start`
to `start + first`, the first step of the walk:

- the part from `start + first` on is walked before the first choice, so it is entirely on
  the path at every check;
- the part from `start` back is only entered at the end of the loop, from its far end, with
  no choice left. `start` is never marked, so it is the `probeCell` of that part, which is
  therefore off the path at every check. -/
structure RegionGraph where
  /-- The node of each cell, or `none` for obstructions. -/
  nodeOf : Array (Option Nat)
  /-- How many cells each node stands for. -/
  weight : Array Nat
  /-- A cell of each node whose mark in `onPath` tells whether the node is on the path. -/
  probeCell : Array Nat
  /-- The neighbours of each node. -/
  adj : Array (Array Nat)

/-- The index in `cells` of the neighbour of index `i` in direction `dir`, numbered as in
`Tile.opensTo`, or `none` off the board. It relies on `Grid` storing its cells row by row. -/
@[inline] def neighbourIndex (width size i dir : Nat) : Option Nat :=
  match dir with
  | 0 => if i ≥ width then some (i - width) else none
  | 1 => if (i + 1) % width != 0 then some (i + 1) else none
  | 2 => if i + width < size then some (i + width) else none
  | _ => if i % width != 0 then some (i - 1) else none

/-- Builds the graph of the region check for `board`, where the walk starts at `start` and
first steps in direction `first`. On the input it has 2,643 nodes, 1,853 damaged cells and
790 chains, for the 19,016 cells of the loop, and it takes a few milliseconds. -/
def RegionGraph.build (board : Board) (start first : Pos) : RegionGraph := Id.run do
  let width := board.width
  let cells := board.cells
  let size := cells.size
  let index (p : Pos) : Nat := (p.y * width + p.x).toNat
  let s := index start
  let afterStart := index (start + first)
  let isTrace (j : Nat) : Bool := cells[j]!.connections.size == 2
  -- The neighbour of `a` in direction `dir`, if both are known traces that point at each
  -- other, except across the cut between `start` and `start + first`.
  let linked (a dir : Nat) : Option Nat :=
    if cells[a]!.opensTo dir then
      match neighbourIndex width size a dir with
      | some b =>
        let cut := (a == s && b == afterStart) || (a == afterStart && b == s)
        if isTrace b && cells[b]!.opensTo ((dir + 2) % 4) && !cut then some b else none
      | none => none
    else
      none
  let mut nodeOf : Array (Option Nat) := Array.replicate size none
  let mut weight : Array Nat := #[]
  let mut probeCell : Array Nat := #[]
  -- One node per damaged cell.
  for j in [0:size] do
    if cells[j]! == .damaged then
      nodeOf := nodeOf.set! j (some weight.size)
      weight := weight.push 1
      probeCell := probeCell.push j
  -- One node per chain, found by a search along the links from its first cell.
  for j in [0:size] do
    if isTrace j && nodeOf[j]!.isNone then
      let node := weight.size
      nodeOf := nodeOf.set! j (some node)
      let mut stack := #[j]
      let mut cellsInChain := 0
      let mut hasStart := false
      repeat
        match stack.back? with
        | none => break
        | some a =>
          stack := stack.pop
          cellsInChain := cellsInChain + 1
          if a == s then
            hasStart := true
          for dir in [0:4] do
            if let some b := linked a dir then
              if nodeOf[b]!.isNone then
                nodeOf := nodeOf.set! b (some node)
                stack := stack.push b
      weight := weight.push cellsInChain
      probeCell := probeCell.push (if hasStart then s else j)
  -- The edges, from each damaged cell to its damaged neighbours, in both directions as each
  -- damaged cell adds its own, and to the chains that point at it, added on both sides.
  let mut adj : Array (Array Nat) := Array.replicate weight.size #[]
  for j in [0:size] do
    if let some n := nodeOf[j]! then
      if cells[j]! == .damaged then
        for dir in [0:4] do
          if let some b := neighbourIndex width size j dir then
            let tile := cells[b]!
            let joins := tile == .damaged || (isTrace b && tile.opensTo ((dir + 2) % 4))
            if joins then
              if let some m := nodeOf[b]! then
                adj := adj.modify n (·.push m)
                if tile != .damaged then
                  adj := adj.modify m (·.push n)
  return { nodeOf, weight, probeCell, adj }

/-- How many cells the rest of the loop can reach from `front`, the cell the walk enters
next: a search over the nodes of `graph` that are not on the path, adding their weights.

The cells on the path already connect in both their directions, so the only ways into the
rest of the board are the two ends of the walk: `front`, and `start`, which is not marked as
on the path. The rest of the loop is a single path from `front` to `start` through every
cell not visited yet, so all of them, and `start`, must be reachable from `front`. A region
that cannot be reached is one that the walk has cut off.

On the contracted graph a search visits at most 2,643 nodes instead of about 19,000 cells,
and the search of part 2 went from about 1.8 s to about 0.25 s, checking at every choice.
Over the 4,116 checks of the input, it gave exactly the same counts as the search over
cells.

A node is marked as seen when it leaves the stack, so that the inner loop only changes
`stack`: when a `for` changes two variables, Lean carries them in a pair that it rebuilds
on most iterations. `seen` is a `ByteArray` so that its values are not boxed. -/
def reachable (graph : RegionGraph) (search : Search) (front : Pos) : Nat := Id.run do
  let onPath := search.onPath.cells
  let some f := graph.nodeOf[(front.y * search.board.width + front.x).toNat]!
    | return 0
  let mut seen := ByteArray.mk (Array.replicate graph.weight.size 0)
  let mut stack := #[f]
  let mut count := 0
  repeat
    match stack.back? with
    | none => break
    | some n =>
      stack := stack.pop
      if seen.get! n == 0 && !onPath[graph.probeCell[n]!]! then
        seen := seen.set! n 1
        count := count + graph.weight[n]!
        for m in graph.adj[n]! do
          if seen.get! m == 0 then
            stack := stack.push m
  return count

/-- The walk along the loop, from `prev` into `cur`, after `visited` cells of the loop,
counting `start`. A depth-first search: the state holds the shapes chosen so far, and a
damaged cell tries each of its candidates, setting it, following it, and setting the cell
back to `damaged` if the walk fails. Each cell is marked as on the path when the walk enters
it, and unmarked if the walk fails from there. Those undos are the whole log: the state is
threaded through the calls by `StateM` and never copied, so `set` updates it in place.

The walk succeeds when it comes back to `start` after visiting all `total` cells that are not
obstructions. It fails when it reaches a tile that does not connect back, or comes back to
`start` too early.

A shape is only chosen among `candidates`, so it never points off the board, into an
obstruction, or into a trace that does not point back, and it always connects to the
neighbours that point at it. So the walk can only revisit a cell by closing the loop at
`start`. After each choice, two checks undo it at once if it is already wrong:

- `neighboursPossible`: every damaged neighbour still has a shape;
- `reachable`: every cell not visited yet, and `start`, can still be reached from the cell
  the walk enters next. Without it, a choice could cut off a region, and the walk would
  only find out when it closed the loop too early, hundreds of cells later.

The recursion is structural on `fuel`, one step per cell visited, so Lean needs no proof
that it ends. -/
def walk (graph : RegionGraph) (start : Pos) (total : Nat) :
    Nat → Pos → Pos → Nat → StateM Search Bool
  | 0, _, _, _ => pure false
  | fuel + 1, prev, cur, visited => do
    if cur == start then
      return visited == total
    let back := directionTo cur prev
    modify fun s => { s with onPath := s.onPath.set cur true }
    let found ← match (← get).board.get? cur with
      | some .damaged => do
        for t in candidates (← get).board cur do
          let some forward := t.connections.find? (· != back)
            | continue
          modify fun s => { s with board := s.board.set cur t }
          let s ← get
          if neighboursPossible s.board cur
              && reachable graph s (cur + forward) == total - visited then
            if ← walk graph start total fuel cur (cur + forward) (visited + 1) then
              -- This `return` leaves `walk`, not only the `match`, and skips the unmarking
              -- below. That is what we want: after a success there is nothing to undo.
              return true
          modify fun s => { s with board := s.board.set cur .damaged }
        pure false
      | some t =>
        match t.connections.find? (· != back) with
        | some forward =>
          if t.connects back then
            walk graph start total fuel cur (cur + forward) (visited + 1)
          else
            pure false
        | none => pure false
      | none => pure false
    unless found do
      modify fun s => { s with onPath := s.onPath.set cur false }
    return found

/-- The board with every damaged trace repaired so that all traces form a single closed
loop, or `none` if no repair does.

It receives a board from `deduceLocal`, so no damaged trace can be deduced locally. The
loop passes through every trace, so it starts at the first known trace, in either of its
two directions, and `walk` follows it. The repair is assumed to be unique, so the first one
found is the answer. -/
def deduceGlobal (board : Board) : Option Board :=
  let total := board.count (· != .obstruction)
  match board.find? (·.connections.size == 2) with
  | none => none
  | some start =>
    let first := (board.getD start .obstruction).connections[0]!
    let graph := RegionGraph.build board start first
    let search := { board, onPath := Grid.replicate board.width board.height false }
    let (found, repaired) := (walk graph start total (total + 1) start (start + first) 1).run search
    if found then some repaired.board else none

/-- The print time of the fully repaired board. It panics if no repair forms a single loop,
which does not happen with the examples or the input.

It used to check the result with `isSingleLoop` too, so that the tests checked it on the
real input while `deduceGlobal` was being written. Every version gave a single loop, so the
check now lives only in the guards. -/
def part2 (board : Board) : Nat :=
  match deduceGlobal (deduceLocal board) with
  | some repaired => printTime repaired
  | none => panic! "no repair forms a single loop"

def solution : Solution := Solution.of Board.parse part1 part2

/-! ## Examples from the statement, part 1 -/

def samplePart1 := "...#..
......
F...F.
L..7..
......
...#.."

/-- `samplePart1` with every trace that can be deduced. -/
def sampleDeducedPart1 := "F-7#F7
L.....
F..JF.
L..7..
F.....
L-J#LJ"

/-- A board with no damaged traces. -/
def smallPart1 := "F-7
|#|
L-J"

def largePart1 := "..........
.|.F..|...
..|....-..
...L.F-..J
L...#...-.
.....-...|
..7#L..|..
|.........
..||..-.-.
.........."

/-- `largePart1` with every trace that can be deduced. -/
def largeDeducedPart1 := "F7F-.....7
|||F..|L..
..||FJL-..
...LJF-..J
L..7#L..-7
F..JF-.F7|
|F7#L..|||
|||F...JLJ
||||..---7
LJLJL----J"

-- The statement's bottom-right example: a `J` at row 25 of 26, column 2 of 3.
#guard positionFactor ⟨2, 25⟩ == 2026 && Tile.upLeft.baseTime * positionFactor ⟨2, 25⟩ == 26338

-- `printTime` alone, on the boards the statement shows after the deduction.
#guard (Board.parse sampleDeducedPart1).toOption.map printTime == some 290521
#guard (Board.parse smallPart1).toOption.map printTime == some 50104
#guard (Board.parse largeDeducedPart1).toOption.map printTime == some 1853455

-- `deduceLocal` alone, against the boards the statement shows after the deduction.
#guard (Board.parse samplePart1).toOption.map (toString ∘ deduceLocal) == some sampleDeducedPart1
#guard (Board.parse largePart1).toOption.map (toString ∘ deduceLocal) == some largeDeducedPart1

#guard (solution.part1 samplePart1).toOption == some "290521"
#guard (solution.part1 smallPart1).toOption == some "50104"
#guard (solution.part1 largePart1).toOption == some "1853455"
-- A board that is already deduced has nothing more to deduce, so it gives the same time.
#guard (solution.part1 sampleDeducedPart1).toOption == some "290521"
#guard (solution.part1 largeDeducedPart1).toOption == some "1853455"

/-! ## Examples from the statement, part 2

The same inputs as part 1. Every damaged trace must be repaired so that all the traces form
a single closed loop. -/

/-- `samplePart1` fully repaired, as the statement shows it. -/
def sampleRepairedPart2 := "F-7#F7
L7|FJ|
FJLJFJ
L7F7L7
FJ|L7|
L-J#LJ"

/-- `largePart1` fully repaired, as the statement shows it. -/
def largeRepairedPart2 := "F7F-7F7F-7
|||FJ||L7|
||||FJL-J|
|LJLJF---J
L--7#L---7
F--JF-7F7|
|F7#L7||||
|||F7|LJLJ
|||||L---7
LJLJL----J"

-- `printTime` alone, on the repaired boards.
#guard (Board.parse sampleRepairedPart2).toOption.map printTime == some 662985
#guard (Board.parse largeRepairedPart2).toOption.map printTime == some 2663193

-- `isSingleLoop` alone. The repaired boards and the small one are single loops. The boards
-- with damaged traces left are not.
#guard (Board.parse sampleRepairedPart2).toOption.map isSingleLoop == some true
#guard (Board.parse largeRepairedPart2).toOption.map isSingleLoop == some true
#guard (Board.parse smallPart1).toOption.map isSingleLoop == some true
#guard (Board.parse sampleDeducedPart1).toOption.map isSingleLoop == some false
#guard (Board.parse largeDeducedPart1).toOption.map isSingleLoop == some false
-- No damaged traces, but two loops, or a trace that points off the board.
#guard (Board.parse "F7F7\nLJLJ").toOption.map isSingleLoop == some false
#guard (Board.parse "F-7\n|#|\nL--").toOption.map isSingleLoop == some false
-- Every connection answered, but traces outside the loop: a second loop around the first.
#guard (Board.parse "F----7\n|F--7|\n||##||\n|L--J|\nL----J").toOption.map isSingleLoop ==
  some false

-- `deduceGlobal` alone, against the repaired boards of the statement.
#guard (Board.parse samplePart1).toOption.map (fun b => (deduceGlobal (deduceLocal b)).map toString) ==
  some (some sampleRepairedPart2)
#guard (Board.parse largePart1).toOption.map (fun b => (deduceGlobal (deduceLocal b)).map toString) ==
  some (some largeRepairedPart2)
-- What `deduceGlobal` returns is a single loop. `part2` used to check it on every input,
-- including the real one. Now it is checked here, on the examples.
#guard (Board.parse samplePart1).toOption.map (fun b => (deduceGlobal (deduceLocal b)).map isSingleLoop) ==
  some (some true)
#guard (Board.parse largePart1).toOption.map (fun b => (deduceGlobal (deduceLocal b)).map isSingleLoop) ==
  some (some true)

#guard (solution.part2 samplePart1).toOption == some "662985"
#guard (solution.part2 largePart1).toOption == some "2663193"
-- A board that is already repaired has nothing left to repair, so it gives the same time.
#guard (solution.part2 sampleRepairedPart2).toOption == some "662985"
#guard (solution.part2 largeRepairedPart2).toOption == some "2663193"
-- The board with no damaged traces of part 1 is already a single loop.
#guard (solution.part2 smallPart1).toOption == some "50104"

end Aoc2026.Day09
