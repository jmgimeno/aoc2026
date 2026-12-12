import Std.Data.HashMap
import Aoc2026.Util.Grid
import Aoc2026.Util.MaxHeap
import Aoc2026.Util.Parse
import Aoc2026.Util.Solution

namespace Aoc2026.Day12

/-! ## Parsing -/

/-- A tile of a room deployed in mundane mode. -/
inductive Tile where
  | wall   -- `#`
  | empty  -- `.`
  deriving BEq, Repr, Inhabited

/-- The tile a character stands for, or `none` if it stands for none. -/
def Tile.ofChar? : Char → Option Tile
  | '#' => some .wall
  | '.' => some .empty
  | _ => none

/-- The character of a tile, the inverse of `ofChar?`. -/
def Tile.toChar : Tile → Char
  | .wall => '#'
  | .empty => '.'

instance : ToString Tile := ⟨fun t => t.toChar.toString⟩

/-- Like `ofChar?`, failing with a message on an unknown character. -/
def Tile.parse (c : Char) : Except String Tile :=
  match Tile.ofChar? c with
  | some t => pure t
  | none => throw s!"unknown tile '{c}'"

/-- A room type: its name, its map of room names for recursive mode, and its walls and
empty spaces for mundane mode. Both maps are square. -/
structure Room where
  name : Char
  recursive : Grid Char
  mundane : Grid Tile

/-- The schematic: every room type, by name. -/
structure Schematic where
  rooms : Std.HashMap Char Room

/-- The name in a header line `Room "T":`. -/
def parseHeader (line : String) : Except String Char :=
  match line.toList with
  | ['R', 'o', 'o', 'm', ' ', '"', c, '"', ':'] => pure c
  | _ => throw s!"expected a header like Room \"T\":, found \"{line}\""

/-- Reads a grid and checks that it is square. -/
def parseSquare {α : Type} (f : Char → Except String α) (what : String) (lines : Array String) :
    Except String (Grid α) := do
  let chars ← Grid.parse id ("\n".intercalate lines.toList)
  unless chars.width == chars.height do
    throw s!"the {what} map is {chars.width} × {chars.height}, not square"
  let cells ← chars.cells.mapM f
  return { chars with cells }

/-- Reads one room from its three groups of lines: the header, the map of names for
recursive mode, and the map of tiles for mundane mode. -/
def Room.parse (header recursive mundane : Array String) : Except String Room := do
  let #[headerLine] := header
    | throw s!"expected a single header line, found {header.size} lines"
  let name ← parseHeader headerLine
  let recursive ← parseSquare pure "recursive" recursive
  let mundane ← parseSquare Tile.parse "mundane" mundane
  return { name, recursive, mundane }

/-- The groups of lines separated by blank lines. -/
def groupsOf (input : String) : Array (Array String) :=
  let groups := (linesOf input).foldl (init := #[#[]]) fun acc line =>
    if line.trimAscii.isEmpty then acc.push #[] else acc.modify (acc.size - 1) (·.push line)
  groups.filter (!·.isEmpty)

/-- Reads every room, three groups of lines each. Fails on a repeated name, on a name used
in a recursive map but never defined, and if there is no room `T`, where the workshop
starts. -/
def Schematic.parse (input : String) : Except String Schematic := do
  let groups := groupsOf input
  unless groups.size % 3 == 0 do
    throw s!"expected three groups of lines per room, found {groups.size} groups"
  let mut rooms : Std.HashMap Char Room := {}
  for k in [0:groups.size / 3] do
    let room ← match Room.parse groups[3 * k]! groups[3 * k + 1]! groups[3 * k + 2]! with
      | .ok room => pure room
      | .error e => throw s!"room {k + 1}: {e}"
    if rooms.contains room.name then
      throw s!"room \"{room.name}\" is defined twice"
    rooms := rooms.insert room.name room
  for room in rooms.values do
    for c in room.recursive.cells do
      unless rooms.contains c do
        throw s!"room \"{room.name}\" uses room \"{c}\", which is not defined"
  unless rooms.contains 'T' do
    throw "there is no room \"T\""
  return { rooms }

instance : FromStr Schematic := ⟨Schematic.parse⟩
/-! ## Descriptions

A block of the workshop, a single room or a room after some recursive expansions, is
described by its doors, the empty tiles on its border, and the fewest steps between each
pair of them inside the block. A door that reaches no other door is left out: a shortest
path that enters a block must leave it through another door. -/

/-- A side of a square block. -/
inductive Side where
  | north | east | south | west
  deriving BEq, Repr, Inhabited

/-- A door: the side it is on, and its position along that side, counted from the top or
from the left. An empty corner tile is on two sides, so it is two doors, 0 steps apart. -/
structure Door where
  side : Side
  offset : Nat
  deriving BEq, Repr, Inhabited

/-- The position of a door in a block with `size` tiles per side, with `(0, 0)` at the
block's top-left corner. -/
def Door.pos (size : Nat) (d : Door) : Pos :=
  match d.side with
  | .north => ⟨d.offset, 0⟩
  | .south => ⟨d.offset, size - 1⟩
  | .west => ⟨0, d.offset⟩
  | .east => ⟨size - 1, d.offset⟩

/-- A block: its size in tiles, its doors, and `dist[i][j]`, the fewest steps from door
`i` to door `j` inside the block, or `none` if there is no path. -/
structure Description where
  size : Nat
  doors : Array Door
  dist : Array (Array (Option Nat))
  deriving BEq, Repr, Inhabited

/-- The fewest steps from `start` to every tile of the room, `none` for walls and for tiles
it cannot reach. A breadth-first search, one layer at a time. -/
def stepsFrom (room : Grid Tile) (start : Pos) : Grid (Option Nat) := Id.run do
  let mut steps : Array (Option Nat) := Array.replicate room.cells.size none
  let index (p : Pos) : Nat := p.y.toNat * room.width + p.x.toNat
  steps := steps.set! (index start) (some 0)
  let mut frontier := #[start]
  for d in [1:room.cells.size] do
    if frontier.isEmpty then break
    let mut next := #[]
    for p in frontier do
      for q in room.neighbors4 p do
        if room.getD q .wall == .empty && steps[index q]! == none then
          steps := steps.set! (index q) (some d)
          next := next.push q
    frontier := next
  return { room with cells := steps }

/-- The doors of a square room: its empty border tiles, side by side. -/
def roomDoors (room : Grid Tile) : Array Door :=
  let n := room.width
  let sides := #[Side.north, .east, .south, .west]
  sides.flatMap fun side =>
    ((Array.range n).map fun offset => ({ side, offset } : Door)).filter fun d =>
      room.getD (d.pos n) .wall == .empty

/-- The description with doors `all` and distances `allDist`, keeping only the doors that
reach at least one other door. -/
def Description.prune (size : Nat) (all : Array Door) (allDist : Array (Array (Option Nat))) :
    Description :=
  let keep := (Array.range all.size).filter fun i =>
    (Array.range all.size).any fun j => j != i && (allDist[i]![j]!).isSome
  { size
    doors := keep.map (all[·]!)
    dist := keep.map fun i => keep.map fun j => allDist[i]![j]! }

/-- The description of a room deployed in mundane mode: one breadth-first search from each
door. -/
def Description.ofMundane (room : Grid Tile) : Description :=
  let n := room.width
  let all := roomDoors room
  let allDist := all.map fun from_ =>
    let steps := stepsFrom room (from_.pos n)
    all.map fun to => (steps.get? (to.pos n)).join
  Description.prune n all allDist

/-- A node of the graph that `combine` searches: a number from 0 for each door of each child
of the block. An `abbrev`, so it is a `Nat` everywhere, and the name only says what the
number means. -/
abbrev Node := Nat

/-- An entry of Dijkstra's queue. The order is reversed, so that `MaxHeap` gives the entry
with the fewest steps first. -/
structure QueueEntry where
  steps : Nat
  node : Node

instance : Ord QueueEntry := ⟨fun a b => compare b.steps a.steps⟩

/-- The fewest steps from `source` to every node of a graph, or `none` for the nodes it
cannot reach. Dijkstra's algorithm.

The graph has the nodes `0` to `adj.size - 1`. `adj[n]` lists the edges that leave node `n`,
each as a pair `(to, steps)`: the node it reaches, and how many steps it takes. The result
is indexed the same way: `best[n]` is the fewest steps from `source` to node `n`.

`heap` is moved out of its variable before `pop?`: with `heap.pop? | break`, the `break`
branch keeps it alive, and every `pop?` copies the heap (CLAUDE.md, day 10). -/
def shortestFrom (adj : Array (Array (Node × Nat))) (source : Node) : Array (Option Nat) :=
    Id.run do
  let mut best : Array (Option Nat) := (Array.replicate adj.size none).set! source (some 0)
  let mut heap : MaxHeap QueueEntry := MaxHeap.empty.push ⟨0, source⟩
  repeat
    let h := heap
    heap := {}
    let some (e, rest) := h.pop? | break
    heap := rest
    -- A stale entry: a shorter path to this node was found after it was pushed.
    if best[e.node]!.any (· < e.steps) then continue
    for (to, w) in adj[e.node]! do
      let steps := e.steps + w
      if best[to]!.all (steps < ·) then
        best := best.set! to (some steps)
        heap := heap.push ⟨steps, to⟩
  return best

/-- A block being combined: a square of children, each a room at the level below, and a
number for each of their doors, the nodes of the graph that `combine` searches. -/
structure Block where
  /-- Children per side. -/
  width : Nat
  /-- Tiles per side of each child. All children must have the same size. -/
  childSize : Nat
  /-- The children's descriptions, row by row. -/
  kids : Array Description
  /-- The doors of child `c` are the nodes `base[c]`, `base[c] + 1`, …, in the order of its
  description. A child with no doors takes no numbers. -/
  base : Array Node
  /-- The number of nodes: the doors of all the children. -/
  nodes : Nat

/-- The block whose children are the rooms named in `names`, each one described by `child`,
with its doors numbered. -/
def Block.of (names : Grid Char) (child : Char → Description) : Block :=
  let kids := names.cells.map child
  let (base, nodes) := kids.foldl (init := (#[], 0)) fun (base, total) k =>
    (base.push total, total + k.doors.size)
  { width := names.width, childSize := (kids[0]?.map (·.size)).getD 0, kids, base, nodes }

/-- The edges inside the children, as `(from, to, steps)`: one for each pair of doors of a
child that its description connects.

The edge functions are loops that push into one array. Written with nested `flatMap`, they
built many small arrays, and part 1 took 128 ms instead of 100 ms. -/
def Block.innerEdges (b : Block) : Array (Node × Node × Nat) := Id.run do
  let mut edges := #[]
  for c in [0:b.kids.size] do
    let k := b.kids[c]!
    for i in [0:k.doors.size] do
      for j in [0:k.doors.size] do
        if i != j then
          if let some steps := k.dist[i]![j]! then
            edges := edges.push (b.base[c]! + i, b.base[c]! + j, steps)
  return edges

/-- Appends to `edges` the crossings between child `c` and child `c'`, its neighbour beyond
side `out`, in both directions: one step from each door of `c` on side `out` to the door of
`c'` on the opposite side `into` at the same offset. The offsets match because the children
have the same size. -/
def Block.facing (b : Block) (edges : Array (Node × Node × Nat)) (c c' : Nat) (out into : Side) :
    Array (Node × Node × Nat) := Id.run do
  let mut edges := edges
  let k := b.kids[c]!
  for i in [0:k.doors.size] do
    let d := k.doors[i]!
    if d.side == out then
      if let some j := b.kids[c']!.doors.findIdx? fun e => e.side == into && e.offset == d.offset then
        edges := edges.push (b.base[c]! + i, b.base[c']! + j, 1)
        edges := edges.push (b.base[c']! + j, b.base[c]! + i, 1)
  return edges

/-- The crossings between neighbouring children: each child with the one to its east and the
one to its south, so that each pair of neighbours is visited once. -/
def Block.crossings (b : Block) : Array (Node × Node × Nat) := Id.run do
  let n := b.width
  let mut edges := #[]
  for c in [0:b.kids.size] do
    if c % n + 1 < n then edges := b.facing edges c (c + 1) .east .west
    if c / n + 1 < n then edges := b.facing edges c (c + n) .south .north
  return edges

/-- The graph of the block as adjacency lists, the form `shortestFrom` takes: `adj[n]` holds
`(to, steps)` for each edge that leaves node `n`. -/
def Block.graph (b : Block) : Array (Array (Node × Nat)) :=
  (b.innerEdges ++ b.crossings).foldl (init := Array.replicate b.nodes #[])
    fun adj (from_, to, steps) => adj.modify from_ (·.push (to, steps))

/-- The doors of the block on `side`, each with its node: the doors on that side of the
children along it, at offset `position × childSize + offset`. -/
def Block.border (b : Block) (side : Side) : Array (Door × Node) :=
  let n := b.width
  (Array.range n).flatMap fun t =>
    let c := match side with
      | .north => t
      | .south => (n - 1) * n + t
      | .west => t * n
      | .east => t * n + n - 1
    let k := b.kids[c]!
    (Array.range k.doors.size).filterMap fun i =>
      let d := k.doors[i]!
      if d.side == side then some ({ side, offset := t * b.childSize + d.offset }, b.base[c]! + i)
      else none

/-- The description of a block whose children are the rooms named in `names`, each one
described by `child`. All children must have the same size.

The graph has a node for each door of each child. Its edges are the distances inside each
child, and one step between two facing doors of neighbouring children. A shortest path may
go in and out of a child several times, and Dijkstra finds it, so a child's description
only needs the distances inside the child. One search from each door of the block fills
one row of its matrix. -/
def Description.combine (names : Grid Char) (child : Char → Description) : Description :=
  let b := Block.of names child
  let adj := b.graph
  let all := #[Side.north, .east, .south, .west].flatMap b.border
  let allDist := all.map fun (_, from_) =>
    let best := shortestFrom adj from_
    all.map fun (_, to) => best[to]!
  Description.prune (b.width * b.childSize) (all.map (·.1)) allDist

/-! ## Part 1 -/

/-- The description of every room at level `k`. Level 0 is the room deployed in mundane
mode. Level `k + 1` is the room's recursive map with every child at level `k`, so it is the
room after `k` recursive expansions, with every room then deployed in mundane mode. Each
level is built once from the one below.

Every level has an entry for every room, and the parser rejects a name that is used but not
defined, so a child is always found: `childLevel[·]!` states that, and would print a panic
if it were ever broken. -/
def Schematic.descriptions (s : Schematic) : Nat → Std.HashMap Char Description
  | 0 => s.rooms.fold (init := {}) fun m name room =>
    m.insert name (Description.ofMundane room.mundane)
  | k + 1 =>
    let childLevel := s.descriptions k
    s.rooms.fold (init := {}) fun m name room =>
      m.insert name (Description.combine room.recursive (childLevel[·]!))

/-- The fewest steps from the leftmost column to the rightmost one, after `expansions`
recursive expansions of room `T` and the deployment of every room in mundane mode.

The workshop is room `T` at level `expansions + 1`. Its doors on the west side are the empty
tiles of the leftmost column, and those on the east side the empty tiles of the rightmost
column, so the answer is the smallest distance from one to the other. A door that reaches no
other door was pruned, but it could not be on a crossing anyway. -/
def fewestSteps (schematic : Schematic) (expansions : Nat) : Nat :=
  match schematic.rooms.get? 'T' with
  | none => panic! "there is no room T"
  | some t =>
    let childLevel := schematic.descriptions expansions
    let workshop := Description.combine t.recursive (childLevel[·]!)
    let sideOf (side : Side) :=
      (Array.range workshop.doors.size).filter (workshop.doors[·]!.side == side)
    let crossings := (sideOf .west).flatMap fun i =>
      (sideOf .east).filterMap fun j => workshop.dist[i]![j]!
    match crossings.min? with
    | some steps => steps
    | none => panic! "no path crosses the workshop"

def part1 (schematic : Schematic) : Nat := fewestSteps schematic 8

/-! ## Part 2 -/

/-- Day 12 is the last puzzle, and its part 2 has no question. -/
def part2 (_schematic : Schematic) : String := "no part 2 on the last day"

def solution : Solution := Solution.of Schematic.parse part1 part2

/-! ## Examples from the statement, part 1 -/

/-- The example schematic: rooms `T`, `t`, `9` and `2`. -/
def sample := "Room \"T\":

92tt9
2929t
TTt2T
ttt29
99t9t

##.##
##..#
..#..
#...#
##.##


Room \"t\":

t9tt9
9t2tt
t9t9t
tt22t
9tt29

##.##
##..#
..#..
#..##
##.##


Room \"9\":

92229
ttt9t
t2ttt
t9t29
9tt9t

##.##
###.#
..#..
#.###
##.##


Room \"2\":

92299
222t2
222t2
9t222
29229

##.##
#..##
..#..
##..#
##.##
"

/-- Room `T`'s map of names with every room deployed in mundane mode, with no recursive
expansion: 25 × 25. -/
def sampleDeployed := "##.####.####.####.####.##
###.##..####..###..####.#
..#....#....#....#....#..
#.#####..##..###..###.###
##.####.####.####.####.##
##.####.####.####.####.##
#..#####.##..#####.###..#
..#....#....#....#....#..
##..##.#####..##.####..##
##.####.####.####.####.##
##.####.####.####.####.##
##..###..###..##..####..#
..#....#....#....#....#..
#...##...##..####..##...#
##.####.####.####.####.##
##.####.####.####.####.##
##..###..###..##..#####.#
..#....#....#....#....#..
#..###..###..####..##.###
##.####.####.####.####.##
##.####.####.####.####.##
###.####.###..####.###..#
..#....#....#....#....#..
#.####.####..###.####..##
##.####.####.####.####.##
"

/-- Room `T`'s map of names after one recursive expansion: 25 × 25 names. -/
def sampleExpandedOnce := "9222992299t9tt9t9tt992229
ttt9t222t29t2tt9t2ttttt9t
t2ttt222t2t9t9tt9t9tt2ttt
t9t299t222tt22ttt22tt9t29
9tt9t292299tt299tt299tt9t
92299922299229992229t9tt9
222t2ttt9t222t2ttt9t9t2tt
222t2t2ttt222t2t2tttt9t9t
9t222t9t299t222t9t29tt22t
292299tt9t292299tt9t9tt29
92tt992tt9t9tt99229992tt9
2929t2929t9t2tt222t22929t
TTt2TTTt2Tt9t9t222t2TTt2T
ttt29ttt29tt22t9t222ttt29
99t9t99t9t9tt292922999t9t
t9tt9t9tt9t9tt99229992229
9t2tt9t2tt9t2tt222t2ttt9t
t9t9tt9t9tt9t9t222t2t2ttt
tt22ttt22ttt22t9t222t9t29
9tt299tt299tt29292299tt9t
9222992229t9tt992229t9tt9
ttt9tttt9t9t2ttttt9t9t2tt
t2tttt2tttt9t9tt2tttt9t9t
t9t29t9t29tt22tt9t29tt22t
9tt9t9tt9t9tt299tt9t9tt29
"

-- The parser reads the four rooms, and both maps of room `T`.
#guard (Schematic.parse sample).toOption.map (·.rooms.size) == some 4
#guard ((Schematic.parse sample).toOption.bind (·.rooms.get? 'T')).map
    (fun r => (toString r.recursive, toString r.mundane)) ==
  some ("92tt9\n2929t\nTTt2T\nttt29\n99t9t", "##.##\n##..#\n..#..\n#...#\n##.##")

/-- A one-room schematic, to test what the parser rejects. -/
def oneRoom (header recursive mundane : String) : String :=
  s!"{header}\n\n{recursive}\n\n{mundane}\n"

#guard (Schematic.parse (oneRoom "Room \"T\":" "TT\nTT" "#.\n.#")).toOption.isSome
-- No room `T`.
#guard (Schematic.parse (oneRoom "Room \"A\":" "AA\nAA" "#.\n.#")).toOption.isNone
-- A name that is not defined.
#guard (Schematic.parse (oneRoom "Room \"T\":" "TX\nTT" "#.\n.#")).toOption.isNone
-- A map that is not square.
#guard (Schematic.parse (oneRoom "Room \"T\":" "TT\nTT" "#.#\n.#.")).toOption.isNone
-- An unknown tile.
#guard (Schematic.parse (oneRoom "Room \"T\":" "TT\nTT" "#.\n.x")).toOption.isNone
-- A malformed header.
#guard (Schematic.parse (oneRoom "Room T:" "TT\nTT" "#.\n.#")).toOption.isNone
-- A room defined twice.
#guard (Schematic.parse (oneRoom "Room \"T\":" "TT\nTT" "#.\n.#" ++ "\n" ++
  oneRoom "Room \"T\":" "TT\nTT" "#.\n.#")).toOption.isNone

/-- The description of a sample room in mundane mode. -/
def sampleDescription (name : Char) : Option Description :=
  ((Schematic.parse sample).toOption.bind (·.rooms.get? name)).map
    (Description.ofMundane ·.mundane)

-- Room `T` has a door in the middle of each side. The distances were counted by hand on
-- its map: north to east is 4 steps, north to west 8, and so on.
#guard (sampleDescription 'T').map (·.doors) == some
  #[{ side := .north, offset := 2 }, { side := .east, offset := 2 },
    { side := .south, offset := 2 }, { side := .west, offset := 2 }]
#guard (sampleDescription 'T').map (·.dist) == some
  #[#[some 0, some 4, some 6, some 8],
    #[some 4, some 0, some 4, some 6],
    #[some 6, some 4, some 0, some 4],
    #[some 8, some 6, some 4, some 0]]

-- In room `9` every door is closed off from the others, so none is kept.
#guard (sampleDescription '9').map (·.doors.size) == some 0

-- `sampleDeployed` is room `T` with every room of its map deployed in mundane mode, so its
-- description, computed tile by tile, must equal the one combined from the descriptions of
-- the four mundane rooms.
#guard (do
    let s ← (Schematic.parse sample).toOption
    let t ← s.rooms.get? 'T'
    let deployed ← (parseSquare Tile.parse "deployed" (linesOf sampleDeployed)).toOption
    let child (c : Char) := ((s.rooms.get? c).map (Description.ofMundane ·.mundane)).getD default
    pure (Description.combine t.recursive child == Description.ofMundane deployed)) == some true

-- With no recursive expansion, the fewest steps across the 25 × 25 map are 40.
#guard (Schematic.parse sample).toOption.map (fewestSteps · 0) == some 40

-- After eight recursive expansions, the map is 9765625 × 9765625, and the fewest steps
-- are 19472200.
#guard (solution.part1 sample).toOption == some "19472200"

end Aoc2026.Day12
