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

/-- Whether a tile may connect in direction `dir`: `0` up, `1` right, `2` down, `3` left. A
damaged trace may still connect anywhere, an obstruction nowhere. A `match` on numbers
instead of `connects`, which searches the `Pos` offsets in `connections`. -/
@[inline] def Tile.opensTo : Tile → Nat → Bool
  | .damaged, _ => true
  | .obstruction, _ => false
  | .vertical, d => d == 0 || d == 2
  | .horizontal, d => d == 1 || d == 3
  | .downRight, d => d == 2 || d == 1
  | .downLeft, d => d == 2 || d == 3
  | .upRight, d => d == 0 || d == 1
  | .upLeft, d => d == 0 || d == 3

/-- The index in `cells` of the neighbour of index `i` in direction `dir`, numbered as in
`Tile.opensTo`, or `none` off the board. It relies on `Grid` storing its cells row by row. -/
@[inline] def neighbourIndex (width size i dir : Nat) : Option Nat :=
  match dir with
  | 0 => if i ≥ width then some (i - width) else none
  | 1 => if (i + 1) % width != 0 then some (i + 1) else none
  | 2 => if i + width < size then some (i + width) else none
  | _ => if i % width != 0 then some (i - 1) else none

/-- The six shapes, each with the two directions it connects, numbered as in `opensTo`. -/
def shapeDirs : Array (Tile × Nat × Nat) :=
  shapes.map fun t =>
    let ds := (List.range 4).filter t.opensTo
    (t, ds[0]!, ds[1]!)

#guard shapeDirs.size == 6 && shapeDirs.all fun (t, a, b) => a < b && t.opensTo a && t.opensTo b

/-- What is known about the connections of the board, and which cells they already join.

- `state` holds, for each cell `i` and direction `d`, at index `4 * i + d`: `0` unknown,
  `1` connected, `2` not connected. Both sides of a connection always agree.
- `parent` and `size` are a union-find over the cells: two cells have the same root when
  the connections known so far join them into one path.
- `degree` counts the known connections of each cell, and `connected` all of them.

The arrays are only ever updated after destructuring the structure, so that each has a single
owner and is updated in place. Writing `{ l with state := l.state.set! … }` would keep `l`,
and with it the array, alive during the `set!`, and copy the whole array on every update. -/
structure Links where
  state : ByteArray
  parent : Array Nat
  size : Array Nat
  degree : Array Nat
  connected : Nat

/-- The root of cell `i` in the union-find. Union by size keeps the trees shallow, so there is
no path compression. -/
def Links.root (l : Links) (i : Nat) : Nat := Id.run do
  let mut a := i
  for _ in [0:l.parent.size] do
    let p := l.parent[a]!
    if p == a then break
    a := p
  return a

/-- Records that cell `i` connects to its neighbour `j`, in direction `d` from `i`. -/
def Links.connect (l : Links) (i j d : Nat) : Links :=
  let ri := l.root i
  let rj := l.root j
  let { state, parent, size, degree, connected } := l
  let state := (state.set! (4 * i + d) 1).set! (4 * j + (d + 2) % 4) 1
  let degree := (degree.modify i (· + 1)).modify j (· + 1)
  if ri == rj then
    { state, parent, size, degree, connected := connected + 1 }
  else
    let (big, small) := if size[ri]! ≥ size[rj]! then (ri, rj) else (rj, ri)
    let added := size[small]!
    { state, degree, connected := connected + 1, parent := parent.set! small big,
      size := size.modify big (· + added) }

/-- Records that cell `i` does not connect to its neighbour `j`, in direction `d` from `i`. -/
def Links.disconnect (l : Links) (i j d : Nat) : Links :=
  let { state, parent, size, degree, connected } := l
  { state := (state.set! (4 * i + d) 2).set! (4 * j + (d + 2) % 4) 2,
    parent, size, degree, connected }

/-- Whether cell `i` still has a connection of unknown state. -/
def Links.undecided (l : Links) (i : Nat) : Bool :=
  l.state.get! (4 * i) == 0 || l.state.get! (4 * i + 1) == 0 ||
    l.state.get! (4 * i + 2) == 0 || l.state.get! (4 * i + 3) == 0

/-- The board, as the deduction sees it: its cells, and how many must be on the loop. -/
structure Ctx where
  width : Nat
  cells : Array Tile
  total : Nat

/-- The neighbour of cell `i` in direction `d`, if it is on the board and not an obstruction. -/
@[inline] def Ctx.neighbour (c : Ctx) (i d : Nat) : Option Nat :=
  (neighbourIndex c.width c.cells.size i d).filter (c.cells[·]! != .obstruction)

/-- The links that the board states: a direction with no neighbour is not connected, and
each known trace fixes its four directions. `none` if two traces disagree about the
connection between them, or a trace points off the board or into an obstruction. -/
def Links.ofBoard (c : Ctx) : Option Links := Id.run do
  let n := c.cells.size
  let mut l : Links := { state := ByteArray.mk (Array.replicate (4 * n) 0),
                         parent := Array.range n, size := Array.replicate n 1,
                         degree := Array.replicate n 0, connected := 0 }
  for i in [0:n] do
    let t := c.cells[i]!
    if t == .obstruction then continue
    for d in [0:4] do
      match c.neighbour i d with
      | none =>
        if t != .damaged && t.opensTo d then return none
        let { state, parent, size, degree, connected } := l
        l := { state := state.set! (4 * i + d) 2, parent, size, degree, connected }
      | some j =>
        if t == .damaged then continue
        let want : UInt8 := if t.opensTo d then 1 else 2
        let st := l.state.get! (4 * i + d)
        if st == 0 then
          l := if want == 1 then l.connect i j d else l.disconnect i j d
        else if st != want then
          return none
  return some l

/-- The neighbours that shape `(a, b)` at cell `i` would newly connect, or `none` if the
shape contradicts a known connection, points off the board or into an obstruction, or gives
a neighbour a third connection. -/
def newNeighbours (c : Ctx) (l : Links) (i a b : Nat) : Option (Array Nat) := Id.run do
  let mut fresh : Array Nat := #[]
  for d in [0:4] do
    let wanted := d == a || d == b
    let st := l.state.get! (4 * i + d)
    if (wanted && st == 2) || (!wanted && st == 1) then return none
    if wanted && st == 0 then
      match c.neighbour i d with
      | none => return none
      | some j => if l.degree[j]! ≥ 2 then return none else fresh := fresh.push j
  return some fresh

/-- Whether connecting cell `i` to `fresh` joins two cells already on the same path, when
that is not the very last connection, the one that closes the loop through all `total`
cells. -/
def closesEarly (c : Ctx) (l : Links) (i : Nat) (fresh : Array Nat) : Bool := Id.run do
  let ri := l.root i
  let mut roots := #[ri]
  let mut joined := l.size[ri]!
  let mut closes := false
  for j in fresh do
    let rj := l.root j
    if roots.contains rj then
      closes := true
    else
      roots := roots.push rj
      joined := joined + l.size[rj]!
  let last := joined == c.total && l.connected + fresh.size == c.total
  return closes && !last

/-- The shapes that cell `i` may still take, as their two directions. -/
def allowedShapes (c : Ctx) (l : Links) (i : Nat) : Array (Nat × Nat) :=
  shapeDirs.filterMap fun (_, a, b) =>
    match newNeighbours c l i a b with
    | some fresh => if fresh.isEmpty || !closesEarly c l i fresh then some (a, b) else none
    | none => none

/-- `some true` if every shape in `options` uses direction `d`, `some false` if none does,
`none` if they disagree. -/
def forced (options : Array (Nat × Nat)) (d : Nat) : Option Bool :=
  if options.all fun (a, b) => a == d || b == d then some true
  else if options.all fun (a, b) => a != d && b != d then some false
  else none

/-- Records every unknown connection of cell `i`, from direction `d` on, that all the
`options` agree on, and adds the neighbours across them to `touched`.

A recursion rather than a `for`. A `for` that changes `l` and `touched` carries them in a
pair, and builds a new pair for each direction. It did not copy `l`, but it made part 2
about 3% slower. -/
def record (c : Ctx) (i : Nat) (options : Array (Nat × Nat)) (d : Nat) (l : Links)
    (touched : Array Nat) : Links × Array Nat :=
  if d < 4 then
    if l.state.get! (4 * i + d) == 0 then
      match c.neighbour i d with
      | some j =>
        match forced options d with
        | some true => record c i options (d + 1) (l.connect i j d) (touched.push j)
        | some false => record c i options (d + 1) (l.disconnect i j d) (touched.push j)
        | none => record c i options (d + 1) l touched
      | none => record c i options (d + 1) l touched
    else
      record c i options (d + 1) l touched
  else
    (l, touched)
termination_by 4 - d

/-- Deduces what it can at cell `i`, which has a connection of unknown state: keeps the shapes
that agree with what is known and do not close a loop too early, and records every connection
they all agree on. Returns `none` if no shape is left, otherwise the links and the neighbours
across the connections that changed, which are none if nothing changed. -/
def step (c : Ctx) (l : Links) (i : Nat) : Option (Links × Array Nat) :=
  let options := allowedShapes c l i
  if options.isEmpty then none else some (record c i options 0 l #[])

/-- Runs `step` on the cells of `pending` until it is empty, adding back each cell whose
connections changed, and the neighbours across them. `none` on a contradiction.

`pending` may hold a cell twice, or a cell already decided, which is skipped. Both rules only
make forced deductions, so the order of the cells does not change the result: taking them
from the end is only the cheapest way with an `Array`.

A recursion rather than a `for`, so that `l` is passed on directly. A `for` that changes
`l` and the pending cells together carries them in a tuple, which still held `l` when `step`
received it: `l` was shared, and every update in `connect` copied its arrays. That made the
deduction about 70 times slower. The fuel only bounds the work: when it runs out, the full
pass in `settle` picks up what is left. -/
def drain (c : Ctx) (fuel : Nat) (l : Links) (pending : Array Nat) : Option Links :=
  match fuel with
  | 0 => some l
  | fuel + 1 =>
    match pending.back? with
    | none => some l
    | some i =>
      let pending := pending.pop
      if l.undecided i then
        match step c l i with
        | none => none
        | some (l, touched) =>
          let pending :=
            if touched.isEmpty then pending else touched.foldl (·.push ·) (pending.push i)
          drain c fuel l pending
      else
        drain c fuel l pending

/-- One `step` on every undecided cell from `i` on, collecting the cells to check again. -/
def fullPass (c : Ctx) (i : Nat) (l : Links) (pending : Array Nat) :
    Option (Links × Array Nat) :=
  if i < c.cells.size then
    if c.cells[i]! != .obstruction && l.undecided i then
      match step c l i with
      | none => none
      | some (l, touched) =>
        let pending :=
          if touched.isEmpty then pending else touched.foldl (·.push ·) (pending.push i)
        fullPass c (i + 1) l pending
    else
      fullPass c (i + 1) l pending
  else
    some (l, pending)
termination_by c.cells.size - i

/-- Deduces until nothing changes. It only adds connections to `l`, never removes or changes
one, so what it returns includes everything `l` already knew.

A change only rechecks the cells next to it, but the loop rule can also change what a cell
far away may do, when two paths merge. So once `pending` is empty, a full pass looks at
every undecided cell, and refills it. On the input
there are three full passes. Each round changes at least one connection, so `rounds` only
needs to exceed the number of connections. -/
def settle (c : Ctx) (rounds : Nat) (l : Links) (pending : Array Nat) : Option Links :=
  match rounds with
  | 0 => some l
  | rounds + 1 =>
    match drain c (16 * c.cells.size) l pending with
    | none => none
    | some l =>
      match fullPass c 0 l #[] with
      | none => none
      | some (l, pending) => if pending.isEmpty then some l else settle c rounds l pending

/-- The board with every damaged trace repaired so that all traces form a single closed
loop, or `none` if the deduction cannot finish.

There is no search: the local rule of part 1, applied to connections rather than whole
cells, plus one global rule, that no connection may close a loop before it goes through
every cell. A union-find tells which cells are already on the same path. On the examples
and on the input this deduces every connection, so no choice is ever made.

Both rules hold for any repair, so every repair agrees with every deduction. Since the
deduction fixes every cell, the repair it finds is the only one. It is a single loop:
every cell has two connections, and the only loop allowed to close goes through all of
them.

The deduction is not complete in general: finding such a loop is NP-complete. On a board it
cannot finish, `deduceGlobal` returns `none` instead of searching. -/
def deduceGlobal (board : Board) : Option Board := do
  let cells := board.cells
  let c : Ctx := { width := board.width, cells,
                   total := board.count (· != .obstruction) }
  let known ← Links.ofBoard c
  let pending := (Array.range cells.size).filter fun i =>
    cells[i]! != .obstruction && known.undecided i
  let known ← settle c (2 * cells.size + 2) known pending
  let repaired ← (Array.range cells.size).mapM fun i =>
    if cells[i]! == .obstruction then some Tile.obstruction
    else
      let ds := (List.range 4).filter fun d => known.state.get! (4 * i + d) == 1
      match shapeDirs.find? fun (_, a, b) => ds == [a, b] with
      | some (t, _, _) => some t
      | none => none
  return { board with cells := repaired }

/-- The print time of the fully repaired board. It panics if the deduction cannot repair the
board, which does not happen with the examples or the input.

It starts from the board as given, without `deduceLocal`: `deduceGlobal` applies the same
local rule, over connections, so running part 1's deduction first only repeated work. On the
input that halved the time of part 2. -/
def part2 (board : Board) : Nat :=
  match deduceGlobal board with
  | some repaired => printTime repaired
  | none => panic! "the deduction cannot repair the board"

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
#guard (Board.parse samplePart1).toOption.map (fun b => (deduceGlobal b).map toString) ==
  some (some sampleRepairedPart2)
#guard (Board.parse largePart1).toOption.map (fun b => (deduceGlobal b).map toString) ==
  some (some largeRepairedPart2)
-- What `deduceGlobal` returns is a single loop. `part2` used to check it on every input,
-- including the real one. Now it is checked here, on the examples.
#guard (Board.parse samplePart1).toOption.map (fun b => (deduceGlobal b).map isSingleLoop) ==
  some (some true)
#guard (Board.parse largePart1).toOption.map (fun b => (deduceGlobal b).map isSingleLoop) ==
  some (some true)

-- Ours: a 4 × 4 board of damaged traces has several repairs, so no deduction can choose
-- one, and `deduceGlobal` gives up instead of searching. A 2 × 3 board has a single repair,
-- its border, which the deduction finds.
#guard (deduceGlobal (Grid.replicate 4 4 .damaged)).isNone
#guard (deduceGlobal (Grid.replicate 3 2 .damaged)).map toString ==
  some "F-7\nL-J"

#guard (solution.part2 samplePart1).toOption == some "662985"
#guard (solution.part2 largePart1).toOption == some "2663193"
-- A board that is already repaired has nothing left to repair, so it gives the same time.
#guard (solution.part2 sampleRepairedPart2).toOption == some "662985"
#guard (solution.part2 largeRepairedPart2).toOption == some "2663193"
-- The board with no damaged traces of part 1 is already a single loop.
#guard (solution.part2 smallPart1).toOption == some "50104"

end Aoc2026.Day09
