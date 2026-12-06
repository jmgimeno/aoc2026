import Aoc2026.Util.Parse
import Aoc2026.Util.Solution
import Std.Data.HashMap
import Std.Data.HashSet

namespace Aoc2026.Day06

/-! ## Parsing -/

/-- One line of the instruction manual: a light and some of the lights it is connected to.
The line does not have to list all of them: a connection can be given on the other light's
line instead. -/
structure Wires where
  light : Nat
  connected : Array Nat
  deriving Repr, BEq

/-- Reads a line such as `5-7,6,2`: the light, a dash, and a comma-separated list of at
least one light. -/
def Wires.parse (line : String) : Except String Wires := do
  match line.splitOn "-" with
  | [light, connected] =>
    let light ← parseAs Nat light
    let connected ← (connected.splitOn ",").toArray.mapM (parseAs Nat)
    return { light, connected }
  | _ => throw s!"expected one '-': '{line}'"

instance : FromStr Wires := ⟨Wires.parse⟩

#guard (Wires.parse "7-8").toOption == some { light := 7, connected := #[8] }
#guard (Wires.parse "5-7,6,2").toOption == some { light := 5, connected := #[7, 6, 2] }
#guard (Wires.parse "5").toOption.isNone
#guard (Wires.parse "5-").toOption.isNone
#guard (Wires.parse "5-7-6").toOption.isNone
#guard (Wires.parse "5-7,,6").toOption.isNone
#guard (Wires.parse "x-7").toOption.isNone

/-- The instruction manual as read: one `Wires` per line, in the order of the input. -/
structure ParsedGraph where
  lines : Array Wires
  deriving Repr

/-- Reads the instruction manual, one `Wires` per line. -/
def ParsedGraph.parse (input : String) : Except String ParsedGraph := do
  let lines ← parseLines Wires (linesOf input)
  return { lines }

instance : FromStr ParsedGraph := ⟨ParsedGraph.parse⟩

#guard (ParsedGraph.parse "7-8\n5-7,6,2\n").toOption.map (·.lines) ==
  some #[{ light := 7, connected := #[8] }, { light := 5, connected := #[7, 6, 2] }]
#guard (ParsedGraph.parse "7-8\n5\n").toOption.isNone

/-! ## Graph -/

open Std (HashMap HashSet)

/-- The complete graph: `neighbours[l]` holds every light connected to the light `l`, each
once, whichever line gave the connection. Every light appears as a key, including those
with no line of their own. -/
structure Graph where
  neighbours : HashMap Nat (Array Nat)

/-- Adds `b` to the neighbours of `a`, unless it is already there. -/
def Graph.addNeighbour (m : HashMap Nat (Array Nat)) (a b : Nat) : HashMap Nat (Array Nat) :=
  m.alter a fun
    | none => some #[b]
    | some ns => some (if ns.contains b then ns else ns.push b)

/-- Builds the complete graph: each connection `a-b` read is added in both directions, and
a connection given twice, from one end or from both, is kept once. -/
def Graph.ofParsed (p : ParsedGraph) : Graph := Id.run do
  let mut m : HashMap Nat (Array Nat) := {}
  for w in p.lines do
    for c in w.connected do
      m := addNeighbour (addNeighbour m w.light c) c w.light
  return { neighbours := m }

/-- The neighbours of a light, sorted, to compare them in `#guard`. -/
def Graph.neighboursSorted (g : Graph) (l : Nat) : List Nat :=
  (g.neighbours.getD l #[]).toList.mergeSort

/-- The light in the middle of the grid, found by peeling: each round removes every light
with one or two neighbours left, which are the corners of what remains, and the last light
left is the middle one. A light is removed in the round given by its distance to the
nearest corner of the grid, and the middle is the only light at the largest distance.

All the corners of a round are removed together, and only then are the counts of their
neighbours updated. Removing them one at a time could make a light a corner too early.

`none` if the peeling does not end with a single light: a grid with an even side has no
middle light. Each round removes at least one light, so the loop over the number of lights
is long enough, and Lean needs no proof that it terminates. -/
def Graph.middle (g : Graph) : Option Nat := Id.run do
  let mut degree : HashMap Nat Nat := g.neighbours.map fun _ ns => ns.size
  for _ in [0:g.neighbours.size] do
    if degree.size == 1 then
      return degree.keys.head?
    let corners := degree.fold (init := #[]) fun acc l d => if d ≤ 2 then acc.push l else acc
    if corners.isEmpty then
      return none
    for c in corners do
      degree := degree.erase c
    for c in corners do
      for n in g.neighbours.getD c #[] do
        degree := degree.modify n (· - 1)
  return none

/-! ## Solution -/

/-- The ID of the light in the middle of the grid. `Solution.of` expects a part that cannot
fail, so a grid with no middle light gives a message instead of a number. -/
def part1 (parsed : ParsedGraph) : String :=
  match (Graph.ofParsed parsed).middle with
  | some l => toString l
  | none => "no middle light"

/-- A position on the plane. Coordinates are `Int`, like every grid coordinate in the
project. -/
structure Point where
  x : Int
  y : Int
  deriving Repr, BEq, Hashable

instance : ToString Point := ⟨fun p => s!"{p.x},{p.y}"⟩
instance : Add Point := ⟨fun p q => ⟨p.x + q.x, p.y + q.y⟩⟩
instance : Sub Point := ⟨fun p q => ⟨p.x - q.x, p.y - q.y⟩⟩

/-- The neighbours of `l` that are in `alive`. -/
def Graph.neighboursIn (g : Graph) (alive : HashSet Nat) (l : Nat) : Array Nat :=
  (g.neighbours.getD l #[]).filter alive.contains

/-- The position at step `i` of a walk around the ring at depth `k` of an `n` × `n` grid,
starting at its corner `(k, k)` and going first along `y = k`. The ring has side
`s = n - 2k`, so each side takes `s - 1` steps. -/
def ringPoint (k s i : Nat) : Point :=
  let k : Int := k
  let d : Int := s - 1
  let i : Int := i
  if i < d then ⟨k + i, k⟩
  else if i < 2 * d then ⟨k + d, k + (i - d)⟩
  else if i < 3 * d then ⟨k + d - (i - 2 * d), k + d⟩
  else ⟨k, k + d - (i - 3 * d)⟩

#guard (List.range 8).map (ringPoint 0 3) ==
  [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨1, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩]
#guard (List.range 4).map (ringPoint 1 2) == [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨1, 2⟩]

/-- Whether `coords` places the graph as an `n` × `n` grid: every light has a position
with `0 ≤ x, y < n`, no two share one, and connected lights are one step apart. -/
def Graph.isGridPlacement (g : Graph) (coords : HashMap Nat Point) : Bool :=
  let n := g.neighbours.size.sqrt
  let points := coords.fold (init := ({} : HashSet Point)) fun acc _ p => acc.insert p
  coords.size == g.neighbours.size && points.size == coords.size &&
    g.neighbours.toList.all fun (l, ns) =>
      match coords[l]? with
      | none => false
      | some p =>
        0 ≤ p.x && p.x < n && 0 ≤ p.y && p.y < n &&
          ns.all fun m => match coords[m]? with
            | none => false
            | some q => (p.x - q.x).natAbs + (p.y - q.y).natAbs == 1

/-- The coordinates of every light in the grid, relative to one of its corners: the
corner is `(0, 0)` and the grid covers `0 ≤ x, y < n`. Which corner, and which of its
sides is the `x` axis, is arbitrary: the smallest IDs are taken, and the orientation is
for `locate` to fix.

Peels the grid ring by ring. In the grid that remains, the corners are the lights with two
neighbours, and the ring is the lights with fewer than four. Within the ring every light
has two ring neighbours, so the ring is a cycle, and walking around it gives each light its
position with `ringPoint`. The first ring starts at a corner. Each inner ring starts at the
corner next to the light at `(k, k - 1)` of the ring outside it, and goes first towards
the light next to `(k + 1, k - 1)`, so it has the same orientation. When the side is odd,
the last grid is a single light, with no corners.

The walk does not check what it finds: `isGridPlacement` checks the result once, at the
end, whatever went wrong on the way. So `none` if the graph is not a square grid: the number
of lights is not a square, the walk cannot go on, or the coordinates it gives are not a
placement of the grid. -/
def Graph.gridCoords (g : Graph) : Option (HashMap Nat Point) := Id.run do
  let total := g.neighbours.size
  let n := total.sqrt
  if n * n != total then
    return none
  let mut alive : HashSet Nat := g.neighbours.fold (init := {}) fun acc l _ => acc.insert l
  let mut coords : HashMap Nat Point := {}
  let mut lightAt : HashMap Point Nat := {}
  for k in [0:(n + 1) / 2] do
    let s := n - 2 * k
    if s == 1 then
      let [l] := alive.toList | return none
      coords := coords.insert l ⟨k, k⟩
      break
    let degree (l : Nat) : Nat := (g.neighboursIn alive l).size
    let ring : HashSet Nat := alive.fold (init := {}) fun acc l =>
      if degree l < 4 then acc.insert l else acc
    let corners := ring.toList.filter (degree · == 2)
    -- The corner to start from, and the first light after it.
    let start? : Option (Nat × Nat) :=
      if k == 0 then do
        let c ← corners.min?
        let next ← (g.neighboursIn ring c).toList.min?
        return (c, next)
      else do
        let outer ← lightAt[(⟨k, k - 1⟩ : Point)]?
        let outerNext ← lightAt[(⟨k + 1, k - 1⟩ : Point)]?
        let c ← corners.find? fun c => (g.neighbours.getD outer #[]).contains c
        let next ← (g.neighboursIn ring c).find? fun l =>
          (g.neighbours.getD outerNext #[]).contains l
        return (c, next)
    let some (start, first) := start? | return none
    let steps := 4 * (s - 1)
    let mut prev := start
    let mut cur := start
    for i in [0:steps] do
      let p := ringPoint k s i
      coords := coords.insert cur p
      lightAt := lightAt.insert p cur
      let next? := if i == 0 then some first
        else (g.neighboursIn ring cur).find? (· != prev)
      let some next := next? | return none
      prev := cur
      cur := next
    for l in ring do
      alive := alive.erase l
  if g.isGridPlacement coords then some coords else none

/-- The eight orientations of a square: the four rotations by a quarter turn, `(x, y) ↦
(-y, x)`, each with or without a flip, `(x, y) ↦ (-x, y)`. -/
def orientations : List (Point → Point) :=
  let rotate (p : Point) : Point := ⟨-p.y, p.x⟩
  let flip (p : Point) : Point := ⟨-p.x, p.y⟩
  let rotations := [id, rotate, rotate ∘ rotate, rotate ∘ rotate ∘ rotate]
  rotations ++ rotations.map (flip ∘ ·)

-- The eight images of `(1, 2)` are all different.
#guard ((orientations.map (· ⟨1, 2⟩)).map toString).eraseDups.length == 8

/-- The position of the light `target` once the grid is placed so that each light in
`anchors` is at its given position, by a rotation, a flip and a displacement.

Tries the eight orientations. For each one, the first anchor gives the displacement, and
the other anchors check it. `none` unless exactly one orientation fits: with none the
anchors do not describe a placement of this grid, and with more than one the answer would
depend on which is taken. Also `none` if there are no anchors, if the graph is not a
square grid, or if a light is missing. -/
def Graph.locate (g : Graph) (anchors : List (Nat × Point)) (target : Nat) : Option Point := do
  let coords ← g.gridCoords
  let (first, firstAt) ← anchors.head?
  let p ← coords[first]?
  let placements := orientations.filterMap fun orient =>
    let shift := firstAt - orient p
    let place (q : Point) : Point := orient q + shift
    let fits := anchors.all fun (l, pos) => coords[l]?.map place == some pos
    if fits then some place else none
  match placements with
  | [place] => (coords[target]?).map place
  | _ => none

/-- Where the lights 1, 2 and 3 go, for the real input. -/
def anchors : List (Nat × Point) := [(1, ⟨47, 30⟩), (2, ⟨29, 59⟩), (3, ⟨56, 35⟩)]

/-- The coordinates of the light 2026, as `x,y`. Like `part1`, a message instead if there
is no answer. -/
def part2 (parsed : ParsedGraph) : String :=
  match (Graph.ofParsed parsed).locate anchors 2026 with
  | some p => toString p
  | none => "no placement"

def solution : Solution := Solution.of ParsedGraph.parse part1 part2

/-! ## Examples -/

/-- The instruction manual from the statement. It unfolds into this 3 × 3 grid:
```
4--9--2
|  |  |
1--6--5
|  |  |
3--8--7
```
-/
def sample := "7-8\n6-9,8\n1-4,6\n5-7,6,2\n9-2,4\n3-1\n8-3\n"

/-- The graph of the statement's example. -/
def sampleGraph : Option Graph := (ParsedGraph.parse sample).toOption.map Graph.ofParsed

-- Every light is a key, including 2 and 4, which have no line of their own.
#guard sampleGraph.map (·.neighbours.size) == some 9
#guard sampleGraph.map (·.neighboursSorted 6) == some [1, 5, 8, 9]
#guard sampleGraph.map (·.neighboursSorted 2) == some [5, 9]
#guard sampleGraph.map (·.neighboursSorted 4) == some [1, 9]
-- Ours: a connection given from both ends, or twice on one line, is kept once.
#guard ((ParsedGraph.parse "1-2,2\n2-1\n").toOption.map
  (Graph.ofParsed · |>.neighboursSorted 1)) == some [2]

-- The light in the middle of the grid.
#guard (solution.part1 sample).toOption == some "6"

/-- Ours: a manual for an `n` × `n` grid, with lights numbered `1` to `n * n` in reading
order. Each line gives a light's connections to the right and downwards, so the corner at
the bottom right has no line of its own. -/
def gridManual (n : Nat) : String := Id.run do
  let mut lines : Array String := #[]
  for y in [0:n] do
    for x in [0:n] do
      let id := y * n + x + 1
      let mut connected : Array String := #[]
      if x + 1 < n then connected := connected.push (toString (id + 1))
      if y + 1 < n then connected := connected.push (toString (id + n))
      if !connected.isEmpty then
        lines := lines.push s!"{id}-{",".intercalate connected.toList}"
  return "\n".intercalate lines.toList

-- Ours: larger grids, where the middle light is not the only one with four neighbours.
#guard (solution.part1 (gridManual 5)).toOption == some "13"
#guard (solution.part1 (gridManual 7)).toOption == some "25"
#guard (solution.part1 (gridManual 9)).toOption == some "41"
-- Ours: a grid with an even side has no middle light.
#guard (solution.part1 (gridManual 4)).toOption == some "no middle light"

/-- The grid coordinates of `gridManual n`, if they are a valid placement. -/
def gridCoordsValid (manual : String) : Bool :=
  match (ParsedGraph.parse manual).toOption.map Graph.ofParsed with
  | none => false
  | some g => match g.gridCoords with
    | none => false
    | some coords => g.isGridPlacement coords

-- The statement's example: corner 2 at the origin, then 5 along the `x` axis.
#guard (sampleGraph.bind (·.gridCoords) |>.map fun c => [2, 5, 7, 8, 3, 1, 4, 9, 6].map (c[·]?)) ==
  some [some ⟨0, 0⟩, some ⟨1, 0⟩, some ⟨2, 0⟩, some ⟨2, 1⟩, some ⟨2, 2⟩, some ⟨1, 2⟩,
    some ⟨0, 2⟩, some ⟨0, 1⟩, some ⟨1, 1⟩]
#guard gridCoordsValid sample
-- Ours: grids with odd and even sides, including the 2 × 2 at the centre of an even one.
#guard [1, 2, 3, 4, 5, 6, 7, 10].all fun n => gridCoordsValid (gridManual n)
-- Ours: a graph that is not a grid. Five lights in a row are not a square.
#guard !gridCoordsValid "1-2\n2-3\n3-4\n4-5"
-- Ours: a ring of 8 lights with no centre has 8 lights, not a square, and a ring of 9 with
-- a light in the middle connected to only one of them is not a grid.
#guard !gridCoordsValid "1-2\n2-3\n3-4\n4-5\n5-6\n6-7\n7-8\n8-1"
#guard !gridCoordsValid "1-2\n2-3\n3-4\n4-5\n5-6\n6-7\n7-8\n8-1\n9-2"

-- Ours: with only the middle light as an anchor, all eight orientations fit, so there is
-- no single answer.
#guard sampleGraph.bind (·.locate [(6, ⟨0, 0⟩)] 7) == none
-- Ours: anchors that no orientation fits, because 1 and 3 are neighbours.
#guard sampleGraph.bind (·.locate [(1, ⟨0, 0⟩), (3, ⟨5, 5⟩)] 7) == none

-- Part 2, with the example's own anchors and target: the light 7 ends up at 12,22. The
-- real anchors and the light 2026 are built into `part2`, so this tests `locate`.
#guard sampleGraph.bind (·.locate [(1, ⟨11, 20⟩), (2, ⟨10, 22⟩), (3, ⟨12, 20⟩)] 7) ==
  some ⟨12, 22⟩

end Aoc2026.Day06
