import Aoc2026.Util.Parse
import Aoc2026.Util.Solution

namespace Aoc2026.Day03

/-! ## Parsing -/

/-- A tree of the map. `(0, 0)` is the top left, `x` grows to the right and `y` downwards.
The coordinates are `Int`, like every grid coordinate in the project. -/
structure Tree where
  x : Int
  y : Int
  deriving Repr, BEq

/-- The map as read: its dimensions, and its trees in reading order (by row, then by
column). -/
structure ParsedForest where
  width : Nat
  height : Nat
  trees : Array Tree
  deriving Repr

/-- Reads the map: `#` is a tree and `.` is ground. Every line must have the same length as
the first one, and any other character is an error. -/
def ParsedForest.parse (input : String) : Except String ParsedForest := do
  let lines := linesOf input
  let height := lines.size
  let width := (lines[0]?.map String.length).getD 0
  let mut trees := #[]
  for (line, y) in lines.zipIdx do
    if line.length != width then
      throw s!"line {y + 1}: expected {width} characters, found {line.length}"
    for (c, x) in line.toList.zipIdx do
      match c with
      | '#' => trees := trees.push { x := x, y := y }
      | '.' => pure ()
      | _ => throw s!"line {y + 1}: not a tree or ground: '{c}'"
  return { width, height, trees }

instance : FromStr ParsedForest := ⟨ParsedForest.parse⟩

#guard (ParsedForest.parse ".#\n#.").toOption.map (·.trees) == some #[⟨1, 0⟩, ⟨0, 1⟩]
#guard (ParsedForest.parse "...\n...").toOption.map (fun m => (m.width, m.height)) == some (3, 2)
#guard (ParsedForest.parse "#.\n#").toOption.isNone
#guard (ParsedForest.parse "#x").toOption.isNone

/-! ## Search -/

/-- The trees indexed for the search: `xsInRow[y]` holds the `x`s of the trees in row `y`,
and `ysInColumn[x]` the `y`s of the trees in column `x`, both in increasing order. -/
structure Forest where
  xsInRow : Array (Array Int)
  ysInColumn : Array (Array Int)

/-- The number of rows. A function rather than a field, so it cannot disagree with
`xsInRow`. -/
def Forest.height (f : Forest) : Nat := f.xsInRow.size

/-- The number of columns. A function rather than a field, so it cannot disagree with
`ysInColumn`. -/
def Forest.width (f : Forest) : Nat := f.ysInColumn.size

/-- Builds the index from the parsed map. The trees come in reading order, so the `x`s of
each row and the `y`s of each column are added, and stay, in increasing order.

`modify` takes the row out of the array before pushing to it, so the row is not shared and
is updated in place. Reading it with `xsInRow[i]!` and writing it back with `set!` would
copy it on every push. -/
def Forest.ofParsed (m : ParsedForest) : Forest := Id.run do
  let mut xsInRow : Array (Array Int) := Array.replicate m.height #[]
  let mut ysInColumn : Array (Array Int) := Array.replicate m.width #[]
  for t in m.trees do
    xsInRow := xsInRow.modify t.y.toNat (·.push t.x)
    ysInColumn := ysInColumn.modify t.x.toNat (·.push t.y)
  return { xsInRow, ysInColumn }

-- Trees at (1, 0), (3, 0), (0, 1), (3, 1) and (1, 2), in a 4 × 3 map.
#guard (ParsedForest.parse ".#.#\n#..#\n.#..").toOption.map (Forest.ofParsed · |>.xsInRow) ==
  some #[#[1, 3], #[0, 3], #[1]]
#guard (ParsedForest.parse ".#.#\n#..#\n.#..").toOption.map (Forest.ofParsed · |>.ysInColumn) ==
  some #[#[1], #[0, 2], #[], #[0, 1]]
#guard (ParsedForest.parse ".#.#\n#..#\n.#..").toOption.map
  (fun m => let f := Forest.ofParsed m; (f.width, f.height)) == some (4, 3)

/-- Whether there is a tree at `(x, y)`, for `x ≥ 0`. Positions to the right of or below the
map have no tree. A negative `x` would read column `0`, because `toNat` turns it into `0`. -/
def Forest.isTree (f : Forest) (x y : Int) : Bool :=
  (f.ysInColumn.getD x.toNat #[]).contains y

/-- The number of squares whose first corner in reading order is the tree at `(x, y)`, whose
corners are rotated by `shift`, and that have a tree at each of their other three corners.
With `shift = 0`, the default, these are the grid-aligned squares of part 1.

With side `d > 0`, the other corners are `(x + d, y + shift)` to the right, `(x - shift,
y + d)` downwards, and `(x + d - shift, y + d + shift)` opposite. They all come after
`(x, y)` in reading order exactly when `d > 0` and `shift ≥ 0`, so each square is counted
from one corner only. Each tree to the right in row `y + shift` gives a side `d`, and the
other two corners are checked with `isTree`. Requires `0 ≤ shift ≤ x`, so that no corner
falls to the left of the map.

`countP` counts without building intermediate arrays, unlike a chain of `filter`s followed
by `size`. `isTree` searches linearly: the columns are short, and on the real input a binary
search was slower. -/
def Forest.squaresFrom (f : Forest) (x y : Int) (shift : Int := 0) : Nat :=
  (f.xsInRow.getD (y + shift).toNat #[]).countP fun x' =>
    let d := x' - x
    d > 0 && f.isTree (x - shift) (y + d) && f.isTree (x + d - shift) (y + d + shift)

/-- The number of grid-aligned squares with a tree at each of their four corners. -/
def Forest.part1 (f : Forest) : Nat := Id.run do
  let mut total := 0
  for (xs, y) in f.xsInRow.zipIdx do
    for x in xs do
      total := total + f.squaresFrom x y
  return total

def part1 (m : ParsedForest) : Nat :=
  (Forest.ofParsed m).part1

/-- The number of squares at any rotation with a tree at each of their four corners. Each
tree is tried as the first corner with every `shift` from `0` to `min x (height - 2 - y)`.
A larger shift would put the downward corner `(x - shift, y + d)` to the left of the map, or
the opposite corner `(x + d - shift, y + d + shift)`, with `d ≥ 1`, below it.

`x` and `y` are not symmetric here: the shift moves the downward corner left and the right
corner down, never up, so `y` only limits it from the bottom edge. -/
def Forest.part2 (f : Forest) : Nat := Id.run do
  let height : Int := f.height
  let mut total := 0
  for (xs, y) in f.xsInRow.zipIdx do
    for x in xs do
      for shift in [0:(min x (height - 2 - y) + 1).toNat] do
        total := total + f.squaresFrom x y shift
  return total

def part2 (m : ParsedForest) : Nat :=
  (Forest.ofParsed m).part2

def solution : Solution := Solution.of ParsedForest.parse part1 part2

/-! ## Examples from the statement, part 1 -/

/-- Maps with one square each. -/
def oneSquare : List String := [
  "#...#\n.....\n.....\n.....\n#...#",
  ".#..#\n.....\n.....\n.#..#\n.....",
  ".....\n.....\n.##..\n.##..\n.....",
  "#.###\n.##.#\n##.##\n.#.#.\n.##.#"
]

/-- Maps with two squares each. -/
def twoSquares : List String := [
  "#..#\n.##.\n.##.\n#..#",
  "#...#\n.....\n..#.#\n.....\n#.#.#",
  "#...#..\n.......\n..#...#\n.......\n#...#..\n.......\n..#...#",
  ".##..\n.##.#\n.....\n#.##.\n..##."
]

/-- Four small squares and one large one. -/
def fiveSquares := "#.#.#\n.....\n#.#.#\n.....\n#.#.#"

def thirtySquares := "#####\n#####\n#####\n#####\n#####"

/-- The squares from the tree at `(x, y)` of a map, or `none` if the map does not parse. -/
def squaresFromIn (map : String) (x y : Int) : Option Nat :=
  (ParsedForest.parse map).toOption.map fun m => (Forest.ofParsed m).squaresFrom x y

-- In the full 5 × 5 map, the corner has squares of sides 1 to 4, and the last tree none.
#guard squaresFromIn thirtySquares 0 0 == some 4
#guard squaresFromIn thirtySquares 1 1 == some 3
#guard squaresFromIn thirtySquares 4 4 == some 0
-- Sides 2 and 4 from the corner; from the center only side 2.
#guard squaresFromIn fiveSquares 0 0 == some 2
#guard squaresFromIn fiveSquares 2 2 == some 1

#guard oneSquare.all fun s => (solution.part1 s).toOption == some "1"
#guard twoSquares.all fun s => (solution.part1 s).toOption == some "2"
#guard (solution.part1 fiveSquares).toOption == some "5"
#guard (solution.part1 thirtySquares).toOption == some "30"

/-! ## Examples from the statement, part 2 -/

/-- Maps with one square each, counting rotated squares. -/
def oneRotatedSquare : List String := [
  "#...#\n.....\n.....\n.....\n#...#",
  ".#...\n....#\n.....\n#....\n...#.",
  "..#..\n.....\n#...#\n.....\n..#..",
  "....#..\n.......\n#......\n.......\n......#\n.......\n..#...."
]

/-- Maps with six squares each, counting rotated squares. -/
def sixRotatedSquares : List String := [
  "#..#..#\n.......\n.......\n#..#..#\n.......\n.......\n#..#..#",
  "..#....\n....#..\n.#....#\n...#...\n#....#.\n..#....\n....#.."
]

/-- The same map as the last one of `oneSquare`: one grid-aligned square, five in all. -/
def fiveRotatedSquares := "#.###\n.##.#\n##.##\n.#.#.\n.##.#"

def allTrees7 := "#######\n#######\n#######\n#######\n#######\n#######\n#######"

-- The maps are well formed, so the guards below can only fail because of `part2`.
#guard (oneRotatedSquare ++ sixRotatedSquares ++ [fiveRotatedSquares, allTrees7]).all
  fun s => (ParsedForest.parse s).toOption.isSome

#guard oneRotatedSquare.all fun s => (solution.part2 s).toOption == some "1"
#guard sixRotatedSquares.all fun s => (solution.part2 s).toOption == some "6"
#guard (solution.part2 fiveRotatedSquares).toOption == some "5"
#guard (solution.part2 allTrees7).toOption == some "196"

end Aoc2026.Day03
