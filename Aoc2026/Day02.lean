import Aoc2026.Util.Parse
import Aoc2026.Util.Solution

namespace Aoc2026.Day02

/-- The colors of the waypoints, in the order they repeat: red, orange, yellow, green, blue,
violet. The order of the constructors matters: `distance` uses their `ctorIdx`. -/
inductive Color
  | r | o | y | g | b | v
  deriving Repr, BEq, Inhabited

def allColors : List Color := [.r, .o, .y, .g, .b, .v]

/-- One color from its letter. It reads a `Char`, not a `String`, so there is no `FromStr`
instance: nothing needs to read a `Color` through `parseAs`. -/
def Color.parse : Char → Except String Color
  | 'r' => .ok .r
  | 'o' => .ok .o
  | 'y' => .ok .y
  | 'g' => .ok .g
  | 'b' => .ok .b
  | 'v' => .ok .v
  | c => .error s!"not a color: '{c}'"

/-- The input is a single line with one color per character. `readFileAsString` has already
trimmed it. -/
def parseInput (input : String) : Except String (Array Color) :=
  input.toList.toArray.mapM Color.parse

/-- Steps forward from a waypoint of color `current` to the next waypoint of color `next`,
between 1 and 6: the same color is a full cycle away. It relies on `ctorIdx` following the
order of the cycle. Adding 5 before subtracting keeps the `Nat` subtraction from
truncating. -/
def distance (current next : Color) : Nat :=
  (next.ctorIdx + 5 - current.ctorIdx) % 6 + 1

#guard distance .r .o == 1
#guard distance .r .r == 6
#guard distance .v .b == 5
#guard distance .b .v == 1
#guard distance .r .v == 5
#guard distance .v .r == 1

/-- Where the robot is and how far it has traveled so far. -/
structure State where
  total : Nat
  current : Color

/-- Moves the robot to the next waypoint of color `next`, adding the distance to `total`. -/
def singleStep : State → Color → State
  | ⟨total, current⟩, next => ⟨total + distance current next, next⟩

def part1 (program : Array Color) : Nat :=
  let final := program.foldl singleStep { total := 0, current := .r }
  final.total

/-- How many instructions of each color there are, indexed by `ctorIdx`. -/
def countColors (program : Array Color) : Array Nat :=
  program.foldl (init := Array.replicate 6 0) fun counts c => counts.modify c.ctorIdx (· + 1)

/-- The color, among those with a positive count, that is furthest from `current`. The
caller guarantees that some count is positive. -/
def nextColor (current : Color) (counts : Array Nat) : Color :=
  allColors.filter (counts[·.ctorIdx]! > 0) |>.maxOn? (distance current) |>.get!

/-- Rearranges the program so that each instruction moves the robot as far as possible. -/
def rearrange (program : Array Color) : Array Color := Id.run do
  let mut counts := countColors program
  let mut current := Color.r
  let mut output := Array.emptyWithCapacity program.size
  for _ in [0:program.size] do
    let next := nextColor current counts
    counts := counts.modify next.ctorIdx (· - 1)
    output := output.push next
    current := next
  return output

-- The two examples from the statement that show the rearranged program.
#guard (rearrange <$> parseInput "rybryb").toOption == (parseInput "rrbbyy").toOption
#guard (rearrange <$> parseInput "vrvbvg").toOption == (parseInput "rvvvbg").toOption

def part2 (program : Array Color) : Nat :=
  part1 (rearrange program)

def solution : Solution := Solution.of parseInput part1 part2

-- Example from the statement and its expected answers.
#guard (solution.part1 "obbvb").toOption == some "16"
#guard (solution.part1 "roygbv").toOption == some "11"
#guard (solution.part1 "vbgyor").toOption == some "30"
#guard (solution.part1 "vvvvvv").toOption == some "35"

#guard (solution.part2 "rybryb").toOption == some "32"
#guard (solution.part2 "vrvbvg").toOption == some "33"
#guard (solution.part2 "groovyyoyo").toOption == some "55"
#guard (solution.part2 "roygbvroygbvroygbv").toOption == some "103"

end Aoc2026.Day02
