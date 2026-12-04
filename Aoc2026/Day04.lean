import Aoc2026.Util.Color
import Aoc2026.Util.Parse
import Aoc2026.Util.Solution

namespace Aoc2026.Day04

/-! ## Parsing -/

/-- One position of a barcode: `some c` if its color `c` can be read, `none` for `?`. -/
abbrev CharPattern := Option Color

def CharPattern.parse : Char → Except String CharPattern
  | '?' => .ok none
  | c => some <$> Color.parse c

/-- A barcode, one position per character. -/
abbrev Pattern := Array CharPattern

def Pattern.parse (line : String) : Except String Pattern :=
  line.toList.toArray.mapM CharPattern.parse

/-- One barcode per line. There is no `FromStr` instance: `Pattern` is an `Array`, and
`parseLinesWith` takes the parser directly. -/
def parseInput (input : String) : Except String (Array Pattern) :=
  parseLinesWith Pattern.parse (linesOf input)

#guard (parseInput "r?\n?v").toOption == some #[#[some .r, none], #[none, some .v]]
#guard (parseInput "rx").toOption.isNone

/-! ## Part 1 -/

/-- The positions where color `c` can be read. -/
def Pattern.positions (p : Pattern) (c : Color) : Array Nat :=
  p.zipIdx.filterMap fun (cp, i) => if cp == some c then some i else none

/-- Whether two arrays have no element in common. -/
def disjoint (a b : Array Nat) : Bool :=
  a.all (!b.contains ·)

/-- Whether no two arrays of the list have an element in common. True for an empty list. -/
def pairwiseDisjoint : List (Array Nat) → Bool
  | [] => true
  | a :: rest => rest.all (disjoint a) && pairwiseDisjoint rest

/-- Whether repeating some `d` instructions can produce a barcode, given the positions of
each of its colors. The positions are taken modulo `d`, and no two colors may share a
remainder. A color may have several remainders, and a remainder with no color takes any
instruction. -/
def repeatsWith (positions : List (Array Nat)) (d : Nat) : Bool :=
  pairwiseDisjoint (positions.map fun ps => ps.map (· % d))

/-- The fewest instructions that produce the barcode. `d = p.size` always works, because
then every position has its own remainder, so the value after the loop is only reached by
an empty barcode, which needs `0`.

The positions of the colors do not depend on `d`, so they are computed once, before the
loop. Lean does not cache calls to pure functions: computing them inside `repeatsWith` made
part 2 take about 7 s instead of about 60 ms. -/
def Pattern.fewestInstructions (p : Pattern) : Nat := Id.run do
  let positions := allColors.map p.positions
  for d in [1:p.size + 1] do
    if repeatsWith positions d then
      return d
  return p.size

def part1 (patterns : Array Pattern) : Nat :=
  patterns.foldl (· + ·.fewestInstructions) 0

/-- The lines are one long barcode: part 1 applied to their concatenation. -/
def part2 (patterns : Array Pattern) : Nat :=
  Pattern.fewestInstructions (patterns.foldl (· ++ ·) #[])

def solution : Solution := Solution.of parseInput part1 part2

/-! ## Examples from the statement, part 1 -/

/-- The barcodes of the example, each with the fewest instructions that reprint it. -/
def examplesPart1 : List (String × Nat) := [
  ("rgbrgbrgbr", 3),
  ("?rv", 2),
  ("o??v???y", 5),
  ("??bg?v??", 4),
  ("??b?????", 1),
  ("???", 1)
]

/-- The whole example as one input, one barcode per line. -/
def samplePart1 := "\n".intercalate (examplesPart1.map (·.1))

#guard (solution.part1 samplePart1).toOption == some "16"
#guard examplesPart1.all fun (b, n) => (solution.part1 b).toOption == some (toString n)

/-! ## Examples from the statement, part 2 -/

def samplePart2 :=
  "rro??\n?g\n?g???\n??r?????\n??g?\n??\nyy?v?o\n???v\nb?g??\n?y??v?or\n????r?o\n??\n?????\n?r??v?r"

#guard (solution.part2 samplePart2).toOption == some "16"

end Aoc2026.Day04
