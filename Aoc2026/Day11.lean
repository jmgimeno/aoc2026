import Aoc2026.Util.Parse
import Aoc2026.Util.Solution

namespace Aoc2026.Day11

/-! ## Parsing -/

/-- What an instruction does to the accumulator. -/
inductive Modifier where
  | add (x : Int)      -- `acc = acc + x`
  | subFrom (x : Int)  -- `acc = x - acc`
  deriving BEq, Repr

/-- When an instruction runs. -/
inductive Condition where
  | lessThan (y : Int)     -- `if acc < y`
  | greaterThan (y : Int)  -- `if acc > y`
  deriving BEq, Repr

/-- One line of the program. An instruction with no condition always runs. -/
structure Instruction where
  modifier : Modifier
  condition : Option Condition
  deriving BEq, Repr

/-- Parses `acc = acc + x` or `acc = x - acc`, already split into words. -/
def Modifier.parse : List String → Except String Modifier
  | ["acc", "=", "acc", "+", x] => do
    let x ← parseAs Int x
    pure (.add x)
  | ["acc", "=", x, "-", "acc"] => do
    let x ← parseAs Int x
    pure (.subFrom x)
  | ws => throw s!"unknown modifier: \"{" ".intercalate ws}\""

/-- Parses `if acc < y` or `if acc > y`, already split into words. -/
def Condition.parse : List String → Except String Condition
  | ["if", "acc", "<", y] => do
    let y ← parseAs Int y
    pure (.lessThan y)
  | ["if", "acc", ">", y] => do
    let y ← parseAs Int y
    pure (.greaterThan y)
  | ws => throw s!"unknown condition: \"{" ".intercalate ws}\""

/-- Parses a line: a modifier of five words, then an optional condition of four. -/
def Instruction.parse (s : String) : Except String Instruction := do
  let words := (s.splitOn " ").filter (· ≠ "")
  let modifier ← Modifier.parse (words.take 5)
  let condition ← match words.drop 5 with
    | [] => pure none
    | rest => some <$> Condition.parse rest
  pure { modifier, condition }

instance : FromStr Instruction := ⟨Instruction.parse⟩

/-- The program: its instructions, in order. -/
structure Program where
  instructions : Array Instruction
  deriving Repr

def Program.parse (s : String) : Except String Program := do
  let instructions ← parseLines Instruction (linesOf s)
  pure { instructions }

instance : FromStr Program := ⟨Program.parse⟩

/-! ## Running -/

/-- Whether the condition lets an instruction run with this accumulator. -/
def Condition.holds (acc : Int) : Condition → Bool
  | .lessThan y => acc < y
  | .greaterThan y => acc > y

/-- The accumulator after the modifier. -/
def Modifier.apply (acc : Int) : Modifier → Int
  | .add x => acc + x
  | .subFrom x => x - acc

/-- The accumulator after the instruction: changed only if it has no condition, or its
condition holds. -/
def Instruction.apply (acc : Int) (i : Instruction) : Int :=
  if i.condition.all (·.holds acc) then i.modifier.apply acc else acc

/-- Runs the program from top to bottom, starting with `acc`. -/
def run1 (program : Program) (acc : Int) : Int :=
  program.instructions.foldl Instruction.apply acc

/-- A half-open interval of accumulator values: `lo ≤ acc < hi`. Never empty: the
functions that build one return `none` instead. -/
structure Interval where
  lo : Int
  hi : Int
  deriving BEq, Repr

/-- The interval `[lo, hi)`, or `none` if it is empty. -/
def Interval.mk? (lo hi : Int) : Option Interval :=
  if lo < hi then some { lo, hi } else none

/-- The number of values in the interval. -/
def Interval.size (iv : Interval) : Nat := (iv.hi - iv.lo).toNat

/-- The values in the interval, in order. -/
def Interval.toList (iv : Interval) : List Int :=
  (List.range iv.size).map fun k => iv.lo + Int.ofNat k

/-- The part of the interval below `c`: values `< c`. -/
def Interval.below (c : Int) (iv : Interval) : Option Interval :=
  Interval.mk? iv.lo (min iv.hi c)

/-- The part of the interval from `c` up: values `≥ c`. -/
def Interval.from (c : Int) (iv : Interval) : Option Interval :=
  Interval.mk? (max iv.lo c) iv.hi

/-- The part of the interval where the condition holds. -/
def Condition.keep (iv : Interval) : Condition → Option Interval
  | .lessThan y => iv.below y
  | .greaterThan y => iv.from (y + 1)

/-- The part of the interval where the condition does not hold. -/
def Condition.drop (iv : Interval) : Condition → Option Interval
  | .lessThan y => iv.from y
  | .greaterThan y => iv.below (y + 1)

/-- The accumulators before the modifier, given the interval after it. `subFrom` is its own
inverse, and reverses the interval: `x - acc` for `lo ≤ acc < hi` is in `(x - hi, x - lo]`. -/
def Modifier.unapply (iv : Interval) : Modifier → Interval
  | .add x => { lo := iv.lo - x, hi := iv.hi - x }
  | .subFrom x => { lo := x - iv.hi + 1, hi := x - iv.lo + 1 }

/-- The accumulators before the instruction that leave it in `iv`: those the modifier maps
into `iv`, if the condition lets it run, and those in `iv` itself, if the condition stops
it. An instruction with no condition has only the first. -/
def Instruction.unapply (iv : Interval) (i : Instruction) : List Interval :=
  let before := i.modifier.unapply iv
  match i.condition with
  | none => [before]
  | some c => (c.keep before).toList ++ (c.drop iv).toList

/-- Sorts the intervals and joins those that overlap or touch. -/
def merge (ivs : Array Interval) : Array Interval :=
  (ivs.qsort (·.lo < ·.lo)).foldl (init := #[]) fun merged iv =>
    match merged.back? with
    | some last =>
      if iv.lo ≤ last.hi then merged.pop.push { last with hi := max last.hi iv.hi }
      else merged.push iv
    | none => merged.push iv

/-- Runs the program from bottom to top: the starting accumulators that end as `acc`, as
sorted, disjoint intervals that do not touch. -/
def run2 (program : Program) (acc : Int) : Array Interval :=
  program.instructions.foldr
    (fun i after => merge (after.flatMap fun iv => (i.unapply iv).toArray))
    #[{ lo := acc, hi := acc + 1 }]

/-! ## Solution -/

/-- The item number of the official North Pole hard copy of pi. -/
def piItem : Int := 2026

def part1 (program : Program) : Int := run1 program piItem

def part2 (program : Program) : Nat :=
  (run2 program piItem).foldl (fun n iv => n + iv.size) 0

def solution : Solution := Solution.of Program.parse part1 part2

/-! ## Examples from the statement, part 1 -/

-- From 11, `acc = acc + -3` gives 8, then `acc = 93 - acc` gives 85.
#guard ((Program.parse "acc = acc + -3").map (run1 · 11)).toOption == some 8
#guard ((Program.parse "acc = acc + -3\nacc = 93 - acc").map (run1 · 11)).toOption == some 85

-- From 90, `acc = acc + 10 if acc < 100` gives 100, and running it again leaves 100.
#guard ((Program.parse "acc = acc + 10 if acc < 100").map (run1 · 90)).toOption == some 100
#guard ((Program.parse "acc = acc + 10 if acc < 100\nacc = acc + 10 if acc < 100").map
  (run1 · 90)).toOption == some 100

/-- The example program from the statement. -/
def sample : String :=
"acc = acc + 48 if acc < 460
acc = 1538 - acc
acc = 2109 - acc if acc > 1055
acc = acc + 513
acc = acc + -8 if acc > 1554
acc = 3937 - acc
acc = 4773 - acc if acc > 2385
acc = acc + 1 if acc > 2380
acc = 4765 - acc if acc < 2382
acc = acc + -1 if acc < 2384
acc = 4769 - acc if acc < 2385
acc = acc + -359
"

-- The parser reads every line and every condition.
#guard (Program.parse sample).toOption.map (·.instructions.size) == some 12
#guard (Program.parse sample).toOption.map (·.instructions.countP (·.condition.isSome)) ==
  some 8

-- Running the program on item number 2026 gives location 3545.
#guard (solution.part1 sample).toOption == some "3545"

/-! ## Examples from the statement, part 2 -/

/-- The location IDs that the statement lists as producing item number 2026. -/
def sampleLocations : List Int :=
  [412, 415, 416, 421, 422, 423, 424, 429, 430, 433, 438, 441, 442, 447,
   448, 449, 450, 455, 456, 459, 460, 463, 464, 469, 470, 471, 472, 477,
   478, 481, 486, 489, 490, 495, 496, 497, 498, 503, 504, 507]

-- Each listed location ID produces item number 2026.
#guard (Program.parse sample).toOption.map (fun p => sampleLocations.all (run1 p · == piItem)) ==
  some true

-- They are exactly the location IDs in the intervals that run2 finds.
#guard (Program.parse sample).toOption.map (fun p =>
    (run2 p piItem).toList.flatMap (·.toList)) == some sampleLocations

-- Exactly 40 location IDs produce item number 2026.
#guard (solution.part2 sample).toOption == some "40"

end Aoc2026.Day11
