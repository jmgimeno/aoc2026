import Aoc2026.Util.Parse
import Aoc2026.Util.Solution
import Std.Data.HashMap

namespace Aoc2026.Day07

open Std (HashMap)

/-! ## Types -/

/-- A point of the plane. It prints as `x,y`, the format of the answer. -/
structure Position where
  x : Int
  y : Int
  deriving Repr, BEq, Inhabited

instance : ToString Position := ⟨fun p => s!"{p.x},{p.y}"⟩

/-- A displacement. Only a `Position` plus a `Delta` is defined: two positions cannot be
added. -/
structure Delta where
  dx : Int
  dy : Int
  deriving Repr, BEq

instance : HAdd Position Delta Position := ⟨fun p d => ⟨p.x + d.dx, p.y + d.dy⟩⟩

/-- Halfway between `a` and `b`, rounding towards the smaller one when the distance is
odd. -/
def halfway (a b : Int) : Int :=
  min a b + ((a - b).natAbs / 2 : Nat)

def Position.midpoint (p q : Position) : Position :=
  ⟨halfway p.x q.x, halfway p.y q.y⟩

#guard halfway 4 11 == 7
#guard halfway 10 4 == 7
#guard halfway (-3) 0 == -2

/-! ## Parsing -/

/-- One line of the input: how the location `name` is found. A name may have several. -/
inductive ParsedLocation where
  /-- `name is at x,y` -/
  | at (name : String) (pos : Position)
  /-- `name is dx,dy from base` -/
  | offset (name : String) (delta : Delta) (base : String)
  /-- `name is between a and b` -/
  | between (name : String) (a b : String)
  deriving Repr, BEq

def ParsedLocation.name : ParsedLocation → String
  | .at name _ | .offset name _ _ | .between name _ _ => name

/-- An integer with an optional sign. `String.toInt?` accepts `-17` but not `+17`. -/
def parseSigned (s : String) : Except String Int :=
  parseAs Int (if s.startsWith "+" then (s.drop 1).toString else s)

/-- Two integers separated by a comma, such as `123,456` or `-2,+8`. -/
def parsePair (s : String) : Except String (Int × Int) := do
  let [x, y] := s.splitOn "," | throw s!"expected two numbers separated by a comma: \"{s}\""
  let x ← parseSigned x
  let y ← parseSigned y
  return (x, y)

/-- A location name: one or more capital letters. -/
def parseName (s : String) : Except String String :=
  if !s.isEmpty && s.all Char.isUpper then .ok s else .error s!"not a location name: \"{s}\""

def ParsedLocation.parse (line : String) : Except String ParsedLocation := do
  match line.splitOn " " with
  | [name, "is", "at", xy] =>
    let name ← parseName name
    let (x, y) ← parsePair xy
    return .at name ⟨x, y⟩
  | [name, "is", d, "from", base] =>
    let name ← parseName name
    let (dx, dy) ← parsePair d
    let base ← parseName base
    return .offset name ⟨dx, dy⟩ base
  | [name, "is", "between", a, "and", b] =>
    let name ← parseName name
    let a ← parseName a
    let b ← parseName b
    return .between name a b
  | _ => throw s!"not a location: \"{line}\""

instance : FromStr ParsedLocation := ⟨ParsedLocation.parse⟩

def parseInput (input : String) : Except String (Array ParsedLocation) :=
  parseLines ParsedLocation (linesOf input)

#guard (ParsedLocation.parse "A is at 10606,13707").toOption == some (.at "A" ⟨10606, 13707⟩)
#guard (ParsedLocation.parse "B is +17,-161 from A").toOption ==
  some (.offset "B" ⟨17, -161⟩ "A")
#guard (ParsedLocation.parse "SHOVEL is between F and C").toOption ==
  some (.between "SHOVEL" "F" "C")
#guard (ParsedLocation.parse "A is at 1;2").toOption.isNone
#guard (ParsedLocation.parse "a is at 1,2").toOption.isNone
#guard (ParsedLocation.parse "A is near B").toOption.isNone

/-! ## Part 1 -/

/-- The rules of each name, in input order. -/
def rulesOf (locations : Array ParsedLocation) : HashMap String (Array ParsedLocation) :=
  locations.foldl (init := {}) fun m l => m.alter l.name fun
    | none => some #[l]
    | some ls => some (ls.push l)

/-- The position of `name`, going backwards through its rules with a depth-first search.
The rules are tried in order, and the first one that can be resolved wins. Every position
found is remembered in the state, so a name that has a position is resolved only once.
Failures are not remembered, so a name with no position may be searched again.

Inside the `match`, the arms use `pure`, not `return`: in `do` notation, `return` would leave
`locate` itself, skipping the other rules and the update of the state.

`none` means that no rule of `name` can be resolved, for example because it depends on a
name with no rules. It is `partial` because Lean cannot see that the search ends: it does
when the rules have no cycles, which holds for the input, but a cycle would make it loop
forever. -/
partial def locate (rules : HashMap String (Array ParsedLocation)) (name : String) :
    StateM (HashMap String Position) (Option Position) := do
  if let some p := (← get)[name]? then
    return some p
  for rule in rules.getD name #[] do
    let found ← match rule with
      | .at _ p => pure (some p)
      | .offset _ d base => pure ((← locate rules base).map (· + d))
      | .between _ a b => do
        let some pa ← locate rules a | pure none
        let some pb ← locate rules b | pure none
        pure (some (pa.midpoint pb))
    if let some p := found then
      modify (·.insert name p)
      return some p
  return none

/-- The position of the `SHOVEL`. It panics if the `SHOVEL` cannot be located, and then
returns `0,0`. -/
def part1 (locations : Array ParsedLocation) : Position :=
  ((locate (rulesOf locations) "SHOVEL").run' {}).run.get!

/-! ## Part 2 -/

/-- A linear equation between positions: `Σ coeffs[n] · n = (rhsX, rhsY)`, where each `n` is
the position of a name, and a missing name has coefficient `0`.

It is the equation of the xs and the equation of the ys at once. Both have the same
coefficients and only differ on the right, so one elimination solves both axes. -/
structure Equation where
  coeffs : HashMap String Rat
  rhsX : Rat
  rhsY : Rat

/-- `e + f · e'`, dropping the coefficients that become `0`. -/
def Equation.addScaled (e : Equation) (f : Rat) (e' : Equation) : Equation :=
  { coeffs := e'.coeffs.fold (init := e.coeffs) fun m n c =>
      m.alter n fun old =>
        let v := old.getD 0 + f * c
        if v == 0 then none else some v
    rhsX := e.rhsX + f * e'.rhsX
    rhsY := e.rhsY + f * e'.rhsY }

/-- `e / c`, with `c ≠ 0`. -/
def Equation.divide (e : Equation) (c : Rat) : Equation :=
  { coeffs := e.coeffs.map fun _ v => v / c, rhsX := e.rhsX / c, rhsY := e.rhsY / c }

/-- Each line as an equation. A `between` is taken as an exact midpoint,
`2·z − a − b = (0, 0)`, ignoring the rounding of the statement. On the input, every sum
of two ends that can be checked is even: see `docs/Day07-Analysis.md`. -/
def ParsedLocation.equation : ParsedLocation → Equation
  | .at name p => ⟨({} : HashMap String Rat).insert name 1, p.x, p.y⟩
  | .offset name d base =>
    ⟨({} : HashMap String Rat).insert name 1 |>.insert base (-1), d.dx, d.dy⟩
  | .between name a b =>
    let m : HashMap String Rat := {}
    let m := m.insert name 2
    let m := m.alter a fun c => some (c.getD 0 - 1)
    let m := m.alter b fun c => some (c.getD 0 - 1)
    ⟨m, 0, 0⟩

/-- Gauss-Jordan elimination. The result maps each pivot name to its equation, normalised so
that the pivot has coefficient `1` and no other pivot name appears in it. An equation that
reduces to nothing is redundant, or contradictory if its right-hand side is not `(0, 0)`,
and is dropped.

Each new equation is first reduced by the pivots it mentions. Pivot equations mention no
other pivot, so one pass is enough. Its first name then becomes a new pivot, and is removed
from the pivot equations that mention it. -/
def eliminate (equations : Array Equation) : HashMap String Equation := Id.run do
  let mut pivots : HashMap String Equation := {}
  for e in equations do
    let mut e := e
    for (n, c) in e.coeffs.toList do
      if let some p := pivots[n]? then
        e := e.addScaled (-c) p
    let some (n, c) := e.coeffs.toList.head? | continue
    let pivot := e.divide c
    pivots := pivots.map fun _ p =>
      match p.coeffs[n]? with
      | some f => p.addScaled (-f) pivot
      | none => p
    pivots := pivots.insert n pivot
  return pivots

/-- The position of `name` using every line as an equation, in both directions and with all
the rules of repeated names. `none` if the lines do not fix it, that is, if its pivot
equation mentions another name, or if they fix it at a point that is not on the grid. -/
def locateLinear (locations : Array ParsedLocation) (name : String) : Option Position := do
  let e ← (eliminate (locations.map ParsedLocation.equation))[name]?
  if e.coeffs.size == 1 && e.rhsX.isInt && e.rhsY.isInt then
    some ⟨e.rhsX.num, e.rhsY.num⟩
  else
    none

/-- The position of the `X`, which is mentioned but never defined. It panics if the lines do
not fix it, and then returns `0,0`. -/
def part2 (locations : Array ParsedLocation) : Position :=
  (locateLinear locations "X").get!

def solution : Solution := Solution.of parseInput part1 part2

/-! ## Examples from the statement, part 1 -/

def samplePart1 := "A is at 10606,13707
B is +17,-161 from A
C is -91,+60 from D
E is at 10379,13888
G is +0,-0 from H
SHOVEL is between F and C
F is at 9960,13817
D is between E and B"

/-- The position of `name` in an input, or `none` if it does not parse or cannot be located. -/
def locateIn (input name : String) : Option Position :=
  (parseInput input).toOption.bind fun ls => ((locate (rulesOf ls) name).run' {}).run

-- The locations the statement works out on the way to the `SHOVEL`.
#guard locateIn samplePart1 "B" == some ⟨10623, 13546⟩
#guard locateIn samplePart1 "D" == some ⟨10501, 13717⟩
#guard locateIn samplePart1 "C" == some ⟨10410, 13777⟩
-- `H` has no rules, so `G` has no position either.
#guard locateIn samplePart1 "G" == none

#guard (solution.part1 samplePart1).toOption == some "10185,13797"

/-! ## Part 2 -/

-- The statement has no example for part 2. The equations find the same `SHOVEL` as part 1.
#guard (parseInput samplePart1).toOption.bind (locateLinear · "SHOVEL") == some ⟨10185, 13797⟩

/-- `X` is never defined. `C` has two rules: it is halfway between `A` and `B`, at `1,2`, and
`X` is `-1,-1` from it. -/
def samplePart2 := "A is at 0,0
B is +2,+4 from A
C is +1,+1 from X
C is between A and B"

#guard (solution.part2 samplePart2).toOption == some "0,1"

end Aoc2026.Day07
