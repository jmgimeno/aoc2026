import Aoc2026.Util.Parse
import Aoc2026.Util.Solution
import Std.Data.HashSet

namespace Aoc2026.Day05

/-! ## Parsing -/

/-- A button of the microwave. Every parameter is a single digit, `0` to `9`: the parser
checks it, and the rest of the code relies on it. -/
inductive Button where
  /-- `[A]`: appends the digit `a`, that is, `value * 10 + a`. -/
  | append (a : Nat)
  /-- `[*A]`: multiplies by `a`. -/
  | multiply (a : Nat)
  /-- `[/A]`: divides by `a`, rounded down. -/
  | divide (a : Nat)
  /-- `[A->B]`: replaces every digit `a` with the digit `b`. -/
  | replace (a b : Nat)
  /-- `[oct]`: the digits of the value in base 8, read in base 10. -/
  | octal
  /-- `[bksp]`: removes the last digit, that is, `value / 10`. -/
  | backspace
  deriving Repr, BEq

/-- Reads a single digit, and rejects anything else, including longer numbers. -/
def parseDigit (s : String) : Except String Nat :=
  match s.toList with
  | [c] => if c.isDigit then pure (c.toNat - '0'.toNat) else throw s!"not a digit: '{s}'"
  | _ => throw s!"not a single digit: '{s}'"

/-- Reads one button, with its brackets, such as `[*9]` or `[1->9]`. -/
def Button.parse (s : String) : Except String Button := do
  unless s.startsWith "[" && s.endsWith "]" do
    throw s!"not a button: '{s}'"
  let body := ((s.drop 1).dropEnd 1).toString
  match body with
  | "oct" => return .octal
  | "bksp" => return .backspace
  | _ =>
    if body.startsWith "*" then
      let a ← parseDigit (body.drop 1).toString
      return .multiply a
    else if body.startsWith "/" then
      let a ← parseDigit (body.drop 1).toString
      return .divide a
    else
      match body.splitOn "->" with
      | [a, b] =>
        let a ← parseDigit a
        let b ← parseDigit b
        return .replace a b
      | [a] =>
        let a ← parseDigit a
        return .append a
      | _ => throw s!"not a button: '{s}'"

instance : FromStr Button := ⟨Button.parse⟩

#guard (Button.parse "[9]").toOption == some (.append 9)
#guard (Button.parse "[*9]").toOption == some (.multiply 9)
#guard (Button.parse "[/2]").toOption == some (.divide 2)
#guard (Button.parse "[1->9]").toOption == some (.replace 1 9)
#guard (Button.parse "[oct]").toOption == some .octal
#guard (Button.parse "[bksp]").toOption == some .backspace
-- Parameters with more than one digit are rejected, as is anything else.
#guard (Button.parse "[12]").toOption.isNone
#guard (Button.parse "[*12]").toOption.isNone
#guard (Button.parse "[1->23]").toOption.isNone
#guard (Button.parse "[]").toOption.isNone
#guard (Button.parse "[hex]").toOption.isNone
#guard (Button.parse "9").toOption.isNone

/-- The microwave: its buttons, in the order of the input. -/
structure Microwave where
  buttons : List Button
  deriving Repr

/-- Reads the buttons, separated by spaces, on a single line. -/
def Microwave.parse (input : String) : Except String Microwave := do
  let words := (input.trimAscii.toString.splitOn " ").filter (· ≠ "")
  let buttons ← words.mapM (parseAs Button)
  return { buttons }

instance : FromStr Microwave := ⟨Microwave.parse⟩

#guard (Microwave.parse "[9] [*9] [/2] [1->9] [oct] [bksp]\n").toOption.map (·.buttons) ==
  some [.append 9, .multiply 9, .divide 2, .replace 1 9, .octal, .backspace]
#guard (Microwave.parse "[9] [99]").toOption.isNone

/-! ## Search -/

open Std (HashSet)

/-- The next layer: the values one step away from those in `layer`, except those already
in `seen`. `next v` gives the values one step away from `v`. -/
def nextLayer (next : Nat → List Nat) (seen layer : HashSet Nat) : HashSet Nat :=
  layer.fold (init := {}) fun acc v =>
    (next v).foldl (init := acc) fun acc w => if seen.contains w then acc else acc.insert w

/-- The values reachable from `start`, by layers: layer `k` holds the values first reached
after exactly `k` steps, so the layers are disjoint. Returns `steps + 1` layers, the first
one `{start}`.

`go` carries the values seen in all the layers so far, downwards, and returns the layers,
upwards. Each new layer drops the values already seen, so no value is expanded twice. -/
def layers (next : Nat → List Nat) (start : Nat) (steps : Nat) : List (HashSet Nat) :=
  go steps {start} {start}
where
  go : Nat → HashSet Nat → HashSet Nat → List (HashSet Nat)
    | 0, _, layer => [layer]
    | n + 1, seen, layer =>
      let fresh := nextLayer next seen layer
      layer :: go n (seen.insertMany fresh) fresh

/-- Like `layers`, with no limit on the steps: stops at the first empty layer, which is not
included. From there no new value can be reached.

`partial` because Lean cannot see that it terminates. It does when finitely many values are
reachable, as on the microwave, whose screen shows at most `maxValue`: each layer before
the empty one adds at least one new value to `seen`. The price is that no proof can unfold
it. -/
partial def allLayers (next : Nat → List Nat) (start : Nat) : List (HashSet Nat) :=
  go {start} {start}
where
  go (seen layer : HashSet Nat) : List (HashSet Nat) :=
    if layer.isEmpty then []
    else
      let fresh := nextLayer next seen layer
      layer :: go (seen.insertMany fresh) fresh

/-- The sum of the values in all the layers. The layers are disjoint, so each value counts
once. -/
def sumLayers (ls : List (HashSet Nat)) : Nat :=
  ls.foldl (fun total layer => total + layer.fold (· + ·) 0) 0

/-- The layers as sorted lists, to compare them in `#guard`. -/
def layersSorted (next : Nat → List Nat) (start steps : Nat) : List (List Nat) :=
  (layers next start steps).map (·.toList.mergeSort)

-- A chain: each step reaches one new value.
#guard layersSorted (fun v => [v + 1]) 0 3 == [[0], [1], [2], [3]]
-- A cycle of length 2: after one step there is nothing new, so the later layers are empty.
#guard layersSorted (fun v => [(v + 1) % 2]) 0 3 == [[0], [1], [], []]
-- Two ways to reach the same value in one layer: it is kept once.
#guard layersSorted (fun v => [v + 1, v + 1, v + 2]) 0 1 == [[0], [1, 2]]
-- A value reached again in a later layer is not repeated: from 1, `v - 1` gives 0 again.
#guard layersSorted (fun v => [v + 1, v - 1]) 0 2 == [[0], [1], [2]]

/-- `allLayers` as sorted lists, to compare them in `#guard`. -/
def allLayersSorted (next : Nat → List Nat) (start : Nat) : List (List Nat) :=
  (allLayers next start).map (·.toList.mergeSort)

-- A bounded chain: stops after the last new value.
#guard allLayersSorted (fun v => [min (v + 1) 3]) 0 == [[0], [1], [2], [3]]
-- A cycle of length 2: stops after one step.
#guard allLayersSorted (fun v => [(v + 1) % 2]) 0 == [[0], [1]]
-- No steps at all: only the start.
#guard allLayersSorted (fun _ => []) 5 == [[5]]

/-! ## Buttons -/

/-- The largest value the screen can show: four digits. -/
def maxValue : Nat := 9999

/-- The value after pressing the button `b` on a screen showing `value`.
`replace` and `octal` work on digits as text. `octal` writes the value in base 8 with
`Nat.toDigits` and reads those digits back in base 10. Neither `toNat!` can fail: base 8
gives only digits, and so does replacing a digit with a digit.

A leading `0` created by `replace` is dropped, so `[1->0]` on `12` gives `2`.

The screen shows at most four digits: a press that would give a larger value does nothing.
That rule is from part 2, but it never applies in part 1: from `0`, each press adds at
most one digit, so three presses give at most three. -/
def Button.press (b : Button) (value : Nat) : Nat :=
  let next := match b with
    | .append _a => 10 * value + _a
    | .multiply _a => value * _a
    | .divide _a => value / _a
    | .replace a b => ((toString value).replace (toString a) (toString b)).toNat!
    | .octal => (String.ofList (Nat.toDigits 8 value)).toNat!
    | .backspace => value / 10
  if next ≤ maxValue then next else value

-- The examples for single buttons, from the statement.
#guard Button.press (.append 3) 0 == 3
#guard Button.press (.append 3) 3 == 33
#guard Button.press (.multiply 11) 0 == 0
#guard Button.press (.multiply 11) 123 == 1353
#guard Button.press (.divide 7) 118 == 16
#guard Button.press (.divide 7) 16 == 2
#guard Button.press (.replace 1 8) 101 == 808
#guard Button.press (.replace 0 8) 0 == 8
-- Not in the statement: a leading 0 is dropped, as the screen shows a number.
#guard Button.press (.replace 1 0) 12 == 2
#guard Button.press .octal 123 == 173
#guard Button.press .octal 173 == 255
#guard Button.press .backspace 26 == 2
#guard Button.press .backspace 2 == 0
#guard Button.press .backspace 0 == 0
-- From part 2: a press that would give more than four digits does nothing.
#guard Button.press (.multiply 2) 4096 == 8192
#guard Button.press (.multiply 2) 8192 == 8192

/-! ## Solution -/

/-- The number of presses allowed in part 1. -/
def presses : Nat := 3

/-- The sum of the distinct values reachable from `0` with at most `presses` presses. The
layers are disjoint, so the sum of their sums counts each value once. -/
def part1 (microwave : Microwave) : Nat :=
  let next v := microwave.buttons.map (·.press v)
  sumLayers (layers next 0 presses)

/-- The sum of the distinct values reachable from `0` with any number of presses. -/
def part2 (microwave : Microwave) : Nat :=
  let next v := microwave.buttons.map (·.press v)
  sumLayers (allLayers next 0)

def solution : Solution := Solution.of Microwave.parse part1 part2

/-! ## Examples -/

/-- The buttons of the Elves' microwave, from the statement. -/
def sample := "[9] [*9] [/2] [1->9] [oct] [bksp]"

-- The numbers reachable in at most three presses, as listed in the statement.
#guard (Microwave.parse sample).toOption.map (fun m =>
    let next v := m.buttons.map (·.press v)
    (layersSorted next 0 presses).flatten.mergeSort) ==
  some [0, 1, 2, 4, 5, 8, 9, 11, 13, 36, 40, 49, 81, 89, 99, 119, 121, 143, 729, 819, 891, 999]

#guard (solution.part1 sample).toOption == some "4268"
#guard (solution.part2 sample).toOption == some "35332647"

end Aoc2026.Day05
