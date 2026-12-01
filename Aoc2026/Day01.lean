import Std.Data.HashMap
import Aoc2026.Util.Parse
import Aoc2026.Util.Solution
import Aoc2026.Util.MaxHeap

namespace Aoc2026.Day01

/-- One positive number per line. -/
def parseInput (input : String) : Except String (Array Nat) :=
  parseLines Nat (linesOf input)

/-- A value with the number of times it appears. `count` comes first, so `deriving Ord`
compares by count, and breaks ties by value. -/
structure Frequency where
  count : Nat
  value : Nat
  deriving Ord

def frequencies (entries : Array Nat) : Array Frequency :=
  let counts := entries.foldl (init := ({} : Std.HashMap Nat Nat)) fun m x =>
    m.insert x (m.getD x 0 + 1)
  counts.fold (init := #[]) fun acc value count => acc.push { count, value }

/-- Wraps a value to reverse its order. Like `std::cmp::Reverse` in Rust or
`Ordering.reverse` in Scala. -/
structure Rev (α : Type) where
  val : α

instance {α : Type} [Ord α] : Ord (Rev α) := ⟨fun a b => compare b.val a.val⟩

/-- A heap that is not empty always has something to pop. -/
theorem pop?_isSome {α : Type} [Ord α] (h : MaxHeap α) (hs : 0 < h.size) : h.pop?.isSome := by
  simp only [MaxHeap.size] at hs
  simp [MaxHeap.pop?, hs]

/-- The `k` smallest elements, in no particular order. The max-heap never holds more than
`k + 1` elements: after each push, if it holds too many, the largest one is popped.

`if hs :` names the condition, so `omega` can turn `h.size > k` into `0 < h.size`, and
`Option.get` can take the result of `pop?` without a `none` branch. -/
def bottomK {α : Type} [Ord α] (k : Nat) (xs : Array α) : Array α :=
  let heap := xs.foldl (init := ({} : MaxHeap α)) fun h x =>
    let h := h.push x
    if hs : h.size > k then
      (h.pop?.get (pop?_isSome h (by omega))).2
    else
      h
  heap.data

/-- The `k` largest elements, in no particular order: the `k` smallest under the reversed
order. Inside `bottomK` the heap holds `Rev α`, so it pops the smallest `α`. -/
def topK {α : Type} [Ord α] (k : Nat) (xs : Array α) : Array α :=
  (bottomK k (xs.map Rev.mk)).map (·.val)

def part1 (entries : Array Nat) : Nat :=
  (topK 3 (frequencies entries)).foldl (· * ·.value) 1

def part2 (entries : Array Nat) : Nat :=
  (bottomK 3 (frequencies entries)).foldl (· * ·.value) 1

def solution : Solution := Solution.of parseInput part1 part2

-- Example from the statement and its expected answers.
def sample := "57\n57\n55\n57\n76\n78\n57\n45\n43\n78\n43\n76\n43\n78\n57\n45\n57\n76\n43\n43\n76"

#guard (solution.part1 sample).toOption == some "186276"
#guard (solution.part2 sample).toOption == some "193050"

end Aoc2026.Day01
