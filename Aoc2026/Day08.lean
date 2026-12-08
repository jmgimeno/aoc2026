import Aoc2026.Util.Parse
import Aoc2026.Util.Solution

namespace Aoc2026.Day08

/-! ## Parsing -/

/-- The seed and where the password is. `start` counts from `1`, as in the statement: the
password is the letters `start` to `start + length - 1`. -/
structure Params where
  seed : String
  start : Nat
  length : Nat
  deriving Repr, BEq

/-- The value after `prefix` on a line, or an error naming the line. -/
def field (pre line : String) : Except String String :=
  if line.startsWith pre then .ok (line.drop pre.length).toString
  else .error s!"expected \"{pre}\": \"{line}\""

/-- Reads the three lines `Seed: …`, `Password start: …` and `Password length: …`.

The seed must have at least two letters. Step `N` copies the letters `N` to `2N - 1`, and
after `N - 1` steps a seed of `L` letters has grown to `L + N(N - 1)/2`. With `L ≥ 2` that is
always enough: the tightest steps are `N = 2` and `N = 3`, which need exactly `L = 2`. With
one letter, step 2 would read past the end. -/
def Params.parse (input : String) : Except String Params := do
  let lines := linesOf input
  let #[seedLine, startLine, lengthLine] := lines
    | throw s!"expected 3 lines, found {lines.size}"
  let seed ← field "Seed: " seedLine
  unless seed.length ≥ 2 && seed.all Char.isAlpha do
    throw s!"the seed must have at least two letters: \"{seed}\""
  let start ← parseAs Nat (← field "Password start: " startLine)
  unless start ≥ 1 do
    throw "the password starts at letter 1 or later"
  let length ← parseAs Nat (← field "Password length: " lengthLine)
  return { seed, start, length }

instance : FromStr Params := ⟨Params.parse⟩

#guard (Params.parse "Seed: abcde\nPassword start: 60\nPassword length: 8").toOption ==
  some { seed := "abcde", start := 60, length := 8 }
#guard (Params.parse "Seed: a\nPassword start: 60\nPassword length: 8").toOption.isNone
#guard (Params.parse "Seed: abcde\nPassword start: 0\nPassword length: 8").toOption.isNone
#guard (Params.parse "Seed: abcde\nPassword start: 60").toOption.isNone

/-! ## Part 1 -/

/-- Step `n` of the algorithm: copies the `n` letters that start at letter `n`, counting
from `1`, to the end, in reverse order. They are at the indices `n - 1` to `2n - 2`. -/
def step (s : Array Char) (n : Nat) : Array Char :=
  s ++ (s.extract (n - 1) (2 * n - 1)).reverse

/-- Extends the seed, one step at a time, until it has at least `size` letters.

Each step adds at least one letter, so `size` steps are always enough, and the loop needs
no proof that it ends. `s` is not shared, so `++` grows it in place. -/
def extend (seed : Array Char) (size : Nat) : Array Char := Id.run do
  let mut s := seed
  for n in [1:size + 1] do
    if s.size ≥ size then
      break
    s := step s n
  return s

-- The strings after steps 1 to 4 of the statement's example.
#guard (step "abcde".toList.toArray 1).toList == "abcdea".toList
#guard ([1, 2, 3, 4].foldl step "abcde".toList.toArray).toList == "abcdeacbedccaed".toList
-- After step 11, the whole string of the example.
#guard ((List.range 11).foldl (fun s i => step s (i + 1)) "abcde".toList.toArray).toList ==
  "abcdeacbedccaedebcaecdebcaaccdebcdeaccdebbedeaccdeacbedeaccdceacbedeacc".toList

/-- The password: `length` letters from letter `start`, counting from `1`. -/
def part1 (p : Params) : String :=
  let last := p.start + p.length - 1
  let s := extend p.seed.toList.toArray last
  String.ofList (s.extract (p.start - 1) last).toList

/-! ## Part 2 -/

/-- The length of the string after `n` steps: step `k` adds `k` letters, so `n` steps add
`1 + 2 + … + n = n(n + 1)/2`. -/
def lengthAfter (seedLength n : Nat) : Nat :=
  seedLength + n * (n + 1) / 2

/-- The step that writes the letter at position `p`, counting from `1`, for `p` past the
seed: the `n` with `lengthAfter (n - 1) < p ≤ lengthAfter n`.

`lengthAfter` grows with `n`, so this is the smallest `n` with `n(n + 1)/2 ≥ m`, where
`m = p - seedLength`. A square root gives it directly:

- `n(n + 1)/2 ≤ m` is `(2n + 1)² ≤ 8m + 1`, so the largest `n` that satisfies it is
  `n₀ = (⌊√(8m + 1)⌋ - 1)/2`, with `Nat.sqrt` as the floor square root.
- If `n₀(n₀ + 1)/2 = m`, then `n₀` is the step. Otherwise, it is `n₀ + 1`.

Every number stays near `8p`, so it fits in a machine word for `p` near `10^14`. -/
def stepOf (seedLength p : Nat) : Nat :=
  let n := ((8 * (p - seedLength) + 1).sqrt - 1) / 2
  if lengthAfter seedLength n < p then n + 1 else n

-- With the example's seed of 5 letters, step 1 writes 6, step 2 writes 7 and 8, step 3
-- writes 9 to 11, and step 10 writes 51 to 60.
#guard [6, 7, 8, 9, 10, 11, 12, 51, 60, 61].map (stepOf 5) == [1, 2, 2, 3, 3, 3, 4, 10, 10, 11]
-- Far away, the step that writes letter `10^14 + 60` satisfies the same bounds.
#guard let n := stepOf 5 (100000000000000 + 60)
  lengthAfter 5 (n - 1) < 100000000000000 + 60 ∧ 100000000000060 ≤ lengthAfter 5 n
-- The bounds hold at every position of the example up to 5000, and around `10^14`, where
-- block boundaries are spread apart.
#guard (List.range 5000).all fun i =>
  let p := 6 + i
  let n := stepOf 5 p
  lengthAfter 5 (n - 1) < p ∧ p ≤ lengthAfter 5 n
#guard (List.range 5000).all fun i =>
  let p := 100000000000000 + i * 1234567
  let n := stepOf 5 p
  lengthAfter 5 (n - 1) < p ∧ p ≤ lengthAfter 5 n

/-- `2n ≤ (n - 1)n/2 + 3`: a block is never much longer than everything written before it.
Small `n` are checked one by one. From `n = 5` on, `(n - 1)n` is expanded so that `omega`,
which only handles linear arithmetic, can treat `k * k` as an unknown. -/
theorem two_mul_le (n : Nat) : 2 * n ≤ (n - 1) * n / 2 + 3 := by
  match n with
  | 0 | 1 | 2 | 3 | 4 => decide
  | k + 5 =>
    have h : (k + 5 - 1) * (k + 5) = k * k + 9 * k + 20 := by
      rw [show k + 5 - 1 = k + 4 by omega, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega

/-- One step back always goes to an earlier position. If `p` is in the block of step `n`, it
was copied from `2n - j`, where `j = p - lengthAfter (n - 1)` is its offset in the block.

That needs a seed of at least two letters: with `s = 1`, step 3 would copy letter 5 from
letter 5. It is the same condition that `Params.parse` checks so that every step has
letters to copy. -/
theorem back_lt (s n p : Nat) (hs : 2 ≤ s) (hlo : lengthAfter s (n - 1) < p)
    (hhi : p ≤ lengthAfter s n) : 2 * n - (p - lengthAfter s (n - 1)) < p := by
  unfold lengthAfter at *
  have := two_mul_le n
  cases n with
  | zero => simp at hlo hhi; omega
  | succ m =>
    simp only [Nat.add_sub_cancel] at *
    omega

/-- The position in the seed that the letter at position `p` was copied from, through any
number of steps, counting from `1`. Each step back finds the step `n` that wrote `p` and
the position it copied from: `2n - j`, since the block is copied in reverse.

The bounds of `stepOf` are checked when the function runs, not proved: that check gives
`back_lt` its hypotheses, and `back_lt` proves that the position decreases, so Lean accepts
the recursion on `p`. `none` if a check fails, which a correct `stepOf` and a seed of two
or more letters never do. Each step takes roughly the square root of the position, so a
position near `10^14` needs only a handful of them. -/
def origin (s p : Nat) : Option Nat :=
  if p ≤ s then
    some p
  else
    let n := stepOf s p
    if h : 2 ≤ s ∧ lengthAfter s (n - 1) < p ∧ p ≤ lengthAfter s n then
      origin s (2 * n - (p - lengthAfter s (n - 1)))
    else
      none
termination_by p
decreasing_by exact back_lt s _ p h.1 h.2.1 h.2.2

/-- The letter at position `p` of the extended string, counting from `1`, without building
it. -/
def letterAt (seed : Array Char) (p : Nat) : Option Char := do
  let q ← origin seed.size p
  seed[q - 1]?

-- On the example, it agrees with the string that part 1 builds, at every position.
#guard let seed := "abcde".toList.toArray
  let s := extend seed 2000
  (List.range 2000).all fun i => letterAt seed (i + 1) == s[i]?

/-- What part 2 adds to the password start. -/
def startOffset : Nat := 100000000000000

/-- The password `startOffset` letters further on, one letter at a time with `letterAt`. It
panics if a letter cannot be traced back to the seed, which does not happen with a seed
that `Params.parse` accepts. -/
def part2 (p : Params) : String :=
  let seed := p.seed.toList.toArray
  String.ofList <| (List.range p.length).map fun i =>
    (letterAt seed (p.start + startOffset + i)).get!

def solution : Solution := Solution.of Params.parse part1 part2

/-! ## Examples from the statement, part 1 -/

def samplePart1 := "Seed: abcde
Password start: 60
Password length: 8"

#guard (solution.part1 samplePart1).toOption == some "dceacbed"

/-! ## Examples from the statement, part 2 -/

-- The same input as part 1: part 2 adds `100000000000000` to the password start.
#guard (solution.part2 samplePart1).toOption == some "edebcaac"

end Aoc2026.Day08
