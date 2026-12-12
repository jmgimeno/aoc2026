import Aoc2026

open Aoc2026

/-- One entry per solved day, for example `("day01", Day01.solution)`. -/
def days : List (String × Solution) := [
  ("day01", Day01.solution),
  ("day02", Day02.solution),
  ("day03", Day03.solution),
  ("day04", Day04.solution),
  ("day05", Day05.solution),
  ("day06", Day06.solution),
  ("day07", Day07.solution),
  ("day08", Day08.solution),
  ("day09", Day09.solution),
  ("day10", Day10.solution),
  ("day11", Day11.solution),
  ("day12", Day12.solution)
]

def main : List String → IO UInt32
  | [day] => do
    let some solution := days.lookup day
      | IO.eprintln s!"unknown day: {day}"; return 1
    try
      let input ← readFileAsString s!"data/{day}.txt"
      IO.println s!"Part1: {← IO.ofExcept (solution.part1 input)}"
      IO.println s!"Part2: {← IO.ofExcept (solution.part2 input)}"
      return 0
    catch e =>
      IO.eprintln e
      return 1
  | _ => do
    IO.eprintln "usage: lake exe aoc2026 dayNN"
    return 1
