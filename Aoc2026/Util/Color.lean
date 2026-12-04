namespace Aoc2026

/-- The six colors of the puzzles: red, orange, yellow, green, blue, violet. The order of the
constructors is the order in which they repeat on day 2, whose `distance` uses their
`ctorIdx`. -/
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

end Aoc2026
