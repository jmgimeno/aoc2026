# CLAUDE.md

Advent of Code 2026 in Lean 4. The goal is to **learn Lean as a programming language**, not
just to get answers. The owner has basic experience with Lean as a theorem prover, and a lot
of experience with AoC in Java, Scala, Python and Rust.

`README.md` covers the layout, the commands and the daily steps. Do not repeat it here.

## Working with the owner

- Reply in the language of the owner's message, which may be Spanish, Catalan or English.
- Everything inside the repo is in English: identifiers, comments, docstrings, error
  messages and documentation.
- Teach rather than solve. Explain idioms and trade-offs, relate them to Rust or Scala, and
  let the owner write the puzzle solutions unless they ask otherwise.
- Read the puzzle statement as context, but give no hints or approaches. When the owner asks
  for feedback on an idea, answer about that idea, with questions where possible. Write the
  solution only when they ask for it.
- Part 2 of a puzzle is only visible when logged in. Fetch the page with `curl` and the
  `AOC_COOKIE` from `.env`, sent only to adventofcode.com, without printing the cookie.
- Copy the statement's examples from its `<pre><code>` blocks with a script, not by hand,
  and strip the tags inside them: the page marks parts of an example with `<em>`. On day 10
  a check on an example copied with those tags gave a wrong result. On day 12 the examples
  went into the guards straight from the blocks.
- When they are planning or asking questions, answer and experiment in a scratch directory.
  Change the repo only when they ask for it, and commit only when they ask for it.
- Write a commit message from `git diff --cached`, not from memory of the session. On day 12
  a message described a docstring change that an earlier commit had already included.
- A note that a file "changed on disk" only means it changed since the last read, often by
  an earlier scripted edit. Check `git diff` before saying the owner changed it. On day 12
  such changes were twice attributed to the owner, and the diff showed none.
- After replacing text in Markdown with a script, check the line lengths of the paragraphs
  it touched: a replacement can swallow a line break or make a line longer. On day 12 two
  paragraphs of the analysis had lines of 170 and 102 characters. Count characters with
  Python, not with `awk`, which on macOS counts bytes and makes `×` or `·` look longer.
  A reflowed line inside a list item must not start with a number and a period, such as
  `1.`: Markdown reads it as a nested list.
- Verify claims about Lean on the pinned toolchain before stating them. The API changes
  quickly, and memory of older versions is often wrong.
- Separate what was tested from what was not.
- A property measured on the input may not hold on the example, even when both reach the
  same result. Check both, and count the steps in between, not only the end. On day 12 both
  ended with one door per side after pruning, but the example kept the extra doors one level
  longer, and ran 11 or 12 searches per block instead of the input's 4.
- To measure performance without touching the repo, make a `lake` project in the scratch
  directory with `require aoc2026 from "<path to the repo>"` and a `lean_exe`, and time
  each piece wrapped in `IO.lazyPure`. Times from the interpreter (`#eval`) are not
  comparable to compiled code. A repeated call that mentions none of the loop's variables
  may be computed only once, and a value already computed earlier in `main` may be
  reused. On day 8, 1000 calls of `part2` took 2 µs. Time such a call in its own
  `lean_exe`, before anything else computes it.
- Run the scratch executable only if its build succeeded, with `lake build x && ./x`. On day
  10 a build failed and the runs used the previous binary, which gave wrong timings.
- `lake` does not build a module whose `#guard`s fail, so a scratch project cannot import a
  day whose answer guards still fail. On day 12 the scratch project used a copy of the file
  without those guards.
- To find where compiled code spends its time, run `sample <pid> <seconds> -file <out>`
  while it runs, and read the "Sort by top of stack" summary. To see what a function
  allocates, put `set_option trace.compiler.ir.result true in` before it and look for
  `ctor_` and `box`. Do it on a copy of the whole file: a definition that imports the
  module reuses the loops already compiled there, and does not print them. On day 9 this
  found the real causes, while the cause guessed before profiling was wrong.
- To count how often compiled code does something, such as the directions checked per
  shape on day 9, add a global counter to a scratch copy of the file:

  ```lean
  initialize counter : IO.Ref Nat ← IO.mkRef 0

  unsafe def tickImpl (r : IO.Ref Nat) (d : Nat) : Nat :=
    unsafeBaseIO (do r.modify (· + 1); pure d)

  @[noinline, implemented_by tickImpl] def tick (_ : IO.Ref Nat) (d : Nat) : Nat := d
  ```

  A safe `def` that calls `unsafeBaseIO` is rejected by the kernel, hence `implemented_by`.
  Pass a value of the loop through `tick`, as `let d := tick counter d`: a call whose result
  is unused is dropped, and the count is 0 without any warning. `main` reads the counter
  after the call. Remove the copy's `#guard`s that reach the counter: the interpreter
  refuses with "cannot evaluate `[init]` declaration in the same module". Time the copy
  without the counter, not this one.

## Conventions

- Pinned to `leanprover/lean4:v4.35.0`. Do not upgrade during the event. Any dependency must
  have a revision matching that version.
- The boundary of the program speaks `String`: each day exposes
  `solution : Solution := Solution.of parse part1 part2`, with its own types inside.
- Parsers are functions named `X.parse : String → Except String X`, plus
  `instance : FromStr X := ⟨X.parse⟩`. Inside them, use `parseAs T s` for the generic parser:
  a bare `parse` would resolve to `X.parse` itself.
- Parse fields left to right, one `let x ← parser` per field.
- `#guard` for the statement examples, in the day's file. `check` in `Tests.lean` for files.
- Grid coordinates are `Int`, so stepping off the edge leaves the grid.
- Real puzzle inputs must not be published. They go in `data/`, which is git-ignored.
  `data2025/` holds only examples from the statements and is committed.
- `Examples2025` is a separate library, so `lake build` does not check it. After changing
  shared code, run `just examples`. Each file there has its own `namespace`.
- When the owner asks for it, usually once both parts of a day are solved, write
  `docs/DayNN-Analysis.md`. Do not offer it unprompted. It records how the solution was
  found: the ideas tried and why they failed, what the input showed and which assumptions
  were checked against it, the alternatives considered, with the estimate or measurement
  that settled each one, and a final section on what carries over to other puzzles. Base it on what was actually done,
  and say so when part of it is reconstructed from the code and the commits.
- In those notes, quote only what the explanation needs: counts and statistics of the input,
  single rules when the argument is about them, never the input or a large part of it.
  Plots derived from the input are shifted so that they do not show real positions.
- Give each argument in those notes a concrete example: the owner finds the reasoning hard
  to follow without one. Prefer the statement's boards, which can be shown, to invented
  ones, and take every example from a run of the code, not from reasoning about it. If the
  code is no longer in the repo, copy it from its commit into the scratch project under
  another `namespace`. On day 9, the region check was explained with an invented fragment
  that had no repair at all once completed, and was replaced by a trace on the statement's
  example. Take the counts in an example from the trace too: two counts of cells walked,
  first written by hand, were wrong. Check a general claim on the traces before writing
  it: "the local rule alone only fixes a connection when one shape is left" was false on
  the first board tried. A trace made only to illustrate a claim can also correct it: on
  day 9, "the next scan sees it" was only true for neighbours later in reading order.
  When a script checks all the cases of a claim, show them as a table, one row per kind
  of case, with an example from the trace and a dash where the board has none, rather
  than "all 27 cases were checked". When no statement board has the case, find the
  smallest board that does by enumeration, trace it, and say it was made: day 9's 2 × 2
  pocket came from the six loops through a 4 × 4 grid. Say what the examples do not show,
  so they do not stand for the general claim: day 9's boards had no dependency between
  pockets. Take from the trace which facts were deduced and which were on the board: a
  draft called a connection deduced that the board already had.
- When a note grows over several sessions, reread it whole before calling it done. A
  review of day 9's analysis found 14 passages to fix:
  - A reconstructed section, written without the discussion it describes, had two bullets
    that gave `none` two different meanings. Mark such a section as reconstructed.
  - "Not tried" still listed work done later ("Not measured. It was measured
    afterwards"). When later work does an item, rewrite it or move it.
  - A comparison of two computers set the search alone on one against the whole day on
    the other, and gave 2.5 times instead of about 2. Compare the same work, and time it
    again if needed.
  - An argument skipped a step that the reader needed. Before adding the step, check
    every case of the claim with a script. On day 9 that took 27 cases.
- Other notes explore a single topic, such as `docs/Day04-FFT.md`. Write those only when the
  owner asks for them.
- Proofs about a day go in `DayNNVerified.lean`, which imports `DayNN.lean` and does not
  change it. A hidden property of the input is a `Prop` hypothesis, checked by a `Bool`
  function proved sound, like `Gap` and `hasGap` in `Day01Verified.lean`.
- To prove that a recursion ends without proving a helper correct, check the helper's result
  when the function runs: `if h : bounds then recurse else none`, with `decreasing_by`
  using `h`. On day 8, `origin` checks the bounds that `stepOf` returns. When the binary
  search was replaced with a formula, no proof had to change.
- `Grid.parse` takes a total `Char → α`. To reject unknown characters, parse with
  `Grid.parse id` and convert the cells with `mapM` in `Except`, as in day 9.
- For a line with a fixed format, match it directly: its list of words, as in day 11's
  `Modifier.parse`, or its list of characters, as in day 12's `parseHeader`
  (`['R', 'o', 'o', 'm', ' ', '"', c, '"', ':']`). It is simpler than cutting the string.
- A day with no part 2, such as the last one, returns a `String` from `part2` that says so,
  not `0`, which looks like an answer. `Solution.of` accepts any type with `ToString`.
- When a function does several steps that share the same data, put that data in a structure
  and write one function per step, so the main function reads as a summary of the method,
  as day 12's `Block` does for `combine`. Time the code before and after: the first split of
  `combine` was 28% slower, and the answers did not show it. A split can also be faster:
  day 9's `step` became five helpers, and part 2 went from 13.6 ms to 11.3 ms. The gain came
  from `newNeighbours` leaving with `return none` at the first failure, where the old loop
  set a flag and checked the remaining directions: a `break` in the old loop gave 95% of it,
  and checked a third fewer directions. So an early exit is worth looking for in any loop
  that sets a flag, split or not. The split also showed that `step` returned a `changed`
  flag that was always `!touched.isEmpty`, so it was dropped.
- When a signature uses `Nat` for different things, name the kind that is not a count or a
  size with an `abbrev`, as day 12's `Node`. It costs nothing at runtime. The pitfall about
  dot notation through an `abbrev` only matters if methods are called on it.
- Name things after the statement, not after a picture of the method. On day 12, `top` and
  `below` assumed levels stacked from the mundane rooms up, and "below" could also mean the
  room to the south. They became `workshop`, the statement's word, and `childLevel`, which
  says what the value is used for.
- When a key or index is guaranteed to exist, by the parser or by how the structure is
  built, read it with `!` and write the reason in the docstring. A default with `getD` is
  never used and reads as if it meant something. On a broken invariant `!` prints a panic and
  then goes on with the default, so it gives the same result, but loudly. Day 10's
  `best[robots]!` and day 12's `childLevel[·]!` do this.
- Compute a value in the branch that uses it, not before a `match` where other branches
  ignore it. On day 12, `childLevel` moved into the `some` branch of `fewestSteps`.
- For backtracking over a large structure, thread it through `StateM` and undo each change
  by hand when a branch fails, as `walk` did on day 9 (commit `65c2aa2`, before the search
  was replaced by deduction). Keeping the old state to restore it
  makes it shared, and every `set` copies the whole array. State that only flows downwards
  can be an argument instead, which needs no undo.

## Lean pitfalls on this toolchain

- `Array` only updates in place when the reference is unique. Keeping the old value in a
  loop copies the whole array on every write. So does mentioning it later in the same
  expression, even in an unused `match` branch. Only timing catches this, not tests.
  For an array of arrays, update the inner one with `outer.modify i (·.push x)`: reading it
  with `[i]!` and writing it back with `set!` copies it on every update.
- `{ s with f := s.f.set! i x }` copies the whole array: `s` still holds it during the
  `set!`. Destructure first, `let { f, g } := s`, then build `{ f := f.set! i x, g }`. On
  day 9 this made the deduction of part 2 go from 230 ms to 15 ms.
- A `for` with several `mut` variables, and above all with an early `return`, keeps them in a
  tuple, and the tuple may still hold a value when it is passed to a function. That value is
  then shared, and every update inside the function copies it. On day 9 a worklist written
  this way was 70 times slower. The IR shows an `inc` just before the call. Write the loop as
  a recursive function that takes the value as an argument. Not every such loop copies:
  day 9's `record` changed `l` and `touched` in a `for`, and its IR took `l` out of the tuple
  and freed the tuple before calling `connect`. It only built a new `Prod.mk` on each
  iteration, and the recursion was 3% faster, not 70 times. In the IR, an `inc` before the
  call means a copy, and a `Prod.mk` alone means an allocation.
- Calling `pop?` on a `mut` heap inside a loop, as `let some (e, rest) := heap.pop? | break`,
  copies the heap's array on every call: the `| break` branch keeps `heap` alive. Move it out
  first: `let h := heap; heap := {}; let some (e, rest) := h.pop? | break`. On day 10 the
  first form made an A* search with `MaxHeap` 7 to 15 times slower. The cause is a guess
  from timing, not checked in the IR.
- `Array` operations do not fuse: each `filter` or `filterMap` in a chain builds a new array.
  To count or test, use `countP`, `any` or `all`, which allocate nothing. On day 3 this made
  part 2 about 25% faster. A linear `contains` on short sorted arrays (about 12 elements) was
  faster than `binSearchContains`. Nested `flatMap` builds and joins a small array for each
  element. To build an array of results in a hot path, push into one array in a loop, and
  pass it to helpers that append to it. On day 12, edges built with nested `flatMap` made
  part 1 take 128 ms instead of 100 ms. The cause was found by timing, not with the profiler.
- A `for` that changes two `mut` variables carries them in a tuple, and the compiler may free
  and rebuild it on most iterations. In day 9's region search that was about a quarter of
  the time. Make the inner loop change only one variable, for example by marking a cell as
  seen when it leaves the stack instead of when it enters it.
- Small functions in a hot loop are not always inlined: day 9's `Tile.opensTo` was a call
  costing about a fifth of the search. Add `@[inline]`. `Array Bool` boxes every element:
  for flags in a hot loop, use a `ByteArray`.
- Lean does not cache calls to pure functions, and does not move them out of a loop.
  Compute what does not depend on the loop variable before the loop. On day 4,
  recomputing the positions of each color for every `d` made part 2 take 7 s instead of
  60 ms. Only timing catches this, not tests.
- Dot notation does not see through an `abbrev`: it uses the inferred type. With
  `abbrev Pattern := Array CharPattern`, `(xs ++ ys).fewestInstructions` looks for
  `Array.fewestInstructions`. Write `Pattern.fewestInstructions (xs ++ ys)` or annotate the
  type.
- In `do` notation, `return` inside a `match` arm, even one bound with `let x ← match …`,
  leaves the whole function, not just the arm. Use `pure` for the value of the arm. Tests
  rarely catch it: on day 7 it would only have skipped other rules and the memo update.
- `"+17".toInt?` is `none`, while `"-17".toInt?` works. Drop a leading `+` before parsing.
- Two ways to get a wrong answer silently: `a[i]!` out of bounds prints a panic but keeps
  running with the default value, and `(-1 : Int).toNat` is `0`, a valid index.
- `deriving Ord` compares fields in declaration order. `binSearchContains` on an array
  sorted by another order gives wrong answers without any error.
- `zipIdx` gives `(element, index)`, the reverse of Rust's `enumerate`. `List.inter` does not
  exist in core. `Array.getD` takes a default of the element type, `Option.getD` one of the
  type inside the `Option`.
- Tuples have no `Ord` instance: use a structure with `deriving Ord`.
- `xs[i]!` and `m.get! k` need `Inhabited` for the element type, and fail with "failed to
  synthesize Inhabited". Derive it on structures that are read with `!`, as day 12 does
  for `Door` and `Description`.
- In `#guard`, `a.bind f |>.map g == b` does not parse as intended: on day 12 it gave a
  type mismatch and "unexpected token '=='". Use parentheses: `(a.bind f).map g == b`.
- A structure or class cannot have a field named `mk`: it is the name of the constructor.
- A definition must come before its uses in the file. There are no forward declarations.
- `Lean.RBMap` is deprecated: use `Std.TreeMap`. `HashMap.empty` does not exist: use `{}` or
  `emptyWithCapacity`.
- `trimAscii` and `drop` return slices, so add `.toString`. `String.lines` returns an iterator.
- `"".front` does not fail, it returns a default character.
- `Except` has no `BEq`, so write `(x).toOption == some y` in `#guard`.
- `#guard` runs in the interpreter and cannot do `IO`.
- `Nat` subtraction truncates. `%` on `Int` behaves like `rem_euclid`.
- A `Nat` too big for a machine word switches to big-number arithmetic, which allocates. On
  day 8, a binary search over `[1, p]` with `p` near `10^14` took 20 µs per call, 60 times
  more than a closed formula. The likely cause, not measured on its own: its first rounds
  square numbers near `10^28`. Keep bounds tight before squaring. `Nat.sqrt` is in core:
  it is the floor square root, and uses no axioms.
- `omega` only handles linear arithmetic, but it treats a product such as `k * k` as an
  unknown. Expand nonlinear terms into a sum of such products first, with `Nat.add_mul` and
  `Nat.mul_add`, as in `two_mul_le` on day 8.
- Pure code can move past a timer: wrap it with `IO.lazyPure` when measuring.
- `mvcgen` is deprecated in favour of `vcgen`, which is experimental here and needs
  `set_option experimental.vcgen true`. They use different APIs. `vcgen` uses `Std.WP`:
  `apply Id.of_run_eq_wp h` (pass `h`, or unification goes wrong), invariants as plain
  functions such as `fun pref suff out => …`. `mvcgen` uses `Std.Do`: `Id.of_wp_run_eq`,
  `⇓`, `⌜⌝` and `mleave`.
- `omit [...] in` goes before the docstring. After it, it is a parse error.
- `#print axioms` in another file reads the last `lake build`, so a stale `.olean` can show
  `sorryAx` for a finished proof. Rebuild first.
- `(·.width, ·.height)` is a function of two arguments, not `fun b => (b.width, b.height)`.
  Each `·` is a new argument.
- With `autoImplicit`, a typo or a missing `open` turns an unknown name into an implicit
  variable, and the error says "Function expected" instead of "unknown identifier".
- `decide` gets stuck on anything that builds a `HashMap`, and `native_decide` adds an axiom.
  Check such examples with `#guard`.
- Core has no `List.Subperm` lemmas and no `List.Perm.prod_eq`, only `List.Perm.prod_nat` and
  `sum_nat`. For pigeonhole arguments, `List.Nodup.length_le_of_subset` is enough.
- `Std.Internal.Parsec` works but is internal, so its API may change.
- On macOS, `sed` does not support `\b`. Use `perl` for that. There is no `timeout`
  command either: to bound a run, start it in the background and kill it after a `sleep`.

## Not done or not verified yet

- The downloader has only been tested against a local server, never adventofcode.com.
- Batteries, Plausible and ParseIt have never been built here: downloading external code
  was blocked by the permission system. Batteries and Plausible have a `v4.35.0` tag. For
  ParseIt, use commit `fd28b1c6cc58b241ac0663bdebffe51cb37bbb52`, and check that the manifest
  pins `UnicodeBasic` to `6e48acac…`.
- The 2025 ports have only been tested with the statement examples, not the real inputs.
- 2026 had 12 puzzles, as in 2025. Day 12 was the last one, and had no part 2.
- `MaxHeap` exists in `Aoc2026/Util/MaxHeap.lean`, but there is no min-heap and no BFS helper
  yet. The owner wants to write those themselves. `MaxHeap` works as a min-heap with a
  hand-written `Ord` that compares the priority in reverse. That was measured on day 10 in
  a scratch directory, and day 12's Dijkstra uses it that way (`QueueEntry`).
- Days 10 and 12 have the same code to split the input at blank lines (`groupsOf` on day 12).
  It is not in `Util` yet.
- `MaxHeapVerified.lean` proves the heap correct for `Nat`, and `MaxHeapVerifiedOrd.lean` for
  any `[Std.TransOrd α] [Inhabited α]`. A structure with `deriving Ord` does not get
  `Std.TransOrd`, so the generic proofs do not apply to it without proving that instance.
  `Day01Verified.lean` does it for `Frequency`: first a `compare_def` equation, proved with
  `show instOrdX.ord a b = _`, `cases` and `Ordering.then_eq`, since `rfl` does not prove it.
- No generator for new days: they are created by hand, on purpose.
