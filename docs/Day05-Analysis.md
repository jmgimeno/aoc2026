# Day 5: a search over a bounded state space

A microwave starts at `0` and has a few buttons: append a digit, multiply, divide, replace
a digit, write in octal, and backspace. Part 1 asks for the sum of the distinct values
reachable in at most three presses. Part 2 caps the screen at four digits and asks for the
sum of every reachable value.

This note is based on the session in which the day was solved, the code and the input.

## Representing the buttons

Each kind of button is a constructor of one `inductive Button`, with its parameters as
fields, the way a Rust `enum` with data or a Scala `enum` would do it. The input has one
line, and the buttons are a `List`: the search recurses on the number of presses, not on
the buttons, so either collection would do.

Every parameter in the input is a single digit. AoC allows relying on properties of the
input, so the parser makes that an explicit assumption: it reads exactly one digit and
throws otherwise. Throwing rather than `panic!` matters in Lean, where a panic prints a
message and keeps running with a default value. A `#guard` checks that `[12]` is rejected.

The digits are stored as `Nat`, not `Fin 10`. The first reason given was speed, but the
compiled C for a function taking a `Fin 10` is identical to the one taking a `Nat`: a
structure with one field left after erasing proofs is represented by that field. So the
choice was simplicity, since `Fin` needs `.val` everywhere and its arithmetic wraps.

## Arithmetic or digits

Four of the six buttons are plain arithmetic on the value: append is `10 * v + a`, which
also covers the rule for `0`; multiply and divide are direct; backspace is `v / 10`. Only
two work on the digits:

- **Replace** uses `toString`, `String.replace` and `toNat!`. Working on the text handles
  `[0->8]` on `0` with no special case, since `toString 0` is `"0"`. An arithmetic version
  would see no digit in `0`, and the input has a `[0->B]` button, so the case matters.
- **Octal** uses `Nat.toDigits 8` and reads the digits back as a decimal number. A
  recursion on `n / 8` and `n % 8` would allocate nothing, but the text version is one
  line and fast enough for 10000 values.

Neither `toNat!` can fail: replacing a digit with a digit, or writing in base 8, leaves only
digits. The docstring of `press` says so, since `toNat!` would otherwise be a silent risk.

## How the search was found

The first design was a recursive function taking the set of values so far, the buttons and
the number of presses left, applying every button to every value at each step. It was
refined twice before any code was written:

- **Accumulating means re-expanding.** If each step applies the buttons to the whole
  accumulated set, the values from earlier steps are expanded again and again, and only
  give what is already known.
- **Using only the last step's results is not enough either.** Values come back: in the
  example, `[bksp]` on `9` gives `0` again, so a step's results can include values seen
  earlier. The next layer has to be the new results minus everything seen, which means
  carrying the seen set down the recursion.

The owner then suggested returning the list of layers, and noticed that disjoint layers
make the sum of their sums the answer, with no union.

## A breadth-first search by layers

The values form a graph: each value has an edge to each value one press away. "Reachable
in at most `k` presses" is a breadth-first search to depth `k`, and "reachable at all" is
the full search.

The solution keeps the search as a list of **layers**: layer `k` holds the values first
reached after exactly `k` presses. Each new layer drops the values already seen. That
gives three properties at once:

- each value is expanded only once;
- the layers are disjoint, so the answer is the sum of the sums of the layers, with no
  extra set to deduplicate;
- part 1 is the first four layers, and part 2 is every layer up to the first empty one.

Both parts use the same `nextLayer`, and differ only in when they stop.

## Why part 2 ends

With the cap, the screen shows at most `9999`, so there are at most 10000 values. Each
layer before the empty one adds at least one new value, so the search stops after at most
10000 layers.

Lean cannot see that argument, so `allLayers` is a `partial def`, with the argument in its
docstring. Three options were weighed:

- **`partial def`**, chosen as the simplest. Its cost was checked: a `partial` function runs,
  but a proof cannot unfold it, so a `Day05Verified.lean` could say nothing about it.
- **Fuel**, a step count set to `maxValue + 1`, with a stop at the first empty layer. Nearly
  as short, and it keeps the function total.
- **`termination_by`** with a measure such as `maxValue + 1 - seen.size`. The most faithful,
  but it needs proofs about the values and the size of the `HashSet`.

## Two rules worth checking

- **The cap and part 1.** The cap is a part 2 rule, but the code applies it in both parts.
  That is safe: from `0`, each press adds at most one digit, so three presses give at most
  three digits, and the cap never applies. The argument relies on the parser: `[A]` and
  `[*A]` add at most one digit only because `A` is a single digit, and `[oct]` adds at most
  one at these sizes. The part 1 check in `Tests.lean` confirmed it once the cap was added.
- **Leading zeros.** `[1->0]` on `12` gives `02`. The screen shows a number, so the code
  reads it as `2`. The statement does not cover this case, and the input has no button
  that replaces a digit with `0`, so the choice does not affect the answer.

## The input

| | |
| --- | --- |
| Buttons | 9, with all six kinds represented |
| Values within three presses | 91 |
| Values reachable at all | 8823 of the 10000 that fit on the screen |
| Depth of the full search | 12 presses |
| Layer sizes | 1, 3, 15, 72, 353, 1201, 2543, 2833, 1390, 345, 56, 10, 1 |

The state space is small, and the search is shallow: everything reachable is reached
within 12 presses. The layers grow fast and then die out once most values have been seen.
The unreachable values start at `2918`.

## What carries over

- **When the state space is bounded, search it all.** With at most 10000 states, there is
  no need to reason about which buttons matter.
- **Layers are a cheap way to deduplicate.** Keeping each value only in the layer where it
  first appears makes the sum straightforward.
- **Check that a rule from part 2 does not change part 1.** Here the digit count settles it.
- **Note the cases the statement leaves open,** and check whether the input reaches them.
