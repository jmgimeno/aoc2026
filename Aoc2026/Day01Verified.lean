import Aoc2026.Day01
import Aoc2026.Util.MaxHeapVerifiedOrd

/-!
Proofs about the real `Day01` solution, which this file imports rather than copies.

Contents:
1. `Std.TransOrd Frequency` and `Std.TransOrd (Rev α)`, so the generic heap proofs in
   `MaxHeapVerifiedOrd.lean` apply.
2. The product of the values does not depend on their order.
3. `bottomK` and `topK` return the `k` smallest and largest elements.
4. `frequencies` counts correctly.
5. Under the hidden property of the input (the third and fourth counts differ), the
   answer is unique, so `part1` and `part2` are *the* answers: `part1_correct` and
   `part2_correct`.
6. `hasGap` checks the hidden property on an input, and `gap_of_hasGap` proves the check
   sound. It holds for the statement's example and for the real input.
-/

namespace Aoc2026.Day01

/-! ## 1. A lawful order on `Frequency` -/

/-- The generic heap proofs need `[Inhabited α]`. Any value works. -/
instance : Inhabited Frequency := ⟨⟨0, 0⟩⟩

/-- What `deriving Ord` generates, as an equation: compare by `count`, then by `value`.

The derived function is `instOrdFrequency.ord`, a `match` on both structures that ends in
`.then Ordering.eq`. So `rfl` does not prove this directly: `show` exposes that function,
`cases` lets its `match` reduce, and `Ordering.then_eq` removes the trailing `.then .eq`. -/
theorem Frequency.compare_def (a b : Frequency) :
    compare a b = (compare a.count b.count).then (compare a.value b.value) := by
  show instOrdFrequency.ord a b = _
  cases a; cases b
  simp only [instOrdFrequency.ord, Ordering.then_eq]

/-- The order on `Frequency` is lawful, so the generic heap proofs apply to it. `deriving Ord`
does not provide this, so it is proved by hand. `Std.TransOrd` has two fields:

- `eq_swap : compare a b = (compare b a).swap`, the order is antisymmetric. Both comparisons
  of `Nat` swap, and so does their `.then`.
- `isLE_trans : (compare a b).isLE → (compare b c).isLE → (compare a c).isLE`, the order is
  transitive. Once the lexicographic order is written with `<`, `=` and `≤` on the fields,
  it is arithmetic for `omega`. -/
instance : Std.TransOrd Frequency where
  eq_swap {a b} := by
    repeat rw [Frequency.compare_def]
    rw [Ordering.swap_then]
    repeat rw [← Std.OrientedCmp.eq_swap]

  isLE_trans {a b c} hab hbc := by
    rw [Frequency.compare_def] at hab hbc ⊢
    rw [Ordering.isLE_then_iff_or] at hab hbc ⊢
    simp only [Nat.compare_eq_lt, Nat.compare_eq_eq, Nat.isLE_compare] at hab hbc ⊢
    omega

/-! ### The reversed order -/

/-- The generic heap proofs need `[Inhabited (Rev α)]` for `topK`. It wraps `default`. -/
instance [Inhabited α] : Inhabited (Rev α) := ⟨⟨default⟩⟩

/-- Comparing two `Rev` compares their values the other way round. True by definition. -/
theorem Rev.compare_def {α : Type} [Ord α] (a b : Rev α) :
    compare a b = compare b.val a.val := rfl

/-- Reversing a lawful order gives a lawful order: swapping is the same law with the
arguments exchanged, and transitivity follows the chain in the opposite direction. -/
instance {α : Type} [Ord α] [Std.TransOrd α] : Std.TransOrd (Rev α) where
  eq_swap {a b} := by
    repeat rw [Rev.compare_def]
    exact Std.OrientedOrd.eq_swap

  isLE_trans {a b c} hab hbc := by
    rw [Rev.compare_def] at hab hbc ⊢
    exact Std.TransCmp.isLE_trans hbc hab

/-! ## 2. The product does not depend on the order -/

/-- Multiplying the values with `foldl` from `n` is `n` times their `List.prod`. The
accumulator `n` is general so that the induction hypothesis applies after each step. -/
theorem foldl_mul_value (l : List Frequency) (n : Nat) :
    l.foldl (· * ·.value) n = n * (l.map (·.value)).prod := by
  induction l generalizing n with
  | nil => simp
  | cons f l ih => simp [ih, Nat.mul_assoc]

/-- The product that `part1` and `part2` compute is the same for any permutation of the
frequencies, so the order in which `HashMap` and the heap return them does not matter. -/
theorem product_perm {xs ys : Array Frequency} (h : xs.toList.Perm ys.toList) :
    xs.foldl (· * ·.value) 1 = ys.foldl (· * ·.value) 1 := by
  repeat rw [← Array.foldl_toList, foldl_mul_value]
  have hm := h.map (·.value)
  rw [hm.prod_nat]

/-! ## 3. `bottomK` and `topK` return the `k` smallest and largest elements -/

-- `IsHeap`, `Le`, `push_perm`, `pop?_perm`, `pop?_max`, … from `MaxHeapVerifiedOrd`.
open Aoc2026.MaxHeap.Ord

variable {α : Type} [Ord α] [Std.TransOrd α] [Inhabited α]

/-- The invariant of the fold in `bottomK` after reading `seen`, with the heap `h` and the
elements `dropped` that were popped out of it:

- `heap`: `h` is a valid heap.
- `perm`: nothing was invented or lost, the heap and the dropped elements are what was read.
- `size`: the heap holds `k` elements, or all of them if fewer were read.
- `below`: everything in the heap is no larger than anything dropped. -/
structure BotInv (k : Nat) (h : MaxHeap α) (dropped seen : List α) : Prop where
  heap : IsHeap h.data
  perm : (h.data.toList ++ dropped).Perm seen
  size : h.size = min k seen.length
  below : ∀ a ∈ h.data.toList, ∀ b ∈ dropped, Le a b

/-- One step of the fold in `bottomK`, with a name so that lemmas can talk about it. It is a
copy of the lambda, but `bottomK_eq` is proved by `rfl`, so it breaks if they diverge. -/
def bottomStep (k : Nat) (h : MaxHeap α) (x : α) : MaxHeap α :=
  let h := h.push x
  if hs : h.size > k then (h.pop?.get (pop?_isSome h (by omega))).2 else h

omit [Std.TransOrd α] [Inhabited α] in
/-- `bottomK` is a `List.foldl` of `bottomStep` from the empty heap. -/
theorem bottomK_eq (k : Nat) (xs : Array α) :
    bottomK k xs = (xs.toList.foldl (bottomStep k) {}).data := by
  unfold bottomK
  rw [Array.foldl_toList]
  rfl

/-- One step of the fold keeps the invariant, with a new list of dropped elements.

If the heap grows beyond `k`, its largest element `y` is popped and joins the dropped ones:
it is no smaller than what stays, and no larger than what was dropped before. Otherwise the
heap had fewer than `k` elements, so nothing had been dropped yet. -/
theorem botInv_step (k : Nat) (h : MaxHeap α) (d seen : List α) (x : α)
    (inv : BotInv k h d seen) : ∃ d', BotInv k (bottomStep k h x) d' (seen ++ [x]) := by
  -- Facts about the push, shared by both cases.
  have hp := push_perm h x
  have hh := push_isHeap h x inv.heap
  have e1 : (h.push x).data.size = h.data.size + 1 := by simpa using hp.length_eq
  have hsz : h.data.size + d.length = seen.length := by simpa using inv.perm.length_eq
  have hsize : h.data.size = min k seen.length := inv.size
  have hseen : (h.data.toList ++ (d ++ [x])).Perm (seen ++ [x]) := by
    simpa using inv.perm.append_right [x]
  unfold bottomStep
  dsimp only
  split <;> rename_i hs <;> simp only [MaxHeap.size] at hs
  · -- Pop of `y`: the largest of the old heap plus `x` joins the dropped elements.
    -- Name the result of `pop?`; once it is `some (y, h2)`, `Option.get_some` removes `.get`.
    have hne : 0 < (h.push x).size := by simp only [MaxHeap.size]; omega
    obtain ⟨⟨y, h2⟩, hpop⟩ := Option.isSome_iff_exists.mp (pop?_isSome (h.push x) hne)
    simp only [hpop, Option.get_some]
    have hp2 := pop?_perm _ _ _ hpop
    have hmax := pop?_max _ hh _ _ hpop
    -- The old heap plus `x` is `y` plus the new heap.
    have hall : (h.data.toList ++ [x]).Perm (y :: h2.data.toList) := hp.symm.trans hp2
    refine ⟨y :: d, pop?_isHeap _ hh _ _ hpop, ?_, ?_, ?_⟩
    · -- perm: h2 ++ y :: d ~ (y :: h2) ++ d ~ h ++ [x] ++ d ~ h ++ (d ++ [x]) ~ seen ++ [x]
      have h0 : (h2.data.toList ++ y :: d).Perm ((y :: h2.data.toList) ++ d) := by
        simp [List.perm_middle]
      have h1 : (h.data.toList ++ [x] ++ d).Perm (h.data.toList ++ (d ++ [x])) := by
        simp only [List.append_assoc]
        exact List.perm_append_comm.append_left _
      exact h0.trans ((hall.symm.append_right d).trans (h1.trans hseen))
    · -- size: one element in, one out, and the heap was already full.
      have e2 : (h.push x).data.size = h2.data.size + 1 := by simpa using hp2.length_eq
      simp only [MaxHeap.size, List.length_append, List.length_cons, List.length_nil]
      omega
    · -- below: everything left is ≤ `y`, and `y` is ≤ everything dropped before.
      intro a ha b hb
      have hay : Le a y := hmax a (by simpa using ha)
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hay
      · have hy : y ∈ h.data.toList ++ [x] := hall.symm.subset (by simp)
        rcases List.mem_append.mp hy with hy | hy
        · -- `y` was in the old heap, so it is ≤ `b`.
          exact le_trans hay (inv.below y hy b hb)
        · -- `y` is `x`: then the new heap is the old one, and `a` was already there.
          obtain rfl : y = x := by simpa using hy
          have hc : h.data.toList.Perm h2.data.toList :=
            (List.perm_cons y).mp (List.perm_append_comm.trans hall)
          exact inv.below a (hc.symm.subset ha) b hb
  · -- No pop: the heap had fewer than `k` elements, so nothing was ever dropped.
    obtain rfl : d = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨[], hh, ?_, ?_, ?_⟩
    · rw [List.append_nil]
      exact hp.trans (by simpa using hseen)
    · simp only [MaxHeap.size, List.length_append, List.length_cons, List.length_nil]
      omega
    · simp

/-- The whole fold keeps the invariant, from any starting state. By induction on the list
that remains, applying `botInv_step` to each element. -/
theorem botInv_foldl (k : Nat) (l : List α) (h : MaxHeap α) (d seen : List α)
    (inv : BotInv k h d seen) : ∃ d', BotInv k (l.foldl (bottomStep k) h) d' (seen ++ l) := by
  induction l generalizing h d seen with
  | nil =>
    -- Nothing left to read: the state does not change.
    simp [List.append_nil]
    exact ⟨d, inv⟩
  | cons x l ih =>
    -- Read `x` with `botInv_step`, then the rest of the list with `ih`.
    obtain ⟨d', inv'⟩ := botInv_step k h d seen x inv
    simpa using ih _ _ _ inv'

/-- `bottomK` returns the `k` smallest elements. There is a list `rest` of the elements left
out such that nothing was invented or lost, the result has `k` elements (or all of them),
and no element of `rest` is smaller than an element of the result. `rest` is what the fold
dropped, and the three properties come from the invariant at the end. -/
theorem bottomK_spec (k : Nat) (xs : Array α) :
    ∃ rest : List α,
      ((bottomK k xs).toList ++ rest).Perm xs.toList ∧
      (bottomK k xs).size = min k xs.size ∧
      ∀ a ∈ (bottomK k xs).toList, ∀ b ∈ rest, Le a b := by
  -- The empty heap, before reading anything, satisfies the invariant.
  have init : BotInv k ({} : MaxHeap α) [] [] := by
    refine ⟨?_, List.Perm.refl _, ?_, by simp⟩
    · -- `IsHeap` of an empty array: there is no position `i` with `1 < i ≤ 0`.
      intro i h1 h2
      simp [EmptyCollection.emptyCollection, MaxHeap.empty] at h2
      omega
    · simp [MaxHeap.size, EmptyCollection.emptyCollection, MaxHeap.empty]
  -- Run the whole fold; the dropped elements at the end are `rest`.
  obtain ⟨d, inv⟩ := botInv_foldl k xs.toList {} [] [] init
  rw [bottomK_eq]
  refine ⟨d, ?_, ?_, inv.below⟩
  · simpa using inv.perm
  · simpa [MaxHeap.size] using inv.size

/-- `topK` returns the `k` largest elements: the same three properties as `bottomK_spec`,
with no element of `rest` larger than an element of the result. It is `bottomK_spec` for
`Rev α`, mapped back to `α`. -/
theorem topK_spec (k : Nat) (xs : Array α) :
    ∃ rest : List α,
      ((topK k xs).toList ++ rest).Perm xs.toList ∧
      (topK k xs).size = min k xs.size ∧
      ∀ a ∈ (topK k xs).toList, ∀ b ∈ rest, Le b a := by
  obtain ⟨r, hperm, hsize, hbelow⟩ := bottomK_spec k (xs.map Rev.mk)
  refine ⟨r.map (·.val), ?_, ?_, ?_⟩
  · -- `map Rev.val` undoes `map Rev.mk`, and permutations survive `map`.
    have := hperm.map (·.val)
    simpa [topK, Function.comp_def] using this
  · simpa [topK] using hsize
  · -- Every element of the result and of `rest` is the `val` of some `Rev`.
    intro a ha b hb
    simp only [topK, Array.toList_map, List.mem_map] at ha
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    -- `Le a' b'` on `Rev α` is `Le b'.val a'.val` on `α`.
    have := hbelow a' ha' b' hb'
    simpa [Le, Rev.compare_def] using this

/-! ## 4. `frequencies` counts correctly -/

/-- One step of the counting fold in `frequencies`, with a name so that lemmas can talk about
it. `frequencies_toList` checks by `rfl` that it is the same as the code. -/
def countStep (m : Std.HashMap Nat Nat) (x : Nat) : Std.HashMap Nat Nat :=
  m.insert x (m.getD x 0 + 1)

/-- The map that `frequencies` builds before turning it into an array. -/
def counts (entries : Array Nat) : Std.HashMap Nat Nat := entries.foldl countStep {}

/-- Pushing every element of a list, transformed by `g`, appends the transformed list. -/
theorem foldl_push {β γ : Type} (g : β → γ) (l : List β) (acc : Array γ) :
    (l.foldl (fun acc p => acc.push (g p)) acc).toList = acc.toList ++ l.map g := by
  induction l generalizing acc with
  | nil => simp
  | cons p l ih => rw [List.foldl_cons, ih]; simp

/-- `frequencies` lists the pairs `(value, count)` of `counts`, as `Frequency` values. -/
theorem frequencies_toList (entries : Array Nat) :
    (frequencies entries).toList =
      (counts entries).toList.map fun p => { count := p.2, value := p.1 } := by
  have h := foldl_push (fun (p : Nat × Nat) => ({ count := p.2, value := p.1 } : Frequency))
    (counts entries).toList #[]
  rw [Array.toList_empty, List.nil_append] at h
  rw [← h]
  simp only [frequencies, Std.HashMap.fold_eq_foldl_toList]
  rfl

/-- The invariant of the counting fold: reading `l` adds its occurrences of `v` to what the
map already had, and `v` is a key afterwards if it was before or it appears in `l`. -/
theorem foldl_countStep (l : List Nat) (m : Std.HashMap Nat Nat) (v : Nat) :
    (l.foldl countStep m).getD v 0 = m.getD v 0 + l.count v ∧
      (v ∈ l.foldl countStep m ↔ v ∈ m ∨ v ∈ l) := by
  induction l generalizing m with
  | nil => simp
  | cons x l ih =>
    obtain ⟨ih1, ih2⟩ := ih (countStep m x)
    rw [List.foldl_cons, ih1, ih2]
    simp only [countStep, Std.HashMap.getD_insert, Std.HashMap.mem_insert, List.count_cons,
      List.mem_cons, beq_iff_eq]
    constructor
    · by_cases h : x = v <;> simp [h] <;> omega
    · by_cases h : x = v <;> simp [h, Ne.symm]

/-- `counts` holds the number of occurrences of each value, `0` for those that are absent. -/
theorem getD_counts (entries : Array Nat) (v : Nat) :
    (counts entries).getD v 0 = entries.count v := by
  simp [counts, ← Array.foldl_toList, (foldl_countStep _ _ v).1, Array.count_toList]

/-- The keys of `counts` are exactly the values of the input. -/
theorem mem_counts (entries : Array Nat) (v : Nat) : v ∈ counts entries ↔ v ∈ entries := by
  simp [counts, ← Array.foldl_toList, (foldl_countStep _ _ v).2, Std.HashMap.not_mem_empty]

/-- Soundness of `frequencies`: every `Frequency` it returns is a value of the input with
its number of occurrences. -/
theorem mem_frequencies {entries : Array Nat} {f : Frequency}
    (hf : f ∈ (frequencies entries).toList) :
    f.count = entries.count f.value ∧ f.value ∈ entries := by
  rw [frequencies_toList, List.mem_map] at hf
  obtain ⟨⟨v, c⟩, hp, rfl⟩ := hf
  rw [Std.HashMap.mem_toList_iff_getElem?_eq_some] at hp
  have hv : v ∈ counts entries := by
    rw [Std.HashMap.mem_iff_isSome_getElem?, hp]; rfl
  rw [Std.HashMap.getElem?_eq_some_getD (fallback := 0) hv, getD_counts] at hp
  exact ⟨(Option.some.inj hp).symm, (mem_counts entries v).mp hv⟩

/-- Completeness of `frequencies`: every value of the input has a `Frequency`. -/
theorem exists_frequency {entries : Array Nat} {v : Nat} (hv : v ∈ entries) :
    ∃ f ∈ (frequencies entries).toList, f.value = v := by
  have hm := (mem_counts entries v).mpr hv
  refine ⟨{ count := (counts entries).getD v 0, value := v }, ?_, rfl⟩
  rw [frequencies_toList, List.mem_map]
  refine ⟨(v, (counts entries).getD v 0), ?_, rfl⟩
  rw [Std.HashMap.mem_toList_iff_getElem?_eq_some]
  exact Std.HashMap.getElem?_eq_some_getD hm

/-- No value appears in two `Frequency`s, because the keys of a `HashMap` are distinct. -/
theorem nodup_values (entries : Array Nat) :
    ((frequencies entries).toList.map (·.value)).Nodup := by
  rw [frequencies_toList, List.map_map]
  have : ((fun (f : Frequency) => f.value) ∘ fun (p : Nat × Nat) =>
      ({ count := p.2, value := p.1 } : Frequency)) = Prod.fst := rfl
  rw [this, Std.HashMap.map_fst_toList_eq_keys]
  exact Std.HashMap.nodup_keys

/-! ## 5. The answers -/

/-- `S` is a valid answer according to the statement: `k` different values of the input, each
at least as good as any value left out. "Good" is `r` on the counts: `(· ≥ ·)` for the most
frequent values, `(· ≤ ·)` for the least frequent. Ties are allowed, so there may be several
valid answers. -/
structure Chosen (r : Nat → Nat → Prop) (entries : Array Nat) (k : Nat) (S : List Nat) :
    Prop where
  nodup : S.Nodup
  length : S.length = k
  mem : ∀ v ∈ S, v ∈ entries
  better : ∀ v ∈ S, ∀ w ∈ entries, w ∉ S → r (entries.count v) (entries.count w)

/-- The hidden property of the input: some cutoff `c` leaves exactly `k` values strictly
better than it. For the most frequent values this says that the `k`-th count is larger than
the next one, so there is no tie at the boundary. -/
def Gap (r : Nat → Nat → Prop) (entries : Array Nat) (k : Nat) : Prop :=
  ∃ c : Nat, ∃ T : List Nat, T.Nodup ∧ T.length = k ∧
    ∀ v, v ∈ T ↔ v ∈ entries ∧ ¬ r c (entries.count v)

/-- Pigeonhole: if `T` has no duplicates, lies inside `S` and is at least as long, then `S`
lies inside `T`. -/
theorem subset_of_length {S T : List Nat} (hT : T.Nodup) (hTS : T ⊆ S)
    (hlen : S.length ≤ T.length) : S ⊆ T := by
  intro s hs
  by_cases ht : s ∈ T
  · exact ht
  · have := List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨ht, hT⟩)
      (List.cons_subset.mpr ⟨hs, hTS⟩)
    simp at this
    omega

/-- With the hidden property, every valid answer is a permutation of the values in the gap.
If a value of the gap were left out, every chosen value would be at least as good, so in the
gap too, and the gap would have more than `k` values. Needs `r` to be transitive. -/
theorem chosen_perm_gap {r : Nat → Nat → Prop} (htrans : ∀ a b c, r a b → r b c → r a c)
    {entries : Array Nat} {k : Nat} {S : List Nat} (hS : Chosen r entries k S) :
    ∀ c T, T.Nodup → T.length = k → (∀ v, v ∈ T ↔ v ∈ entries ∧ ¬ r c (entries.count v)) →
      S.Perm T := by
  intro c T hT hlen hmem
  -- Every value of the gap is chosen: otherwise all of `S` would be in the gap, too many.
  have hTS : T ⊆ S := by
    intro t ht
    by_cases hts : t ∈ S
    · exact hts
    · exfalso
      obtain ⟨hte, htc⟩ := (hmem t).mp ht
      have hST : S ⊆ T := by
        intro s hs
        refine (hmem s).mpr ⟨hS.mem s hs, fun hcs => htc ?_⟩
        exact htrans _ _ _ hcs (hS.better s hs t hte hts)
      have := List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨hts, hS.nodup⟩)
        (List.cons_subset.mpr ⟨ht, hST⟩)
      simp only [List.length_cons, hS.length] at this
      omega
  have hST := subset_of_length hT hTS (by simp [hS.length, hlen])
  exact (List.perm_ext_iff_of_nodup hS.nodup hT).mpr fun v => ⟨fun h => hST h, fun h => hTS h⟩

/-- Under the hidden property, any two valid answers have the same product: both are
permutations of the gap. -/
theorem prod_eq_of_gap {r : Nat → Nat → Prop} (htrans : ∀ a b c, r a b → r b c → r a c)
    {entries : Array Nat} {k : Nat} (hgap : Gap r entries k) {S S' : List Nat}
    (hS : Chosen r entries k S) (hS' : Chosen r entries k S') : S.prod = S'.prod := by
  obtain ⟨c, T, hT, hlen, hmem⟩ := hgap
  exact ((chosen_perm_gap htrans hS c T hT hlen hmem).trans
    (chosen_perm_gap htrans hS' c T hT hlen hmem).symm).prod_nat

/-- With the hidden property, there are at least `k` different values, so `topK` and
`bottomK` return `k` of them. -/
theorem le_size_of_gap {r : Nat → Nat → Prop} {entries : Array Nat} {k : Nat}
    (hgap : Gap r entries k) : k ≤ (frequencies entries).size := by
  obtain ⟨c, T, hT, hlen, hmem⟩ := hgap
  have hsub : T ⊆ (frequencies entries).toList.map (·.value) := by
    intro v hv
    obtain ⟨f, hf, rfl⟩ := exists_frequency ((hmem v).mp hv).1
    exact List.mem_map_of_mem hf
  have := List.Nodup.length_le_of_subset hT hsub
  simpa [hlen] using this

/-- How the code picks: splitting the frequencies into `k` kept ones `R` and the `rest`, with
every kept count `r`-better than every dropped one, gives a valid answer. This connects
`topK_spec` and `bottomK_spec`, which talk about `Frequency`, with `Chosen`, which talks
about values and counts of the input. -/
theorem chosen_of_split {r : Nat → Nat → Prop} {entries : Array Nat} {k : Nat}
    {R rest : List Frequency} (hperm : (R ++ rest).Perm (frequencies entries).toList)
    (hlen : R.length = k) (hdom : ∀ a ∈ R, ∀ b ∈ rest, r a.count b.count) :
    Chosen r entries k (R.map (·.value)) where
  nodup := by
    have h := (hperm.map (·.value)).symm.nodup (nodup_values entries)
    rw [List.map_append] at h
    exact h.sublist (List.sublist_append_left _ _)
  length := by simp [hlen]
  mem := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact (mem_frequencies (hperm.subset (List.mem_append_left _ ha))).2
  better := by
    intro v hv w hw hwS
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    obtain ⟨f, hf, rfl⟩ := exists_frequency hw
    -- The `Frequency` of `w` was not kept, so it is in `rest`.
    have hfr : f ∈ rest := by
      rcases List.mem_append.mp (hperm.symm.subset hf) with h | h
      · exact absurd (List.mem_map_of_mem h) hwS
      · exact h
    have := hdom a ha f hfr
    rwa [(mem_frequencies (hperm.subset (List.mem_append_left _ ha))).1,
      (mem_frequencies hf).1] at this

/-- `Le` on `Frequency` compares the counts first, so it implies `≤` on the counts. -/
theorem count_le_of_le {a b : Frequency} (h : Le a b) : a.count ≤ b.count := by
  unfold Le at h
  rw [Frequency.compare_def, Ordering.isLE_then_iff_or] at h
  simp only [Nat.compare_eq_lt, Nat.compare_eq_eq] at h
  omega

/-- The values multiplied by `part1` are a valid answer, if there are at least 3 values. -/
theorem part1_chosen (entries : Array Nat) (h3 : 3 ≤ (frequencies entries).size) :
    Chosen (· ≥ ·) entries 3 ((topK 3 (frequencies entries)).toList.map (·.value)) := by
  obtain ⟨rest, hperm, hsize, hdom⟩ := topK_spec 3 (frequencies entries)
  refine chosen_of_split (rest := rest) (by simpa using hperm) ?_ ?_
  · simp [hsize]; omega
  · exact fun a ha b hb => count_le_of_le (hdom a ha b hb)

/-- The values multiplied by `part2` are a valid answer, if there are at least 3 values. -/
theorem part2_chosen (entries : Array Nat) (h3 : 3 ≤ (frequencies entries).size) :
    Chosen (· ≤ ·) entries 3 ((bottomK 3 (frequencies entries)).toList.map (·.value)) := by
  obtain ⟨rest, hperm, hsize, hdom⟩ := bottomK_spec 3 (frequencies entries)
  refine chosen_of_split (rest := rest) (by simpa using hperm) ?_ ?_
  · simp [hsize]; omega
  · exact fun a ha b hb => count_le_of_le (hdom a ha b hb)

/-- `part1` is the product of the values that `topK` keeps. -/
theorem part1_eq_prod (entries : Array Nat) :
    part1 entries = ((topK 3 (frequencies entries)).toList.map (·.value)).prod := by
  rw [part1, ← Array.foldl_toList, foldl_mul_value, Nat.one_mul]

/-- `part2` is the product of the values that `bottomK` keeps. -/
theorem part2_eq_prod (entries : Array Nat) :
    part2 entries = ((bottomK 3 (frequencies entries)).toList.map (·.value)).prod := by
  rw [part2, ← Array.foldl_toList, foldl_mul_value, Nat.one_mul]

/-- **Part 1 is correct.** If the input has the hidden property, then `part1` is the product
of the three most frequent values, for any valid choice of them. -/
theorem part1_correct (entries : Array Nat) (hgap : Gap (· ≥ ·) entries 3) (S : List Nat)
    (hS : Chosen (· ≥ ·) entries 3 S) : part1 entries = S.prod := by
  rw [part1_eq_prod]
  exact prod_eq_of_gap (r := (· ≥ ·)) (fun _ _ _ h1 h2 => Nat.le_trans h2 h1) hgap
    (part1_chosen entries (le_size_of_gap hgap)) hS

/-- **Part 2 is correct.** If the input has the hidden property, then `part2` is the product
of the three least frequent values, for any valid choice of them. -/
theorem part2_correct (entries : Array Nat) (hgap : Gap (· ≤ ·) entries 3) (S : List Nat)
    (hS : Chosen (· ≤ ·) entries 3 S) : part2 entries = S.prod := by
  rw [part2_eq_prod]
  exact prod_eq_of_gap (r := (· ≤ ·)) (fun _ _ _ h1 h2 => Nat.le_trans h1 h2) hgap
    (part2_chosen entries (le_size_of_gap hgap)) hS

/-! ## 6. Checking the hidden property -/

/-- Checks the hidden property: whether some count, used as the cutoff, leaves exactly `k`
values strictly better. The `(k+1)`-th count is a count of the input, so trying the counts
as cutoffs is enough to find a gap if there is one. -/
def hasGap (r : Nat → Nat → Prop) [DecidableRel r] (entries : Array Nat) (k : Nat) : Bool :=
  let fs := (frequencies entries).toList
  fs.any fun f => (fs.filter fun g => !decide (r f.count g.count)).length == k

/-- The check is sound: when it says `true`, the input has the hidden property, with the
values strictly better than the cutoff as the gap. -/
theorem gap_of_hasGap {r : Nat → Nat → Prop} [DecidableRel r] {entries : Array Nat} {k : Nat}
    (h : hasGap r entries k = true) : Gap r entries k := by
  simp only [hasGap, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨f, -, hlen⟩ := h
  let q := fun (g : Frequency) => !decide (r f.count g.count)
  refine ⟨f.count, ((frequencies entries).toList.filter q).map (·.value), ?_, ?_, ?_⟩
  · exact (nodup_values entries).sublist (List.filter_sublist.map _)
  · simpa using hlen
  · intro v
    simp only [List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨g, ⟨hg, hq⟩, rfl⟩
      obtain ⟨hc, hv⟩ := mem_frequencies hg
      refine ⟨hv, ?_⟩
      rw [← hc]
      simpa [q] using hq
    · rintro ⟨hv, hr⟩
      obtain ⟨g, hg, rfl⟩ := exists_frequency hv
      refine ⟨g, ⟨hg, ?_⟩, rfl⟩
      show (!decide (r f.count g.count)) = true
      rw [(mem_frequencies hg).1]
      simpa using hr

/-- The statement's example. It has the hidden property for both parts. -/
def sampleEntries : Array Nat :=
  #[57, 57, 55, 57, 76, 78, 57, 45, 43, 78, 43, 76, 43, 78, 57, 45, 57, 76, 43, 43, 76]

#guard hasGap (· ≥ ·) sampleEntries 3
#guard hasGap (· ≤ ·) sampleEntries 3

end Aoc2026.Day01
