import Mathlib

/-!
# OEIS A359008: Jane Street's infinite sidewalk's greedy walk inverse mapping

Source: https://oeis.org/A359008
Credit: @dotneet

Consider Jane Street's infinite sidewalk (OEIS A358838): slabs are numbered `n = 0, 1, 2, ...`
and each slab `s` carries the label `L(s) = 1 + ⌊s / 2⌋`. The greedy walk (OEIS A359005) starts
at slab `0` and at each step jumps backwards by `L(s)` if `s - L(s) ≥ 0` has not yet been visited,
and otherwise jumps forwards by `L(s)` to `s + L(s)`.

OEIS A359008 defines `a(n)` as the smallest (equivalently unique) nonnegative integer `i` such
that the greedy walk visits slab `n` at step `i`. It is conjectured that `a(n)` exists for every
nonnegative integer `n`, i.e., the greedy walk visits every nonnegative integer.
-/

namespace OMA.S_oeis_a359008

/-- Label on slab `s` of Jane Street's infinite sidewalk: `L(s) = 1 + ⌊s / 2⌋`. -/
def slabLabel (s : ℕ) : ℕ :=
  1 + s / 2

/-- State `(currentSlab, visitedSlabs)` after `i` steps of the greedy walk (OEIS A359005),
starting at slab `0` with `{0}` visited. -/
def greedyWalkState : ℕ → ℕ × Finset ℕ
  | 0 => (0, {0})
  | i + 1 =>
    let (s, vis) := greedyWalkState i
    let l := slabLabel s
    let next := if l ≤ s ∧ s - l ∉ vis then s - l else s + l
    (next, insert next vis)

/-- Position at step `i` of Jane Street's infinite sidewalk greedy walk (OEIS A359005). -/
def greedyWalk (i : ℕ) : ℕ :=
  (greedyWalkState i).1

/-- Conjecture (OEIS A359008): the inverse mapping `a(n)` exists for every nonnegative integer `n`,
meaning the greedy walk visits every slab `n ∈ ℕ`. -/
theorem main : ∀ n : ℕ, ∃ i : ℕ, greedyWalk i = n := by
  sorry

end OMA.S_oeis_a359008
