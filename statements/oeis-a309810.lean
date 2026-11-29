import Mathlib

/-!
# OEIS A309810: Orders of Parker rings

Source: https://oeis.org/A309810
Credit: @dotneet

A ring `ℤ / nℤ` (`ZMod n`, `n ≥ 2`) is called a Parker ring (after Matt Parker's magic square of
squares; see Onno M. Cain, arXiv:1908.03236) if no `3 × 3` magic square consisting of `9` pairwise
distinct squares in `ZMod n` exists (meaning all `3` row sums, all `3` column sums, and both main
diagonal sums are equal).

OEIS A309810 conjectured that its published list of 70 orders ending at 114 was complete.
This historical claim is false. Observation 9.3 of Cain (https://arxiv.org/abs/1908.03236)
includes 129 among the Parker orders for the same rings ℤ/nℤ. The statement below records
the original completeness claim so that 129 is a counterexample to `main`.
-/

namespace OMA.S_oeis_a309810

/-- `ZMod n` is a Parker ring if no `3 × 3` magic square of `9` distinct squared elements exists
in `ZMod n`. -/
def IsParkerRing (n : ℕ) : Prop :=
  ¬ ∃ M : Fin 3 → Fin 3 → ZMod n, ∃ S : ZMod n,
    (∀ r c, ∃ x : ZMod n, x ^ 2 = M r c) ∧
    Function.Injective (fun p : Fin 3 × Fin 3 => M p.1 p.2) ∧
    (∀ r, ∑ c : Fin 3, M r c = S) ∧
    (∀ c, ∑ r : Fin 3, M r c = S) ∧
    (∑ i : Fin 3, M i i) = S ∧
    (∑ i : Fin 3, M i (2 - i)) = S

/-- The conjectured complete list of orders of Parker rings. -/
def parkerRingOrders : Finset ℕ :=
  {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
   21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 33, 34, 36, 38, 39, 40, 42,
   43, 44, 46, 47, 48, 49, 51, 52, 56, 57, 60, 62, 64, 66, 67, 68, 69,
   72, 75, 76, 78, 80, 84, 86, 88, 92, 93, 94, 96, 100, 102, 104, 112, 114}

theorem main : ∀ n : ℕ, 2 ≤ n → (IsParkerRing n ↔ n ∈ parkerRingOrders) := by
  sorry

end OMA.S_oeis_a309810
