import Mathlib

/-!
# OEIS A360917: Longest induced path in the grid graph P_4 × P_n

Source: https://oeis.org/A360917
Credit: @dotneet

The grid graph `P_m × P_n` has vertices in an `m × n` rectangle, with
edges between horizontally or vertically consecutive vertices. An induced
path is a sequence of distinct vertices where two vertices are adjacent
in the grid exactly when they are consecutive in the sequence. For `n ≥ 1`, the greatest
number of vertices in such a path in `P_4 × P_n` is
`3 * (n + 1) - 2 - ⌊(n + 1) / 3⌋ - [n = 4]`, or `A047408(n + 1) - [n = 4]`.
In particular the maximum in a 4 × 4 grid is 11. Blondin Massé and Goupil
proved the width-four formula in “Snake Polyominoes of Maximal Area in a
Rectangle” (https://arxiv.org/abs/2606.13155).
-/

namespace OMA.S_oeis_a360917

def gridAdj {m n : ℕ} (v w : Fin m × Fin n) : Prop :=
  (v.1 = w.1 ∧ (v.2.val + 1 = w.2.val ∨ w.2.val + 1 = v.2.val)) ∨
    (v.2 = w.2 ∧ (v.1.val + 1 = w.1.val ∨ w.1.val + 1 = v.1.val))

def IsInducedPath {m n L : ℕ} (p : Fin L → Fin m × Fin n) : Prop :=
  Function.Injective p ∧ ∀ i j : Fin L,
    gridAdj (p i) (p j) ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val)

def conjecturedT4 (n : ℕ) : ℕ :=
  3 * (n + 1) - 2 - (n + 1) / 3 - if n = 4 then 1 else 0

theorem main : ∀ n : ℕ, 1 ≤ n →
    IsGreatest {L : ℕ | ∃ p : Fin L → Fin 4 × Fin n, IsInducedPath p}
      (conjecturedT4 n) := by sorry

end OMA.S_oeis_a360917
