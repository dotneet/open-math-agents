import Mathlib

/-!
Source: https://oeis.org/A375157
Credit: @dotneet

For base n, the entries of two 3 × 3 matrices A and B are digits in
{0, ..., n - 1}. Their matrix product is required to have, in each position,
the value n * Aᵢⱼ + Bᵢⱼ, the base-n concatenation of those two digits.
The OEIS title says “0 to n”. The standard digit range used here reproduces
the published counts 2, 43, 462 in bases 2, 3, 4. Allowing n itself as an
entry would instead give 1051 pairs already in base 2.
The conjecture says that, for every composite n ≥ 4, the number of such pairs
at n exceeds the number at the prime counting function of n.
-/

namespace OMA.S_oeis_a375157

def IsConcatPair (n : ℕ) (A B : Fin 3 → Fin 3 → Fin n) : Prop :=
  ∀ i j : Fin 3, (∑ k : Fin 3, (A i k).val * (B k j).val) =
    n * (A i j).val + (B i j).val

noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact Fintype.card {p : (Fin 3 → Fin 3 → Fin n) × (Fin 3 → Fin 3 → Fin n) //
    IsConcatPair n p.1 p.2}

theorem main : ∀ n : ℕ, 4 ≤ n → ¬ Nat.Prime n → a (Nat.primeCounting n) < a n := by
  sorry

end OMA.S_oeis_a375157
