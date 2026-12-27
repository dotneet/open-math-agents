import OMAReductions.R_mo_370047_R1_H1_R1

-- Step mo-370047.R1.H1.R1.H1
-- Credit: @dotneet
-- Jose Arnaldo Bebita Dris reports a search up to 10^6.
-- Source: https://mathoverflow.net/questions/370047
-- For the eight odd squares with 1 < x ≤ 300, evaluate both sides
-- directly using the prime-power formula for the sum of divisors.

open ArithmeticFunction Finset

namespace OddSquareCheck

private def sumDiv (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    ∏ p ∈ n.primeFactors, ∑ i ∈ range (n.primeFactorsList.count p + 1), p ^ i

private theorem eval (n : ℕ) : sigma 1 n = sumDiv n := by
  by_cases h : n = 0
  · simp [h, sumDiv]
  simp only [sumDiv, if_neg h,
    sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul h,
    Nat.primeFactorsList_count_eq, Nat.mul_one]

set_option maxRecDepth 4096 in
private theorem checked : ∀ r : Fin 18, 1 < r.val * r.val → (r.val * r.val) % 2 = 1 →
    sumDiv (sumDiv ((r.val * r.val) ^ 2)) ≠ 2 * (r.val * r.val) * sumDiv (r.val * r.val) := by
  decide +kernel

end OddSquareCheck

theorem OMA.solution : OMA.R_mo_370047_R1_H1_R1.H1 := by
  intro x q α s hx ho h1 hs _ _ _ _ _ _
  obtain ⟨r, rfl⟩ := hs
  have hr : r < 18 := by nlinarith
  simp only [OddSquareCheck.eval]
  exact OddSquareCheck.checked ⟨r, hr⟩ h1 (Nat.odd_iff.mp ho)
